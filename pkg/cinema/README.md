# `pkg/cinema` (`mallow_cinema`)

Multi-tier CinemaGrade post-processing & film-development kernels for real-time 1080p60+ video pipelines (CPU `scalar` / `base` / `avx2` / `avx512` + resident-VRAM NVIDIA PTX GPU).

## Hardware tiers and verification

| Tier | Backend | Verification | Notes |
| --- | --- | --- | --- |
| `scalar` | Portable C11 / Pure Blood | Baseline `-march=x86-64` | Runs on any OS/arch/Wasm |
| `base` | x86-64 (SSE2 scalar) | 0 unsafe, 0 assumptions, `16/16` bounds proved. Ships as Lean-checked bytes | Runs on every x86-64 CPU |
| `avx2` | x86-64 (`+avx2 +fma +bmi2`) | 0 unsafe, 0 assumptions, `90/90` bounds proved. Ships as Lean-checked bytes | 8-wide YMM sRGB, grain/dither |
| `avx512` | x86-64 (`+avx2 +fma +bmi2 +avx512f +avx512bw`) | 0 unsafe, 0 assumptions, `91/91` bounds proved. Ships as Lean-checked bytes | 16-wide ZMM + `k1` masked tails |
| `gpu` | NVIDIA PTX via lazy `dlopen("libcuda.so.1")` | 0 unsafe. All 7 kernels build as Lean-checked PTX. Race coverage varies by kernel. | Resident-VRAM pipeline (1 upload + 1 download per frame); silent CPU fallback on `MALLOW_GPU=0` or no GPU |

**CPU parity.** Pure Blood, scalar SSE2, AVX2 and AVX-512 agreed on 1,048,579 inputs. The four-way comparison and a separate check of 70,439,397 sRGB floats both found **0 differing bits (0 ULP)**. See the [tier comparison tests](src/cinema_tests.blood).

### What Lean checks

- **Kernel code.** `mallow pack` certifies every CPU tier in process and refuses to write anything if one fails. `build_pack.sh` builds the seven GPU kernels with `mallow build --deny-unsafe`, which runs the same check. They are passes of a whole-frame pipeline and have no CPU counterpart with the same signature, so the dispatcher does not choose between them. Lean checks the exact machine code for memory safety, stack use and ABI rules.
- **Translation.** For compared procedures, [CFG-TV](../../docs/verification.md#translation-validation-cfg-tv-and-return-values) checks scalar control flow, supported native integer SIMD and scalar IEEE-754 operations against IR. Guard and differential tests compare results with a reference, including packed floating-point SIMD and any approximate GPU math.
- **Shipped `vendor/cinema_*.S` files.** Each one spells out the bytes of a Lean-checked object as `.byte` data, so no instruction is re-encoded. The assembler still builds the object file around them. `build_pack.sh` compares the assembled `.text` with the archive.
- **CPU dispatch.** `vendor/cinema_pack_dispatch.c` is generated. It checks CPUID and XGETBV before it calls a SIMD tier. It also references an ABI fingerprint from each tier, so a kernel rebuilt with another signature fails to link. The generator is tested, not proved.
- **GPU kernels.** Lean checks the PTX text for in-bounds accesses, termination and matching barriers within a workgroup. [`Core/RaceFree.lean`](../../lean/MallowCert/Core/RaceFree.lean) rules out global write/write and read/write races for statically separated accesses and shared-memory races within each barrier epoch. `ptxas` and the CUDA driver are trusted.
- **[Launch scope](../../docs/verification.md#write-and-read-write-races).** Grade covers non-wrapping grids. The other six kernels cover up to three workgroups. The host must supply true lengths, disjoint writable buffers and 16-byte alignment. Respect the reported limits and use `verify --launch` for a concrete grid outside that scope.
- **GPU launcher.** `vendor/gpu_dispatch.c` is handwritten and trusted. It uploads buffers and launches the kernels.

### 16-byte alignment on the GPU

The GPU kernels read and write pixels 16 bytes at a time, and such a read needs a 16-byte aligned address (`requires_align16`). The runner uploads your arrays to its own device buffers, so your pointers need no alignment. `vendor/gpu_dispatch.c` tests every such device pointer before it launches, and returns 0 if one is misaligned.

See the [trust ledger](../../docs/verification.md) for the full list.

## CPU Kernels (`cinema_{base,avx2,avx512}.mlw`)

- `mw_cinema_encode_srgb_f32`: Vectorized IEC 61966-2-1 linear → sRGB polynomial fit (`sqrt(sqrt(c))` + degree-7 Horner + branchless IEEE-754 threshold mask, `< 7e-7` error).
- `mw_cinema_grade_vig_srgb_f32`: Fused `(src + glow) * gain` + linear → sRGB encode in one SIMD pass.
- `mw_cinema_grain_dither_row_f32`: 8-wide (AVX2) / 16-wide (AVX-512) `hash32` monochrome film grain + triangular dither row generator.
- `mw_cinema_load_bgra_srgb_f32`: Unrolled BGRA8 → linear RGBA `f32` LUT unpack.

## Resident-VRAM PTX GPU Pipelines (`cinema_ptx_*.mlw`)

1. **`mw_cinema_post_bgra_gpu`**: Keeps the entire 1080p60 frame resident in VRAM across 7 PTX kernels (single HtoD upload + single DtoH download):
   - `mw_gpu_cinema_load_bgra_f32` → `mw_gpu_cinema_glow_down4x4_f32` → `mw_gpu_cinema_blur_{h,v}_rgba_f32` (core & tail) → `mw_gpu_cinema_grade_store_bgra_u32` (CA + ambient + bloom + halation + cosine-fourth vignette + sRGB + grain + dither → BGRA8).
2. **`mw_cinema_develop_plate_gpu`**: Resident-VRAM linear 3D plate development with exact Blender 5.2 OCIO AgX Base Rec.1886 tonemapping:
   - `mw_gpu_cinema_neg_glow_down4x4_f32` → `mw_gpu_cinema_blur_{h,v}_rgba_f32` (core & tail) → `mw_gpu_cinema_develop_agx_f32`.

## Building and checking

`blood build` and `blood test` need no extra step. They compile the sources in `vendor/`.

Run `build_pack.sh` after you change a `.mlw` kernel, `pack.tiers` or the compiler:

```sh
scripts/build.sh                      # from the repository root: builds target/mallow
pkg/cinema/build_pack.sh              # check only: fails if vendor/ is stale
pkg/cinema/build_pack.sh --update     # replace the generated files in vendor/
pkg/cinema/build_pack.sh --update /tmp/cinema_pack  # also keep the Lean-checked archive
```

Set `MALLOW` to use another compiler binary. The script:

1. certifies every kernel and builds `libcinema_pack.a`
2. compares the generated files with `vendor/`
3. assembles `vendor/*.S` and compares the machine code with the archive
4. runs `guard_test.c` at every CPU tier, linked with the archive and then with `vendor/`: every buffer flush against a guard page at 18 sizes, plus both GPU pipelines if there is a GPU

Archives are never committed.

| File | Written by |
| --- | --- |
| `vendor/cinema_{base,avx2,avx512}.S` | `mallow pack` |
| `vendor/cinema_pack.h`, `vendor/cinema_pack_dispatch.c` | `mallow pack` |
| `vendor/cinema_ptx_*.ptx` | `mallow build`, run by `build_pack.sh` |
| `vendor/cinema_ptx_embed.h` | `build_pack.sh`, from the `.ptx` files |
| `pack.tiers` | hand: one `--tier` argument per line |
| `vendor/api.c` | hand: public C functions, scalar C fallback, slice length checks for the GPU pipelines |
| `vendor/gpu_dispatch.c` | hand: CUDA loading, buffers and launches |
| `src/*.blood`, `include/mallow_cinema.h` | hand |
