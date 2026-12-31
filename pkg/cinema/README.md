# `pkg/cinema` (`mallow_cinema`)

Multi-tier CinemaGrade post-processing & film-development kernels for real-time 1080p60+ video pipelines (CPU `scalar` / `base` / `avx2` / `avx512` + resident-VRAM NVIDIA PTX GPU).

## Hardware tiers and verification

| Tier | Backend | Verification | Notes |
| --- | --- | --- | --- |
| `scalar` | Portable C11 / Pure Blood | Baseline `-march=x86-64` | Runs on any OS/arch/Wasm |
| `base` | x86-64 (`+avx` scalar) | 0 unsafe, 0 assumptions, `16/16` bounds proved. Source builds as a Lean-checked ELF64 object | Zero AVX2/FMA/AVX-512 |
| `avx2` | x86-64 (`+avx2 +fma +bmi2`) | 0 unsafe, 0 assumptions, `78/78` bounds proved. Source builds as a Lean-checked ELF64 object | 8-wide YMM sRGB, grain/dither |
| `avx512` | x86-64 (`+avx512f +avx512bw`) | 0 unsafe, 0 assumptions, `91/91` bounds proved. Source builds as a Lean-checked ELF64 object | 16-wide ZMM + `k1` masked tails |
| `gpu` | NVIDIA PTX via lazy `dlopen("libcuda.so.1")` | 0 unsafe. All 7 kernels build as Lean-checked PTX. **Data races not checked** | Resident-VRAM pipeline (1 upload + 1 download per frame); silent CPU fallback on `MALLOW_GPU=0` or no GPU |

### What Lean checks

- **Kernel source.** `mallow build --deny-unsafe --emit elf` checks the exact object bytes for memory safety, stack use and ABI rules. Lean does not prove that SIMD or float results are right. The tests cover that.
- **Shipped `vendor/*.s` files.** These are `--emit gas` text that your toolchain assembles, not Lean-checked objects. The assembly printer and assembler are trusted.
- **Dispatch.** `vendor/dispatch.c` is handwritten and trusted. It checks CPUID and XGETBV before it calls a SIMD tier.
- **GPU kernels.** Lean checks the PTX text for in-bounds accesses, termination and matching barriers within a workgroup. **It does not rule out data races.** `ptxas` and the CUDA driver are trusted. The proof assumes true buffer lengths, disjoint writable buffers and 16-byte alignment (`requires_align16`). `vendor/gpu_dispatch.c` handles buffer setup and checks that alignment before launch.
- **Vendored files.** As of `6ca536e`, `cinema_ptx_grade_bgra.ptx` differs from current compiler output.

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
