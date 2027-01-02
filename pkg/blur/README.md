# `mallow_blur` (`pkg/blur`)

Self-contained Mallow standard library package providing **0-`unsafe`** RGBA `f32` separable Gaussian blur kernels matching Bloodshot's `layer_blur.h` hot loops with **runtime CPU dispatch** for Blood and C11:

- `mw_blur_h_mid_rgba_f32` — exact **0-ULP** non-FMA horizontal interior pass
- `mw_blur_h_mid_rgba_f32_fma` — peak-throughput FMA horizontal interior pass
- `mw_blur_v_mid_rgba_f32` — exact **0-ULP** non-FMA vertical interior pass
- `mw_blur_v_mid_rgba_f32_fma` — peak-throughput FMA vertical interior pass

## Hardware tiers and verification

| Tier | Source | Target | Bounds Proved (Front End) | Stack | Verification |
| --- | --- | --- | ---: | ---: | --- |
| **NVIDIA PTX GPU** | `blur_ptx_{h,v}.mlw` | `ptx` | **12/12 (100%)** | 0 B | Lean-certified PTX, CFG-TV 1/1 per kernel |
| **AVX-512** | `blur_avx512.mlw` | `x86_64(+avx2, +fma, +bmi2, +avx512f, +avx512bw)` | **180/180 (100%)** | 8 B | 0 unsafe, 0 assumptions. Ships as Lean-checked bytes |
| **AVX2+FMA3** | `blur_avx2.mlw` | `x86_64(+avx2, +fma, +bmi2)` | **176/176 (100%)** | 0 B | 0 unsafe, 0 assumptions. Ships as Lean-checked bytes |
| **Base (SSE2 Scalar)** | `blur_base.mlw` | `x86_64` (zero AVX/FMA/BMI2) | **36/36 (100%)** | 8 B | 0 unsafe, 0 assumptions. Ships as Lean-checked bytes |
| **C11 Baseline / Blood Scalar** | `vendor/api.c` / `src/scalar.blood` | Any OS / arch / Wasm | Not proved | — | Portable fallback, and the reference in tests |

### What Lean checks

- **Kernel code.** `mallow pack` certifies every CPU tier in process and refuses to write anything if one fails. `build_pack.sh` builds the two GPU kernels with `mallow build --deny-unsafe`, which runs the same check. They blur whole images and have no CPU counterpart with the same signature, so the dispatcher does not choose between them. Lean checks the exact machine code for memory safety, stack use and ABI rules.
- **Translation.** For compared procedures, [CFG-TV](../../docs/verification.md#translation-validation-cfg-tv-and-return-values) checks scalar control flow, supported native integer SIMD and scalar IEEE-754 operations against IR. Guard and differential tests compare results with a reference, including packed floating-point SIMD and any approximate GPU math.
- **Shipped `vendor/blur_*.S` files.** Each one spells out the bytes of a Lean-checked object as `.byte` data, so no instruction is re-encoded. The assembler still builds the object file around them. `build_pack.sh` compares the assembled `.text` with the archive.
- **CPU dispatch.** `vendor/blur_pack_dispatch.c` is generated. It checks CPUID and XGETBV before it calls a SIMD tier. It also references an ABI fingerprint from each tier, so a kernel rebuilt with another signature fails to link. The generator is tested, not proved.
- **GPU kernels.** Lean checks the PTX text for in-bounds accesses, termination and matching barriers within a workgroup. [`Core/RaceFree.lean`](../../lean/MallowCert/Core/RaceFree.lean) rules out global write/write and read/write races for statically separated accesses and shared-memory races within each barrier epoch. `ptxas` and the CUDA driver are trusted.
- **[Launch scope](../../docs/verification.md#write-and-read-write-races).** Both passes cover up to three workgroups. The host must supply true lengths, disjoint writable buffers and 16-byte alignment. Respect the reported limits and use `verify --launch` for a concrete grid outside that scope.
- **GPU launcher.** `vendor/gpu_dispatch.c` is handwritten and trusted. It uploads buffers and launches the kernels.

### 16-byte alignment on the GPU

The GPU kernels read and write pixels 16 bytes at a time, and such a read needs a 16-byte aligned address (`requires_align16`). The runner uploads your arrays to its own device buffers, so your pointers need no alignment. `vendor/gpu_dispatch.c` tests every such device pointer before it launches, and returns 0 if one is misaligned.

See the [trust ledger](../../docs/verification.md) for the full list.

## Blood DI Usage (`mallow_blur.BlurRgba`)

```blood
namespace app

fn blur_row(mut dst: [f32], src: [f32], weights: [f32], lo: u64, hi: u64, r: u64) needs { mallow_blur.BlurRgba } {
    mallow_blur.BlurRgba.blur_h_mid(mut dst, src, weights, lo, hi, r)
}

pub fn main() -> u8 {
    // Swap `BlurRgba.Auto` <-> `BlurRgba.Scalar` (or `Base` / `Avx2` / `Avx512`) in one line:
    provide { mallow_blur.BlurRgba.Auto } {
        // blur_row(mut dst, src, weights, r, width - r, r)
        0
    }
}
```

## Multi-Tier Timings (AMD Ryzen 9 9950X3D)

Median of 9 full-frame passes (`1920×1080` RGBA `f32` = 33.18 MiB, Gaussian radius `r = 12`). These runs predate `mallow pack`: they used compiler assembly text, the handwritten dispatcher and an AVX1 base tier. They have not been repeated:

| Kernel | Base (AVX1 Scalar, replaced) | AVX2 + FMA3 | AVX-512 (ZMM) | Best SIMD vs Base |
| --- | ---: | ---: | ---: | ---: |
| `mw_blur_h_mid_rgba_f32` (exact 0-ULP) | 22.68 ms | **3.44 ms** | 3.72 ms | **6.6×** |
| `mw_blur_h_mid_rgba_f32_fma` (FMA) | 24.58 ms | **3.53 ms** | 4.30 ms | **7.0×** |
| `mw_blur_v_mid_rgba_f32` (exact 0-ULP) | 31.78 ms | 11.29 ms | **7.90 ms** | **4.0×** |
| `mw_blur_v_mid_rgba_f32_fma` (FMA) | 31.64 ms | **10.39 ms** | 10.77 ms | **3.0×** |

## Building and checking

`blood build` and `blood test` need no extra step. They compile the sources in `vendor/`.

Run `build_pack.sh` after you change a `.mlw` kernel, `pack.tiers` or the compiler:

```sh
scripts/build.sh                      # from the repository root: builds target/mallow
pkg/blur/build_pack.sh              # check only: fails if vendor/ is stale
pkg/blur/build_pack.sh --update     # replace the generated files in vendor/
pkg/blur/build_pack.sh --update /tmp/blur_pack  # also keep the Lean-checked archive
```

Set `MALLOW` to use another compiler binary. The script:

1. certifies every kernel and builds `libblur_pack.a`
2. compares the generated files with `vendor/`
3. assembles `vendor/*.S` and compares the machine code with the archive
4. runs `guard_test.c` at every CPU tier, linked with the archive and then with `vendor/`: 2,300 guard-page calls per run, plus the GPU blur against a reference if there is a GPU

Archives are never committed.

| File | Written by |
| --- | --- |
| `vendor/blur_{base,avx2,avx512}.S` | `mallow pack` |
| `vendor/blur_pack.h`, `vendor/blur_pack_dispatch.c` | `mallow pack` |
| `vendor/blur_ptx_{h,v}.ptx` | `mallow build`, run by `build_pack.sh` |
| `vendor/blur_ptx_embed.h` | `build_pack.sh`, from the `.ptx` files |
| `pack.tiers` | hand: one `--tier` argument per line |
| `vendor/api.c` | hand: public C functions, scalar C fallback, slice length checks for the GPU blur |
| `vendor/gpu_dispatch.c` | hand: CUDA loading, buffers and launches |
| `src/*.blood`, `include/mallow_blur.h` | hand |
