# `mallow_blur` (`pkg/blur`)

Self-contained Mallow standard library package providing **0-`unsafe`** RGBA `f32` separable Gaussian blur kernels matching Bloodshot's `layer_blur.h` hot loops with **runtime CPU dispatch** for Blood and C11:

- `mw_blur_h_mid_rgba_f32` — exact **0-ULP** non-FMA horizontal interior pass
- `mw_blur_h_mid_rgba_f32_fma` — peak-throughput FMA horizontal interior pass
- `mw_blur_v_mid_rgba_f32` — exact **0-ULP** non-FMA vertical interior pass
- `mw_blur_v_mid_rgba_f32_fma` — peak-throughput FMA vertical interior pass

## Hardware tiers and verification

| Tier | Source | Target | Bounds Proved (Front End) | Stack | Verification |
| --- | --- | --- | ---: | ---: | --- |
| **AVX-512** | `blur_avx512.mlw` | `x86_64(+avx2, +fma, +bmi2, +avx512f, +avx512bw)` | **180/180 (100%)** | 8 B | 0 unsafe, 0 assumptions. **Front end only:** Lean rejects this kernel as of `6ca536e` |
| **AVX2+FMA3** | `blur_avx2.mlw` | `x86_64(+avx2, +fma, +bmi2)` | **176/176 (100%)** | 0 B | 0 unsafe, 0 assumptions. Source builds as a Lean-checked ELF64 object |
| **Base (AVX1 Scalar)** | `blur_base.mlw` | `x86_64(+avx)` (zero AVX2/FMA/BMI2/AVX-512) | **36/36 (100%)** | 0 B | 0 unsafe, 0 assumptions. Source builds as a Lean-checked ELF64 object |
| **C11 Baseline / Blood Scalar** | `vendor/dispatch.c` / `src/scalar.blood` | `-march=x86-64` / Any OS / arch / Wasm | Safe | — | Zero AVX/FMA/AVX-512; pre-AVX x86-64 & portable fallback |

### What Lean checks

- **Kernel source.** `mallow build --deny-unsafe --emit elf` checks the exact object bytes for memory safety, stack use and ABI rules. Lean does not prove that SIMD or float results are right. The tests cover that.
- **Shipped `vendor/*.s` files.** These are `--emit gas` text that your toolchain assembles, not Lean-checked objects. The assembly printer and assembler are trusted.
- **Dispatch.** `vendor/dispatch.c` is handwritten and trusted. It checks CPUID and XGETBV before it calls a SIMD tier.
- **GPU kernels.** Lean checks the PTX text for in-bounds accesses, termination and matching barriers within a workgroup. **It does not rule out data races.** `ptxas` and the CUDA driver are trusted. The proof assumes true buffer lengths, disjoint writable buffers and 16-byte alignment (`requires_align16`). `vendor/gpu_dispatch.c` handles buffer setup and checks that alignment before launch.
- **AVX-512 exception.** Lean can't yet prove one 64-byte load in `mw_blur_v_mid_rgba_f32_avx512`, so `blur_avx512.mlw` does not build as a checked object. The shipped AVX-512 tier relies on the front end and tests. Set `MALLOW_CPU_TIER=avx2` to avoid it.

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

Median of 9 full-frame passes (`1920×1080` RGBA `f32` = 33.18 MiB, Gaussian radius `r = 12`):

| Kernel | Base (AVX1 Scalar) | AVX2 + FMA3 | AVX-512 (ZMM) | Best SIMD vs Base |
| --- | ---: | ---: | ---: | ---: |
| `mw_blur_h_mid_rgba_f32` (exact 0-ULP) | 22.68 ms | **3.44 ms** | 3.72 ms | **6.6×** |
| `mw_blur_h_mid_rgba_f32_fma` (FMA) | 24.58 ms | **3.53 ms** | 4.30 ms | **7.0×** |
| `mw_blur_v_mid_rgba_f32` (exact 0-ULP) | 31.78 ms | 11.29 ms | **7.90 ms** | **4.0×** |
| `mw_blur_v_mid_rgba_f32_fma` (FMA) | 31.64 ms | **10.39 ms** | 10.77 ms | **3.0×** |

## Verification & Guard-Page Testing

```sh
cc -std=c11 -O2 -march=x86-64 -Wall -Wextra -Werror guard_test.c \
  vendor/dispatch.c vendor/blur_avx512.S vendor/blur_avx2.S vendor/blur_base.S vendor/abi.S \
  -lm -o /tmp/blur_guard
MALLOW_CPU_TIER=base   /tmp/blur_guard
MALLOW_CPU_TIER=avx2   /tmp/blur_guard
MALLOW_CPU_TIER=avx512 /tmp/blur_guard
MALLOW_CPU_TIER=auto   /tmp/blur_guard
```
