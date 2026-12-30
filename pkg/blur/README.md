# `mallow_blur` (`pkg/blur`)

Self-contained Mallow standard library package providing **0-`unsafe`, 100% bounds-elided, Lean-4-verified** RGBA `f32` separable Gaussian blur kernels matching Bloodshot's `layer_blur.h` hot loops with **zero-`SIGILL` runtime dispatch** for Blood and C11:

- `mw_blur_h_mid_rgba_f32` — exact **0-ULP** non-FMA horizontal interior pass
- `mw_blur_h_mid_rgba_f32_fma` — peak-throughput FMA horizontal interior pass
- `mw_blur_v_mid_rgba_f32` — exact **0-ULP** non-FMA vertical interior pass
- `mw_blur_v_mid_rgba_f32_fma` — peak-throughput FMA vertical interior pass

## Hardware Tiers & Formal Verification

| Tier | Source | Target | Bounds Elided | Stack | Verification |
| --- | --- | --- | ---: | ---: | --- |
| **AVX-512** | `blur_avx512.mlw` | `x86_64(+avx2, +fma, +bmi2, +avx512f, +avx512bw)` | **180/180 (100%)** | 8 B | 0 unsafe, 0 assumptions, Lean ELF64 `MachCheck OK` |
| **AVX2+FMA3** | `blur_avx2.mlw` | `x86_64(+avx2, +fma, +bmi2)` | **176/176 (100%)** | 0 B | 0 unsafe, 0 assumptions, Lean ELF64 `MachCheck OK` |
| **Base (AVX1 Scalar)** | `blur_base.mlw` | `x86_64(+avx)` (zero AVX2/FMA/BMI2/AVX-512) | **36/36 (100%)** | 0 B | 0 unsafe, 0 assumptions, Lean ELF64 `MachCheck OK` |
| **C11 Baseline / Blood Scalar** | `vendor/dispatch.c` / `src/scalar.blood` | `-march=x86-64` / Any OS / arch / Wasm | Safe | — | Zero AVX/FMA/AVX-512; pre-AVX x86-64 & portable fallback |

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
