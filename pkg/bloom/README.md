# `mallow_bloom` (`pkg/bloom`)

Self-contained Mallow standard library package providing **0-`unsafe`** RGBA `f32` optical bloom, Moffat-PSF binomial pyramid, and Dual-Kawase 13-tap upscale kernels matching Bloodshot's `bloom.c` hot loops with **runtime CPU dispatch** for Blood and C11:

- `mw_bloom_psf_h_b8_row_f32` — horizontal 9-tap binomial B8 filter (`[1, 8, 28, 56, 70, 56, 28, 8, 1] / 256`)
- `mw_bloom_psf_v_b8_row_f32` — vertical 9-tap binomial B8 filter (`[1, 8, 28, 56, 70, 56, 28, 8, 1] / 256`)
- `mw_bloom_psf_reduce_v_b9_row_f32` — vertical 10-tap binomial B9 2× downsample (`[1, 9, 36, 84, 126, 126, 84, 36, 9, 1] / 512`)
- `mw_bloom_blend_lerp_rgba_f32` — Dual-Kawase RGBA lerp blend (`dst[i] += (src[i] - dst[i]) * k`, `k = (k_rgb, k_rgb, k_rgb, k_a)`)
- `mw_bloom_expand_tap13_row_f32` — Dual-Kawase 13-tap 2× upscale + RGBA lerp blend

## Hardware tiers and verification

| Tier | Source | Target | Bounds Proved (Front End) | Stack | Verification |
| --- | --- | --- | ---: | ---: | --- |
| **AVX-512** | `bloom_avx512.mlw` | `x86_64(+avx2, +fma, +bmi2, +avx512f, +avx512bw)` | **286/286 (100%)** | 0 B | 0 unsafe, 0 assumptions. Source builds as a Lean-checked ELF64 object |
| **AVX2+FMA3** | `bloom_avx2.mlw` | `x86_64(+avx2, +fma, +bmi2)` | **307/307 (100%)** | 0 B | 0 unsafe, 0 assumptions. Source builds as a Lean-checked ELF64 object |
| **Base (AVX1 Scalar)** | `bloom_base.mlw` | `x86_64(+avx)` (zero AVX2/FMA/BMI2/AVX-512) | **66/66 (100%)** | 0 B | 0 unsafe, 0 assumptions. Source builds as a Lean-checked ELF64 object |
| **C11 Baseline / Blood Scalar** | `vendor/dispatch.c` / `src/scalar.blood` | `-march=x86-64` / Any OS / arch / Wasm | Safe | — | Zero AVX/FMA/AVX-512; pre-AVX x86-64 & portable fallback |

### What Lean checks

- **Kernel source.** `mallow build --deny-unsafe --emit elf` checks the exact object bytes for memory safety, stack use and ABI rules. Lean does not prove that SIMD or float results are right. The tests cover that.
- **Shipped `vendor/*.s` files.** These are `--emit gas` text that your toolchain assembles, not Lean-checked objects. The assembly printer and assembler are trusted.
- **Dispatch.** `vendor/dispatch.c` is handwritten and trusted. It checks CPUID and XGETBV before it calls a SIMD tier.
- **GPU kernels.** Lean checks the PTX text for in-bounds accesses, termination and matching barriers within a workgroup. **It does not rule out data races.** `ptxas` and the CUDA driver are trusted. The proof assumes true buffer lengths, disjoint writable buffers and 16-byte alignment (`requires_align16`). `vendor/gpu_dispatch.c` handles buffer setup and checks that alignment before launch.

See the [trust ledger](../../docs/verification.md) for the full list.

## Blood DI Usage (`mallow_bloom.BloomRgba`)

```blood
namespace app

fn blend(mut dst: [f32], src: [f32], k_rgb: f32, k_a: f32) needs { mallow_bloom.BloomRgba } {
    mallow_bloom.BloomRgba.blend_lerp_rgba(mut dst, src, k_rgb, k_a)
}

pub fn main() -> u8 {
    // Swap `BloomRgba.Auto` <-> `BloomRgba.Scalar` (or `Base` / `Avx2` / `Avx512`) in one line:
    provide { mallow_bloom.BloomRgba.Auto } {
        // blend(mut dst, src, 0.35f32, 0.75f32)
        0
    }
}
```

## Multi-Tier Timings (AMD Ryzen 9 9950X3D)

Median of 9 full-frame passes (`1920×1080` RGBA `f32` = 33.18 MiB; `expand_tap13` upscales `960×540 -> 1920×1080`):

| Kernel | Base (AVX1 Scalar) | AVX2 + FMA3 | AVX-512 (ZMM) | AVX-512 vs Base |
| --- | ---: | ---: | ---: | ---: |
| `mw_bloom_psf_h_b8_row_f32` | 12.34 ms | 2.70 ms | **2.50 ms** | **4.9×** |
| `mw_bloom_psf_v_b8_row_f32` | 14.71 ms | 3.94 ms | **3.54 ms** | **4.2×** |
| `mw_bloom_psf_reduce_v_b9_row_f32` | 9.14 ms | 2.45 ms | **1.68 ms** | **5.4×** |
| `mw_bloom_blend_lerp_rgba_f32` | 2.47 ms | 3.08 ms | **1.42 ms** | **1.7×** |
| `mw_bloom_expand_tap13_row_f32` | 19.89 ms | 3.57 ms | **3.32 ms** | **6.0×** |

## Verification & Guard-Page Testing

```sh
cc -std=c11 -O2 -march=x86-64 -Wall -Wextra -Werror guard_test.c \
  vendor/dispatch.c vendor/bloom_avx512.S vendor/bloom_avx2.S vendor/bloom_base.S vendor/abi.S \
  -lm -o /tmp/bloom_guard
MALLOW_CPU_TIER=base   /tmp/bloom_guard
MALLOW_CPU_TIER=avx2   /tmp/bloom_guard
MALLOW_CPU_TIER=avx512 /tmp/bloom_guard
MALLOW_CPU_TIER=auto   /tmp/bloom_guard
```
