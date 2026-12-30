# Mallow Standard Library (`pkg/`)

Each directory under `pkg/` is a self-contained **Blood** package and **C11** library backed by **0-`unsafe`, 100% bounds-elided, Lean-4-verified Mallow kernels** with **zero-`SIGILL` runtime hardware dispatch**:

```
GPU (NVIDIA PTX, Lean PTP1) -> AVX-512 -> AVX2+FMA3 -> Base x86-64 -> ARM64 -> C11 / Pure Blood Scalar
```

Every native dispatcher (`vendor/dispatch.c`) is compiled with baseline `-march=x86-64` (verified 0 AVX/FMA/AVX-512 instructions via `objdump -d`) and checks exact `CPUID` + `XGETBV(0)` OS state (`XCR0[2:1] == 0x06` for YMM/AVX/AVX2, `XCR0[7:5,2:1] == 0xE6` for ZMM/AVX-512, plus `FMA`, `BMI2`, `AVX-512F`, `AVX-512BW`) before calling any SIMD tier. Requested overrides (`MALLOW_CPU_TIER=base|avx2|avx512|scalar|auto`) are safely clamped to hardware capabilities so no binary ever triggers `SIGILL`.

## Overview of Stdlib Packages (5 Packages)

| # | Package | Blood Service | Domain | Kernels | Lean-Verified Tiers | One-Liner Blood DI |
| ---: | --- | --- | --- | ---: | --- | --- |
| 1 | [`pkg/bytes`](bytes/) | `mallow_bytes.Bytes` | Bytewise slice arithmetic | 1 | AVX-512, AVX2, Base x86-64, ARM64 + Scalar | `provide { mallow_bytes.Bytes.Auto }` |
| 2 | [`pkg/search`](search/README.md) | `mallow_search.Search` | Byte & literal search | 4 (+GPU) | PTX GPU, AVX-512, AVX2, Base x86-64, ARM64 + Scalar | `provide { mallow_search.Search.Auto }` |
| 3 | [`pkg/audio`](audio/README.md) | `mallow_audio.AudioDsp` | `f32` audio mixing, clip, RMS, FIR | 5 | AVX-512, AVX2+FMA3, Base AVX1 Scalar + C11/Blood Scalar | `provide { mallow_audio.AudioDsp.Auto }` |
| 4 | [`pkg/blur`](blur/README.md) | `mallow_blur.BlurRgba` | `RGBA f32` separable Gaussian blur | 4 | AVX-512, AVX2+FMA3, Base AVX1 Scalar + C11/Blood Scalar | `provide { mallow_blur.BlurRgba.Auto }` |
| 5 | [`pkg/bloom`](bloom/README.md) | `mallow_bloom.BloomRgba` | `RGBA f32` Moffat-PSF & Dual-Kawase bloom | 5 | AVX-512, AVX2+FMA3, Base AVX1 Scalar + C11/Blood Scalar | `provide { mallow_bloom.BloomRgba.Auto }` |

---

### 1. `pkg/bytes` (`mallow_bytes` v0.2.0)

Modulo-256 bytewise slice addition (`dst[i] = (dst[i] + src[i]) mod 256`; disjoint buffers; shorter `src` leaves `dst` unchanged).

| Tier | Source | Target | Verification |
| --- | --- | --- | --- |
| **AVX-512** | `add_avx512.mlw` | `x86_64(+avx512f, +avx512bw, +bmi2)` | 0 unsafe, 6/6 bounds elided, 0B stack, Lean ELF64 `MachCheck OK` |
| **AVX2** | `add_avx2.mlw` | `x86_64(+avx2)` | 0 unsafe, 21/21 bounds elided, 0B stack, Lean ELF64 `MachCheck OK` |
| **Baseline x86-64** | `add_base.mlw` | `x86_64` (zero AVX/BMI2) | 0 unsafe, 15/15 bounds elided, 0B stack, Lean ELF64 `MachCheck OK` |
| **ARM64** | `add_arm64.mlw` | `arm64` | 0 unsafe, 3/3 bounds elided, 0B stack, live `qemu-aarch64-static` PASS |
| **Pure Blood Scalar** | `src/scalar.blood` | Any OS / arch / Wasm | Pure Blood, zero FFI |

```blood
provide { mallow_bytes.Bytes.Auto } {
    mallow_bytes.Bytes.add_bytes(mut dst, src)
}
```

### 2. `pkg/search` (`mallow_search` v0.2.0)

Multi-tier CPU SIMD + NVIDIA PTX GPU byte and literal search (`mw_memchr_u8`, `mw_count_byte_u8`, `mw_find_literal_u8`, `mw_count_matching_lines_u8`, plus resident-VRAM `mw_gpu_haystack_*`). See [pkg/search/README.md](search/README.md) for full architecture, verification summary, and Ryzen 9 9950X3D + RTX 5070 Ti benchmarks.

### 3. `pkg/audio` (`mallow_audio` v0.2.0)

Five `f32` audio DSP kernels (`mix_scaled`, `mix_ducked`, `clip`, `rms_sum_sq`, `fir_convolve`) with 0-ULP bit-exact `clip` across every tier. See [pkg/audio/README.md](audio/README.md).

| Tier | Source | Bounds Elided | Measured `fir_convolve` (4096×256) | Measured `clip_f32` (1M f32) |
| --- | --- | ---: | ---: | ---: |
| **AVX-512** | `audio_avx512.mlw` | **95/95 (100%)** | **14.2 µs** | **64.0 µs** |
| **AVX2+FMA3** | `audio_avx2.mlw` | **108/108 (100%)** | 25.2 µs | 65.1 µs |
| **Base (AVX1 Scalar)** | `audio_base.mlw` | **53/53 (100%)** | 211.2 µs | 1747.4 µs |
| **C11 / Blood Scalar** | `vendor/dispatch.c` / `src/scalar.blood` | Safe | Pre-AVX x86-64 / portable fallback | — |

```blood
provide { mallow_audio.AudioDsp.Auto } {
    mallow_audio.AudioDsp.mix_scaled(mut dst, src, 0.5f32)
}
```

### 4. `pkg/blur` (`mallow_blur` v0.2.0)

Four `RGBA f32` separable Gaussian blur kernels (`blur_h_mid`, `blur_h_mid_fma`, `blur_v_mid`, `blur_v_mid_fma`) matching Bloodshot's `layer_blur.h`. Non-FMA variants match scalar **0-ULP bit-for-bit**. See [pkg/blur/README.md](blur/README.md).

| Tier | Source | Bounds Elided | `blur_h_exact` (1080p, r=12) | `blur_v_exact` (1080p, r=12) |
| --- | --- | ---: | ---: | ---: |
| **AVX-512** | `blur_avx512.mlw` | **180/180 (100%)** | 3.72 ms | **7.90 ms** |
| **AVX2+FMA3** | `blur_avx2.mlw` | **176/176 (100%)** | **3.44 ms** | 11.29 ms |
| **Base (AVX1 Scalar)** | `blur_base.mlw` | **36/36 (100%)** | 22.68 ms | 31.78 ms |
| **C11 / Blood Scalar** | `vendor/dispatch.c` / `src/scalar.blood` | Safe | Pre-AVX x86-64 / portable fallback | — |

```blood
provide { mallow_blur.BlurRgba.Auto } {
    mallow_blur.BlurRgba.blur_h_mid(mut dst, src, weights, r, width - r, r)
}
```

### 5. `pkg/bloom` (`mallow_bloom` v0.2.0)

Five `RGBA f32` optical bloom kernels (`psf_h_b8_row`, `psf_v_b8_row`, `psf_reduce_v_b9_row`, `blend_lerp_rgba`, `expand_tap13_row`) matching Bloodshot's `bloom.c`. See [pkg/bloom/README.md](bloom/README.md).

| Tier | Source | Bounds Elided | `psf_h_b8` (1080p) | `reduce_v_b9` (1080p) | `expand_tap13` (1080p) |
| --- | --- | ---: | ---: | ---: | ---: |
| **AVX-512** | `bloom_avx512.mlw` | **286/286 (100%)** | **2.50 ms** | **1.68 ms** | **3.32 ms** |
| **AVX2+FMA3** | `bloom_avx2.mlw` | **307/307 (100%)** | 2.70 ms | 2.45 ms | 3.57 ms |
| **Base (AVX1 Scalar)** | `bloom_base.mlw` | **66/66 (100%)** | 12.34 ms | 9.14 ms | 19.89 ms |
| **C11 / Blood Scalar** | `vendor/dispatch.c` / `src/scalar.blood` | Safe | Pre-AVX x86-64 / portable fallback | — | — |

```blood
provide { mallow_bloom.BloomRgba.Auto } {
    mallow_bloom.BloomRgba.blend_lerp_rgba(mut dst, src, 0.35f32, 0.75f32)
}
```

## Workspace Testing

```sh
BLOOD_JOBS=2 blood check
BLOOD_JOBS=2 blood lint
BLOOD_JOBS=2 blood test
```
