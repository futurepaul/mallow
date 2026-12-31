# Mallow Standard Library (`pkg/`)

Each directory under `pkg/` is a self-contained **Blood** package and **C11** library. The kernels are written in Mallow with no `unsafe`, and a runtime dispatcher picks the best tier for the machine:

```
GPU (NVIDIA PTX) -> AVX-512 -> AVX2+FMA3 -> Base x86-64 -> ARM64 -> C11 / Pure Blood Scalar
```

Not every package has every tier.

## What is verified

**All but three kernel sources pass Lean's check. The CPU files we ship are assembly text, not Lean-checked objects.**

| Piece | What you can rely on |
| --- | --- |
| `.mlw` built with `--emit elf` | Lean checks the exact object bytes for memory safety, stack use and ABI rules. It does not prove that SIMD or float results are right. |
| Shipped `vendor/*.s` | `--emit gas` text that your toolchain assembles. The assembly printer and assembler are trusted. Packages are moving to directly checked objects. |
| PTX kernels | Lean checks the PTX text for in-bounds accesses, termination and matching barriers within a workgroup. **It does not rule out data races.** `ptxas` and the CUDA driver are trusted. |
| `vendor/dispatch.c` | Handwritten and trusted. It checks `CPUID` and `XGETBV(0)` before calling a SIMD tier, and limits `MALLOW_CPU_TIER=base\|avx2\|avx512\|scalar\|auto` to what the hardware supports. |
| `vendor/gpu_dispatch.c` | Handwritten and trusted. It must meet the launch conditions the PTX proof assumes: true lengths, disjoint writable buffers and 16-byte alignment (`requires_align16`). Audio, blur, bloom and cinema test alignment. Search relies on `cuMemAlloc`. |

**Known gaps at `6ca536e`.** Lean rejects three shipped kernels: `blur_avx512.mlw`, `add_arm64.mlw` and `search_arm64.mlw`. Those tiers rely on the front end and tests. Nine vendored files also differ from current compiler output. The [trust ledger](../docs/verification.md#shipped-packages) lists them.

To link a checked object today, build the kernel yourself with `mallow build --deny-unsafe --emit elf`.

## Overview of Stdlib Packages (6 Packages)

| # | Package | Blood Service | Domain | Kernels | Tiers | One-Liner Blood DI |
| ---: | --- | --- | --- | ---: | --- | --- |
| 1 | [`pkg/bytes`](bytes/) | `mallow_bytes.Bytes` | Bytewise slice arithmetic | 1 | AVX-512, AVX2, Base x86-64, ARM64 + Scalar | `provide { mallow_bytes.Bytes.Auto }` |
| 2 | [`pkg/search`](search/README.md) | `mallow_search.Search` | Byte & literal search | 4 (+3 PTX) | PTX GPU, AVX-512, AVX2, Base x86-64, ARM64 + Scalar | `provide { mallow_search.Search.Auto }` |
| 3 | [`pkg/audio`](audio/README.md) | `mallow_audio.AudioDsp` | `f32` audio mixing, clip, RMS, FIR | 5 (+5 PTX) | PTX GPU, AVX-512, AVX2+FMA3, Base AVX1 Scalar + Scalar | `provide { mallow_audio.AudioDsp.Auto }` |
| 4 | [`pkg/blur`](blur/README.md) | `mallow_blur.BlurRgba` | `RGBA f32` separable Gaussian blur | 4 (+2 PTX) | PTX GPU, AVX-512, AVX2+FMA3, Base AVX1 Scalar + Scalar | `provide { mallow_blur.BlurRgba.Auto }` |
| 5 | [`pkg/bloom`](bloom/README.md) | `mallow_bloom.BloomRgba` | `RGBA f32` Moffat-PSF & Dual-Kawase bloom | 5 (+5 PTX) | PTX GPU, AVX-512, AVX2+FMA3, Base AVX1 Scalar + Scalar | `provide { mallow_bloom.BloomRgba.Auto }` |
| 6 | [`pkg/cinema`](cinema/README.md) | `mallow_cinema.Cinema` | CinemaGrade sRGB/vignette/grain + OCIO AgX | 4 (+7 PTX) | Resident-VRAM PTX GPU, AVX-512, AVX2+FMA3, Base AVX1 + Scalar | `provide { mallow_cinema.Cinema.Auto }` |

---

### 1. `pkg/bytes` (`mallow_bytes` v0.2.0)

Modulo-256 bytewise slice addition (`dst[i] = (dst[i] + src[i]) mod 256`; disjoint buffers; shorter `src` leaves `dst` unchanged).

| Tier | Source | Target | Verification |
| --- | --- | --- | --- |
| **AVX-512** | `add_avx512.mlw` | `x86_64(+avx512f, +avx512bw, +bmi2)` | 0 unsafe, 6/6 bounds proved, 0B stack. Source builds as a Lean-checked ELF64 object |
| **AVX2** | `add_avx2.mlw` | `x86_64(+avx2)` | 0 unsafe, 21/21 bounds proved, 0B stack. Source builds as a Lean-checked ELF64 object |
| **Baseline x86-64** | `add_base.mlw` | `x86_64` (zero AVX/BMI2) | 0 unsafe, 15/15 bounds proved, 0B stack. Source builds as a Lean-checked ELF64 object |
| **ARM64** | `add_arm64.mlw` | `arm64` | 0 unsafe, 3/3 bounds proved, 0B stack. **Front end only:** Lean rejects this kernel as of `6ca536e`. QEMU runs were manual and are not in the test suite |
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

| Tier | Source | Bounds Proved (Front End) | Measured `fir_convolve` (4096×256) | Measured `clip_f32` (1M f32) |
| --- | --- | ---: | ---: | ---: |
| **AVX-512** | `audio_avx512.mlw` | **95/95 (100%)** | **14.2 µs** | **64.0 µs** |
| **AVX2+FMA3** | `audio_avx2.mlw` | **108/108 (100%)** | 25.2 µs | 65.1 µs |
| **PTX GPU** | `audio_ptx_{mix,duck,clip,rms,fir}.mlw` | **24/24 (100%)** | Zero-`-lcuda` `dlopen("libcuda.so.1")` | Bit-exact vs AVX-512 |
| **Base (AVX1 Scalar)** | `audio_base.mlw` | **53/53 (100%)** | 211.2 µs | 1747.4 µs |
| **C11 / Blood Scalar** | `vendor/dispatch.c` / `src/scalar.blood` | Safe | Pre-AVX x86-64 / portable fallback | — |

```blood
provide { mallow_audio.AudioDsp.Auto } {
    mallow_audio.AudioDsp.mix_scaled(mut dst, src, 0.5f32)
}
```

### 4. `pkg/blur` (`mallow_blur` v0.2.0)

Four `RGBA f32` separable Gaussian blur kernels (`blur_h_mid`, `blur_h_mid_fma`, `blur_v_mid`, `blur_v_mid_fma`) matching Bloodshot's `layer_blur.h`. Non-FMA variants match scalar **0-ULP bit-for-bit**. See [pkg/blur/README.md](blur/README.md).

| Tier | Source | Bounds Proved (Front End) | `blur_h_exact` (1080p, r=12) | `blur_v_exact` (1080p, r=12) |
| --- | --- | ---: | ---: | ---: |
| **AVX-512** | `blur_avx512.mlw` (not yet Lean-certified) | **180/180 (100%)** | 3.72 ms | **7.90 ms** |
| **AVX2+FMA3** | `blur_avx2.mlw` | **176/176 (100%)** | **3.44 ms** | 11.29 ms |
| **PTX GPU** | `blur_ptx_{h,v}.mlw` | **12/12 (100%)** | Resident-VRAM H+V (`mw_blur_rgba_f32_gpu`) | `1.19e-7` max diff vs AVX-512 |
| **Base (AVX1 Scalar)** | `blur_base.mlw` | **36/36 (100%)** | 22.68 ms | 31.78 ms |
| **C11 / Blood Scalar** | `vendor/dispatch.c` / `src/scalar.blood` | Safe | Pre-AVX x86-64 / portable fallback | — |

```blood
provide { mallow_blur.BlurRgba.Auto } {
    mallow_blur.BlurRgba.blur_h_mid(mut dst, src, weights, r, width - r, r)
}
```

### 5. `pkg/bloom` (`mallow_bloom` v0.2.0)

Five `RGBA f32` optical bloom kernels (`psf_h_b8_row`, `psf_v_b8_row`, `psf_reduce_v_b9_row`, `blend_lerp_rgba`, `expand_tap13_row`) matching Bloodshot's `bloom.c`. See [pkg/bloom/README.md](bloom/README.md).

| Tier | Source | Bounds Proved (Front End) | `psf_h_b8` (1080p) | `reduce_v_b9` (1080p) | `expand_tap13` (1080p) |
| --- | --- | ---: | ---: | ---: | ---: |
| **AVX-512** | `bloom_avx512.mlw` | **286/286 (100%)** | **2.50 ms** | **1.68 ms** | **3.32 ms** |
| **AVX2+FMA3** | `bloom_avx2.mlw` | **307/307 (100%)** | 2.70 ms | 2.45 ms | 3.57 ms |
| **PTX GPU** | `bloom_ptx_{psf_h,psf_v,reduce_v,blend,expand13}.mlw` | **51/51 (100%)** | Resident-VRAM H+V PSF | Pyramid kernels | Bit-exact blend |
| **Base (AVX1 Scalar)** | `bloom_base.mlw` | **66/66 (100%)** | 12.34 ms | 9.14 ms | 19.89 ms |
| **C11 / Blood Scalar** | `vendor/dispatch.c` / `src/scalar.blood` | Safe | Pre-AVX x86-64 / portable fallback | — | — |

```blood
provide { mallow_bloom.BloomRgba.Auto } {
    mallow_bloom.BloomRgba.blend_lerp_rgba(mut dst, src, 0.35f32, 0.75f32)
}
```

### 6. `pkg/cinema` (`mallow_cinema` v0.1.0)

Four CinemaGrade CPU SIMD kernels (`encode_srgb`, `grade_vig_srgb`, `grain_dither_row`, `load_bgra_srgb`) across `base` / `avx2` / `avx512` + **7 resident-VRAM PTX GPU kernels** (`mw_cinema_post_bgra_gpu` and `mw_cinema_develop_plate_gpu` with exact Blender 5.2 OCIO AgX Base Rec.1886 tonemapping). Keeps full 1080p60 framebuffers resident in RTX VRAM across all 6–7 passes (single pinned upload + single pinned download). See [pkg/cinema/README.md](cinema/README.md) and [benchmarks/bloodshot/README.md](../benchmarks/bloodshot/README.md).

| Tier | Source | Bounds Proved (Front End) | Notes |
| --- | --- | ---: | --- |
| **Resident-VRAM PTX GPU** | `cinema_ptx_{load,glow_down,neg_glow,blur_h,blur_v,grade_bgra,develop_agx}.mlw` | **87/87 (100%)** | `107.94 dB` PSNR (`<= 1/255`) on `copper_relay`, `90.89 dB` on OCIO AgX 3D |
| **AVX-512** | `cinema_avx512.mlw` | **91/91 (100%)** | 16-wide ZMM + `k1` masked tails; bit-exact (`∞ dB`) vs stock Bloodshot |
| **AVX2+FMA3** | `cinema_avx2.mlw` | **78/78 (100%)** | 8-wide YMM; bit-exact (`∞ dB`) vs stock Bloodshot |
| **Base (AVX1 Scalar)** | `cinema_base.mlw` | **16/16 (100%)** | Zero AVX2/FMA/AVX-512 |
| **C11 / Blood Scalar** | `vendor/dispatch.c` / `src/scalar.blood` | Safe | Pre-AVX x86-64 / portable fallback |

```blood
provide { mallow_cinema.Cinema.Auto } {
    mallow_cinema.Cinema.grade_vig_srgb(mut dst, src, glow, gain)
}
```

## Workspace Testing

```sh
BLOOD_JOBS=2 blood check
BLOOD_JOBS=2 blood lint
BLOOD_JOBS=2 blood test
```
