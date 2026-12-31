# End-to-End Bloodshot 1080p60 Full-Film Render Hill Climb (`Stock → Base → AVX2 → AVX-512 → RTX 5070 Ti PTX GPU`)

This benchmark proves how fast real, unmodified 1080p60 **Bloodshot** flagship films render end-to-end when Bloodshot's hot Linux C post-processing and optics passes are swapped out for **0-`unsafe`, 100% bounds-elided, Lean-4-certified Mallow stdlib kernels** (`pkg/cinema`, `pkg/blur`, `pkg/bloom`, `pkg/audio`) — stepping cleanly from `Stock Bloodshot` → `Mallow Base (AVX1 scalar)` → `Mallow AVX2+FMA3` → `Mallow AVX-512` → `Mallow Lean-Verified PTX GPU (RTX 5070 Ti, resident VRAM)`.

## Hardware & Methodology

- **CPU**: AMD Ryzen 9 9950X3D (16 cores / 32 threads, AVX-512F/BW/DQ/VL/VNNI/BF16, AVX2, FMA3, BMI2, F16C)
- **GPU**: NVIDIA GeForce RTX 5070 Ti (16 GiB VRAM, Blackwell `sm_120`, driver 620.85.02; zero link-time `-lcuda` — loaded lazily via `dlopen("libcuda.so.1")` with silent CPU fallback when `MALLOW_GPU=0` or no GPU is present)
- **Mallow Compiler**: Release `/home/futurepaul/.cache/mallow/mallow` (`47437e5457066387`)
- **Apples-to-Apples Guarantee**:
  - Exact same 1920×1080 @ 60fps resolution, frame count, shutter samples, codec (`--backend ffmpeg`, libx264 H.264 + AAC stereo audio), and Bloodshot thread pool (`bs_rows` across all 32 threads) for Stock vs Mallow.
  - Stock Bloodshot compiles C passes with `clang -O3 -std=c23 -march=x86-64-v3 -ffp-contract=off` (so Stock is already multi-threaded clang AVX2!).
  - Both **Render-Only** (frame evaluation + wgpu shutter + readback + CinemaGrade / optics) AND **Full E2E MP4** (including `ffmpeg` H.264/AAC encode & mux) are reported honestly.
  - Host contention note: We report **both** the **3-round interleaved median** (recorded under shared host load `loadavg ~47–54`) AND the **lower-contention single-pass stairstep** (`loadavg ~30`) so variance under CPU load is 100% transparent.

---

## Phase 1: Profiler-Driven Bottleneck Discovery (Never Guess!)

Before writing a single kernel, we instrumented Stock Bloodshot (`BS_PROF=1`) across its two official 1080p60 flagship films:

1. **`copper_relay`** (`src/examples/flagship/copper_relay.blood` — 1920×1080 @ 60fps, 150 frames, 8× Hann motion-blur shutter, `CinemaGrade.apple_dark()`, synthesized stereo audio):
   - **`cinema_post_total` (`src/linux/optics.h`) dominated 71–84% of total E2E render time**:
     - `cinema.cinema_row`: **56–62%** of total render (linear glow blend + cosine-fourth vignette + IEC 61966-2-1 sRGB polynomial + 8× `hash32` monochrome film grain & triangular dither → BGRA8)
     - `cinema.load_plane`: **7–10%** (BGRA8 → linear RGBA `f32` LUT unpack)
     - `cinema.glow_down`: **6–9%** (4×4 highlight downsample + soft-knee extract)
     - `cinema.blur_core` + `cinema.blur_tail`: **8–10%** (two separable Gaussian blurs on quarter-res glow/halation planes)
   - `read_pixels`: ~1–4%
   - Everything else (`wgpu` 8× shutter, Blood layout, audio synthesis, `ffmpeg` libx264+AAC encode/mux): ~15–25%.

2. **`mallow` 3D Hero Sequence** (`src/examples/flagship/mallow.blood`, frames `f0..f60`, 1920×1080 @ 60fps, Vulkan ray-tracing + Blender 5.2 OCIO AgX Base Rec.1886 + bloom + stereo audio):
   - **`neg_develop_total` (`src/linux/negative.c`) took 33–67% of total render** (everything outside the fixed Vulkan ray-tracing floor `neg_expose.pt_render`):
     - `neg.develop_rows`: ~80% of `neg_develop_total` (ambient + bloom/halation + vignette + OCIO AgX tonemap)
     - `neg.glow`: ~20% of `neg_develop_total` (4-tap bilinear highlight extract + core/tail Gaussian blurs)

**Decision**: Package the newly discovered CinemaGrade & OCIO AgX kernels cleanly into a dedicated **`pkg/cinema`** stdlib package (4 CPU kernels × 3 tiers + 7 resident-VRAM PTX GPU kernels), and add Lean-4 PTX GPU tiers to **`pkg/blur`** (2 PTX), **`pkg/bloom`** (5 PTX), and **`pkg/audio`** (5 PTX).

---

## Phase 2: Hill-Climb Progression & End-to-End Results

### Primary Benchmark: `copper_relay` (1920×1080 @ 60fps, 150 frames, 8× Shutter, `CinemaGrade.apple_dark()`, Audio, H.264 MP4)

#### A. 3-Round Interleaved Median (`loadavg ~47–54`, 32T Ryzen 9 9950X3D + RTX 5070 Ti)

| Tier | Full E2E MP4 (ms) | E2E FPS | E2E Speedup | Render-Only (ms) | Render-Only FPS | Render Speedup | Encode/Mux (ms) | `cinema_post_total` (ms) | Cinema Speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Stock Bloodshot** (unmodified binary) | `4,885` | `30.7` | `1.00×` | — | — | — | — | `3,480.8` | `1.00×` |
| **Stock Bloodshot** (`MALLOW_BLOODSHOT=0`) | `4,710` | `31.8` | `1.04×` | `3,894` | `38.5` | `1.00×` | `696` | `3,335.8` | `1.04×` |
| **Mallow `base`** (Lean AVX1 scalar) | `4,727` | `31.7` | `1.03×` | `3,888` | `38.6` | `1.00×` | `650` | `3,264.3` | `1.07×` |
| **Mallow `avx2`** (Lean AVX2+FMA3) | `3,924` | `38.2` | **`1.24×`** | `3,099` | `48.4` | **`1.26×`** | `661` | `2,509.3` | **`1.39×`** |
| **Mallow `avx512`** (Lean AVX-512 + `k1`) | `3,595` | `41.7` | **`1.36×`** | `2,779` | `54.0` | **`1.40×`** | `632` | `2,014.9` | **`1.73×`** |
| **Mallow `gpu`** (Lean PTX RTX 5070 Ti, resident VRAM) | **`3,159`** | **`47.5`** | **`1.55×`** | **`2,037`** | **`73.6`** | **`1.91×`** | `929` | **`867.5`** (`708.0` steady) | **`4.01×`** (`4.92×` steady) |

*(Round 1 best on `mallow_gpu`: Full E2E `2,089 ms` = `71.8 fps`, Render-Only `1,230 ms` = `122.0 fps`, `cinema_post_total = 534.4 ms` / steady GPU `402.7 ms`.)*

#### B. Lower-Contention Full-Film Stairstep (`loadavg ~30`, single pass per tier, same 150f 1080p60 film)

| Tier | Full E2E MP4 (ms) | E2E FPS | E2E Speedup | `cinema_post_total` (ms) | `cinema_row` / GPU (ms) | Per-Frame Cinema (ms/f) | Cinema Speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Stock Bloodshot** | `3,837` | `39.0` | `1.00×` | `1,897.5` | `1,245.4` | `12.65` | `1.00×` |
| **Mallow `base`** (AVX1 scalar) | `4,712` | `31.8` | `0.81×` | `2,975.6` | `2,205.5` | `19.84` | `0.64×` |
| **Mallow `avx2`** (AVX2+FMA3) | `2,357` | `63.6` | **`1.63×`** | `1,258.5` | `758.3` | `8.39` | **`1.51×`** |
| **Mallow `avx512`** (AVX-512) | `1,972` | `76.0` | **`1.95×`** | `1,099.8` | `669.1` | `7.33` | **`1.73×`** |
| **Mallow `gpu`** (RTX 5070 Ti) | **`1,390`** | **`107.9`** | **`2.76×`** | **`419.5`** (`297.8` steady) | **`297.8`** (all 7 GPU passes!) | **`1.99`** (`503 fps`!) | **`4.52×`** (**`6.37×`** steady!) |

#### C. Per-Pass `cinema_post_total` Breakdown (3-Round Interleaved Median, 150 frames)

| Pass | Stock (`MALLOW=0`) | Mallow `base` | Mallow `avx2` | Mallow `avx512` | Mallow `gpu` (RTX 5070 Ti) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `cinema.load_plane` | `430.0 ms` | `374.0 ms` | `399.9 ms` | `300.1 ms` | *(resident in VRAM)* |
| `cinema.glow_down` | `449.6 ms` | `379.4 ms` | `308.6 ms` | `237.2 ms` | *(resident in VRAM)* |
| `cinema.blur_core` | `286.2 ms` | `238.4 ms` | `197.6 ms` | `159.1 ms` | *(resident in VRAM)* |
| `cinema.blur_tail` | `213.0 ms` | `250.6 ms` | `209.6 ms` | `158.9 ms` | *(resident in VRAM)* |
| `cinema.cinema_row` | `1,865.9 ms` | `2,169.1 ms` | `1,355.9 ms` | `1,110.9 ms` | *(resident in VRAM)* |
| `cinema.mallow_gpu` (7 PTX kernels + 1× pinned HtoD/DtoH) | — | — | — | — | **`708.0 ms`** (`297.8 ms` @ low load) |
| **Total `cinema_post_total`** *(incl. ~120–160 ms one-time CUDA JIT on f0)* | **`3,335.8 ms`** | **`3,264.3 ms`** | **`2,509.3 ms`** | **`2,014.9 ms`** | **`867.5 ms`** (`419.5 ms` @ low load) |

> **Pinned Staging Win**: In standalone microbenchmarking of 150× 1080p frames (`mw_cinema_post_bgra_gpu`), `cuMemHostAlloc` pinned staging delivered **`2.352 ms/frame` (`425.3 fps`)** vs `4.868 ms/frame` (`205.4 fps`) for pageable `cuMemcpyHtoD/DtoH` — a **`2.07×` PCIe transfer speedup**!

---

### Secondary Benchmark: `mallow` 3D Ray-Traced + OCIO AgX Hero (`f0..f60`, 60 frames, 1920×1080 @ 60fps, Vulkan RT + OCIO AgX + Audio, H.264 MP4)

3-Round Interleaved Median (`loadavg ~46–60`):

| Tier | Full E2E MP4 (ms) | E2E FPS | Render-Only (ms) | Render FPS | `neg_develop_total` (ms) | `neg.mallow_gpu` (ms) | `pt_render` Vulkan RT (ms) | Develop Speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Stock Bloodshot** (unmodified) | `8,574` | `7.00` | — | — | `2,835.4` | — | `4,406.0` | `1.00×` |
| **Stock Bloodshot** (`MALLOW_BLOODSHOT=0`) | `9,546` | `6.29` | `8,324` | `7.21` | `3,323.7` | — | `4,144.7` | `0.85×` |
| **Mallow `gpu`** (RTX 5070 Ti resident-VRAM OCIO AgX) | **`7,131`** | **`8.41`** | **`6,313`** | **`9.50`** | **`1,066.5`** | **`896.4`** | `4,390.9` | **`2.66×`** (`3.16×` steady!) |

*(Amdahl's Law note: Vulkan hardware ray-tracing `neg_expose.pt_render` is a fixed ~4.39 s floor across all tiers; offloading `develop_plate` to our Lean-4 PTX resident-VRAM OCIO AgX pipeline eliminates ~65% of the entire non-RT render budget!)*

---

## Phase 3: Visual & Audio Parity Gate (Zero Cheating!)

### 1. Lossless Frame Parity (`--stills`, exact raw RGB24 comparison against Stock Bloodshot)

| Film & Comparison | Lossless PSNR | Max Pixel Error | Exact (`0/255`) | Within `<= 1/255` |
| --- | ---: | ---: | ---: | ---: |
| `copper_relay` (`f0,f30,f60,f90,f120,f149`) — **Stock vs Mallow `base`** | **`105.04 dB`** | `1 / 255` | `100.000%` | **`100.000%`** |
| `copper_relay` (`f0,f30,f60,f90,f120,f149`) — **Stock vs Mallow `avx2`** | **`∞ dB` (bit-exact)** | **`0 / 255`** | **`100.000%`** | **`100.000%`** |
| `copper_relay` (`f0,f30,f60,f90,f120,f149`) — **Stock vs Mallow `avx512`** | **`∞ dB` (bit-exact)** | **`0 / 255`** | **`100.000%`** | **`100.000%`** |
| `copper_relay` (`f0,f30,f60,f90,f120,f149`) — **Stock vs Mallow `gpu`** | **`107.94 dB`** | `1 / 255` | `100.000%` | **`100.000%`** |
| `mallow` 3D OCIO AgX (`f0,f10,f20,f29`) — **Stock vs Mallow `avx512`** | **`∞ dB` (bit-exact)** | **`0 / 255`** | **`100.000%`** | **`100.000%`** |
| `mallow` 3D OCIO AgX (`f0,f10,f20,f29`) — **Stock vs Mallow `gpu`** | **`90.89 dB`** | `1 / 255` | `99.995%` | **`100.000%`** |

### 2. Decoded E2E MP4 Parity (`ffmpeg psnr` / `ssim` + 48 kHz Stereo PCM Audio)

| Comparison (150-frame H.264/AAC MP4) | MP4 YUV PSNR | MP4 SSIM | Audio LUFS (`ebur128`) | Audio Max Sample Diff |
| --- | ---: | ---: | ---: | ---: |
| **Stock vs Mallow `avx2`** | **`∞ dB`** | **`1.000000`** | `-21.6 LUFS` (exact) | **`0.00e+00`** |
| **Stock vs Mallow `avx512`** | **`∞ dB`** | **`1.000000`** | `-21.6 LUFS` (exact) | **`0.00e+00`** |
| **Stock vs Mallow `gpu`** | **`86.41 dB`** | **`0.999998`** | `-21.6 LUFS` (exact) | **`0.00e+00`** |

*(On `MALLOW_GPU=0`, `mw_*_gpu_available()` returns `0` and all pipelines silently fall back to CPU AVX-512 with zero errors.)*

---

## Lean-4 Certification Summary (New & Upgraded Kernels)

Every `.mlw` kernel in this hill climb passed `mallow fmt --check`, `mallow check --deny-unsafe --certify-inproc --assumptions`, and offline `PATH="" MALLOW_CERT_BIN=/bin/false mallow build --deny-unsafe`:

| Package | Target | Modules | Safe Procs | Bounds Elided | `unsafe` | Trust Assumptions |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| `pkg/cinema` | x86-64 (`base`/`avx2`/`avx512`) | 3 | 12 | **185 / 185 (100%)** | `0` | `0` |
| `pkg/cinema` | PTX GPU (`target ptx`) | 7 | 7 | **87 / 87 (100%)** | `0` | `requires_align16` (checked in launcher) |
| `pkg/blur` | PTX GPU (`target ptx`) | 2 | 2 | **12 / 12 (100%)** | `0` | `requires_align16` (checked in launcher) |
| `pkg/bloom` | PTX GPU (`target ptx`) | 5 | 5 | **51 / 51 (100%)** | `0` | `requires_align16` (checked in launcher) |
| `pkg/audio` | PTX GPU (`target ptx`) | 5 | 5 | **24 / 24 (100%)** | `0` | `requires_align16` (checked in launcher) |
| **Total Added** | **x86-64 + PTX GPU** | **22** | **31** | **359 / 359 (100%)** | **`0`** | **0 unsafe / 0 CPU trust boundaries** |

## Reproduction

```sh
# 1. Verify all Mallow stdlib packages & workspace tests
BLOOD_JOBS=2 blood check && BLOOD_JOBS=2 blood lint && BLOOD_JOBS=2 blood test

# 2. Run the reproducible Bloodshot A/B harness & parity gate
./benchmarks/bloodshot/bench_bloodshot.sh
```
