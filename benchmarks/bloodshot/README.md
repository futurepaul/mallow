# End-to-End Bloodshot 1080p60 Full-Film Render Hill Climb (`Stock → Patched-Off → Base → AVX2 → AVX-512 → RTX 5070 Ti PTX GPU`)

This benchmark measures how fast real 1080p60 **Bloodshot** films render end-to-end when Bloodshot's hot Linux C post-processing and optics passes are replaced with **0-`unsafe`, 100% bounds-elided, Lean-4-certified Mallow stdlib kernels** (`pkg/cinema`, `pkg/blur`, `pkg/bloom`, `pkg/audio`) — stepping cleanly from **unmodified Stock Bloodshot** (`stock_unmodified`) → **Patched-Off fallback** (`MALLOW_BLOODSHOT=0`) → **Mallow Base** → **Mallow AVX2+FMA3** → **Mallow AVX-512** → **Mallow Lean-Verified PTX GPU (RTX 5070 Ti, resident VRAM)**.

The harness ([`bench_bloodshot.sh`](./bench_bloodshot.sh)) is generalized to time and parity-gate **any** Bloodshot film pair (`STOCK_BIN` / `MALLOW_BIN` / `FILM_NAME` / `FRAMES`), including future launch films such as `mallow_enabler`.

---

## Hardware, Binaries & Methodology

- **CPU**: AMD Ryzen 9 9950X3D (16 cores / 32 logical threads; AVX-512F/BW/DQ/VL/VNNI/BF16, AVX2, FMA3, BMI2, F16C)
- **GPU**: NVIDIA GeForce RTX 5070 Ti (16,303 MiB VRAM, Blackwell `sm_120`, driver `620.85.02`; zero link-time `-lcuda` — loaded lazily via `dlopen("libcuda.so.1")` with silent CPU fallback when `MALLOW_GPU=0` or no GPU is present)
- **OS / Toolchain**: Linux `7.3.6-15-omarchy`, `ffmpeg n9.1` (`libx264` High CRF 14 + AAC 256k stereo 48 kHz), Mallow revision `6efaa9e`
- **Executable Identity (Primary `copper_relay` Verification Run)**:
  - `STOCK_BIN` (`copper_relay_stock`, unmodified Stock Bloodshot, `MALLOW_BLOODSHOT` hook = `0`):
    - SHA-256: `3a8aca76fc21d3d1ea40775608e3b0bf9b69b4fc1715c6b6c3f46ed330df933b` (`14,434,936` bytes)
  - `MALLOW_BIN` (`copper_relay_mallow`, Mallow-linked Bloodshot, `MALLOW_BLOODSHOT` hook = `1`):
    - SHA-256: `92e0b07abcbe78c3704b3dff3d05d5db57a8d12caddaddf5ae65787aaae9881a` (`14,787,208` bytes)
  - `libmallow_bloodshot.a` (built from `6efaa9e` `pkg/{blur,bloom,audio,cinema}/vendor/` with `clang -O2 -march=x86-64`):
    - SHA-256: `ec4800156864ebc260832ddb5c75b204fd28bf05dc99dd9216d3df25c309f6d9`
  - Reference `stock_unmodified.mp4` (1920×1080 @ 60 fps, 150 frames, 48 kHz stereo audio):
    - SHA-256: `02d1b70173798be24e68aa11900fe7acf3619c250aca1c7945100c6f3e93addc`
- **Apples-to-Apples & Statistical Rigor**:
  - Exact same 1920×1080 @ 60 fps resolution, frame count, 8× Hann shutter samples, grade (`CinemaGrade.apple_dark()`), codec (`--backend ffmpeg`, libx264 H.264 + AAC stereo audio), and Bloodshot thread pool (`bs_rows` across all 32 threads).
  - Stock Bloodshot compiles C passes with `clang -O3 -std=c23 -march=x86-64-v3 -ffp-contract=off` (multi-threaded clang AVX2).
  - Every benchmark session runs **both** `stock_unmodified` (the unmodified stock binary with `MALLOW_*` unset) **and** `patched_off` (`MALLOW_BIN` with `MALLOW_BLOODSHOT=0`) alongside all Mallow tiers in **randomized interleaved rounds** (`WARMUP=1`, `ROUNDS=9`, deterministic `SEED=42`).
  - Wall-clock E2E includes full process startup, rendering, transfers, `ffmpeg` H.264/AAC encoding, muxing, and exit. Speedups report the ratio of medians with **95% paired bootstrap confidence intervals** (`10,000` resamples paired by round block).
  - All parity checks (lossless PNG stills, decoded MP4 YUV PSNR/SSIM, MP4 SHA-256 byte-identity, and decoded 48 kHz stereo PCM audio) compare every candidate tier directly against **`stock_unmodified`**.

---

## Phase 1: Profiler-Driven Bottleneck Discovery

Before writing any kernels, Stock Bloodshot (`BS_PROF=1`) was profiled on two 1080p60 flagship films:

1. **`copper_relay`** (`src/examples/flagship/copper_relay.blood` — 1920×1080 @ 60 fps, 150 frames, 8× Hann motion-blur shutter, `CinemaGrade.apple_dark()`, synthesized stereo audio):
   - **`cinema_post_total` (`src/linux/optics.h`) dominated 61–84% of total E2E render time**:
     - `cinema.cinema_row`: ~55–62% of `cinema_post_total` (linear glow blend + cosine-fourth vignette + IEC 61966-2-1 sRGB polynomial + 8× `hash32` monochrome film grain & triangular dither → BGRA8)
     - `cinema.load_plane`: ~10–16% (BGRA8 → linear RGBA `f32` LUT unpack)
     - `cinema.glow_down`: ~9–16% (4×4 highlight downsample + soft-knee extract)
     - `cinema.blur_core` + `cinema.blur_tail`: ~10–14% (two separable Gaussian blurs on quarter-res glow/halation planes)
   - Everything else (`read_pixels`, `wgpu` 8× shutter, Blood layout, audio synthesis, `ffmpeg` libx264+AAC encode/mux): ~16–39%.

2. **`mallow` 3D Hero Sequence** (`src/examples/flagship/mallow.blood`, frames `f0..f60`, 1920×1080 @ 60 fps, Vulkan ray-tracing + Blender 5.2 OCIO AgX Base Rec.1886 + bloom + stereo audio):
   - **`neg_develop_total` (`src/linux/negative.c`) took 33–67% of total render** (everything outside the fixed Vulkan ray-tracing floor `neg_expose.pt_render`):
     - `neg.develop_rows`: ~80% of `neg_develop_total` (ambient + bloom/halation + vignette + OCIO AgX tonemap)
     - `neg.glow`: ~20% of `neg_develop_total` (4-tap bilinear highlight extract + core/tail Gaussian blurs)

**Decision**: Package the CinemaGrade & OCIO AgX kernels into **`pkg/cinema`** (4 CPU kernels × 3 tiers + 7 resident-VRAM PTX GPU kernels), and add Lean-4 PTX GPU tiers to **`pkg/blur`** (2 PTX), **`pkg/bloom`** (5 PTX), and **`pkg/audio`** (5 PTX).

---

## Phase 2: Reproducible End-to-End Results (`copper_relay`, 150 frames, 1080p60)

### A. Fresh 9-Round Randomized Interleaved Session (`ROUNDS=9`, `WARMUP=1`, `SEED=42`, Shared-Host Contention `loadavg 79.8 → 64.3`)

Recorded directly by `./benchmarks/bloodshot/bench_bloodshot.sh` with full raw samples saved to `results.json`:

| Tier | Binary | Wall E2E Median (ms) | IQR (ms) | E2E FPS | E2E Speedup vs `stock_unmodified` [95% CI] | Blood E2E (ms) | Render-Only (ms) | `cinema_post_total` (ms) | Cinema Speedup vs Stock [95% CI] |
| --- | --- | ---: | ---: | ---: | --- | ---: | ---: | ---: | --- |
| **`stock_unmodified`** | `STOCK_BIN` | `19,160.2` | `4,119.6` | `7.8` | `1.00×` (baseline) | `18,923.0` | — | `11,658.4` | `1.00×` (baseline) |
| **`patched_off`** (`MALLOW_BLOODSHOT=0`) | `MALLOW_BIN` | `17,135.8` | `5,355.3` | `8.8` | `1.12× [0.71×, 1.25×]` | `16,836.0` | `13,338.0` | `11,039.7` | `1.06× [0.66×, 1.26×]` |
| **`mallow_base`** (Lean AVX1 scalar) | `MALLOW_BIN` | `21,917.6` | `11,510.5` | `6.8` | `0.87× [0.60×, 1.10×]` | `21,708.0` | `16,196.0` | `13,032.9` | `0.89× [0.48×, 1.04×]` |
| **`mallow_avx2`** (Lean AVX2+FMA3) | `MALLOW_BIN` | `16,764.6` | `5,740.3` | `8.9` | `1.14× [0.81×, 1.51×]` | `16,577.0` | `12,732.0` | `10,077.9` | `1.16× [0.66×, 1.40×]` |
| **`mallow_avx512`** (Lean AVX-512) | `MALLOW_BIN` | `16,694.6` | `2,888.2` | `9.0` | `1.15× [0.86×, 1.39×]` | `16,035.0` | `12,157.0` | `9,795.7` | `1.19× [0.78×, 1.52×]` |
| **`mallow_gpu`** (Lean PTX RTX 5070 Ti) | `MALLOW_BIN` | **`7,671.0`** | `1,312.3` | **`19.6`** | **`2.50× [1.58×, 2.83×]`** | **`7,277.0`** | **`4,363.0`** | **`2,049.3`** | **`5.69× [2.97×, 7.33×]`** |

- **Stock-vs-Off Check**: `stock_unmodified` (`19,160.2 ms`) vs `patched_off` (`17,135.8 ms`) = `1.118× [0.712×, 1.251×]` — statistically indistinguishable from `1.00×` under heavy host load, with byte-identical MP4 output.
- **Host Contention Note**: This session ran while other concurrent workloads saturated the 32-thread CPU (`loadavg 79.8 → 64.3`). Under heavy CPU oversubscription, all CPU-bound tiers experience high scheduler jitter (so CPU SIMD 95% CIs span `1.0×`), whereas `mallow_gpu` offloads all 6 post-processing passes to the RTX 5070 Ti and holds a **`2.50×` E2E win (`95% CI [1.58×, 2.83×]`, lower bound > 1.58×)** and **`5.69×` cinema-post win (`95% CI [2.97×, 7.33×]`)**. For lower-contention CPU scaling on the same binaries, see Section B below.

#### Active Kernel & Fallback State Observed (from `mallow_probe` + Runtime `BS_PROF`)

| Tier | Binary | Library Dispatch Probe (CPU / GPU) | Runtime Path Observed (`BS_PROF`) |
| --- | --- | --- | --- |
| `stock_unmodified` | `STOCK_BIN` | `stock_c` / unmodified stock C | Unmodified C (`150f` `cinema_post_total`, `0` GPU) |
| `patched_off` | `MALLOW_BIN` | `stock_c` / `MALLOW_BLOODSHOT=0` (stock C) | C fallback `MALLOW_BLOODSHOT=0` (`150f`, `0` GPU) |
| `mallow_base` | `MALLOW_BIN` | `base` / CPU `base` (`MALLOW_GPU=0`) | Mallow CPU `base` (`150` row calls, `0` GPU) |
| `mallow_avx2` | `MALLOW_BIN` | `avx2` / CPU `avx2` (`MALLOW_GPU=0`) | Mallow CPU `avx2` (`150` row calls, `0` GPU) |
| `mallow_avx512` | `MALLOW_BIN` | `avx512` / CPU `avx512` (`MALLOW_GPU=0`) | Mallow CPU `avx512` (`150` row calls, `0` GPU) |
| `mallow_gpu` | `MALLOW_BIN` | `avx512` / PTX GPU (`NVIDIA GeForce RTX 5070 Ti`) | PTX GPU active (`150` GPU calls, `0` CPU `cinema_row`) |

#### Per-Pass `BS_PROF` Median Breakdown (9-Round Interleaved Medians, 150 frames, `loadavg 64–80`)

| Pass | `stock_unmodified` | `patched_off` | `mallow_base` | `mallow_avx2` | `mallow_avx512` | `mallow_gpu` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `read_pixels` | `913.4 ms` | `995.7 ms` | `870.3 ms` | `873.6 ms` | `971.1 ms` | `899.5 ms` |
| `cinema.load_plane` | `1,901.2 ms` | `1,758.3 ms` | `1,822.5 ms` | `1,536.9 ms` | `1,709.7 ms` | *(resident in VRAM)* |
| `cinema.glow_down` | `1,820.5 ms` | `1,565.0 ms` | `1,723.6 ms` | `1,417.2 ms` | `1,774.4 ms` | *(resident in VRAM)* |
| `cinema.blur_core` | `800.6 ms` | `808.0 ms` | `857.3 ms` | `800.7 ms` | `732.5 ms` | *(resident in VRAM)* |
| `cinema.blur_tail` | `722.1 ms` | `687.6 ms` | `945.6 ms` | `615.5 ms` | `666.6 ms` | *(resident in VRAM)* |
| `cinema.cinema_row` | `6,382.6 ms` | `6,235.8 ms` | `7,391.4 ms` | `5,302.3 ms` | `5,069.0 ms` | *(resident in VRAM)* |
| `cinema.mallow_gpu` (6 PTX passes + pinned HtoD/DtoH) | — | — | — | — | — | **`1,614.8 ms`** |
| **Total `cinema_post_total`** | **`11,658.4 ms`** | **`11,039.7 ms`** | **`13,032.9 ms`** | **`10,077.9 ms`** | **`9,795.7 ms`** | **`2,049.3 ms`** |

#### Fresh `6efaa9e` Kernel Rebuild Check (5 Randomized Interleaved Rounds vs Pre-Staged Binary)

Rebuilding `libmallow_bloodshot.a` from `6efaa9e`'s vendored Lean-certified `mallow pack` objects (which include `f235f2c` shared x86-64 register allocation) and linking a staged `copper_relay_mallow_6efaa9e` (`sha256: d85362aeb5a42f608b0f29eeeca60865b68afc70a77a9f7a36e57205f2515c9d`) against the Dec 30 binary in 5 randomized interleaved rounds (under heavy load) showed:
- **`mallow_avx512`**: `6efaa9e` beat Dec 30 in 4/5 rounds (`21,826.6 ms` vs `22,780.5 ms` Wall E2E; `12,841.2 ms` vs `13,547.5 ms` `cinema_post_total`, ~4–5% faster) with identical byte-exact MP4 output.
- **`mallow_avx2`**: Dec 30 remained faster under contention (`19,913.8 ms` vs `24,237.2 ms` Wall E2E; `12,548.2 ms` vs `15,624.8 ms` `cinema_post_total`).

---

### B. Historical Lower-Contention Reference Sessions (Same `copper_relay` Binaries)

For reference on CPU SIMD scaling when the 32-thread host is less saturated:

#### 1. 3-Round Interleaved Median (`loadavg ~47–54`, 32T Ryzen 9 9950X3D + RTX 5070 Ti)

| Tier | Full E2E MP4 (ms) | E2E FPS | E2E Speedup | Render-Only (ms) | Render-Only FPS | `cinema_post_total` (ms) | Cinema Speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Stock Bloodshot** (unmodified binary) | `4,885` | `30.7` | `1.00×` | — | — | `3,480.8` | `1.00×` |
| **Patched-Off** (`MALLOW_BLOODSHOT=0`) | `4,710` | `31.8` | `1.04×` | `3,894` | `38.5` | `3,335.8` | `1.04×` |
| **Mallow `base`** (Lean AVX1 scalar) | `4,727` | `31.7` | `1.03×` | `3,888` | `38.6` | `3,264.3` | `1.07×` |
| **Mallow `avx2`** (Lean AVX2+FMA3) | `3,924` | `38.2` | **`1.24×`** | `3,099` | `48.4` | `2,509.3` | **`1.39×`** |
| **Mallow `avx512`** (Lean AVX-512 + `k1`) | `3,595` | `41.7` | **`1.36×`** | `2,779` | `54.0` | `2,014.9` | **`1.73×`** |
| **Mallow `gpu`** (Lean PTX RTX 5070 Ti) | **`3,159`** | **`47.5`** | **`1.55×`** | **`2,037`** | **`73.6`** | **`867.5`** (`708.0` steady) | **`4.01×`** (`4.92×` steady) |

#### 2. Lower-Contention Full-Film Stairstep (`loadavg ~30`, single pass per tier, same 150f 1080p60 film)

| Tier | Full E2E MP4 (ms) | E2E FPS | E2E Speedup | `cinema_post_total` (ms) | Per-Frame Cinema (ms/f) | Cinema Speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| **Stock Bloodshot** | `3,837` | `39.0` | `1.00×` | `1,897.5` | `12.65` | `1.00×` |
| **Mallow `base`** (AVX1 scalar) | `4,712` | `31.8` | `0.81×` | `2,975.6` | `19.84` | `0.64×` |
| **Mallow `avx2`** (AVX2+FMA3) | `2,357` | `63.6` | **`1.63×`** | `1,258.5` | `8.39` | **`1.51×`** |
| **Mallow `avx512`** (AVX-512) | `1,972` | `76.0` | **`1.95×`** | `1,099.8` | `7.33` | **`1.73×`** |
| **Mallow `gpu`** (RTX 5070 Ti) | **`1,390`** | **`107.9`** | **`2.76×`** | **`419.5`** (`297.8` steady) | **`1.99`** (`503 fps`!) | **`4.52×`** (**`6.37×`** steady!) |

> **Pinned Staging Win**: In standalone microbenchmarking of 150× 1080p frames (`mw_cinema_post_bgra_gpu`), `cuMemHostAlloc` pinned staging delivered **`2.352 ms/frame` (`425.3 fps`)** vs `4.868 ms/frame` (`205.4 fps`) for pageable `cuMemcpyHtoD/DtoH` — a **`2.07×` PCIe transfer speedup**.

---

### C. Secondary Benchmark: `mallow` 3D Ray-Traced + OCIO AgX Hero (`f0..f60`, 60 frames, 1920×1080 @ 60 fps)

3-Round Interleaved Median (`loadavg ~46–60`):

| Tier | Full E2E MP4 (ms) | E2E FPS | Render-Only (ms) | Render FPS | `neg_develop_total` (ms) | `neg.mallow_gpu` (ms) | `pt_render` Vulkan RT (ms) | Develop Speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Stock Bloodshot** (unmodified) | `8,574` | `7.00` | — | — | `2,835.4` | — | `4,406.0` | `1.00×` |
| **Patched-Off** (`MALLOW_BLOODSHOT=0`) | `9,546` | `6.29` | `8,324` | `7.21` | `3,323.7` | — | `4,144.7` | `0.85×` |
| **Mallow `gpu`** (RTX 5070 Ti resident-VRAM OCIO AgX) | **`7,131`** | **`8.41`** | **`6,313`** | **`9.50`** | **`1,066.5`** | **`896.4`** | `4,390.9` | **`2.66×`** (`3.16×` steady!) |

*(Amdahl's Law note: Vulkan hardware ray-tracing `neg_expose.pt_render` is a fixed ~4.39 s floor across all tiers; offloading `develop_plate` to the Lean-4 PTX resident-VRAM OCIO AgX pipeline eliminates ~65% of the non-RT render budget.)*

---

## Phase 3: Visual & Audio Parity Gate (Verified Against `stock_unmodified`)

Every parity check below is executed automatically inside [`bench_bloodshot.sh`](./bench_bloodshot.sh) against **`stock_unmodified`** (`copper_relay_stock`, NOT `patched_off`).

### 1. Lossless PNG Frame Parity (`--stills`, `f0,f30,f60,f90,f120,f149`, raw RGB24)

| Film & Comparison | Lossless PSNR | Max Pixel Error | Exact (`0/255`) | Within `<= 1/255` |
| --- | ---: | ---: | ---: | ---: |
| `copper_relay` — **`stock_unmodified` vs `patched_off`** | **`∞ dB` (bit-exact)** | **`0 / 255`** | **`100.0000%`** | **`100.000%`** |
| `copper_relay` — **`stock_unmodified` vs `mallow_base`** | `105.04 dB` | `1 / 255` | `99.9998%` | **`100.000%`** |
| `copper_relay` — **`stock_unmodified` vs `mallow_avx2`** | **`∞ dB` (bit-exact)** | **`0 / 255`** | **`100.0000%`** | **`100.000%`** |
| `copper_relay` — **`stock_unmodified` vs `mallow_avx512`** | **`∞ dB` (bit-exact)** | **`0 / 255`** | **`100.0000%`** | **`100.000%`** |
| `copper_relay` — **`stock_unmodified` vs `mallow_gpu`** | `107.94 dB` | `1 / 255` | `99.9999%` | **`100.000%`** |
| `mallow` 3D OCIO AgX (`f0,f10,f20,f29`) — **Stock vs `avx512`** | **`∞ dB` (bit-exact)** | **`0 / 255`** | **`100.0000%`** | **`100.000%`** |
| `mallow` 3D OCIO AgX (`f0,f10,f20,f29`) — **Stock vs `gpu`** | `90.89 dB` | `1 / 255` | `99.995%` | **`100.000%`** |

### 2. Full Decoded E2E MP4 Parity (`ffmpeg psnr` / `ssim` + 48 kHz Stereo PCM Audio, 150 frames / 240,000 samples)

| Comparison (150-frame 1080p60 H.264/AAC MP4 vs `stock_unmodified.mp4`) | MP4 Container Bytes | Decoded YUV PSNR | Decoded YUV SSIM | Audio LUFS (`ebur128`) | 48 kHz PCM Max Sample Delta |
| --- | --- | ---: | ---: | ---: | ---: |
| **`stock_unmodified` vs `patched_off`** | **SHA-256 byte-exact** | **`∞ dB`** | **`1.000000`** | `-21.6 LUFS` | **`0.00e+00`** |
| **`stock_unmodified` vs `mallow_base`** | diff (`1/255` scalar FMA rounding) | `56.61 dB` | `0.998094` | `-21.6 LUFS` | **`0.00e+00`** |
| **`stock_unmodified` vs `mallow_avx2`** | **SHA-256 byte-exact** | **`∞ dB`** | **`1.000000`** | `-21.6 LUFS` | **`0.00e+00`** |
| **`stock_unmodified` vs `mallow_avx512`** | **SHA-256 byte-exact** | **`∞ dB`** | **`1.000000`** | `-21.6 LUFS` | **`0.00e+00`** |
| **`stock_unmodified` vs `mallow_gpu`** | diff (`1/255` GPU FMA rounding) | **`86.41 dB`** | **`0.999998`** | `-21.6 LUFS` | **`0.00e+00`** |

*(On `MALLOW_GPU=0`, `mw_cinema_gpu_available()` returns `0` and all pipelines silently fall back to CPU AVX-512 with zero errors. Use `mallow_avx512` or `mallow_avx2` when bit-exact / SHA-256-identical MP4 output is required; report `mallow_gpu` separately with its `86.41 dB` / `0.999998` SSIM contract.)*

---

## Lean-4 Certification Summary

| Package | Target | Modules | Safe Procs | Bounds Elided | `unsafe` | Trust Assumptions |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| `pkg/cinema` | x86-64 (`base`/`avx2`/`avx512`) | 3 | 12 | **185 / 185 (100%)** | `0` | `0` |
| `pkg/cinema` | PTX GPU (`target ptx`) | 7 | 7 | **87 / 87 (100%)** | `0` | `requires_align16` (checked in launcher) |
| `pkg/blur` | PTX GPU (`target ptx`) | 2 | 2 | **12 / 12 (100%)** | `0` | `requires_align16` (checked in launcher) |
| `pkg/bloom` | PTX GPU (`target ptx`) | 5 | 5 | **51 / 51 (100%)** | `0` | `requires_align16` (checked in launcher) |
| `pkg/audio` | PTX GPU (`target ptx`) | 5 | 5 | **24 / 24 (100%)** | `0` | `requires_align16` (checked in launcher) |
| **Total Added** | **x86-64 + PTX GPU** | **22** | **31** | **359 / 359 (100%)** | **`0`** | **0 unsafe / 0 CPU trust boundaries** |

---

## Exact Replay Commands

```sh
# 1. Default copper_relay replay (5 randomized interleaved rounds + stills + MP4 YUV/PCM parity)
./benchmarks/bloodshot/bench_bloodshot.sh

# 2. Reproduce the 9-round verified copper_relay session (or 15 rounds for publication)
ROUNDS=9 WARMUP=1 SEED=42 \
  STOCK_BIN="$HOME/.cache/bloodshot-hillclimb/copper_relay_stock" \
  MALLOW_BIN="$HOME/.cache/bloodshot-hillclimb/copper_relay_mallow" \
  OUT_DIR="$HOME/.cache/bloodshot-hillclimb/repro_g3/copper_relay_9r" \
  ./benchmarks/bloodshot/bench_bloodshot.sh

# 3. Time & parity-verify ANY Bloodshot film pair (e.g. the launch film mallow_enabler)
FILM_NAME=mallow_enabler \
  STOCK_BIN=/path/to/mallow_enabler_stock \
  MALLOW_BIN=/path/to/mallow_enabler_mallow \
  FRAMES=auto \
  STILL_FRAMES=f0,f30,f60,f90,f120,f149 \
  ROUNDS=15 WARMUP=1 SEED=42 \
  ./benchmarks/bloodshot/bench_bloodshot.sh
```
