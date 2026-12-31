# `pkg/cinema` (`mallow_cinema`)

Lean-4-certified multi-tier CinemaGrade post-processing & film-development kernels for real-time 1080p60+ video pipelines (CPU `scalar` / `base` / `avx2` / `avx512` + resident-VRAM NVIDIA PTX GPU).

## Hardware Tiers (Zero-`SIGILL`, Zero-`-lcuda`)

| Tier | Backend | Verification | Notes |
| --- | --- | --- | --- |
| `scalar` | Portable C11 / Pure Blood | Baseline `-march=x86-64` | Runs on any OS/arch/Wasm |
| `base` | Lean-4 MachCheck x86-64 (`+avx` scalar) | `0 unsafe`, `0 assumptions`, `16/16` bounds elided | Zero AVX2/FMA/AVX-512 |
| `avx2` | Lean-4 MachCheck x86-64 (`+avx2 +fma +bmi2`) | `0 unsafe`, `0 assumptions`, `78/78` bounds elided | 8-wide YMM sRGB, grain/dither |
| `avx512` | Lean-4 MachCheck x86-64 (`+avx512f +avx512bw`) | `0 unsafe`, `0 assumptions`, `91/91` bounds elided | 16-wide ZMM + `k1` masked tails |
| `gpu` | Lean-4 PTX (`PTP1`) via lazy `dlopen("libcuda.so.1")` | `0 unsafe`, 7 PTX kernels (`100%` bounds elided) | Resident-VRAM pipeline (1 upload + 1 download per frame); silent CPU fallback on `MALLOW_GPU=0` or no GPU |

## CPU Kernels (`cinema_{base,avx2,avx512}.mlw`)

- `mw_cinema_encode_srgb_f32`: Vectorized IEC 61966-2-1 linear → sRGB polynomial fit (`sqrt(sqrt(c))` + degree-7 Horner + branchless IEEE-754 threshold mask, `< 7e-7` error).
- `mw_cinema_grade_vig_srgb_f32`: Fused `(src + glow) * gain` + linear → sRGB encode in one SIMD pass.
- `mw_cinema_grain_dither_row_f32`: 8-wide (AVX2) / 16-wide (AVX-512) `hash32` monochrome film grain + triangular dither row generator.
- `mw_cinema_load_bgra_srgb_f32`: Unrolled BGRA8 → linear RGBA `f32` LUT unpack.

## Resident-VRAM PTX GPU Pipelines (`cinema_ptx_*.mlw`)

1. **`mw_cinema_post_bgra_gpu`**: Keeps the entire 1080p60 frame resident in VRAM across 7 Lean-4 PTX kernels (single HtoD upload + single DtoH download):
   - `mw_gpu_cinema_load_bgra_f32` → `mw_gpu_cinema_glow_down4x4_f32` → `mw_gpu_cinema_blur_{h,v}_rgba_f32` (core & tail) → `mw_gpu_cinema_grade_store_bgra_u32` (CA + ambient + bloom + halation + cosine-fourth vignette + sRGB + grain + dither → BGRA8).
2. **`mw_cinema_develop_plate_gpu`**: Resident-VRAM linear 3D plate development with exact Blender 5.2 OCIO AgX Base Rec.1886 tonemapping:
   - `mw_gpu_cinema_neg_glow_down4x4_f32` → `mw_gpu_cinema_blur_{h,v}_rgba_f32` (core & tail) → `mw_gpu_cinema_develop_agx_f32`.
