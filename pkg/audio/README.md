# `mallow_audio` (`pkg/audio`)

Self-contained Mallow standard library package providing **0-`unsafe`** single-precision (`f32`) audio DSP kernels with **runtime CPU dispatch** for Blood and C11:

- `mw_audio_mix_scaled_f32` — scaled additive bus mix (`dst[i] += src[i] * gain`)
- `mw_audio_mix_ducked_f32` — sidechain-ducked additive bus mix (`dst[i] += src[i] * (env[i] * gain)`)
- `mw_audio_clip_f32` — exact IEEE-754 sample clamp (`dst[i] = min(max(src[i], lo), hi)`, 0-ULP NaN-preserving)
- `mw_audio_rms_sum_sq_f32` — RMS sum-of-squares energy (`sum(src[i] * src[i])`)
- `mw_audio_fir_convolve_f32` — direct time-domain FIR convolution (`dst[n] = sum_k src[n + k] * ir[k]`)

## Hardware tiers and verification

| Tier | Source | Target | Bounds Proved (Front End) | Stack | Verification |
| --- | --- | --- | ---: | ---: | --- |
| **AVX-512** | `audio_avx512.mlw` | `x86_64(+avx2, +fma, +bmi2, +avx512f, +avx512bw)` | **95/95 (100%)** | 0 B | 0 unsafe, 0 assumptions. Source builds as a Lean-checked ELF64 object |
| **AVX2+FMA3** | `audio_avx2.mlw` | `x86_64(+avx2, +fma, +bmi2)` | **108/108 (100%)** | 0 B | 0 unsafe, 0 assumptions. Source builds as a Lean-checked ELF64 object |
| **Base (AVX1 Scalar)** | `audio_base.mlw` | `x86_64(+avx)` (zero AVX2/FMA/BMI2/AVX-512) | **53/53 (100%)** | 0 B | 0 unsafe, 0 assumptions. Source builds as a Lean-checked ELF64 object |
| **C11 Baseline / Blood Scalar** | `vendor/dispatch.c` / `src/scalar.blood` | `-march=x86-64` / Any OS / arch / Wasm | Safe | — | Zero AVX/FMA/AVX-512; pre-AVX x86-64 & portable fallback |

> Note: Mallow's x86-64 MachCheck IR encodes scalar `f32` with VEX scalar instructions (`vmovss`/`vaddss`/`vmulss`, requiring `+avx`). `vendor/dispatch.c` (compiled at `-march=x86-64`, verified 0 AVX/FMA/AVX-512 instructions) checks `CPUID` + `XGETBV(0)` and falls back to its `-march=x86-64` SSE2 C11 scalar implementation on pre-AVX CPUs, so x86-64 CPUs without AVX never reach a VEX instruction.

### What Lean checks

- **Kernel source.** `mallow build --deny-unsafe --emit elf` checks the exact object bytes for memory safety, stack use and ABI rules. Lean does not prove that SIMD or float results are right. The tests cover that.
- **Shipped `vendor/*.s` files.** These are `--emit gas` text that your toolchain assembles, not Lean-checked objects. The assembly printer and assembler are trusted.
- **Dispatch.** `vendor/dispatch.c` is handwritten and trusted. It checks CPUID and XGETBV before it calls a SIMD tier.
- **GPU kernels.** Lean checks the PTX text for in-bounds accesses, termination and matching barriers within a workgroup. **It does not rule out data races.** `ptxas` and the CUDA driver are trusted. The proof assumes true buffer lengths, disjoint writable buffers and 16-byte alignment (`requires_align16`). `vendor/gpu_dispatch.c` handles buffer setup and checks that alignment before launch.
- **Vendored files.** As of `6ca536e`, `audio_{base,avx2,avx512}.s` and `audio_ptx_rms.ptx` differ from current compiler output.

See the [trust ledger](../../docs/verification.md) for the full list.

## Blood DI Usage (`mallow_audio.AudioDsp`)

```blood
namespace app

fn mix(mut dst: [f32], src: [f32], gain: f32) needs { mallow_audio.AudioDsp } {
    mallow_audio.AudioDsp.mix_scaled(mut dst, src, gain)
}

pub fn main() -> u8 {
    // Swap `AudioDsp.Auto` <-> `AudioDsp.Scalar` (or `Base` / `Avx2` / `Avx512`) in one line:
    provide { mallow_audio.AudioDsp.Auto } {
        let dst: Vec<f32> = [0.25f32, 0.5f32]
        let src: Vec<f32> = [1.0f32, -1.0f32]
        mix(mut dst, src, 0.5f32)
        0
    }
}
```

## Multi-Tier Timings (AMD Ryzen 9 9950X3D)

Median of 21 runs (`N = 1,048,576` floats = 4.00 MiB for streaming kernels; `4096` output samples × `256` taps for FIR):

| Kernel | Base (AVX1 Scalar) | AVX2 + FMA3 | AVX-512 (ZMM) | AVX-512 vs Base |
| --- | ---: | ---: | ---: | ---: |
| `mw_audio_mix_scaled_f32` (4 MiB) | 238.1 µs | **67.8 µs** | 72.9 µs | 3.3× (3.5× AVX2) |
| `mw_audio_mix_ducked_f32` (4 MiB) | 347.9 µs | 98.8 µs | **95.2 µs** | **3.7×** |
| `mw_audio_clip_f32` (4 MiB) | 1747.4 µs | 65.1 µs | **64.0 µs** | **27.3×** |
| `mw_audio_rms_sum_sq_f32` (4 MiB) | 104.3 µs | **31.5 µs** | 32.2 µs | 3.2× (3.3× AVX2) |
| `mw_audio_fir_convolve_f32` (4096×256) | 211.2 µs | 25.2 µs | **14.2 µs** | **14.9×** |

## Verification & Guard-Page Testing

```sh
cc -std=c11 -O2 -march=x86-64 -Wall -Wextra -Werror guard_test.c \
  vendor/dispatch.c vendor/audio_avx512.S vendor/audio_avx2.S vendor/audio_base.S vendor/abi.S \
  -lm -o /tmp/audio_guard
MALLOW_CPU_TIER=base   /tmp/audio_guard
MALLOW_CPU_TIER=avx2   /tmp/audio_guard
MALLOW_CPU_TIER=avx512 /tmp/audio_guard
MALLOW_CPU_TIER=auto   /tmp/audio_guard
```
