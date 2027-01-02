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
| **NVIDIA PTX GPU** | `audio_ptx_{mix,duck,clip,rms,fir}.mlw` | `ptx` | **24/24 (100%)** | 0 B | Lean-certified PTX, CFG-TV 1/1 per kernel |
| **AVX-512** | `audio_avx512.mlw` | `x86_64(+avx2, +fma, +bmi2, +avx512f, +avx512bw)` | **95/95 (100%)** | 0 B | 0 unsafe, 0 assumptions. Ships as Lean-checked bytes |
| **AVX2+FMA3** | `audio_avx2.mlw` | `x86_64(+avx2, +fma, +bmi2)` | **108/108 (100%)** | 0 B | 0 unsafe, 0 assumptions. Ships as Lean-checked bytes |
| **Base (SSE2 Scalar)** | `audio_base.mlw` | `x86_64` (zero AVX/FMA/BMI2) | **53/53 (100%)** | 0 B | 0 unsafe, 0 assumptions. Ships as Lean-checked bytes |
| **C11 Baseline / Blood Scalar** | `vendor/api.c` / `src/scalar.blood` | Any OS / arch / Wasm | Not proved | — | Portable fallback, and the reference in tests |

### What Lean checks

- **Kernel code.** `mallow pack` certifies every CPU tier and every GPU kernel in process and refuses to write anything if one fails. Lean checks the exact machine code for memory safety, stack use and ABI rules.
- **Translation.** For compared procedures, [CFG-TV](../../docs/verification.md#translation-validation-cfg-tv-and-return-values) checks scalar control flow, supported native integer SIMD and scalar IEEE-754 operations against IR. Guard and differential tests compare results with a reference, including packed floating-point SIMD and any approximate GPU math.
- **Shipped `vendor/audio_*.S` files.** Each one spells out the bytes of a Lean-checked object as `.byte` data, so no instruction is re-encoded. The assembler still builds the object file around them. `build_pack.sh` compares the assembled `.text` with the archive.
- **CPU dispatch.** `vendor/audio_pack_dispatch.c` is generated. It checks CPUID and XGETBV before it calls a SIMD tier. It also references an ABI fingerprint from each tier, so a kernel rebuilt with another signature fails to link. The generator is tested, not proved.
- **GPU kernels.** Lean checks the PTX text for in-bounds accesses, termination and matching barriers within a workgroup. [`Core/RaceFree.lean`](../../lean/MallowCert/Core/RaceFree.lean) rules out global write/write and read/write races for statically separated accesses and shared-memory races within each barrier epoch. `ptxas` and the CUDA driver are trusted.
- **[Launch scope](../../docs/verification.md#write-and-read-write-races).** Clip and FIR cover non-wrapping grids, mix and duck cover up to three workgroups, and RMS reports per-goal witnesses only. The host must supply true lengths, disjoint writable buffers and 16-byte alignment. Respect the reported limits and use `verify --launch` for a concrete grid outside that scope.
- **GPU launcher.** `vendor/gpu_dispatch.c` is handwritten and trusted. It uploads buffers and launches the kernels.

### 16-byte alignment on the GPU

The mix, duck and RMS kernels read their buffers 16 bytes at a time, and such a read needs a 16-byte aligned address. `mallow pack` infers this from the kernel and calls it `requires_align16`. There are two checks:

- For the `mw_audio_*_auto` functions (`AudioDsp.Gpu` in Blood), the generated dispatcher tests the host pointers before it calls the GPU runner. If one is misaligned, the call runs on the CPU.
- `vendor/gpu_dispatch.c` tests the device pointers before every launch. If the test fails, `_auto` uses the CPU and `_gpu` returns 0.

Clip and FIR read one sample at a time, so any address will do.

See the [trust ledger](../../docs/verification.md) for the full list.

## Blood DI Usage (`mallow_audio.AudioDsp`)

```blood
namespace app

fn mix(mut dst: [f32], src: [f32], gain: f32) needs { mallow_audio.AudioDsp } {
    mallow_audio.AudioDsp.mix_scaled(mut dst, src, gain)
}

pub fn main() -> u8 {
    // Swap `AudioDsp.Auto` <-> `AudioDsp.Scalar` (or `Gpu` / `Base` / `Avx2` / `Avx512`) in one line:
    provide { mallow_audio.AudioDsp.Auto } {
        let dst: Vec<f32> = [0.25f32, 0.5f32]
        let src: Vec<f32> = [1.0f32, -1.0f32]
        mix(mut dst, src, 0.5f32)
        0
    }
}
```

## Multi-Tier Timings (AMD Ryzen 9 9950X3D)

Median of 21 runs (`N = 1,048,576` floats = 4.00 MiB for streaming kernels; `4096` output samples × `256` taps for FIR). These runs predate `mallow pack`: they used compiler assembly text, the handwritten dispatcher and an AVX1 base tier. They have not been repeated:

| Kernel | Base (AVX1 Scalar, replaced) | AVX2 + FMA3 | AVX-512 (ZMM) | AVX-512 vs Base |
| --- | ---: | ---: | ---: | ---: |
| `mw_audio_mix_scaled_f32` (4 MiB) | 238.1 µs | **67.8 µs** | 72.9 µs | 3.3× (3.5× AVX2) |
| `mw_audio_mix_ducked_f32` (4 MiB) | 347.9 µs | 98.8 µs | **95.2 µs** | **3.7×** |
| `mw_audio_clip_f32` (4 MiB) | 1747.4 µs | 65.1 µs | **64.0 µs** | **27.3×** |
| `mw_audio_rms_sum_sq_f32` (4 MiB) | 104.3 µs | **31.5 µs** | 32.2 µs | 3.2× (3.3× AVX2) |
| `mw_audio_fir_convolve_f32` (4096×256) | 211.2 µs | 25.2 µs | **14.2 µs** | **14.9×** |

## Building and checking

`blood build` and `blood test` need no extra step. They compile the sources in `vendor/`.

Run `build_pack.sh` after you change a `.mlw` kernel, `pack.tiers` or the compiler:

```sh
scripts/build.sh                      # from the repository root: builds target/mallow
pkg/audio/build_pack.sh              # check only: fails if vendor/ is stale
pkg/audio/build_pack.sh --update     # replace the generated files in vendor/
pkg/audio/build_pack.sh --update /tmp/audio_pack  # also keep the Lean-checked archive
```

Set `MALLOW` to use another compiler binary. The script:

1. certifies every kernel and builds `libaudio_pack.a`
2. compares the generated files with `vendor/`
3. assembles `vendor/*.S` and compares the machine code with the archive
4. runs `guard_test.c` at every CPU tier, linked with the archive and then with `vendor/`: 3,000 guard-page calls per run, plus the `_auto` functions at 64 combinations of buffer offsets, on the GPU if there is one

Archives are never committed.

| File | Written by |
| --- | --- |
| `vendor/audio_{base,avx2,avx512}.S`, `vendor/audio_ptx_*.ptx` | `mallow pack` |
| `vendor/audio_pack.h`, `vendor/audio_pack_dispatch.c` | `mallow pack` |
| `vendor/audio_ptx_embed.h` | `build_pack.sh`, from the `.ptx` files |
| `pack.tiers` | hand: one `--tier` argument per line |
| `vendor/api.c` | hand: public C functions, scalar C fallback, GPU runners for the dispatcher |
| `vendor/gpu_dispatch.c` | hand: CUDA loading, buffers and launches |
| `src/*.blood`, `include/mallow_audio.h` | hand |
