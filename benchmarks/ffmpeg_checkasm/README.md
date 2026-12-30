# FFmpeg `checkasm` Benchmark Suite

Eight Lean-4 byte-verified x86-64 DSP kernels written in Mallow (`.mlw`) and tested directly inside upstream FFmpeg's unmodified `checkasm` harness across three DSP suites:

- **PNG DSP (`mw_pngdsp.mlw`)**: `add_bytes_l2`, `add_paeth_prediction`
- **Audio DSP (`mw_audiodsp.mlw`, 100% of `AudioDSPContext`)**: `scalarproduct_int16`, `vector_clip_int32`, `vector_clipf`
- **Lossless Video DSP (`mw_llviddsp.mlw`)**: `add_bytes`, `add_left_pred`, `add_median_pred`

Kernels are compiled directly to relocatable ELF64 `.o` files by the single-binary `mallow` compiler with an empty `PATH` and `MALLOW_CERT_BIN=/bin/false` (mandatory in-process Lean 4 `MachCheck` + object-byte verification, zero external assembler). A thin C adapter (`mw_ffmpeg_wrap.c`, zero DSP arithmetic) intercepts the upstream FFmpeg symbols via GNU `ld --wrap=<sym>` and verifies symbol wiring with `nm`.

## Files

| File | Role |
|------|------|
| `mw_pngdsp.mlw` | `mw_png_add_bytes_l2` (AVX-512 + `k`-masked tail) and `mw_png_add_paeth_prediction` (128-bit VEX SIMD + bounds-elided scalar tail) |
| `mw_audiodsp.mlw` | `mw_audio_scalarproduct_int16`, `mw_audio_vector_clip_int32`, `mw_audio_vector_clipf` (4× unrolled AVX-512 + `k`-masked tails) |
| `mw_llviddsp.mlw` | `mw_llvid_add_bytes` (AVX-512 + `k`-masked tail), `mw_llvid_add_left_pred` (2× unrolled AVX2 Sklansky prefix sum), `mw_llvid_add_median_pred` (bounds-elided scalar) |
| `mw_ffmpeg_wrap.c` | Minimal `--wrap=ff_*` C ABI adapter unpacking FFmpeg arguments into Mallow `(ptr, len)` slices |
| `bench_ffmpeg.sh` | End-to-end format, lint, Lean-4 certification, `PATH=""` ELF64 build, link, `nm` audit, correctness check, and `checkasm --bench` runner |

## Verification Summary

All three modules are checked with `mallow fmt --check`, `mallow lint`, `mallow check --deny-unsafe --certify-inproc --assumptions`, and built with `PATH="" MALLOW_CERT_BIN=/bin/false mallow build --deny-unsafe --emit elf`:

| File | Exported Kernels | Bounds Elided | Unsafe | Assumptions | Max Local Stack | Lean 4 `MachCheck` | Direct ELF64 `.o` |
|------|------------------|---------------|--------|-------------|-----------------|--------------------|-------------------|
| `mw_pngdsp.mlw` | 2 (`mw_png_add_bytes_l2`, `mw_png_add_paeth_prediction`) | 47 / 47 (100%) | 0 | 0 | 0 B | **LEAN CERTIFIED** | 2,887 B |
| `mw_audiodsp.mlw` | 3 (`mw_audio_scalarproduct_int16`, `mw_audio_vector_clip_int32`, `mw_audio_vector_clipf`) | 44 / 44 (100%) | 0 | 0 | 0 B | **LEAN CERTIFIED** | 2,104 B |
| `mw_llviddsp.mlw` | 3 (`mw_llvid_add_bytes`, `mw_llvid_add_left_pred`, `mw_llvid_add_median_pred`) | 46 / 46 (100%) | 0 | 0 | 0 B | **LEAN CERTIFIED** | 2,570 B |
| **Total** | **8 kernels** | **137 / 137 (100%)** | **0** | **0** | **0 B** | **8 / 8 Certified** | **7,561 B total** |

- **Upstream FFmpeg `checkasm` Correctness:** **22 / 22 PASS** on seeds **`12345`**, **`42`**, and **`99999`** (`png`: 7/7, `audiodsp`: 5/5, `llviddsp`: 10/10) — zero bit-exact or ULP mismatches, zero register clobbers, zero guard-canary overwrites.
- **Zero scalar tail loops on masked AVX-512 kernels:** `mw_png_add_bytes_l2`, `mw_audio_vector_clip_int32`, `mw_audio_vector_clipf`, and `mw_llvid_add_bytes` emit 0 B stack, 0 callee-saved pushes, and a single Lean-proved fault-suppressing `bzhi` + `kmov` + `{k1}{z}/{k1}` tail. (`mw_audio_scalarproduct_int16` uses 0 B local stack and saves one callee-saved register `rbx` for its scalar fallback tail.)

---

## Performance Results (AMD Ryzen 9 9950X3D, Zen 5)

**Timing source:** Upstream FFmpeg `checkasm --bench` (`x86 rdtsc`, 1000 µs/function, seed `12345`, lower is better).  
**Speedup** = `FFmpeg NASM (cyc) / Mallow (cyc)` (`> 1.00×` means Mallow is faster).

To keep comparisons honest, we separate **same-width (apples-to-apples)** kernels from kernels that also benefit from **widening to 512-bit AVX-512** over upstream 128-bit SSE/SSE2/SSE4 or 256-bit AVX2 NASM.

### 1. Apples-to-Apples: Same Vector Width (AVX2 vs AVX2, 128-bit VEX vs SSSE3)

These gains come strictly from microarchitecture and algorithm choices (multi-accumulator unrolling, fused memory operands, `vpsllw` shift-port offloading, and single-pass register-carried Paeth) at the **same vector width** as upstream FFmpeg NASM — no wider-SIMD advantage.

| Component | Kernel | Vector Width (FFmpeg vs Mallow) | FFmpeg C (cyc) | FFmpeg NASM (cyc) | Mallow (cyc) | vs NASM | `checkasm` |
|-----------|--------|---------------------------------|---------------:|------------------:|-------------:|--------:|:----------:|
| `audiodsp` | `scalarproduct_int16` (4096) | 256-bit AVX2 vs 256-bit AVX2 *(AVX2 variant)* | 400.6 | 324.9 | **194.2** | **1.67×** | PASS |
| `llviddsp` | `add_bytes` | 256-bit AVX2 vs 256-bit AVX2 *(AVX2 variant)* | 140.8 | 38.6 | **31.7** | **1.22×** | PASS |
| `llviddsp` | `add_left_pred` (`zero`) | 256-bit AVX2 vs 256-bit AVX2 | 754.5 | 129.2 | **109.6** | **1.18×** | PASS |
| `llviddsp` | `add_left_pred` (`rnd_acc`) | 256-bit AVX2 vs 256-bit AVX2 | 754.0 | 129.2 | **109.7** | **1.18×** | PASS |
| `png` | `add_paeth_prediction` (`bpp=3`) | 128-bit SSSE3 vs 128-bit VEX | 17,309.5 | 21,683.7 | **15,928.2** | **1.36×** | PASS |
| `png` | `add_paeth_prediction` (`bpp=4`) | 128-bit SSSE3 vs 128-bit VEX | 16,758.1 | 15,990.2 | **11,893.1** | **1.34×** | PASS |
| `png` | `add_paeth_prediction` (`bpp=6`) | 128-bit SSSE3 vs 128-bit VEX | 15,145.5 | 21,249.1 | **7,963.9** | **2.67×** | PASS |
| `png` | `add_paeth_prediction` (`bpp=8`) | 128-bit SSSE3 vs 128-bit VEX | 13,847.4 | 15,944.4 | **5,915.9** | **2.70×** | PASS |

- **Note on `llviddsp.add_median_pred` (narrower than upstream):** Mallow's bounds-elided **scalar** loop (`2,837.5` cyc, 5-run median) beats FFmpeg's 128-bit **SSE2** NASM (`6,595.1` cyc) by **2.32×** and FFmpeg C (`8,228.2` cyc) by **2.90×**, because speculative branching breaks the 1-byte loop-carried dependency chain that serializes FFmpeg's `psrldq`/`pslldq` shift-through-XMM loop.
- **Why `add_paeth_prediction` wins at 128 bits:** Both implementations use 128-bit XMM registers. FFmpeg's SSSE3 NASM processes 4 bytes per pass (looping twice for `bpp=6,8`), whereas Mallow's `PaethStep16` handles all `bpp` channels in a single 8-lane `i16` pass, carries `a` and `c` in registers across pixels, and uses `vpaddb` off the critical path to fold `(pred + s) & 0xFF`.

*(Measurements: 3-run median for the AVX2-variant rows `scalarproduct_int16` and `llviddsp.add_bytes`; 5-run median for the remaining rows; all at seed `12345`.)*

### 2. Wider Vectors: AVX-512 Widening + Masked Tails

Maintaining hand-written 256-bit and 512-bit NASM variants for every DSP kernel is expensive, so several upstream FFmpeg paths remain 128-bit SSE/SSE2/SSE4 or 256-bit AVX2. With Mallow's Lean-verified `v512` + `prefix_mask`/`prefix_mask16` masked tails, five kernels widen cleanly to 512 bits. **These speedups include the advantage of wider vector hardware.**

| Component | Kernel | FFmpeg NASM ISA | FFmpeg NASM (cyc) | Mallow AVX2 (cyc) | Mallow AVX-512 (cyc) | AVX-512 vs NASM | AVX-512 vs Mallow AVX2 | `checkasm` |
|-----------|--------|-----------------|------------------:|------------------:|---------------------:|----------------:|-----------------------:|:----------:|
| `png` | `add_bytes_l2` (4096 B) | SSE2 (128-bit) | 250.3 | 145.0 *(1.72×)* | **97.6** *(59.6 aligned)* | **2.56×** *(4.20×)* | **1.49×** *(2.43×)* | PASS |
| `audiodsp` | `scalarproduct_int16` (4096) | AVX2 (256-bit) | 306.8 | 194.2 *(1.67×)* | **100.8** *(192.5–194.0 split)* | **3.04×** *(1.80×)* | **1.93×** | PASS |
| `audiodsp` | `vector_clip_int32` (4096) | SSE4 (128-bit) | 642.2 | 348.3 *(1.89×)* | **214.9** *(263–269 split)* | **2.99×** *(2.51×)* | **1.62×** | PASS |
| `audiodsp` | `vector_clipf` (4096) | SSE (128-bit) | 781.6 | 389.4 *(2.01×)* | **223.8** *(279–288 split)* | **3.49×** *(2.74×)* | **1.74×** | PASS |
| `llviddsp` | `add_bytes` | AVX2 (256-bit) | 38.5 | 31.7 *(1.22×)* | **15.3** | **2.52×** | **2.07×** | PASS |

*(5-run median at seed `12345` for AVX-512 and NASM; 3-run median for Mallow AVX2 reference column.)*

#### Stack-Alignment Note (Mod-64 Cache-Line Splits)

Upstream FFmpeg `checkasm` allocates benchmark buffers on the stack with `LOCAL_ALIGNED(32, ...)` (`audiodsp`) and `LOCAL_ALIGNED_16(...)` (`png`). Because Linux ASLR randomizes stack alignment modulo 64 across process invocations, 512-bit loads/stores exhibit two distinct regimes per run:
- **64 B-aligned (zero cache-line splits):** `add_bytes_l2` ~**60 cyc** (**4.20×**), `scalarproduct_int16` ~**100 cyc** (**3.04×**), `vector_clip_int32` ~**215 cyc** (**2.99×**), `vector_clipf` ~**224 cyc** (**3.49×**).
- **16/32/48-mod-64 split (every 64 B access crosses a cache line):** `add_bytes_l2` ~**98–99 cyc** (**2.52–2.56×**), `scalarproduct_int16` ~**192–194 cyc** (**1.80×**), `vector_clip_int32` ~**263–269 cyc** (**2.51×**), `vector_clipf` ~**279–288 cyc** (**2.74×**).

### 3. Single-Binary `mallow` Verification Snapshot (`--runs 1 --seed 12345`)

Fresh end-to-end verification run with the standalone `mallow` binary (`PATH="" MALLOW_CERT_BIN=/bin/false`), illustrating a split-alignment process invocation where all 12/12 benchmark rows still strictly beat upstream FFmpeg NASM:

| Component | Kernel | FFmpeg C (cyc) | FFmpeg NASM (cyc) | Mallow Lean (cyc) | vs NASM | `checkasm` |
|-----------|--------|---------------:|------------------:|------------------:|--------:|:----------:|
| `png` | `add_bytes_l2` (4096 B) | 614.4 | 249.5 | **99.0** | **2.52×** | PASS |
| `png` | `add_paeth_prediction` (`bpp=3`) | 17,510.3 | 21,887.1 | **15,958.4** | **1.37×** | PASS |
| `png` | `add_paeth_prediction` (`bpp=4`) | 16,530.1 | 16,047.1 | **11,939.3** | **1.34×** | PASS |
| `png` | `add_paeth_prediction` (`bpp=6`) | 15,054.8 | 23,081.9 | **7,968.8** | **2.90×** | PASS |
| `png` | `add_paeth_prediction` (`bpp=8`) | 13,677.5 | 15,933.4 | **5,936.1** | **2.68×** | PASS |
| `audiodsp` | `scalarproduct_int16` (4096) | 394.8 | 349.2 | **194.0** | **1.80×** | PASS |
| `audiodsp` | `vector_clip_int32` (4096) | 2,370.2 | 675.8 | **269.1** | **2.51×** | PASS |
| `audiodsp` | `vector_clipf` (4096) | 1,980.3 | 787.7 | **288.0** | **2.74×** | PASS |
| `llviddsp` | `add_bytes` | 142.1 | 38.7 | **16.1** | **2.40×** | PASS |
| `llviddsp` | `add_left_pred` (`zero`) | 758.4 | 129.7 | **110.5** | **1.17×** | PASS |
| `llviddsp` | `add_left_pred` (`rnd_acc`) | 759.8 | 129.7 | **111.2** | **1.17×** | PASS |
| `llviddsp` | `add_median_pred` | 8,309.3 | 6,633.2 | **2,964.3** | **2.24×** | PASS |

---

## Reproducing

### Prerequisites

- **Hardware:** x86-64 Linux CPU with `AVX2`, `BMI2`, `AVX-512F`, and `AVX-512BW`.
- **Compiler:** Standalone `mallow` binary (auto-detected from `../../target/mallow`, `${XDG_CACHE_HOME:-$HOME/.cache}/mallow/mallow`, or `PATH`; override via `MALLOW_BIN=/path/to/mallow`).
- **Host toolchain:** `clang`, GNU `ld` / `nm`, `make`, `python3`.
- **Upstream FFmpeg `checkasm` build tree:** Pre-built with `make tests/checkasm/checkasm` (pass via `FFMPEG_BUILD=/path/to/ffmpeg/build` or `--ffmpeg-build DIR`).

### Run Verification + Benchmark

```bash
# Quick 1-run verification + benchmark on seed 12345
./bench_ffmpeg.sh --runs 1 --seed 12345

# Multi-run median benchmark
./bench_ffmpeg.sh --runs 5 --seed 12345

# Verify additional checkasm seeds (keeping the linked binary)
./bench_ffmpeg.sh --runs 1 --seed 12345 --keep
for seed in 42 99999; do
  for t in png audiodsp llviddsp; do
    /tmp/mw_ffmpeg_checkasm.*/checkasm_mw --test="$t" "$seed"
  done
done
```
