# `mallow_search` (`pkg/search`)

Self-contained Mallow standard library package providing **0-`unsafe`** byte and literal search kernels across **6 hardware tiers** with **runtime CPU and GPU dispatch** for Blood and C11:

```
GPU (NVIDIA PTX) -> AVX-512 -> AVX2 -> Baseline x86-64 SWAR -> ARM64 SWAR -> Pure Blood Scalar
```

## Hardware tiers and verification

| Tier | Source | Target | Bounds Proved (Front End) | Verification |
| --- | --- | --- | ---: | --- |
| **AVX-512** | `search_avx512.mlw` | `x86_64(+avx2, +bmi2, +avx512f, +avx512bw)` | **77/77 (100%)** | 0 unsafe, 0B stack. Source builds as a Lean-checked ELF64 object |
| **AVX2** | `search_avx2.mlw` | `x86_64(+avx2, +bmi2)` | **92/92 (100%)** | 0 unsafe, 0B stack. Source builds as a Lean-checked ELF64 object |
| **Baseline x86-64** | `search_base.mlw` | `x86_64` (zero AVX/BMI2/POPCNT) | **44/44 (100%)** | 0 unsafe, 0B stack. Source builds as a Lean-checked ELF64 object |
| **ARM64** | `search_arm64.mlw` | `arm64` (64-bit SWAR) | **41/41 (100%)** | 0 unsafe, 0B stack. **Front end only:** Lean rejects this kernel as of `6ca536e`. QEMU runs were manual and are not in the test suite |
| **NVIDIA PTX GPU** | `search_ptx_count.mlw`, `search_ptx_memchr.mlw`, `search_ptx_filter.mlw` | `ptx` (`sm_80`, `ld.global.cs.v4.u32`) | **17/17 (100%)** | 0 unsafe. Source builds as Lean-checked PTX, tested on an RTX 5070 Ti. **Data races not checked** |
| **Pure Blood Scalar** | `src/scalar.blood` | Any OS / arch / Wasm | Safe Blood | Pure Blood, zero FFI |

### What Lean checks

- **Kernel source.** `mallow build --deny-unsafe --emit elf` checks the exact object bytes for memory safety, stack use and ABI rules. Lean does not prove that SIMD or float results are right. The tests cover that.
- **Shipped `vendor/*.s` files.** These are `--emit gas` text that your toolchain assembles, not Lean-checked objects. The assembly printer and assembler are trusted.
- **Dispatch.** `vendor/dispatch.c` is handwritten and trusted. It checks CPUID and XGETBV before it calls a SIMD tier.
- **GPU kernels.** Lean checks the PTX text for in-bounds accesses, termination and matching barriers within a workgroup. **It does not rule out data races.** `ptxas` and the CUDA driver are trusted. The proof assumes true buffer lengths, disjoint writable buffers and 16-byte alignment (`requires_align16`). `vendor/gpu_dispatch.c` handles buffer setup and allocates every buffer with `cuMemAlloc`. It relies on that call for alignment and does not test it.
- **ARM64 exception.** Lean can't yet prove one load in `mw_memchr_u8_arm64`, so `search_arm64.mlw` does not build as a checked object.
- **Vendored files.** As of `6ca536e`, all three `search_ptx_*.ptx` files differ from current compiler output.

See the [trust ledger](../../docs/verification.md) for the full list.

Notes on ISA design:
- **AVX-512 (`search_avx512.mlw`)**: Uses 256 B/iter EVEX.512 `vmovdqu8` ZMM loads + `vextracti64x4` + `k1`-masked 1..63 B tails for `memchr`, `count_byte`, and 1-byte/empty literal paths (and 4×32 B YMM dual-load prefiltering where Mallow's ISA does not yet expose `vpcmpeqb k, zmm, zmm`).
- **Baseline x86-64 (`search_base.mlw`)**: Pure 64-bit SWAR (`load_u64_le` + `bsf`), zero AVX/BMI2/POPCNT/XMM instructions — runs on 100% of x86-64 CPUs.
- **NVIDIA PTX GPU (`vendor/gpu_dispatch.c`)**: Loaded lazily via `dlopen("libcuda.so.1")` with **zero link-time `-lcuda` dependency**. Silently degrades to the best CPU tier if no NVIDIA GPU/driver is present, or when `MALLOW_GPU=0` or `CUDA_VISIBLE_DEVICES=""`.

## Blood DI Layers (One-Line Backend Swap)

Declare `needs { mallow_search.Search }` in library code and pick the execution tier at `main()`:

- `provide { mallow_search.Search.Auto }` — GPU when available + `len >= MALLOW_GPU_MIN_BYTES` (default 16 MiB), else best CPU SIMD tier.
- `provide { mallow_search.Search.Cpu }` — best available CPU tier (AVX-512 -> AVX2 -> Base -> ARM64); never touches GPU/`dlopen`.
- `provide { mallow_search.Search.Gpu }` — prefers RTX PTX GPU (and uses resident VRAM `mw_gpu_haystack_*` for `mw_count_matching_lines_batch`), falling back silently to CPU if unavailable.
- `provide { mallow_search.Search.Avx512 }` / `Search.Avx2` / `Search.Base` — checked CPU tiers (clamped to what CPUID reports).
- `provide { mallow_search.Search.Scalar }` — pure Blood fallback (zero FFI, runs anywhere).

Environment controls:
- `MALLOW_CPU_TIER=auto|avx512|avx2|base|scalar` (clamped safely to CPUID+XGETBV)
- `MALLOW_GPU=0|1`
- `MALLOW_GPU_MIN_BYTES=<bytes>` (default `16777216` = 16 MiB)

## Verification & Reproducibility

```sh
# 1. Verify all x86-64 kernels with in-process Lean certification + direct ELF64
for f in search_avx512.mlw search_avx2.mlw search_base.mlw; do
  mallow fmt --check "$f"
  mallow check --deny-unsafe --certify-inproc --assumptions "$f"
  PATH="" MALLOW_CERT_BIN=/bin/false mallow build --deny-unsafe --emit elf -o "/tmp/${f%.mlw}.o" "$f"
done

# 2. Check ARM64 (front end only) and build Lean-checked PTX
mallow check --deny-unsafe --target arm64 --assumptions search_arm64.mlw
for f in search_ptx_count.mlw search_ptx_memchr.mlw search_ptx_filter.mlw; do
  mallow check --deny-unsafe --target ptx --assumptions "$f"
  mallow build --deny-unsafe --target ptx --emit ptx -o "/tmp/${f%.mlw}.ptx" "$f"
done

# 3. PROT_NONE guard-page stress test (113,592 calls across scalar/base/avx2/avx512) + live RTX GPU parity
cc -std=c11 -O2 -march=x86-64 -Wall -Wextra -Werror guard_test.c \
  vendor/dispatch.c vendor/gpu_dispatch.c \
  vendor/search_avx512.S vendor/search_avx2.S vendor/search_base.S vendor/search_arm64.S vendor/abi.S \
  -ldl -lpthread -o /tmp/search_guard
/tmp/search_guard
MALLOW_GPU=0 /tmp/search_guard
CUDA_VISIBLE_DEVICES="" /tmp/search_guard
```

## Multi-Tier Kernel Microbenchmarks (67.64 MiB Source Corpus)

Measured via `bench_kernels.c` on **AMD Ryzen 9 9950X3D + NVIDIA GeForce RTX 5070 Ti** (70,922,190 B concatenated repository source corpus, median of 21 CPU/resident-GPU runs and 15 end-to-end GPU runs):

| Kernel / Workload | Base x86-64 (SWAR) | AVX2 + BMI2 | AVX-512 (ZMM) | GPU E2E (incl. PCIe H2D) | GPU Resident VRAM (`mw_gpu_haystack_*`) | glibc Reference |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `mw_memchr_u8` (absent byte) | 3.668 ms (**19.34 GB/s**) | 1.123 ms (**63.17 GB/s**) | 1.016 ms (**69.82 GB/s**) | 3.641 ms (**19.48 GB/s**) | **0.102 ms (694.57 GB/s)** | 1.160 ms (61.16 GB/s) |
| `mw_count_byte_u8` (`'\n'`) | 3.901 ms (**18.18 GB/s**) | 1.136 ms (**62.44 GB/s**) | 1.142 ms (**62.12 GB/s**) | 3.545 ms (**20.01 GB/s**) | **0.102 ms (697.44 GB/s)** | — |
| `mw_find_literal_u8` (absent 21B) | 9.331 ms (**7.60 GB/s**) | 1.164 ms (**60.94 GB/s**) | 1.119 ms (**63.40 GB/s**) | 3.491 ms (**20.31 GB/s**) | **0.107 ms (660.55 GB/s)** | 2.358 ms (30.07 GB/s) |
| `mw_count_matching_lines` (rare: `MachCheckStatus`) | 9.570 ms (**7.41 GB/s**) | 1.269 ms (**55.89 GB/s**) | 1.211 ms (**58.58 GB/s**) | 4.128 ms (**17.18 GB/s**) | **0.368 ms (192.98 GB/s)** | — |
| `mw_count_matching_lines` (medium: `vpmovmskb`) | 9.693 ms (**7.32 GB/s**) | 1.278 ms (**55.48 GB/s**) | 1.257 ms (**56.42 GB/s**) | — | **0.178 ms (398.80 GB/s)** | — |

Key takeaways:
- **CPU SIMD (`AVX-512`):** **69.82 GB/s** `memchr` (**1.14×** glibc `memchr`) and **63.40 GB/s** `find_literal` (**2.11×** glibc `memmem`).
- **Baseline x86-64 (zero AVX/BMI2/POPCNT):** **18–19 GB/s** byte scan, **7.3–7.6 GB/s** literal search on any x86-64 CPU.
- **NVIDIA RTX 5070 Ti GPU:**
  - **End-to-end single-shot** is PCIe pageable-memory H2D-bound (~19.5–20.3 GB/s), so single-shot CPU SIMD (`AVX-512`/`AVX2`) is faster for one-off host buffers.
  - **Resident VRAM (`mw_gpu_haystack_*`)** reaches **660–697 GB/s** on byte/literal scans (**10–11×** faster than Ryzen 9 9950X3D AVX-512, **22×** faster than glibc `memmem`) and **193–399 GB/s** on full matching-line counts (**3.3–7.1×** faster than AVX-512), winning in-process once a buffer is queried 3–4+ times!
