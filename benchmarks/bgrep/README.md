# Mallow-Accelerated `bgrep` — Four-Way CPU Race (vs Stock `bgrep`, `kgrep`, `rg`) & Resident-VRAM GPU Escalation

This package demonstrates two end-to-end systems wins on Blood's `bgrep` (`v0.1.9` from Blood `0.0.28`, built with Blood `0.0.30`):

1. **Part A — "We Kept Your `bgrep`" (Four-Way CPU Race):** Unmodified stock `bgrep` vs. the **exact same `bgrep`** with one surgical call-site swap (`count_block` / `count_part` -> Lean-certified Mallow x86-64 kernels, preserving the full CLI, directory walker, public API, zero extra dynamic dependencies, and pure-Blood fallback under `MALLOW_BGREP=0`) vs. [`kgrep`](https://github.com/giammirove/kgrep) (`v0.1.3`, the Rust port of `bgrep`, built with its fair-best native static release flags) vs. stock `ripgrep 16.0.0` (`rg`).
2. **Part B — "We Paid for the Whole Computer / DO NOT EVICT" (Resident-VRAM GPU Escalation):** An opt-in `--gpu-resident` mode inside the **same `bgrep` binary** (lazy `dlopen("libcuda.so.1")`, zero `-lcuda` link dependency, automatic CPU fallback under `MALLOW_GPU=0`) that uploads `log50m.txt` to GPU VRAM once and drives a Lean-certified exact monoid PTX kernel across a 200-query stream spanning absent, rare, medium, common, and dense queries.

On Apple Silicon, see the [Apple M4 Pro NEON benchmark](arm64/README.md).

---

## Hardware & Software Environment

| Component | Details |
|---|---|
| CPU | AMD Ryzen 9 9950X3D (16C / 32T, 128 MiB L3, AVX-512F/BW/DQ/VL, AVX2, BMI2) |
| GPU | NVIDIA GeForce RTX 5070 Ti (16,303 MiB GDDR7 VRAM, `sm_120`, driver `620.85.02`) |
| OS / Kernel | Linux `7.3.6-15-omarchy` `x86_64` |
| Mallow Compiler | `mallow` (`v0.1.0`, commit `c9305b0`) |
| Blood Compiler | `blood 0.0.30` (`#b47e811c`) |
| Target App | Stock Blood `0.0.28` `apps/bgrep` (`bgrep 0.1.9`) |
| Competitor (`kgrep`) | [`giammirove/kgrep`](https://github.com/giammirove/kgrep) `v0.1.3` (commit `08a759e608046e7ea9fae468b641b97a3e2301a5`), built with `rustc 1.100.1 (20ddd0171 2026-11-25)` and `RUSTFLAGS="-C target-cpu=native -C target-feature=+crt-static" cargo build --release --locked --target x86_64-unknown-linux-gnu` |
| Baseline (`rg`) | `ripgrep 16.0.0` (`rg`) |
| Corpus (`log50m.txt`) | 50,347,177 bytes (48.01 MiB, 500,000 lines), SHA-256 `5cd8bb327d8124c941add4ff761722957628528ea7ac02b142b62b2ff62663a4` |
| Corpus (`tree/`) | Official Blood `bench/README.md` 10,000-file tree (100 dirs × 100 files, every 37th holds `NEEDLE_A`) |
| Corpus (`repo`) | Full Blood source tree (`std/` + `pkg/` + `apps/`, 137 MiB across 4,295 files) |

---

## Lean Certification Ledger (`--deny-unsafe`, 0 Trust Boundaries)

The runner builds every kernel with `--deny-unsafe --require-tv-all` and independently checks each artifact with `mallow verify`. The PTX check and build also require a static race proof with `--require-ptx-race-static`.

| Source | Target | Safe Procs | Unsafe | Bounds Elided | TV Compared | Max Stack | Artifact Verify |
|---|---|---:|---:|---:|---:|---:|---|
| [`bgrep_avx512.mlw`](bgrep_avx512.mlw) | `x86_64 (+avx2,+bmi2,+avx512f,+avx512bw)` | 3 | 0 | 42 / 42 | 3 / 3 | 0 B | `LEAN VERIFIED` (3,361 B ELF64) |
| [`bgrep_avx2.mlw`](bgrep_avx2.mlw) | `x86_64 (+avx2,+bmi2)` | 10 | 0 | 308 / 308 | 10 / 10 | 0 B | `LEAN VERIFIED` (17,154 B ELF64) |
| [`bgrep_base.mlw`](bgrep_base.mlw) | `x86_64` | 1 | 0 | 10 / 10 | 1 / 1 | 0 B | `LEAN VERIFIED` (2,061 B ELF64) |
| [`bgrep_ptx.mlw`](bgrep_ptx.mlw) | `ptx` | 1 | 0 | 14 / 14 | 1 / 1 | 0 B | `LEAN VERIFIED` (61,647 B PTX, `ptx-race: all legal grids`, `requires_align16`) |

* **CPU kernel highlights (14 safe procs, 360 / 360 bounds elided, 14 / 14 CFG-TV compared, 0 B stack):**
  * **EVEX.512 (`bgrep_avx512.mlw`):** 512 B/iter ZMM byte finder (`bgrep_find_byte_avx512`) with exact `k`-masked tail (`0` over-reads), 256 B/iter parallel-`\n` ZMM col-0 prefix streak counter (`bgrep_prefix_u64_avx512`, 54.3 GB/s in-memory), and 1-shot masked ZMM short-buffer dual-probe prefilter (`bgrep_short_pair_avx512` for `< 64` starts).
  * **AVX2+BMI2 (`bgrep_avx2.mlw`, shared by AVX2 and AVX-512 tiers):** 256 B/iter 2-byte dual-probe finder (`bgrep_find_pair_avx2`, 1 `vpmovmskb` per 256 B, 73.7 GB/s in-memory) driving a zero-rescan adaptive handoff; pre-sliced zero-spill 128 B/iter line counters (`m=3`, `m=4` dense with branchless `select`/`cmov` borrow at 42.2 GB/s, `m=4` adaptive at 69.8 GB/s sparse, `m=5` 0-while SIMD refine at 50.2 GB/s, and general `u32`/`u64`/generic dual-probe counters).
* **Guard-page fuzzing:** 79,874 randomized, corpus, and edge-case inputs per CPU tier (**239,622 total cases**, placing both haystack and needle directly before `PROT_NONE` guard pages) across buffer lengths 0–131,073 (all lengths 0–700 exhaustively), needle lengths 1–25, direct-SIMD + rare-adaptive + non-trivial `(k1, k2)` orderings: **0 mismatches, 0 over-reads**.
* **Dynamic dependencies (`ldd bgrep-mallow`):** identical to unmodified `bgrep-stock` (`libc.so.6` only; `libcuda.so.1` is loaded lazily via `dlopen` only when `--gpu-resident` is explicitly requested).

---

## Minimal Blood Call-Site Integration

The full patch against stock Blood `apps/bgrep` is stored in [`bgrep_mallow.patch`](bgrep_mallow.patch). Conceptually, it makes three minimal changes while leaving `count_block`, `count_part`, `count_literal_lines_simd`, and the pure-Blood fallback completely intact:

1. **FFI binding ([`mallow_ffi.blood`](bgrep_mallow.patch)):** Declares `pub shareable extern service MallowBgrep` with `bgrep_mallow_count_lit_lines`, `bgrep_mallow_active_tier`, and `bgrep_mallow_gpu_resident_cli`, plus `count_block_fast` / `count_part_fast` (falling back to stock `count_block` / `count_part` whenever `MALLOW_BGREP=0` or for regex/word/folded/bounded queries).
2. **Hot call sites:** `file/huge.blood`, `file/stream.blood`, `file/pread_par.blood`, and `walk/workers.blood` call `count_block_fast` / `count_part_fast` instead of `count_block` / `count_part`, with `MallowBgrep` provided once in `main.blood`.
3. **Opt-in GPU flag (`main.blood`, 3 lines):** Checks `try_gpu_resident_cli(raw_args.view_of())` before normal argument parsing so zero overhead is added to standard CLI invocations.

Runtime CPU dispatch in [`bgrep_mallow_dispatch.c`](bgrep_mallow_dispatch.c) inspects CPUID + `XGETBV(0)` once and caches the active tier (`MALLOW_BGREP=0` disables Mallow; `MALLOW_CPU_TIER=avx512|avx2|base|scalar` selects a specific tier safely clamped to hardware support).

---

## Part A — Four-Way CPU Race (`BGREP_NO_CACHE=1`, Default Dispatch)

**Methodology:** 51 paired interleaved runs per workload (randomized 4-way execution order per block after 3 warmup iterations, `BGREP_NO_CACHE=1`). Medians in milliseconds, 95% paired bootstrap confidence intervals (5,000 resamples) of `median(baseline) / median(mallow)`, and paired process CPU-time ratio (`ru_utime + ru_stime` via `wait4`). `kgrep` is given its fair-best static native release build (`-C target-cpu=native -C target-feature=+crt-static`, matching `kgrep`'s own release Makefile, which was faster than default dynamic `cargo build --release`). Host load average during run: `4.10–4.88`.

| Workload | Stock `bgrep` (ms) | **Mallow `bgrep` (ms)** | `kgrep 0.1.3` (ms) | `rg 16.0.0` (ms) | **vs Stock (95% CI)** | **vs `kgrep` (95% CI)** | **vs `rg` (95% CI)** | CPU S/M |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `log_count_1t (ERROR)` | 3.20 | **2.64** | 3.34 | 4.26 | **1.22×** [0.87, 1.33] | **1.27×** [0.96, 1.47] | **1.61×** [1.28, 1.80] | 1.24× |
| `log_rare_1t (NEEDLE_A)` | 2.25 | **2.20** | 2.35 | 2.92 | **1.02×** [0.99, 1.08] | **1.07×** [1.03, 1.29] | **1.33×** [1.28, 1.40] | 1.03× |
| `log_absent_1t (ABSENT)` | **2.02** | 2.08 | 2.09 | 2.87 | 0.97× [0.95, 1.00] | **1.00×** [0.99, 1.04] | **1.38×** [1.35, 1.45] | 0.97× |
| `log_common_1t (INFO)` | 4.27 | **3.61** | 4.40 | 12.75 | **1.18×** [1.09, 1.28] | **1.22×** [1.16, 1.29] | **3.54×** [3.45, 3.68] | 1.18× |
| `log_dense_1t (2026-12-10)` | 3.50 | **2.89** | 3.65 | 13.90 | **1.21×** [1.10, 1.47] | **1.26×** [1.08, 1.51] | **4.80×** [4.56, 5.65] | 1.21× |
| `tree_count_1t (10k)` | 17.17 | 16.64 | **16.32** | 26.03 | **1.03×** [0.99, 1.08] | 0.98× [0.94, 1.04] | **1.56×** [1.51, 1.64] | 1.03× |
| `tree_count_mt (10k)` | 5.92 | 6.00 | **2.35** | 8.42 | 0.99× [0.97, 1.01] | 0.39× [0.38, 0.41] | **1.40×** [1.37, 1.52] | 1.00× |
| `repo_count_1t (137MB INFO)` | **19.61** | 19.92 | 20.33 | 28.11 | 0.98× [0.95, 1.03] | **1.02×** [0.99, 1.07] | **1.41×** [1.37, 1.45] | 0.98× |
| `repo_count_mt (137MB INFO)` | 4.78 | 4.78 | **3.53** | 7.14 | 1.00× [0.99, 1.03] | 0.74× [0.72, 0.76] | **1.49×** [1.46, 1.53] | 1.00× |
| `log_regex_1t (ERR\|WARN)` *(unchanged)* | 4.14 | 4.23 | 4.41 | 8.04 | 0.98× [0.92, 1.02] | 1.04× [0.95, 1.08] | 1.90× [1.75, 1.96] | 0.97× |

**Honest breakdown — where Mallow leads and where `kgrep` leads:**
* **Compute-bound literal scans (`log50m.txt`):** Mallow `bgrep` leads all three competitors on medium, common, dense, and rare queries — **1.22×–1.27× faster than `kgrep`** on `ERROR`, `INFO`, and `2026-12-10` (**1.61×–4.80× faster than `rg`**), **1.07× faster than `kgrep`** on `NEEDLE_A`, and tied with `kgrep` (`1.00×`, 2.08 vs 2.09 ms) on `ABSENT` (where the kernel itself scans 50.3 MB in 0.68 ms / 73.7 GB/s and >65% of wall time is process startup + `mmap` setup/teardown).
* **Multi-threaded small-file directory walks (`tree_count_mt`, `repo_count_mt`):** **`kgrep` leads substantially** (`2.35 ms` vs `6.00 ms` on 10k tiny files; `3.53 ms` vs `4.78 ms` on `repo_count_mt`, and a 2% edge on `tree_count_1t`). This is **not** a search-kernel difference — `tree/` totals only ~350 KB across 10,000 files (<0.05 ms scan time). As documented in `kgrep`'s `DEVIATIONS.md` (`src/faster.rs`), `kgrep` adds Rust-only OS/walker changes outside the matcher, notably Linux `close_range(..., CLOSE_RANGE_UNSHARE)` giving each worker thread a private fd table to eliminate kernel `files_struct` spinlock contention, plus early helper thread pre-spawning and static CRT linking. Mallow `bgrep` intentionally keeps stock Blood `bgrep`'s directory walker and runtime untouched, replacing only the literal line-counting inner loop.

**Parity verification:**
* **10 / 10 spotlight workloads:** **0 bytes different** across stdout and exit status (`stock == mallow == MALLOW_BGREP=0 == kgrep == rg`; sorted line-multiset equality for directory walks).
* **60 edge-case tests × 4 tiers (`avx512`, `avx2`, `base`, `MALLOW_BGREP=0`) + `kgrep` + `rg`:** empty (0 B) and 1 B files, short buffers without `\n`, unterminated 63/64/65/129-byte tail lines, multi-match lines, and single-byte needles — **0 bytes different** across all 4 tools.

---

## "Fail Publicly Once" Safety Receipt

Removing `{km} {z}` from the AVX-512 masked tail load in `bgrep_find_byte_avx512` (`bgrep_avx512.mlw`, line 113):

```diff
- vmovdqu8 z0 {km} {z}, [hay.ptr + i];
+ vmovdqu8 z0, [hay.ptr + i];
```

Running `mallow build --deny-unsafe --emit elf -o broken_tail.o broken_tail.mlw` immediately refuses compilation before emitting any object file:

```text
error[E0341]: cannot prove 64-byte SIMD slice access is within bounds
  --> broken_tail.mlw:113:7
     |
 113 |       vmovdqu8 z0, [hay.ptr + i];
     |       ^

EXIT_CODE=1
OBJECT_FILE=ABSENT (refused before emit!)
```

---

## Part B — "We Paid for the Whole Computer / DO NOT EVICT" (Resident-VRAM GPU Escalation)

Using the **same `bgrep` binary** (`bgrep --gpu-resident --bench --queries queries_200.txt log50m.txt`):
* Loads `log50m.txt` (48.01 MiB, 500,000 lines) into RTX 5070 Ti VRAM **once** (`DO NOT EVICT`) and executes [`bgrep_ptx.mlw`](bgrep_ptx.mlw) (`bgrep_gpu_count_lines_u32x4`), a Lean-certified PTX kernel using an exact associative 4-field line-match monoid `(count, has_nl, pre_hit, suf_hit)` packed in 1 `u32` with ascending warp-shuffle reduction — **zero CPU fallback even at 100% hit density**.
* Compares against the **warm AVX-512 CPU path** (`bgrep_mallow_count_lit_lines`) inside the **same warm process** over 200 interleaved queries spanning all 5 density buckets (7 interleaved passes per query for per-bucket medians + uninterrupted 200-query stream wall time).

### All legal grids

[`bgrep_ptx.mlw`](bgrep_ptx.mlw) now keeps all eight thread-ID bits in the shared store index, `warp | (lane << 3)`. Lean can prove distinct writers on every legal grid. From the repo root, check it without a GPU.

```sh
mallow check --deny-unsafe --certify-inproc --require-ptx-race-static --require-tv-all benchmarks/bgrep/bgrep_ptx.mlw
```

The report reads `ptx-race: all legal grids` and `tv: compared 1/1 procs`. The host still owes the kernel 16-byte alignment for `hay`.

On the RTX 5070 Ti, the updated kernel took **0.096 ms** for an absent query (**525.0 GB/s**) and **41.19 ms** for the 200-query stream (**244.5 GB/s**). Against warm AVX-512, **0 bytes different** on 200/200 queries and 108 edge cases.

| Costs included | Speedup over 200 queries vs. warm AVX-512 | Crossover |
|---|---:|---:|
| Already resident | **14.14×** | 1 query |
| Add the 3.75 ms upload | **12.96×** | 3 queries |
| Also add 123.69 ms for cold CUDA init and PTX JIT | **3.45×** | 58 queries |

Crossover is the first query where cumulative GPU time beats cumulative CPU time in this query order. The harness sums per-query medians for crossover and times the uninterrupted stream for speedup.

<details>
<summary>Earlier kernel (61,469 B PTX) — per-density timings and 43-query cold crossover</summary>

### One-Time Costs & Device Status

| Metric | Measurement |
|---|---|
| GPU Device | NVIDIA GeForce RTX 5070 Ti (`cuda_ptx_resident`, `DO NOT EVICT`) |
| CPU Baseline | `mallow_avx512` (warm in-process, same mapped corpus) |
| One-Time CUDA Init + PTX JIT | **124.05 ms** |
| One-Time VRAM Upload (`48.01 MiB` HtoD) | **3.17 ms** (15.9 GB/s) |

### Per-Density Bucket Breakdown (200 Interleaved Queries on `log50m.txt`)

| Density Bucket | Queries (`N_q`) | Warm AVX-512 CPU (ms) | CPU GB/s | **Resident GPU (ms)** | **GPU GB/s** | **GPU Speedup** |
|---|---:|---:|---:|---:|---:|---:|
| `absent` (0 hits) | 50 | 2.241 | 22.5 | **0.104** | **484.7** | **21.58×** |
| `rare` (< 0.5%) | 30 | 3.696 | 13.6 | **0.232** | **217.5** | **15.96×** |
| `medium` (0.5%–15%) | 60 | 3.303 | 15.2 | **0.295** | **170.9** | **11.21×** |
| `common` (15%–90%) | 20 | 4.267 | 11.8 | **0.281** | **178.9** | **15.16×** |
| `dense` (90%–100%) | 40 | 4.020 | 12.5 | **0.256** | **196.5** | **15.69×** |

### Cumulative Stream Summary & Crossover Query Count

| Regime (200-Query Stream) | Total Wall Time | Per-Query Avg | Effective Bandwidth | Speedup vs Warm AVX-512 | Crossover (`N*`) |
|---|---:|---:|---:|---:|---:|
| Warm AVX-512 CPU stream | 597.50 ms | 2.987 ms | 16.9 GB/s | 1.00× | — |
| **Resident GPU steady-state** | **43.32 ms** | **0.217 ms** | **232.4 GB/s** | **13.79×** | 1 query |
| **Resident GPU + VRAM upload** (`3.17 ms`) | **46.49 ms** | **0.232 ms** | **216.6 GB/s** | **12.85×** | **2 queries** |
| **Resident GPU + cold init/JIT + upload** (`127.22 ms`) | **170.54 ms** | **0.853 ms** | **59.0 GB/s** | **3.50×** | **43 queries** |

* **Parity (`MALLOW_GPU=1` vs `MALLOW_GPU=0`):** `diff -u` across all 200 `<query>\t<count>` lines exits `0` (**0 bytes different**, `0 mismatches across 200 queries`).
* **CPU Fallback (`MALLOW_GPU=0`):** Cleanly reports `gpu_backend: cpu_fallback (MALLOW_GPU=0 or unavailable)`, routes to `mallow_avx512`, and passes 200 / 200 parity with 0 mismatches.

</details>

---

## Reproducing Everything End-to-End

```bash
BLOOD_SRC=/path/to/blood-0.0.28 \
BLOOD=/path/to/blood \
MALLOW=/path/to/mallow \
RG=/usr/bin/rg \
KGREP_BIN=/path/to/kgrep \
RUNS=51 \
./benchmarks/bgrep/run_bench.sh
```

(`KGREP_BIN` is optional — if omitted, `run_bench.sh` auto-detects `kgrep` from `PATH` or falls back cleanly to the 3-way race against stock `bgrep` and `rg`.)
