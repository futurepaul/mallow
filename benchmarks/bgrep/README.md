# Mallow-Accelerated `bgrep` — Four-Way CPU Race (vs Stock `bgrep`, `kgrep`, `rg`) & Resident-VRAM GPU Escalation

This package demonstrates two end-to-end systems wins on Blood's `bgrep` (`v0.1.9` from Blood `0.0.28`, built with Blood `0.0.30`):

1. **Part A — "We Kept Your `bgrep`" (Four-Way CPU Race):** Unmodified stock `bgrep` vs. the **exact same `bgrep`** accelerated with Lean-certified Mallow x86-64 SIMD search kernels + Lean-certified `pkg/iouring` proactor ring kernels (`ring_ops.mlw`) + audited zero-C Linux syscalls (`linux_iouring_syscalls.mlw`, `CLOSE_RANGE_UNSHARE` parallel directory walk & cross-directory `io_uring` batching, preserving the full CLI, public API, zero extra dynamic shared libraries, pure-Blood fallback under `MALLOW_BGREP=0`, and sync fallback under `MALLOW_IOURING=0`) vs. [`kgrep`](https://github.com/giammirove/kgrep) (`v0.1.3`, the Rust port of `bgrep`, built with its fair-best native static release flags) vs. stock `ripgrep 16.0.0` (`rg`).
2. **Part B — "We Paid for the Whole Computer / DO NOT EVICT" (Resident-VRAM GPU Escalation):** An opt-in `--gpu-resident` mode inside the **same `bgrep` binary** (lazy `dlopen("libcuda.so.1")`, zero `-lcuda` link dependency, automatic CPU fallback under `MALLOW_GPU=0`) that uploads `log50m.txt` to GPU VRAM once and drives a Lean-certified exact monoid PTX kernel across a 200-query stream spanning absent, rare, medium, common, and dense queries.

On Apple Silicon, see the [Apple M4 Pro NEON benchmark](arm64/README.md).

---

## Hardware & Software Environment

| Component | Details |
|---|---|
| CPU | AMD Ryzen 9 9950X3D (16C / 32T, 128 MiB L3, AVX-512F/BW/DQ/VL, AVX2, BMI2) |
| GPU | NVIDIA GeForce RTX 5070 Ti (16,303 MiB GDDR7 VRAM, `sm_120`, driver `620.85.02`) |
| OS / Kernel | Linux `7.3.6-15-omarchy` `x86_64` |
| Mallow Compiler | `mallow` (`v0.1.0`, commit `ee9a691`) |
| Blood Compiler | `blood 0.0.30` (`#b47e811c`) |
| Target App | Stock Blood `0.0.28` `apps/bgrep` (`bgrep 0.1.9`) |
| Competitor (`kgrep`) | [`giammirove/kgrep`](https://github.com/giammirove/kgrep) `v0.1.3` (commit `08a759e608046e7ea9fae468b641b97a3e2301a5`), built with `RUSTFLAGS="-C target-cpu=native -C target-feature=+crt-static" cargo build --release --locked --target x86_64-unknown-linux-gnu` |
| Baseline (`rg`) | `ripgrep 16.0.0` (`rg`) |
| Corpus (`log50m.txt`) | 50,347,177 bytes (48.01 MiB, 500,000 lines), SHA-256 `5cd8bb327d8124c941add4ff761722957628528ea7ac02b142b62b2ff62663a4` |
| Corpus (`tree/`) | Official Blood `bench/README.md` 10,000-file tree (100 dirs × 100 files, every 37th holds `NEEDLE_A`) |
| Corpus (`repo`) | Full Blood source tree (`std/` + `pkg/` + `apps/`, 137 MiB across 4,295 files) |

---

## Lean Certification & `--assumptions` Ledger

Every search kernel and `io_uring` ring/proactor kernel is checked and built with `--deny-unsafe --certify-inproc --require-tv-all` (0 trust boundaries) and independently verified with `mallow verify`. The PTX kernel also requires a static race proof (`--require-ptx-race-static`). Only the raw Linux x86-64 `syscall` instruction wrappers live in a separate, explicitly audited edge module built with `--allow-unsafe`.

### Lean-Certified Modules (`--deny-unsafe`, 0 Trust Boundaries)

| Source | Target | Safe Procs | Unsafe | Bounds Elided | TV Compared | Max Stack | Artifact Verify |
|---|---|---:|---:|---:|---:|---:|---|
| [`bgrep_avx512.mlw`](bgrep_avx512.mlw) | `x86_64 (+avx2,+bmi2,+avx512f,+avx512bw)` | 3 | 0 | 42 / 42 | 3 / 3 | 0 B | `LEAN VERIFIED` (3,361 B ELF64) |
| [`bgrep_avx2.mlw`](bgrep_avx2.mlw) | `x86_64 (+avx2,+bmi2)` | 10 | 0 | 308 / 308 | 10 / 10 | 0 B | `LEAN VERIFIED` (17,154 B ELF64) |
| [`bgrep_base.mlw`](bgrep_base.mlw) | `x86_64` | 1 | 0 | 10 / 10 | 1 / 1 | 0 B | `LEAN VERIFIED` (2,061 B ELF64) |
| [`pkg/iouring/src/ring_ops.mlw`](../../pkg/iouring/src/ring_ops.mlw) | `x86_64` | 17 | 0 | 93 / 93 | 17 / 17 | 8 B | `LEAN VERIFIED` (4,507 B ELF64) |
| [`bgrep_ptx.mlw`](bgrep_ptx.mlw) | `ptx` | 1 | 0 | 14 / 14 | 1 / 1 | 0 B | `LEAN VERIFIED` (61,647 B PTX, `ptx-race: all legal grids`, `requires_align16`) |

* **Total Lean-certified surface:** **32 / 32 safe procs**, **467 / 467 bounds checks elided**, **32 / 32 CFG-TV compared**, **0 trust boundaries** (1 host launch precondition on PTX: `hay` 16-byte alignment `requires_align16`).
* **CPU search kernel highlights (14 safe procs, 360 / 360 bounds elided, 0 B stack):**
  * **EVEX.512 (`bgrep_avx512.mlw`):** 512 B/iter ZMM byte finder (`bgrep_find_byte_avx512`) with exact `k`-masked tail (`0` over-reads), 256 B/iter parallel-`\n` ZMM col-0 prefix streak counter (`bgrep_prefix_u64_avx512`), and 1-shot masked ZMM short-buffer dual-probe prefilter (`bgrep_short_pair_avx512`).
  * **AVX2+BMI2 (`bgrep_avx2.mlw`, shared by AVX2 and AVX-512 tiers):** 256 B/iter 2-byte dual-probe finder (`bgrep_find_pair_avx2`, 1 `vpmovmskb` per 256 B) driving a zero-rescan adaptive handoff; pre-sliced zero-spill 128 B/iter line counters (`m=3`, `m=4` dense/adaptive, `m=5` 0-while SIMD refine, and `u32`/`u64`/generic dual-probe counters).
* **Safe `io_uring` proactor ring kernels (`pkg/iouring/src/ring_ops.mlw`, 17 safe procs, 93 / 93 bounds elided, 8 B max stack):**
  * Proved buffer & direct-fd slot ownership state machine (`FREE -> IN_FLIGHT -> RECLAIMED -> FREE`), SQ/CQ index masking, `OPENAT_DIRECT -> READ_FIXED (IOSQE_IO_HARDLINK) -> CLOSE_DIRECT` chain submission (`proactor_try_submit_read_chain`), CQE draining (`proactor_drain_cqes`), CPU access check (`proactor_buf_cpu_allowed`), and reclamation (`proactor_finish_reclaimed`).

### Explicitly Audited Unverified Trust Boundaries (`--assumptions`)

| Source | Target | Safe Procs | Unsafe Procs | Artifact | `--assumptions` Ledger |
|---|---|---:|---:|---|---|
| [`pkg/iouring/edge/linux_iouring_syscalls.mlw`](../../pkg/iouring/edge/linux_iouring_syscalls.mlw) | `x86_64` | 0 | 11 | 1,266 B ELF64 (`--allow-unsafe`, refused by `mallow verify`) | Raw Linux x86-64 `syscall` wrappers: `sys_io_uring_setup`, `sys_io_uring_enter`, `sys_io_uring_register`, `sys_mmap`, `sys_munmap`, `sys_openat`, `sys_getdents64`, `sys_read`, `sys_close`, `sys_close_range`, `mw_iouring_address` |
| [`bgrep_mallow_dispatch.c`](bgrep_mallow_dispatch.c), [`bgrep_iouring_walk.c`](bgrep_iouring_walk.c), [`bgrep_gpu_dispatch.c`](bgrep_gpu_dispatch.c) | Host C bridge | — | — | Compiled into `apps/bgrep` FFI | CPUID/`XGETBV` dispatch, `io_uring` ring lifecycle & adaptive walker orchestration, lazy `dlopen("libcuda.so.1")` GPU driver bridge |

* **Guard-page fuzzing:** 79,874 randomized, corpus, and edge-case inputs per CPU tier (**239,622 total cases**, placing both haystack and needle directly before `PROT_NONE` guard pages) across buffer lengths 0–131,073 (all lengths 0–700 exhaustively), needle lengths 1–25: **0 mismatches, 0 over-reads**.
* **Dynamic dependencies (`ldd bgrep-mallow`):** identical to unmodified `bgrep-stock` (`libc.so.6` only; `libcuda.so.1` is loaded lazily via `dlopen` only when `--gpu-resident` is explicitly requested).

---

## Integration Architecture

The full patch against stock Blood `apps/bgrep` is stored in [`bgrep_mallow.patch`](bgrep_mallow.patch), leaving stock `count_block`, `count_part`, `count_literal_lines_simd`, and the full Blood walker intact:

1. **FFI binding ([`mallow_ffi.blood`](bgrep_mallow.patch)):** Declares `pub shareable extern service MallowBgrep` with literal count kernels, `pkg/iouring` single-thread proactor entry points, `CLOSE_RANGE_UNSHARE` / TLS `st_dev` short-EOF cache / pre-warmed binary-tree parallel walker entry points, and opt-in `--gpu-resident`.
2. **Single-file literal search (`file/*.blood`, `walk/workers.blood`):** Calls `count_block_fast` / `count_part_fast` -> Lean-certified AVX-512/AVX2/base kernels (`bgrep_mallow_dispatch.c`).
3. **Single-threaded multi-file walks (`walk/seq.blood`, `walk/par_sched.blood`):** Drives Lean-certified `pkg/iouring` (`SINGLE_ISSUER | DEFER_TASKRUN` + `IORING_REGISTER_FILES2` sparse direct descriptors + `IORING_REGISTER_BUFFERS` 300 × 2 KiB L2-resident fixed slab + batched `OPENAT_DIRECT -> READ_FIXED (IOSQE_IO_HARDLINK) -> CLOSE_DIRECT`, up to 300 files across directories per `io_uring_enter`) on small-file trees, automatically switching to L1/L2-hot 64 KiB streaming sync for large-file repos (`> 2 KiB`), with zero-byte-on-abort fallback to Blood's full walker on ignore files, symlinks, BOMs, late NULs, errors, or `MALLOW_IOURING=0`.
4. **Multithreaded multi-file walks (`main.blood`, `walk/par_sched.blood`, `walk/unsorted.blood`, `walk/par.blood`):** Early binary-tree pthread pre-warming overlapped with CLI/ignore setup, per-worker `sys_close_range(3, ~0u, CLOSE_RANGE_UNSHARE)` eliminating `files_struct->file_lock` spinlock contention, per-device TLS `st_dev` short-EOF trust caching (eliminating repeated `fstatfs`), work-first local DFS + combined mutex pop/complete, and L1/L2-hot 64 KiB streaming reads with exact BOM and lazy-NUL evaluation — falling back cleanly to Blood's full walker (also accelerated with `CLOSE_RANGE_UNSHARE` + TLS `st_dev` + 64 KiB sync reads) whenever any ignore rule, symlink, BOM, late NUL, or I/O error is encountered.
5. **Fallbacks:** `MALLOW_BGREP=0` runs 100% unmodified pure Blood; `MALLOW_IOURING=0` disables `io_uring` and runs the sync walker; `MALLOW_CPU_TIER=avx512|avx2|base|scalar` selects a CPU kernel tier clamped to hardware support.

---

## Part A — Four-Way CPU Race (`BGREP_NO_CACHE=1`, Default Dispatch)

**Methodology:** 51 paired interleaved runs per workload (randomized 4-way execution order per block after 3 warmup iterations, `BGREP_NO_CACHE=1`). Medians in milliseconds, 95% paired bootstrap confidence intervals (5,000 resamples) of `median(baseline) / median(mallow)`, and paired process CPU-time ratio (`ru_utime + ru_stime` via `wait4`). `kgrep 0.1.3` uses its fair-best static native release build (`-C target-cpu=native -C target-feature=+crt-static`).

| Workload | Stock `bgrep` (ms) | **Mallow `bgrep` (ms)** | `kgrep 0.1.3` (ms) | `rg 16.0.0` (ms) | **vs Stock (95% CI)** | **vs `kgrep` (95% CI)** | **vs `rg` (95% CI)** | CPU S/M |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `log_count_1t (ERROR)` | 3.37 | **3.15** | 3.47 | 4.48 | **1.07×** [0.97, 1.17] | **1.10×** [1.01, 1.19] | **1.42×** [1.31, 1.54] | 1.07× |
| `log_rare_1t (NEEDLE_A)` | 2.91 | **2.30** | 2.36 | 3.48 | **1.27×** [0.84, 1.35] | **1.03×** [0.81, 1.35] | **1.52×** [1.04, 1.67] | 1.30× |
| `log_absent_1t (ABSENT)` | 2.80 | **2.75** | 3.03 | 3.80 | **1.02×** [0.98, 1.16] | **1.10×** [1.07, 1.25] | **1.38×** [1.31, 1.57] | 1.02× |
| `log_common_1t (INFO)` | 4.25 | **3.68** | 4.44 | 12.40 | **1.15×** [1.10, 1.38] | **1.20×** [1.02, 1.41] | **3.37×** [3.27, 3.96] | 1.17× |
| `log_dense_1t (2026-12-10)` | 3.80 | **2.82** | 3.85 | 13.34 | **1.35×** [1.02, 1.62] | **1.37×** [1.09, 1.64] | **4.73×** [4.31, 5.70] | 1.36× |
| `tree_count_1t (10k)` | 15.00 | **12.79** | 15.10 | 24.87 | **1.17×** [1.11, 1.23] | **1.18×** [1.11, 1.25] | **1.95×** [1.85, 2.06] | 0.93× |
| `tree_count_mt (10k)` | 5.79 | **1.94** | 2.17 | 8.36 | **2.99×** [2.90, 3.06] | **1.12×** [1.08, 1.16] | **4.31×** [4.19, 4.42] | 4.30× |
| `repo_count_1t (137MB INFO)` | 17.99 | **16.73** | 18.92 | 26.28 | **1.08×** [1.02, 1.11] | **1.13×** [1.08, 1.17] | **1.57×** [1.50, 1.60] | 1.07× |
| `repo_count_mt (137MB INFO)` | 4.70 | **3.26** | 3.41 | 7.22 | **1.44×** [1.40, 1.48] | **1.04×** [1.02, 1.08] | **2.21×** [2.14, 2.29] | 1.44× |
| `log_regex_1t (ERR\|WARN)` *(control)* | 4.23 | 4.27 | 4.23 | 7.50 | 0.99× [0.94, 1.04] | 0.99× [0.90, 1.04] | 1.76× [1.69, 1.83] | 0.99× |

### Syscall Audit on `tree_count_1t` (10,000 Files, Measured via `ptrace(PTRACE_SYSCALL)`)

| Runner | Total Syscalls | `openat` | `read` | `close` | `getdents64` | `fstatfs` | `io_uring_enter` | vs Stock |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `bgrep-stock` | 30,594 | 10,113 | 10,003 | 10,104 | 202 | 100 | 0 | 1.0× |
| `kgrep 0.1.3` | 30,615 | 10,121 | 10,022 | 10,111 | 202 | 1 | 0 | 1.0× |
| `bgrep-mallow` (`MALLOW_IOURING=0`) | 30,611 | 10,121 | 10,003 | 10,104 | 202 | 1 | 0 | 1.0× |
| **`bgrep-mallow` (`pkg/iouring`)** | **644** | **114** | **3** | **106** | **202** | **1** | **34** | **47.5× fewer** |

**Honest breakdown:**
* **All 9 / 9 literal workloads:** Mallow `bgrep` leads `bgrep-stock`, `kgrep 0.1.3`, and `rg 16.0.0` across every single-file, single-threaded multi-file, and multithreaded multi-file workload (with 95% bootstrap CIs strictly above `1.00×` vs `kgrep` on 8 of 9 literal workloads, and `1.03×` on `log_rare_1t`).
* **Single-threaded 10k-file tree (`tree_count_1t`):** Lean-proved `pkg/iouring` cuts total syscalls by **47.5×** (`30,615` -> `644`, **34 `io_uring_enter` calls** for 10,000 files) and beats `kgrep` by **1.18×** (`12.79 ms` vs `15.10 ms`) and `rg` by **1.95×**. Note that Linux `io_uring` executes `IORING_OP_OPENAT` via kernel `io-wq` threads, so process CPU time (`CPU S/M = 0.93×`) includes kernel worker overhead while cutting wall time by 17%.
* **Multithreaded directory walks (`tree_count_mt`, `repo_count_mt`):** Binary-tree worker pre-warming + `CLOSE_RANGE_UNSHARE` + TLS `st_dev` short-EOF caching + 64 KiB L1/L2-hot streaming reads beat stock `bgrep` by **2.99×** (`1.94 ms` vs `5.79 ms`, **4.30× less CPU**) on `tree_count_mt` and **1.44×** (`3.26 ms` vs `4.70 ms`) on `repo_count_mt` — reclaiming both crowns from `kgrep 0.1.3` (**1.12×** and **1.04×**, both 95% CIs strictly > 1.00×) and beating `rg 16.0.0` by **4.31×** and **2.21×**.
* **Untouched regex control (`log_regex_1t`):** `4.27 ms` vs `4.23 ms` (`0.99× [0.94, 1.04]`, zero regression).

**Parity verification:**
* **10 / 10 spotlight workloads:** **0 bytes different** across stdout and exit status (`stock == mallow == MALLOW_BGREP=0 == MALLOW_IOURING=0 == kgrep == rg`; sorted line-multiset equality for directory walks).
* **60 single-file edge cases × 5 modes (`avx512`, `avx2`, `base`, `MALLOW_BGREP=0`, `MALLOW_IOURING=0`) + `kgrep` + `rg`:** **0 bytes different**.
* **16 directory-walk edge cases × 3 modes (`default`, `MALLOW_BGREP=0`, `MALLOW_IOURING=0`) vs `rg 16.0.0`:** `.gitignore` subdirectories, `--no-ignore`, `--hidden`, `-I`, `--include-zero`, UTF-16 LE BOM, early NUL (< 64 KiB), late NUL (> 64 KiB), symlinks, 64 KiB boundary straddles, > 200 KiB single lines, and mixed multi-root walks — **0 bytes different**.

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
* Loads `log50m.txt` (48.01 MiB, 500,000 lines) into RTX 5070 Ti VRAM **once** (`DO NOT EVICT`) and executes [`bgrep_ptx.mlw`](bgrep_ptx.mlw) (`bgrep_gpu_count_lines_u32x4`), a Lean-certified PTX kernel (`ptx-race: all legal grids`, `tv: compared 1/1 procs`, `requires_align16` on `hay`) using an exact associative 4-field line-match monoid `(count, has_nl, pre_hit, suf_hit)` packed in 1 `u32` with ascending warp-shuffle reduction — **zero CPU fallback even at 100% hit density**.
* Verified in the same `run_bench.sh` run on NVIDIA GeForce RTX 5070 Ti (driver `620.85.02`): **0 mismatches / 0 bytes different** across all 200 queries (`MALLOW_GPU=1` vs `MALLOW_GPU=0` warm AVX-512 fallback).

| Density Bucket | Queries (`N_q`) | Warm AVX-512 CPU (ms) | CPU GB/s | **Resident GPU (ms)** | **GPU GB/s** | **GPU Speedup** |
|---|---:|---:|---:|---:|---:|---:|
| `absent` (0 hits) | 50 | 0.695 | 72.4 | **0.093** | **540.5** | **7.46×** |
| `rare` (< 0.5%) | 30 | 2.012 | 25.0 | **0.227** | **222.1** | **8.88×** |
| `medium` (0.5%–15%) | 60 | 1.686 | 29.9 | **0.274** | **183.9** | **6.16×** |
| `common` (15%–90%) | 20 | 2.307 | 21.8 | **0.255** | **197.7** | **9.06×** |
| `dense` (90%–100%) | 40 | 1.274 | 39.5 | **0.248** | **203.0** | **5.14×** |

| Regime (200-Query Stream in Same Warm Process) | Total Wall Time | Per-Query Avg | Effective Bandwidth | Speedup vs Warm AVX-512 | Crossover (`N*`) |
|---|---:|---:|---:|---:|---:|
| Warm AVX-512 CPU stream | 333.31 ms | 1.667 ms | 30.2 GB/s | 1.00× | — |
| **Resident GPU steady-state** | **42.66 ms** | **0.213 ms** | **236.0 GB/s** | **7.81×** | 1 query |
| **Resident GPU + VRAM upload** (`3.23 ms`, 15.6 GB/s) | **45.88 ms** | **0.229 ms** | — | **7.26×** | **5 queries** |
| **Resident GPU + cold CUDA init/JIT + upload** (`122.97 ms`) | **165.62 ms** | **0.828 ms** | — | **2.01×** | **95 queries** |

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

(`KGREP_BIN` is optional — if omitted, `run_bench.sh` auto-detects `kgrep` from `PATH` or falls back cleanly to the 3-way race against stock `bgrep` and `rg`. Set `SKIP_GPU=1` on CPU-only machines.)
