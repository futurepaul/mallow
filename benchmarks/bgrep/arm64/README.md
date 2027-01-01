# Lean-Certified ARM64 NEON `bgrep` on Apple Silicon (Apple M4 Pro)

This directory contains a standalone, **Lean-certified memory-safe ARM64 NEON** literal-search hot loop for Blood's `bgrep` (`v0.1.9` from Blood `0.0.28`), built natively on macOS `arm64` using the standalone 7 MB **`mallow v0.1.0`** binary (zero Lean installation, zero Homebrew dependencies required).

It keeps unmodified `bgrep`'s exact CLI, public API, zero extra dynamic dependencies (`libSystem.B.dylib` only), and pure-Blood fallback under `MALLOW_BGREP=0`, while swapping the literal line-counting hot loop to 7 Lean-certified ARM64 NEON kernels compiled to a 10,063-byte Mach-O object file.

---

## Hardware & Software Environment

| Component | Details |
|---|---|
| Machine | Apple M4 Pro (12 cores: 8 performance + 4 efficiency, 48 GiB unified memory, 16 KiB pages) |
| OS / Kernel | macOS `26.7.3` (Build `25G342`, `Darwin 25.6.0 arm64`) |
| Mallow Compiler | `mallow 0.1.0` (`mallow-v0.1.0-macos-arm64.tar.gz` via `scripts/install.sh --version v0.1.0`) |
| Blood Compiler | `blood 0.0.30` (`#76630ce8`) |
| Target App | Unmodified Blood `0.0.28` `apps/bgrep` (`bgrep 0.1.9`) |
| Baselines | Stock `bgrep 0.1.9`, `ripgrep 14.1.1` (`rg`), macOS `/usr/bin/grep` (`BSD grep 2.6.0-FreeBSD -F -c`, `LC_ALL=C`) |
| Corpus (`log50m.txt`) | 50,347,177 bytes (48.01 MiB, 500,000 lines), SHA-256 `5cd8bb327d8124c941add4ff761722957628528ea7ac02b142b62b2ff62663a4` |
| Corpus (`tree/`) | Official Blood `bench/README.md` 10,000-file tree (100 dirs × 100 files, every 37th holds `NEEDLE_A`) |

---

## Lean Certification Ledger (`--deny-unsafe --require-tv-all`, 0 Trust Boundaries)

Compiled and verified natively on Apple M4 Pro with `mallow 0.1.0` (and cross-verified bit-identically on Linux `x86_64`):

```bash
mallow build --target arm64 --deny-unsafe --require-tv-all --emit macho \
  --tv-report --assumptions -o bgrep_arm64.o bgrep_arm64.mlw
mallow verify bgrep_arm64.o --against bgrep_arm64.mlw
```

| Source | Target / Format | Safe Procs | Unsafe | Bounds Elided | CFG-TV Compared | Max Stack | Artifact Verify |
|---|---|---:|---:|---:|---:|---:|---|
| [`bgrep_arm64.mlw`](bgrep_arm64.mlw) | `arm64` Mach-O (M4 Pro native) | 7 | 0 | **267 / 267 (100%)** | **7 / 7 (100%)** | **0 B** | `LEAN VERIFIED` (`10,063 B`) |
| [`bgrep_arm64.mlw`](bgrep_arm64.mlw) | `arm64` Mach-O (Linux cross-build) | 7 | 0 | **267 / 267 (100%)** | **7 / 7 (100%)** | **0 B** | `LEAN VERIFIED` (`10,063 B`) |
| [`bgrep_arm64.mlw`](bgrep_arm64.mlw) | `arm64` ELF64 (Linux cross-build) | 7 | 0 | **267 / 267 (100%)** | **7 / 7 (100%)** | **0 B** | `LEAN VERIFIED` (`10,680 B`) |

* **Zero trust boundaries:** `assumptions: none (0 trust boundaries)` — every memory access, SIMD vector load, and tail boundary is statically proven in-bounds by Lean.
* **Bit-identical cross-compilation:** Native macOS `arm64` Mach-O and Linux `x86_64 -> arm64` Mach-O produce identical SHA-256 `0c4b7615e8aa0905e7a33f8eaf8360af98e7c74978f5664f24b03d4a764adc65`.
* **Dynamic dependencies (`otool -L bgrep-mallow`):** identical to unmodified `bgrep-stock` (`/usr/lib/libSystem.B.dylib` only).

### ARM64 NEON Kernel Architecture ([`bgrep_arm64.mlw`](bgrep_arm64.mlw))

All 7 exported kernels use baseline ARMv8-A AdvSIMD (NEON) instructions with zero callee-saved spills (`max stack=0B`), a caller-owned 32-byte `align(16)` stack `Scratch` struct (thread-safe), and exact scalar tails with zero out-of-bounds over-reads:

1. **`bgrep_find_byte_arm64`** — 512 B/iter (32 × 16 B) `eor + umin` tree-reduced byte scanner amortizing Apple Silicon store-to-load forwarding latency across 4 cache lines (~123 GB/s in L2 / ~100 GB/s DRAM on M4 Pro; 2.37× faster than Apple `libc` `memchr` in L2).
2. **`bgrep_count_rare_u32_arm64`** — Self-contained 256 B/iter rare-byte scanner with inline `u32` verification and inline 64 B / 16 B NEON `\n` skipping (~93 GB/s, zero C round-trips on sparse 4–8 B literals such as `NEEDLE_A`).
3. **`bgrep_count_m4_arm64`** — Double-buffered 128 B/iter single-load branchless counter for 4-byte literals (`INFO`, `WARN`). Packs `[cand, nl]` bitmasks into one 128-bit vector via `ext+ext`, alternates `sc[0]` / `sc[16]` to hide M4 Pro store-forwarding latency, and verifies single-hit blocks branchlessly with carry-borrow `popcnt` (~24.2 GB/s, completely general with zero column assumptions).
4. **`bgrep_count_pair_u32_arm64`** — Zero-reload 128 B/iter dual-probe carry-borrow counter for 4–8 B literals (`ERROR`). Keeps all 8 × 16 B probe vectors live in NEON registers across the `umin` gate so hitting blocks unpack with zero reloads (~37.7 GB/s).
5. **`bgrep_prefix_u64_arm64`** — Double-buffered 128 B/iter streaming `\n` bitmask + `u64` prefix-streak counter for 8–16 B anchored literals (`2026-12-10`), falling back cleanly at the exact offset of the first non-prefix line (~35.0 GB/s).
6. **`bgrep_count_pair_u64_arm64`** — 64 B/iter dual-probe carry-borrow line counter for general 9–16 B literals.
7. **`bgrep_count_pair_gen_arm64`** — 64 B/iter dual-probe carry-borrow line counter for arbitrary literal lengths (`>= 1` B).

---

## "Fail Publicly Once" Safety Receipt (`E0341`)

Loosening the 16-byte SIMD tail guard in `bgrep_find_byte_arm64` so a 16-byte `ldr` can run when fewer than 16 bytes remain (e.g., reading past the end of a 17-byte buffer):

```diff
-  if hay.len >= 16 {
-    lease last16: u64 = hay.len - 16;
+  if hay.len >= 1 {
+    lease last16: u64 = hay.len - 1;
     while i <= last16 {
```

Running `mallow build --target arm64 --deny-unsafe --emit macho -o broken_tail.o broken_tail.mlw` on Apple M4 Pro immediately rejects the program before emitting any object file:

```text
error[E0341]: cannot prove 16-byte SIMD slice access is within bounds
  --> broken_tail.mlw:264:7
     |
 264 |       ldr x0, [hay.ptr + i];
     |       ^

time: build 110.3 ms
broken_tail exit_code=1
CONFIRMED: nonzero exit (1) and broken_tail.o NOT emitted.
```

---

## Guard-Page & Differential Parity Verification

Functional output parity (tested against unmodified stock `bgrep`, `rg 14.1.1`, `/usr/bin/grep`, and an independent scalar oracle):

* **macOS `PROT_NONE` guard-page harness ([`guard_test_arm64.c`](guard_test_arm64.c)):** Every haystack and needle placed flush against BOTH leading and trailing `mprotect(..., PROT_NONE)` guard pages (`page_size=16384` B on Apple Silicon), covering exhaustive lengths `0..145`, `511..515`, boundary lengths `0, 1, 15, 16, 17, 63, 64, 65, 127, 128, 129, 132, 144, 256, 513`, and 3,000 randomized fuzz cases across all 7 kernels + dispatcher:
  * **`PASS 39112 guard-page kernel calls (leading & trailing PROT_NONE, page=16384B, 0 mismatches, 0 over-reads)`**
* **Edge-case CLI parity:** 78 edge-case tests (`0, 1, 15, 16, 17, 63, 64, 65, 129, 132` B tails, empty files, unterminated matches, multi-match lines, prefix breaks) × 4 runtime modes (`default`, `MALLOW_CPU_TIER=neon`, `MALLOW_BGREP=0`, `MALLOW_CPU_TIER=scalar`) = **312 checks, 0 bytes different** (`stock == mallow == rg`).
* **Full workload parity:** **8 / 8 workloads, 0 bytes different** across stdout and exit status (`stock == mallow == MALLOW_BGREP=0 == rg == /usr/bin/grep`).

---

## Apple M4 Pro Benchmark Results (`BGREP_NO_CACHE=1`, `LC_ALL=C`)

**Methodology:** 31 paired interleaved runs per workload (randomized execution order per block after 3 warmup runs) measured via `os.posix_spawnp` + `os.wait4`. Medians in milliseconds, 95% paired bootstrap confidence intervals (5,000 resamples) of `median(baseline) / median(mallow)`, and paired process CPU-time ratio (`ru_utime + ru_stime`).

### Spotlight Literal Workloads (`log50m.txt`, 50.35 MB, single-threaded `-j1`)

| Workload | Stock `bgrep` (ms) | **Mallow-NEON `bgrep` (ms)** | `rg 14.1.1` (ms) | `/usr/bin/grep -F` (ms) | **vs Stock (95% CI)** | **vs `rg` (95% CI)** | **vs `grep`** | CPU S/M |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `log_count_1t (ERROR)` | 6.04 | **5.58** | 8.95 | 38.92 | **1.08×** `[1.07, 1.09]` | **1.61×** `[1.59, 1.63]` | **7.0×** | 1.09× |
| `log_rare_1t (NEEDLE_A)` | 4.97 | **4.65** | 8.57 | 262.70 | **1.07×** `[1.04, 1.12]` | **1.84×** `[1.83, 1.91]` | **56.5×** | 1.08× |
| `log_absent_1t (ABSENT)` | 4.53 | **4.50** | 8.45 | 31.14 | **1.01×** `[0.98, 1.02]` | **1.88×** `[1.85, 1.91]` | **6.9×** | 1.01× |
| `log_common_1t (INFO)` | 10.95 | **6.22** | 17.78 | 47.16 | **1.76×** `[1.75, 1.77]` | **2.86×** `[2.83, 2.88]` | **7.6×** | 1.81× |
| `log_dense_1t (2026-12-10)` | 13.34 | **5.59** | 18.06 | 78.16 | **2.39×** `[2.37, 2.42]` | **3.23×** `[3.20, 3.29]` | **14.0×** | 2.50× |

*(Note: on `log_absent_1t`, macOS `read()` syscall + process startup accounts for ~4.1 ms / ~91% of total wall time; the remaining ~0.4 ms is the 50.35 MB NEON scan running at ~123 GB/s in L2.)*

### Recursive Tree & Regex Control Workloads

| Control Workload | Stock `bgrep` (ms) | **Mallow-NEON `bgrep` (ms)** | `rg 14.1.1` (ms) | **vs Stock (95% CI)** | **vs `rg` (95% CI)** | CPU S/M |
|---|---:|---:|---:|---:|---:|---:|
| `tree_count_1t (10k)` | 93.75 | **93.73** | 106.28 | **1.00×** `[0.99, 1.00]` | **1.13×** `[1.13, 1.14]` | 1.00× |
| `tree_count_mt (10k)` | 108.82 | **107.17** | 115.31 | **1.02×** `[0.99, 1.03]` | **1.08×** `[1.06, 1.09]` | 1.01× |
| `log_regex_1t (ERR\|WARN)` *(unchanged)* | 7.51 | **7.51** | 12.66 | **1.00×** `[1.00, 1.01]` | **1.68×** `[1.68, 1.70]` | 1.00× |

---

## Reproducing on Apple Silicon

Install the standalone 7 MB `mallow v0.1.0` macOS arm64 binary (or let `run_bench_mac.sh` download it into a temporary directory automatically):

```bash
curl -fsSL https://raw.githubusercontent.com/futurepaul/mallow/v0.1.0/scripts/install.sh | bash -s -- --version v0.1.0
```

Then run the full end-to-end certification, fail-publicly `E0341` test, guard-page suite, parity check, and 31-run paired benchmark:

```bash
BLOOD_SRC=/path/to/blood-0.0.28 \
BLOOD=/path/to/blood \
RUNS=31 \
./benchmarks/bgrep/arm64/run_bench_mac.sh
```
