# `mgrep`

Fast, zero-`SIGILL` multi-tier literal file and directory search CLI written in **Blood**, backed by **Mallow Lean-4-verified kernels** (`mallow_search.Search`) spanning **NVIDIA PTX GPU, AVX-512, AVX2, Baseline x86-64 SWAR, ARM64 SWAR, and Pure Blood Scalar**.

## Usage

```sh
mgrep [-c] [-n] [--tier auto|gpu|avx512|avx2|base|scalar] [--show-tier] <pattern> <file-or-dir...>
mgrep -c [--tier auto|gpu|avx512|avx2|base|scalar] -e <pat1> [-e <pat2>...] <file-or-dir...>
mgrep [--tier <tier>] --show-tier
```

| Flag | Description |
| --- | --- |
| `-c`, `--count` | Print only matching line counts (`<count>` for a single file, `<path>:<count>` for multiple files / directories) |
| `-n`, `--line-number` | Prefix each matching line with its 1-based line number |
| `-e <pattern>` | Add a literal pattern (repeatable in `-c` mode; `--tier gpu` uploads the file once into resident RTX VRAM and executes all queries against VRAM) |
| `--tier <tier>` | Select execution tier: `auto` (default), `gpu`, `avx512`, `avx2`, `base`, `scalar` (all CPU tiers clamp safely to hardware CPUID; `gpu` silently falls back to CPU if unavailable) |
| `--scalar` | Alias for `--tier scalar` (pure Blood, zero FFI) |
| `--show-tier` | Print the resolved active execution tier (standalone or on stderr while searching) |
| `-h`, `--help` | Show help |

## Build & Test

```sh
BLOOD_JOBS=2 blood check
BLOOD_JOBS=2 blood lint
BLOOD_JOBS=2 blood test
(cd showcases/mgrep && BLOOD_JOBS=2 blood build --release -o /tmp/mgrep)
/tmp/mgrep --show-tier
```

## Parity & Benchmarks (67.64 MiB Corpus, Ryzen 9 9950X3D + RTX 5070 Ti)

Reproduce corpus & benchmarks:

```sh
# Build deterministic 67.64 MiB corpus (70,922,190 B) from repository sources:
find compiler lean pkg tests showcases examples -type f \
  \( -name '*.blood' -o -name '*.mlw' -o -name '*.lean' -o -name '*.c' \) | sort | xargs cat > /tmp/one.txt
python3 -c 'd=open("/tmp/one.txt","rb").read(); open("/tmp/corpus.txt","wb").write(d*((64*1024*1024+len(d)-1)//len(d)))'

# Verify 100% byte-identical output vs ripgrep across all 6 tiers:
for t in auto gpu avx512 avx2 base scalar; do
  diff -u <(rg -F --no-heading --color=never -n MachCheckStatus /tmp/corpus.txt) \
          <(/tmp/mgrep --tier "$t" -n MachCheckStatus /tmp/corpus.txt)
done
```

### Single-Query End-to-End CLI (67.64 MiB = 70,922,190 B, warm page cache, median of 11 runs)

| Workload | `mgrep --tier auto` (AVX-512) | `mgrep --tier avx2` | `mgrep --tier base` (SWAR) | `mgrep --tier scalar` (Blood) | `mgrep --tier gpu` (cold CLI)* | `rg -F` (ripgrep) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `-c` rare (`MachCheckStatus`) | **5.091 ms (13.93 GB/s)** | **4.265 ms (16.63 GB/s)** | 13.959 ms (5.08 GB/s) | 31.755 ms (2.23 GB/s) | 235.37 ms (0.30 GB/s) | 5.430 ms (13.06 GB/s) |
| `-c` absent (`QQQ_ABSENT_98765_MALLOW`) | **5.098 ms (13.91 GB/s)** | **4.445 ms (15.96 GB/s)** | 13.964 ms (5.08 GB/s) | 28.792 ms (2.46 GB/s) | 285.04 ms (0.25 GB/s) | 4.005 ms (17.71 GB/s) |
| `-n` rare (`MachCheckStatus`) | **4.408 ms (16.09 GB/s)** | — | 19.879 ms (3.57 GB/s) | 24.086 ms (2.94 GB/s) | — | 6.587 ms (10.77 GB/s) |

*\*Cold-process CLI `--tier gpu` time is dominated by ~230 ms of fresh-process NVIDIA CUDA driver `cuInit` + `cuCtxCreate` + PTX JIT startup. Inside a warm process (see `pkg/search/README.md` kernel table), the same Lean-4-certified RTX 5070 Ti kernels run at **19.5–20.3 GB/s** end-to-end (including PCIe H2D) and **660–697 GB/s** (`memchr`/`count_byte`/`find_literal`) / **193–399 GB/s** (`count_matching_lines`) on resident VRAM.*

### Multi-Query 16-Pattern Batch CLI (`-c -e x16` on 67.64 MiB = 1.08 GB scanned, median of 7 runs)

| Tier | Median Latency | Effective Throughput |
| --- | ---: | ---: |
| `mgrep --tier auto` (AVX-512) | **39.946 ms** | **28.41 GB/s** |
| `mgrep --tier avx512` | **41.717 ms** | **27.20 GB/s** |
| `mgrep --tier avx2` | **41.855 ms** | **27.11 GB/s** |
| `mgrep --tier base` (SWAR) | 173.961 ms | 6.52 GB/s |
| `mgrep --tier scalar` (Blood) | 279.864 ms | 4.05 GB/s |
| `mgrep --tier gpu` (resident VRAM + ~230 ms cold CUDA init) | 282.995 ms | 4.01 GB/s |
