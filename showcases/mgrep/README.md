# `mgrep`

Fast literal file and directory search CLI written in **Blood `v0.0.26`**, backed by **Mallow Lean-verified AVX2 kernels** (`mallow_search.Search.Live`) with a one-line pure-Blood scalar toggle (`--scalar` -> `mallow_search.Search.Scalar`).

## Usage

```sh
mgrep [-c] [-n] [--scalar] <pattern> <file-or-dir...>
```

| Flag | Description |
| --- | --- |
| `-c`, `--count` | Print only matching line counts (`<count>` for a single file, `<path>:<count>` for multiple files / directories) |
| `-n`, `--line-number` | Prefix each matching line with its 1-based line number |
| `--scalar` | Switch from `provide { mallow_search.Search.Live }` (Mallow AVX2) to `provide { mallow_search.Search.Scalar }` (pure Blood) |
| `-h`, `--help` | Show help |

## Architecture

- **Zero-copy L2-hot streaming I/O:** Reads files in 256 KiB chunks via `std.sys.Fs.open` + `std.sys.Fs.read_some`, aligning each chunk to the last `\n` so multi-megabyte and multi-gigabyte files scan in constant memory with zero huge heap allocations.
- **All four `mallow_search.Search` kernels in production:**
  - `-c` mode delegates each chunk directly to `mw_count_matching_lines_u8`.
  - Line-output mode uses `mw_find_literal_u8` to jump between matches, `mw_memchr_u8` to find line endings, and `mw_count_byte_u8` to advance `-n` line numbers across non-matching spans.
- **One-line backend swap in `src/main.blood`:**
  ```blood
  if opts.scalar {
      provide { mallow_search.Search.Scalar } { run_search(opts) }
  } else {
      provide { mallow_search.Search.Live } { run_search(opts) }
  }
  ```

## Build & Test

```sh
BLOOD_JOBS=2 blood check
BLOOD_JOBS=2 blood lint
BLOOD_JOBS=2 blood test
BLOOD_JOBS=2 blood build --release -o ./mgrep
```

All checks pass with **0 lint findings** and **5/5 workspace tests passing** (covering CLI parsing, Live/Scalar parity, empty patterns, and multi-block buffers).

## Parity & Benchmarks (33.74 MiB Corpus, AMD Ryzen 9 9950X3D)

- **Parity:** 100% byte-for-byte identical output and exit codes across `mgrep` (`Search.Live`), `mgrep --scalar` (`Search.Scalar`), and `rg -F --no-heading --color=never` on single-file (`default`, `-n`, `-c`, absent/rare/medium patterns) and recursive directory searches.
- **End-to-End CLI Throughput** (35,376,320 B corpus, warm page cache, median of 15 runs):

| Workload | `mgrep` (Mallow AVX2) | `mgrep --scalar` (Pure Blood) | `rg -F` (ripgrep) | `grep -F` (GNU grep) | Live vs Scalar | Live vs `rg -F` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `-c` rare (`MachCheckStatus`) | **2.137 ms (16.55 GB/s)** | 9.133 ms (3.87 GB/s) | 2.972 ms (11.90 GB/s) | 0.580 ms (61.02 GB/s) | **4.27×** | **1.39×** |
| `-c` absent (`ZZZ_NOT_IN_CORPUS_999`) | **2.021 ms (17.50 GB/s)** | 8.631 ms (4.10 GB/s) | 3.004 ms (11.77 GB/s) | 5.101 ms (6.94 GB/s) | **4.27×** | **1.49×** |
| `-n` rare (`MachCheckStatus`) | **1.780 ms (19.87 GB/s)** | 10.047 ms (3.52 GB/s) | 3.290 ms (10.75 GB/s) | 0.582 ms (60.74 GB/s) | **5.64×** | **1.85×** |
| `-n` medium (`vpmovmskb`) | **2.029 ms (17.44 GB/s)** | 12.170 ms (2.91 GB/s) | 3.683 ms (9.61 GB/s) | 0.779 ms (45.39 GB/s) | **6.00×** | **1.82×** |
