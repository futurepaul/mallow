# `mallow_search` (`pkg/search`)

Self-contained Mallow standard library package providing **0-`unsafe`, 100% bounds-elided, Lean-verified AVX2+BMI2 byte and literal search kernels** for Blood `v0.0.26` and C11 (`x86_64`).

## Exported Kernels (`search.mlw`)

Target: `target x86_64(+avx2, +bmi2);` — **0 `unsafe`**, **92/92 (100%) bounds elided**, **0 assumptions**, **0 B stack frame**, **in-process Lean `MachCheck OK`**.

| Symbol | Signature | Implementation |
| --- | --- | --- |
| `mw_memchr_u8` | `(hay: slice<u8>, needle: u8) -> u64` (`ensures ret <= hay.len`) | 4× unrolled 128 B/iter AVX2 `vpbroadcastb` + `vpcmpeqb` + `vpmovmskb` + `tzcnt`, 32 B / 16 B SIMD, scalar tail |
| `mw_count_byte_u8` | `(hay: slice<u8>, needle: u8) -> u64` | 4× unrolled 128 B/iter AVX2 `vpcmpeqb` + `vpmovmskb` + `popcnt`, 32 B / 16 B SIMD, scalar tail |
| `mw_find_literal_u8` | `(hay: slice<u8>, needle: slice<u8>) -> u64` (`ensures ret <= hay.len`) | 1-byte `memchr` fast path; 2+ byte two-byte SIMD filter (`needle[0]` + `needle[len-1]`) 4× unrolled 128 B/iter + interior byte verification on hits |
| `mw_count_matching_lines_u8` | `(hay: slice<u8>, needle: slice<u8>) -> u64` | Single-pass AVX2 literal search advancing straight to the next `\n` via AVX2 `vpcmpeqb` + `tzcnt` (multi-match lines count once) |

## Blood `v0.0.26` Usage (One-Line Layer Swap)

Declare `needs { mallow_search.Search }` in library code and choose the implementation at the application boundary in **one line**:

```blood
namespace app

fn count_hits(data: [u8], pat: [u8]) -> u64 needs { mallow_search.Search } {
    mallow_search.Search.mw_count_matching_lines_u8(data, pat)
}

pub fn main() -> u8 {
    let data = "alpha\nneedle one needle\nbeta\n"
    let simd_hits = provide { mallow_search.Search.Live } {
        count_hits(data, "needle")
    }
    let scalar_hits = provide { mallow_search.Search.Scalar } {
        count_hits(data, "needle")
    }
    if simd_hits == scalar_hits { 0 } else { 1 }
}
```

- `mallow_search.Search.Live` — bundle supplying the Lean-verified Mallow AVX2 kernels (`vendor/search.s` + `vendor/abi.s`).
- `mallow_search.Search.Scalar` — pure-Blood scalar reference layer with identical semantics.

## C11 Usage

Include `include/mallow_search.h` and link against the Lean-verified ELF64 object (`search.o`) and `vendor/abi.s`:

```sh
PATH="" MALLOW_CERT_BIN=/bin/false mallow build --deny-unsafe --emit elf -o search.o search.mlw
cc -std=c11 -O2 -Wall -Wextra -Werror guard_test.c search.o vendor/abi.s -o guard_test
./guard_test
```

## Verification Summary

- `mallow fmt --check search.mlw`: canonical formatting OK.
- `mallow check --deny-unsafe --certify-inproc --assumptions search.mlw`: `procs=4, bounds elided=92/92, max stack=0B`, `assumptions: none (0 trust boundaries)`, `LEAN CERTIFIED (4 safe proc(s), 0 unsafe skipped)`.
- `PATH="" MALLOW_CERT_BIN=/bin/false mallow build --deny-unsafe --emit elf -o search.o search.mlw`: `MachCheck OK`, `6,950` bytes direct ELF64.
- `mallow freeze` + `verify-freeze`: 48/48 vectors bit-exact on all 4 exported procs (`*.freeze`).
- `guard_test.c`: **27,878** kernel calls across lengths `0..129` (plus multi-block `130..515`) flush against both leading and trailing `PROT_NONE` guard pages — **PASS**.
- `BLOOD_JOBS=2 blood check && blood lint && blood test`: 0 lint findings, 2/2 tests passed.

## Kernel Microbenchmarks (33.74 MiB Corpus, AMD Ryzen 9 9950X3D)

Measured via `bench_kernels.c` linked directly against Lean-verified `search.o` (median of 31 runs):

| Kernel | Median Latency | Throughput |
| --- | ---: | ---: |
| `mw_memchr_u8` (full scan, absent byte) | `0.405 ms` | **87.31 GB/s** |
| `mw_count_byte_u8` (`'\n'` line count) | `0.401 ms` | **88.20 GB/s** |
| `mw_find_literal_u8` (1-byte fast path) | `0.384 ms` | **92.06 GB/s** |
| `mw_find_literal_u8` (21-byte absent literal) | `0.454 ms` | **77.87 GB/s** *(2.02× glibc `memmem` at 38.52 GB/s)* |
| `mw_count_matching_lines_u8` (rare symbol) | `0.469 ms` | **75.36 GB/s** |
| `mw_count_matching_lines_u8` (medium symbol) | `0.462 ms` | **76.62 GB/s** |
