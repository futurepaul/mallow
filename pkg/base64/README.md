# `mallow_base64` (`pkg/base64`)

Lean-certified, multi-tier RFC 4648 Standard Base64 encoder and strict decoder with zero `unsafe`, 100% bounds-check elision, 100% CFG-TV coverage, and runtime CPUID dispatch.

## Contract & RFC 4648 Strict Semantics

Two entry points are provided across every tier (see [mallow_base64.h](include/mallow_base64.h)):

- `mw_base64_encode(src, src_len, dst, dst_len) -> u64`:
  - Encodes `src[0..src_len)` using the RFC 4648 Standard alphabet (`A-Z`, `a-z`, `0-9`, `+`, `/`) with `=` padding.
  - Returns `((src_len + 2) / 3) * 4`, or `0` if `src_len == 0`, `src_len > 4611686018427387900`, or `dst_len` is too small.
  - Exact byte-for-byte match with `simdutf::binary_to_base64(..., simdutf::base64_default)`.
- `mw_base64_decode(src, src_len, dst, dst_len) -> u64`:
  - Strictly decodes RFC 4648 Standard Base64 into `dst[0..dst_len)`.
  - Returns decoded byte length on success, or `MW_BASE64_ERR` (`UINT64_MAX`) on any error:
    - Non-multiple-of-4 input length
    - Any byte outside `A-Z`, `a-z`, `0-9`, `+`, `/` (including ASCII whitespace)
    - Misplaced or excessive `=` padding (`=` anywhere except the final 1 or 2 bytes)
    - Non-canonical trailing unused bits (for 1 `=` pad, low 2 bits of byte `n - 2` must be `0`; for 2 `=` pads, low 4 bits of byte `n - 3` must be `0`)
    - Undersized `dst` buffer (`dst_len < decoded_len`)
  - Exact match with `simdutf::base64_to_binary_safe(..., simdutf::base64_default, simdutf::last_chunk_handling_options::strict)` on all standard Base64 inputs and single-byte injections.

## Architecture Tiers & Lean Certification

Runtime dispatch via `MALLOW_CPU_TIER=auto|avx512|avx2|base|scalar` selects the best tier at run time. All kernels pass `mallow fmt --check` and `mallow check --deny-unsafe --require-tv-all`:

| Module | Target | Algorithm | Lean | CFG-TV | Bounds Elided | Max Stack |
| --- | --- | --- | --- | --- | --- | --- |
| `base64_scalar.mlw` | `x86_64` | 64 B / 256 B LUT scalar reference | Certified | 4/4 (100%) | 53/53 (100%) | 8 B |
| `base64_scalar.mlw` | `arm64` | 64 B / 256 B LUT scalar reference | Certified | 4/4 (100%) | 53/53 (100%) | 16 B |
| `base64_scalar.mlw` | `wasm32` | 64 B / 256 B LUT scalar reference | Certified | 4/4 (100%) | 53/53 (100%) | 0 B |
| `base64_avx2.mlw` | `x86_64(+avx2, +bmi2)` | Muła/Lemire 96 B→128 B encode (`vpshufb`+`vpmulhuw`/`vpmullw`) & 64 B→48 B decode (`3×vpshufb`+`vpmaddubsw`+`vpmaddwd`) | Certified | 2/2 (100%) | 97/97 (100%) | 0 B |
| `base64_avx512.mlw` | `x86_64(+avx2, +bmi2, +avx512f, +avx512bw, +avx512vl, +avx512vbmi)` | Pure 512-bit VBMI 8x-unrolled 384 B→512 B encode (8-op `vpermb`+`vpmaddwd`+maskless `vpsrld 26`/`vpslld 24`+`vpermb` LUT + single-pass masked 1..47 B tail, zero `div`) & 512 B→384 B decode (7-op `vpermi2b` 128 B LUT+`vpmaddubsw`+`vpmaddwd`+`vpermb` pack+`vpmovb2m` error check) | Certified | 3/3 (100%) | 82/82 (100%) | 8 B |
| `base64_arm64.mlw` | `arm64` (ELF64 & Mach-O64) | Leaf NEON 48 B→64 B + 12 B→16 B encode (`tbl`+`zip`+`ushr`/`sli`) & 64 B→48 B decode (`3×tbl`+`uzp`+`ushr`/`sli`+`zip`/`tbl`, zero spills) | Certified | 6/6 (100%) | 87/87 (100%) | 16 B |

> **CPUID Dispatch (`MW_VBMI`):** `base64_avx512.mlw` requires AVX-512 VBMI (`vpermb`, `vpermi2b`, `vpmovb2m`, `kmovq`). `base64_pack_dispatch.c` checks CPUID leaf 7 ECX bit 1 (`MW_VBMI`) alongside AVX-512F/BW/VL and falls back cleanly to `avx2` or `scalar` on CPUs without VBMI.

## Building, Packing & Verification

```sh
# Rebuild and verify vendor/ against Lean-certified archives + guard-page tests at every tier
pkg/base64/build_pack.sh              # verify only (fails if vendor/ is stale)
pkg/base64/build_pack.sh --update     # regenerate vendor/ from .mlw sources

# Certify any tier directly (including Wasm32 or ARM64 Mach-O)
mallow check --deny-unsafe --require-tv-all pkg/base64/base64_avx512.mlw
mallow build --deny-unsafe --require-tv-all --target wasm32 --emit wasm -o base64_scalar.wasm pkg/base64/base64_scalar.mlw
mallow build --deny-unsafe --require-tv-all --target arm64 --emit macho -o base64_arm64.macho.o pkg/base64/base64_arm64.mlw
```

### Differential Verification vs Upstream `simdutf`

`test_base64.c` verifies all lengths `0..515` round-trip encode → decode with leading and trailing `PROT_NONE` guard pages (plus undersized `dst` checks), all 256 byte values injected at every position `0..63`, canonical trailing-bit rejection for `=` and `==` padding, malformed lengths, and random buffers up to 1 MB:

| Platform / Target | Tiers Verified | Differential Oracle | Total Checks | Discrepancies |
| --- | --- | --- | --- | --- |
| Linux x86_64 | `scalar`, `avx2`, `avx512`, `auto` | `simdutf` (`icelake`) | 365,472 | **0** |
| macOS ARM64 (Mach-O) | `arm64_neon`, `auto` | `simdutf` (`arm64`) | 182,736 | **0** |
| Wasm32 (Node.js) | `wasm32` (`base64_scalar.wasm`) | Node `Buffer` + strict RFC 4648 ref | 17,416 | **0** |

## Head-to-Head Benchmarks vs Upstream `simdutf`

Measured using [bench_base64.c](bench_base64.c): warmup + **median of 15 samples** in decimal **input GB/s** (`10^9` input bytes/s for both encode and decode), compiled with `clang++ -std=c++20 -O3 -march=native` (Linux, pinned with `taskset -c 0`) and Apple Clang `-std=c++20 -O3 -mcpu=native` (macOS).

To reproduce against a local checkout of `simdutf` single-header amalgamation in `<simdutf-dir>`:

```sh
clang++ -O3 -march=native -std=c++20 -c <simdutf-dir>/simdutf.cpp -o simdutf.o
cc -std=c11 -O3 -Ipkg/base64/vendor -c pkg/base64/vendor/base64_pack_dispatch.c -o dispatch.o
cc -std=c11 -O3 -Ipkg/base64/vendor -c pkg/base64/vendor/api.c -o api.o
cc -c pkg/base64/vendor/base64_scalar.S -o base64_scalar.o
cc -c pkg/base64/vendor/base64_avx2.S -o base64_avx2.o
cc -c pkg/base64/vendor/base64_avx512.S -o base64_avx512.o
clang++ -std=c++20 -O3 -march=native -DSIMDUTF_REF -Ipkg/base64 -I<simdutf-dir> \
  -x c++ pkg/base64/bench_base64.c -x none \
  api.o dispatch.o base64_scalar.o base64_avx2.o base64_avx512.o simdutf.o -o bench_base64_simdutf
taskset -c 0 ./bench_base64_simdutf
```

### AMD Ryzen 9 9950X3D (Linux x86_64, `taskset -c 0`)

Both `simdutf` (`icelake`) and Mallow (`avx512` with `+avx512vbmi`) use 512-bit AVX-512 VBMI (`vpermb`, `vpermi2b`, `vpmovb2m`). (`simdutf` also uses `vpmultishiftqb` in Base64 encode, which is not yet in Mallow's ISA.)

| Operation | Input Size | Mallow `scalar` | Mallow `avx2` | Mallow `avx512` (VBMI) | `simdutf` (`icelake`) | `avx512 / simdutf` |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Base64 Encode | 64 B | 2.27 GB/s | 12.24 GB/s | **19.63 GB/s** | 19.59 GB/s | **1.00x** |
| Base64 Encode | 4 KB | 2.54 GB/s | 40.13 GB/s | **79.99 GB/s** | 129.07 GB/s | 0.62x |
| Base64 Encode | 1 MB | 2.55 GB/s | 31.87 GB/s | **59.74 GB/s** | 60.66 GB/s | **0.98x** |
| Base64 Decode | 64 B | 2.84 GB/s | 16.89 GB/s | **21.69 GB/s** | 7.21 GB/s | **3.01x** |
| Base64 Decode | 4 KB | 3.19 GB/s | 39.75 GB/s | **119.89 GB/s** | 105.23 GB/s | **1.14x** |
| Base64 Decode | 1 MB | 3.19 GB/s | 38.27 GB/s | **75.63 GB/s** | 84.97 GB/s | **0.89x** |

### Apple M4 Pro (macOS ARM64 Mach-O)

`simdutf` selects `arm64` (NEON using hardware `ld3`/`st4` and 4-register `tbl4`). Mallow uses safe NEON (`ldr`/`str`, `tbl`, `zip`/`uzp`, `ushr`/`sli`) without `ld3`/`st4`/`tbl4`.

| Operation | Input Size | Mallow `c_scalar` | Mallow `arm64_neon` | `simdutf` (`arm64`) | `neon / simdutf` |
| --- | --- | ---: | ---: | ---: | ---: |
| Base64 Encode | 64 B | 3.86 GB/s | **6.59 GB/s** | 11.35 GB/s | 0.58x |
| Base64 Encode | 4 KB | 4.37 GB/s | **17.14 GB/s** | 26.46 GB/s | 0.65x |
| Base64 Encode | 1 MB | 4.34 GB/s | **17.05 GB/s** | 26.26 GB/s | 0.65x |
| Base64 Decode | 64 B | 1.81 GB/s | **9.51 GB/s** | 5.22 GB/s | **1.82x** |
| Base64 Decode | 4 KB | 1.71 GB/s | **17.17 GB/s** | 19.71 GB/s | **0.87x** |
| Base64 Decode | 1 MB | 0.57 GB/s | **16.97 GB/s** | 19.77 GB/s | **0.86x** |

*Analysis:* With AVX-512 VBMI (`vpermb` + `vpermi2b` + `vpmovb2m`), Mallow **beats `simdutf` (`icelake`) on Base64 Decode at both 64 B (3.01x, 21.7 vs 7.2 GB/s) and 4 KB (1.14x, 119.9 vs 105.2 GB/s)** and reaches **0.89x** at 1 MB (`75.6` vs `85.0 GB/s`). On Base64 Encode, the 8-instruction VBMI kernel (`vpermb` `[b2,b1,b1,b0]` + `vpmaddwd` + maskless `vpsrld 26`/`vpslld 24` + `vpermb` 64 B LUT, with division-free length/tail math) more than doubles S2 throughput: **matching `simdutf` at 64 B (1.00x, 19.63 vs 19.59 GB/s) and 1 MB (0.98x, 59.74 vs 60.66 GB/s)**, and jumping from `37.8 → 80.0 GB/s` (`0.62x`) at 4 KB — the remaining 4 KB encode delta is strictly `simdutf`'s 3-op `vpmultishiftqb` vs Mallow's 8-op bitfield extraction. On Apple M4 Pro, Mallow beats `simdutf` by **1.82x** on 64 B decode and reaches `0.86x–0.87x` on 4 KB–1 MB decode and `0.65x` on encode without `ld3`/`st4`/`tbl4`.
