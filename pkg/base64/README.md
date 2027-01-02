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
| `base64_avx512.mlw` | `x86_64(+avx2, +bmi2, +avx512f, +avx512bw, +avx512vl)` | Pure 512-bit ZMM 96 B→128 B encode (`vpermd`+`vpshufb`+2-table `x+102`/`x+204` LUT+masked 12/24/36 B tail) & 128 B→96 B decode (`4×vpshufb`+`vpmaddubsw`+`vpmaddwd`+`vpermd`+masked 48 B store) | Certified | 2/2 (100%) | 92/92 (100%) | 0 B |
| `base64_arm64.mlw` | `arm64` (ELF64 & Mach-O64) | Leaf NEON 48 B→64 B + 12 B→16 B encode (`tbl`+`zip`+`ushr`/`sli`) & 64 B→48 B decode (`3×tbl`+`uzp`+`ushr`/`sli`+`zip`/`tbl`, zero spills) | Certified | 6/6 (100%) | 87/87 (100%) | 16 B |

> **Note on AVX-512 VBMI/VBMI2:** Today's `base64_avx512.mlw` targets baseline AVX-512F/BW/VL (without `vpermb`, `vpmultishiftqb`, or `vpcompressb`). `simdutf`'s `icelake` backend uses `vpermb` + `vpmultishiftqb` to encode 48 B → 64 B in 5 ZMM instructions and `vpermb` to decode/validate in 1 lookup; once those VBMI/VBMI2 instructions land in Mallow (Track S1), an `avx512vbmi2` tier can close the remaining encode/decode gap cleanly.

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

`simdutf` selects `icelake` (AVX-512 VBMI/VBMI2 `vpermb` + `vpmultishiftqb`). Mallow uses AVX-512F/BW/VL (without VBMI/VBMI2).

| Operation | Input Size | Mallow `scalar` | Mallow `avx2` | Mallow `avx512` | `simdutf` (`icelake`) | `avx512 / simdutf` |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Base64 Encode | 64 B | 2.28 GB/s | **12.21 GB/s** | 11.16 GB/s | 19.66 GB/s | 0.57x |
| Base64 Encode | 4 KB | 2.52 GB/s | **39.25 GB/s** | 37.81 GB/s | 138.83 GB/s | 0.27x |
| Base64 Encode | 1 MB | 2.55 GB/s | 36.97 GB/s | **37.27 GB/s** | 60.64 GB/s | 0.61x |
| Base64 Decode | 64 B | 2.86 GB/s | **17.94 GB/s** | 17.74 GB/s | 7.44 GB/s | **2.38x** |
| Base64 Decode | 4 KB | 3.07 GB/s | 38.99 GB/s | **69.85 GB/s** | 122.46 GB/s | 0.57x |
| Base64 Decode | 1 MB | 3.09 GB/s | 38.46 GB/s | **52.87 GB/s** | 73.30 GB/s | **0.72x** |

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

*Analysis:* On short 64 B decodes, Mallow beats `simdutf` by **2.38x** on Ryzen 9 9950X3D and **1.82x** on Apple M4 Pro thanks to low-overhead entry and direct 64 B masked/NEON decode. On large Base64 decode, Mallow reaches **69.9 GB/s** on Ryzen 9 (`0.72x` at 1 MB without VBMI `vpermb`) and **17.2 GB/s** on Apple M4 Pro (`0.87x` of `simdutf:arm64`). On Base64 encode, the gap on 4 KB Ryzen 9 (`37.8` vs `138.8 GB/s`) is due to `simdutf:icelake` using 5-instruction AVX-512 VBMI (`vpermb` + `vpmultishiftqb`), while on Apple M4 Pro (`17.1` vs `26.5 GB/s`, `0.65x`) it is due to hardware `ld3`/`st4`/`tbl4`.
