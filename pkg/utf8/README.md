# `mallow_utf8` (`pkg/utf8`)

Lean-certified, multi-tier RFC 3629 UTF-8 validation with zero `unsafe`, 100% bounds-check elision, 100% CFG-TV coverage, and runtime CPUID dispatch.

## Contract & RFC 3629 Truth Table

Two entry points are provided across every tier (see [mallow_utf8.h](include/mallow_utf8.h)):

- `mw_utf8_validate(src, len) -> u64`: returns `1` if `src[0..len)` is valid RFC 3629 UTF-8, `0` otherwise. Matches `simdutf::validate_utf8`.
- `mw_utf8_validate_with_errors(src, len) -> u64`: returns `len` if valid, or the exact 0-based byte offset of the first invalid sequence. Matches `simdutf::validate_utf8_with_errors(...).count`.

Accepted byte sequences (RFC 3629):

| Length | Byte 0 | Byte 1 | Byte 2 | Byte 3 | Unicode range |
| --- | --- | --- | --- | --- | --- |
| 1 | `0x00..0x7F` | — | — | — | U+0000..U+007F |
| 2 | `0xC2..0xDF` | `0x80..0xBF` | — | — | U+0080..U+07FF |
| 3 | `0xE0` | `0xA0..0xBF` | `0x80..0xBF` | — | U+0800..U+0FFF |
| 3 | `0xE1..0xEC`, `0xEE..0xEF` | `0x80..0xBF` | `0x80..0xBF` | — | U+1000..U+CFFF, U+E000..U+FFFF |
| 3 | `0xED` | `0x80..0x9F` | `0x80..0xBF` | — | U+D000..U+D7FF |
| 4 | `0xF0` | `0x90..0xBF` | `0x80..0xBF` | `0x80..0xBF` | U+10000..U+3FFFF |
| 4 | `0xF1..0xF3` | `0x80..0xBF` | `0x80..0xBF` | `0x80..0xBF` | U+40000..U+FFFFF |
| 4 | `0xF4` | `0x80..0x8F` | `0x80..0xBF` | `0x80..0xBF` | U+100000..U+10FFFF |

All invalid classes are rejected with exact offset: overlong 2/3/4-byte encodings (`C0..C1`, `E0 80..9F`, `F0 80..8F`), UTF-16 surrogates (`ED A0..BF`), codepoints `> U+10FFFF` (`F4 90..BF`, `F5..FF`), unexpected continuation bytes (`80..BF`), missing continuations, and truncated sequences at EOF or crossing 16-, 32-, 64-, and 128-byte SIMD boundaries.

## Architecture Tiers & Lean Certification

Runtime dispatch via `MALLOW_CPU_TIER=auto|avx512|avx2|base|scalar` selects the best tier at run time. All kernels pass `mallow fmt --check` and `mallow check --deny-unsafe --require-tv-all`:

| Module | Target | Algorithm | Lean | CFG-TV | Bounds Elided | Max Stack |
| --- | --- | --- | --- | --- | --- | --- |
| `utf8_scalar.mlw` | `x86_64` | 16 B SWAR ASCII skip + exact RFC 3629 validator | Certified | 3/3 (100%) | 9/9 (100%) | 8 B |
| `utf8_scalar.mlw` | `arm64` | 16 B SWAR ASCII skip + exact RFC 3629 validator | Certified | 3/3 (100%) | 9/9 (100%) | 16 B |
| `utf8_scalar.mlw` | `wasm32` | 16 B SWAR ASCII skip + exact RFC 3629 validator | Certified | 3/3 (100%) | 9/9 (100%) | 0 B |
| `utf8_avx2.mlw` | `x86_64(+avx2, +bmi2)` | 128 B/iter YMM ASCII bypass + 256 B/iter Keiser/Lemire 3-LUT | Certified | 3/3 (100%) | 67/67 (100%) | 16 B |
| `utf8_avx512.mlw` | `x86_64(+avx2, +bmi2, +avx512f, +avx512bw, +avx512vl)` | 512 B/iter ZMM ASCII preamble + adaptive 64 B / 256 B pure-ZMM 5-LUT Keiser/Lemire + masked 1..63 B tail | Certified | 3/3 (100%) | 62/62 (100%) | 16 B |
| `utf8_arm64.mlw` | `arm64` (ELF64 & Mach-O64) | 256 B/iter NEON ASCII fast-path + leaf 64 B/iter NEON `ext`+`tbl` Keiser/Lemire (with 16 B stack scratch from `api.c`) | Certified | 11/11 (100%) | 92/92 (100%) | 48 B |

> **Note on AVX-512 VBMI/VBMI2:** Today's `utf8_avx512.mlw` targets baseline AVX-512F/BW/VL (without `vpermb`, `vpmovb2m`, or `valignd`). On non-ASCII text, it implements Keiser/Lemire in pure 512-bit ZMM using overlapping loads and 5 `vpshufb` LUTs. An `avx512vbmi2` tier can be added alongside it once those instructions land in Mallow's ISA.

## Building, Packing & Verification

```sh
# Rebuild and verify vendor/ against Lean-certified archives + guard-page tests at every tier
pkg/utf8/build_pack.sh              # verify only (fails if vendor/ is stale)
pkg/utf8/build_pack.sh --update     # regenerate vendor/ from .mlw sources

# Certify any tier directly (including Wasm32 or ARM64 Mach-O)
mallow check --deny-unsafe --require-tv-all pkg/utf8/utf8_avx512.mlw
mallow build --deny-unsafe --require-tv-all --target wasm32 --emit wasm -o utf8_scalar.wasm pkg/utf8/utf8_scalar.mlw
mallow build --deny-unsafe --require-tv-all --target arm64 --emit macho -o utf8_arm64.macho.o pkg/utf8/utf8_arm64.mlw
```

### Differential Verification vs Upstream `simdutf`

`test_utf8.c` verifies every 1-byte (`256`), every 2-byte (`65,536`), exhaustive 3-byte and 4-byte boundary classes, every length `0..515` with leading and trailing `PROT_NONE` guard pages, every error offset crossing 16/32/64/128-byte boundaries, and 100,000+ randomized valid/corrupted UTF-8 inputs up to 1 MB:

| Platform / Target | Tiers Verified | Differential Oracle | Total Checks | Discrepancies |
| --- | --- | --- | --- | --- |
| Linux x86_64 | `scalar`, `avx2`, `avx512`, `auto` | `simdutf` (`icelake`) | 6,365,176 | **0** |
| macOS ARM64 (Mach-O) | `arm64_swar`, `arm64_neon`, `auto` | `simdutf` (`arm64`) | 4,773,882 | **0** |
| Wasm32 (Node.js) | `wasm32` (`utf8_scalar.wasm`) | V8 `TextDecoder('utf-8', {fatal:true})` + RFC 3629 ref | 171,638 | **0** |

## Head-to-Head Benchmarks vs Upstream `simdutf`

Measured using [bench_utf8.c](bench_utf8.c): warmup + **median of 15 samples** in decimal GB/s (`10^9` bytes/s), compiled with `clang++ -std=c++20 -O3 -march=native` (Linux, pinned with `taskset -c 0`) and Apple Clang `-std=c++20 -O3 -mcpu=native` (macOS).

To reproduce against a local checkout of `simdutf` single-header amalgamation in `<simdutf-dir>`:

```sh
clang++ -O3 -march=native -std=c++20 -c <simdutf-dir>/simdutf.cpp -o simdutf.o
cc -std=c11 -O3 -Ipkg/utf8/vendor -c pkg/utf8/vendor/utf8_pack_dispatch.c -o dispatch.o
cc -std=c11 -O3 -Ipkg/utf8/vendor -c pkg/utf8/vendor/api.c -o api.o
cc -c pkg/utf8/vendor/utf8_scalar.S -o utf8_scalar.o
cc -c pkg/utf8/vendor/utf8_avx2.S -o utf8_avx2.o
cc -c pkg/utf8/vendor/utf8_avx512.S -o utf8_avx512.o
clang++ -std=c++20 -O3 -march=native -DSIMDUTF_REF -Ipkg/utf8 -I<simdutf-dir> \
  -x c++ pkg/utf8/bench_utf8.c -x none \
  api.o dispatch.o utf8_scalar.o utf8_avx2.o utf8_avx512.o simdutf.o -o bench_utf8_simdutf
taskset -c 0 ./bench_utf8_simdutf
```

### AMD Ryzen 9 9950X3D (Linux x86_64, `taskset -c 0`)

`simdutf` selects `icelake` (AVX-512 VBMI/VBMI2 with `vpermb`, `vpmovb2m`, `valignd`). Mallow uses AVX-512F/BW/VL (without VBMI/VBMI2).

| Dataset | Size | Mallow `scalar` | Mallow `avx2` | Mallow `avx512` | `simdutf` (`icelake`) | `avx512 / simdutf` |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Pure ASCII | 64 B | 23.36 GB/s | 28.57 GB/s | **34.27 GB/s** | 42.87 GB/s | 0.80x |
| Pure ASCII | 4 KB | 37.15 GB/s | 217.52 GB/s | **578.92 GB/s** | 504.73 GB/s | **1.15x** |
| Pure ASCII | 1 MB | 42.51 GB/s | 163.40 GB/s | **208.57 GB/s** | 199.60 GB/s | **1.04x** |
| Pure ASCII | 16 MB | 41.90 GB/s | 135.21 GB/s | **159.92 GB/s** | 161.67 GB/s | **0.99x** |
| Western European (~95% ASCII) | 64 B | 2.36 GB/s | 17.81 GB/s | **18.71 GB/s** | 33.27 GB/s | 0.56x |
| Western European (~95% ASCII) | 4 KB | 4.44 GB/s | 37.18 GB/s | **60.64 GB/s** | 137.04 GB/s | 0.44x |
| Western European (~95% ASCII) | 1 MB | 4.63 GB/s | 38.27 GB/s | **58.98 GB/s** | 103.29 GB/s | 0.57x |
| Western European (~95% ASCII) | 16 MB | 4.61 GB/s | 38.05 GB/s | **61.20 GB/s** | 121.48 GB/s | 0.50x |
| Dense CJK/Emoji (0% ASCII) | 64 B | 2.98 GB/s | 17.21 GB/s | **18.34 GB/s** | 17.81 GB/s | **1.03x** |
| Dense CJK/Emoji (0% ASCII) | 4 KB | 2.86 GB/s | 38.01 GB/s | **61.45 GB/s** | 80.50 GB/s | 0.76x |
| Dense CJK/Emoji (0% ASCII) | 1 MB | 3.43 GB/s | 38.26 GB/s | **61.03 GB/s** | 69.24 GB/s | **0.88x** |
| Dense CJK/Emoji (0% ASCII) | 16 MB | 2.82 GB/s | 37.29 GB/s | **59.63 GB/s** | 72.94 GB/s | 0.82x |

### Apple M4 Pro (macOS ARM64 Mach-O)

`simdutf` selects `arm64` (NEON with `umaxv`+`fmov` 2-instruction ASCII check). Mallow uses safe NEON without `SimdToGpr` (`fmov`), amortizing the `scratch` check across 256 B ASCII blocks and 1 KB dense UTF-8 bursts.

| Dataset | Size | Mallow `arm64_swar` | Mallow `arm64_neon` | `simdutf` (`arm64`) | `neon / simdutf` |
| --- | --- | ---: | ---: | ---: | ---: |
| Pure ASCII | 64 B | 9.70 GB/s | **11.02 GB/s** | 9.64 GB/s | **1.14x** |
| Pure ASCII | 4 KB | 47.39 GB/s | **129.06 GB/s** | 130.06 GB/s | **0.99x** |
| Pure ASCII | 1 MB | 55.28 GB/s | **101.68 GB/s** | 112.22 GB/s | **0.91x** |
| Pure ASCII | 16 MB | 65.03 GB/s | **108.24 GB/s** | 115.70 GB/s | **0.94x** |
| Western European (~95% ASCII) | 64 B | 1.69 GB/s | **8.11 GB/s** | 11.25 GB/s | 0.72x |
| Western European (~95% ASCII) | 4 KB | 4.09 GB/s | **17.92 GB/s** | 36.87 GB/s | 0.49x |
| Western European (~95% ASCII) | 1 MB | 4.10 GB/s | **19.66 GB/s** | 45.65 GB/s | 0.43x |
| Western European (~95% ASCII) | 16 MB | 4.06 GB/s | **19.67 GB/s** | 44.41 GB/s | 0.44x |
| Dense CJK/Emoji (0% ASCII) | 64 B | 1.47 GB/s | **8.56 GB/s** | 11.41 GB/s | 0.75x |
| Dense CJK/Emoji (0% ASCII) | 4 KB | 1.56 GB/s | **17.94 GB/s** | 20.61 GB/s | **0.87x** |
| Dense CJK/Emoji (0% ASCII) | 1 MB | 1.57 GB/s | **17.81 GB/s** | 21.16 GB/s | **0.84x** |
| Dense CJK/Emoji (0% ASCII) | 16 MB | 1.55 GB/s | **17.81 GB/s** | 20.73 GB/s | **0.86x** |

*Analysis:* On Pure ASCII, Mallow matches or beats `simdutf` on both Ryzen 9 9950X3D (**578.9 GB/s**, `1.15x` at 4 KB) and Apple M4 Pro (**129.1 GB/s**, `0.99x` at 4 KB). On Dense CJK/Emoji, Mallow reaches `0.76x–0.88x` of `simdutf:icelake` without VBMI `vpermb`/`valignd` and `0.84x–0.87x` of `simdutf:arm64`. The Western European (~95% ASCII) delta (`0.44x–0.57x`) is directly explained by single-instruction per-block ASCII test instructions (`vpmovb2m` on AVX-512BW and `umaxv`+`fmov` on ARM64) that are not yet in Mallow's safe ISA.
