# `mallow_bytes` (`pkg/bytes`)

Bytewise addition modulo 256: `dst[i] = (dst[i] + src[i]) mod 256`. The buffers must not overlap. If `src` is shorter than `dst`, `dst` is left unchanged.

`Bytes.Auto` picks the best tier at run time: AVX-512, AVX2, baseline x86-64 or ARM64. `Bytes.Scalar` is pure Blood. Set `MALLOW_CPU_TIER=auto|avx512|avx2|base|scalar` to cap the tier.

## Building and checking

`blood build` and `blood test` need no extra step. They compile the sources in `vendor/`.

Run `build_pack.sh` after you change a `.mlw` kernel, `pack.tiers` or the compiler:

```sh
scripts/build.sh                     # from the repository root: builds target/mallow
pkg/bytes/build_pack.sh              # check only: fails if vendor/ is stale
pkg/bytes/build_pack.sh --update     # replace the generated files in vendor/
pkg/bytes/build_pack.sh --update /tmp/bytes_pack  # also keep the Lean-checked archives
```

Set `MALLOW` to use another compiler binary. The script:

1. certifies every kernel and builds `libbytes_pack.a` (x86-64) and `libbytes_pack_arm64.a`
2. compares the generated files with `vendor/`
3. assembles `vendor/*.S` and compares the machine code with the archives
4. runs `guard_test.c` at every CPU tier, linked with the archive and then with `vendor/`

The ARM64 comparison needs `clang`, `llvm-ar` and `llvm-objcopy`, and is skipped without them. Archives are never committed.

| File | Written by |
| --- | --- |
| `vendor/add_{base,avx2,avx512,arm64}.S` | `mallow pack` |
| `vendor/bytes_pack.h`, `vendor/bytes_pack_dispatch.c` | `mallow pack` |
| `pack.tiers` | hand: one `--tier` argument per line |
| `vendor/api.c` | hand: public C functions and scalar C fallback |
| `src/*.blood`, `include/mallow_bytes.h` | hand |

## What is checked

Lean checks the exact machine code of every tier for memory safety, stack use and ABI rules. For compared procedures, [CFG-TV](../../docs/verification.md#translation-validation-cfg-tv-and-return-values) checks scalar control flow and supported native integer SIMD operations against IR. Guard tests compare the byte sums against a separate modulo-256 reference.

Each `vendor/add_*.S` file spells out the bytes of a Lean-checked object as `.byte` data, so no instruction is re-encoded. The dispatcher is generated and tested, not proved. It checks CPUID and XGETBV before it calls a SIMD tier, and it fails to link if a kernel's signature changes.
