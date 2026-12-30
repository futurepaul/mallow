# Mallow — Provably safe assembly.

*Mallow in your bones.*

Keep your app in Blood, C, or Rust and use Mallow to tune the one loop your profiler keeps pointing at.

- **Byte-verified machine code.** Embedded Lean 4 checks x86-64 ELF64 `.o` bytes with [`Object.lean`](lean/MallowCert/Object.lean) before they reach disk. Memory safety doesn’t depend on the optimizer, register allocator, or code generator.
- **Zero runtime overhead.** No bounds checks on proven accesses, no verifier in your app. One ~10 MB executable needs no separate Lean or assembler install.
- **Agent-safe hill climbing.** On a 65-byte buffer, a masked store can hide a 63-byte overread.
  Your agent proposes the next unroll factor or mask. Lean decides whether the load is safe.
- **Drop-in packages and FFI.** Blood Git dependencies with `--path` and `provide`, C11 `.h` files with `__mw_abi_*` link-time fingerprints, and Rust via the C ABI.
- **Behavioral locks and equivalence proofs.** `mallow freeze` locks native results with SHA-256. Prove equivalence laws with SAT and LRAT. Model-check state machines with `mallow protocol`.
- **Target support.** Byte verification covers direct x86-64 ELF64 output. ARM64, Wasm32, and PTX GPU kernels have frontend checks today, with Lean object proofs next.

## Get started

Put [`mallow`](#build-from-source) on your `PATH` and run these commands from the repository root on x86-64 Linux.

```sh
mallow check --deny-unsafe examples/find_byte.mlw
mallow build --deny-unsafe --emit elf examples/find_byte.mlw -o /tmp/find.o
mallow bindgen --blood examples/find_byte.mlw -o /tmp/find.blood
mallow bindgen --c examples/find_byte.mlw -o /tmp/find.h --c-abi-asm /tmp/abi.s
```

Try this prompt with your coding agent.

> Tune this loop in Mallow. Test against the reference at lengths 0, 1, 63, 64, and 65. Keep the fastest version that passes the tests and builds with `--deny-unsafe --emit elf`.

For Blood, [add the bytes package](pkg/README.md) with `--path pkg/bytes --allow-ffi`, declare `needs { mallow_bytes.Bytes }`,
and use `provide { mallow_bytes.Bytes }` at the app boundary. Blood assembles the bundled source itself.
Use `--emit elf` to check the exact bytes you link.

## Why it's safe

1. **Public contract (`MWP1`).** The [policy extractor](compiler/src/verify/mach_policy.blood) reads slice bounds, element sizes, permissions, exports, and static data directly from the source IR.
2. **Machine certificate (`MWC1`).** Lean checks the compiler’s claims at each instruction, including every incoming branch and loop back edge.
3. **Object.** `Object.lean` re-encodes the instructions and checks the ELF bytes, sections, symbols, data, and relocations. Unsafe code, rejected certificates, and byte mismatches halt the build with `E0701` before any `.o` is written.

| Check | What it catches |
| --- | --- |
| **Memory** | Out-of-bounds reads and writes, down to each active SIMD lane. Writes to read-only data. |
| **Ownership** | Reusing a buffer while I/O is in flight. [`MemWF`](lean/MallowCert/Certify.lean) requires disjoint writable regions but allows read-only aliasing. |
| **Stack & ABI** | Unbounded stack use, clobbered callee-saved registers, and uninitialized vector lanes. A stale C signature fails at link time. |
| **Arithmetic & types** | Integer division by zero, signed `INT_MIN / -1`, mixed `distinct` types, and missing enum cases. |

**Behavior.** `mallow verify-freeze` replays recorded cases, [LRAT proofs](compiler/src/verify/solver.blood) establish `equiv` laws, and `mallow protocol` checks for deadlocks and liveness violations.

### Verified evidence & TCB

| Check | Result |
| --- | --- |
| [Lean audit](lean/MallowCert/Audit.lean) | 3,688 x86-64 theorems, 92 `bv_decide` checks, 0 `sorry`, 0 forbidden axioms |
| 492,462 random encodings vs GNU `as` | 0 semantic mismatches |
| 18,700+ fuzz cases on silicon | 0 wrong values |
| [Zen 5 `PROT_NONE` guard pages](tests/csrc/masked_guard_test.c) | 520/520 passed, 0 faults |
| Compiler tests | 460/460 passed |

**Trusted computing base (TCB).** The proof relies on the source IR and policy extractor, Lean and its native runtime,
the [x86-64 model](lean/MallowCert/Machine.lean), instruction encoder, ELF parser, code that writes the checked bytes, linker, loader, OS, and hardware.

**Caller contract.** Supply valid, aligned addresses and lengths in **elements**, keep each writable region disjoint
from every other region, and run on a CPU with the declared features.

## Scalar floating point on x86-64

Plain `target x86_64;` uses SSE2 for `f32` and `f64`. The SysV ABI passes the first eight
floating-point arguments in XMM registers, passes additional arguments on the stack, and
returns a scalar float in `xmm0`. C bindings use `float` and `double`. An `f64` field has
size and alignment 8, and `slice<f64>` lengths count doubles.

With the default MXCSR, floating-point division by zero yields signed infinity or NaN.
Unordered comparisons return false except for `!=`. Like SSE, `min` and `max` return
the second operand on ties or unordered inputs. Both precisions support `select`, `sqrt`,
`floor`, `ceil`, and `trunc`. Numeric casts to integers truncate toward zero for representable
results. Use `f64_to_bits` and `f64_from_bits` (or the `f32` equivalents) to preserve
signed zeros and NaN payloads. See the [scalar procedures](tests/scalar_float/scalar.mlw)
and [C11 tests](tests/scalar_float/oracle.c).

## Examples

Choose `Equal` or `Different` to find the first byte that matches or differs from the needle.

```mlw
target x86_64;

type Needle = distinct u8;
enum Search: u8 { Equal, Different }

// Return the first matching byte offset, or the length if none matches.
export proc find_byte(bytes: slice<u8>, needle: Needle, mode: Search) -> u64 ensures ret <= bytes.len {
  for i in 0..bytes.len {
    lease byte: u8 = bytes[i];
    match mode {
      Search.Equal => if byte == needle.raw() { return i; }
      Search.Different => if byte != needle.raw() { return i; }
    }
  }
  return bytes.len;
}
```

The range `0..bytes.len` proves the load safe. Look for `bounds elided=1/1, max stack=0B`.

**Try breaking [`hello_add_bytes.mlw`](examples/hello_add_bytes.mlw).** In a copy, replace the masked read
`vmovdqu8 b {km} {z}, [src.ptr + i];` with `vmovdqu8 b, [src.ptr + i];` and leave the store masked.
Rebuild with `--emit elf`. The frontend rejects the 64-byte read with `E0341` and writes no `.o`.

| Example | What to look for |
| --- | --- |
| [`find_byte.mlw`](examples/find_byte.mlw) | A `distinct` needle, exhaustive `match`, and a bounded return value |
| [`hello_add_bytes.mlw`](examples/hello_add_bytes.mlw) | One mask for both loads and the store on the last 1–63 bytes |
| [`vector_clipf.mlw`](examples/vector_clipf.mlw) | One mask bit per float when clipping 16 floats at a time |
| [`paeth_select.mlw`](examples/paeth_select.mlw) | `mallow check` proves the branchless PNG predictor matches its reference, including ties |

Both vector examples require AVX-512F and BMI2 to run. Byte addition also requires AVX-512BW.

## Benchmarks

On a Ryzen 9 9950X3D (Zen 5), Mallow’s predecessor harness ran eight optimized kernels through FFmpeg `checkasm`. **22/22** checks passed on each seed (`12345`, `42`, `99999`).
Tables show historical median cycles at seed `12345` for **F4 (3 runs)** and **F5 (5 runs)**. Speedup = FFmpeg NASM cycles ÷ Mallow cycles within each series.

### Same vector width

| Kernel | Run | SIMD (FFmpeg → Mallow) | FFmpeg NASM | Mallow | Speedup |
| --- | --- | --- | ---: | ---: | ---: |
| `audiodsp.scalarproduct_int16` (4096) | F4 | AVX2 | 324.9 | 194.2 | **1.67×** |
| `llviddsp.add_bytes` | F4 | AVX2 | 38.6 | 31.7 | **1.22×** |
| `llviddsp.add_left_pred` (zero) | F4 | AVX2 | 129.5 | 110.1 | **1.18×** |
| `llviddsp.add_left_pred` (random) | F4 | AVX2 | 129.6 | 110.3 | **1.17×** |
| `png.add_paeth_prediction` (bpp=8) | F5 | 128-bit SSSE3 → VEX | 15,944.4 | 5,915.9 | **2.70×** |

Mallow’s Paeth predictor processes all eight channels in one pass. FFmpeg uses two passes of four bytes each.

### Wider vectors than upstream FFmpeg

These speedups include the gain from wider SIMD. Each cell pairs the FFmpeg baseline with its Mallow result.

| Kernel | FFmpeg NASM | F4 NASM → Mallow AVX2 | F5 NASM → Mallow AVX-512 |
| --- | --- | ---: | ---: |
| `audiodsp.vector_clipf` (4096) | SSE | 784.0 → 389.4 (2.01×) | 781.6 → **223.8 (3.49×)** |
| `audiodsp.vector_clip_int32` (4096) | SSE4 | 656.8 → 348.3 (1.89×) | 642.2 → **214.9 (2.99×)** |
| `png.add_bytes_l2` (4096 B) | SSE2 | 249.4 → 145.0 (1.72×) | 250.3 → **97.6 (2.56×)** |
| `audiodsp.scalarproduct_int16` (4096) | AVX2 | Same width above | 306.8 → **100.8 (3.04×)** |
| `llviddsp.add_bytes` | AVX2 | Same width above | 38.5 → **15.3 (2.52×)** |

With 64-byte-aligned buffers, AVX-512 `png.add_bytes_l2` took **59.6 cycles (4.20×)**.

## Build from source

Install Blood 0.0.26, Lean 4.37.0 via elan, and a Linux C toolchain. The full suite also needs Clang, GNU binutils, and Node.
The build writes `target/mallow`. If Clang 23.1.5 warns about loop vectorization, select Clang 22.1.4 with `BLOOD_CC`.

```sh
./scripts/build.sh
./tests/smoke.sh
(cd compiler && export BLOOD_JOBS=2 && blood check && blood lint && BLOOD_NO_VERDICT_CACHE=1 blood test)
```
