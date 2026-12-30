# Mallow — Provably safe assembly.

*Mallow in your bones.*

Machine-code speed for the hottest loop in your Blood, C, or Rust app. On x86-64
Linux, Mallow checks a mathematical proof that the machine code it hands you
cannot corrupt memory when you honor the function’s contract.

## The last byte

Your profiler keeps pointing at the same 1% of your code. Maybe you’re scanning
JSON for a quote, mixing audio, applying bloom to an image, or multiplying
quantized matrices. You’ve picked the right algorithm. You can see a way to do
more work per clock than your compiler figured out.

Say you ask a coding agent to add two buffers 64 bytes at a time. It comes back
with a lovely benchmark on 4,096 bytes. Now give it **65**.

The first 64 bytes are easy. For the last byte, the agent loads another 64,
does the addition, and stores just the one byte you asked for. If the other
63 bytes happen to be mapped, a test that checks every byte of the answer
can pass. The bug is in the read.

That’s an expensive place to get stuck. You can live with the slower loop, take
on the job of reviewing unsafe C or assembly yourself, or trust the agent that
wrote the loop to spot its own mistake. And you get to do it all again the next
time it finds a way to save three cycles.

With Mallow, you keep the app in Blood. For this loop, the
[bytes package](pkg/README.md) already exists. Select it with a Blood Git
dependency using `--path pkg/bytes`, declare the service in `needs`, and add
`provide { mallow_bytes.Bytes }` at the application boundary. C callers get
a C11 header. Rust callers can link the object through the C ABI.

For a loop that’s yours alone, give the agent a
[small `.mlw` kernel](examples/hello_add_bytes.mlw), a reference implementation,
and a benchmark. Thirty lines will get you started. Try two accumulators.
Try four. Change the unroll factor. Keep the fastest version that passes
the reference tests and the verifier. **The agent gets to propose the next
experiment. It never gets to decide whether a load is safe.**

## Why trust the result?

A perfectly good proof about `bytes[i]` in your source won’t help if the
register allocator puts the wrong value in the index register. In a conventional
compiler, the chain from parser through optimizer to machine code can easily
span hundreds of thousands of lines. Mallow takes the optimizer, register
allocator, and code generator out of the trust boundary for memory safety.

For direct x86-64 ELF output, the compiler builds a relocatable `.o` in memory.
Its embedded Lean 4 verifier gets three things.

1. The [public contract](compiler/src/verify/mach_policy.blood) (`MWP1`) comes
   from the source IR, independently of code generation. It pairs each slice pointer
   with its length, element size, and permissions, and identifies the exports
   and static data.
2. The compiler proposes a machine program and a certificate (`MWC1`). Lean
   checks the proposed facts at each instruction, including where control can
   arrive from another branch or a trip around the loop.
3. [Object.lean](lean/MallowCert/Object.lean) parses the actual ELF buffer,
   independently encodes the certified instructions, and compares the bytes,
   sections, symbols, data, and relocations. The safe program has to be the
   one in the file.

Only that accepted buffer gets written. A rejected machine certificate or
object stops the build with `E0701`. No verifier runs in your app. Once the
loop bounds prove an access safe, it costs **zero extra bounds checks**.
The loop still has to know when to stop.

### What Mallow checks for you

Most of a kernel can be ordinary `for` loops, `if` statements, typed slices,
and named layouts. Reach for a branchless `select`, a vector instruction, or
a masked tail where it earns its keep. Mallow handles register allocation,
stack frames, and calling conventions. There’s no implicit heap allocation.
Exhaust the vector register budget and the compiler refuses the kernel.
Scalar spills count toward the verified stack bound.

- **Memory.** Every scalar and vector access has to fit its slice, pool,
  stack slot, or static region. Read-only data stays read-only. For a masked
  instruction, each active lane must fit. On byte 65, only lane zero is active.
- **Ownership.** The caller supplies valid storage. Under
  [`MemWF`](lean/MallowCert/Certify.lean), a writable region must be physically
  byte-disjoint from every other region. Two read-only slices can alias, so
  `dot(v, v)` is fine. A linear I/O loan prevents access or a second submission
  while a buffer is in flight.
- **Stack and registers.** Calls preserve callee-saved registers and have a
  bounded stack cost. A register-only loop can use 0 B. The frontend checks
  that every path initializes vector values before use, including after
  `vzeroupper` clears upper lanes. Narrow arguments are normalized at entry,
  so stale upper bits can’t change a low-byte `_Bool`. Link the generated
  `__mw_abi_*` fingerprint symbols with the C bindings and a stale header
  fails at link time when the signature changes.
- **Arithmetic and branches.** Integer division and remainder must rule out
  a zero divisor and signed `INT_MIN / -1`. Either can trigger an x86 divide
  error (`#DE`). Widths and casts are explicit. A `distinct` type keeps
  otherwise identical values apart, and an enum `match` must cover every case.

### Is the answer right?

A search that always returns “not found” can be perfectly memory-safe.
Keep a simple version around that you’d be willing to read on a bad day.

`mallow freeze` records bit-exact native results, including modified buffer
bytes, with SHA-256 digests. `mallow verify-freeze` replays those test vectors
after an edit. That protects the cases you’ve seen.

For supported functions, an [equivalence law](examples/paeth_select.mlw)
asks whether **any** input makes the two versions disagree. The PNG example
uses `law paeth_equiv` to compare a branchless predictor with a few plain
`if` statements, including every way the candidates can tie. A SAT solver
produces an LRAT proof that no counterexample exists, and an
[independent checker](compiler/src/verify/solver.blood) validates it. Look for
`proved by LRAT`. The CLI labels sampled differential agreement separately.

For a state machine, `mallow protocol` explores the declared model for deadlocks
and liveness violations. Each of these checks answers a question you supply.
The object verifier runs on every safe direct ELF build.

### What’s left to trust

The [entry theorem](lean/MallowCert/Object.lean) starts with a caller that
honors the contract, including lengths in **elements**, valid addresses,
alignment, and disjointness. You also need a CPU with the declared features.
The trusted pieces include the source IR and its small policy extractor,
Lean and its native runtime, the [x86-64 model](lean/MallowCert/Machine.lean),
the instruction encoding and ELF parser, the code that writes the checked
buffer, and the host linker, loader, OS, and hardware.
[C11 parity tests](compiler/src/emit/bindgen_c_tests.blood) check policy sizes
and strides against `sizeof` in the generated interface.

**Direct x86-64 ELF64 is the byte-verified path today.** Unsafe code, including
unsafe imports, blocks it. ARM64, Wasm32, and PTX GPU kernels get frontend
checks today. Extending the Lean object check to those targets is future work.
The Blood package ships assembly for Blood’s toolchain to assemble. Use direct
ELF output when you need the exact bytes checked.

### How we check the checker

[Mach.lean](lean/MallowCert/Mach.lean) defines the machine schema and drives
generation of the [Blood wire encoder](compiler/src/isa/x86_mach_gen.blood).
Its instruction match has no wildcard arm. A new instruction needs a case, and
a 64-bit schema fingerprint catches mismatched versions. Every compiler build
runs [Audit.lean](lean/MallowCert/Audit.lean). The audit covers **3,497 Lean
theorems** and **92 native `bv_decide` checks**, with **0 `sorry`** and
**0 forbidden axioms**.

A proof can faithfully describe the wrong machine. Across 14 rounds of
adversarial auditing, the project also checked the model against independent
tools and real hardware.

- Comparing 492,462 random instruction encodings from Lean against GNU `as`
  and `objdump` turned up 386 differences in the disassembly. Every one was
  an `xchg` with its operands reversed. Both forms exchange the same two
  registers. Zero semantic mismatches.
- More than 18,700 differential fuzz cases on hardware produced zero wrong
  values. The uncached compiler suite passed 418/418 tests.
- The [guard-page test](tests/csrc/masked_guard_test.c) puts each buffer
  against an inaccessible page, first on one side, then the other. Two
  kernels × 130 lengths × two sides gave **520/520** correct results on Zen 5
  with zero faults. Now a stray read on byte 66 has nowhere to hide.

## Try it

Put the single `mallow` executable (about 10 MB) on your path. From the repository
root you can build an object without installing Lean, an assembler, or any
external tools. You’ll need your usual linker to put it in an app.

Here’s [find_byte.mlw](examples/find_byte.mlw) in full. Change the search mode
and the same loop finds either the first matching byte or the first different
one. An empty slice goes straight to the final return.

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

```sh
mallow check --deny-unsafe examples/find_byte.mlw
mallow build --deny-unsafe --emit elf examples/find_byte.mlw -o /tmp/find.o
mallow bindgen --blood examples/find_byte.mlw -o /tmp/find.blood
mallow bindgen --c examples/find_byte.mlw -o /tmp/find.h --c-abi-asm /tmp/abi.s
```

Look for `bounds elided=1/1, max stack=0B`. The range `0..bytes.len` already
establishes everything the load needs. The build then checks the actual object.

Now open [hello_add_bytes.mlw](examples/hello_add_bytes.mlw). The line
`prefix_mask km, rem;` turns the number of bytes left into a mask. With one
byte left, it sets one bit. Both loads and the store use that same mask.

Try breaking it. In a copy, change `vmovdqu8 b {km} {z}, [src.ptr + i];`
to `vmovdqu8 b, [src.ptr + i];` and build it. The store is still masked.
The frontend rejects the read with `E0341`, “cannot prove 64-byte SIMD slice
access is within bounds.” No object is written.

[vector_clipf.mlw](examples/vector_clipf.mlw) uses the same idea with one mask
bit per float. Running these vector examples requires AVX-512F and BMI2, plus
AVX-512BW for byte addition. For a different experiment, run
`mallow check examples/paeth_select.mlw` to see the
[branchless PNG predictor](examples/paeth_select.mlw) proved equivalent to
its branching reference. The [package guide](pkg/README.md) walks through a
complete Blood service and C11 caller.

## What did the extra work buy?

One of the best wins in FFmpeg’s audio dot product came from giving the CPU
four independent sums to work on. A single running total makes each addition
wait for the last. With four, the processor can make progress on the other
three while it waits. You can measure that win before changing vector width.

These are historical measurements from Mallow’s predecessor harness using
upstream FFmpeg `checkasm` on a Ryzen 9 9950X3D (Zen 5). The eight optimized
kernels differ from the short teaching examples. All **22/22** upstream checks
passed on each of seeds `12345`, `42`, and `99999`. The final build elided
137/137 bounds checks and reported 0 unsafe blocks, 0 assumptions, and 0 B
of local stack. The dot product still saves `rbx` with one push.

Times are median cycles at seed `12345`. Lower is better. **F4 used three
runs and F5 used five.** Each speedup divides that run’s hand-written FFmpeg
NASM time by the corresponding Mallow time.

### Same vector width

| Kernel | Run | Width | FFmpeg NASM | Mallow | Speedup |
| --- | --- | --- | ---: | ---: | ---: |
| `audiodsp.scalarproduct_int16` (4096) | F4 | AVX2 | 324.9 | 194.2 | **1.67×** |
| `llviddsp.add_bytes` | F4 | AVX2 | 38.6 | 31.7 | **1.22×** |
| `llviddsp.add_left_pred` (zero) | F4 | AVX2 | 129.5 | 110.1 | **1.18×** |
| `llviddsp.add_left_pred` (random) | F4 | AVX2 | 129.6 | 110.3 | **1.17×** |
| `png.add_paeth_prediction` (bpp=8) | F5 | 128-bit SSSE3 vs VEX | 15,944.4 | 5,915.9 | **2.70×** |

Both Paeth versions use 128 bits. FFmpeg takes two passes of four bytes
each. Mallow handles all eight channels in one pass, keeping the previous
pixel’s values in registers.

### Wider vectors than the upstream implementation

Maintaining 256- and 512-bit assembly variants for every DSP routine is
expensive. Several of the fastest paths in this FFmpeg build still used
128-bit instructions. Once masked loads and stores were available, a coding
agent wrote and verified 512-bit tails in minutes. These gains include the
advantage of wider hardware.

| Kernel | FFmpeg NASM | F4 baseline → Mallow AVX2 | F5 baseline → Mallow AVX-512 |
| --- | --- | ---: | ---: |
| `audiodsp.vector_clipf` (4096) | SSE | 784.0 → 389.4 (2.01×) | 781.6 → **223.8 (3.49×)** |
| `audiodsp.vector_clip_int32` (4096) | SSE4 | 656.8 → 348.3 (1.89×) | 642.2 → **214.9 (2.99×)** |
| `png.add_bytes_l2` (4096 B) | SSE2 | 249.4 → 145.0 (1.72×) | 250.3 → **97.6 (2.56×)** |
| `audiodsp.scalarproduct_int16` (4096) | AVX2 | Same width above | 306.8 → **100.8 (3.04×)** |
| `llviddsp.add_bytes` | AVX2 | Same width above | 38.5 → **15.3 (2.52×)** |

Alignment matters. With 64-byte-aligned buffers, PNG byte addition took
**59.6 cycles (4.20×)**. A 64-byte load starting one byte off that boundary
touches two cache lines. Benchmark the buffers your app actually hands you,
especially the awkward ones.

## Working on the compiler

Install Blood 0.0.26, Lean 4.37.0 via elan, and a Linux C toolchain. The full
suite also uses Clang, GNU binutils, and Node. If Clang 23.1.5 triggers Blood’s
loop-vectorization warnings, use `BLOOD_CC` to select Clang 22.1.4.

```sh
./scripts/build.sh
./tests/smoke.sh
(cd compiler && export BLOOD_JOBS=2 && blood check && blood lint && BLOOD_NO_VERDICT_CACHE=1 blood test)
```

The build writes `target/mallow`. The [smoke test](tests/smoke.sh) builds all
four examples with an empty `PATH`, checks generated package files, and runs
the guard-page test on compatible hardware. After a schema change, run
`(cd lean && lake exe mw-gen-blood)` and commit the regenerated encoder.

Use `check --certify-inproc` for embedded certification alone. For independent
text-parser parity and a binutils audit, use `check --certify` and optionally
point `MALLOW_CERT_BIN` at the built `mallow-cert` executable.
