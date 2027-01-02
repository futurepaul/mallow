# Binary32 and binary64 hardware checks

Run from the repository root with Python 3.10+, the project Lean toolchain,
Clang, Node, an x86 CPU with FMA and AVX-512F (unsigned integer to float), an
NVIDIA GPU with a CUDA driver, and an Apple Silicon host reachable by
`ssh mac`. Set `BLOOD_CC` to select the local Clang executable. The x86 run
uses `target/mallow` from `scripts/build.sh` or the absolute path in `MALLOW`.

```sh
(cd lean && lake build Ieee754Audit)
tests/ieee754_golden/run_golden.sh
```

Pass one or more of `x86 arm wasm rn ftz` to narrow a diagnostic run. The
default runs all five and fails on a missing target, a missing row or column,
or any differing bit. The native binaries live in temporary directories
removed on exit. The CUDA driver compiles PTX in memory with its disk cache
disabled. No CUDA toolkit, JavaScript packages or Python packages are needed.

## Replaying a row

`Eval.lean` reads decimal `width a b c` lines and emits hexadecimal words.
The low `width` bits of each input give the floating operands. Integer
conversions use the low 32 or all 64 bits of `a`. Run this example from the Lean directory.

```sh
echo '32 1065353216 1073741824 0' | lake exe mw-ieee754-eval x86
```

The columns in `golden.py:columns` start with neg, abs, add, sub, mul, div,
sqrt, FMA (except Wasm), min, max, eq, lt, le, unordered, conversion to the
other format, four conversions from integers and four truncations to integers.
Both groups use i32, u32, i64, u64 order. ARM adds minnm/maxnm and repeats
the arithmetic and min/max with FPCR.DN set. Both CPUs repeat the six
arithmetic operations toward zero, down and up, then report the underflow
flag of a fresh nearest-even multiply. The other operations use nearest-even
where rounding applies, except truncations.

## Measured results

All runs share 8,586 binary32 and 8,612 binary64 triples. Each width includes
the Cartesian product of 60 signed corner encodings, all triples from eight
exceptional or ordinary operands, cancellation and halfway cases, integer
boundaries, and 4,096 random triples seeded by `7542019 + width`. Additional
cases target narrowing, tininess, and the first Cinema sRGB Horner step.
Counts include repeated operands and comparison and flag results.

The x86 run adds 20 triples per width for unsigned truncation, including
infinities, both signs of quiet and signaling NaNs, and integer boundaries.
The binary32 inputs for 2³¹ − 1 and 2³² − 1 round up to 2³¹ and 2³².
For all 17,238 triples the `toU32` and `toU64` columns call the four exports
in [scalar.mlw](../scalar_float/scalar.mlw). The runner builds the baseline
x86-64 object and requires translation validation for each export. These
34,476 checks compare the actual return bits with Lean.

| Target | Profile | Results | Differing bits |
| --- | --- | ---: | ---: |
| Ryzen 9 9950X3D, Clang 23.1.5 | x86SseProfile | 723,996 | 0 |
| Apple M4 Pro, Apple Clang 21 | arm64DefaultProfile plus minNum and DN | 894,296 | 0 |
| Node 26.13.0, x86 Liftoff | wasm32Profile | 378,356 | 0 |
| RTX 5070 Ti, driver 620.85.02 | ptxRnProfile | 395,554 | 0 |
| Same GPU, f32 flush enabled | ptxFtzProfile | 395,554 | 0 |

These are tests of the selected instructions and runtime versions. NaN
choices can change with code generation, operand order, or runtime version.
The harness compares the actual bits without replacing or masking NaNs.

## Observed instruction rules

* **x86** uses scalar VEX instructions with fixed operand order. Arithmetic
  quiets the first NaN in source order, including `vfmadd231` with the
  addend in the destination. Invalid operations without a NaN operand give
  a negative quiet NaN. Min/max return the second operand for a zero tie
  or unordered pair, even when that operand is a signaling NaN. Invalid
  signed truncations give the signed minimum. Mallow's SSE2 `u32` takes the
  low 32 bits of a signed 64-bit truncation. For `u64`, ordered inputs at
  least 2⁶³ use signed truncation after subtracting 2⁶³, then flip the high
  bit. Other inputs use the signed 64-bit result directly. Thus NaNs and
  negative infinity yield (0, 2⁶³) for (`u32`, `u64`), positive infinity
  yields (0, 0), and −2 yields (2³² − 2, 2⁶⁴ − 2).
* **ARM** with FPCR zero prioritizes signaling NaNs, then quiet NaNs.
  FMADD searches addend, first factor, second factor within each class.
  Zero times infinity with a quiet NaN addend gives the default positive
  quiet NaN. DN selects that default for all tested NaN arithmetic results.
  FMIN/FMAX propagate NaNs. FMINNM/FMAXNM prefer the number against a quiet
  NaN and quiet a signaling NaN. FCVTZS/FCVTZU clamp, with NaN mapped to zero.
* **Wasm** runs generated scalar Wasm modules with integer reinterpretations
  inside each function. No floating operand passes through a JS Number.
  Liftoff on this x86 host propagated arithmetic NaNs like x86, while min/max
  gave a negative canonical NaN. Wasm permits other arithmetic NaN choices.
  Truncations use the saturating opcodes, which clamp and map NaN to zero.
  Scalar Wasm has no FMA. The Lean FMA agreement statement covers the
  mathematical profile extension only. The Wasm run omits that column.
* **PTX** uses `.rn` for arithmetic including division and square root.
  The JIT produced `0x7fffffff` for f32 NaN arithmetic, neg/abs and two-NaN
  min/max. For f64 the measured NaN priority was second then first for
  add/sub/mul and two-NaN min/max, first then second for div, and second
  factor, addend, first factor for FMA. Invalid f64 arithmetic gave a
  negative quiet NaN. Floating f64 neg/abs quieted NaNs preserving sign.
  Use Lean `neg` and `abs` for pure sign edits and `negOp` and `absOp` for
  these profiled instructions. Min/max select the number against a single
  NaN. Float-width conversion aligns the quieted payload, except that
  `cvt.ftz.f64.f32` widens the all-ones f32 NaN fraction. Integer conversion
  clamps overflow. NaN gives zero for f32 to 32-bit integers and only the
  destination high bit set for all other tested width pairs, signed or unsigned.
* **Tininess** differs even with identical result bits. Ryzen detected it
  after rounding to full precision with an unbounded exponent. The M4
  detected it before rounding. For example, `00800001 * 3f7ffffe` rounds to
  `00800000` on both, with underflow only on ARM. PTX `.ftz` flushes f32
  inputs and tiny outputs to signed zero, leaving f64 arithmetic unchanged.
  It flushed `00800000 * 3f7fffff` even though gradual rounding encodes
  `00800000`. It retained `00800001 * 3f7ffffe`. The same threshold appears
  on f64 narrowing, with `380fffffefffffff` flushed and `380ffffff0000000`
  retained. Checking just the final encoded exponent misses these cases.

## Proof scope

Lean proves agreement of the four gradual profiles for each arithmetic
operation when the x86 result is non-NaN. Non-NaN inputs alone allow invalid
operations such as zero divided by zero. For ordered operands, min and max
both agree exactly when a pair of zeros has identical encodings. All targets
choose negative zero for `min(+0,-0)`. Reversing the operands exposes the
x86 difference. The individual min and max theorems also cover the simpler
sufficient condition excluding all zero pairs.

The Cinema theorem computes the fourth root from rounded 23/255 and proves
the first Horner step gives `3eac7da5` fused and `3eac7da4` with two roundings.
The audit checks the module's declarations and theorem axioms. Hardware
correspondence and full IEEE conformance are outside those proofs.
