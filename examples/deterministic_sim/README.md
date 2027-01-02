# A lockstep particle step on four targets

For one coordinate, symplectic Euler updates velocity before position.
The exported function returns the new position. The PTX kernel writes it to
`dst[0]` from one lane. Each multiply and add rounds separately to binary32,
so contracting either pair into an FMA can change the answer.

`DeterministicSim.step_bit_exact_all_four` proves equality of all 32 output
bits for every input tuple whose four intermediate and final results are
non-NaN. This includes subnormals, signed zeros and infinite results. The
proof uses round-to-nearest, ties-to-even with gradual underflow throughout.
It makes no claim about NaN payloads or flush-to-zero execution.

The theorem takes the four artifact acceptance checks and two decoded native
instruction shapes as premises. Lean runs these checks with `#guard`. The
proof steps the x86 and ARM register machines from the scalar argument
registers through return, evaluates the Wasm return and PTX store traces,
and applies the four specification soundness theorems. PTX parameter replies
supply the four input words and a one-element output buffer. The theorem
concerns the checked PTX program before NVIDIA driver compilation.

From the repository root with a built Mallow compiler, regenerate and audit
the embedded objects with the following commands.

```sh
d=examples/deterministic_sim
target/mallow export-lean --target x86_64 --emit elf "$d/step.mlw" -o "$d/X86Step.lean"
target/mallow export-lean --target arm64 --emit elf "$d/step.mlw" -o "$d/Arm64Step.lean"
target/mallow export-lean --target wasm32 --emit wasm "$d/step.mlw" -o "$d/WasmStep.lean"
target/mallow export-lean --target ptx --emit ptx "$d/kernel.mlw" -o "$d/PtxStep.lean"
(cd lean && lake build DeterministicSimDemo)
python3 "$d/parity.py"
```

The last command needs x86-64 Linux, a C linker, Node and a CUDA driver.
It executes the embedded artifacts on 16,384 reproducible inputs, including
a case sensitive to FMA contraction. A Ryzen 9 9950X3D, Node Wasm and an RTX
5070 Ti agreed with zero differing bits (0 ULP). ARM64 was checked in Lean.
