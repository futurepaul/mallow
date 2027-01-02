# Checking optimized code against Lean on four targets

`mallow export-lean` connects eligible x86-64 ELF, ARM64 ELF or Mach-O,
Wasm32 and PTX artifacts to executable Lean traces. In this demo,
[demo.mlw](demo.mlw) implements three algorithms and
[BumperCars.lean](BumperCars.lean) states their specifications independently.
[Impl.lean](Impl.lean) embeds all three x86-64 implementations.

[CrossTarget.lean](CrossTarget.lean) proves the same blend result for x86-64
and the exports in [Arm64Impl.lean](Arm64Impl.lean),
[Arm64MachOImpl.lean](Arm64MachOImpl.lean) and [WasmImpl.lean](WasmImpl.lean).
For PTX, the [particle simulation](../deterministic_sim/README.md) proves a
scalar floating-point update across all four targets.

| Procedure | Pure specification | Implementation |
| --- | --- | --- |
| `html_classify` | `isHtmlSpaceOrDelim` tests 12 ASCII codes for HTML whitespace or delimiters. | One indexed byte load from a 256-byte immutable table. |
| `add256` | `addSpec` returns the sum modulo 2^256 and the quotient by 2^256. | Four little-endian 64-bit limbs, comparisons to compute carry, interleaved loads and stores. |
| `blend` | `srcOver` computes `min 255 (src + (dst * (255 - sa) + 127) / 255)`. | Set `t = dst * (255 - sa) + 128` and use `(t + (t >> 8)) >> 8` for the rounded term. |

The HTML proof exhausts the byte domain in the kernel. The addition proof
establishes a one-limb conservation equation and composes it four times.
The blend proof covers all 16,777,216 byte triples, including those outside
the premultiplied domain. These proofs use no sampling.

## Reproduce the check

From the repository root, check the committed artifacts with Lean alone.

```sh
export LEAN_NUM_THREADS=2 BLOOD_JOBS=2
(cd lean && bash build_static_lib.sh --check-ratchet)
(cd lean && lake build MallowCert.Spec X86CfgTvAudit LeanSpecDemo DeterministicSimDemo)
```

To compare a fresh export with [Impl.lean](Impl.lean), build the compiler
and run the focused tests. The demo test compares the whole generated file
and checks that changes to the policy, witness, certificate, or ELF fail.

```sh
./scripts/build.sh
(cd compiler && BLOOD_NO_VERDICT_CACHE=1 blood test src/verify/tv_tests.blood)
(cd compiler && BLOOD_NO_VERDICT_CACHE=1 blood test -k 'CLI export-lean')
```

Regenerate the CPU and Wasm exports from [demo.mlw](demo.mlw). The PTX
command uses the simulation’s [GPU kernel](../deterministic_sim/kernel.mlw)
and produces [PtxStep.lean](../deterministic_sim/PtxStep.lean).

```sh
d=examples/lean_spec_demo
target/mallow export-lean --target x86_64 --emit elf "$d/demo.mlw" -o "$d/Impl.lean"
target/mallow export-lean --target arm64 --emit elf "$d/demo.mlw" --only blend -o "$d/Arm64Impl.lean"
target/mallow export-lean --target arm64 --emit macho "$d/demo.mlw" --only blend -o "$d/Arm64MachOImpl.lean"
target/mallow export-lean --target wasm32 --emit wasm "$d/demo.mlw" --only blend -o "$d/WasmImpl.lean"
d=examples/deterministic_sim
target/mallow export-lean --target ptx --emit ptx "$d/kernel.mlw" -o "$d/PtxStep.lean"
(cd lean && lake build LeanSpecDemo DeterministicSimDemo)
```

## What the theorem says

The x86-64 module embeds the source policy, MWC1 machine certificate,
X6T1 CFG witness and exact ELF64 object. It quotes each decoded graph as a
Lean value so proofs can reduce it without decoding a binary in the kernel.
`Proc.accepted` checks the quotation against the wire, checks the public
symbol and read-only tables, and runs the x86 CFG and object checks. The
SHA-256 string is informational. Each `#guard` evaluates acceptance during
the build. Theorems take acceptance as an explicit hypothesis to keep native
evaluation out of the proof. The demo audits all theorems in the specification,
generated module and consumer for unexpected axioms and incomplete proofs.

`MallowCert.Spec.Proc.sound` applies `x86_checkObject_cfg_tv_sound` to the
same symbol and instruction array used by the object checker. `Matches`
includes object correspondence and the safety guarantee for policy-conforming
entries. Its `Realizes` relation follows successful machine steps from the
specified ABI inputs. It checks each request before using the corresponding
reply, and checks the return register for a scalar return.

The three machine theorems specialize this relation in different ways.

- `html_machine` checks the relocation, byte address, and result for every
  input byte. The loader supplies the relocated base and the contents of the
  authenticated table.
- `add256_machine` checks eight limb loads, all four store addresses and
  payloads in execution order, and the returned carry. The input limbs must
  be the words actually read at those loads. Store responses are arbitrary.
- `blend_machine` proves the rounded, saturated return value directly.
  The procedure needs no memory replies.

## Using a new export

Run `mallow export-lean file.mlw -o Impl.lean` and import `Impl` from your
proof. The exporter lists each omitted procedure with its line and reason.
For example, X6T1 skips exports with runtime guards. If no export qualifies,
the command fails. `--only name` can promote a private or inline procedure
in a separate build. The generated file records that change.

For each checked export, `Impl.<name>_spec fuel args replies` produces an
ordered trace. Supply arguments in target ABI order (SysV on x86-64). For
PTX, supply parameter loads as replies. Index replies by block visit and
then by effect within the block, both starting at zero. The same address
may produce different results on different visits. Calls expose the
callee and argument words and take a reply.

CFG-TV checks supported scalar IEEE-754 operations on all four targets. Packed
floating-point SIMD and approximate GPU math still need independent
numeric tests.

Fuel counts block visits, including repeated visits to a loop header.
Exhaustion yields a trace prefix ending in `.stop`. A complete result must
end in `.ret`. The CFG theorem applies at every finite depth. It does not
prove termination, a callee's mathematical result, or the initial contents
of arbitrary memory. Prove that the trace agrees with your mathematical
specification, then rewrite `Impl.<name>_matches_machine` with that equality.

For sample-based testing with ordinary Lean types, use `mallow diff-lean`.
Its `--emit-types Types.lean` option writes the expected structures and
signature. Agreement on those inputs is test evidence only.
