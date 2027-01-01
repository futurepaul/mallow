# Checking optimized x86-64 code against Lean

[demo.mlw](demo.mlw) contains three implementations. [BumperCars.lean](BumperCars.lean)
states the desired results independently of the algorithms. [Impl.lean](Impl.lean)
is the compiler's generated bridge between the two.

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

From the repository root, check the committed artifact with Lean alone.

```sh
export LEAN_NUM_THREADS=2 BLOOD_JOBS=2
(cd lean && bash build_static_lib.sh --check-ratchet)
(cd lean && lake build MallowCert.Spec X86CfgTvAudit LeanSpecDemo)
```

To compare a fresh export with [Impl.lean](Impl.lean), build the compiler
and run the focused tests. The demo test compares the whole generated file
and checks that changes to the policy, witness, certificate, or ELF fail.

```sh
./scripts/build.sh
(cd compiler && BLOOD_NO_VERDICT_CACHE=1 blood test src/verify/tv_tests.blood)
(cd compiler && BLOOD_NO_VERDICT_CACHE=1 blood test -k 'CLI export-lean')
```

After changing [demo.mlw](demo.mlw), regenerate the module and recheck the
proofs with the same Lean toolchain.

```sh
target/mallow export-lean examples/lean_spec_demo/demo.mlw -o examples/lean_spec_demo/Impl.lean
(cd lean && lake build LeanSpecDemo)
```

## What the theorem says

The generated module embeds the source policy, MWC1 machine certificate,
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
ordered trace. Supply the SysV word arguments in order. Use one reply per
effect, indexed by block visit and then by position within the block, both
starting at zero. The same address may produce different results on different
visits. Calls expose the callee and argument words and take a reply. Floating
point operations can expose opaque events.

Fuel counts block visits, including repeated visits to a loop header.
Exhaustion yields a trace prefix ending in `.stop`. A complete result must
end in `.ret`. The CFG theorem applies at every finite depth. It does not
prove termination, a callee's mathematical result, or the initial contents
of arbitrary memory. Prove that the trace agrees with your mathematical
specification, then rewrite `Impl.<name>_matches_machine` with that equality.

For sample-based testing with ordinary Lean types, use `mallow diff-lean`.
Its `--emit-types Types.lean` option writes the expected structures and
signature. Agreement on those inputs is test evidence only.
