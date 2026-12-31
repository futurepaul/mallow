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

From the repository root, build the embedded verifier, compare a fresh export
with the checked-in module, and check the Lean consumer.

```sh
ulimit -c 0
(cd lean && LEAN_NUM_THREADS=2 ./build_static_lib.sh)
(cd compiler && BLOOD_NO_VERDICT_CACHE=1 BLOOD_JOBS=2 blood test -k 'TV ')
(cd lean && LEAN_NUM_THREADS=2 lake build)
```

The demo test checks the workspace, builds the MWP1 policy, MWC1 certificate,
MWT2 graph and ELF64 object, then calls `mallow.verify.export_lean_spec`.
It compares the returned text byte for byte with `Impl.lean`. Changing the
source without regenerating the module fails this check. A standalone Lean
build checks the embedded artifact and proofs, without invoking Blood.
The default Lake targets include the demo and the audit of all of its theorems.

## Prove another implementation

1. Export a checked single-module x86-64 program and import its generated
   module in a separate Lean file. Use `MallowCert.Spec` for words, tables,
   input fields, outputs and the `Matches` predicate.
2. State your mathematical function without referring to the generated graph.
   Prove equality with `Impl.<name>_spec` on arbitrary inputs. The word
   rewrites in `MallowCert.Spec` reduce arithmetic to ordinary `BitVec` terms.
   Keep algorithm-specific intermediate lemmas private to your proof.
3. Rewrite `Impl.<name>_matches_machine` with that equality. See
   `BumperCars.html_machine`, `BumperCars.add256_machine` and
   `BumperCars.blend_machine`. The companion `*_supplied` lemmas show exactly
   which entry inputs suffice. An implementation change may require updating
   the intermediate lemmas while leaving the mathematical target unchanged.

Arguments use SysV word positions. A `StructState` supplies values indexed
by byte offset and storage width. `StructState.words` and `words32` are
helpers for contiguous little-endian limbs. An `Output` contains the return
word and all stores, newest first. Each store records the argument number,
byte offset, width and truncated value. A failed `requires` gives `none`,
which denotes a trap with the initial regions intact.

## Proof boundary

The exporter rejects mismatched input wires, any unrepresented public
procedure and any failed in-process Lean check. The generated module embeds
the exact artifact bytes. Its SHA-256 string is informational. Each `#guard`
reruns `AuthenticatedProc.accepted`, checking the object, the graph including
its stores, the export name, and the extracted read-only bytes. The machine
theorems take that successful Boolean check as an explicit premise. The
build evaluates the check separately so the proofs do not require an axiom
for a native evaluation of the whole verifier.

`Tv.checkX86Tv_sound` gives memory safety and a finite `stepConcrete` execution
for every policy-conforming entry of a checked export, using its actual input
memory. To compare with chosen mathematical arguments, `Matches` requires
that they be supplied. In particular the loader must map the authenticated
read-only bytes. The machine policy permits overlapping read-only views and
does not constrain their contents. `Loaded` describes that loader contract.
`Runs.post` exposes the final return register and every region byte.
`finalByte_written` and `finalByte_untouched` cover last-writer precedence,
padding and the frame outside the writes.

The exporter covers loop-free scalar-returning procedures, including fixed
scalar fields, constant array subscripts, disjoint reads after stores and
indexed immutable tables. The policy must prove separation for any field
read following a store. Overlapping rereads, table reads after stores,
path-dependent stores, dynamic slices and general calls are outside this
subset. MWT1 scalar witnesses remain readable.

## CLI integration

The compiler API works without a CLI change. To expose
`mallow export-lean demo.mlw -o Impl.lean`, insert this block after
`let sub = args[0]` in `compiler/src/main.blood`.

```blood
if sub == "export-lean" {
    if args.len() != 4 || args[2] != "-o" { std.sys.Stdio.eprintln("usage: mallow export-lean <file.mlw> -o <Impl.lean>"); return 2 }
    let ws = mallow.verify.check_workspace_paths([args[1].clone()], mallow.verify.WorkspaceOptions { target_override: .Some(.X86_64), certify: .None, deny_unsafe: true })
    if !ws.diags.is_empty() || ws.modules.len() != 1 { std.sys.Stdio.eprintln("expected one checked module\n${std.text.join(ws.error_details, "\n")}"); return 1 }
    let .Ok(a) = mallow.verify.artifact_inputs(ws.modules, 0, false) else { std.sys.Stdio.eprintln("could not construct the ELF64 artifact"); return 1 }
    let .Ok(text) = mallow.verify.export_lean_spec(ws.modules[0].ir, a) else { std.sys.Stdio.eprintln("Lean export requires every public procedure to pass translation validation"); return 1 }
    return if write_artifact(args[3], text) { 0 } else { 1 }
}
```

The project pins Lean 4.37.0. The example also checks with a separate
source build of its dependencies under `v4.36.0-slean.1.7.0`. Build those
dependencies with the same compiler as the consumer because the compiled
module formats differ. The lean-web pin `v4.37.1-slean.1.29.0` was not tested.
