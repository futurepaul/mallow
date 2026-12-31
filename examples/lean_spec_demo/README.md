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

1. Run the procedure against your Lean definition with `mallow diff-lean`.
   It needs no proof and no translation validation, and prints a small
   counterexample when the two differ.
2. Export a checked x86-64 program with `mallow export-lean` and import its
   generated module in a separate Lean file. Use `MallowCert.Spec` for words,
   tables, input fields, outputs and the `Matches` predicate.
3. State your mathematical function without referring to the generated graph.
   Prove equality with `Impl.<name>_spec` on arbitrary inputs. The word
   rewrites in `MallowCert.Spec` reduce arithmetic to ordinary `BitVec` terms.
   Keep algorithm-specific intermediate lemmas private to your proof.
4. Rewrite `Impl.<name>_matches_machine` with that equality. See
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

The exporter rejects mismatched input wires and any failed in-process Lean
check. It leaves out a public procedure that has no exact graph, and names it
on stderr and in the generated module with its line and the construct. The generated module embeds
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

The exporter covers procedures that return a scalar or nothing. They may use
`mulhi`, fixed scalar fields, constant array subscripts, disjoint reads after
stores, indexed immutable tables and loops with at most 64 constant trips. The
policy must prove separation for any field read following a store. Overlapping
rereads, table reads after stores, path-dependent stores, dynamic slices and
general calls are outside this subset. MWT1 scalar witnesses remain readable.

Lean compares a stored value as it is, without the normal form it uses for a
returned one. The exporter therefore leaves out some void procedures and loops
by their source alone, such as those that store a `bool` argument, a cast of a
signed value, or a choice between other choices. The reason says so. A graph
that Lean rejects always fails the build.

## Commands

```sh
mallow diff-lean demo.mlw --proc add256 --lean Spec.add256 --lean-file Spec.lean
mallow diff-lean demo.mlw --proc add256 --lean My.Spec.add256 --lean-dir my-lake-project
mallow export-lean demo.mlw -o Impl.lean
mallow export-lean demo.mlw --only add256 -o Impl.lean
```

`diff-lean` runs the certified object and the Lean definition on the same
inputs: edge cases first, then random ones that repeat for one `--seed`. It
accepts loops, slices, SIMD, calls and private procedures. Agreement is a test
result, not a proof. `--emit-types Types.lean` writes the structures and the
signature that the definition has to match. A definition of another type is
answered with the expected signature.

Integers map to the Lean types of their width, `slice<u8>` to `ByteArray` and
`ptr<Layout>` to a `structure` with the same field names. A `mut` parameter
is also a result. `export-lean` writes the same structures, and a function
`<name>_fn` over them for each procedure.

`export-lean --only` takes one procedure of any module. It exports a private
one from a copy of the source that marks it `export`, and the generated file
says so. Without `--only` it exports what it can and lists the rest. It exits
with 1 when nothing can be exported.

The project pins Lean 4.37.0. The example also checks with a separate
source build of its dependencies under `v4.36.0-slean.1.7.0`. Build those
dependencies with the same compiler as the consumer because the compiled
module formats differ. The lean-web pin `v4.37.1-slean.1.29.0` was not tested.
