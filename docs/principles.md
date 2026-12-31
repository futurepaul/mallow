# Mallow Design & Safety Principles

These are the rules that govern Mallow's architecture, compiler, and proof stack. When a feature or shortcut conflicts with them, redesign the feature or leave it in [WISHLIST.md](../WISHLIST.md) until we can do it cleanly.

## 1. It's either safe or it's gone

Never ship something that *looks* like a safety mechanism without being one.

- **Fail closed everywhere.** `mallow check --certify-inproc` and `mallow build` run the exact same Lean verifier; rejected builds never write output bytes.
- **Bad calls trap, never silently forge values.** Violated export `requires` executes `ud2` (x86-64), `brk #1` (ARM64), or `unreachable` (Wasm32) — never a quiet `return 0`.
- **Uncertified outputs are loud and quarantined.** `--emit asm` is explicitly labeled uncertified; sampled `law .. equiv` refuses unless `--allow-sampled` is passed; `--allow-unsafe` lists every uncertified procedure and `mallow verify` refuses the resulting object.
- **Delete half-measures.** Legacy `freeze` (random byte fuzzing that missed domain invariants), untrusted `protocol.blood`, text certificates, and no-op JSX tags were deleted rather than left half-working beside the real proof path.

## 2. Design and verify from the bottom up

The compiler is **not** trusted for memory safety. The final executable artifact is what gets proved.

- **Verify the lowest artifact hardware or drivers execute:** ELF64 / Mach-O machine code, Wasm32 bytecode, PTX, or binary SPIR-V — not a high-level IR that codegen could later miscompile.
- **Ship machine bytes, not compiler assembly text.** `mallow pack --vendor` emits the exact bytes Lean accepted; `mallow verify` checks on-disk artifacts directly against source policy.
- **Lowering and register allocation sit outside the TCB — for both safety and semantics.** A bug in codegen, instruction selection, or register allocation must result in a rejected build, never an unsafe or silently wrong binary.
- **No register-allocation or codegen optimization pass without Lean translation validation on that target.** Memory-safety certification alone cannot catch scalar value clobbers; every backend that optimizes register homes or instruction shapes must sit behind Lean CFG/value translation validation (`Core/CfgTv`, `Core/Tv`).

## 3. One source of truth — cascade from Lean downward

Never maintain duplicate instruction tables, ABI rules, layout formulas, or protocol state machines by hand in both Lean and Blood.

- **Define and prove once in Lean, generate Blood automatically** via `mw-gen-blood --check` as a hard build gate:
  - Machine instruction schemas (`x86_mach_gen.blood`, `arm64_mach_gen.blood`)
  - Language layout sizes/alignments/offsets (`lang_gen.blood`)
  - Ownership & transfer protocols (`protocol_gen.blood`)
  - Cross-OS calling-convention parameter placement (`abi_gen.blood`)
- **Scale as $O(\text{ISAs})$, never $O(\text{ISAs} \times \text{OSes})$.** OS/ABI differences belong in a small Lean table (`Core/Abi.lean`), a container format writer, and isolated OS syscall edge modules — never forked per-OS `.lean` proof files. See [docs/porting.md](porting.md).

## 4. One right way — no second, weaker paths

Every duplicated backend pass, alternate checker, or overlapping language abstraction rots silently and splits the trust story.

- **Share ISA-neutral machinery once:** `Core/{Abi,DiffGraph,Caps}` in Lean; unified `SourcePolicy`, shared `regalloc.blood`, and hygienic `inline proc` in Blood.
- **Prefer one clean abstraction over two overlapping ones.** Plain statements (`unsafe { }`, `io_submit`, `gpu_dispatch`) and `inline proc` beat ad-hoc macro/JSX layers.

## 5. 1-to-1 structured assembly, not a speculative scalar optimizer

Mallow is structured assembly with a machine-code proof checker, not a C compiler guessing your instruction schedule.

- **1-to-1 means no hidden bloat:** `i += 1` must emit one `add reg, #1` (not 14 instructions and 4 stack round-trips); live leases stay in registers unless simultaneous live values exceed hardware registers; leaf procedures push zero callee-saved registers.
- **1-to-1 means no hidden magic:** no speculative auto-vectorization, loop unrolling, loop-invariant hoisting, or algebraic reassociation behind the author's back. What you write is the instruction shape you get.
- **When hot code needs more speed, write explicit target assembly — don't turn Mallow into LLVM.** Mallow makes per-target SIMD/assembly fearless (Lean verifies safety and `Core/CfgTv` / `MallowCert.Spec` verify semantics). The answer to a hot bottleneck is explicit per-target assembly, SIMD intrinsics, and composable `inline proc` parts — never creeping scalar optimizer passes or clever AST rewrites above IR.
- **Guard 1-to-1 emission with tests.** Keep explicit instruction-shape assertions (zero spurious spills, zero redundant moves, immediate forms used) across every CPU target so bloat cannot creep back in.

## 6. Radical honesty about the trust boundary

State clearly what Lean proves, what is only tested, and what is still trusted.

- Every trust assumption (`unsafe`, `extern proc`, GPU launch contracts, assemblers, machine models) is printed by `mallow check --assumptions` and tracked in [docs/verification.md](verification.md).
- Never conflate **memory safety** with **functional correctness** (`Tv.lean` / `law .. equiv`), or **existential / bounded checks** with **unconditional proofs**.

## 7. Zero C in the middle

Keep the stack cleanly split across two languages with zero ad-hoc C glue:

1. **Host & orchestration in Blood:** capability-typed effects (`needs { ... }`), zero `std.Unsafe`.
2. **Compute in `--deny-unsafe` Mallow:** 100% Lean-certified machine code, zero assumptions.
3. **OS / FFI edge in audited Mallow:** tiny, isolated `unsafe` / `extern` boundary modules (`syscall`, `memfd`, `seccomp`, `libSystem`, OpenSSL) listed verbatim by `--assumptions` (see [`pkg/jit`](../pkg/jit/README.md)).

## 8. Modular proofs, real silicon, zero blind ports

- **Keep Lean certifiers modular** (`X86/*`, `Arm64/*`, `Ptx/*`, `Spirv/*` — ~300–700-line submodules with ~2 s incremental rebuilds), never 5,000-line monoliths.
- **Never trust a model unchecked.** Cross-check every decoder, encoder, ABI table, and GPU emitter against independent oracles (`GNU as`, `clang`, `spirv-val`, `checkasm`), `PROT_NONE` guard-page harnesses, and real silicon (x86-64 Zen 5, NVIDIA RTX 5070 Ti CUDA & Vulkan, and Apple Silicon M4 Pro).

## 9. Specify the mathematical relation, never the micro-architecture

When connecting a Lean 4 specification to Mallow assembly ("bumper cars"), the Lean spec defines **what** must be computed (pure extensional input → output math, protocol invariants, constant-time boundaries), never **how** the CPU or GPU computes it.

- **Specs stay algorithm-agnostic:** write `(a + b) % 2^256`, exact `round(dst * (255 - sa) / 255)`, or a pure boolean predicate in Lean — never force a scalar loop or specific register layout.
- **Implementations stay fearless:** tune with LUTs, SWAR bit-hacks, branchless `cmov`, division-free shift tricks, Montgomery limbs, or AVX-512/NEON/Tensor Cores, and let `Tv.lean` + `bv_decide`/`omega` prove your machine code equals the math spec bit-for-bit.

## 10. Every cross-target gap in the trust table is a missing `Core/` cascade

Treat every caveat, footnote, `F`, or `—` in [README.md](../README.md) and [docs/verification.md](verification.md) as a first-class engineering priority. The goal is safety equal to or stronger than Rust across **every** target we support.

- **Close inconsistencies by lifting into `Core/`, not duplicating per target:** whenever one target proves a safety property that another target does not (write-write + read-write GPU race freedom, constant-time noninterference, bounded fuel termination, `volatile` concurrent shared memory, C ABI placement, difference-graph bounds), lift the shared theory into `lean/MallowCert/Core/` so every architecture inherits it automatically — unless a genuine hardware difference changes what can be proved.

## 11. The three highest-leverage levers — and the assembly filter

We are not C and we are not LLVM; we are Mallow. Every feature request is evaluated from the ground up against three levers:

1. **Provable memory & semantic safety** across all targets (`Lean` proofs on final bytes, closing TCB/encoder gaps and cascading `Core/CfgTv`).
2. **Fast compiles and low RAM** — ruthlessly hunt down combinatorial/exponential blowups in lowering, verification, and Lean checking so iteration stays instant and JIT remains plausible.
3. **Safe low-level per-target primitives** — unlock real hardware capabilities (NEON, AVX-512, crypto ISA, GPU tensor/shared ops, verified indirect jumps) with the exact same memory-safety guarantees.

Before adding any C-like language feature or LLVM-like compiler pass, ask first: **"Why couldn't the author express this directly in safe assembly?"** Fix the missing low-level primitive or checker bottleneck instead of adding a high-level abstraction.
