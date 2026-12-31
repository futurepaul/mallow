# Mallow Wishlist

Ideas we want to prove or build once we know how to make them 100% honest, sound, and simple. Anything that only *looks* safe stays out of the compiler until we can do it for real.

## Formal Verification & Equivalence

- **Real strangler-fig equivalence for looped / SIMD / buffer rewrites.**
  When rewriting a Blood function into Mallow or rewriting an FFmpeg/NASM assembly kernel into Mallow, we want a dead-simple workflow to prove (or exhaustively check over structured domains) that the fast SIMD version matches the reference—without relying on naïve random byte slices that miss domain invariants (the reason legacy `mallow freeze` was deleted).
  - *Best path:* Extend `Tv.lean` beyond loop-free scalar integers to loops (via invariant/lockstep bisimulation), SIMD vector semantics, and floating point, plus a structured property/differential harness that takes the caller's real reference oracle (Blood, C, or assembly) and real structured inputs.
- **Lean-inferred certificates (`Certify.lean` replacing `lean_cert.blood`).**
  Today `compiler/src/emit/lean_cert.blood` (~2,400 LOC) re-implements Lean's abstract interpreter by hand so Blood can emit certificate hints. Running fixpoint inference directly inside Lean on the decoded machine code would eliminate certificate-vs-checker drift forever (Audit PR 17). Needs a compile-time benchmark prototype first.
- **Move `solver.blood` into Lean (`Tv.lean` + Lean `bv_decide` / CaDiCaL).**
  Retire the ~2,300 lines of Blood-side LRAT/Farkas/CDCL/bit-blaster code so `law` checking trusts only Lean's kernel and `Lang.lean` semantics (Audit PR 13).
- **Wasm32 whole-execution safety theorem.**
  `WasmObject.lean` currently proves per-instruction `SafeFunc` steps; close the inductive big-step execution theorem matching x86-64's `export_safe` and ARM64's `arm64_checkObject_sound`.
- **Lean-specified policy extraction.**
  Unify policy extraction into one `SourcePolicy` (Wave 2), then formalize the source-to-policy contract in Lean so even the policy boundary shrinks.
- **Reproducible silicon differential harness.**
  Restore an automated hardware-vs-`Machine.lean` differential fuzzer (`diff-exec`) across x86-64, ARM64, Wasm32, and PTX so machine-model assumptions are continuously cross-checked against real silicon.

## GPU, VRAM & Cross-Target Compute

- **SPIR-V / Vulkan compute target.**
  Non-NVIDIA GPU compute target that can render directly into Vulkan swapchains (needed for portable browser style/layout/paint in VRAM and portable compute shaders).
- **Indirect GPU dispatch & multi-dispatch command graphs.**
  Launch preconditions that work when the workgroup count is read from a GPU buffer (e.g., tree-level layout or tile binning without a CPU round-trip per level), plus checked barriers across chained dispatches.
- **Certified GPU library primitives.**
  Verified prefix sum (scan), stream compaction, radix sort, and worklist binning kernels built on `buffer<Layout>` + `buffer<u32>` atomics.

## Language & Ergonomics

- **One abstraction: finish retiring JSX (`component` / `<Tag>`).**
  Once `inline proc` has full parity (`mut` vector aliases, `const` params, inlined guard bounds propagation) and `mallow-llm` migrates cleanly via `mallow fmt --migrate-jsx`, replace `<Unsafe>`/`<GpuDispatch>`/`<IoSubmit>` with plain statements and delete JSX grammar completely.
- **Multi-target conditional blocks (`when target wasm32 { ... } else { ... }`).**
  Write portable modules with target-specific SIMD fast paths in one file instead of splitting per-tier files by hand.
- **Wasm32 SIMD (`v128`).**
  Lean-certified 128-bit WebAssembly SIMD for browser-in-the-browser rasterization, tokenization, and style matching.
- **`--emit asm` as an explicit uncertified listing.**
  Once `mallow pack` ships Lean-checked `.o`/`.a` archives everywhere, remove `--emit gas` from production builds and keep `--emit asm` purely for human/agent inspection (clearly labelled uncertified).
- **Source-mapped Lean rejection diagnostics.**
  Carry source spans per `MachInsn` so if Lean ever rejects a compiler-emitted object, the diagnostic points directly to the `.mlw` line, buffer name, and missing bound—and explicitly flags frontend-accepts/Lean-rejects mismatches as compiler bugs.
- **Direct OS / proactor ergonomics (`io_uring` / `kqueue`) without C shims.**
  Build on `Protocol.lean` + `own<T>` + typed channels so Mallow kernels can drive OS proactor rings directly with Lean-checked buffer hand-offs and zero layers of C glue.
- **Clean split of `emit/x86.blood` monolith.**
  Split the 5,000-line x86 backend along its numbered passes (`x86_select`, `x86_live`, `x86_alloc`, `x86_frame`) with byte-identical output (Audit PR 16).
