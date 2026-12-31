# Mallow Wishlist

Ideas we want to prove or build once we know how to make them 100% honest, sound, and simple. Anything that only *looks* safe stays out of the compiler until we can do it for real.

## Sandboxing & Untrusted Guest Execution

- **Verified fuel / deterministic preemption on back-edges (CPU DoS containment).**
  A `bounded(fuel)` / preemption mode where Lean verifies every backward jump decrements a fuel register and exits cleanly at `0` — letting a host run untrusted Wasm/JS guest code with guaranteed deterministic preemption and zero OS signals.
- **Hermetic guest policy (`no-globals`, `no-externs`, `no-io`).**
  A strict policy mode certifying a compiled guest `.o` has zero static state, zero external calls, and zero syscalls — pure computation over its explicit slice arguments.
- **Spectre-v1 mask/fence hardening mode (low priority, high demo value).**
  A guest SFI policy where Lean requires every untrusted-offset load to be either power-of-two bit-masked (`idx & mask`, which speculative execution cannot bypass) or guarded by `lfence`.
- **Standalone object-certificate caching (`--emit-cert` + `verify --cert`).**
  Emit a detached certificate beside `.o` during `mallow build` and re-verify cached objects on disk against a source policy without rebuilding (enabling zero-trust cached Wasm AOT compilation). *(Shipped!)*
- **Zero-`PROT_EXEC` pre-mapped slot mode in `pkg/jit` + library compile/check APIs + self-contained multi-proc `.text`.**
  Upgrade [`pkg/jit`](pkg/jit/README.md) with the pre-mapped read-only RX code-slot pattern (so tabs holding writable framebuffer `memfd`s can forbid **all** `PROT_EXEC` mappings in `seccomp` unconditionally), expose bytes→bytes compile (without Lean) and contract-driven Lean check library functions, and resolve intra-object relative `call`s inside `.text` so multi-proc guests leave zero `.rela.text` relocations.

## Formal Verification & Equivalence

- **Sparse block-header-only MWC1 certificates (linear compile time on big procs).**
  Store `AbsState` invariants only at entry and CFG join points (pruning dead `ValId`s) and let Lean step straight-line blocks forward in $O(1)$ per instruction, eliminating the quadratic >128 MiB MWC1 blowup on 800-op procs.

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

- **Lean-certified Tensor Cores (`mma.sync`) + 16-byte shared fragment loads (`ldmatrix` / `ld.shared.v4.u32`).**
  Unlock 206 T MAC/s INT8 prefill on RTX 5070 Ti with Lean-proved warp-uniform control flow (`mma_m16n8k32_s8`, `mma_m16n8k16_s8`) and zero launch preconditions for 16-byte aligned shared arrays. *(Queued for Wave 3!)*
- **Async pipelined shared memory (`cp.async` + `commit_group`/`wait_group` via `Protocol.lean`).**
  Double-buffered VRAM→SRAM pipelines proved race-free by `Protocol.lean`.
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
- **Large-proc & AOT ergonomics (`v128` spilling, labelled `break`, dense `match` jump tables, bounded recursion).**
  Support >16 live `v128` registers via spilling, multi-level loop exits without boolean flags, jump-table lowering for dense `u32` `match`, and `depth × frame` bounded recursion certificates (from `mallow-browser`'s Wasm AOT tier).
- **`--emit asm` as an explicit uncertified listing.**
  Once `mallow pack` ships Lean-checked `.o`/`.a` archives everywhere, remove `--emit gas` from production builds and keep `--emit asm` purely for human/agent inspection (clearly labelled uncertified).
- **Source-mapped Lean rejection diagnostics.**
  Carry source spans per `MachInsn` so if Lean ever rejects a compiler-emitted object, the diagnostic points directly to the `.mlw` line, buffer name, and missing bound—and explicitly flags frontend-accepts/Lean-rejects mismatches as compiler bugs.
- **Direct OS / proactor ergonomics (`io_uring` / `kqueue`) without C shims.**
  Build on `Protocol.lean` + `own<T>` + typed channels so Mallow kernels can drive OS proactor rings directly with Lean-checked buffer hand-offs and zero layers of C glue.
- **Clean split of `emit/x86.blood` monolith.**
  Split the 5,000-line x86 backend along its numbered passes (`x86_select`, `x86_live`, `x86_alloc`, `x86_frame`) with byte-identical output (Audit PR 16).
