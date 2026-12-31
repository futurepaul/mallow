# Mallow Wishlist

Ideas we want to prove or build once we know how to make them 100% honest, sound, and simple. Anything that only *looks* safe stays out of the compiler until we can do it for real.

## Sandboxing & Untrusted Guest Execution

- **Verified fuel / deterministic preemption on back-edges (CPU DoS containment).** *(Shipped!)*
  `bounded(fuel)` on x86-64 with Lean `bounded_fuel_terminates` / `bounded_export_terminates`. Future: extend to ARM64 and Wasm32.
- **Hermetic guest policy (`no-globals`, `no-externs`, `no-io`).** *(Shipped!)*
  `--hermetic` enforced in CLI and Lean (`hermetic_policy_sound`).
- **Spectre-v1 mask/fence hardening mode (low priority, high demo value).**
  A guest SFI policy where Lean requires every untrusted-offset load to be either power-of-two bit-masked (`idx & mask`, which speculative execution cannot bypass) or guarded by `lfence`.
- **Standalone object-certificate caching (`--emit-cert` + `verify --cert`).** *(Shipped!)*
- **Zero-`PROT_EXEC` pre-mapped slot mode in `pkg/jit` + intra-`.text` PC32 call resolution.** *(Shipped!)*
  [`pkg/jit`](pkg/jit/README.md) now ships `build_zero_exec_filter` + pre-mapped read-only RX slots + `verify_elf_bytes` + live multi-proc zero-relocation guests (`call_private.mlw`). Future: in-process Blood-to-bytes compiler library API without spawning the CLI.

## Formal Verification & Equivalence

- **Lean spec → fearless assembly ("bumper cars") workflow.** *(In progress in Wave 7!)*
  Connect external extensional Lean 4 specifications (e.g. `vjeux/lean-web`, TLS, crypto primitives, `zlib`) directly to hand-tuned Mallow assembly via `MallowCert.Spec` + `Tv.lean` + `mallow export-lean` without forcing sub-optimal micro-architecture (see [Principle 9](docs/principles.md)).
- **Lean-verified constant-time cryptography (`Core/ConstTime.lean`) + hardware AES/CLMUL/SHA-256.** *(In progress in Wave 7!)*
  Machine-code noninterference proving confidential parameters never reach branch conditions, memory addresses, or variable-time instructions (`div`/`idiv`), paired with safe hardware AES, carry-less multiply, and SHA-256 on x86-64 and ARM64.
- **Real strangler-fig equivalence for looped / SIMD / buffer rewrites.**
  Extend `Tv.lean` beyond scalar/struct/LUT procedures to loops (via invariant/lockstep bisimulation), SIMD vector semantics, and floating point, plus a structured property/differential harness.
- **Lean-inferred certificates (`Certify.lean` replacing `lean_cert.blood`).**
  Today `compiler/src/emit/lean_cert.blood` (~2,400 LOC) re-implements Lean's abstract interpreter by hand so Blood can emit certificate hints. Running fixpoint inference directly inside Lean on the decoded machine code would eliminate certificate-vs-checker drift forever (Audit PR 17). Needs a compile-time benchmark prototype first.
- **Move `solver.blood` into Lean (`Tv.lean` + Lean `bv_decide` / CaDiCaL).**
  Retire the ~2,300 lines of Blood-side LRAT/Farkas/CDCL/bit-blaster code so `law` checking trusts only Lean's kernel and `Lang.lean` semantics (Audit PR 13).
- **Lean-specified policy extraction.**
  Unify policy extraction into one `SourcePolicy` (done), then formalize the source-to-policy contract in Lean so even the policy boundary shrinks.
- **Reproducible silicon differential harness.**
  Restore an automated hardware-vs-`Machine.lean` differential fuzzer (`diff-exec`) across x86-64, ARM64, Wasm32, and PTX so machine-model assumptions are continuously cross-checked against real silicon.

## GPU, VRAM & Cross-Target Compute

- **Async pipelined shared memory (`cp.async` + `commit_group`/`wait_group` via `Protocol.lean`).**
  Double-buffered VRAM→SRAM pipelines proved race-free by `Protocol.lean`.
- **Write-race checks for SPIR-V, Metal, and WGSL + scalar params on portable GPU kernels.**
  Extend `Ptx/RaceFree.lean`'s static write-disjointness prover to SPIR-V/Metal/WGSL and support scalar kernel arguments beyond buffers.
- **Indirect GPU dispatch & multi-dispatch command graphs.**
  Launch preconditions that work when the workgroup count is read from a GPU buffer (e.g., tree-level layout or tile binning without a CPU round-trip per level), plus checked barriers across chained dispatches.
- **Certified GPU library primitives.**
  Verified prefix sum (scan), stream compaction, radix sort, and worklist binning kernels built on `buffer<Layout>` + `buffer<u32>` atomics.

## Language & Ergonomics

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
