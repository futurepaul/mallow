# Mallow wishlist

The next step for each proof is a program we can accept, a bad rewrite we can reject, or an assumption we can remove. The [verification ledger](docs/verification.md) records the guarantees you can use today.

## Shipped

- **Fuel across calls.** [`bounded(fuel)`](docs/verification.md#bounded-and-hermetic-guests) proves termination across non-recursive internal calls on x86-64, ARM64 and Wasm32. Each loop iteration spends one unit. Exhaustion returns zero.
- **Guest isolation.** x86-64 has `--hermetic`, saved certificates (`--emit-cert` and `verify --cert`) and [a Linux JIT](pkg/jit/README.md) with pre-mapped executable slots, a seccomp filter that denies new executable mappings, and checked publication of multi-procedure guests.
- **Invariant inference in Lean.** x86-64 joined ARM64, Wasm32 and PTX. [The x86 proposer](lean/MallowCert/X86/Infer.lean) replaced 2,117 lines of duplicate analysis in [`lean_cert.blood`](compiler/src/emit/lean_cert.blood). Blood still writes the wire format. The checker validates each proposed invariant.
- **One translation validator.** [`Core/CfgTv.lean`](lean/MallowCert/Core/CfgTv.lean) replaced the straight-line `Tv.lean` path. It compares scalar control flow, addresses and values across loops, calls and spills on x86-64, ARM64 and Wasm32. Use `--require-tv-all` to reject skips. The [audit ratchet](lean/ratchet.txt) holds `bv_decide` use at zero.
- **Functional proofs against a spec.** [`MallowCert.Spec`](lean/MallowCert/Spec.lean) and `mallow export-lean` connect eligible x86-64 ELF bytes to a Lean trace. [Three complete proofs](examples/lean_spec_demo/README.md#what-the-theorem-says) cover HTML classification, 256-bit addition and pixel blending. `diff-lean` helps find counterexamples before proving a rewrite.
- **Constant-time checks.** [`Core/ConstTime.lean`](lean/MallowCert/Core/ConstTime.lean) proves that changing `secret` inputs preserves branch, address and division-operand traces for eligible x86-64 and ARM64 procedures. The model covers architectural execution.
- **GPU race checking.** [All four formats](docs/verification.md#write-and-read-write-races) share checks for global write/write and read/write conflicts and for shared-memory hazards between barriers. PTX supports static grid proofs and checking a concrete launch.

## Proofs and sandboxing

- **SIMD and floating-point results.** Give CFG-TV lane operations, shuffles, masks, rounding and fused operations precise semantics. Start with a packed byte add whose proof rejects subtraction even when every address is safe.
- **More procedures and targets.** Cover local storage, views and runtime guards in CFG-TV. Prove disjoint sub-slice capabilities at calls. Extend the x86-64 trace export to ARM64 and Wasm32.
- **A smaller trusted front end.** Prove that the shared source policy faithfully captures the source contracts. Compare the machine models with reproducible instruction traces from hardware.
- **Spectre-v1 hardening.** Define a speculative execution model for software fault isolation, then check the masks or fences needed before loads through untrusted offsets.
- **In-process guests.** Let a Blood host compile a guest to verified bytes without spawning the CLI.

## GPU and portable compute

- **Asynchronous copies.** Model PTX `cp.async`, `commit_group` and `wait_group`. Prove that a double-buffered kernel waits for each tile before reading it and finishes all reads before reuse.
- **Indirect dispatch.** Check launch dimensions read from GPU buffers and the barriers between dependent dispatches. Support scalar parameters alongside buffers on portable GPU targets.
- **Library kernels.** Ship certified prefix sums, stream compaction, radix sort and worklist binning with explicit launch contracts.
- **Wasm32 SIMD.** Add `v128` instructions, encodings and checks for browser workloads such as rasterization and tokenization.

## Language and compiler

- Split [`emit/x86.blood`](compiler/src/emit/x86.blood) by pass and compare the emitted bytes across the corpus.
- Map Lean rejections to the source instruction, the buffer and the missing bound. Make front-end and checker disagreements easy to reproduce.
- Add vector spilling, labelled loop exits, dense integer jump tables and a bound on total stack use for depth-limited recursion.
- Retire production uses of `--emit gas` in favor of certified objects and archives. Keep `--emit asm` as an explicitly uncertified listing.
- Check buffer lifetimes across outstanding `io_uring` and `kqueue` operations.
