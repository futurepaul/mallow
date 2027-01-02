# Mallow wishlist

The next step for each proof is a program we can accept, a bad rewrite we can reject, or an assumption we can remove. The [verification ledger](docs/verification.md) records the guarantees you can use today.

## Shipped

The list includes [work on `main` after v0.2.0](docs/status.md#hot-loops-and-vm-dispatch).

- **Lowering contracts.** [Reports and diagnostics](docs/verification.md#lowering-checker) show spills, remaining bounds checks and table fallbacks. `pin lease`, `no_spill`, `no_bounds_checks` and `table match` make them build errors.
- **Threaded dispatch.** [Closed procedure tables](docs/verification.md#closed-procedure-tables) reuse the frame across pure tail-call cycles on x86-64, ARM64 and Wasm32. [Private cold helpers](docs/verification.md#cold-procedures) preserve more native registers on rare paths.
- **Checked word arithmetic.** [Paired results](docs/verification.md#paired-arithmetic) expose overflow, carry and borrow on all three targets.
- **Native slice addressing.** [Byte-indexed SIMD](docs/verification.md#guarded-arenas-and-byte-offsets) works directly on word slices. `guarded_u32` admits a separately declared MMU arena contract.
- **Dense integer jump tables.** Runtime [`match`](docs/verification.md#dense-integer-match) uses checked dispatch on x86-64 ELF, ARM64 ELF and Mach-O, and Wasm32 (`br_table`). CFG-TV rejects swapped arms and the constant-time checker rejects secret selectors.
- **Linux `io_uring` lifetimes.** [`Core/IoRing`](lean/MallowCert/Core/IoRing.lean) models buffers and direct descriptors. [`Core/IoRingGuard`](lean/MallowCert/Core/IoRingGuard.lean) and [`X86/IoRingGuard`](lean/MallowCert/X86/IoRingGuard.lean) prove multi-call guard safety down to the syscall bytes. [`pkg/iouring`](pkg/iouring/README.md) uses hard-linked closes after short reads.
- **In-process VM guests.** [Copy-and-patch stencils](docs/verification.md#copy-and-patch-jit) let a Blood broker validate, stitch and publish VM bytecode to a sealed [JIT slot](pkg/jit/README.md) without spawning the CLI.
- **Fuel across calls.** [`bounded(fuel)`](docs/verification.md#bounded-and-hermetic-guests) proves termination across acyclic internal calls and table tail-call cycles on x86-64, ARM64 and Wasm32. Each loop iteration or table transfer spends one unit. Exhaustion returns zero.
- **Guest isolation.** `--hermetic` excludes writable globals, external calls, I/O and unsafe code on x86-64, ARM64 and Wasm32. x86-64 also supports saved certificates (`--emit-cert` and `verify --cert`) and [a Linux JIT](pkg/jit/README.md) with pre-mapped executable slots, a seccomp filter that denies new executable mappings, and checked publication of multi-procedure guests.
- **Invariant inference in Lean.** x86-64 joined ARM64, Wasm32 and PTX. [The x86 proposer](lean/MallowCert/X86/Infer.lean) replaced 2,117 lines of duplicate analysis in [`lean_cert.blood`](compiler/src/emit/lean_cert.blood). Blood still writes the wire format. The checker validates each proposed invariant.
- **One translation validator.** [`Core/CfgTv.lean`](lean/MallowCert/Core/CfgTv.lean) compares eligible procedures against IR on x86-64, ARM64, Wasm32 and PTX (`PXT1`). PTX checks per-lane control flow, addresses, stores and barriers. Use `--require-tv-all` to reject skips. The [audit ratchet](lean/ratchet.txt) holds `bv_decide` use at zero.
- **Numeric translation checks.** CFG-TV checks supported [integer SIMD](lean/MallowCert/Core/Simd.lean) operations on x86-64 and ARM64 and [scalar IEEE-754](lean/MallowCert/Core/ScalarFp.lean) operations on all four targets by default.
- **Functional proofs.** `mallow export-lean` connects eligible artifacts on all four targets to [`MallowCert.Spec`](lean/MallowCert/Spec.lean). The [worked proofs](examples/lean_spec_demo/README.md#what-the-theorem-says) cover HTML classification, 256-bit addition and pixel blending. [`import-wasm`](examples/wasm_oracle_demo/README.md) brings in a compiled Rust reference. [DeterministicSim](examples/deterministic_sim/README.md) proves bit-exact agreement for a four-target Euler step under its floating-point assumptions. `diff-lean` tests for counterexamples.
- **Constant-time checks.** [`Core/ConstTime.lean`](lean/MallowCert/Core/ConstTime.lean) proves that changing `secret` inputs preserves branch, address and division-operand traces for eligible x86-64, ARM64 and [Wasm32](lean/MallowCert/Wasm/Ct.lean) procedures. Wasm32 requires unmetered, frame-free leaves. The proof covers architectural execution.
- **GPU race checking.** [All four formats](docs/verification.md#write-and-read-write-races) share checks for global write/write and read/write conflicts and for shared-memory hazards between barriers. PTX supports static grid proofs, including XOR swizzles and 2D quotient grids, and checking a concrete launch.
- **Portable GPU scalars.** [`Core/GpuScalar`](lean/MallowCert/Core/GpuScalar.lean) lays out up to 32 `u32` or `f32` parameters in a single immutable block on SPIR-V, Metal and WGSL.

## Proofs and sandboxing

- **Packed floating-point SIMD and shuffles.** Extend CFG-TV to check packed rounding, fused operations and more lane permutations. Reject a wrong shuffle even when every address is safe.
- **More procedures.** Cover local storage, views and runtime guards in CFG-TV. Prove in Lean that a caller can split a slice into disjoint subregions and pass them to one callee.
- **A smaller trusted front end.** Prove that the shared source policy faithfully captures the source contracts. Compare the machine models with reproducible instruction traces from hardware.
- **Spectre-v1 hardening.** Define a speculative execution model for software fault isolation, then check the masks or fences needed before loads through untrusted offsets.
- **In-process source compilation.** Extend the Blood host API beyond VM stencils and prebuilt ELF guests to compile `.mlw` source directly.

## GPU and portable compute

- **Nonlinear access patterns.** Extend static race proofs to indirect writes such as `out[ix[i]]` when the caller can prove distinct destinations. Reject collisions even if every index is in bounds.
- **Asynchronous copies.** Model PTX `cp.async`, `commit_group` and `wait_group`. Prove that a double-buffered kernel waits for each tile before reading it and finishes all reads before reuse.
- **Indirect dispatch.** Check launch dimensions read from GPU buffers and the barriers between dependent dispatches.
- **Library kernels.** Ship certified prefix sums, stream compaction, radix sort and worklist binning with explicit launch contracts.
- **Wasm32 SIMD.** Add `v128` instructions, encodings and checks for browser workloads such as rasterization and tokenization.

## Language and compiler

- Split [`emit/x86.blood`](compiler/src/emit/x86.blood) by pass and compare the emitted bytes across the corpus.
- Map Lean rejections to the source instruction, the buffer and the missing bound. Make front-end and checker disagreements easy to reproduce.
- Add vector spilling, labelled loop exits and a bound on total stack use for depth-limited non-tail recursion.
- Retire production uses of `--emit gas` in favor of certified objects and archives. Keep `--emit asm` as an explicitly uncertified listing.
- Check buffer lifetimes across outstanding `kqueue` operations.
