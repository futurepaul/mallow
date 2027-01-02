# Mallow FAQ

## Why not just write Rust `unsafe` or C intrinsics and trust LLVM?

If LLVM emits the same instructions in the same order, you tie. Keep the original.

LLVM can pick a worse schedule or miscompile a loop. Neither Rust's `unsafe` nor a C intrinsic proves you own the 64 bytes you just loaded. [Take the mask off one load](../README.md#try-to-break-it) and the output can still be perfect. Mallow refuses to write the object.

Keep the [Rust, C or Blood app](../examples/interop/README.md). Pick the instructions for one loop. Time the app. [Compare Mallow with other languages and verification tools](comparison.md).

## Do I have to install Lean 4 to run Mallow?

No. The [v0.2.0 downloads](https://github.com/futurepaul/mallow/releases/tag/v0.2.0) include the compiled Lean checker. It runs inside `mallow`. Your kernel doesn't link it.

Linux needs glibc 2.36 or newer and `libgmp.so.10`. The macOS 15+ archive [includes GMP](../THIRD_PARTY.md#gnu-gmp-in-prebuilt-releases). [Building from source](../README.md#build-from-source) or working on proofs takes Lean 4.37.0. These docs track [`main`](status.md#what-shipped-on-main). Build it for VBMI/VBMI2, dense integer `match`, `io_uring` guards, copy-and-patch stencils and the [new VM and lowering features](status.md#hot-loops-and-vm-dispatch).

## What's in the trusted computing base (TCB)? What if the compiler or Lean has a bug?

Mallow's compiler is written in Blood. A bad register allocation can turn a safe load into an overread. Lean checks the [ELF](../lean/MallowCert/Object.lean) or [Mach-O](../lean/MallowCert/Arm64Object.lean) against the policy before Mallow writes it. That keeps code generation, register allocation and object construction outside the safety trust boundary.

You trust the front end and policy serializer, Lean's kernel, compiler and runtime, and the [machine models](verification.md#the-theorems). If the model gets an instruction wrong, Lean proves a property of the wrong machine. The [full list](verification.md#trusted-computing-base) includes the C bridge, file writer, linker, loader, hardware, foreign code and caller.

[CFG-TV](../lean/MallowCert/Core/CfgTv.lean) separately compares eligible x86-64, ARM64, Wasm32 and PTX procedures with the compiler's IR. You trust the IR serializer. Read `--tv-report` and use `--require-tv-all` to fail on a skip.

The [20 audits and four demos](../README.md#proof-audits) cover **35,033 + 543 = 35,576 environment theorems**, including Lean-generated helpers. **0 `sorry`**, [**0 `bv_decide`**](../lean/ratchet.txt). Allowed axioms are `[propext, Classical.choice, Quot.sound]`.

## Does Lean prove my loop computes the right answer?

You can prove it against a specification. The automatic checks alone will happily certify `vpsubb` if you write it in place of `vpaddb`. With inputs 2 and 1, your parity test catches 1 where you wanted 3. If the compiler makes that swap behind your back, [CFG-TV rejects it](../compiler/src/emit/x86_cfg_tv_tests.blood).

CFG-TV checks [native integer SIMD](../lean/MallowCert/Core/Simd.lean) by default and [scalar IEEE-754](../lean/MallowCert/Core/Ieee754.lean) on all four comparison targets. Keep [diffing the bytes](../pkg/paint/README.md#bit-exact-verification), especially for packed floating-point SIMD and approximate GPU math.

To prove the algorithm, run `mallow export-lean` for eligible x86-64, ARM64, Wasm32 or PTX code. Prove its trace matches [your spec](../examples/lean_spec_demo/CrossTarget.lean) or use `mallow import-wasm` to [turn your pure fallback's Wasm bytes into the spec](../examples/wasm_oracle_demo/README.md). The [Euler demo](../examples/deterministic_sim/README.md) proves 0 ULP across all four targets for separately rounded `f32` steps with gradual underflow and no NaN intermediates or results.

## How can I tell whether my loop spills?

On `main` after v0.2.0, run `mallow check --report-proc NAME file.mlw`. Inspect `loop_spills` and the named values. Try a private [`cold proc`](verification.md#cold-procedures) if a rarely taken call forces saves on the hot path. With [lowering contracts](verification.md#lowering-checker), `pin lease` rejects a spill of one value and `no_spill` rejects any spill in the procedure. Time both versions.

Use `no_bounds_checks` to catch remaining runtime bounds checks and `table match` to require a jump table. To branch on arithmetic overflow, `lease (r, overflow) = add_ovf(a, b);` gives you [both results](verification.md#paired-arithmetic).

## Can I limit a guest's effects and running time?

On x86-64, ARM64 and Wasm32, `--hermetic` rejects writable globals, externs, I/O, `unsafe` and `guarded_u32`. Add `bounded(fuel)` for termination across ordinary acyclic calls and [closed table tail-call cycles](verification.md#closed-procedure-tables). Each loop iteration or table transfer spends one unit. [Process isolation](verification.md#bounded-and-hermetic-guests) is a separate job.

On Linux x86-64, a [`pkg/jit`](../pkg/README.md#copy-and-patch-jit) broker can compile VM bytecode after the tab has lost permission to create executable mappings. The tab runs the code from an existing slot. The broker still has to validate the program and seal the slot before announcing it.

## When can I reuse a buffer after asynchronous I/O?

Submission alone is insufficient. [`pkg/iouring`](../pkg/iouring/README.md) drains completions and reclaims buffers before returning them to the CPU. [`IoRingGuard`](verification.md#linux-io_uring) proves that checked guards deny CPU access while the kernel owns a buffer. Your host must still follow the protocol. A plain I/O completion annotation does not wait for Linux.

## How fast is certification? Doesn't formal verification take hours?

The checker is already compiled. Small kernels have taken about **13–50 ms** to build and certify. On an Apple M4 Pro, [this x86-64 kernel](../examples/hello_add_bytes.mlw) took **14.2 ms** (median of 15 warm builds, v0.1.0).

```sh
mallow build --deny-unsafe --timings --emit elf examples/hello_add_bytes.mlw -o add.o
```

In [llama.mallow](https://github.com/futurepaul/llama.mallow), a tensor-core attention kernel of 322 source lines, which becomes 18,169 lines of PTX, builds with its memory-safety proof in **1.1 s** on a Ryzen 9 9950X3D (a fresh clone with all 120 kernel files builds in about **10 s** with Mallow v0.2.0). The first tensor-core version passed the memory-safety check and gave wrong answers. Comparing it with the one-token reference caught that.

[Use your brian](https://github.com/futurepaul/brian). Compiling and checking all **155 browser engine modules** took **about 10 seconds** on a Ryzen 9 9950X3D (32 threads). A fresh Debian 13 container took **about 50 seconds** from clone to first page, with the system packages already installed, including downloading Mallow and Blood. The 155 certificates establish memory safety of the engine's machine code, as long as the host passes live buffers with the right lengths. Browser correctness and Blood host security are outside their scope.

## What does the caller still have to uphold?

Keep the buffers live through completion. Pass true lengths **in elements**. Keep each writable slice disjoint from every other argument. Check the declared CPU features before dispatch.

On native targets, [SIMD byte offsets](verification.md#guarded-arenas-and-byte-offsets) still need space for the full vector. A `guarded_u32` slice adds a separate obligation. For `u64`, reserve 32 GiB and protect everything beyond the live prefix. A bad index can fault. Read `--assumptions` and the generated C header before calling.

A violated `requires` on a safe x86-64, ARM64 or Wasm32 export [traps before any store, call or normal return](verification.md#requires-at-the-boundary). On the GPU, [meet every `requires`](verification.md#requires-at-the-boundary), including scalar clauses. Order separate dispatches. Align every PTX buffer to 16 bytes. `--assumptions` flags vector accesses with `requires_align16`. It omits scalar clauses.

`ptx-race: per-goal witness only` means different checks can pass on different launches. A bounded proof covers up to three workgroups. For either, [check the exact grid, buffers and scalars](../skills/mallow/references/targets.md#check-one-exact-launch) you intend to use.

```sh
mallow verify k.ptx --against k.mlw --launch grid.ptl1
```

Use `--require-ptx-race-static` on `build` or `check` to reject both scopes. It accepts proofs for all legal grids or all non-wrapping grids. Read the [report](../README.md#what-to-watch-for) for coherent reads and excluded atomics.

## Why not stay on the CPU? Why PTX, SPIR-V, Metal and WGSL too?

For one cold search, stay on the CPU. With [`bgrep` on an RTX 5070 Ti](../benchmarks/bgrep/README.md#part-b--we-paid-for-the-whole-computer--do-not-evict-resident-vram-gpu-escalation), it took **95 queries** to pay for CUDA startup, JIT and upload. With 48.01 MiB resident, an absent search took **0.093 ms**. The 200-query stream beat warm Ryzen AVX-512 by **2.01×** including startup and upload, with **0 bytes different**.

[One source file](../skills/mallow/examples/gpu_add.mlw) builds for all four formats. They share [race checks](../lean/MallowCert/Core/RaceFree.lean). PTX can prove XOR swizzles and quotient/remainder tile grids [under layout and overflow bounds](verification.md#write-and-read-write-races). SPIR-V, Metal and WGSL accept a smaller language with up to 32 [`u32` or `f32` scalar parameters](../lean/MallowCert/Core/GpuScalar.lean). Lean checks the PTX text, SPIR-V bytes or shader source. You trust the downstream compiler and driver.

## What about Spectre and constant-time code?

Change only the `secret` inputs of an eligible x86-64, ARM64 or Wasm32 procedure. [Lean proves](../lean/MallowCert/Core/ConstTime.lean) the branch decisions, memory addresses and operands to variable-latency division stay the same. For [Wasm](../lean/MallowCert/Wasm/Ct.lean), start with a straight-line, frame-free, unmetered leaf. Keep control flow public. JIT timing, speculation and other microarchitectural leakage are outside the model. No Spectre guarantee.

## How do I try this with my coding agent right now?

Point your agent at [the repo](https://github.com/futurepaul/mallow) or a local clone. Use the [v0.2.0 binary](https://github.com/futurepaul/mallow/releases/tag/v0.2.0) with its bundled skills. For the current checkout, [build `main`](../README.md#build-from-source) and put `target/mallow` on `PATH`. Give it [Mallow](../skills/mallow/SKILL.md), [Benchmax](../skills/benchmax/SKILL.md) and a workload.

> Read `skills/mallow/SKILL.md` and `skills/benchmax/SKILL.md`. Profile my app. Benchmax one hot loop. Keep the fallback. Require `--deny-unsafe`. Diff the outputs and benchmark the whole app. Keep the change only if the bytes match and the app gets faster.

From the clone, take [the 60-second test](../skills/benchmax/check.sh) with Python 3 and `cc`. Plain `check` runs the front end. Add `--certify-inproc` to run Lean without writing an object.

```sh
mallow check --deny-unsafe --certify-inproc --assumptions examples/find_byte.mlw
bash skills/benchmax/check.sh
```

The out-of-bounds load fails to build. The subtraction builds and fails the native C test.
