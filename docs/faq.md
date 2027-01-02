# Mallow FAQ

## Why not just write Rust `unsafe` or C intrinsics and trust LLVM?

If LLVM emits the same instructions in the same order, you tie. Keep the original.

LLVM can pick a worse schedule or miscompile a loop. Neither Rust's `unsafe` nor a C intrinsic proves you own the 64 bytes you just loaded. [Take the mask off one load](../README.md#try-to-break-it) and the output can still be perfect. Mallow refuses to write the object.

Keep the [Rust, C or Blood app](../examples/interop/README.md). Pick the instructions for one loop. Time the app. [Compare Mallow with other languages and verification tools](comparison.md).

## Do I have to install Lean 4 to run Mallow?

No. The [v0.1.0 downloads](https://github.com/futurepaul/mallow/releases/tag/v0.1.0) are about 6 MB for Linux x86-64 and 7 MB for Apple Silicon macOS, compressed. The compiled Lean checker runs inside `mallow`. Your kernel doesn't link it.

Linux needs glibc 2.36 or newer and `libgmp.so.10`. The macOS 15+ archive [includes GMP](../THIRD_PARTY.md#gnu-gmp-in-prebuilt-releases). [Building from source](../README.md#build-from-source) or working on proofs takes Lean 4.37.0.

## What's in the trusted computing base (TCB)? What if the compiler or Lean has a bug?

A bad register allocation can turn a safe load into an overread. Lean checks the [ELF](../lean/MallowCert/Object.lean) or [Mach-O](../lean/MallowCert/Arm64Object.lean) bytes against the policy. Neither the register allocator nor the front end gets to vouch for that load.

You still trust the front end to read the source and extract the right policy. You trust Lean's kernel, compiler and runtime, and the [`MallowCert` machine models](verification.md#the-theorems). If the model gets an instruction wrong, Lean proves a property of the wrong machine. The [full list](verification.md#trusted-computing-base) includes the C bridge, file writer, linker, loader, hardware, foreign code and caller.

[CFG-TV](../lean/MallowCert/Core/CfgTv.lean) separately compares scalar control flow, addresses and values against the compiler's IR on x86-64, ARM64 and Wasm32. You trust the IR serializer. Read `--tv-report`. Use `--require-tv-all` to fail on a skipped procedure.

The [13 audits](../README.md#proof-audits) plus [Spec](../lean/MallowCert/Spec.lean) and [BumperCars](../examples/lean_spec_demo/BumperCars.lean) cover **24,918 environment theorems**, including Lean-generated helpers. **0 `sorry`**, [**0 `bv_decide`**](../lean/ratchet.txt). Allowed axioms are `[propext, Classical.choice, Quot.sound]`.

## Does Lean prove my loop computes the right answer?

No. Replace `vpaddb` with `vpsubb`. Both certify. Give them 2 and 1. You get 3 from the first and 1 from the second.

[Lean checks](verification.md#target--property) bounds and read-only memory. CPU and Wasm loops can opt into termination with `bounded(fuel)`. GPU kernels get termination, matching barriers and race checks within the reported scope. Even `tv: compared 1/1 procs` leaves SIMD lane values and floating-point arithmetic to your tests.

Keep the plain Rust, C or Blood version. [Fuzz both and diff the bytes](../pkg/paint/README.md#bit-exact-verification). For eligible x86-64 procedures, `mallow export-lean` lets you [prove trace refinement against your own spec](../examples/lean_spec_demo/README.md#what-the-theorem-says).

## How fast is certification? Doesn't formal verification take hours?

The checker is already compiled. Small kernels have taken about **13–50 ms** to build and certify. On an Apple M4 Pro, [this x86-64 kernel](../examples/hello_add_bytes.mlw) took **14.2 ms** (median of 15 warm builds, v0.1.0).

```sh
mallow build --deny-unsafe --timings --emit elf examples/hello_add_bytes.mlw -o add.o
```

A 17,700-line Tensor Core PTX attention kernel builds with its memory-safety proof in **1.3 s**. The first version passed and gave wrong answers. Comparing it with the one-token reference caught that.

Compiling and certifying 155 browser engine modules took **about 20 s** cold, in parallel, on a Ryzen 9 9950X3D. That's the engine build alone. Lean checked its machine code for memory safety.

## What does the caller still have to uphold?

Keep the buffers live through completion. Pass true lengths **in elements**. Keep each writable slice disjoint from every other argument. Check the declared CPU features before dispatch.

On the GPU, [meet every `requires`](../skills/mallow/references/targets.md#what-the-host-must-do), including scalar clauses. Order separate dispatches. Align every PTX buffer to 16 bytes. `--assumptions` flags vector accesses with `requires_align16`. It omits scalar clauses.

`ptx-race: per-goal witness only` means different checks can pass on different launches. A bounded proof covers up to three workgroups. For either, [check the exact grid, buffers and scalars](../skills/mallow/references/targets.md#check-one-exact-launch) you intend to use.

```sh
mallow verify k.ptx --against k.mlw --launch grid.ptl1
```

Use `--require-ptx-race-static` on `build` or `check` to reject both scopes. It accepts proofs for all legal grids or all non-wrapping grids. Read the [report](../README.md#what-to-watch-for) for coherent reads and excluded atomics.

## Why not stay on the CPU? Why PTX, SPIR-V, Metal and WGSL too?

For one cold search, stay on the CPU. [`bgrep`](../benchmarks/bgrep/README.md#cumulative-stream-summary--crossover-query-count) needed **43 queries** to pay for CUDA startup, JIT and upload.

With 48.01 MiB already in RTX 5070 Ti VRAM, an absent search took **0.104 ms** against **2.241 ms** on warm Ryzen 9 9950X3D AVX-512. **21.58×** for that search. **0 bytes different** over 200 interleaved queries.

[One source file](../skills/mallow/examples/gpu_add.mlw) builds for all four formats. They share [global and shared-memory race checks](../lean/MallowCert/Core/RaceFree.lean). [Drop a barrier here](../benchmarks/ptx_pingpong/README.md#static-race-checks) and Lean reports a write race before you get any PTX. SPIR-V, Metal and WGSL take a [smaller subset](../skills/mallow/references/targets.md#portable-gpu-subset). Lean checks [PTX text](../lean/MallowCert/PtxAudit.lean), SPIR-V bytes or shader source. You trust the downstream compiler and driver.

## What about Spectre and constant-time code?

Change only the `secret` inputs of an eligible x86-64 or ARM64 procedure. [Lean proves](../lean/MallowCert/Core/ConstTime.lean) the branch decisions, memory addresses and operands to variable-latency division stay the same. Speculative execution and other microarchitectural leakage are outside the model. No Spectre guarantee.

## How do I try this with my coding agent right now?

Point your agent at [the repo](https://github.com/futurepaul/mallow) or a local clone. Put the [v0.1.0 binary](https://github.com/futurepaul/mallow/releases/tag/v0.1.0) on `PATH`. Give it [Mallow](../skills/mallow/SKILL.md), [Benchmax](../skills/benchmax/SKILL.md) and a workload.

> Read `skills/mallow/SKILL.md` and `skills/benchmax/SKILL.md`. Profile my app. Benchmax one hot loop. Keep the fallback. Require `--deny-unsafe`. Diff the outputs and benchmark the whole app. Keep the change only if the bytes match and the app gets faster.

From the clone, take [the 60-second test](../skills/benchmax/check.sh) with Python 3 and `cc`. Plain `check` runs the front end. Add `--certify-inproc` to run Lean without writing an object.

```sh
mallow check --deny-unsafe --certify-inproc --assumptions examples/find_byte.mlw
bash skills/benchmax/check.sh
```

The out-of-bounds load fails to build. The subtraction builds and fails the native C test.
