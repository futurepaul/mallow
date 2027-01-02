# Where Mallow fits

**Keep your application. Give Mallow one hot loop.** Mallow is structured assembly for kernels. Leave the rest of the program in Blood, Rust, C or Metal (`metal-lang`). You or your agent write the SIMD loop or GPU kernel. Build with `--deny-unsafe`. Keep the original as a fallback, a reference and a time to beat.

[Add two 65-byte buffers](../README.md#try-to-break-it). Leave the mask off the last load and you read 63 bytes you don't own. The output can still be perfect. Mallow refuses to build it. Put the mask back and replace both `vpaddb` instructions with `vpsubb`. The object certifies. Your reference catches the mistake.

## What gets checked?

- **CPU.** Lean checks the machine code in the x86-64 or ARM64 object for in-bounds accesses and read-only protection. Opt into termination with `bounded(fuel)`. For eligible `secret` procedures, the constant-time proof covers branches, addresses and division operands. Speculation is outside the model.
- **GPU.** Lean checks PTX text, SPIR-V bytes, Apple Metal shader source or WGSL for memory safety, termination and matching barriers. Race proofs cover [specific layouts and launches](verification.md#write-and-read-write-races). Read `ptx-race:` before dispatch. The downstream compiler and driver are trusted.

[The caller](faq.md#what-does-the-caller-still-have-to-uphold) supplies live buffers, true lengths and disjoint writable regions. [Translation validation](verification.md#translation-validation-cfg-tv-and-return-values) also compares eligible CPU and Wasm procedures with the compiler's IR. SIMD lane values and floating-point results still need tests.

## What the verified systems prove

| Project | What its proof buys you | Where Mallow draws the line |
| --- | --- | --- |
| [CompCert](https://compcert.org/man/manual001.html) | Its verified optimizing compiler preserves the observable behavior of well-defined C programs within its supported subset. | We check each object against a safety policy. We still trust the front end to extract that policy. |
| [CakeML](https://cakeml.org/) | Its compiler proof connects ML semantics to concrete machine code. The verified compiler can compile itself. | We prove the checker sound. We have no end-to-end compiler proof. |
| [Vale](https://www.usenix.org/conference/usenixsecurity17/technical-sessions/presentation/bond) | Specifications and annotations can establish that hand-tuned assembly computes the intended function and avoids side channels in the model. | Both masked versions pass our safety check. A spec requiring addition can rule out subtraction. |
| [Jasmin](https://jasmin-lang.readthedocs.io/en/stable/) | Automatic safety and termination analysis, a verified compiler and EasyCrypt proofs of functional correctness for low-level cryptographic code. | We check the emitted kernel. Your tests compare the answers with the fallback. [Custom Lean specs](../examples/lean_spec_demo/README.md#what-the-theorem-says) are optional for eligible x86-64 code. |
| [VeriWasm](https://github.com/PLSysSec/veriwasm) | An independent verifier checks that x86-64 code compiled from Wasm stays inside its sandbox. | A load can stay inside a sandbox and still overrun a slice. We check the slice bounds. |

## Keep the host

[Call the same kernel from Blood, Rust or C](../examples/interop/README.md).

**[Rust](https://doc.rust-lang.org/book/ch20-01-unsafe-rust.html).** Rust checks borrowing across your application, even inside `unsafe`. For a raw SIMD load you still have to show that the full vector fits. [Verus](https://github.com/verus-lang/verus) can prove specifications for a subset of Rust. [Kani](https://model-checking.github.io/kani/) model-checks Rust proof harnesses with [loop bounds](https://model-checking.github.io/kani/tutorial-loop-unwinding.html). Use them when the property you care about lives in Rust.

**C and [LLVM](https://llvm.org/docs/Vectorizers.html).** LLVM can vectorize the same C loop for several targets. In Mallow you choose the vector width, unrolling and tail strategy. If the compiler already gives you the loop you want, keep the C.

## Five neighbors on the Agentic Language Index

[Parker Hunt's index](https://language-index.parkerhunt.me/) compares toolchains on common programs. These five overlap with different parts of Mallow.

- **[Blood](https://github.com/anomalyco/blood)** checks ownership and lets you swap services at compile time. We wrote the Mallow compiler in it. Our [Blood test](../examples/interop/blood/src/interop_tests.blood) swaps scalar and native implementations and compares them at 11 lengths.
- **[Metal (`metal-lang`)](https://github.com/ParkerrDev/metal-lang)** is a systems language for agents. It can search for an implementation that meets a spec. Its [Lean checker](https://github.com/ParkerrDev/metal-lang/blob/master/docs/word-replay.md) can catch a wrong answer in the emitted x86-64 or ARM64 bytes for supported word operations. Mallow's `--emit metal` targets Apple's separate GPU shading language.
- **[Omega](https://github.com/drakestapleton/omega-mv)** has a self-hosted compiler that can emit NVIDIA machine instructions directly for GB10. Our NVIDIA proof stops at PTX.
- **[Mojo](https://github.com/modular/modular/tree/main/Mojo)** brings Python syntax and metaprogramming to CPU and GPU programming. Choose it to write reusable kernels at a higher level.
- **[F\*](https://github.com/FStarLang/FStar)** underlies [Kuiper](https://github.com/FStarLang/kuiper), which can prove GPU kernel results and reason about asynchronous launches before generating CUDA. In Mallow the host orders dispatches.

## Why hasn't anyone done this before?

VeriWasm checks native binaries. Jasmin automates safety checks. Metal checks emitted instructions in Lean. Mallow brings four things together so you can afford to try a dozen versions of one loop.

1. **Split the work.** We [prove the checker sound](../README.md#proof-audits). You write zero proofs for the standard safety checks. Your fallback supplies expected answers.
2. **Let an agent do the repetitive part.** It can write the masked AVX-512 load, try a NEON version or [remove a GPU barrier by alternating tiles](../benchmarks/ptx_pingpong/README.md#static-race-checks). It can rerun the tests and time the app after every edit.
3. **Compile the checker.** Lean 4 builds native code that runs inside `mallow`. No SMT solver. The [v0.1.0 downloads](faq.md#do-i-have-to-install-lean-4-to-run-mallow) are about 6 MB for Linux x86-64 and 7 MB for Apple Silicon macOS, compressed. [Building and certifying a small AVX-512 loop](faq.md#how-fast-is-certification-doesnt-formal-verification-take-hours) took 14.2 ms on an M4 Pro, median of 15 warm builds.
4. **Check each output.** We can change the optimizer or register allocator without proving each pass correct. Lean checks the [resulting machine code](verification.md#trusted-computing-base) before Mallow writes the object.

## When not to use Mallow

- You can't find a hot loop, or the app fails to get faster once you count dispatch and transfers. Keep the fallback.
- You need a proof of every SIMD or floating-point result. A million matching test cases still leave the next one open.
- You can't enforce the caller contract or your launch falls outside the race proof. Fix that before shipping.
