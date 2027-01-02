# Where Mallow fits

**Pick the instructions for one hot loop. Have Lean check the emitted code on every build.** We built Mallow so you or your agent can try a different register schedule, vector width or tail strategy, certify the result and time it inside the application you already ship.

The [compressed Linux release](faq.md#do-i-have-to-install-lean-4-to-run-mallow) is about **6 MB** and includes the compiler and the native Lean 4 checker. No Lean installation, solver or handwritten safety proof required. The [audits](verification.md#counting-theorems) cover **24,918 environment theorems**, including generated helpers, with **0 `sorry` and 0 `bv_decide`**. Building and certifying [a small AVX-512 loop](../examples/hello_add_bytes.mlw) took [**14.2 ms**](faq.md#how-fast-is-certification-doesnt-formal-verification-take-hours) on an M4 Pro, the median of 15 warm builds.

`mallow build --deny-unsafe` checks the output for **seven targets**. Lean sees the x86-64 and ARM64 machine code, Wasm32 bytes, PTX text, SPIR-V bytes, Apple Metal shader source or WGSL before Mallow writes the file. The [GPU compiler and driver](verification.md#trusted-computing-base) still turn the shader into device instructions.

## What that buys in a real application

| Workload | What changed | Measured result |
| --- | --- | --- |
| [Rust CSV scanner](../examples/benchmax_rust/README.md) | Replace the quote-aware delimiter scan with AVX-512 or NEON. Keep the Rust API and fallback. | **12–18×** over the pure Rust loop in release mode (`rustc -C opt-level=3 -C target-cpu=native`). Across 1, 4 and 16 MiB, 31 interleaved pairs per size gave 12.0–16.3× on Ryzen 9 9950X3D and 16.2–17.9× on M4 Pro. Zero bytes differed. |
| [Blood `bgrep` on Ryzen 9 9950X3D](../benchmarks/bgrep/README.md) | Replace literal counting. Keep the CLI and file walker. | **1.27×** on `ERROR` against the faster native `+crt-static` build of `kgrep` 0.1.3 over 51 interleaved runs. The 95% interval for that speedup includes a tie. `kgrep` wins the 10,000-file walk. |
| [`bgrep` on Apple M4 Pro](../benchmarks/bgrep/arm64/README.md) | Use NEON for the same job. | **2.39×** over stock `bgrep` on dense date matches, 31 interleaved runs. All eight workloads matched byte for byte. |
| [GPU search on RTX 5070 Ti](../benchmarks/bgrep/README.md#all-legal-grids) | Keep 48.01 MiB in VRAM. Require a static race proof for **all legal grids**. | **525 GB/s** for an absent query, 244.5 GB/s across 200 mixed queries. Including upload, cold CUDA startup and PTX JIT, the stream beat warm Ryzen AVX-512 by 3.45×. |
| [FFmpeg PNG Paeth](../benchmarks/ffmpeg_checkasm/README.md) | Replace handwritten NASM at the same vector width on Ryzen 9 9950X3D. | **2.70×** at eight bytes per pixel by median cycles over five runs. The suite passed 22/22 `checkasm` checks on each of three seeds. |

We also use Mallow at engine scale. A [cold parallel build](faq.md#how-fast-is-certification-doesnt-formal-verification-take-hours) compiled and memory-safety checked **155 browser engine modules in about 20 seconds** on the Ryzen. A separate LLM engine uses **120 kernels**. In both projects the [proofs](verification.md#the-theorems) cover certified code under its stated contracts.

## Can I prove two implementations compute the same thing?

**Yes.** For eligible scalar x86-64 procedures, give both the same mathematical specification and prove that each implements it. Their instructions, tables and intermediate values can be completely different.

Take [pixel blending](../examples/lean_spec_demo/demo.mlw). The spec rounds a product divided by 255. The optimized implementation adds 128 and uses two shifts and an add. [`BumperCars.blend_machine`](../examples/lean_spec_demo/BumperCars.lean) connects the rounded, saturated answer to the emitted x86-64 ELF for **all 16,777,216 byte triples**. That includes inputs outside the usual premultiplied range.

There are two steps to proving that result.

1. **Mallow proves the translation automatically.** On x86-64, ARM64 and Wasm32, [control-flow graph translation validation (CFG-TV)](../lean/MallowCert/Core/CfgTv.lean) proves that the emitted code for each compared procedure follows the compiler's IR. It matches scalar control flow, bounds, addresses, calls, spills and integer values across loops. In a [browser coverage run](status.md), it compared **15,490 of 15,629 procedures (99.1%)** across 151 roots with zero mismatches. Use `--tv-report` to see skips or `--require-tv-all` to reject them. The [front end and IR serializer](verification.md#translation-validation-cfg-tv-and-return-values) remain trusted.
2. **You can prove the algorithm against an independent Lean spec.** For eligible x86-64 procedures, `mallow export-lean` embeds the exact ELF, policy, certificate and CFG witness. [`MallowCert.Spec.Proc.sound`](../lean/MallowCert/Spec.lean) connects the accepted bytes to a trace of effects and returns. Prove the trace agrees with your spec and the theorem reaches the machine code. The [worked proofs](../examples/lean_spec_demo/README.md#what-the-theorem-says) state the acceptance, ABI and memory assumptions explicitly and use only Lean’s three standard axioms. Alongside `blend_machine`, `html_machine` covers every input byte and its lookup address. `add256_machine` covers eight limb loads, four stores and the final carry for arbitrary 256-bit inputs.

Try the [demo](../examples/lean_spec_demo/README.md) from the repository root. The first command requires complete translation coverage. The second generates the bridge used by the Lean proofs.

```sh
mallow build --deny-unsafe --require-tv-all --emit elf examples/lean_spec_demo/demo.mlw -o demo.o
mallow export-lean examples/lean_spec_demo/demo.mlw -o Impl.lean
```

## Where reference tests earn their keep

[Remove a mask from a 65-byte add](../README.md#try-to-break-it) and Mallow rejects the overread. Put it back and change `vpaddb` to `vpsubb`. The addresses are still safe. CFG-TV still checks the surrounding scalar loop, but it treats **SIMD lane values and floating-point arithmetic** as opaque. A reference catches the subtraction. GPU arithmetic results also need independent checks.

That split lets an agent try a dozen AVX-512, NEON or PTX loops without writing a new arithmetic proof for each one. For example, [Cinema's tests](../pkg/cinema/src/cinema_tests.blood) compare raw float bits because one extra rounding in an sRGB polynomial can move a channel from 111 to 112. For eligible scalar code, `mallow diff-lean` can find and shrink a counterexample while you develop the full proof.

## How the proof systems compare

| Project | What it proves | What Mallow brings |
| --- | --- | --- |
| [CompCert](https://compcert.org/man/manual001.html) | A verified compiler preserves observable behavior for well-defined programs in its supported C semantics. | We validate each emitted artifact. A new optimizer or register allocator can ship without a new compiler proof. The checker still has to accept its output. |
| [CakeML](https://cakeml.org/) | A proof connects ML semantics to machine code through a compiler that can bootstrap itself. | Keep the existing host and link one certified object. The proof starts at the supplied policy and, for translation validation, the IR. |
| [Vale](https://www.usenix.org/conference/usenixsecurity17/technical-sessions/presentation/bond) | Specifications and annotations support functional and side-channel proofs for optimized assembly. | Standard safety checks run automatically. Eligible x86-64 and ARM64 `secret` procedures also get architectural checks on branches, addresses and division operands. |
| [Jasmin](https://jasmin-lang.readthedocs.io/en/stable/) | A verified compiler, safety and termination analysis, and EasyCrypt proofs support high-assurance cryptography. | The same build workflow handles CPU objects and four GPU formats. You can add an independent Lean spec to eligible x86-64 code. |
| [VeriWasm](https://github.com/PLSysSec/veriwasm) | A binary checker verifies sandbox isolation for x86-64 code compiled from Wasm. | Mallow checks individual slice bounds. A load one byte past the end of a slice can still be inside the sandbox. |

## Keep the host, choose the kernel

- **[Blood](https://github.com/anomalyco/blood)** gives us ownership checks and swappable services. We built the compiler in Blood. The [interop example](../examples/interop/blood/src/interop_tests.blood) runs the same calls against scalar and native implementations.
- **[Rust](https://doc.rust-lang.org/book/ch20-01-unsafe-rust.html)** checks borrowing throughout the application. Keep that API, isolate the FFI call and let Mallow check the width of every vector access. [Verus](https://github.com/verus-lang/verus) and [Kani](https://model-checking.github.io/kani/) offer complementary ways to verify Rust itself.
- **C and [LLVM](https://llvm.org/docs/Vectorizers.html)** can get portable SIMD from a scalar loop. When you want a particular unroll factor or tail mask, Mallow gives you direct control behind [the same C ABI](../examples/interop/README.md).
- **[Metal (`metal-lang`)](https://github.com/ParkerrDev/metal-lang)** supports implementation search and [Lean replay of supported word operations](https://github.com/ParkerrDev/metal-lang/blob/master/docs/word-replay.md). Mallow checks loops and buffer accesses across targets. Its `--emit metal` produces Apple's separate GPU shading language.
- **[Omega](https://github.com/drakestapleton/omega-mv)** can emit native NVIDIA instructions for GB10 from a self-hosted compiler. Mallow checks PTX before the NVIDIA toolchain takes over and reports [which grids the race proof covers](verification.md#write-and-read-write-races).
- **[Mojo](https://docs.modular.com/mojo/manual/)** brings Python-style syntax and compile-time specialization to CPU and GPU kernels. Mallow suits a loop where you already know which machine instructions you want.
- **[F*](https://github.com/FStarLang/FStar) and [Kuiper](https://github.com/FStarLang/kuiper)** support functional GPU proofs and reasoning about asynchronous launches through Pulse. Mallow checks bounds, termination, barriers and supported race patterns in each emitted kernel. The host orders separate dispatches.

Start with a measured bottleneck. Keep the [caller contract](faq.md#what-does-the-caller-still-have-to-uphold) explicit, certify every candidate, and time the whole application with dispatch and transfers included.
