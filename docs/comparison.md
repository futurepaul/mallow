# Where Mallow fits

**Zero Lean required — and if you DO write Lean, here's the extra superpower you unlock.** Prove that two implementations agree on every input, even when they use different algorithms and run on different machines.

- [One pixel, four binaries](../examples/lean_spec_demo/CrossTarget.lean). Division in the spec, shifts and adds in the kernel. All **16,777,216 byte triples** agree on x86-64 ELF, ARM64 ELF and Mach-O, and Wasm32.
- [Your own `.wasm` as the spec](../examples/wasm_oracle_demo/README.md). Compile a pure Rust, Blood or C fallback to closed scalar Wasm. `mallow import-wasm` brings those exact bytes into Lean. No math to transcribe.
- [Lockstep physics](../examples/deterministic_sim/README.md). A symplectic Euler step returns the same position bits on x86-64, ARM64, Wasm32 and NVIDIA PTX. [`Core/Ieee754`](../lean/MallowCert/Core/Ieee754.lean) lets us state exactly when that holds. Each `f32` operation rounds separately to nearest-even, underflow is gradual and no intermediate or result is NaN.

**What runs automatically?** `mallow build --deny-unsafe` checks seven targets before writing the file. Lean sees the native code, Wasm32 bytes, PTX text, SPIR-V bytes, Metal source or WGSL. The GPU compiler and driver still turn shaders into device instructions.

**The compiler is written in Blood.** Lean checks its output, so you can leave code generation, register allocation and object emission outside the safety proof's trust boundary. You still trust the front end and the [policy and IR serializers](verification.md#trusted-computing-base).

The [v0.2.0 downloads](faq.md#do-i-have-to-install-lean-4-to-run-mallow) include the checker. [An AVX-512 build](faq.md#how-fast-is-certification-doesnt-formal-verification-take-hours) took **14.2 ms** on an M4 Pro (median of 15 warm builds with v0.1.0). On [`main`](status.md#what-shipped-on-main), [20 audits and four demos](verification.md#counting-theorems) cover **35,576 environment theorems**, including generated helpers, with **0 `sorry` and 0 `bv_decide`**.

## What that buys in a real application

| Workload | What changed | Measured result |
| --- | --- | --- |
| [VM and filter loops on `main`](verification.md#cold-procedures) | Compare `cold proc` with an ordinary helper call on the rare path. The hot procedure passed `no_spill` with zero spills. | VM and Filter speedups were **1.63× and 4.17×** on Ryzen 9 9950X3D, **1.47× and 4.17×** on Apple M4 Pro. |
| [Rust CSV scanner](../examples/benchmax_rust/README.md) | Replace the quote-aware delimiter scan with AVX-512 or NEON. Keep the Rust API and fallback. | **12–18×** over the pure Rust loop in release mode (`rustc -C opt-level=3 -C target-cpu=native`). Across 1, 4 and 16 MiB, 31 interleaved pairs per size gave 12.0–16.3× on Ryzen 9 9950X3D and 16.2–17.9× on M4 Pro. Zero bytes differed. |
| [UTF-8 and Base64](../pkg/README.md#utf-8-and-base64) | Use AVX-512 VBMI byte lookups on Ryzen 9 9950X3D. | At 64 B, **1.53×** upstream `simdutf` (`icelake`) for ASCII validation and **3.01×** for Base64 decode. At 1 MB the ratios fall to 0.95× and 0.89×. Medians of 15 warm samples. |
| [Blood `bgrep` on Ryzen 9 9950X3D](../benchmarks/bgrep/README.md) | Use SIMD counting, batched `io_uring` reads and private descriptor tables for parallel workers. | Fastest median on **9/9 literal workloads** over 51 interleaved runs. The parallel 10,000-file walk took **1.94 ms** vs. 2.17 ms for `kgrep 0.1.3`. The intervals against `kgrep` include a tie on the rare match and the regex control. |
| [`bgrep` on Apple M4 Pro](../benchmarks/bgrep/arm64/README.md) | Use NEON for the same job. | **2.39×** over stock `bgrep` on dense date matches, 31 interleaved runs. All eight workloads matched byte for byte. |
| [GPU search on RTX 5070 Ti](../benchmarks/bgrep/README.md#part-b--we-paid-for-the-whole-computer--do-not-evict-resident-vram-gpu-escalation) | Keep 48.01 MiB in VRAM. Require a static race proof for **all legal grids**. | **540.5 GB/s** for an absent query, 236.0 GB/s across 200 mixed queries. Including upload, cold CUDA startup and PTX JIT, the stream beat warm Ryzen AVX-512 by 2.01×. |
| [FFmpeg PNG Paeth](../benchmarks/ffmpeg_checkasm/README.md) | Replace handwritten NASM at the same vector width on Ryzen 9 9950X3D. | **2.70×** at eight bytes per pixel by median cycles over five runs. The suite passed 22/22 `checkasm` checks on each of three seeds. |

**At engine scale**, compiling and checking all **155 Mallow browser engine modules** of [brian](https://github.com/futurepaul/brian) took **about 10 seconds** on a Ryzen 9 9950X3D (32 threads). The 155 certificates cover memory safety of the engine's machine code. They make no claim about browser correctness or the security of the Blood host. [llama.mallow](https://github.com/futurepaul/llama.mallow) certifies **120 LLM kernel files** (33 CPU, 87 GPU) for memory safety given a correct launch (46/87 GPU proved race-free for every launch size; 33/33 CPU and 77/87 GPU compared with source, with ops such as tensor cores taken as given; C host, driver and PTX compiler trusted, numerical correctness outside the proof).

## What can I require from code generation?

Build [`main` from source](../README.md#build-from-source) for the [Lowering Checker](verification.md#lowering-checker) and VM primitives added after v0.2.0. `--report-proc NAME` shows what spilled and which checks survived. `pin lease` protects a chosen value. `no_spill` and `no_bounds_checks` reject regressions across the procedure. Timing still depends on the workload, especially how often a cold helper runs.

Use `table match` for arms inside one procedure, or a [closed procedure table](verification.md#closed-procedure-tables) for separate handlers. [Paired arithmetic](verification.md#paired-arithmetic) exposes overflow or carry directly. [Byte-indexed SIMD](verification.md#guarded-arenas-and-byte-offsets) keeps a word-slice ABI. Only use `guarded_u32` if the host can reserve and protect the entire index range.

## Can I prove two implementations compute the same thing?

**Yes.** Give each implementation the same specification. Prove each one meets it. The [blend kernel](../examples/lean_spec_demo/demo.mlw) adds 128, shifts, adds again and shifts once more to round a division by 255. [`CrossTarget.blend_machines`](../examples/lean_spec_demo/CrossTarget.lean) covers even byte triples outside the usual premultiplied range.

1. **Check the translation.** [Control-flow graph translation validation (CFG-TV)](../lean/MallowCert/Core/CfgTv.lean) checks each compared procedure against the compiler's intermediate representation (IR). Use `--tv-report` to see skips and `--require-tv-all` to reject them.
2. **Connect the artifact to your spec.** `mallow export-lean` embeds the artifact and evidence for [`MallowCert.Spec`](../lean/MallowCert/Spec.lean). Its soundness theorems connect successful execution to a trace of effects and returns. Prove the trace agrees with your spec under the stated acceptance, ABI and memory assumptions.

Try the [worked example](../examples/lean_spec_demo/README.md#what-the-theorem-says) from the repository root.

```sh
mallow build --deny-unsafe --require-tv-all --emit elf examples/lean_spec_demo/demo.mlw -o demo.o
mallow export-lean examples/lean_spec_demo/demo.mlw -o Impl.lean
```

Prefer to keep your reference in Rust? The [oracle proof](../examples/wasm_oracle_demo/Equiv.lean) compares native blending on x86-64 and ARM64 with a 464-byte Rust-compiled Wasm module for every triple. It also proves the x86-64 HTML classifier agrees for every byte. Rust compilation and the [V8 parity run](../examples/wasm_oracle_demo/README.md) sit outside the theorem.

## Where reference tests earn their keep

[Remove a tail mask](../README.md#try-to-break-it) and Mallow rejects the overread. Change `vpaddb` to `vpsubb` **in the source** and you get a valid subtraction kernel. The fallback tells you that you wanted addition. Make that substitution **in the object** while keeping the original IR and [CFG-TV rejects it](../compiler/src/emit/x86_cfg_tv_tests.blood), even with a fresh safety certificate.

The same distinction applies to scalar IEEE-754. [PTX tests](../compiler/src/emit/ptx_cfg_tv_tests.blood) catch an added `.ftz` modifier. Packed floating-point SIMD, approximate GPU operations (`rcp`, `rsqrt`) and Tensor Core products still need independent numeric tests. [Cinema](../pkg/cinema/src/cinema_tests.blood) compares raw float bits because one extra rounding can move a channel from 111 to 112. `mallow diff-lean` can shrink a counterexample while you develop a proof.

## How the proof systems compare

| Project | What it proves | What Mallow brings |
| --- | --- | --- |
| [CompCert](https://compcert.org/man/manual001.html) | A verified compiler preserves observable behavior for well-defined programs in its supported C semantics. | CFG-TV checks eligible x86-64, ARM64, Wasm32 and PTX procedures against IR, including supported scalar IEEE-754 operations and native integer SIMD. |
| [CakeML](https://cakeml.org/) | A proof connects ML semantics to machine code through a compiler that can bootstrap itself. | Keep the existing host and link one certified object. The proof starts at the supplied policy and, for translation validation, the IR. |
| [Vale](https://www.usenix.org/conference/usenixsecurity17/technical-sessions/presentation/bond) | Specifications and annotations support functional and side-channel proofs for optimized assembly. | Standard safety checks run automatically. Eligible x86-64, ARM64 and Wasm32 `secret` procedures get architectural checks on branches, addresses and division operands. [Wasm restrictions apply](verification.md#wasm32). |
| [Jasmin](https://jasmin-lang.readthedocs.io/en/stable/) | A verified compiler, safety and termination analysis, and EasyCrypt proofs support high-assurance cryptography. | The same build workflow handles CPU objects and four GPU formats. `export-lean` connects eligible x86-64, ARM64, Wasm32 and PTX artifacts to independent specs. |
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
