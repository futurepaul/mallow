# Mallow — What if assembly were safe?

**Instead of trying to make a giant language safe—and escaping to `unsafe` the moment you need real speed—Mallow makes assembly safe.**

Keep your app in Blood, C or Rust. Write the one loop your profiler keeps pointing at in Mallow. You pick the instructions, and Lean 4 checks the machine code before it reaches disk.

- **Checked output, not checked source.** A Lean-verified checker inside the compiler reads the exact bytes it is about to write, for CPUs, WebAssembly and GPUs. A bug in the optimizer or register allocator can't sneak in a bad memory access.
- **Zero bounds checks on proven x86-64 and ARM64 accesses.** Wasm32 uses runtime guards that Lean verifies are there.
- **Safe to hand to an agent.** Your agent proposes the next unroll factor or mask. Lean decides whether the memory accesses are safe. Your tests decide whether the answer is right. There is [a skill](skills/mallow/SKILL.md) that teaches agents the language.
- **Easy to drop in.** One 14 MB compiler, plain object files and static libraries, and C, Rust and Blood bindings. No runtime.

## 63 bytes too far

Add two 65-byte buffers with 64-byte vectors. The second load has one byte left to read, so an ordinary load runs 63 bytes past the end. A masked load doesn't.

```mlw
target x86_64(+avx512f, +avx512bw, +bmi2);

export proc add_bytes(dst: mut slice<u8>, src: slice<u8>) {
  if dst.len > src.len { return; }
  lease i: u64 = 0;
  lease a: v512;
  lease b: v512;
  while i < dst.len {
    lease rem: u64 = dst.len - i;
    if rem < 64 {
      lease km: mask;
      prefix_mask km, rem;                 // one bit per byte left
      vmovdqu8 a {km} {z}, [dst.ptr + i];
      vmovdqu8 b {km} {z}, [src.ptr + i];
      vpaddb a, a, b;
      vmovdqu8 [dst.ptr + i] {km}, a;
      break;
    }
    vmovdqu8 a, [dst.ptr + i];
    vpaddb a, a, [src.ptr + i];
    vmovdqu8 [dst.ptr + i], a;
    i += 64;
  }
  vzeroupper;
}
```

Delete `{km} {z}` from the load into `b` and rebuild. The store is still masked, so the output would look right in most tests. Mallow refuses to build it:

```text
error[E0341]: cannot prove 64-byte SIMD slice access is within bounds
 14 |       vmovdqu8 b, [src.ptr + i];
```

## Get started

[Build `mallow`](#build-from-source), put it on your `PATH`, and run these from the repository root on x86-64 Linux.

```sh
mallow check --deny-unsafe examples/find_byte.mlw                    # fast: front end only
mallow check --deny-unsafe --certify-inproc examples/find_byte.mlw   # Lean gives the same verdict as build
mallow build --deny-unsafe --emit elf examples/find_byte.mlw -o /tmp/find.o   # Lean checks these bytes
mallow verify /tmp/find.o --against examples/find_byte.mlw           # check a file you already have
mallow build --deny-unsafe --emit staticlib examples/find_byte.mlw -o /tmp/libfind.a
mallow build --deny-unsafe --emit spv skills/mallow/examples/gpu_add.mlw -o /tmp/add.spv   # or ptx, metal, wgsl

mallow bindgen --c examples/find_byte.mlw -o /tmp/find.h --c-abi-asm /tmp/abi.s
mallow bindgen --rust examples/find_byte.mlw -o /tmp/find.rs
mallow bindgen --blood examples/find_byte.mlw -o /tmp/find.blood
```

Then try this prompt with your coding agent.

> Tune this loop in Mallow. Test against the reference at lengths 0, 1, 63, 64, and 65. Keep the fastest version that passes the tests and builds with `--deny-unsafe --emit elf`.

| Start here | What you'll find |
| --- | --- |
| [Agent skill](skills/mallow/SKILL.md) | The language on one page, with six small kernels, each error and its fix |
| [`examples/`](examples/find_byte.mlw), [`examples/interop/`](examples/interop/README.md) | Kernels to read, and one called from C11, Rust and Blood |
| [`pkg/`](pkg/README.md) | Seven packages for bytes, search, audio, blur, bloom, film grading and [bit-exact 2D painting](pkg/paint/README.md) across all CPU & GPU targets, plus [`pkg/jit`](pkg/jit/README.md) for sandboxed native guests. They ship the exact bytes Lean accepted. |
| [Trust ledger](docs/verification.md) | Every claim on this page, with its theorem and its limits |
| [Principles](docs/principles.md), [porting](docs/porting.md), [status](docs/status.md), [wishlist](WISHLIST.md) | How we build it, how to add a target, what is done and what is next |
| [Colab benchmarks](benchmarks/colab/README.md) | Scripts that run the GPU kernels on a rented L4, A100 or H100 |

## Targets

| Output | `--emit` | Tried on |
| --- | --- | --- |
| x86-64 ELF64 object | `elf` | Ryzen 9 9950X3D |
| Static library, x86-64 or ARM64 | `staticlib` | Linux |
| ARM64 ELF64 object | `elf` | QEMU |
| ARM64 Mach-O object | `macho` | Apple M4 Pro |
| WebAssembly | `wasm` | Node |
| NVIDIA PTX, with INT8 Tensor Cores | `ptx` | RTX 5070 Ti |
| SPIR-V binary for Vulkan 1.4 | `spv` | RTX 5070 Ti |
| Metal and WebGPU shaders | `metal`, `wgsl` | Apple M4 Pro GPU (Metal); WGSL validated by Naga and executed via Naga→SPIR-V on Vulkan 1.4 ([`pkg/paint`](pkg/paint/README.md)) |

SPIR-V, Metal and WGSL accept [a smaller language](skills/mallow/references/targets.md#portable-gpu-subset) than PTX. The CPU back ends share one register allocator, which cut the ARM64 code for 61 test programs from 6,659 instructions to 2,249. The PTX race check on our slowest kernel went from over 550 s to 54 ms. [More numbers](docs/status.md)

## What Lean proves

**P** proved about the emitted artifact · **R** runtime guard verified by Lean · **F** front end only · **T** tested · **—** not provided

| Property | x86-64 | ARM64 | Wasm32 | PTX | SPIR-V, Metal, WGSL |
| --- | :---: | :---: | :---: | :---: | :---: |
| Output matches the checked code | P (`encodeProc_sound`) | P (`arm64_encode_eq_imp_step_eq`) | P (`wasm_encode_eq_imp_step_eq`) | P | P |
| Loads and stores in bounds | P | P | R | P | P |
| No writes to read-only memory | P | P | P | P | P |
| Terminates | P with `bounded(fuel)` (incl. non-rec calls) | P with `bounded(fuel)` (incl. non-rec calls) | P with `bounded(fuel)` (incl. non-rec calls) | P | P |
| Concurrent memory (`volatile` slices/ptrs) | P | P | P | n/a | n/a |
| Constant-time (`secret` noninterference) | P | P | — | n/a | n/a |
| No data races | — | — | — | P (global WW/RW + shared epoch) | P (global WW/RW + shared epoch) |
| Scalar control flow, bounds, calls & values match IR (CFG-TV) | P (eligible + SIMD & FP scalar) / T | P (eligible + SIMD & FP scalar) / T | P (eligible + FP scalar) / T | T | T |
| Trace refinement & Lean specs (`export-lean` / `Spec.lean`) | P (eligible via `Core/CfgTv`) / T | T | T | T | T |
| SIMD and float arithmetic results match the source | T | T | T | T | T |
| A violated `requires` traps | T | T | T | **—** | **—** |

**13 audits cover 24,608 environment theorems** (plus **242** `Spec`/`BumperCars` specification and demo theorems), with **zero `sorry`**, **zero native `bv_decide` checks anywhere in the repository** (enforced by [`lean/ratchet.txt`](lean/ratchet.txt)), and **zero axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`)**. The source has **1,721** `theorem` declarations (**1,438** plain `theorem` lines).

| Audit | Theorems | Audit | Theorems | Audit | Theorems |
| --- | ---: | --- | ---: | --- | ---: |
| [x86-64](lean/MallowCert/Audit.lean) | 9,735 | [SPIR-V](lean/MallowCert/Spirv/Audit.lean) | 1,034 | [Wasm32 CFG-TV](lean/MallowCert/Wasm/CfgTvAudit.lean) | 303 |
| [ARM64](lean/MallowCert/Arm64Audit.lean) | 5,414 | [Shared core](lean/MallowCert/Core/CoreAudit.lean) | 1,015 | [Seccomp BPF](lean/MallowCert/SeccompAudit.lean) | 286 |
| [PTX](lean/MallowCert/PtxAudit.lean) | 2,781 | [x86-64 CFG-TV](lean/MallowCert/X86/CfgTvAudit.lean) | 814 | [Metal](lean/MallowCert/Metal/Audit.lean) | 220 |
| [Wasm32](lean/MallowCert/WasmAudit.lean) | 1,742 | [Syscall & GPU guards](lean/MallowCert/GuardAudit.lean) | 730 | [WGSL](lean/MallowCert/Wgsl/Audit.lean) | 157 |
| [Language](lean/MallowCert/LangAudit.lean) | 377 | [Spec & demo](examples/lean_spec_demo/BumperCars.lean) | 242 | | |

**Eight Blood modules** are generated directly from Lean (`mw-gen-blood --check` enforces sync): x86-64, ARM64, and Wasm32 ISA/opcode tables & binary encoders, all four policy wire schemas (`MWP1`/`A6P1`/`W3P1`/`PTP1`), CFG-TV wire op tags (`X6T1`/`A6T1`/`W3T1`), scalar/layout rules, C calling conventions, and `pkg/jit`'s classic BPF seccomp policy compiler. [Each theorem by name →](docs/verification.md#the-theorems)

**What to watch for**

- **Memory safety vs. functional correctness.** All three CPU/Wasm targets (`x86-64`, `ARM64`, `Wasm32`) run a single unified IR-to-machine CFG translation validator (`Core/CfgTv.lean`, `cfgTv_simulation`) covering loops, calls, slices, spills, globals, and scalar control flow / bounds / addresses inside SIMD and scalar floating-point (`f32`/`f64`) procedures (99.1% browser x86-64 coverage). Every certified build prints `tv: compared N/M procs` (use `--tv-report`, `--require-tv <proc>`, `--require-tv-all`, or `--emit-stats` for full visibility). `mallow export-lean` / `mallow diff-lean` connect eligible x86-64 procedures directly to external Lean specs (`MallowCert.Spec`, backed by `Core/CfgTv`). Vector lane values and floating-point arithmetic remain opaque to Lean and must be tested.
- **GPU race boundaries.** All four GPU backends share [`Core/RaceFree.lean`](lean/MallowCert/Core/RaceFree.lean) proving global write-write, global read-write, and shared-memory barrier-epoch freedom for static disjointness (including bit-partitioned, 2D tiled, 1-barrier double-buffered shared memory, coherent immutable command reads, and up to 3 workgroups or any exact `--launch grid.ptl1` on PTX). Data-dependent store addresses without static separation and inter-dispatch ordering stay outside the static proof.
- **GPU launches are trusted.** The host must pass true buffer sizes, separate writable buffers, 16-byte alignment and scalars that satisfy `requires`. [`Core/GpuLaunchGuard.lean`](lean/MallowCert/Core/GpuLaunchGuard.lean) proves launch-guard state-machine trace safety against certified policy bytes.
- **`bounded(fuel)` scope.** Proves termination across non-recursive internal calls on **all three** CPU/Wasm targets: x86-64 (`bounded_module_export_terminates`), ARM64 (`arm64_bounded_export_terminates`, ELF64 & Mach-O), and Wasm32 (`wasm_bounded_export_terminates` + `wasm_bounded_calls_acyclic`).
- **Constant-time (`secret`) scope.** Proves control-flow, memory-address, and variable-latency-division noninterference on x86-64 and ARM64 (no calls or unwiped secret stack spills; ARM64 checks per-procedure `secret` masks across the object and supports indexed `ptr<T>` and `slice<T>` stores). It does not model speculative microarchitecture (Spectre).
- **A bad call traps.** A violated `requires` on a safe export hits `ud2` on x86-64, `brk #1` on ARM64 and `unreachable` on Wasm32. C, Rust and Blood bindings also have checked wrappers.
- **`--allow-unsafe` certifies only the safe part.** It works on x86-64 and ARM64, Mach-O included. Lean must still accept every safe procedure, the build lists the ones it did not check, and `mallow verify` refuses the result.
- **You still have a contract.** Pass valid memory and true lengths in elements, keep writable regions separate from every other region (unless marked `volatile`), and use a CPU with the declared features.
- **Some code is always trusted.** That includes the front end, `unsafe` code and `extern proc`s. `mallow check --assumptions` lists the ones in your file (including any `uncompared-tv:` procs).

## Run code you don't trust

- **Hermetic & bounded guests:** `--hermetic` refuses writable globals, externs, I/O and `unsafe` (`hermetic_policy_sound`). `export bounded(fuel) proc` proves termination including across non-recursive internal calls on x86-64 (`bounded_module_export_terminates`), ARM64 (`arm64_bounded_export_terminates`) and Wasm32 (`wasm_bounded_export_terminates`).
- **Concurrent shared memory (`volatile`):** Marking a parameter `volatile` proves memory safety under arbitrary concurrent external writes (`export_safe_concurrent`, `arm64_export_safe_concurrent`, `wasm_export_safe_concurrent`).
- **Zero-C, zero-`PROT_EXEC` JIT loader ([`pkg/jit`](pkg/jit/README.md)):** Pure Blood + audited Mallow syscalls (0 C files, 33/33 live Linux tests). Pre-maps read-only `RX` `INT3` (`0xCC`)-filled code slots before untrusted input, installs a **Lean-compiled classic BPF filter** (`Core/SeccompBpf.lean` → `seccomp_gen.blood`, proving `compilePolicy_allow_sound` and `compilePolicy_no_prot_exec`), and supports 3-slice SysV contracts (`CallShape.ThreeSlices`) with TOCTOU-hardened atomic `verify_and_publish`.
- **Multi-call syscall & GPU launch guards (`GuardAudit`):** [`Core/Guard.lean`](lean/MallowCert/Core/Guard.lean), [`Core/GpuLaunchGuard.lean`](lean/MallowCert/Core/GpuLaunchGuard.lean) and [`X86/Guard.lean`](lean/MallowCert/X86/Guard.lean) prove that private-`.bss` guard modules preserve phase monotonicity, Lock-before-Read, W^X across **any** arbitrary sequence of host calls over an audited 16-syscall Linux x86-64 model, and policy-bound GPU launch sequencing.

## Bit-exact across every CPU and GPU target

[`pkg/paint`](pkg/paint/README.md) implements deterministic integer premultiplied RGBA8888 2D rendering across **all 8 Mallow targets** plus pure Blood scalar. Every target produces the exact same SHA-256 on both a 256×256 UI scene (262,144 bytes) and a 2,000-command fuzz suite (26,616,000 bytes, **0 bytes different**):

| Target | Hardware | Bytes different | UI scene (median) |
| --- | --- | ---: | ---: |
| Pure Blood scalar | Ryzen 9 9950X3D | reference | 1,845 µs |
| x86-64 base / AVX2 ELF | Ryzen 9 9950X3D | **0** / **0** | 772 µs / 417 µs |
| ARM64 Mach-O | Apple M4 Pro | **0** | 678 µs |
| Wasm32 | Node / V8 | **0** | 3,073 µs |
| NVIDIA PTX (CUDA) | RTX 5070 Ti | **0** | **63 µs** |
| Khronos SPIR-V (Vulkan 1.4) | RTX 5070 Ti | **0** | 101 µs |
| Apple Metal (MSL) | Apple M4 Pro GPU | **0** | 362 µs |
| WebGPU WGSL (Naga→Vulkan 1.4) | RTX 5070 Ti | **0** | 103 µs |

## Benchmarks

Measured on a Ryzen 9 9950X3D (Zen 5). Eight kernels ran through FFmpeg's own `checkasm`, and **22/22** checks passed on each of three seeds. The table shows median cycles. The last five rows use wider vectors than FFmpeg does, and their speedups include that gain. [Method and full results](benchmarks/ffmpeg_checkasm/README.md)

| Kernel | SIMD (FFmpeg → Mallow) | FFmpeg NASM | Mallow | Speedup |
| --- | --- | ---: | ---: | ---: |
| `png.add_paeth_prediction` (bpp=8) | 128-bit SSSE3 → VEX | 15,944.4 | 5,915.9 | **2.70×** |
| `audiodsp.scalarproduct_int16` (4096) | AVX2 | 324.9 | 194.2 | **1.67×** |
| `llviddsp.add_bytes` | AVX2 | 38.6 | 31.7 | **1.22×** |
| `llviddsp.add_left_pred` (zero) | AVX2 | 129.2 | 109.6 | **1.18×** |
| `audiodsp.vector_clipf` (4096) | SSE → AVX-512 | 781.6 | 223.8 | **3.49×** |
| `audiodsp.scalarproduct_int16` (4096) | AVX2 → AVX-512 | 306.8 | 100.8 | **3.04×** |
| `audiodsp.vector_clip_int32` (4096) | SSE4 → AVX-512 | 642.2 | 214.9 | **2.99×** |
| `png.add_bytes_l2` (4096 B) | SSE2 → AVX-512 | 250.3 | 97.6 | **2.56×** |
| `llviddsp.add_bytes` | AVX2 → AVX-512 | 38.5 | 15.3 | **2.52×** |

### A whole film, end to end

Bloodshot rendering and encoding a 150-frame 1080p60 film, against its stock multithreaded AVX2 C. These are three-round medians on a busy machine. [Method and parity checks](benchmarks/bloodshot/README.md)

| Stock C | Mallow scalar | Mallow AVX2 | Mallow AVX-512 | Mallow on an RTX 5070 Ti |
| ---: | ---: | ---: | ---: | ---: |
| 4,885 ms | 4,727 ms (1.03×) | 3,924 ms (1.24×) | 3,595 ms (1.36×) | 3,159 ms (**1.55×**) |

## Build from source

Install Blood 0.0.26, Lean 4.37.0 via elan and a Linux C toolchain. Read [`AGENTS.md`](AGENTS.md) before changing the compiler. The build writes `target/mallow`. The full suite also needs Clang, GNU binutils, Node, QEMU and an NVIDIA GPU. If Clang 23.1.5 warns about loop vectorization, select Clang 22.1.4 with `BLOOD_CC`.

```sh
./scripts/build.sh
./target/mallow doc-test README.md
(cd compiler && export BLOOD_JOBS=2 && blood check && blood lint && BLOOD_NO_VERDICT_CACHE=1 blood test)
```
