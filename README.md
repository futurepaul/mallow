# Mallow — Provably safe assembly

**Keep your app. Give your agent one hot loop.**

You pick the instructions. Lean 4 checks the machine code. Your tests check the answers. The stopwatch decides what stays.

**Every time we prove another construct safe, you get to do something a little more unreasonable.**

## Keep your program

Mallow is structured assembly. Write the loop in a `.mlw` file and link the object into your Blood, C or Rust program. In the [Blood example](examples/interop/blood/src/main.blood), [build the kernel and binding](examples/interop/blood/build.sh) and change one line to pick the implementation.

```diff
-    provide { std.sys.Host, ByteKernels.Scalar } {
+    provide { std.sys.Host, ByteKernels.Native } {
         // … same buffers …
         ByteKernels.add_bytes(mut dst, a, b)
```

In a project you can already time, give your agent [skills/benchmax/SKILL.md](skills/benchmax/SKILL.md) and this prompt.

```text
Profile my app. Benchmax one hot loop in Mallow. Keep the fallback. Require --deny-unsafe, identical output and a faster app.
```

Keep [`ByteKernels.Scalar`](examples/interop/blood/src/service.blood) around. It's pure Blood, so it doubles as the reference. The [interop tests](examples/interop/blood/src/interop_tests.blood) run both implementations at 11 lengths, including 63, 64 and 65.

## Try to break it

Now try an in-place AVX-512 version that adds `src` into `dst`. Take the mask off one load.

```diff
-      vmovdqu8 b {km} {z}, [src.ptr + i];
+      vmovdqu8 b, [src.ptr + i];
```

Give it two 65-byte buffers. The first 64 bytes go fine. The last load reads one byte you own and **63 you don't**. The store is still masked, so most output tests would pass if the extra memory happened to be readable.

Mallow's front end stops the build before Lean even sees it. The rejected build writes no object. Use a fresh directory so an old one can't fool you.

```text
error[E0341]: cannot prove 64-byte SIMD slice access is within bounds
 14 |       vmovdqu8 b, [src.ptr + i];
```

Put the mask back. Save this version as `add_bytes.mlw`.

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

[Build Mallow](#build-from-source) and put it on your `PATH`. The build checks the bytes before writing them. `verify` reads the object back from disk and has Lean check those bytes against the policy derived from the source.

```sh
mallow build --deny-unsafe --emit elf add_bytes.mlw -o add_bytes.o
mallow verify add_bytes.o --against add_bytes.mlw
```

Now change both `vpaddb` instructions to `vpsubb`. Lean accepts it. Give it `dst = [2]` and `src = [1]` and you get 1 instead of 3. That’s why you kept the reference.

## What the last proof unlocked

**One fewer barrier per iteration.** In this [PTX test](compiler/src/emit/ptx_cert_tests.blood#L2094-L2131), 256 threads write four words each to shared memory, wait at a barrier, then read another thread's words. A second barrier keeps a fast writer from starting the next iteration while a slow reader is still busy.

| Shared memory | Barriers per iteration | Lean's verdict |
| --- | ---: | --- |
| Reuse the same half | 2 | Passes |
| Reuse the same half | 1 | Refused with `E0701` (write race) |
| Alternate halves with `(i & 1) << 10` | 1 | Passes |

The low bit of `i` flips the offset between 0 and 1,024 words. Before any thread can write to the first half again, every thread has to reach the barrier in the second half. By then the old reads are done.

Now an agent can try double buffering. It costs shared memory and saves a barrier. Only a benchmark gets to call it faster.

## Same answers? How fast?

### What passed the safety check

Lean checked the [eight FFmpeg kernels](benchmarks/ffmpeg_checkasm/README.md) in three ELF objects. All 137 bounds checks were elided. No `unsafe` procedures.

### What matched the reference

- **[Paint](pkg/paint/README.md)** drew the same 256×256 window on eight targets. We also compared each target with pure Blood after every one of 2,000 random commands. Across 26,616,000 fuzzed bytes, **0 bytes different**.
- **[FFmpeg](benchmarks/ffmpeg_checkasm/README.md)** ran its own `checkasm` suite. **22/22 checks passed** on each of three seeds.
- **[Bloodshot](benchmarks/bloodshot/README.md)** rendered *Copper Relay*. The AVX-512 MP4 matched stock after decoding all 150 frames and the audio (YUV PSNR ∞ dB, SSIM 1.000000, maximum PCM delta `0.00e+00`). All six raw stills matched too. **The GPU version differed** by up to 1/255 in those RGB stills. Decoded SSIM was 0.999998.

### What the stopwatch said

**Paint.** We timed the 42 commands that draw the window, from the first call until the CPU saw a finished frame. GPU times exclude framebuffer transfers. The [paint report](pkg/paint/README.md#bit-exact-verification) includes a separate run of the same workload.

| Target | Hardware | Bytes different | UI scene (median) |
| --- | --- | ---: | ---: |
| Pure Blood scalar | Ryzen 9 9950X3D | reference | 1,845 µs |
| x86-64 base / AVX2 ELF | Ryzen 9 9950X3D | **0** / **0** | 772 µs / **417 µs** |
| ARM64 Mach-O | Apple M4 Pro | **0** | 678 µs |
| Wasm32 | Node / V8 | **0** | 3,073 µs |
| NVIDIA PTX (CUDA) | RTX 5070 Ti | **0** | **63 µs** |
| Khronos SPIR-V (Vulkan 1.4) | RTX 5070 Ti | **0** | 101 µs |
| Apple Metal (MSL) | Apple M4 Pro GPU | **0** | 362 µs |
| WebGPU WGSL (Naga→Vulkan 1.4) | RTX 5070 Ti | **0** | 103 µs |

**FFmpeg.** Two kernels against handwritten NASM at the same vector width on a Ryzen 9 9950X3D. These are median cycles from [`checkasm --bench`](benchmarks/ffmpeg_checkasm/README.md), with five runs for PNG and three for audio.

| Kernel | FFmpeg NASM | Mallow | Speedup |
| --- | ---: | ---: | ---: |
| PNG Paeth, 8 bytes per pixel, 128-bit | 15,944.4 | 5,915.9 | **2.70×** |
| Audio `scalarproduct_int16`, 4,096 samples, AVX2 | 324.9 | 194.2 | **1.67×** |

**Bloodshot.** We timed [*Copper Relay*](benchmarks/bloodshot/README.md) end to end, including rendering 150 frames at 1080p60 with 8× shutter sampling, encoding H.264 and AAC, and muxing the MP4. These are medians of three interleaved rounds on a busy Ryzen 9 9950X3D with an RTX 5070 Ti.

| Post-processing | End-to-end MP4 | vs. unmodified |
| --- | ---: | ---: |
| Stock, unmodified | 4,885 ms | 1.00× |
| Patched, Mallow disabled | 4,710 ms | 1.04× |
| Mallow scalar | 4,727 ms | 1.03× |
| Mallow AVX2 | 3,924 ms | 1.24× |
| Mallow AVX-512 | 3,595 ms | **1.36×** |
| Mallow PTX on RTX 5070 Ti | 3,159 ms | **1.55×** |

### We paid for the whole computer

[`pkg/search`](pkg/search/README.md) has a pure Blood fallback, baseline x86-64 and ARM64, AVX2, AVX-512 and PTX. On 67.64 MiB of source, Ryzen 9 9950X3D AVX-512 hit **69.8 GB/s** for an absent byte (`memchr`) and **63.4 GB/s** for an absent 21-byte literal.

Copy the input to an RTX 5070 Ti for each query and the GPU loses at 19.5–20.3 GB/s. With the input already in VRAM, byte and literal scans reach **660–697 GB/s**. These kernel medians predate `mallow pack` (21 CPU and resident runs, 15 with upload). They haven't been rerun with the packaged dispatcher.

## Get started

Run these from the repository root on x86-64 Linux. Plain `check` runs the front end. Add `--certify-inproc` to run Lean without writing an object.

```sh
mallow check --deny-unsafe examples/find_byte.mlw
mallow check --deny-unsafe --certify-inproc examples/find_byte.mlw
```

Build the object and C interface together. `--tv-report` lists which procedures Lean compared with the compiler's intermediate representation. `--require-tv-all` makes a skipped comparison fail the build.

```sh
mallow build --deny-unsafe --emit elf --tv-report --assumptions --c-header find.h \
  --c-abi-asm abi.s --require-tv-all examples/find_byte.mlw -o find.o
mallow verify find.o --against examples/find_byte.mlw
```

For a static library, other bindings or a GPU kernel, try these independently.

```sh
mallow build --deny-unsafe --emit staticlib examples/find_byte.mlw -o libfind.a
mallow bindgen --rust examples/find_byte.mlw -o find.rs
mallow bindgen --blood examples/find_byte.mlw -o find.blood
mallow build --deny-unsafe --emit spv skills/mallow/examples/gpu_add.mlw -o add.spv
```

| Start here | What you'll find |
| --- | --- |
| [Agent skill](skills/mallow/SKILL.md) | The language on one page, with six small kernels, each error and its fix |
| [`examples/`](examples/find_byte.mlw), [`examples/interop/`](examples/interop/README.md) | Kernels to read, and one called from C11, Rust and Blood |
| [`pkg/`](pkg/README.md) | Seven packages for bytes, search, audio, blur, bloom, film grading and [bit-exact 2D painting](pkg/paint/README.md) across all CPU & GPU targets, plus [`pkg/jit`](pkg/jit/README.md) for sandboxed native guests. They ship the exact bytes Lean accepted. |
| [Trust ledger](docs/verification.md) | Proofs, tests and trust boundaries by target |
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
| Metal and WebGPU shaders | `metal`, `wgsl` | Apple M4 Pro GPU (Metal). WGSL validated by Naga and executed via Naga→SPIR-V on Vulkan 1.4 ([`pkg/paint`](pkg/paint/README.md)) |

SPIR-V, Metal and WGSL accept [a smaller language](skills/mallow/references/targets.md#portable-gpu-subset) than PTX. The GPU check covers PTX, Metal and WGSL text or SPIR-V bytes. You trust the downstream compiler and driver. On CPUs, use an object for certification. `--emit asm` gives an uncertified listing, and `--emit gas` leaves the assembly printer and assembler in the trust boundary.

## What Lean proves

**P** means proved about the emitted artifact under its [caller contract](docs/verification.md). **R** means Lean verifies a runtime guard. **T** means tested. **—** means no guarantee.

| Property | x86-64 | ARM64 | Wasm32 | PTX | SPIR-V, Metal, WGSL |
| --- | :---: | :---: | :---: | :---: | :---: |
| Output matches the checked code | P | P | P | P | P |
| Loads and stores in bounds | P | P | R | P | P |
| No writes to read-only memory | P | P | P | P | P |
| Terminates | P with `bounded(fuel)` | P with `bounded(fuel)` | P with `bounded(fuel)` | P | P |
| Safe under concurrent writes (`volatile`) | P | P | P | — | — |
| Constant-time (`secret`) | P | P | — | — | — |
| Workgroup barriers match | — | — | — | P | P |
| No global or shared-memory races | — | — | — | P within launch limits below | P for static layouts |
| Scalar control flow, bounds, calls and values match IR | P for compared procedures | P for compared procedures | P for compared procedures | T | T |
| Trace refinement with `export-lean` | P for eligible procedures | T | T | T | T |
| SIMD and floating-point arithmetic results | T | T | T | T | T |
| A violated `requires` traps | T | T | T | — | — |

### Proof audits

The 13 audits cover **24,623 environment theorems**. Another **242** in `Spec` and `BumperCars` bring the total to **24,865**, including helpers Lean generates. The audits allow only `[propext, Classical.choice, Quot.sound]`. The checks found **0 `sorry`** and **0 `bv_decide`**. The [build ratchet](lean/ratchet.txt) enforces the tactic count.

| Audit | Theorems | Audit | Theorems | Audit | Theorems |
| --- | ---: | --- | ---: | --- | ---: |
| [x86-64](lean/MallowCert/Audit.lean) | 9,735 | [SPIR-V](lean/MallowCert/Spirv/Audit.lean) | 1,034 | [Wasm32 CFG-TV](lean/MallowCert/Wasm/CfgTvAudit.lean) | 303 |
| [ARM64](lean/MallowCert/Arm64Audit.lean) | 5,429 | [Shared core](lean/MallowCert/Core/CoreAudit.lean) | 1,015 | [Seccomp BPF](lean/MallowCert/SeccompAudit.lean) | 286 |
| [PTX](lean/MallowCert/PtxAudit.lean) | 2,781 | [x86-64 CFG-TV](lean/MallowCert/X86/CfgTvAudit.lean) | 814 | [Metal](lean/MallowCert/Metal/Audit.lean) | 220 |
| [Wasm32](lean/MallowCert/WasmAudit.lean) | 1,742 | [Syscall & GPU guards](lean/MallowCert/GuardAudit.lean) | 730 | [WGSL](lean/MallowCert/Wgsl/Audit.lean) | 157 |
| [Language](lean/MallowCert/LangAudit.lean) | 377 | [Spec & demo](examples/lean_spec_demo/BumperCars.lean) | 242 | | |

Eight Blood modules come from Lean, including instruction encoders, policy formats, scalar and layout rules, calling conventions and the seccomp filter compiler. Run `(cd lean && lake exe mw-gen-blood --check)` to check that they match. See the [theorem index](docs/verification.md#the-theorems).

### What to watch for

- **Callers own the memory contract.** Pass live buffers, true lengths in elements and a CPU with the declared features. Keep writable regions separate from other arguments. [`volatile`](tests/CONCURRENCY.md) allows concurrent external writes while preserving memory safety.
- **Read the comparison count.** On x86-64, ARM64 and Wasm32, [control-flow graph translation validation (CFG-TV)](lean/MallowCert/Core/CfgTv.lean) compares eligible procedures against the compiler's IR. Even `tv: compared 1/1 procs` leaves SIMD lane values and floating-point arithmetic to your tests. Use `--require-tv <proc>` for a particular procedure. On x86-64, `mallow export-lean` and `mallow diff-lean` help connect eligible code to [Lean specs](lean/MallowCert/Spec.lean).
- **Check the actual PTX grid.** Default certification checks global and shared memory bounds and matching barriers. The [bounded global write-race check](lean/MallowCert/Ptx/Sound.lean#L634-L649) covers up to three workgroups. Some kernels pass because a safe launch exists. To check your concrete launch, run `mallow verify k.ptx --against k.mlw --launch grid.ptl1` with [your grid, buffers and scalars](skills/mallow/references/targets.md#check-one-exact-launch).
- **GPU hosts still have work to do.** Supply disjoint writable buffers, true lengths, 16-byte alignment and compliant scalar arguments. Order separate dispatches. The [race proof](lean/MallowCert/Core/RaceFree.lean) covers statically separated global reads and writes and shared accesses separated by barriers. Memory-loaded indices without static separation fall outside it.
- **Preconditions differ by target.** A violated `requires` on a safe CPU or Wasm export traps (`ud2`, `brk #1` or `unreachable`). GPU callers must enforce it.
- **Constant-time has a scope.** For eligible `secret` procedures, Lean checks control flow, memory addresses and variable-latency division on x86-64 and ARM64. Speculative execution is outside the model.
- **Review what you trust.** The front end, foreign procedures and `unsafe` code remain trusted. `mallow check --certify-inproc --assumptions` lists declared trust boundaries and skipped comparisons. On x86-64 and ARM64, `--allow-unsafe` certifies only the safe procedures and lists the rest. `mallow verify` refuses mixed objects.

## Run code you don't trust

- **Limit effects.** On x86-64, `--hermetic` rejects writable globals, externs, I/O and `unsafe`. It puts no limit on running time.
- **Limit execution.** An `export bounded(fuel) proc` charges one unit per loop iteration and returns zero when fuel runs out. Lean proves termination across non-recursive internal calls on x86-64, ARM64 and Wasm32.
- **Isolate the process.** On x86-64 Linux, [`pkg/jit`](pkg/jit/README.md) maps trap-filled executable slots before receiving untrusted input. A [seccomp filter](lean/MallowCert/Core/SeccompBpf.lean) then blocks new `PROT_EXEC` mappings. A separate broker checks, writes and seals each guest with `verify_and_publish`.
- **Guard sequences of calls.** The [syscall](lean/MallowCert/Core/Guard.lean), [x86-64](lean/MallowCert/X86/Guard.lean) and [GPU launch](lean/MallowCert/Core/GpuLaunchGuard.lean) proofs cover ordering across repeated calls, including lock-before-read, write/execute separation and launches tied to a certified policy.

## Build from source

Use Blood 0.0.26–0.0.30, Lean 4.37.0 via elan and a Linux C toolchain. The build writes `target/mallow`. Read [`AGENTS.md`](AGENTS.md) before changing the compiler.

```sh
./scripts/build.sh
export PATH="$PWD/target:$PATH"
mallow doc-test README.md
(cd compiler && export BLOOD_JOBS=2 && blood check && blood lint && BLOOD_NO_VERDICT_CACHE=1 blood test)
```

The full suite also uses Clang, GNU binutils, Node, QEMU, `spirv-val`, Naga, an NVIDIA GPU and an Apple Silicon Mac for Mach-O and Metal. If Clang 23.1.5 warns about loop vectorization, select Clang 22.1.4 with `BLOOD_CC`.

## Credits

- [Blood](https://github.com/anomalyco/blood) is the language we use to write the compiler and host programs. [Lean 4](https://github.com/leanprover/lean4) supplies the proof kernel.
- CompCert, CakeML, Vale, Jasmin and VeriWasm inspired our approach to verified systems and assembly.
- FFmpeg supplies the `checkasm` benchmark harness. Bloodshot supplies the 1080p60 render benchmark.
- We build and test with Clang/LLVM, GNU binutils, Node/V8, QEMU, Naga, Vulkan and the CUDA driver.
- See [THIRD_PARTY.md](THIRD_PARTY.md) for third-party notices and binary redistribution requirements.

## Your turn

Give your agent [the Mallow language skill](skills/mallow/SKILL.md), [skills/benchmax/SKILL.md](skills/benchmax/SKILL.md) and a workload you care about.

```text
Profile my app. Benchmax one hot loop in Mallow. Keep the fallback. Require --deny-unsafe, identical output and a faster app.
```
