# Mallow — Provably safe assembly

**Keep your app. Give your agent one hot loop.**

You pick the instructions. We check that the machine code is safe (and Lean 4 checks our work). Your tests check the answers. The stopwatch decides what stays.

**Every time we prove another construct safe, you get to do something a little more unreasonable.**

## Install

Give your agent a workload you can time and this prompt.

> Read [`skills/mallow/SKILL.md`](skills/mallow/SKILL.md) and [`skills/benchmax/SKILL.md`](skills/benchmax/SKILL.md) in [https://github.com/futurepaul/mallow](https://github.com/futurepaul/mallow). Profile my app. Benchmax one hot loop in Mallow. Keep the fallback. Require `--deny-unsafe`, identical output and a faster app.

Put the [**prebuilt v0.1.0 binary from GitHub Releases**](https://github.com/futurepaul/mallow/releases/tag/v0.1.0) on `PATH`. The compiled checker runs inside `mallow`—you never write or install Lean, and no Homebrew or source build is needed.

- **Linux x86-64** needs glibc ≥ 2.36 and `libgmp.so.10`.
- The **macOS 15+ ARM64** (Apple Silicon) archive includes [replaceable GMP](THIRD_PARTY.md#gnu-gmp-in-prebuilt-releases).

From a clone, [`bash scripts/install.sh`](scripts/install.sh) checks the archive’s SHA-256 and installs the binary and both skills under `~/.local`.

[Get started](#get-started) · [FAQ](docs/faq.md) · [Comparison](docs/comparison.md) · [Try to break it](#try-to-break-it)

## Keep your program

Mallow is structured assembly. Write the loop in a `.mlw` file and link the object into your Blood, C or Rust program. In the [Blood example](examples/interop/blood/src/main.blood), [build the kernel and binding](examples/interop/blood/build.sh) and change one line to pick the implementation.

```diff
-    provide { std.sys.Host, ByteKernels.Scalar } {
+    provide { std.sys.Host, ByteKernels.Native } {
         // … same buffers …
         ByteKernels.add_bytes(mut dst, a, b)
```

Keep [`ByteKernels.Scalar`](examples/interop/blood/src/service.blood) around. It's pure Blood, so it doubles as the reference. The [interop tests](examples/interop/blood/src/interop_tests.blood) run both implementations at 11 lengths, including 63, 64 and 65.

## Try to break it

**The 60-second challenge.** Save this as `add_bytes.mlw` in a fresh directory. It adds `src` into `dst` in place. You can build and verify the x86-64 object on either host without executing AVX-512.

```rust mlw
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

**Break it.** Take the mask off the tail load from `src`. Leave the store alone.

```sh
sed 's/vmovdqu8 b {km} {z}/vmovdqu8 b/' add_bytes.mlw > broken.mlw
mallow build --deny-unsafe --emit elf broken.mlw -o broken.o
```

```text
error[E0341]: cannot prove 64-byte SIMD slice access is within bounds
 14 |       vmovdqu8 b, [src.ptr + i];
```

Give it two 65-byte buffers. The first 64 bytes go fine. The last load reads one byte you own and **63 you don't**. A masked store could hide that from your output tests. Mallow's front end stops the build before Lean even sees it. **No `broken.o`.**

**Fix it and prove it.** Build the original with the mask back in place. Lean checks the bytes before Mallow writes them. `verify` reads them back from disk and checks them against the policy derived from the source.

```sh
mallow build --deny-unsafe --emit elf add_bytes.mlw -o add_bytes.o
mallow verify add_bytes.o --against add_bytes.mlw
```

Now change both `vpaddb` instructions to `vpsubb`. Lean accepts it. Give it `dst = [2]` and `src = [1]` and you get 1 instead of 3. That’s why you kept the reference.

## What the last proof unlocked

**One fewer barrier per round.** In this [tiled 1D upwind PDE solver](benchmarks/ptx_pingpong/README.md), 64 threads write a tile to shared memory, wait, then read their neighbors’ values. The second barrier keeps a fast writer from starting the next round while a slow reader is still busy.

| Shared memory | Barriers per round | Lean’s verdict |
| --- | ---: | --- |
| Reuse the same tile | 2 | Passes |
| Reuse it without the second barrier | 1 | Refused with `E0701` (write race). No PTX. |
| Alternate `even` and `odd` tiles | 1 | Passes |

The next round writes to the other tile. By the time anyone can reuse the first, everyone has crossed the next barrier. Both safe kernels pass `--require-ptx-race-static` for `non-wrapping grids (grid <= 67108864)`.

**4.803 → 3.500 ms** for 256 rounds on an RTX 5070 Ti. The alternating kernel unrolls two rounds and rotates through 16 slots per half. It won **31/31** randomized pairs in each of two sessions. The ratios of medians were **1.3725×** and **1.3723×** (95% paired bootstrap CIs [1.3723, 1.3726] and [1.3722, 1.3726]).

**0 bytes different** across all 64 MiB (67,108,864 bytes). We compared the GPU kernels with each other and each with the scalar CPU reference.

## Same answers? How fast?

### Keep the Rust

[This RFC 4180 CSV structural scanner](examples/benchmax_rust/README.md) marks commas and newlines outside quotes. One `unsafe extern "C"` declaration, one call site. Set `MALLOW_BENCHMAX=0` for pure Rust. Take the mask off the AVX-512 tail load and the overread test gets `E0341`. No object.

The scanner beat pure Rust (`cargo run --release`, `rustc -C target-cpu=native`) by **12.0×–16.3×** on a Ryzen 9 9950X3D and **16.2×–17.9×** on an Apple M4 Pro. We ran 31 interleaved pairs per buffer size (1, 4 and 16 MiB). **0 bytes different**.

### We kept your `bgrep`

Same Blood `apps/bgrep`, same CLI. We [swapped the literal-counting loop](benchmarks/bgrep/bgrep_mallow.patch). Set `MALLOW_BGREP=0` to get the original back.

**[Ryzen 9 9950X3D](benchmarks/bgrep/README.md).** On three compute-bound scans, **1.22×–1.27×** over `kgrep 0.1.3` with its faster native `+crt-static` build. Medians in milliseconds over 51 randomized, interleaved runs with `BGREP_NO_CACHE=1`.

| Workload | Stock | Mallow | `kgrep` | `rg 16.0.0` | vs. `kgrep` (95% CI) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `ERROR` | 3.20 | **2.64** | 3.34 | 4.26 | 1.27× [0.96, 1.47] |
| `INFO` | 4.27 | **3.61** | 4.40 | 12.75 | 1.22× [1.16, 1.29] |
| `2026-12-10` | 3.50 | **2.89** | 3.65 | 13.90 | 1.26× [1.08, 1.51] |
| Absent | **2.02** | 2.08 | 2.09 | 2.87 | 1.00× [0.99, 1.04] |
| 10,000 files, multithreaded | 5.92 | 6.00 | **2.35** | 8.42 | 0.39× [0.38, 0.41] |

The `ERROR` interval includes a tie. `kgrep` wins multithreaded small-file walks. Its Rust walker uses Linux `close_range` to give each worker a private file descriptor table. We kept the Blood walker too.

**0 bytes different** on 10 workloads and 60 edge cases. Exit statuses matched. We sorted directory output. On x86-64, [CFG-TV](#what-to-watch-for) compared 14/14 procedures, Mallow elided 360/360 bounds checks and 239,622 `PROT_NONE` guard-page tests found no mismatches or overreads.

**[Apple M4 Pro, NEON](benchmarks/bgrep/arm64/README.md).** Over 31 interleaved runs, **2.39×** on dense `2026-12-10`, **1.76×** on common `INFO` and **1.08×** on `ERROR` versus stock `bgrep`. Up to **3.23×** versus `rg 14.1.1`. Linux and macOS produced bit-identical Mach-O objects with the same SHA-256. 39,112 guard-page calls, no overreads. **0 bytes different** on all eight workloads.

### We paid for the whole computer

[`bgrep --gpu-resident`](benchmarks/bgrep/README.md#all-legal-grids) uploads `log50m.txt` once and keeps all 48.01 MiB in RTX 5070 Ti VRAM. [`bgrep_ptx.mlw`](benchmarks/bgrep/bgrep_ptx.mlw) now passes `--require-ptx-race-static` with `ptx-race: all legal grids`.

An absent search took **0.096 ms** (525.0 GB/s). The stream of 200 interleaved queries took **41.19 ms** (244.5 GB/s). We timed warm Ryzen AVX-512 in the same process. **0 bytes different** on 200/200 queries and 108 edge cases.

| What you pay for | Speedup over 200 queries | Crossover |
| --- | ---: | ---: |
| Already resident | **14.14×** | 1 query |
| Add the 3.75 ms upload | **12.96×** | 3 queries |
| Also add 123.69 ms for cold CUDA init and PTX JIT | **3.45×** | 58 queries |

### Bloodshot

[We rendered *Copper Relay*](benchmarks/bloodshot/README.md) on a Ryzen 9 9950X3D and RTX 5070 Ti. We timed the whole process, including 150 frames at 1080p60, 8× shutter sampling, H.264/AAC encoding and muxing.

**Same MP4, down to the SHA-256.** `patched_off` (`MALLOW_BLOODSHOT=0`), `mallow_avx2` and `mallow_avx512` all matched `stock_unmodified` byte for byte. Decoded YUV PSNR was ∞ dB and SSIM was 1.000000. Maximum 48 kHz PCM sample delta was `0.00e+00` across every tier.

**The GPU changed the picture.** `mallow_gpu` differed by up to 1/255 in the six RGB stills. Decoded SSIM was 0.999998. The scalar `mallow_base` also differed (SSIM 0.998094).

| Tier | 9 rounds, median | vs. stock (95% paired bootstrap CI) | Earlier 3 rounds, median | vs. stock |
| --- | ---: | ---: | ---: | ---: |
| `stock_unmodified` | 19,160.2 ms | 1.00× | 4,885 ms | 1.00× |
| `patched_off` | 17,135.8 ms | 1.12× (0.71–1.25×) | 4,710 ms | 1.04× |
| `mallow_base` | 21,917.6 ms | 0.87× (0.60–1.10×) | 4,727 ms | 1.03× |
| `mallow_avx2` | 16,764.6 ms | 1.14× (0.81–1.51×) | 3,924 ms | 1.24× |
| `mallow_avx512` | 16,694.6 ms | 1.15× (0.86–1.39×) | 3,595 ms | **1.36×** |
| `mallow_gpu` | 7,671.0 ms | **2.50×** (1.58–2.83×) | 3,159 ms | **1.55×** |

Both sessions interleaved the same binaries. The shared host was busier during the nine randomized rounds (load average 79.8 → 64.3, versus roughly 47–54 earlier). Every CPU interval in the nine-round run includes a tie. Compare within each session.

### Paint and FFmpeg

- **[Paint](pkg/paint/README.md#bit-exact-verification)** drew the same 256×256 window on eight targets. We also compared each target with pure Blood after every one of 2,000 random commands. Across 26,616,000 fuzzed bytes, **0 bytes different**.
- **[FFmpeg](benchmarks/ffmpeg_checkasm/README.md)** passed **22/22** `checkasm` checks on each of three seeds. Against handwritten NASM at the same vector width on a Ryzen 9 9950X3D, median cycles gave **2.70×** for PNG Paeth (8 bytes per pixel, five runs) and **1.67×** for audio `scalarproduct_int16` (4,096 samples, three runs).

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
| [FAQ](docs/faq.md) | What Lean proves, what you still have to test and how to start with an agent |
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

The 13 audits cover **24,676 environment theorems**. Another **242** in `Spec` and `BumperCars` bring the total to **24,918**, including helpers Lean generates. The audits allow only `[propext, Classical.choice, Quot.sound]`. The checks found **0 `sorry`** and **0 `bv_decide`**. The [build ratchet](lean/ratchet.txt) enforces the tactic count.

| Audit | Theorems | Audit | Theorems | Audit | Theorems |
| --- | ---: | --- | ---: | --- | ---: |
| [x86-64](lean/MallowCert/Audit.lean) | 9,735 | [SPIR-V](lean/MallowCert/Spirv/Audit.lean) | 1,034 | [Wasm32 CFG-TV](lean/MallowCert/Wasm/CfgTvAudit.lean) | 303 |
| [ARM64](lean/MallowCert/Arm64Audit.lean) | 5,429 | [Shared core](lean/MallowCert/Core/CoreAudit.lean) | 1,015 | [Seccomp BPF](lean/MallowCert/SeccompAudit.lean) | 286 |
| [PTX](lean/MallowCert/PtxAudit.lean) | 2,834 | [x86-64 CFG-TV](lean/MallowCert/X86/CfgTvAudit.lean) | 814 | [Metal](lean/MallowCert/Metal/Audit.lean) | 220 |
| [Wasm32](lean/MallowCert/WasmAudit.lean) | 1,742 | [Syscall & GPU guards](lean/MallowCert/GuardAudit.lean) | 730 | [WGSL](lean/MallowCert/Wgsl/Audit.lean) | 157 |
| [Language](lean/MallowCert/LangAudit.lean) | 377 | [Spec & demo](examples/lean_spec_demo/BumperCars.lean) | 242 | | |

Run `(cd lean && lake build)` to reproduce the audit counts. Eight Blood modules come from Lean, including instruction encoders, policy formats, scalar and layout rules, calling conventions and the seccomp filter compiler. Run `(cd lean && lake exe mw-gen-blood --check)` to check that they match.

### What to watch for

- **Callers own the memory contract.** Pass live buffers, true lengths in elements and a CPU with the declared features. Keep writable regions separate from other arguments. [`volatile`](tests/CONCURRENCY.md) allows concurrent external writes while preserving memory safety.
- **Read the comparison count.** On x86-64, ARM64 and Wasm32, [control-flow graph translation validation (CFG-TV)](lean/MallowCert/Core/CfgTv.lean) compares eligible procedures against the compiler's IR. Even `tv: compared 1/1 procs` leaves SIMD lane values and floating-point arithmetic to your tests. Use `--require-tv <proc>` for a particular procedure. On x86-64, `mallow export-lean` and `mallow diff-lean` help connect eligible code to [Lean specs](lean/MallowCert/Spec.lean).
- **Read `ptx-race:` before launch.** Certified PTX reports [what Lean proved](lean/MallowCert/Ptx/Sound.lean). A bounded proof covers up to three workgroups. With `per-goal witness only`, different checks can have different witnesses. Neither guarantees an arbitrary grid. Use `--require-ptx-race-static` on `check` or `build` to reject both. It accepts only proofs covering all legal grids or all non-wrapping grids. For a concrete launch, run `mallow verify k.ptx --against k.mlw --launch grid.ptl1` with [your grid, buffers and scalars](skills/mallow/references/targets.md#check-one-exact-launch). Check the report for coherent-read requirements and excluded atomics.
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

Use Blood 0.0.26–0.0.30, Lean 4.37.0 via elan and a C toolchain on Linux or the Xcode command line tools on Apple Silicon. The build writes `target/mallow`. Read [`AGENTS.md`](AGENTS.md) before changing the compiler.

```sh
./scripts/build.sh
export PATH="$PWD/target:$PATH"
mallow doc-test README.md
(cd compiler && export BLOOD_JOBS=2 && blood check && blood lint && BLOOD_NO_VERDICT_CACHE=1 blood test)
```

The full suite also uses Clang, GNU binutils, Node, QEMU, `spirv-val`, Naga, an NVIDIA GPU and an Apple Silicon Mac for Mach-O and Metal. If Clang 23.1.5 warns about loop vectorization, use `BLOOD_CC` to select Clang 22.1.4 or 23.1.8.

To build a redistributable archive, run [`./scripts/build_release.sh`](scripts/build_release.sh) on Linux x86-64 or Apple Silicon macOS. It writes the host’s archive and `SHA256SUMS` to `dist/`. Linux builds need the system GMP development package. See [third-party notices](THIRD_PARTY.md#binary-distribution-checklist).

## Credits

- [Blood](https://github.com/anomalyco/blood) is the language we use to write the compiler and host programs. [Lean 4](https://github.com/leanprover/lean4) supplies the proof kernel.
- CompCert, CakeML, Vale, Jasmin and VeriWasm inspired our approach to verified systems and assembly.
- FFmpeg supplies the `checkasm` benchmark harness. Bloodshot supplies the 1080p60 render benchmark.
- We build and test with Clang/LLVM, GNU binutils, Node/V8, QEMU, Naga, Vulkan and the CUDA driver.
- See [THIRD_PARTY.md](THIRD_PARTY.md) for third-party notices and binary redistribution requirements.

## Your turn

[Give your agent one hot loop](#install). Keep the fallback. Make it beat the clock.
