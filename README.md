# Mallow — Provably safe assembly

**Keep your app. Give your agent one hot loop.**

You pick the instructions. Lean 4 checks the machine code. Your tests check the answers. The stopwatch decides what stays.

**Every time we prove another construct safe, you get to do something a little more unreasonable.**

## Install

The [installer](scripts/install.sh) downloads the prebuilt **v0.1.0** binary. Lean 4’s compiled proof checker runs inside `mallow`. No Lean install, no Homebrew, no source build.

```sh
curl -fsSL https://raw.githubusercontent.com/futurepaul/mallow/main/scripts/install.sh | bash
```

- **Linux x86-64** needs glibc ≥ 2.36 and the system `libgmp.so.10`.
- The **Apple Silicon** build for **macOS 15+** comes with [replaceable GMP](THIRD_PARTY.md#gnu-gmp-in-prebuilt-releases).

<details>
<summary>Inspect the installer first</summary>

```sh
installer=$(mktemp) &&
  curl -fsSL https://raw.githubusercontent.com/futurepaul/mallow/main/scripts/install.sh -o "$installer" &&
  less "$installer"
```

If you’re happy with it, run `bash "$installer"` in the same shell.

</details>

The installer checks the archive’s SHA-256, puts `mallow` in `~/.local/bin/` and installs both agent skills under `~/.local/share/mallow/skills/`.

```sh
export PATH="$HOME/.local/bin:$PATH"
mallow --version
```

## Keep your program

Mallow is structured assembly. Write the loop in a `.mlw` file and link the object into your Blood, C or Rust program. In the [Blood example](examples/interop/blood/src/main.blood), [build the kernel and binding](examples/interop/blood/build.sh) and change one line to pick the implementation.

```diff
-    provide { std.sys.Host, ByteKernels.Scalar } {
+    provide { std.sys.Host, ByteKernels.Native } {
         // … same buffers …
         ByteKernels.add_bytes(mut dst, a, b)
```

Keep [`ByteKernels.Scalar`](examples/interop/blood/src/service.blood) around. It's pure Blood, so it doubles as the reference. The [interop tests](examples/interop/blood/src/interop_tests.blood) run both implementations at 11 lengths, including 63, 64 and 65.

In your own project, hand your agent [skills/mallow/SKILL.md](skills/mallow/SKILL.md), [skills/benchmax/SKILL.md](skills/benchmax/SKILL.md) and a workload you can time.

```text
Read ~/.local/share/mallow/skills/mallow/SKILL.md and ~/.local/share/mallow/skills/benchmax/SKILL.md.
Profile my app. Benchmax one hot loop in Mallow. Keep the fallback. Require --deny-unsafe, identical output and a faster app.
```

## Try to break it

**The 60-second challenge.** Save this as `add_bytes.mlw` in a fresh directory. It adds `src` into `dst` in place. You can build and verify the x86-64 object on either host without executing AVX-512.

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
| Reuse the same tile | 2 | Passes for non-wrapping grids |
| Reuse it without the second barrier | 1 | Refused with `E0701` (write race). No PTX. |
| Alternate halves with `(r & 1) << 6` | 1 | Passes the default build (`per-goal witness only`) |

Double the shared memory. Now the next round writes to the other half. By the time anyone can reuse the first half, everyone has crossed the barrier in the second. The default [race check](#what-to-watch-for) leaves the alternating kernel’s full launch grid unproved.

**1.34×–1.36× faster** on an RTX 5070 Ti over 64 MiB and 256 rounds. The alternating version won **31/31** randomized, interleaved pairs in each session.

| Session | 2 barriers, median | 1 barrier, median | Speedup (95% paired bootstrap CI) |
| --- | ---: | ---: | ---: |
| 1 | 5.1034 ms | 3.7516 ms | **1.3603×** (1.3256–1.4324×) |
| 2 | 4.8564 ms | 3.6194 ms | **1.3418×** (1.2620–1.3997×) |

**0 bytes different** across all 67,108,864 bytes between GPU kernels. Both also matched the scalar CPU reference on the 4,194,304 bytes checked.

## Same answers? How fast?

### We kept your `bgrep`

Same Blood `apps/bgrep`, same CLI. We [swapped the literal-counting loop](benchmarks/bgrep/bgrep_mallow.patch). Set `MALLOW_BGREP=0` to get the original back.

The [three-way rematch](benchmarks/bgrep/README.md) ran stock `bgrep`, Mallow `bgrep` and `rg 16.0.0` on a Ryzen 9 9950X3D with `BGREP_NO_CACHE=1`. Times are medians in milliseconds over 31 paired, interleaved runs per workload. We randomized the order each round.

| Workload | Stock | Mallow | `rg` | vs. stock | vs. `rg` |
| --- | ---: | ---: | ---: | ---: | ---: |
| `log_count_1t` (ERROR) | 7.70 | **5.56** | 8.49 | 1.38× | 1.53× |
| `log_absent_1t` | 6.59 | 5.73 | 8.84 | 1.15× | 1.54× |
| `log_common_1t` (INFO) | 9.33 | 8.33 | 24.11 | 1.12× | **2.89×** |
| `log_dense_1t` | 8.60 | 6.62 | 26.94 | 1.30× | **4.07×** |
| `tree_count_1t` | 24.57 | 23.96 | 35.92 | 1.03× | 1.50× |
| `tree_count_mt` | 7.77 | 7.35 | 10.79 | 1.06× | 1.47× |
| `log_regex_1t` (unchanged) | 7.24 | 7.29 | 10.98 | 0.99× | 1.51× |

The 95% confidence intervals against stock include a tie for the absent search, both tree walks and regex. For `ERROR` the interval was 1.08–1.72×.

**0 bytes different** on all 10 workloads and 54 edge cases. Exit statuses matched. We sorted directory output before comparing it. Another 8,424 guard-page tests found no mismatches or overreads.

We built the CPU kernels with `--deny-unsafe --require-tv-all`. Lean checked the objects. The report showed 100% of bounds checks elided, 100% of procedures compared by [CFG-TV](#what-to-watch-for) and 0 trust boundaries. Remove the AVX-512 tail mask here too and you get `E0341`. No object.

### We paid for the whole computer

[`bgrep --gpu-resident`](benchmarks/bgrep/README.md) uploads `log50m.txt` once and keeps all 48.01 MiB in RTX 5070 Ti VRAM. The baseline was warm AVX-512 on the Ryzen, in the same binary and process. Across 200 interleaved queries, **0 bytes different**.

An absent search went from **2.241 ms to 0.104 ms** (21.58×, 484.7 GB/s). The CPU took **597.50 ms** for the full stream.

| What you pay for | 200 queries | Speedup | Crossover |
| --- | ---: | ---: | ---: |
| Already resident | 43.32 ms | **13.79×** | 1 query |
| Add the 3.17 ms upload | 46.49 ms | **12.85×** | 2 queries |
| Also add 124.05 ms for cold CUDA init and PTX JIT | 170.54 ms | **3.50×** | 43 queries |

[`bgrep_ptx.mlw`](benchmarks/bgrep/bgrep_ptx.mlw) reports `ptx-race: per-goal witness only`. Check [your actual grid](skills/mallow/references/targets.md#check-one-exact-launch) with `mallow verify bgrep_ptx.ptx --against bgrep_ptx.mlw --launch grid.ptl1`.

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

The 13 audits cover **24,631 environment theorems**. Another **242** in `Spec` and `BumperCars` bring the total to **24,873**, including helpers Lean generates. The audits allow only `[propext, Classical.choice, Quot.sound]`. The checks found **0 `sorry`** and **0 `bv_decide`**. The [build ratchet](lean/ratchet.txt) enforces the tactic count.

| Audit | Theorems | Audit | Theorems | Audit | Theorems |
| --- | ---: | --- | ---: | --- | ---: |
| [x86-64](lean/MallowCert/Audit.lean) | 9,735 | [SPIR-V](lean/MallowCert/Spirv/Audit.lean) | 1,034 | [Wasm32 CFG-TV](lean/MallowCert/Wasm/CfgTvAudit.lean) | 303 |
| [ARM64](lean/MallowCert/Arm64Audit.lean) | 5,429 | [Shared core](lean/MallowCert/Core/CoreAudit.lean) | 1,015 | [Seccomp BPF](lean/MallowCert/SeccompAudit.lean) | 286 |
| [PTX](lean/MallowCert/PtxAudit.lean) | 2,789 | [x86-64 CFG-TV](lean/MallowCert/X86/CfgTvAudit.lean) | 814 | [Metal](lean/MallowCert/Metal/Audit.lean) | 220 |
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

[Give your agent one hot loop](#keep-your-program). Keep the fallback. Make it beat the clock.
