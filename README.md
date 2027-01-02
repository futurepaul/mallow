# Mallow — Provably safe assembly

**Keep your app. Give your agent one hot loop.**

You pick the instructions. We check that the machine code is safe (and Lean 4 checks our work). Your tests check the answers. The stopwatch decides what stays.

**Every time we prove another construct safe, you get to do something a little more unreasonable.**

## Install

Give your agent a workload you can time and this prompt.

> Read [`skills/mallow/SKILL.md`](skills/mallow/SKILL.md) and [`skills/benchmax/SKILL.md`](skills/benchmax/SKILL.md) in [https://github.com/futurepaul/mallow](https://github.com/futurepaul/mallow). Profile my app. Benchmax one hot loop in Mallow. Keep the fallback. Require `--deny-unsafe`, identical output and a faster app.

Put the [**prebuilt v0.2.0 binary from GitHub Releases**](https://github.com/futurepaul/mallow/releases/tag/v0.2.0) on `PATH`. The compiled checker runs inside `mallow`—you never write or install Lean, and no Homebrew or source build is needed.

- **Linux x86-64** needs glibc ≥ 2.36 and `libgmp.so.10`.
- The **macOS 15+ ARM64** (Apple Silicon) archive includes [replaceable GMP](THIRD_PARTY.md#gnu-gmp-in-prebuilt-releases).

From a clone, [`bash scripts/install.sh`](scripts/install.sh) checks the archive’s SHA-256 and installs the binary and both skills under `~/.local`.

**v0.2.0 is the latest published binary release.** [Build `main` from source](#build-from-source) for the [new features](docs/status.md#what-shipped-on-main), including AVX-512 VBMI/VBMI2, `io_uring`, copy-and-patch JIT stencils, and [VM dispatch and lowering contracts](#dispatch-a-vm-opcode).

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

**Change the source.** Replace both `vpaddb` instructions with `vpsubb`. You've written a valid subtraction kernel. It certifies. With `dst = [2]` and `src = [1]` you get 1 instead of 3. Your parity test catches it.

**Change the object.** Keep `add_bytes.mlw` intact and swap `vpaddb` for `vpsubb` in the machine code. Even with a fresh safety certificate, [Lean rejects the mismatch](compiler/src/emit/x86_cfg_tv_tests.blood). The compiler owes you the addition you wrote.

## Zero Lean required — and if you DO write Lean

Every certified build runs the checker for you. Want to prove two different algorithms agree on **every input**? Use `mallow export-lean` to connect eligible compiled kernels to [one specification](lean/MallowCert/Spec.lean).

- **Divide or shift?** [Pixel blending](examples/lean_spec_demo/CrossTarget.lean) replaces division by 255 with shifts and adds. The x86-64 ELF, ARM64 ELF and Mach-O, and Wasm32 outputs match `srcOver` for **all 16,777,216 byte triples**.
- **Use your own `.wasm` as the oracle.** Extract a pure Rust, Blood or C loop. Keep it as the fallback and race your Mallow kernels against it. Compile the reference to closed scalar Wasm and run `mallow import-wasm`. [The Rust demo](examples/wasm_oracle_demo/README.md) proves native code agrees with those exact bytes. No hand-transcribed math spec.
- **Run physics in lockstep.** [One symplectic Euler step](examples/deterministic_sim/README.md) gives the same position bits on x86-64, ARM64, Wasm32 and NVIDIA PTX. **0 ULP** for every input with no NaN intermediate or result, using separate nearest-even `f32` operations and gradual underflow. Ryzen, Node Wasm32 and RTX 5070 Ti also agreed on **16,384 live states**. The [IEEE-754 hardware suite](tests/ieee754_golden/README.md) checked **2,786,076 results with 0 differing bits**.

**Untrusted Blood compiler.** We wrote Mallow in Blood. Code generation, register allocation and emission sit outside the safety proof's trust boundary. Lean checks the exact bytes against the policy before Mallow writes the file. You still trust the front end and the [serialization of the policy and IR](docs/verification.md#trusted-computing-base).

## What a race proof unlocked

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

### Use your brian

[**brian**](https://github.com/futurepaul/brian) is a reckless amount of provably safe assembly. Compiling and checking all **155 Mallow browser engine modules** took about **10 seconds** on a Ryzen 9 9950X3D (32 threads). A fresh Debian 13 container went from clone to first page in **about 50 seconds**, with the system packages already installed, including the Mallow and Blood downloads.

Clone the MIT-licensed source and run `./build.sh`. The 155 certificates cover memory safety of the engine's machine code. Browser correctness and the security of the Blood host remain separate questions. `brian` was tested against lean-web, Blood Browser, Ladybird's tests, WPT and test262.

### Run a 26B LLM without a CUDA toolkit

It needs only the NVIDIA driver. [**llama.mallow**](https://github.com/futurepaul/llama.mallow) runs LLM inference on **120 Mallow kernel files** (33 CPU and 87 GPU) certified memory safe with Mallow v0.2.0 given a correct launch (78 require 16-byte aligned buffers). **46 of 87** GPU kernels are proved race-free for every launch size, 1 more up to three thread groups, and 40 are not proved race-free. Machine code is compared with the source for all 33 CPU files and 77 of 87 GPU files (some GPU operations, such as tensor cores, are taken as given). A fresh clone builds in about **10 seconds** on a Ryzen 9 9950X3D (`make -j4`), and that includes checking the memory-safety proofs.

In single-user trial runs on **Inkling 2 Mini** against `llama.cpp d2b107c`, `llama.mallow` ran faster on both a quiet **NVIDIA L4** (**2,169 vs 1,586 tok/s**, **1.37×** reading 512 tokens; **2,043 vs 1,745**, **1.17×** reading 4,096 tokens with `-ub 1024`; **73.7 vs 59.9**, **1.23×** writing) and an **RTX 5070 Ti** in light desktop use (**5,632 vs 4,032**, **1.40×** at 512 tokens; **5,255 vs 4,740**, **1.11×** at 4,096 with `-ub 1024`; **195 vs 149**, **1.31×** writing). That does not hold in general: on Qwen2.5 Coder 0.5B it reads a 28,000-token prompt about 7× slower than `llama.cpp`. The proofs cover kernel memory safety, not numerical correctness; the C host, NVIDIA driver and PTX compiler remain trusted.

### Keep the Blood (or Rust)

The same RFC 4180 CSV structural scanner ships for both **[Blood](examples/benchmax_blood/README.md)** (a 1-line `provide { CsvScanner.Scalar }` → `provide { CsvScanner.Native }` swap) and **[Rust](examples/benchmax_rust/README.md)** (one `unsafe extern "C"` declaration, one call site). Set `MALLOW_BENCHMAX=0` for the pure host fallback. Take the mask off the AVX-512 tail load and the overread test gets `E0341`. No object.

Across 31 interleaved pairs per buffer size (1, 4 and 16 MiB), the Lean-certified SIMD kernels beat pure Blood (`blood run --release`) by **20.2×–23.3×** on a Ryzen 9 9950X3D and **13.3×–14.7×** on an Apple M4 Pro, and beat pure Rust (`cargo run --release`, `rustc -C target-cpu=native`) by **12.0×–16.3×** on Ryzen and **16.2×–17.9×** on M4 Pro. **0 bytes different**.

### Validate UTF-8 and decode Base64

[`pkg/utf8`](pkg/utf8/README.md) finds the first bad byte sequence. [`pkg/base64`](pkg/base64/README.md) rejects even nonzero padding bits. The Mallow kernels cover scalar, AVX2 and AVX-512 VBMI on x86-64, NEON on ARM64 and scalar Wasm32. All pass `--deny-unsafe --require-tv-all` with 100% of front-end bounds checks elided. [11,876,320 differential checks](pkg/README.md#utf-8-and-base64) found **zero discrepancies**.

On a Ryzen 9 9950X3D, the AVX-512 tier used [byte lookups and opmasks](docs/status.md#avx-512-byte-operations) to beat upstream `simdutf` (`icelake`) on small buffers. These are warm medians of 15 samples on one pinned core, in input GB/s.

| Operation | 64 B | vs. `simdutf` | 4 KB | vs. `simdutf` | 1 MB vs. `simdutf` |
| --- | ---: | ---: | ---: | ---: | ---: |
| Validate ASCII as UTF-8 | 66.3 | **1.53×** | 550.6 | **1.19×** | 0.95× |
| Decode Base64 | 21.7 | **3.01×** | 119.9 | **1.14×** | 0.89× |
| Encode Base64 | 19.6 | 1.00× | 80.0 | 0.62× | 0.98× |

Lookup tables can now use raw `\x80` through `\xFF` escapes. The [linker](docs/status.md#dispatch-and-data-layout) deduplicates identical immutable `rodata` and drops unreachable dependency procedures on x86-64.

### Dispatch a VM opcode

A runtime integer [`match`](docs/verification.md#dense-integer-match) with at least four case values spanning at most 4,096 entries gets a bounds-checked jump table on x86-64 ELF and ARM64 ELF or Mach-O. Wasm32 uses `br_table` for up to 512 non-default arms. [CFG-TV catches swapped entries](compiler/src/emit/jump_table_tests.blood), and the constant-time checker rejects a secret index.

With 120 arms and 4,096 uniformly distributed pseudorandom opcodes, dispatch beat an `if/else` ladder by **3.46×** on Ryzen 9 9950X3D (4.810 vs. 16.627 ns/op) and **3.08×** on Apple M4 Pro (5.185 vs. 15.956 ns/op).

On `main` after v0.2.0, use `table match` to make a fallback to branches a build error. For a threaded interpreter, declare `table ops = [p0, p1];` and end each handler with `return tailcall ops[idx else def](x);`. [Closed procedure tables](docs/verification.md#closed-procedure-tables) reuse the frame on x86-64, ARM64 and Wasm32. A 64-opcode dispatch benchmark took **6.25 ns/op** on Ryzen 9 9950X3D.

Run `mallow check --report-proc run vm.mlw` for a handler named `run`. The [Lowering Checker](docs/verification.md#lowering-checker) shows spills, remaining checks and jump tables. Pin a value with `pin lease` or require `no_spill` and `no_bounds_checks` for the whole procedure.

- **Rare calls.** A private [`cold proc`](docs/verification.md#cold-procedures) preserves extra registers for the hot loop. The callee saves only those it can clobber and shares one epilogue across returns. [VM and filter measurements](docs/comparison.md#what-that-buys-in-a-real-application) compare it with ordinary calls.
- **Checked arithmetic.** [`add_ovf`, `sub_ovf` and `mul_ovf`](docs/verification.md#paired-arithmetic) return a wrapping result and a flag. Chain `add_carry` or `sub_borrow` across unsigned limbs.
- **Native memory.** [Byte offsets](docs/verification.md#guarded-arenas-and-byte-offsets) let SIMD code scan a word slice without changing the ABI. A separate `guarded_u32` contract lets a VM with an MMU-protected arena omit a bounds comparison on each `u32` lookup.

### We kept your `bgrep`

Same Blood `apps/bgrep`, same CLI. The [patch](benchmarks/bgrep/bgrep_mallow.patch) adds SIMD literal counting, batches small files through [`pkg/iouring`](pkg/iouring/README.md) on one thread and gives parallel workers private file descriptor tables with `CLOSE_RANGE_UNSHARE`. Set `MALLOW_IOURING=0` for synchronous reads or `MALLOW_BGREP=0` for pure Blood.

**[Fastest median on all nine literal workloads](benchmarks/bgrep/README.md)** against stock `bgrep`, native static `kgrep 0.1.3` and `rg 16.0.0` on Linux (Ryzen 9 9950X3D). Times in milliseconds over 51 randomized, interleaved runs per workload with `BGREP_NO_CACHE=1`. The last column gives the speedup and paired bootstrap interval.

| Workload | Stock | Mallow | `kgrep` | `rg` | vs. `kgrep` (95% CI) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `log_count_1t (ERROR)` | 3.37 | **3.15** | 3.47 | 4.48 | **1.10×** [1.01, 1.19] |
| `log_rare_1t (NEEDLE_A)` | 2.91 | **2.30** | 2.36 | 3.48 | **1.03×** [0.81, 1.35] |
| `log_absent_1t (ABSENT)` | 2.80 | **2.75** | 3.03 | 3.80 | **1.10×** [1.07, 1.25] |
| `log_common_1t (INFO)` | 4.25 | **3.68** | 4.44 | 12.40 | **1.20×** [1.02, 1.41] |
| `log_dense_1t (2026-12-10)` | 3.80 | **2.82** | 3.85 | 13.34 | **1.37×** [1.09, 1.64] |
| `tree_count_1t (10k)` | 15.00 | **12.79** | 15.10 | 24.87 | **1.18×** [1.11, 1.25] |
| `tree_count_mt (10k)` | 5.79 | **1.94** | 2.17 | 8.36 | **1.12×** [1.08, 1.16] |
| `repo_count_1t (137MB INFO)` | 17.99 | **16.73** | 18.92 | 26.28 | **1.13×** [1.08, 1.17] |
| `repo_count_mt (137MB INFO)` | 4.70 | **3.26** | 3.41 | 7.22 | **1.04×** [1.02, 1.08] |
| `log_regex_1t (ERR\|WARN)` *(control)* | 4.23 | 4.27 | 4.23 | 7.50 | 0.99× [0.90, 1.04] |

The single-threaded tree walk made **644 syscalls** against stock's 30,594 (**47.5× fewer**) but used more process CPU time. The dense log scan beat `rg` by **4.73×**. Stock and `kgrep` both edged out Mallow on the regex control by 0.04 ms. The intervals against `kgrep` include a tie on the rare match and the regex control.

**0 bytes different** on all ten workloads, 60 single-file and 16 directory edge cases. We sorted directory output and checked exit statuses. CFG-TV compared all 14 CPU search procedures and 17 ring procedures. The CPU search kernels passed 239,622 guard-page tests with no mismatches or overreads.

**[Apple M4 Pro, NEON](benchmarks/bgrep/arm64/README.md).** Over 31 interleaved runs, **2.39×** on dense `2026-12-10`, **1.76×** on common `INFO` and **1.08×** on `ERROR` versus stock `bgrep`. Up to **3.23×** versus `rg 14.1.1`. Linux and macOS produced bit-identical Mach-O objects with the same SHA-256. 39,112 guard-page calls, no overreads. **0 bytes different** on all eight workloads.

### We paid for the whole computer

[`bgrep --gpu-resident`](benchmarks/bgrep/README.md#part-b--we-paid-for-the-whole-computer--do-not-evict-resident-vram-gpu-escalation) uploads `log50m.txt` once and keeps all 48.01 MiB in RTX 5070 Ti VRAM. [`bgrep_ptx.mlw`](benchmarks/bgrep/bgrep_ptx.mlw) passes `--require-ptx-race-static` with `ptx-race: all legal grids`.

The median absent query took **0.093 ms** (540.5 GB/s). The 200-query stream took **42.66 ms** (236.0 GB/s) versus 333.31 ms for warm Ryzen AVX-512 in the same process. **0 bytes different** on 200/200 queries.

| What you pay for | Speedup over 200 queries | Crossover |
| --- | ---: | ---: |
| Already resident | **7.81×** | 1 query |
| Include the upload | **7.26×** | 5 queries |
| Include cold CUDA startup, PTX JIT and upload | **2.01×** | 95 queries |

### Serve HTTP without C

[`mallow-httpd`](showcases/mallow-httpd/README.md) replaced the 605-line `server_runner.c` with Blood and `pkg/iouring`. Lean certified all 56 x86-64 procedures in `server_core`, `kv_store`, `httpd_ring_ops` and `ring_ops`. The Blood event loop, raw syscall wrappers and Linux remain trusted.

On Ryzen 9 9950X3D, a single server thread handled **485,352 requests/s** for an 11-byte KV value at 64 connections. The home page peaked at **1,054.6 MiB/s** at 16 connections. Across three-second HTTP/1.1 keep-alive loopback runs, **8,472,932 requests** finished with zero errors. The final probe found no leaked connection slots and all **64/64 buffers** back in the pool.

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

**Since that render**, [Cinema’s CPU kernels](pkg/cinema/src/cinema_tests.blood) reached **0 differing bits (0 ULP)** in a four-way comparison of pure Blood, scalar SSE2, AVX2 and AVX-512 on 1,048,579 inputs and a separate check of 70,439,397 sRGB floats. The table records the original end-to-end runs.

### Deterministic ray tracer, Paint and FFmpeg

- **[7-target IEEE-754 `f32` physics + ray tracer](examples/deterministic_raytracer/README.md)** runs 5 bouncing reflective spheres across **x86-64 (Ryzen), ARM64 (Apple M4 Pro), Wasm32 (V8), NVIDIA PTX, Vulkan SPIR-V, Apple Metal, and WebGPU WGSL** with **0 differing bits across 300 frames (69,120,000 pixels, 2.21 billion bits, identical SHA-256)** — and shows a **+1 ULP** nudge on frame 0 exploding into 17% differing pixels by frame 195.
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
| [`pkg/`](pkg/README.md) | Nine kernel packages including [UTF-8](pkg/utf8/README.md), [Base64](pkg/base64/README.md) and [2D painting](pkg/paint/README.md), plus Linux x86-64 [asynchronous I/O](pkg/iouring/README.md) and [sandboxed JIT](pkg/jit/README.md) support. |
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

SPIR-V, Metal and WGSL accept [a smaller language](docs/verification.md#spir-v-metal-and-wgsl) than PTX. The GPU check covers PTX, Metal and WGSL text or SPIR-V bytes. You trust the downstream compiler and driver. On CPUs, use an object for certification. `--emit asm` gives an uncertified listing, and `--emit gas` leaves the assembly printer and assembler in the trust boundary.

## What Lean proves

**P** means proved about the emitted artifact under its [caller contract](docs/verification.md). **R** means Lean verifies a runtime guard. **T** means tested. **—** means no guarantee.

| Property | x86-64 | ARM64 | Wasm32 | PTX | SPIR-V, Metal, WGSL |
| --- | :---: | :---: | :---: | :---: | :---: |
| Output matches the checked code | P | P | P | P | P |
| Loads and stores in bounds | P | P | R | P | P |
| No writes to read-only memory | P | P | P | P | P |
| Terminates | P with `bounded(fuel)` | P with `bounded(fuel)` | P with `bounded(fuel)` | P | P |
| Safe under concurrent writes (`volatile`) | P | P | P | — | — |
| Constant-time (`secret`), eligible procedures | P | P | P | — | — |
| Hermetic guest (`--hermetic`) | P | P | P | — | — |
| Workgroup barriers match | — | — | — | P | P |
| No global or shared-memory races | — | — | — | P within launch limits below | P for static layouts |
| A violated export `requires` traps before effects | P | P | P | — | — |
| Control flow and scalar effects match IR (CFG-TV) | P | P | P | P | — |
| Integer SIMD operations match IR | P | P | — | — | — |
| Scalar IEEE-754 operations match IR | P | P | P | P | T |
| Trace refinement with `export-lean` | P | P | P | P | — |

The last four rows cover compared procedures and supported operations. A proof about your algorithm takes a separate [specification](docs/verification.md#translation-validation-cfg-tv-and-return-values).

### Proof audits

**[35,576 audited Lean theorems](docs/verification.md#counting-theorems)** on `main`. The 20 audits count 35,033 and four demos add 543, including Lean-generated helpers and overlap between audits. **0 `sorry`**, 0 forbidden axioms. The [ratchet](lean/ratchet.txt) reports `bv_decide` **0/0** and `maxHeartbeats` **29/29**. Only `[propext, Classical.choice, Quot.sound]` are allowed.

| Audit | Theorems | Audit | Theorems | Audit or demo | Theorems |
| --- | ---: | --- | ---: | --- | ---: |
| [x86-64](lean/MallowCert/Audit.lean) | 14,611 | [PTX CFG-TV](lean/MallowCert/Ptx/CfgTvAudit.lean) | 610 | [WGSL](lean/MallowCert/Wgsl/Audit.lean) | 200 |
| [ARM64](lean/MallowCert/Arm64Audit.lean) | 6,650 | [io_uring](lean/MallowCert/Core/IoRingAudit.lean) | 472 | [Wasm oracle import](lean/MallowCert/Wasm/ImportAudit.lean) | 194 |
| [PTX](lean/MallowCert/PtxAudit.lean) | 2,967 | [Wasm32 CFG-TV](lean/MallowCert/Wasm/CfgTvAudit.lean) | 480 | [IEEE-754](lean/MallowCert/Core/Ieee754Audit.lean) | 127 |
| [Wasm32](lean/MallowCert/WasmAudit.lean) | 1,989 | [Language](lean/MallowCert/LangAudit.lean) | 377 | [Spec & BumperCars](examples/lean_spec_demo/BumperCars.lean) | 336 |
| [Syscall, I/O & GPU guards](lean/MallowCert/GuardAudit.lean) | 1,442 | [JIT stencils](lean/MallowCert/Core/StencilAudit.lean) | 300 | [DeterministicSim](examples/deterministic_sim/DeterministicSim.lean) | 100 |
| [Shared core](lean/MallowCert/Core/CoreAudit.lean) | 1,405 | [Seccomp BPF](lean/MallowCert/SeccompAudit.lean) | 286 | [Wasm oracle](examples/wasm_oracle_demo/Equiv.lean) | 74 |
| [SPIR-V](lean/MallowCert/Spirv/Audit.lean) | 1,112 | [Metal](lean/MallowCert/Metal/Audit.lean) | 262 | [CrossTarget](examples/lean_spec_demo/CrossTarget.lean) | 33 |
| [x86-64 CFG-TV](lean/MallowCert/X86/CfgTvAudit.lean) | 1,025 | [Integer SIMD](lean/MallowCert/Core/SimdAudit.lean) | 224 | [Arithmetic flags](lean/MallowCert/Core/ArithFlagsAudit.lean) | 300 |
| **20 audits** | **35,033** | **Four demos** | **543** | **Total** | **35,576** |

Run `(cd lean && lake build)` to reproduce the counts. [Three generators](docs/verification.md#blood-code-generated-from-lean) keep the compiler, seccomp filter, `io_uring` ABI and JIT stencil catalog in sync with Lean.

### What to watch for

- **Callers own the memory contract.** Pass live buffers, true lengths in elements and a CPU with the declared features. Keep writable regions separate from other arguments. [`volatile`](tests/CONCURRENCY.md) allows concurrent external writes while preserving memory safety.
- **Read the comparison count.** On x86-64, ARM64, Wasm32 and PTX, [control-flow graph translation validation (CFG-TV)](lean/MallowCert/Core/CfgTv.lean) checks eligible procedures against the compiler's IR. Use `--tv-report` to see skips and `--require-tv-all` to reject them.
- **Know which arithmetic counts.** CFG-TV checks [integer SIMD](lean/MallowCert/Core/Simd.lean) by default on x86-64 and ARM64, and [scalar IEEE-754](lean/MallowCert/Core/Ieee754.lean) on all four. Keep testing packed floating-point SIMD, approximate GPU operations such as `rcp` and `rsqrt`, and your choice of algorithm.
- **Read `ptx-race:` before launch.** Certified PTX reports [what Lean proved](lean/MallowCert/Ptx/Sound.lean). A bounded proof covers up to three workgroups. With `per-goal witness only`, different checks can have different witnesses. Neither guarantees an arbitrary grid. Use `--require-ptx-race-static` on `check` or `build` to reject both. It accepts only proofs covering all legal grids or all non-wrapping grids. For a concrete launch, run `mallow verify k.ptx --against k.mlw --launch grid.ptl1` with [your grid, buffers and scalars](skills/mallow/references/targets.md#check-one-exact-launch). Check the report for coherent-read requirements and excluded atomics.
- **GPU hosts still have work to do.** Supply disjoint writable buffers, true lengths, 16-byte alignment and compliant scalar arguments. Order separate dispatches. The [race proof](lean/MallowCert/Core/RaceFree.lean) covers statically separated global reads and writes and shared accesses separated by barriers. PTX can prove XOR swizzles (`sw` and `sw ^ 1`) and quotient/remainder tiles (`group_id.x / m` and `group_id.x % m`) under [layout and overflow bounds](docs/verification.md#write-and-read-write-races). SPIR-V, Metal and WGSL take up to 32 [`u32` or `f32` scalar parameters](lean/MallowCert/Core/GpuScalar.lean).
- **Preconditions differ by target.** A violated `requires` on a safe CPU or Wasm export traps (`ud2`, `brk #1` or `unreachable`). GPU callers must enforce it.
- **Constant-time has a scope.** For eligible `secret` procedures, Lean checks control flow, memory addresses and variable-latency division on x86-64, ARM64 and Wasm32. For Wasm, use a frame-free, unmetered leaf with public control flow. JIT timing and speculative execution are outside the model.
- **Review what you trust.** The front end, foreign procedures and `unsafe` code remain trusted. `mallow check --certify-inproc --assumptions` lists declared trust boundaries and skipped comparisons. On x86-64 and ARM64, `--allow-unsafe` certifies only the safe procedures and lists the rest. `mallow verify` refuses mixed objects.

## Run code you don't trust

- **Limit effects.** On x86-64, ARM64 and Wasm32, `--hermetic` rejects writable globals, externs, I/O, `unsafe` and `guarded_u32` arenas. It puts no limit on running time.
- **Limit execution.** An `export bounded(fuel) proc` charges one unit per loop iteration or table tail call and returns zero when fuel runs out. Lean proves termination across acyclic calls and metered table tail-call cycles on x86-64, ARM64 and Wasm32.
- **Isolate the process.** On x86-64 Linux, [`pkg/jit`](pkg/jit/README.md) maps trap-filled executable slots before receiving untrusted input. A [seccomp filter](lean/MallowCert/Core/SeccompBpf.lean) then blocks new `PROT_EXEC` mappings. A separate broker checks, writes and seals each ELF guest with `verify_and_publish`.
- **Compile in the broker.** [Copy-and-patch stencils](pkg/README.md#copy-and-patch-jit) turn VM bytecode into x86-64 code in process with no C shim or CLI spawn. The [release-mode Ryzen 9 9950X3D array-sum benchmark](pkg/jit/src/stencil_jit_tests.blood) took **0.1 µs** to validate and stitch, **0.7 µs** including publication with four seals. Execution in the locked-down tab was **6.4×** as fast as the Blood interpreter.
- **Guard sequences of calls.** The [syscall](lean/MallowCert/Core/Guard.lean), [x86-64](lean/MallowCert/X86/Guard.lean) and [GPU launch](lean/MallowCert/Core/GpuLaunchGuard.lean) proofs cover ordering across repeated calls, including lock-before-read, write/execute separation and launches tied to a certified policy. [`IoRingGuard`](docs/verification.md#linux-io_uring) checks buffer and direct descriptor lifetimes across calls.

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
