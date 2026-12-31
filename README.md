# Mallow — What if assembly were safe?

**Instead of trying to make a giant language safe—and escaping to `unsafe` the moment you need real speed—Mallow makes assembly safe.**

Keep your app in Blood, C or Rust. Write the one loop your profiler keeps pointing at in Mallow. You pick the instructions, and Lean 4 checks the machine code before it reaches disk.

- **Checked machine code.** The compiler embeds a Lean-verified checker for x86-64, ARM64, Wasm32 and NVIDIA PTX. It checks the emitted artifact, so a bug in the optimizer or register allocator can't sneak in a bad memory access.
- **Zero bounds checks on proven x86-64 and ARM64 accesses.** Wasm32 uses runtime guards that Lean verifies are there.
- **Safe to hand to an agent.** Your agent proposes the next unroll factor or mask. Lean decides whether the memory accesses are safe. Your tests decide whether the answer is right.
- **Easy to drop in.** One 12 MB compiler, plain object files, and C and Blood bindings. No runtime.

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
mallow check --deny-unsafe examples/find_byte.mlw                         # fast front-end check
mallow build --deny-unsafe --emit elf examples/find_byte.mlw -o /tmp/find.o   # Lean checks the object
mallow bindgen --blood examples/find_byte.mlw -o /tmp/find.blood
mallow bindgen --c examples/find_byte.mlw -o /tmp/find.h --c-abi-asm /tmp/abi.s
```

Then try this prompt with your coding agent.

> Tune this loop in Mallow. Test against the reference at lengths 0, 1, 63, 64, and 65. Keep the fastest version that passes the tests and builds with `--deny-unsafe --emit elf`.

| Start here | What you'll find |
| --- | --- |
| [`examples/interop/`](examples/interop/README.md) | One checked kernel called from [C11](examples/interop/c/), [Rust](examples/interop/rust/) and [Blood](examples/interop/blood/) |
| [`pkg/`](pkg/README.md) | Blood and C packages for bytes, search, audio, blur, bloom and film grading, with CPU and GPU dispatch |
| [`find_byte.mlw`](examples/find_byte.mlw) | A `distinct` type, exhaustive `match` and a bounded return value |
| [`hello_add_bytes.mlw`](examples/hello_add_bytes.mlw), [`vector_clipf.mlw`](examples/vector_clipf.mlw) | Masked AVX-512 tails for bytes and floats |
| [`paeth_select.mlw`](examples/paeth_select.mlw) | A branchless PNG predictor proved equal to its reference |

## What Lean proves

**P** proved about the emitted artifact · **R** runtime guard verified by Lean · **F** front end only · **T** tested · **—** not provided

| Property | x86-64 ELF | ARM64 ELF / Mach-O | Wasm32 | PTX |
| --- | :---: | :---: | :---: | :---: |
| Output matches the checked code | P | P | P | P (text) |
| Loads and stores in bounds | P | P | R | P |
| No writes to read-only memory | P | P | P | P |
| No division fault | P | P | P / R | P |
| Terminates | — | — | — | P |
| No data races | F | F | n/a | **—** |
| Scalar return values match the IR | P (eligible) / T | T | T | T |
| SIMD and float results match the source | T | T | T | T |

**The theorems.** x86-64: [`checkObjectWithPolicy_status_sound`, `export_safe`](lean/MallowCert/Object.lean) and [`tvCheckProc_sound`](lean/MallowCert/Tv.lean) for return values. ARM64: [`arm64_checkObject_sound`](lean/MallowCert/Arm64Object.lean). Wasm32: [`checkWasmObject_sound`](lean/MallowCert/WasmObject.lean). PTX: [`ptx_certify_sound`](lean/MallowCert/PtxCertify.lean).

The source has 501 `theorem` declarations. Six audits cover 8,190 theorems once Lean's generated ones are included. They allow no `sorry`, only Lean's standard axioms and native `bv_decide` checks.

**What to watch for**

- **Memory safety is not correctness.** Return-value proofs cover loop-free integer procedures that don't touch memory. Test everything else.
- **GPU kernels can still race.** The PTX proof also relies on the host for buffer sizes and 16-byte alignment, and on NVIDIA's `ptxas` and driver.
- **`--emit gas` trusts more.** It prints assembly for your assembler, and on ARM64 it skips Lean entirely. The packages in `pkg/` ship this form today.
- **You still have a contract.** Pass valid memory and true lengths in elements, keep writable regions separate from every other region, and use a CPU with the declared features.
- **Some code is always trusted.** That includes the front end, policy extraction, `unsafe` blocks and `extern proc`s. `mallow check --assumptions` lists the ones in your code.

**[Read the full trust ledger →](docs/verification.md)**

## Benchmarks

Measured on a Ryzen 9 9950X3D (Zen 5). Eight kernels ran through FFmpeg's own `checkasm`, and **22/22** checks passed on each of three seeds. The tables show median cycles. [Method and full results](benchmarks/ffmpeg_checkasm/README.md)

### Same vector width as FFmpeg

| Kernel | SIMD (FFmpeg → Mallow) | FFmpeg NASM | Mallow | Speedup |
| --- | --- | ---: | ---: | ---: |
| `png.add_paeth_prediction` (bpp=8) | 128-bit SSSE3 → VEX | 15,944.4 | 5,915.9 | **2.70×** |
| `audiodsp.scalarproduct_int16` (4096) | AVX2 | 324.9 | 194.2 | **1.67×** |
| `llviddsp.add_bytes` | AVX2 | 38.6 | 31.7 | **1.22×** |
| `llviddsp.add_left_pred` (zero) | AVX2 | 129.2 | 109.6 | **1.18×** |

### Wider vectors than FFmpeg

These speedups include the gain from wider SIMD.

| Kernel | SIMD (FFmpeg → Mallow) | FFmpeg NASM | Mallow | Speedup |
| --- | --- | ---: | ---: | ---: |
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

## Floating point on x86-64

Plain `target x86_64;` uses SSE2 for `f32` and `f64` and follows the SysV ABI. Under the default MXCSR, dividing by zero gives a signed infinity or NaN. Unordered comparisons are false except `!=`. `min` and `max` return the second operand on ties or NaN, and casts to integers truncate toward zero. See the [procedures](tests/scalar_float/scalar.mlw) and [C tests](tests/scalar_float/oracle.c).

## Build from source

Install Blood 0.0.26, Lean 4.37.0 via elan and a Linux C toolchain. The build writes `target/mallow`. The full suite also needs Clang, GNU binutils, Node, QEMU and an NVIDIA GPU. If Clang 23.1.5 warns about loop vectorization, select Clang 22.1.4 with `BLOOD_CC`.

```sh
./scripts/build.sh
./target/mallow doc-test README.md
(cd compiler && export BLOOD_JOBS=2 && blood check && blood lint && BLOOD_NO_VERDICT_CACHE=1 blood test)
```
