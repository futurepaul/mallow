# Mallow — What if assembly were safe?

**Instead of trying to make a giant language safe—and escaping to `unsafe` the moment you need real speed—Mallow makes assembly safe.**

Keep your app in Blood, C or Rust. Write the one loop your profiler keeps pointing at in Mallow. You pick the instructions, and Lean 4 checks the machine code before it reaches disk.

- **Checked machine code.** The compiler embeds a Lean-verified checker for x86-64, ARM64, Wasm32 and NVIDIA PTX. It checks the exact output, so a bug in the optimizer or register allocator can't sneak in a bad memory access.
- **Zero bounds checks on proven x86-64 and ARM64 accesses.** Wasm32 uses runtime guards that Lean verifies are there.
- **Safe to hand to an agent.** Your agent proposes the next unroll factor or mask. Lean decides whether the memory accesses are safe. Your tests decide whether the answer is right.
- **Easy to drop in.** One 12 MB compiler, plain object files and static libraries, and C, Rust and Blood bindings. No runtime.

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

mallow bindgen --c examples/find_byte.mlw -o /tmp/find.h --c-abi-asm /tmp/abi.s
mallow bindgen --rust examples/find_byte.mlw -o /tmp/find.rs
mallow bindgen --blood examples/find_byte.mlw -o /tmp/find.blood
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
| [Design principles](docs/principles.md) | Bottom-up safety, Lean cascades, 1-to-1 structured assembly |
| [Porting guide](docs/porting.md) | How to add an OS, instruction set or architecture |
| [Wishlist](WISHLIST.md) | What we want to prove or build next |

## What Lean proves

**P** proved about the emitted artifact · **R** runtime guard verified by Lean · **F** front end only · **T** tested · **—** not provided

| Property | x86-64 ELF | ARM64 ELF / Mach-O | Wasm32 | PTX |
| --- | :---: | :---: | :---: | :---: |
| Output matches the checked code | P | P | P | P (text) |
| Loads and stores in bounds | P | P | R | P |
| No writes to read-only memory | P | P | P | P |
| No division fault | P | P | P / R | P |
| Terminates | — | — | — | P |
| No data races | F | F | n/a | P (some writes only) |
| Scalar return values match the IR | P (eligible) / T | T | T | T |
| SIMD and float results match the source | T | T | T | T |
| A violated export `requires` traps | P (eligible) / T | T | T | **—** |

**The theorems.** x86-64: [`checkObjectWithPolicy_status_sound`, `export_safe`](lean/MallowCert/Object.lean) and [`tvCheckProc_sound`](lean/MallowCert/Tv.lean) for return values. ARM64: [`arm64_checkObject_sound`](lean/MallowCert/Arm64Object.lean). Wasm32: [`checkWasmObject_sound`](lean/MallowCert/WasmObject.lean). PTX: [`ptx_certify_sound`, `certify_races` and `ptx_warp_sound`](lean/MallowCert/PtxCertify.lean).

The source has 846 `theorem` declarations. Eight audits cover 11,124 theorems once Lean's generated ones are included. They allow no `sorry`, only Lean's standard axioms and native `bv_decide` checks. Five Blood modules are generated from Lean: the x86-64 and ARM64 encoders, the scalar and layout rules, the ownership tables, and the C calling conventions.

**What to watch for**

- **Memory safety is not correctness.** Return-value proofs cover loop-free integer procedures that don't touch memory. Test everything else.
- **GPU kernels can still race.** Lean checks that invocations don't write the same bytes of a buffer, for up to three workgroups when the kernel's indices allow it. Otherwise it proves only that some race-free launch exists. It skips stores at indices loaded from memory, and never compares loads with stores.
- **GPU launches are trusted.** The host must pass true buffer sizes, 16-byte alignment and scalars that satisfy `requires`. INT8 Tensor Cores (`mma.sync`) are certified: Lean proves that whole warps reach them together, not that the product is right.
- **A bad call traps.** A violated `requires` on a safe export hits `ud2` on x86-64, `brk #1` on ARM64 and `unreachable` on Wasm32. C, Rust and Blood bindings also have checked wrappers.
- **`--emit gas` trusts your assembler.** Lean checks the code first, on x86-64 and ARM64. `--emit asm` prints a listing that is explicitly uncertified.
- **`--allow-unsafe` certifies only the safe part.** By default, objects refuse `unsafe` code. With this flag, Lean must still accept every safe procedure, and the build lists the ones it did not check. `mallow verify` refuses the result.
- **Packages ship machine code, not compiler assembly.** [`mallow pack --vendor`](pkg/README.md) writes out the bytes Lean accepted, and `tests/smoke.sh` verifies all 42 kernels match fresh compiler output.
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

## Build from source

Install Blood 0.0.26, Lean 4.37.0 via elan and a Linux C toolchain. The build writes `target/mallow`. The full suite also needs Clang, GNU binutils, Node, QEMU and an NVIDIA GPU. If Clang 23.1.5 warns about loop vectorization, select Clang 22.1.4 with `BLOOD_CC`.

```sh
./scripts/build.sh
./target/mallow doc-test README.md
(cd compiler && export BLOOD_JOBS=2 && blood check && blood lint && BLOOD_NO_VERDICT_CACHE=1 blood test)
```
