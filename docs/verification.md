# What Mallow proves, and what it trusts

This is the ledger behind every safety claim in this repository. If another page says more than this one, this one wins.

It describes `main` at `6ca536e`. The counts and compiler behavior below were reproduced on a compiler built from that commit. The FFmpeg result is quoted from its benchmark page.

**In one paragraph.** `mallow build` with `--emit elf`, `macho`, `wasm` or `ptx` runs a Lean-verified checker, inside the compiler, on the exact output it is about to write. If the check fails, nothing is written. Lean proves memory safety on all four targets, and proves return values for a subset of scalar x86-64 procedures. It does not prove that SIMD or floating-point results are right, that a GPU kernel is free of data races, or that the front end understood your source.

## Target × property

- **P**: proved in Lean about the emitted artifact
- **R**: enforced by a runtime check whose presence Lean verifies
- **F**: checked only by the Blood front end
- **T**: tested only
- **—**: not provided

| Property | x86-64 ELF | ARM64 ELF / Mach-O | Wasm32 | PTX | `--emit gas` x86-64 | `--emit gas` ARM64 |
| --- | :---: | :---: | :---: | :---: | :---: | :---: |
| Output matches the checked code | P | P | P | P¹ | —² | — |
| Loads and stores in bounds | P | P | R | P³ | F² | F |
| No writes to read-only memory | P | P | P | P | F² | F |
| No division fault | P | P | P / R | P | F² | F |
| Return address and saved registers | P | P | n/a | n/a | F² | F |
| Stack use is bounded | P | P | R | n/a | F² | F |
| Terminates | — | — | — | P⁴ | — | — |
| No data races | F⁵ | F⁵ | n/a | **—** | F⁵ | F⁵ |
| Buffer not reused during I/O | P⁶ | F | n/a | n/a | F | F |
| Scalar return value matches the IR | P⁷ / T | T | T | T | T | T |
| SIMD and float results match the source | T | T | T | T | T | T |
| Caller violates `requires` | returns 0⁸ | build fails⁸ | traps | unchecked⁸ | returns 0 | `brk` |

1. This covers the PTX text. NVIDIA's `ptxas` and driver compile it afterwards and are trusted.
2. Lean checks the module first. The assembly printer and your assembler are trusted.
3. This holds if the host meets the [launch contract](#ptx).
4. Per workgroup, for all lanes, with matching barriers.
5. `par for` checks its worker and trusts the host executor to run disjoint chunks and join them.
6. The Blood verifier decides which globals stay in flight. Completion of the I/O is assumed.
7. For [eligible procedures](#return-values-on-x86-64) only. Everything else is tested.
8. See [`requires` at the boundary](#requires-at-the-boundary).

Every cell assumes the caller passes valid, disjoint regions and the CPU has the declared features. `unsafe` code is outside every cell. "Terminates —" is literal: an infinite loop certifies on x86-64.

## The theorems

| Scope | Theorem | What acceptance means |
| --- | --- | --- |
| x86-64 ELF64 | `checkObjectWithPolicy_status_sound` and `ObjectCorrespondence.export_safe` in [`Object.lean`](../lean/MallowCert/Object.lean) | These bytes encode this module. From any entry state that meets the policy, every export stays safe for any number of steps and within its stack bound. |
| x86-64 return values | `tvCheckProc_sound` in [`Tv.lean`](../lean/MallowCert/Tv.lean) | If the machine code returns, its result equals the value of the source IR expression. |
| Return values in the ELF | `checkX86Tv_sound` in [`TvFfi.lean`](../lean/MallowCert/TvFfi.lean) | The code validated above is the code in the checked ELF object. |
| ARM64 ELF64 and Mach-O | `arm64_checkObject_sound` in [`Arm64Object.lean`](../lean/MallowCert/Arm64Object.lean) | Every reachable state, including nested calls, can take a safe step. Returns restore the frame. |
| Wasm32 | `checkWasmObject_sound` in [`WasmObject.lean`](../lean/MallowCert/WasmObject.lean) | The bytes are canonical and every function is well typed with safe accesses and divisions. This is a per-instruction result with step lemmas. There is no theorem over whole executions. |
| NVIDIA PTX | `ptx_certify_sound` in [`PtxCertify.lean`](../lean/MallowCert/PtxCertify.lean) | For one workgroup, accesses are in bounds, every lane terminates and barriers agree. |
| Scalar language rules | `MallowCert.Lang` in [`Lang.lean`](../lean/MallowCert/Lang.lean) | Laws for promotion, casts, shifts and integer operations. [`lang_gen.blood`](../compiler/src/ir/lang_gen.blood) is generated from these definitions, and the build fails if it is stale. |

### Counting theorems

The two counts below measure different things, so we never quote one without the other.

- **501 source declarations.** This counts every `theorem` written in `lean/MallowCert/*.lean`. Of these, 448 lines start with `theorem ` and the other 53 carry a modifier such as `private`.
- **8,190 audited environment theorems.** This also includes helper and equation theorems that Lean generates. It is a measure of audit coverage, not of how much we proved by hand.

| Audit | Environment theorems | Native `bv_decide` checks |
| --- | ---: | ---: |
| [x86-64](../lean/MallowCert/Audit.lean) | 3,928 | 96 |
| [ARM64](../lean/MallowCert/Arm64Audit.lean) | 1,357 | none allowed |
| [PTX](../lean/MallowCert/PtxAudit.lean) | 1,070 | none allowed |
| [Translation validation](../lean/MallowCert/TvAudit.lean) | 788 | 101 |
| [Wasm32](../lean/MallowCert/WasmAudit.lean) | 765 | 4, from `Domain.lean` |
| [Language rules](../lean/MallowCert/LangAudit.lean) | 282 | 31 |

**Axioms.** The audits fail the build on any axiom outside a fixed list. They allow Lean's standard `propext`, `Classical.choice` and `Quot.sound`. Four of them also allow closed `bv_decide` checks, where a SAT certificate is checked by compiled native code instead of the Lean kernel. Those proofs live in `Domain.lean`, `Certify.lean`, `Lang.lean` and `Tv.lean`, and they add Lean's compiler to what you trust.

## Which commands call Lean

| Command | What you get |
| --- | --- |
| `build --emit elf`, `macho`, `wasm`, `ptx` | Lean checks the emitted artifact. A rejection exits with `E0701` and writes nothing. |
| `build --emit gas` for x86-64 | Lean checks the module, then the compiler prints assembly. The printer and assembler are trusted, and return values are not validated. |
| `build --emit gas` for ARM64 | **Lean is not called, and no warning is printed.** Use `--emit elf` or `--emit macho`. |
| `check` | The Blood front end only |
| `check --certify-inproc` | The front end, then Lean. No artifact is written. |
| `check --assumptions` | Lists every `unsafe` procedure and block, unresolved `extern proc`, host executor and I/O completion, plus GPU alignment preconditions |

`--deny-unsafe` rejects modules that contain unsafe code. ELF and Mach-O output reject them with or without that flag.

## Limits by target

### Return values on x86-64

`--emit elf` translates each eligible procedure's IR into a value graph and proves that the machine code returns the same value.

- **Eligible:** integer and `bool` procedures without loops. They may use arithmetic, casts, branches, `select`, integer `min` and `max`, and `u64` or `i64` stack slots.
- **Not eligible:** anything that loads or stores through a buffer, loops, calls another procedure, or uses SIMD or floating point. Most kernels in [`pkg/`](../pkg/README.md) fall here.
- **Skipping is silent.** The build output does not say which procedures were validated.
- **The starting point is the IR.** [`tv_wire.blood`](../compiler/src/verify/tv_wire.blood) builds the graph and is trusted. Parsing, expansion and lowering are not covered.

The x86-64 model treats SIMD results as arbitrary values. That is enough to prove memory safety, and it is why Lean says nothing about whether a SIMD kernel computes the right answer.

### Wasm32

Mallow emits a bounds check before every scalar and vector memory access, and Lean verifies that the check is there. Out-of-bounds accesses trap. This is safe, but it is not free, so "zero bounds checks" does not apply to Wasm.

### PTX

**A certified kernel can still have a data race.** In the kernel below, 64 threads write different values to one element, and Lean accepts it. [`PtxMachine.lean`](../lean/MallowCert/PtxMachine.lean) puts races and floating-point accuracy out of scope.

```text
gpu proc race(out: mut buffer<u32>) workgroup(64) {
  if out.len > 0 { out[0] = local_id.x; }
}
```

The proof also assumes the host launches the kernel correctly:

- Every buffer has its true length, starts on a 16-byte boundary and fits in the address space.
- Writable buffers do not overlap any other buffer.
- Buffer lengths satisfy the kernel's `requires` clauses.
- The PTX you load is the PTX that was checked.

The compiler lists vector-accessed buffers as `requires_align16` in the PTX header and in `check --assumptions`. The launcher has to enforce it.

### `requires` at the boundary

A violated `requires` on an export does not mean the same thing on every target.

- **x86-64** returns 0 without running the body, even if 0 breaks the procedure's own `ensures`. For procedures eligible for return-value validation, the value graph includes this check, so `--emit elf` proves both the 0 and the normal result.
- **ARM64** emits `brk`, which Lean does not accept yet. These exports build only with `--emit gas`.
- **Wasm32** traps.
- **PTX** has no runtime check. Buffer-length clauses become part of the launch contract, and scalar clauses are not checked.

C bindings show `requires` as a comment. Blood bindings leave it out.

## Tested, not proved

| Evidence | What it covers |
| --- | --- |
| [Four-target oracle](../compiler/src/ir/lang_oracle_tests.blood) | 95,232 comparisons with Lean's scalar rules: 93 integer probes × 256 input pairs × 4 targets. x86-64 runs natively, ARM64 under QEMU, Wasm32 in Node and PTX on an NVIDIA GPU. It includes no SIMD or floating-point operations. |
| [Guard pages](../tests/csrc/masked_guard_test.c) | 520 AVX-512 masked calls at lengths 0–129 against `PROT_NONE` pages, with exact output comparison |
| [Scalar floats](../tests/scalar_float/oracle.c) | x86-64 `f32` and `f64` results compared with C |
| [FFmpeg `checkasm`](../benchmarks/ffmpeg_checkasm/README.md) | 22/22 checks on each of three seeds, for eight kernels |
| `law … equiv` in `mallow check` | Prints `proved by LRAT` when a proof exists. Otherwise it samples inputs, prints `sampled differential agreement` and still exits 0. The LRAT and Farkas checkers are Blood code, not Lean. |

## Shipped packages

The [`pkg/`](../pkg/README.md) libraries do not ship Lean-checked objects yet. They ship `--emit gas` text in `vendor/*.s`, which your toolchain assembles, so the two `--emit gas` columns above apply. Packages are moving to directly checked objects.

At `6ca536e`:

- **Three kernels fail Lean certification:** [`blur_avx512.mlw`](../pkg/blur/blur_avx512.mlw), [`add_arm64.mlw`](../pkg/bytes/add_arm64.mlw) and [`search_arm64.mlw`](../pkg/search/search_arm64.mlw). Their shipped `.s` files are front-end checked and tested only. All other package kernels build as Lean-checked objects or PTX.
- **Nine vendored files differ from current compiler output:** `audio_{base,avx2,avx512}.s`, `blur_avx512.s`, `audio_ptx_rms.ptx`, `cinema_ptx_grade_bgra.ptx` and `search_ptx_{count,filter,memchr}.ptx`.
- **Dispatch is handwritten C.** `vendor/dispatch.c` tests CPU features with CPUID and XGETBV. `vendor/gpu_dispatch.c` allocates buffers and launches kernels. The audio, blur, bloom and cinema launchers check 16-byte alignment for their vector buffers. The search launcher relies on the alignment `cuMemAlloc` returns.

To get a checked object today, build the kernel yourself with `--emit elf` and link that.

## Trusted computing base

**Inside the compiler**

- The parser, macro expansion and lowering, which decide what your source means.
- Policy extraction, which states what callers may assume. x86-64 uses [`mach_policy.blood`](../compiler/src/verify/mach_policy.blood). ARM64, Wasm32 and PTX have their own extractors in [`elf_arm64.blood`](../compiler/src/emit/elf_arm64.blood), [`wasm.blood`](../compiler/src/emit/wasm.blood) and [`ptx.blood`](../compiler/src/emit/ptx.blood).
- The [C bridge](../compiler/csrc/mw_cert.c) to Lean, and the code that writes the checked bytes to disk.

Register allocation, instruction selection, optimization and certificate generation are **not** trusted for memory safety on certified output. A bug there causes a rejected build.

**Inside Lean**

- The kernel, compiler and runtime, including native `bv_decide` evaluation.
- The machine models for [x86-64](../lean/MallowCert/Machine.lean), [ARM64](../lean/MallowCert/Arm64Machine.lean), [Wasm32](../lean/MallowCert/WasmMachine.lean) and [PTX](../lean/MallowCert/PtxMachine.lean). They must match real hardware.

**Outside Mallow**

- The assembler for `--emit gas`, the linker, the loader, the Wasm engine, `ptxas`, the CUDA driver, the OS and the hardware.

**In your code**

- `unsafe` procedures and blocks.
- `extern proc` implementations and any `ensures` they declare.
- `par for` executors, which must follow the [host contract](../tests/CONCURRENCY.md#host-contract).
- I/O completion. `<IoWait>` records that the host finished with a buffer. It does not wait.
- Callers, which must pass valid, disjoint memory and true lengths. `__mw_abi_*` symbols catch stale C headers at link time. In Blood that check is optional, and Rust has none.

## Reproduce it

```sh
./scripts/build.sh                              # builds Lean, runs all six audits, builds target/mallow
cat lean/MallowCert/*.lean | grep -c '^theorem '  # 448
cat lean/MallowCert/*.lean | grep -cE '^\s*(private |protected |@\[[^]]*\] ?)*theorem '  # 501
target/mallow check --deny-unsafe --certify-inproc --assumptions examples/find_byte.mlw
target/mallow build --deny-unsafe --emit elf examples/find_byte.mlw -o /tmp/find.o
(cd compiler && BLOOD_JOBS=2 blood test -k "Lang oracle")  # needs QEMU, Node and an NVIDIA GPU
```
