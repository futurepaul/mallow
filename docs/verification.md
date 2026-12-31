# What Mallow proves, and what it trusts

This is the ledger behind every safety claim in this repository. If another page says more than this one, this one wins.

It describes `7f48248` plus `build --allow-unsafe`. The counts and compiler behavior below were reproduced on a compiler built from that source. The FFmpeg result is quoted from its benchmark page.

**In one paragraph.** `mallow build` with `--emit elf`, `staticlib`, `macho`, `wasm` or `ptx` runs a Lean-verified checker, inside the compiler, on the exact output it is about to write. If the check fails, nothing is written. Lean proves memory safety on all four targets, return values for a subset of scalar x86-64 procedures, and that some GPU writes never collide. It does not prove that SIMD or floating-point results are right, that a GPU kernel is free of every data race, or that the front end understood your source.

## Target × property

- **P**: proved in Lean about the emitted artifact
- **R**: enforced by a runtime check whose presence Lean verifies
- **F**: checked only by the Blood front end
- **T**: tested only
- **—**: not provided

| Property | x86-64 ELF | ARM64 ELF / Mach-O | Wasm32 | PTX | `--emit gas` x86-64 / ARM64 |
| --- | :---: | :---: | :---: | :---: | :---: |
| Output matches the checked code | P | P | P | P¹ | —² |
| Loads and stores in bounds | P | P | R | P³ | F² |
| No writes to read-only memory | P | P | P | P | F² |
| No division fault | P | P | P / R | P | F² |
| Return address and saved registers | P | P | n/a | n/a | F² |
| Stack use is bounded | P | P | R | n/a | F² |
| Terminates | — | — | — | P⁴ | — |
| No two threads write the same bytes | F⁵ | F⁵ | n/a | P, partly⁶ | F⁵ |
| No thread reads what another writes | F⁵ | F⁵ | n/a | **—** | F⁵ |
| Buffer not reused during I/O | P⁷ | F | n/a | n/a | F |
| Scalar return value matches the IR | P⁸ / T | T | T | T | T |
| SIMD and float results match the source | T | T | T | T | T |
| A violated export `requires` traps | P⁸ / T | T | T | **—**⁹ | T |

1. This covers the PTX text. NVIDIA's `ptxas` and driver compile it afterwards and are trusted.
2. Lean first accepts an object built from the same code. The assembly printer and your assembler are trusted.
3. This holds if the host meets the [launch contract](#ptx).
4. Per workgroup, for all lanes, with matching barriers.
5. `par for` checks its worker and trusts the host executor to run disjoint chunks and join them.
6. Only for some stores and some launches. See [write races](#write-races).
7. The Blood verifier decides which globals stay in flight. Completion of the I/O is assumed.
8. For [eligible procedures](#return-values-on-x86-64) only. Everything else is tested.
9. See [`requires` at the boundary](#requires-at-the-boundary).

Every cell assumes the caller passes valid, disjoint regions and the CPU has the declared features. `unsafe` code is outside every cell. "Terminates —" is literal: an infinite loop certifies on x86-64.

Static libraries hold the same checked object. The archive around it is not checked.

## The theorems

| Scope | Theorem | What acceptance means |
| --- | --- | --- |
| x86-64 ELF64 | `checkObjectWithPolicy_status_sound` and `ObjectCorrespondence.export_safe` in [`Object.lean`](../lean/MallowCert/Object.lean) | These bytes encode this module. From any entry state that meets the policy, every export stays safe for any number of steps and within its stack bound. |
| x86-64 return values | `tvCheckProc_sound` in [`Tv.lean`](../lean/MallowCert/Tv.lean) | If the machine code returns, its result equals the value of the source IR expression. It returns only if the `requires` clauses hold and traps only if they don't. |
| Return values in the ELF | `checkX86Tv_sound` in [`TvFfi.lean`](../lean/MallowCert/TvFfi.lean) | The code validated above is the code in the checked ELF object. |
| ARM64 ELF64 and Mach-O | `arm64_checkObject_sound` in [`Arm64Object.lean`](../lean/MallowCert/Arm64Object.lean) | Every reachable state, including nested calls, can take a safe step or stops at an intended trap. Returns restore the frame. |
| Wasm32 | `checkWasmObject_sound` in [`WasmObject.lean`](../lean/MallowCert/WasmObject.lean) | The bytes are canonical and every function is well typed with safe accesses and divisions. This is a per-instruction result with step lemmas. There is no theorem over whole executions. |
| PTX workgroups | `ptx_certify_sound` in [`PtxCertify.lean`](../lean/MallowCert/PtxCertify.lean) | For one workgroup, accesses are in bounds, every lane terminates and barriers agree. |
| PTX writes | `certify_races`, `race_static_sound` and `race_sound` in [`PtxCertify.lean`](../lean/MallowCert/PtxCertify.lean) | See [write races](#write-races). |
| PTX warps | `ptx_warp_sound` in [`PtxCertify.lean`](../lean/MallowCert/PtxCertify.lean) | If one lane reaches `mma.sync`, `ldmatrix`, a shuffle or a vote, its warp is full and all 32 lanes reach the same one. |
| Ownership tables and traces | `certifyProtocol_sound` in [`ProtocolFfi.lean`](../lean/MallowCert/ProtocolFfi.lean) | In every state a writer is alone. Each listed trace is permitted and leaves nothing outstanding. |
| Calling conventions | `placeParams_no_overlap`, `placeParams_in_bounds` and others in [`Core/Abi.lean`](../lean/MallowCert/Core/Abi.lean) | Arguments never share a register or stack bytes, on SysV, Linux ARM64, Darwin ARM64 and Win64. |
| Scalar and layout rules | `MallowCert.Lang` in [`Lang.lean`](../lean/MallowCert/Lang.lean) | Laws for promotion, casts, shifts, integer operations and data layout |

**Not wired in yet.** The compiler's back ends do not use the tables from `Core/Abi.lean`. Tests compare them with Clang. No target's checker uses the shared bounds and memory proofs in [`Core/DiffGraph.lean`](../lean/MallowCert/Core/DiffGraph.lean) and [`Core/Caps.lean`](../lean/MallowCert/Core/Caps.lean) either. They are groundwork for [new ports](porting.md), and add nothing to the guarantees above.

### Blood code generated from Lean

`mw-gen-blood` writes five compiler modules from Lean definitions. `scripts/build.sh` fails if one is stale.

| Lean source | Generated Blood | Contents |
| --- | --- | --- |
| [`Mach.lean`](../lean/MallowCert/Mach.lean) | [`x86_mach_gen.blood`](../compiler/src/isa/x86_mach_gen.blood) | x86-64 instructions and encoder |
| [`Arm64Mach.lean`](../lean/MallowCert/Arm64Mach.lean) | [`arm64_mach_gen.blood`](../compiler/src/isa/arm64_mach_gen.blood) | ARM64 instructions and encoder |
| [`Lang.lean`](../lean/MallowCert/Lang.lean) | [`lang_gen.blood`](../compiler/src/ir/lang_gen.blood) | Scalar and layout rules |
| [`Protocol.lean`](../lean/MallowCert/Protocol.lean) | [`protocol_gen.blood`](../compiler/src/verify/protocol_gen.blood) | Ownership tables |
| [`Core/Abi.lean`](../lean/MallowCert/Core/Abi.lean) | [`abi_gen.blood`](../compiler/src/ir/abi_gen.blood) | C calling conventions |

### Counting theorems

The two counts below measure different things, so we never quote one without the other.

- **846 source declarations.** This counts every `theorem` written under `lean/MallowCert/`. Of these, 757 lines start with `theorem ` and the other 89 carry a modifier such as `private`.
- **11,124 audited environment theorems.** This also includes helper and equation theorems that Lean generates. It is a measure of audit coverage, not of how much we proved by hand. No theorem is counted by two audits.

| Audit | Environment theorems | Native `bv_decide` checks |
| --- | ---: | ---: |
| [x86-64](../lean/MallowCert/Audit.lean) | 4,589 | 96 |
| [PTX](../lean/MallowCert/PtxAudit.lean) | 1,953 | none allowed |
| [ARM64](../lean/MallowCert/Arm64Audit.lean) | 1,534 | none allowed |
| [Wasm32](../lean/MallowCert/WasmAudit.lean) | 916 | 4, also counted under x86-64 |
| [Translation validation](../lean/MallowCert/TvAudit.lean) | 823 | 101 |
| [Shared core](../lean/MallowCert/Core/CoreAudit.lean) | 695 | none allowed |
| [Language rules](../lean/MallowCert/LangAudit.lean) | 396 | 31 |
| [Ownership protocols](../lean/MallowCert/ProtocolAudit.lean) | 218 | none allowed |

**Axioms.** The audits fail the build on any axiom outside a fixed list. They allow Lean's standard `propext`, `Classical.choice` and `Quot.sound`. Four of them also allow closed `bv_decide` checks, where a SAT certificate is checked by compiled native code instead of the Lean kernel. There are 228 of these, and they add Lean's compiler to what you trust.

## Which commands call Lean

| Command | What you get |
| --- | --- |
| `build --emit elf`, `staticlib`, `macho`, `wasm`, `ptx` | Lean checks the emitted artifact. A rejection exits with `E0701` and writes nothing. |
| `build --emit elf --allow-unsafe` | Lean checks the safe procedures only. See [mixed objects](#mixed-objects-with---allow-unsafe). |
| `build --emit elf --emit-cert <file>` | Also saves the certificate for an x86-64 object. |
| `build --emit gas` | Lean checks the code, then the compiler prints assembly. On ARM64 it checks an ELF object built from the same code. The printer and assembler are trusted. |
| `build --emit asm` | A listing for reading, marked uncertified. GNU `as` rejects its header. |
| `verify <artifact> --against <src>` | Lean checks a file on disk against the policy of its source. It accepts ELF, Mach-O, Wasm and PTX, but not static libraries. |
| `verify … --cert <file>` | The same for x86-64, using a saved certificate. The certificate is not trusted. |
| `pack` | Builds a multi-tier library. Lean checks every kernel in it. |
| `check` | **The Blood front end only** |
| `check --certify-inproc` | The front end, then the check that `build` runs. No artifact is written. For x86-64 it also replays [ownership traces](#ownership). |
| `check --assumptions` | Lists every `unsafe` procedure and block, unresolved `extern proc`, host executor and I/O completion, plus GPU alignment preconditions |

`check` passing does not mean `build` will. In particular, Lean's ARM64 checker still rejects some simple safe code that its x86-64 checker accepts, such as reading `s[0]` after `requires s.len > 0`.

**Unsafe code.** Object output refuses it by default, and `--deny-unsafe` refuses it everywhere. Only x86-64 has `--allow-unsafe`. Passing both flags is a usage error.

### Mixed objects with `--allow-unsafe`

`build --allow-unsafe` writes an x86-64 ELF object or static library that holds safe and unsafe procedures.

1. Lean checks an object with only the safe procedures. If it rejects any, no file is written.
2. The compiler appends the unsafe procedures, then confirms that every checked byte, symbol and relocation is unchanged. That comparison is Blood code, not a Lean theorem.
3. The build prints what Lean certified and lists every procedure it did not.

Know what you are getting:

- **Unsafe code can break the safe code beside it.** The proofs assume it follows the SysV ABI and stays out of memory it wasn't given.
- **Its bytes are tested, not proved.** Tests compare the raw encoder with GNU `as`. It refuses any raw instruction it does not know, including SIMD and lines that name a parameter. `--emit gas` leaves those to GNU `as`.
- **Safe procedures cannot call unsafe ones.** Call the wrapper from your host language or from another unsafe procedure.
- **`mallow verify` refuses the result,** and `--emit-cert` refuses to describe it.

## Limits by target

### Return values on x86-64

`--emit elf` translates each eligible procedure's IR into a value graph and proves that the machine code returns the same value.

- **Eligible:** integer and `bool` procedures without loops. They may use arithmetic, casts, branches, `select`, integer `min` and `max`, and `u64` or `i64` stack slots. On exports, `requires` clauses may compare integer parameters and constants.
- **Not eligible:** anything that loads or stores through a buffer, loops, calls another procedure, uses SIMD or floating point, or has a `requires` clause about a length. Most kernels in [`pkg/`](../pkg/README.md) fall here.
- **Skipping is silent.** The build output does not say which procedures were validated.
- **The starting point is the IR.** [`tv_wire.blood`](../compiler/src/verify/tv_wire.blood) builds the graph and is trusted. Parsing, expansion and lowering are not covered.

The x86-64 model treats SIMD results as arbitrary values. That is enough to prove memory safety, and it is why Lean says nothing about whether a SIMD kernel computes the right answer.

### Floating point on x86-64

This behavior is tested, not proved. Plain `target x86_64;` uses SSE2 for `f32` and `f64` and follows the SysV ABI. Under the default MXCSR, dividing by zero gives a signed infinity or NaN. Unordered comparisons are false except `!=`. `min` and `max` return the second operand on ties or NaN, and casts to integers truncate toward zero. See the [procedures](../tests/scalar_float/scalar.mlw) and [C tests](../tests/scalar_float/oracle.c).

### Wasm32

Mallow emits a bounds check before every scalar and vector memory access, and Lean verifies that the check is there. Out-of-bounds accesses trap. This is safe, but it is not free, so "zero bounds checks" does not apply to Wasm.

### PTX

The proof assumes the host launches the kernel correctly:

- Every buffer has its true length, starts on a 16-byte boundary and fits in the address space.
- Writable buffers do not overlap any other buffer.
- Buffer lengths satisfy the kernel's `requires` clauses.
- The PTX you load is the PTX that was checked.

The compiler lists vector-accessed buffers as `requires_align16` in the PTX header and in `check --assumptions`. The launcher has to enforce it.

#### Write races

**A certified kernel can still have a data race.** Lean compares non-atomic global stores from different invocations of one dispatch, and accepts a kernel in one of two cases:

1. **The indices keep the stores apart** for every legal launch of up to three workgroups. Lean proves that no two invocations write a common byte in those launches.
2. **They don't always, but some launch works.** For each reachable store, Lean finds one legal launch without write races. Your own launch may still race.

Neither case covers:

- **More than three workgroups.** `race_static_sound` and `race_sound` can cover a particular launch, but the compiler does not run that check for you.
- **Stores at an index loaded from memory,** such as `out[ix[i]] = v`, or bounded by a loaded value. Lean makes no claim about the buffers they write.
- **A load racing a store.** Lean accepts a kernel that runs `out[i] = out[i + 1]` in every invocation.
- **Workgroup shared memory.** Only stores to global buffers are compared.
- **Separate dispatches.** The host has to order them.

For example, Lean rejects the first kernel below. It accepts the second, which never reads its group number and is race-free only with one workgroup.

```text
gpu proc rejected(out: mut buffer<u32>) workgroup(64) {
  if out.len > 0 { out[0] = local_id.x; }
}

gpu proc one_group_only(out: mut buffer<u32>) workgroup(64) {
  lease i: u32 = local_id.x;
  if u64(i) < out.len { out[i] = 1; }
}
```

#### Tensor Cores

INT8 `mma.sync`, `ldmatrix` and 16-byte shared loads are certified. Lean proves that whole warps reach the collective instructions together, and that shared loads are aligned and in bounds. It treats the matrix product as an arbitrary value. A live GPU test compares products with a CPU model.

### `requires` at the boundary

A violated `requires` on a safe export stops the program instead of running the body.

| Target | What happens |
| --- | --- |
| x86-64 | `ud2`. For [eligible procedures](#return-values-on-x86-64), Lean proves it traps on exactly the violating inputs. |
| ARM64 | `brk #1` |
| Wasm32 | `unreachable` |
| PTX | **Nothing.** Buffer-length clauses become part of the launch contract. Scalar clauses are neither checked nor listed by `check --assumptions`. |

An `unsafe` export has no such guard. The bindings can catch the mistake earlier and name it:

- **C:** the `mw_` wrappers use `assert`, or your own `MW_REQUIRES`. Defining `NDEBUG` removes the assert, but the kernel still traps.
- **Rust:** the safe wrappers use `assert!`.
- **Blood:** the `checked_` wrappers carry the `requires` clause. Calling the service directly skips them.

### Ownership

The front end checks `own<T>`, `shared<T>`, channels and pool slots on every build. The tables that say who may touch what come from [`Protocol.lean`](../lean/MallowCert/Protocol.lean), where they are proved exclusive.

`check --certify-inproc` for x86-64 goes further. It sends Lean an `MWPR1` certificate with your declared protocols and the traces found in your code. Lean replays each one. `build` does not do this. In both cases, [`own.blood`](../compiler/src/verify/own.blood) turns your program into traces, and it is trusted to find every path.

## Tested, not proved

| Evidence | What it covers |
| --- | --- |
| [Four-target oracle](../compiler/src/ir/lang_oracle_tests.blood) | 95,232 comparisons with Lean's scalar rules: 93 integer probes × 256 input pairs × 4 targets. x86-64 runs natively, ARM64 under QEMU, Wasm32 in Node and PTX on an NVIDIA GPU. It includes no SIMD or floating-point operations. |
| [Guard pages](../tests/csrc/masked_guard_test.c) | 520 AVX-512 masked calls at lengths 0–129 against `PROT_NONE` pages, with exact output comparison |
| [Scalar floats](../tests/scalar_float/oracle.c) | x86-64 `f32` and `f64` results compared with C |
| [Tensor Cores](../compiler/src/emit/ptx_cert_tests.blood) | INT8 matrix products on an NVIDIA GPU compared with a CPU model |
| [Raw assembly](../compiler/src/emit/elf_x86_tests.blood) | `--allow-unsafe` bytes compared with GNU `as`, plus a native `getpid` |
| [FFmpeg `checkasm`](../benchmarks/ffmpeg_checkasm/README.md) | 22/22 checks on each of three seeds, for eight kernels |

**Laws.** `mallow check` prints `proved by LRAT` for a `law … equiv` it can prove. Otherwise it fails with `E0205`. With `--allow-sampled` it tests sample inputs instead and warns `sampled only, not proved`. The LRAT and Farkas checkers are Blood code, not Lean.

## Shipped packages

The six [`pkg/`](../pkg/README.md) libraries ship machine code that Lean accepted, written as bytes in `vendor/*.S` by `mallow pack --vendor`. They no longer ship compiler assembly.

At `7f48248`:

- **40 of the 42 package kernels pass Lean.** [`blur_base.mlw`](../pkg/blur/blur_base.mlw) and [`blur_avx512.mlw`](../pkg/blur/blur_avx512.mlw) are rejected with an unproven index bound, so `pkg/blur/build_pack.sh` fails. An earlier compiler packed their vendored bytes, and this one cannot confirm them. The front end still accepts both.
- **The other five packages reproduce.** Each `build_pack.sh` rebuilds its kernels and finds the vendored machine code unchanged.
- **Your assembler is trusted** to turn the `.S` bytes into an object. `mallow verify` does not read `.S` files.
- **CPU dispatch is generated, not proved.** `vendor/*_pack_dispatch.c` tests CPU features with CPUID and XGETBV.
- **GPU launchers and `vendor/api.c` are handwritten and trusted.** The launchers check 16-byte alignment. They have to meet the rest of the [launch contract](#ptx) too.

## Trusted computing base

**Inside the compiler**

- The parser, macro expansion and lowering, which decide what your source means.
- Policy extraction, which states what callers may assume. [`mach_policy.blood`](../compiler/src/verify/mach_policy.blood) builds one source policy for all four targets.
- The ownership analysis in [`own.blood`](../compiler/src/verify/own.blood).
- The [C bridge](../compiler/csrc/mw_cert.c) to Lean, and the code that writes the checked bytes to disk or into an archive.
- With `--allow-unsafe`, the raw encoder and the step that joins safe and unsafe code, in [`elf_x86.blood`](../compiler/src/emit/elf_x86.blood).

Register allocation, instruction selection, optimization and certificate generation are **not** trusted for memory safety on certified output. A bug there causes a rejected build.

**Inside Lean**

- The kernel, compiler and runtime, including native `bv_decide` evaluation.
- The machine models for [x86-64](../lean/MallowCert/Machine.lean), [ARM64](../lean/MallowCert/Arm64Machine.lean), [Wasm32](../lean/MallowCert/WasmMachine.lean) and [PTX](../lean/MallowCert/PtxMachine.lean). They must match real hardware.

**Outside Mallow**

- The assembler for `--emit gas` and vendored `.S` files, the linker, the loader, the Wasm engine, `ptxas`, the CUDA driver, the OS and the hardware.

**In your code**

- `unsafe` procedures and blocks.
- `extern proc` implementations and any `ensures` they declare.
- `par for` executors, which must follow the [host contract](../tests/CONCURRENCY.md#host-contract).
- I/O completion. `<IoWait>` records that the host finished with a buffer. It does not wait.
- GPU launchers, which must follow the [launch contract](#ptx).
- Callers, which must pass valid, disjoint memory and true lengths. `__mw_abi_*` symbols catch stale C headers at link time. In Blood that check is optional, and Rust has only a fingerprint constant to compare.

## Reproduce it

```sh
./scripts/build.sh                              # builds Lean, runs all eight audits, builds target/mallow
grep -rh '^theorem ' lean/MallowCert | wc -l    # 757
grep -rhE '^\s*(private |protected |@\[[^]]*\] ?)*theorem ' lean/MallowCert | wc -l  # 846
target/mallow check --deny-unsafe --certify-inproc --assumptions examples/find_byte.mlw
target/mallow build --deny-unsafe --emit elf examples/find_byte.mlw -o /tmp/find.o
target/mallow verify /tmp/find.o --against examples/find_byte.mlw
for p in pkg/*/build_pack.sh; do "$p" || echo "FAILED $p"; done  # pkg/blur fails today
(cd compiler && BLOOD_JOBS=2 blood test -k "Lang oracle")  # needs QEMU, Node and an NVIDIA GPU
```
