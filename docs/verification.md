# What Mallow proves, and what it trusts

This is the ledger behind every safety claim in this repository. If another page says more than this one, this one wins.

It describes the Wave 6 compiler on `main`. The counts and compiler behavior below were reproduced directly on this tree. Results from the live GPU, Apple and FFmpeg tests are quoted from the pages they link to.

**In one paragraph.** `mallow build` runs a Lean-verified checker, inside the compiler, on the exact output it is about to write. That holds for `elf`, `staticlib`, `macho`, `wasm`, `ptx`, `spv`, `metal` and `wgsl`. If the check fails, nothing is written. Lean proves memory safety on every one of them, return values for a subset of scalar x86-64 procedures, termination for x86-64 procedures marked `bounded(fuel)`, and that some PTX writes never collide. It does not prove that SIMD or floating-point results are right, that a GPU kernel is free of every data race, or that the front end understood your source.

## Target × property

- **P**: proved in Lean about the emitted artifact
- **R**: enforced by a runtime check whose presence Lean verifies
- **F**: checked only by the Blood front end
- **T**: tested only
- **—**: not provided

### CPU and Wasm

| Property | x86-64 ELF | ARM64 ELF / Mach-O | Wasm32 | `--emit gas` x86-64 / ARM64 |
| --- | :---: | :---: | :---: | :---: |
| Output matches the checked code | P | P | P | —² |
| Loads and stores in bounds | P | P | R | F² |
| No writes to read-only memory | P | P | P | F² |
| No division fault | P | P | P / R | F² |
| Return address and saved registers | P | P | n/a | F² |
| Stack use is bounded | P | P | R | F² |
| Terminates | P with `bounded(fuel)`, else —¹⁰ | — | — | — |
| No two threads write the same bytes | F⁵ | n/a | n/a | F⁵ |
| No thread reads what another writes | F⁵ | n/a | n/a | F⁵ |
| Buffer not reused during I/O | P⁷ | F | n/a | F |
| Scalar return value matches the IR | P⁸ / T | T | T | T |
| SIMD and float results match the source | T | T | T | T |
| A violated export `requires` traps | P⁸ / T | T | T | T |

### GPU

| Property | PTX | SPIR-V | Metal MSL | WGSL |
| --- | :---: | :---: | :---: | :---: |
| Output matches the checked code | P¹ (text) | P¹ (binary) | P¹ (text) | P¹ (text) |
| Loads and stores in bounds | P³ | P³ | P³ | P³ |
| No writes to read-only memory | P | P | P | P |
| No division fault | P | n/a¹¹ | n/a¹¹ | n/a¹¹ |
| Terminates, with matching barriers | P⁴ | P⁴ | P⁴ | P⁴ |
| No two invocations write the same bytes | P, partly⁶ | **—** | **—** | **—** |
| No invocation reads what another writes | **—** | **—** | **—** | **—** |
| Results match the source | T | T | T | T¹² |
| A violated `requires` traps | **—**⁹ | **—**⁹ | **—**⁹ | **—**⁹ |

1. The GPU driver, `ptxas`, Apple's compiler or the browser compiles this output afterwards, and is trusted.
2. Lean first accepts an object built from the same code. The assembly printer and your assembler are trusted.
3. This holds if the host meets the launch contract for [PTX](#ptx) or the [other formats](#spir-v-metal-and-wgsl).
4. For each workgroup, for all lanes.
5. `par for`, which only x86-64 has, checks its worker and trusts the host executor to run disjoint chunks and join them.
6. Only for some stores and some launches. See [write races](#write-races).
7. The Blood verifier decides which globals stay in flight. Completion of the I/O is assumed.
8. For [eligible procedures](#return-values-on-x86-64) only. Everything else is tested.
9. See [`requires` at the boundary](#requires-at-the-boundary).
10. See [bounded execution](#bounded-and-hermetic-guests).
11. These formats refuse integer division.
12. The WGSL text is validated by Naga; [`pkg/paint`](../pkg/paint/README.md) also translates its certified WGSL shader via Naga→SPIR-V and verifies 0-bit-diff execution on Vulkan 1.4 (RTX 5070 Ti). Browser WebGPU runtime execution is not yet automated.

Every cell assumes the caller passes valid, disjoint regions and the CPU has the declared features. `unsafe` code is outside every cell. "Terminates —" is literal: an infinite loop certifies on x86-64, ARM64 and Wasm32.

Static libraries hold the same checked object. The archive around it is not checked.

## The theorems

| Scope | Theorem | What acceptance means |
| --- | --- | --- |
| x86-64 ELF64 | `checkObjectWithPolicy_status_sound` and `ObjectCorrespondence.export_safe` in [`Object.lean`](../lean/MallowCert/Object.lean) | These bytes encode this module. From any entry state that meets the policy, every export stays safe for any number of steps and within its stack bound. |
| x86-64 return values | `tvCheckProc_sound` in [`Tv.lean`](../lean/MallowCert/Tv.lean) | If the machine code returns, its result equals the value of the source IR expression. It returns only if the `requires` clauses hold and traps only if they don't. |
| Return values in the ELF | `checkX86Tv_sound` in [`TvFfi.lean`](../lean/MallowCert/TvFfi.lean) | The code validated above is the code in the checked ELF object. |
| x86-64 termination | `bounded_export_terminates` in [`Object.lean`](../lean/MallowCert/Object.lean), from `bounded_fuel_terminates` in [`X86/Sound.lean`](../lean/MallowCert/X86/Sound.lean) | An export marked `bounded(fuel)` returns within `(fuel + 1) × instructions` steps, with no fault or trap. |
| x86-64 hermetic guests | `hermetic_policy_sound` in [`Object.lean`](../lean/MallowCert/Object.lean) | No imports, I/O, unsafe code or writable globals. Every write lands in a writable argument or the guest's own stack. |
| ARM64 ELF64 and Mach-O | `arm64_checkObject_sound` in [`Arm64Object.lean`](../lean/MallowCert/Arm64Object.lean) | Every reachable state, including nested calls, can take a safe step or stops at an intended trap. Returns restore the frame. |
| Wasm32 | `checkWasmObject_sound` and `wasm_export_safe` in [`WasmObject.lean`](../lean/MallowCert/WasmObject.lean) | The bytes are canonical, every function is well typed, and whole-execution big-step safety holds across structured branches, nested calls, frame restoration, memory permissions, read-only byte preservation and explicit traps. |
| PTX workgroups | `ptx_certify_sound` in [`Ptx/Sound.lean`](../lean/MallowCert/Ptx/Sound.lean) | For one workgroup, accesses are in bounds, every lane terminates and barriers agree. |
| PTX writes | `certify_races`, `race_static_sound` and `race_sound` in [`Ptx/Sound.lean`](../lean/MallowCert/Ptx/Sound.lean) | See [write races](#write-races). |
| One PTX launch | `checkPtxLaunch_sound` in [`PtxFfi.lean`](../lean/MallowCert/PtxFfi.lean) | This grid, with these buffers and scalars, meets the launch contract and has no write races. |
| PTX warps | `ptx_warp_sound` in [`Ptx/Sound.lean`](../lean/MallowCert/Ptx/Sound.lean) | If one lane reaches `mma.sync`, `ldmatrix`, a shuffle or a vote, its warp is full and all 32 lanes reach the same one. |
| SPIR-V, Metal and WGSL | `spirv_checkObject_sound`, `metal_checkObject_sound` and `wgsl_checkObject_sound` in [`Spirv/Object.lean`](../lean/MallowCert/Spirv/Object.lean), [`Metal/Object.lean`](../lean/MallowCert/Metal/Object.lean) and [`Wgsl/Object.lean`](../lean/MallowCert/Wgsl/Object.lean) | The output decodes to the checked kernel. For one workgroup, accesses are in bounds, read-only buffers don't change, barriers agree and every lane terminates. |
| Ownership tables and traces | `certifyProtocol_sound` in [`ProtocolFfi.lean`](../lean/MallowCert/ProtocolFfi.lean) | In every state a writer is alone. Each listed trace is permitted and leaves nothing outstanding. |
| Calling conventions | `placeParams_no_overlap`, `placeParams_in_bounds` and others in [`Core/Abi.lean`](../lean/MallowCert/Core/Abi.lean) | Arguments never share a register or stack bytes, on SysV, Linux ARM64, Darwin ARM64 and Win64. |
| Scalar and layout rules | `MallowCert.Lang` in [`Lang.lean`](../lean/MallowCert/Lang.lean) | Laws for promotion, casts, shifts, integer operations and data layout |

**Shared by several targets.** The x86-64 and ARM64 back ends place arguments with the tables from `Core/Abi.lean`. The x86-64 and ARM64 checkers share the memory rules in [`Core/Caps.lean`](../lean/MallowCert/Core/Caps.lean), and with SPIR-V the bounds proofs in [`Core/DiffGraph.lean`](../lean/MallowCert/Core/DiffGraph.lean). `Core/Abi.lean` also describes Windows x64, but no back end writes Windows objects. [New ports](porting.md) start from these files.

### Blood code generated from Lean

`mw-gen-blood` writes five compiler modules from Lean definitions. `scripts/build.sh` fails if one is stale.

| Lean source | Generated Blood | Contents |
| --- | --- | --- |
| [`Mach.lean`](../lean/MallowCert/Mach.lean) + [`Object.lean`](../lean/MallowCert/Object.lean) | [`x86_mach_gen.blood`](../compiler/src/isa/x86_mach_gen.blood) | x86-64 instructions, wire schema and safe binary encoder |
| [`Arm64Mach.lean`](../lean/MallowCert/Arm64Mach.lean) | [`arm64_mach_gen.blood`](../compiler/src/isa/arm64_mach_gen.blood) | ARM64 instructions and encoder |
| [`Lang.lean`](../lean/MallowCert/Lang.lean) | [`lang_gen.blood`](../compiler/src/ir/lang_gen.blood) | Scalar and layout rules |
| [`Protocol.lean`](../lean/MallowCert/Protocol.lean) | [`protocol_gen.blood`](../compiler/src/verify/protocol_gen.blood) | Ownership tables |
| [`Core/Abi.lean`](../lean/MallowCert/Core/Abi.lean) | [`abi_gen.blood`](../compiler/src/ir/abi_gen.blood) | C calling conventions |

### Counting theorems

The two counts below measure different things, so we never quote one without the other.

- **1,075 source declarations.** This counts every `theorem` written under `lean/MallowCert/`. Of these, 959 lines start with `theorem ` and the other 116 carry an attribute or modifier such as `@[simp]` or `private`.
- **15,617 audited environment theorems.** This also includes helper and equation theorems that Lean generates. It is a measure of audit coverage, not of how much we proved by hand. No theorem is counted by two audits.

| Audit | Environment theorems | Native `bv_decide` checks |
| --- | ---: | ---: |
| [x86-64](../lean/MallowCert/Audit.lean) | 7,035 | 127 |
| [ARM64](../lean/MallowCert/Arm64Audit.lean) | 2,268 | none allowed |
| [PTX](../lean/MallowCert/PtxAudit.lean) | 2,054 | none allowed |
| [Wasm32](../lean/MallowCert/WasmAudit.lean) | 1,431 | 4, also counted under x86-64 |
| [Translation validation](../lean/MallowCert/TvAudit.lean) | 823 | 101 |
| [Shared core](../lean/MallowCert/Core/CoreAudit.lean) | 695 | none allowed |
| [SPIR-V](../lean/MallowCert/Spirv/Audit.lean) | 576 | none allowed |
| [Language rules](../lean/MallowCert/LangAudit.lean) | 396 | 31 |
| [Ownership protocols](../lean/MallowCert/ProtocolAudit.lean) | 218 | none allowed |
| [Metal](../lean/MallowCert/Metal/Audit.lean) | 93 | none allowed |
| [WGSL](../lean/MallowCert/Wgsl/Audit.lean) | 28 | none allowed |
| **11 audits** | **15,617** | **259** |

**Axioms.** The audits fail the build on any axiom outside a fixed list. They allow Lean's standard `propext`, `Classical.choice` and `Quot.sound`. Four of them also allow closed `bv_decide` checks, where a SAT certificate is checked by compiled native code instead of the Lean kernel. There are 259 of these, and they add Lean's compiler to what you trust.

## Which commands call Lean

| Command | What you get |
| --- | --- |
| `build --emit elf`, `staticlib`, `macho`, `wasm`, `ptx`, `spv`, `metal`, `wgsl` | Lean checks the emitted artifact. A rejection exits with `E0701` and writes nothing. |
| `build --hermetic` | The same for an x86-64 guest, plus the [hermetic rules](#bounded-and-hermetic-guests). |
| `build --allow-unsafe` | Lean checks the safe procedures only. See [mixed objects](#mixed-objects-with---allow-unsafe). |
| `build --emit elf --emit-cert <file>` | Also saves the certificate for an x86-64 object. |
| `build --emit gas` | Lean checks the code, then the compiler prints assembly. On ARM64 it checks an ELF object built from the same code. The printer and assembler are trusted. |
| `build --emit asm` | A listing for reading, marked uncertified. GNU `as` rejects its header. |
| `verify <artifact> --against <src>` | Lean checks a file on disk against the policy of its source. It accepts ELF, Mach-O, Wasm and PTX, but not static libraries, SPIR-V, Metal or WGSL. |
| `verify … --cert <file>` | The same for x86-64, using a saved certificate. The certificate is not trusted. |
| `verify k.ptx … --launch <file>` | The same for PTX, plus [one exact launch](#write-races). |
| `pack` | Builds a multi-tier library. Lean checks every kernel in it. |
| `check` | **The Blood front end only** |
| `check --certify-inproc` | The front end, then the check that `build` runs. No artifact is written. For x86-64 it also replays [ownership traces](#ownership). |
| `check --assumptions` | Lists every `unsafe` procedure and block, unresolved `extern proc`, host executor and I/O completion, plus GPU alignment preconditions. It does not list the rest of the [launch contract](#ptx). |

`check` passing does not mean `build` will. For example, Lean's ARM64 checker rejects `t[j & 255]` after `requires t.len >= 256`, which its x86-64 checker accepts.

**Unsafe code.** Object output refuses it by default, and `--deny-unsafe` refuses it everywhere. `--allow-unsafe` works for x86-64 ELF, ARM64 ELF and Mach-O, and static libraries. Passing both flags is a usage error.

### Mixed objects with `--allow-unsafe`

`build --allow-unsafe` writes an x86-64 or ARM64 object or static library that holds safe and unsafe procedures.

1. Lean checks an object with only the safe procedures. If it rejects any, no file is written.
2. The compiler appends the unsafe procedures, then confirms that every checked byte, symbol and relocation is unchanged. That comparison is Blood code, not a Lean theorem.
3. The build prints what Lean certified and lists every procedure it did not.

Know what you are getting:

- **Unsafe code can break the safe code beside it.** The proofs assume it follows the platform's C ABI and stays out of memory it wasn't given.
- **Its bytes are tested, not proved.** Tests compare the raw encoder with GNU `as` on x86-64 and with Clang on ARM64. It refuses any raw instruction it does not know, including SIMD and lines that name a parameter. `--emit gas` leaves those to your assembler.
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

### Bounded and hermetic guests

Both are x86-64 only, and both are for code you did not write.

- **`bounded(fuel)`** charges one unit of a `u64` argument for each loop iteration and returns 0 when it runs out. Lean proves the bound on the machine code of the ELF file. The procedure must be a leaf without unsafe code, I/O, `requires` or `ensures`.
- **`--hermetic`** refuses writable globals, externs, I/O and unsafe code, in the front end and again in Lean. It does not limit time.
- **Neither is a process sandbox.** [`pkg/jit`](../pkg/jit/README.md) runs such guests under seccomp. Its default pre-mapped slot mode (`build_zero_exec_filter`) forbids **all** `PROT_EXEC` mappings after lockdown, even when the tab holds writable `memfd`s (such as shared pixel buffers); its legacy `build_filter` mode still requires closing all writable file descriptors first.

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

- **More than three workgroups,** unless you ask. `mallow verify k.ptx --against k.mlw --launch grid.ptl1` checks one launch of any size, given as its number of workgroups, buffer addresses and lengths, and scalars. It accepts only launches with no write races, and refuses kernels with atomics or with indices loaded from memory.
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

### SPIR-V, Metal and WGSL

These formats accept a smaller language than PTX: one kernel, storage buffers of `u32` and `f32`, workgroup arrays, barriers and five atomics. [The skill lists the rules](../skills/mallow/references/targets.md#portable-gpu-subset).

- **No write-race check.** All three accept a kernel in which every invocation writes `out[0]`. Build the same source with `--emit ptx` to have Lean look for races.
- **Floating-point results are arbitrary values** in the models, as on PTX.
- **The host contract** is the same as for PTX: true lengths, separate writable buffers and the kernel's `requires` clauses. Metal hosts also pass each buffer length as a constant and must dispatch whole threadgroups.
- **`mallow verify` can't read these files.** Lean checks them once, when they are built.

### `requires` at the boundary

A violated `requires` on a safe export stops the program instead of running the body.

| Target | What happens |
| --- | --- |
| x86-64 | `ud2`. For [eligible procedures](#return-values-on-x86-64), Lean proves it traps on exactly the violating inputs. |
| ARM64 | `brk #1` |
| Wasm32 | `unreachable` |
| GPU formats | **Nothing.** Buffer-length clauses become part of the launch contract. Scalar clauses are neither checked nor listed by `check --assumptions`. |

An `unsafe` export has no such guard. The bindings can catch the mistake earlier and name it:

- **C:** the `mw_` wrappers use `assert`, or your own `MW_REQUIRES`. Defining `NDEBUG` removes the assert, but the kernel still traps.
- **Rust:** the safe wrappers use `assert!`.
- **Blood:** the `checked_` wrappers carry the `requires` clause. Calling the service directly skips them.

### Ownership

**Nothing that uses handles builds yet.** No back end lowers `own<T>`, `shared<T>` or channels, so `check` and `build` stop at `E0301`. The rest of this section describes the checker that is waiting for them.

The front end checks `own<T>`, `shared<T>`, channels and pool slots. The tables that say who may touch what come from [`Protocol.lean`](../lean/MallowCert/Protocol.lean), where they are proved exclusive.

`check --certify-inproc` for x86-64 goes further. It sends Lean an `MWPR1` certificate with your declared protocols and the traces found in your code. Lean replays each one. `build` does not do this. In both cases, [`own.blood`](../compiler/src/verify/own.blood) turns your program into traces, and it is trusted to find every path.

## Tested, not proved

| Evidence | What it covers |
| --- | --- |
| [Four-target oracle](../compiler/src/ir/lang_oracle_tests.blood) | 95,232 comparisons with Lean's scalar rules: 93 integer probes × 256 input pairs × 4 targets. x86-64 runs natively, ARM64 under QEMU, Wasm32 in Node and PTX on an NVIDIA GPU. It includes no SIMD or floating-point operations. |
| [Guard pages](../tests/csrc/masked_guard_test.c) | 520 AVX-512 masked calls at lengths 0–129 against `PROT_NONE` pages, with exact output comparison |
| [Scalar floats](../tests/scalar_float/oracle.c) | x86-64 `f32` and `f64` results compared with C |
| [Tensor Cores](../compiler/src/emit/ptx_cert_tests.blood) | INT8 matrix products on an NVIDIA GPU compared with a CPU model |
| [Live Vulkan](../compiler/src/emit/spirv_tests.blood) | Nine SPIR-V kernels pass `spirv-val`. Five run on an RTX 5070 Ti under Vulkan 1.4 and match the CPU, with the bytes around each buffer unchanged. |
| [Live Metal](../compiler/src/emit/metal_tests.blood) | Five kernels run on an Apple M4 Pro GPU and match bit for bit |
| [WGSL](../compiler/src/emit/wgsl_tests.blood) & [`pkg/paint`](../pkg/paint/README.md) | Nine shaders pass Naga; `pkg/paint`'s WGSL shader also compiles via Naga→SPIR-V and matches all 8 other targets 0-bit-diff on Vulkan 1.4 (RTX 5070 Ti). |
| [Calling conventions](../compiler/src/ir/abi_gen_tests.blood) | Where Lean's tables put arguments compared with Clang for Linux, macOS and Windows |
| Raw assembly, [x86-64](../compiler/src/emit/elf_x86_tests.blood) and [ARM64](../compiler/src/emit/arm64_obj_tests.blood) | `--allow-unsafe` bytes compared with GNU `as` and Clang, plus a native `getpid` |
| [FFmpeg `checkasm`](../benchmarks/ffmpeg_checkasm/README.md) | 22/22 checks on each of three seeds, for eight kernels |

**Laws.** `mallow check` prints `proved by LRAT` for a `law … equiv` it can prove. Otherwise it fails with `E0205`. With `--allow-sampled` it tests sample inputs instead and warns `sampled only, not proved`. The LRAT and Farkas checkers are Blood code, not Lean.

## Shipped packages

The seven [`pkg/`](../pkg/README.md) libraries ship machine code that Lean accepted, written as bytes in `vendor/*.S` by `mallow pack --vendor`. They no longer ship compiler assembly.

- **All package kernels pass Lean and reproduce bit-for-bit.** `tests/smoke.sh` rebuilds every kernel offline through in-process Lean, runs each `pkg/*/build_pack.sh` (including `pkg/paint`), verifies every vendored `.S` and `.ptx` matches fresh output, runs all 7 guard-page suites, and executes all 43 workspace Blood tests.
- **Your assembler is trusted** to turn the `.S` bytes into an object. `mallow verify` does not read `.S` files.
- **CPU dispatch is generated, not proved.** `vendor/*_pack_dispatch.c` tests CPU features with CPUID and XGETBV.
- **GPU launchers and `vendor/api.c` are handwritten and trusted.** The launchers check 16-byte alignment. They have to meet the rest of the [launch contract](#ptx) too.

## Trusted computing base

**Inside the compiler**

- The parser, macro expansion and lowering, which decide what your source means.
- Policy extraction, which states what callers may assume. [`mach_policy.blood`](../compiler/src/verify/mach_policy.blood) builds one source policy for every target.
- The ownership analysis in [`own.blood`](../compiler/src/verify/own.blood).
- The [C bridge](../compiler/csrc/mw_cert.c) to Lean, and the code that writes the checked bytes to disk or into an archive.
- With `--allow-unsafe`, the raw encoder and the step that joins safe and unsafe code, in [`elf_x86.blood`](../compiler/src/emit/elf_x86.blood).

Register allocation, instruction selection, optimization and certificate generation are **not** trusted for memory safety on certified output. A bug there causes a rejected build.

**Inside Lean**

- The kernel, compiler and runtime, including native `bv_decide` evaluation.
- The machine models for [x86-64](../lean/MallowCert/Machine.lean), [ARM64](../lean/MallowCert/Arm64Machine.lean), [Wasm32](../lean/MallowCert/WasmMachine.lean), [PTX](../lean/MallowCert/PtxMachine.lean), [SPIR-V](../lean/MallowCert/Spirv/Machine.lean), [Metal](../lean/MallowCert/Metal/Machine.lean) and [WGSL](../lean/MallowCert/Wgsl/Machine.lean). They must match real hardware.

**Outside Mallow**

- The assembler for `--emit gas` and vendored `.S` files, the linker, the loader, the Wasm engine, `ptxas`, the CUDA and Vulkan drivers, Apple's Metal compiler, the WebGPU implementation, the OS and the hardware.

**In your code**

- `unsafe` procedures and blocks.
- `extern proc` implementations and any `ensures` they declare.
- `par for` executors, which must follow the [host contract](../tests/CONCURRENCY.md#host-contract).
- I/O completion. The source records that the host finished with a buffer. Nothing waits for it.
- GPU launchers, which must follow the [launch contract](#ptx).
- Callers, which must pass valid, disjoint memory and true lengths. `__mw_abi_*` symbols catch stale C headers at link time. In Blood that check is optional, and Rust has only a fingerprint constant to compare.

## Reproduce it

```sh
./scripts/build.sh                              # builds Lean, runs all 11 audits, builds target/mallow
grep -rh '^theorem ' lean/MallowCert | wc -l    # 897
grep -rhE '^\s*(private |protected |@\[[^]]*\] ?)*theorem ' lean/MallowCert | wc -l  # 1005
target/mallow check --deny-unsafe --certify-inproc --assumptions examples/find_byte.mlw
target/mallow build --deny-unsafe --emit elf examples/find_byte.mlw -o /tmp/find.o
target/mallow verify /tmp/find.o --against examples/find_byte.mlw
bash tests/smoke.sh target/mallow               # all 42 pkg kernels, 6 guard suites, workspace tests
(cd compiler && BLOOD_JOBS=2 blood test -k "Lang oracle")  # needs QEMU, Node and an NVIDIA GPU
```
