# What Mallow proves, and what it trusts

This is the ledger behind every safety claim in this repository. If another page says more than this one, this one wins.

This page describes [`main`](status.md#what-shipped-on-main), including work since the v0.2.0 binary release. `mallow build --deny-unsafe` runs the compiled Lean checker before writing an object, Wasm module, PTX, SPIR-V, Metal or WGSL. A rejection writes nothing. Static libraries contain checked objects.

**There are three distinct claims.** Safety holds under the caller contract. [Translation validation](#translation-validation-cfg-tv-and-return-values) checks eligible code against the compiler's intermediate representation (IR). Proving that your algorithm meets an independent specification takes a [separate proof](#proving-the-answer). The [20 audits and four demos](#counting-theorems) cover **35,576 environment theorems**.

## Target × property

- **P**: proved in Lean about the emitted artifact
- **R**: enforced by a runtime check whose presence Lean verifies
- **F**: checked only by the Blood front end
- **T**: tested only
- **—**: not provided

### CPU and Wasm

| Property | x86-64 ELF | ARM64 ELF / Mach-O | Wasm32 | `--emit gas` x86-64 / ARM64 |
| --- | :---: | :---: | :---: | :---: |
| Output matches the checked code | P (`encodeProc_sound`) | P (`arm64_encode_eq_imp_step_eq`) | P (`wasm_encode_eq_imp_step_eq`) | —² |
| Loads and stores in bounds | P¹⁶ | P¹⁶ | R | F² |
| No writes to read-only memory | P | P | P | F² |
| No division fault | P | P | P / R | F² |
| Return address and saved registers | P | P | n/a | F² |
| Stack use is bounded | P | P | R | F² |
| Terminates | P with `bounded(fuel)`, else —¹⁰ | P with `bounded(fuel)`, else —¹⁰ | P with `bounded(fuel)`, else —¹⁰ | — |
| Concurrent memory (`volatile`) | P¹³ | P¹³ | P¹³ | — |
| Constant-time (`secret`) | P¹⁴ | P¹⁴ | P¹⁴ | — |
| Hermetic guest (`--hermetic`) | P | P | P | — |
| No two threads write the same bytes | —⁵ | —⁵ | —⁵ | —⁵ |
| No thread reads what another writes | —⁵ | —⁵ | —⁵ | —⁵ |
| Buffer not reused during I/O | P⁷ | F | n/a | F |
| Control flow and scalar effects match IR (CFG-TV) | P¹⁵ | P¹⁵ | P¹⁵ | — |
| Integer SIMD operations match IR | P¹⁵ | P¹⁵ | — | T |
| Scalar IEEE-754 operations match IR | P¹⁵ | P¹⁵ | P¹⁵ | T |
| Trace refinement (`export-lean`) | P⁸ | P⁸ | P⁸ | — |
| A violated export `requires` traps | P⁹ | P⁹ | P⁹ | T |

### GPU

| Property | PTX | SPIR-V | Metal MSL | WGSL |
| --- | :---: | :---: | :---: | :---: |
| Output matches the checked code | P¹ (text) | P¹ (binary) | P¹ (text) | P¹ (text) |
| Loads and stores in bounds | P³ | P³ | P³ | P³ |
| No writes to read-only memory | P | P | P | P |
| No division fault | P | P¹¹ | P¹¹ | P¹¹ |
| Terminates, with matching barriers | P⁴ | P⁴ | P⁴ | P⁴ |
| No two invocations write the same bytes | P⁶ (global + shared epoch) | P⁶ (global + shared epoch) | P⁶ (global + shared epoch) | P⁶ (global + shared epoch) |
| No invocation reads what another writes | P⁶ (global + shared epoch) | P⁶ (global + shared epoch) | P⁶ (global + shared epoch) | P⁶ (global + shared epoch) |
| Control flow and scalar effects match IR (CFG-TV) | P¹⁵ | — | — | — |
| Scalar IEEE-754 operations match IR | P¹⁵ | T | T | T¹² |
| Trace refinement (`export-lean`) | P⁸ | — | — | — |
| A violated `requires` traps | **—**⁹ | **—**⁹ | **—**⁹ | **—**⁹ |

1. The GPU driver, `ptxas`, Apple's compiler or the browser compiles this output afterwards, and is trusted.
2. Lean first accepts an object built from the same code. The assembly printer and your assembler are trusted.
3. This holds if the host meets the launch contract for [PTX](#ptx) or the [other formats](#spir-v-metal-and-wgsl).
4. For each workgroup, for all lanes.
5. The host schedules CPU calls and must pass disjoint mutable regions. The [concurrency notes](../tests/CONCURRENCY.md) explain what `volatile` guarantees.
6. [`Core/RaceFree.lean`](../lean/MallowCert/Core/RaceFree.lean) covers global write-write and read-write conflicts and shared memory between barriers. Check [launch scope](#write-and-read-write-races), coherent reads and excluded atomics.
7. The Blood verifier decides which globals stay in flight. Completion of the I/O is assumed. The [Linux ring guard](#linux-io_uring) has its own multi-call proof and host contract.
8. [`MallowCert.Spec`](../lean/MallowCert/Spec.lean) relates successful steps of eligible artifacts to traces under the acceptance and entry assumptions. [You supply the functional proof](#proving-the-answer).
9. See [`requires` at the boundary](#requires-at-the-boundary).
10. See [bounded execution](#bounded-and-hermetic-guests). Termination across ordinary acyclic calls and metered table tail calls is proved across all three CPU/Wasm targets (`bounded_module_export_terminates`, `arm64_bounded_export_terminates`, `wasm_bounded_export_terminates` + `wasm_bounded_calls_acyclic`).
11. Portable GPU formats (SPIR-V, Metal, WGSL) check shift bounds and guarded integer division.
12. The WGSL text is validated by Naga; [`pkg/paint`](../pkg/paint/README.md) also translates its certified WGSL shader via Naga→SPIR-V and verifies 0-bit-diff execution on Vulkan 1.4 (RTX 5070 Ti). Browser WebGPU runtime execution is not yet automated.
13. Marking a slice, pool or pointer parameter `volatile` proves memory safety when another thread or process concurrently overwrites its bytes between any two loads (`export_safe_concurrent`, `arm64_export_safe_concurrent`, `wasm_export_safe_concurrent`).
14. For eligible `secret` procedures, public inputs determine branches, memory addresses and variable-latency division operands. [Wasm restrictions](#wasm32) apply. Speculation and JIT timing are outside the model.
15. [CFG-TV](#translation-validation-cfg-tv-and-return-values) applies to compared procedures and supported operations only. `--require-tv-all` fails on a skipped procedure. Keep parity tests for opaque results.
16. For [`guarded_u32`](#guarded-arenas-and-byte-offsets), the bound is the reserved virtual span. The host must protect the uncommitted pages.

Every cell assumes the caller passes valid, disjoint regions and the CPU has the declared features. `unsafe` code is outside every cell. "Terminates —" is literal: an infinite loop certifies on x86-64, ARM64 and Wasm32.

Static libraries hold the same checked object. The archive around it is not checked.

## The theorems

| Scope | Theorem | What acceptance means |
| --- | --- | --- |
| x86-64 ELF64 & encoding determinism | `checkObjectWithPolicy_status_sound`, `ObjectCorrespondence.export_safe`, `encode_eq_imp_step_eq`, and `encodeProc_sound` in [`Object.lean`](../lean/MallowCert/Object.lean) and [`X86/EncodeSound.lean`](../lean/MallowCert/X86/EncodeSound.lean) | These bytes encode this module, any two checked instructions with identical encoded bytes/fixups/targets/annotations have identical `stepInsn` semantics, and from any entry state meeting the policy every export stays safe for any number of steps within its stack bound. |
| CFG translation validation | [`cfgTv_simulation`](../lean/MallowCert/Core/CfgTv.lean) and the object theorems for [x86-64](../lean/MallowCert/X86/CfgTv.lean), [ARM64](../lean/MallowCert/Arm64/CfgTv.lean), [Wasm32](../lean/MallowCert/Wasm/CfgTvFfi.lean) and [PTX](../lean/MallowCert/Ptx/CfgTvFfi.lean) | Compared code simulates the submitted IR. PTX checks each lane's control flow, scalar values, memory effects and barriers. |
| Trace refinement | [`Proc.sound`, `Arm64Proc.sound`, `WasmProc.sound` and `PtxProc.sound`](../lean/MallowCert/Spec.lean) | An accepted export connects the checked artifact to a trace at each finite depth. |
| Violated `requires` | [`x86_requires_violated_traps`](../lean/MallowCert/Object.lean), [`arm64_requires_violated_traps`](../lean/MallowCert/Arm64Object.lean), [`wasm_requires_violated_traps`](../lean/MallowCert/WasmObject.lean) | A failed entry predicate traps before any store, call or normal return. |
| Termination (`bounded(fuel)`) | `bounded_export_terminates` & `bounded_module_export_terminates` ([`Object.lean`](../lean/MallowCert/Object.lean)), `arm64_bounded_export_terminates` ([`Arm64Object.lean`](../lean/MallowCert/Arm64Object.lean)), `wasm_bounded_export_terminates` & `wasm_bounded_calls_acyclic` ([`WasmObject.lean`](../lean/MallowCert/WasmObject.lean)) | An export marked `bounded(fuel)` halts cleanly within its fuel step bound across acyclic internal calls and metered table tail-call cycles on x86-64, ARM64 (ELF & Mach-O), and Wasm32, with no fault or trap. |
| Concurrent memory (`volatile`) | `export_safe_concurrent` ([`Object.lean`](../lean/MallowCert/Object.lean)), `arm64_export_safe_concurrent` ([`Arm64Object.lean`](../lean/MallowCert/Arm64Object.lean)), `wasm_export_safe_concurrent` ([`WasmObject.lean`](../lean/MallowCert/WasmObject.lean)) | Reads from `volatile` regions may observe arbitrary concurrent external mutations on every load without ever violating memory safety. |
| Constant-time (`secret`) | [`x86_const_time_sound`](../lean/MallowCert/X86/CtSound.lean), [`arm64_const_time_sound`](../lean/MallowCert/Arm64/Sound.lean), [`wasm_const_time_noninterference`](../lean/MallowCert/WasmObject.lean) | Changing only secrets preserves the architectural trace. |
| Hermetic guests | [`hermetic_policy_sound`](../lean/MallowCert/Object.lean), [`arm64_hermetic_policy_sound`](../lean/MallowCert/Arm64Object.lean), [`wasm_hermetic_policy_sound`](../lean/MallowCert/WasmObject.lean) | `--hermetic` excludes writable globals, external calls, I/O and unsafe code. |
| ARM64 ELF64, Mach-O & encoding determinism | `arm64_checkObject_sound` ([`Arm64Object.lean`](../lean/MallowCert/Arm64Object.lean)), `arm64_encode_eq_imp_step_eq` & `checkedEncoding_sound` ([`Arm64/EncodeSound.lean`](../lean/MallowCert/Arm64/EncodeSound.lean)) | Checked canonical 32-bit encodings have deterministic `step` semantics (`encode_eq → step_eq`); every reachable state, including bounds-checked NEON `ldr`/`str` Q, crypto ops, and nested calls (`mut` → read-only borrows allowed; `Safe.immutable_slice` takes an explicit read-only host-region hypothesis), can take a safe step or stops at an intended trap. Returns restore the frame. |
| Wasm32 & encoding determinism | `checkWasmObject_sound`, `wasm_export_safe`, `wasm_encode_eq_imp_step_eq`, and `wasm_checked_step_eq` in [`WasmObject.lean`](../lean/MallowCert/WasmObject.lean) and [`Wasm/EncodeSound.lean`](../lean/MallowCert/Wasm/EncodeSound.lean) | The bytes are canonical with deterministic decode/step semantics, every function is well typed, and whole-execution big-step safety holds across structured branches, nested calls, frame restoration, memory permissions, read-only byte preservation and explicit traps. |
| GPU data-race freedom | `Core/RaceFree.lean` + `ptx_certify_sound` / `race_static_sound` / `checkPtxLaunch_sound` / `spirv_checkObject_sound` / `metal_checkObject_sound` / `wgsl_checkObject_sound` | Shared across PTX, SPIR-V, Metal and WGSL: proves global WW, global RW, and shared-memory barrier-epoch race freedom (including bit-partitioned, 2D tiled, and coherent immutable-command-read layouts) alongside bounds, read-only preservation, barrier uniformity and termination. |
| Classic BPF seccomp policies | `compilePolicy_wf`, `compilePolicy_exact`, `compilePolicy_allow_sound`, `compilePolicy_no_prot_exec` in [`Core/SeccompBpf.lean`](../lean/MallowCert/Core/SeccompBpf.lean) | Any compiled policy (including `browserPagePolicy` and `pkg/jit`'s zero-exec filter, for any runtime `selfPid`) passes Linux cBPF bounds/DAG checks, matches the policy predicate exactly, and forbids `PROT_EXEC` on `mmap`/`mprotect`. |
| Multi-call syscall & GPU launch guards | `guard_trace_safe` ([`Core/Guard.lean`](../lean/MallowCert/Core/Guard.lean)), `gpu_launch_guard_trace_safe` ([`Core/GpuLaunchGuard.lean`](../lean/MallowCert/Core/GpuLaunchGuard.lean)), and `x86_guard_module_trace_safe` ([`X86/Guard.lean`](../lean/MallowCert/X86/Guard.lean)) | Checked x86-64 guard exports (`0F 05` `syscall` against an audited 16-syscall Linux table) preserve private-`.bss` invariants, Lock-before-Read, and W^X across **any** arbitrary sequence of host calls; `Core/GpuLaunchGuard` proves policy-bound GPU launch state-machine traces. |
| Calling conventions | `placeParams_no_overlap`, `placeParams_in_bounds` and others in [`Core/Abi.lean`](../lean/MallowCert/Core/Abi.lean) | Arguments never share a register or stack bytes, on SysV, Linux ARM64, Darwin ARM64 and Win64. |
| Scalar and layout rules | `MallowCert.Lang` in [`Lang.lean`](../lean/MallowCert/Lang.lean) | Laws for promotion, casts, shifts, integer operations and data layout |

**Shared by several targets.** The x86-64 and ARM64 back ends place arguments with the tables from `Core/Abi.lean`. The x86-64 and ARM64 checkers share the memory rules in [`Core/Caps.lean`](../lean/MallowCert/Core/Caps.lean), and with SPIR-V the bounds proofs in [`Core/DiffGraph.lean`](../lean/MallowCert/Core/DiffGraph.lean). `Core/Abi.lean` also describes Windows x64, but no back end writes Windows objects. [New ports](porting.md) start from these files.

### Blood code generated from Lean

Lean generates **ten Blood modules**. `scripts/build.sh` checks the first eight with `mw-gen-blood --check`. Run [the two package generators](#reproduce-it) separately to check the ring ABI and stencil catalog.

| Lean source | Generated Blood | Contents |
| --- | --- | --- |
| [`Mach.lean`](../lean/MallowCert/Mach.lean) + [`Object.lean`](../lean/MallowCert/Object.lean) | [`x86_mach_gen.blood`](../compiler/src/isa/x86_mach_gen.blood) | x86-64 safe ISA metadata, operand polarity, wire schema and binary encoder |
| [`Arm64Mach.lean`](../lean/MallowCert/Arm64Mach.lean) | [`arm64_mach_gen.blood`](../compiler/src/isa/arm64_mach_gen.blood) | ARM64 safe ISA/NEON/crypto metadata and binary encoder |
| [`WasmMach.lean`](../lean/MallowCert/WasmMach.lean) | [`wasm_mach_gen.blood`](../compiler/src/isa/wasm_mach_gen.blood) | Wasm32 opcode and value type constants |
| [`PolicyWire.lean`](../lean/MallowCert/PolicyWire.lean) | [`policy_wire_gen.blood`](../compiler/src/verify/policy_wire_gen.blood) | Shared policy wire headers, tags & flags (`MWP1`/`A6P1`/`W3P1`/`PTP1`) |
| [`CfgTvWire.lean`](../lean/MallowCert/CfgTvWire.lean) | [`cfg_tv_gen.blood`](../compiler/src/emit/cfg_tv_gen.blood) | CFG-TV wire headers, op tags & skip reason codes (`X6T1`/`A6T1`/`W3T1`/`PXT1`) |
| [`Lang.lean`](../lean/MallowCert/Lang.lean) | [`lang_gen.blood`](../compiler/src/ir/lang_gen.blood) | Scalar and layout rules |
| [`Core/Abi.lean`](../lean/MallowCert/Core/Abi.lean) | [`abi_gen.blood`](../compiler/src/ir/abi_gen.blood) | C calling conventions |
| [`Core/SeccompBpf.lean`](../lean/MallowCert/Core/SeccompBpf.lean) | [`seccomp_gen.blood`](../pkg/jit/src/seccomp_gen.blood) | Classic BPF seccomp policy compiler (`browserPagePolicy` & zero-exec JIT filter) |
| [`Core/IoRing.lean`](../lean/MallowCert/Core/IoRing.lean) | [`iouring_gen.blood`](../pkg/iouring/src/iouring_gen.blood) | Linux x86-64 ring ABI, opcodes and flags (`mw-gen-iouring`) |
| [`Core/Stencil.lean`](../lean/MallowCert/Core/Stencil.lean) | [`stencil_gen.blood`](../pkg/jit/src/stencil_gen.blood) | VM stencil catalog and patch metadata (`mw-gen-stencil`) |

### Counting theorems

**20 audits count 35,033 environment theorems. Four worked demos add 543, for 35,576 total.** We sum the 24 `Audited` lines from `lake build`, including private declarations and Lean-generated helpers. A theorem can contribute to more than one audit. For example, the x86-64 audit imports the arithmetic bridge and the separate arithmetic audit counts the underlying word laws.

The [source count](#reproduce-it) under `lean/MallowCert/` alone is **2,390 declaration lines**. Of these, 1,955 begin with `theorem ` and 435 have indentation, attributes or modifiers.

| Audit or demo | Environment theorems |
| --- | ---: |
| [x86-64](../lean/MallowCert/Audit.lean) | 14,611 |
| [ARM64](../lean/MallowCert/Arm64Audit.lean) | 6,650 |
| [PTX](../lean/MallowCert/PtxAudit.lean) | 2,967 |
| [Wasm32](../lean/MallowCert/WasmAudit.lean) | 1,989 |
| [Syscall, I/O & GPU guards](../lean/MallowCert/GuardAudit.lean) | 1,442 |
| [Shared core](../lean/MallowCert/Core/CoreAudit.lean) | 1,405 |
| [SPIR-V](../lean/MallowCert/Spirv/Audit.lean) | 1,112 |
| [x86-64 CFG-TV](../lean/MallowCert/X86/CfgTvAudit.lean) | 1,025 |
| [PTX CFG-TV](../lean/MallowCert/Ptx/CfgTvAudit.lean) | 610 |
| [Wasm32 CFG-TV](../lean/MallowCert/Wasm/CfgTvAudit.lean) | 480 |
| [io_uring](../lean/MallowCert/Core/IoRingAudit.lean) | 472 |
| [Language](../lean/MallowCert/LangAudit.lean) | 377 |
| [Arithmetic flags](../lean/MallowCert/Core/ArithFlagsAudit.lean) | 300 |
| [JIT stencils](../lean/MallowCert/Core/StencilAudit.lean) | 300 |
| [Seccomp BPF](../lean/MallowCert/SeccompAudit.lean) | 286 |
| [Metal](../lean/MallowCert/Metal/Audit.lean) | 262 |
| [Integer SIMD](../lean/MallowCert/Core/SimdAudit.lean) | 224 |
| [WGSL](../lean/MallowCert/Wgsl/Audit.lean) | 200 |
| [Wasm oracle import](../lean/MallowCert/Wasm/ImportAudit.lean) | 194 |
| [IEEE-754](../lean/MallowCert/Core/Ieee754Audit.lean) | 127 |
| **20 audits** | **35,033** |
| [Spec & BumperCars](../examples/lean_spec_demo/BumperCars.lean) | 336 |
| [DeterministicSim](../examples/deterministic_sim/DeterministicSim.lean) | 100 |
| [Wasm oracle](../examples/wasm_oracle_demo/Equiv.lean) | 74 |
| [CrossTarget](../examples/lean_spec_demo/CrossTarget.lean) | 33 |
| **Four demos** | **543** |
| **Total** | **35,576** |

**0 `sorry`, 0 forbidden axioms.** The audits allow only `[propext, Classical.choice, Quot.sound]`. The [ratchet](../lean/ratchet.txt) reports **0/0** `bv_decide` tactic lines and **29/29** lines containing `maxHeartbeats`.

## Which commands call Lean

| Command | What you get |
| --- | --- |
| `build --emit elf`, `staticlib`, `macho`, `wasm`, `ptx`, `spv`, `metal`, `wgsl` | Lean checks the emitted artifact. A rejection exits with `E0701` and writes nothing. |
| `build --hermetic` | The same for x86-64, ARM64 and Wasm32 guests, plus the [hermetic rules](#bounded-and-hermetic-guests). |
| `build --allow-unsafe` | Lean checks the safe procedures only. See [mixed objects](#mixed-objects-with---allow-unsafe). |
| `build --emit elf --emit-cert <file>` | Also saves the certificate for an x86-64 object. |
| `build --emit gas` | Lean checks the code, then the compiler prints assembly. On ARM64 it checks an ELF object built from the same code. The printer and assembler are trusted. |
| `build --emit asm` | A listing for reading, marked uncertified. GNU `as` rejects its header. |
| `verify <artifact> --against <src>` | Lean checks a file on disk against the policy of its source. It accepts ELF, Mach-O, Wasm and PTX, but not static libraries, SPIR-V, Metal or WGSL. |
| `verify … --cert <file>` | The same for x86-64, using a saved certificate. The certificate is not trusted. |
| `verify k.ptx … --launch <file>` | The same for PTX, plus [one exact launch](#write-and-read-write-races). |
| `pack` | Builds a multi-tier library. Lean checks every kernel in it. |
| `check` | **The Blood front end only** |
| `check --certify-inproc` | The front end, then the check that `build` runs. No artifact is written. |
| `check --assumptions` | Lists every `unsafe` procedure and block, unresolved `extern proc`, I/O completion, [`guarded_u32` arena requirements](#guarded-arenas-and-byte-offsets), GPU alignment preconditions, and (when combined with `--certify-inproc`) any `uncompared-tv:` procedures skipped by CFG-TV. It does not list the rest of the [launch contract](#ptx). |
| `export-lean` | Emits [specification hooks](#proving-the-answer) for x86-64 ELF, ARM64 ELF or Mach-O, Wasm32 or PTX. |
| `import-wasm` | Embeds a closed scalar Wasm module as an executable Lean oracle. |
| `diff-lean` | Tests against a Lean definition and shrinks counterexamples. |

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

### Translation validation (CFG-TV and return values)

[`Core/CfgTv`](../lean/MallowCert/Core/CfgTv.lean) checks the emitted program against the submitted IR. Parsing, expansion, lowering and the [x86-64](../compiler/src/emit/x86_cfg_tv.blood), [ARM64](../compiler/src/emit/arm64_cfg_tv.blood), [Wasm32](../compiler/src/emit/wasm_cfg_tv.blood) and [PTX](../compiler/src/emit/ptx_cfg_tv.blood) IR serializers remain trusted.

- **CPU and Wasm.** Lean follows scalar values, branches, bounds, addresses and returns across loops. It checks call summaries and private spills. Local storage, views, runtime guards and some stack-passed arguments can cause skips. Entry trap proofs are independent of CFG-TV.
- **PTX (`PXT1`).** Lean checks per-lane control flow, scalar values, addresses, store payloads and barriers. [Mutation tests](../compiler/src/emit/ptx_cfg_tv_tests.blood) change arithmetic, comparisons, constants, addresses, stored values and barriers. Fresh safety certificates pass and CFG-TV rejects each change. Atomic kernels can skip comparison. Loads, shuffles and tensor operations still depend on supplied replies.
- **Integer SIMD.** [`Core/Simd`](../lean/MallowCert/Core/Simd.lean) defines integer lane operations algebraically. For compared [x86-64](../compiler/src/emit/x86_cfg_tv_tests.blood) (SSE, AVX2, AVX-512) and [ARM64](../compiler/src/emit/arm64_cfg_tv_tests.blood) (NEON) code, supported operations and assigned operands are checked by default. The safety model can erase vector payloads after those checks.
- **Scalar floats.** All four backends check [supported operations](../lean/MallowCert/Core/ScalarFp.lean) under their [IEEE-754 profiles](#floating-point-across-four-targets). Packed floating-point SIMD and approximate GPU operations (`rcp`, `rsqrt`) remain outside numeric CFG-TV.

Read `tv: compared N/M procs`. Use `--tv-report` to list names and reasons, `--require-tv <proc>` for selected procedures or `--require-tv-all` to fail on any skip. `check --certify-inproc --assumptions` also prints `uncompared-tv:` lines. Full coverage still leaves the choice of algorithm to you.

On `main` the four emitters allow up to **65,536 blocks per procedure** and **32,768 operations per block**. Exceeding either limit skips comparison. These limits are independent of source expansion.

### Lowering Checker

On `main` after v0.2.0, `check` and `build` run a [compiler pass](../compiler/src/emit/lowering_check.blood) that checks how the code was lowered. Lean checks safety separately.

| Contract | Hard error if |
| --- | --- |
| `pin lease pc: u64 = 0;` | `E0801` the allocator spills this value. The register number is up to the allocator. |
| `no_spill` after a procedure signature | `E0802` any value spills. A stack frame and callee saves are still possible. |
| `no_bounds_checks` after a procedure signature | `E0803` a runtime bounds `check` remains. Supply a dominating guard or a stronger precondition. |
| `table match op { … }` | `E0804` the match cannot use a jump table. |

Use `--report-proc NAME` for one procedure or `--lowering-report` for the whole build. The report includes file names, stack size, native spills, elided checks, table spans and `vzeroupper` counts.

Default warnings flag an active loop variable spilling (`W0801`), a runtime check in a loop (`W0802`), an integer match with at least four cases falling back to branches (`W0803`), or `vzeroupper` in a small loop-free x86-64 leaf (`W0804`). `--strict-lowering` promotes warnings to errors. `-Wno-lowering` silences warnings. `--lowering-root-only` limits warnings and reports to roots. [Hard errors still apply in dependencies](../compiler/src/emit/lowering_check_tests.blood).

### Dense integer `match`

The [lowering rule](../compiler/src/ir/lower.blood) counts explicit case values, including alternatives joined by `|`. With at least four values and an inclusive span of at most 4,096, x86-64 ELF uses relative offsets and ARM64 ELF and Mach-O use branch instructions. Wasm32 uses `br_table` for up to 512 non-default arms. Smaller case counts, larger spans and excess Wasm arms use comparisons. The required `_` arm handles holes and out-of-range values.

Lean checks the dispatch bounds and destinations. CFG-TV also checks which input selects which arm. The [tests](../compiler/src/emit/jump_table_tests.blood) swap two valid destinations, rebuild the safety certificate and get a CFG-TV rejection on all four formats. They also exercise `bounded(fuel)` loops and reject a `secret` selector in constant-time code. A fixed number of instructions can still reveal the selected arm.

### Closed procedure tables

On `main`, declare `table ops = [p0, p1];` and dispatch with `return tailcall ops[idx else def](x);`. A [table](../skills/mallow/references/language.md#dispatch-through-a-procedure-table) holds 1 to 4,096 same-module procedures. An unsigned index outside the table selects the mandatory default. All targets, including the default, must have compatible signatures and contracts. Native arguments must fit in registers. x86-64 ELF64 and ARM64 ELF64/Mach-O64 release the frame before dispatch (`spDelta = 0` across the transfer). Wasm32 needs an engine with `return_call_indirect`.

Only table tail calls may form a cycle. A cycle containing an ordinary call fails with `E0356`. [Tests](../compiler/src/emit/table_tailcall_tests.blood) exercise million-transfer cycles, show CFG-TV rejecting a changed slot or default with a fresh safety certificate, and reject secret dispatch indices on all four formats. Keep the selector public. The [Wasm constant-time restrictions](#wasm32) still apply.

### Paired arithmetic

On x86-64 ELF64, ARM64 ELF64/Mach-O64 and Wasm32, `lease (r, flag) = add_ovf(a, b);` returns the wrapping result and a `bool`. `add_ovf`, `sub_ovf` and `mul_ovf` take matching `i32`, `i64`, `u32` or `u64` operands. `add_carry` and `sub_borrow` take unsigned words and a third `bool` input. A true borrow means subtraction underflowed.

[`Core/ArithFlags`](../lean/MallowCert/Core/ArithFlags.lean) proves the word and limb identities. [`ArithFlagsBridge`](../lean/MallowCert/ArithFlagsBridge.lean) relates them to x86 flags, ARM64 carry polarity and Wasm comparisons. [CFG-TV and constant-time checks](../compiler/src/emit/arith_flags_tests.blood) track both results. A secret flag cannot steer a branch.

### Cold procedures

Use a private, safe `cold proc` for a rarely called helper. Only direct internal calls qualify. The native `preserve_most` convention moves register saves to the callee. [Argument moves](../compiler/src/emit/cold_proc_tests.blood) can overwrite caller values before entry. The guarantee covers values at callee entry and return.

| Target | Preserved on return |
| --- | --- |
| x86-64 ELF64 | RBX, RBP, R12–R15, RCX, RDX, RSI, RDI, R8–R11 and the low 64 bits of XMM1–XMM15 |
| ARM64 ELF64/Mach-O64 | X1–X14, X19–X29, LR and D1–D31 (low 64 bits of V1–V31) |
| Wasm32 | Ordinary virtual locals, unchanged ABI |

Native cold procedures share one epilogue. The compiler scans physical writes after register allocation, including argument moves and scratch registers. Ordinary calls add every protected caller-saved register to the frame. A pure integer leaf needs no FP save area.

The module checks enforce integer return contracts. Lean derives the FP save set independently from decoded instructions. For each protected low lane, [`Core/ColdFrame`](../lean/MallowCert/Core/ColdFrame.lean) combines a checked save and restore in a compact frame with a proof for lanes left untouched. [`run_xmm`](../lean/MallowCert/X86/ColdSound.lean) refines x86-64 execution using the scalar-payload oracle. [`concrete_d`](../lean/MallowCert/Arm64/ColdSound.lean) replays ARM64 execution through checked targets. Both proofs follow nested cold calls to establish preservation. Neither promises preservation of upper vector lanes.

### Guarded arenas and byte offsets

On x86-64 ELF64 and ARM64 ELF64/Mach-O64, `h: guarded_u32 mut slice<u64>` requires a contiguous virtual reservation from `h.ptr` covering at least **2³² × element size** (32 GiB for `u64`). Map the live prefix and leave the rest inaccessible (`PROT_NONE`). Keep the arena disjoint and pass the true length. Lean checks the [reserved span](../lean/MallowCert/Machine.lean). The OS and caller enforce the mapping, including a page boundary at the end of the live prefix. An access into the guard can fault.

A single `h[i]` with `i: u32` needs no comparison against `h.len`, freeing its register when otherwise unused. The [x86-64 probes](../compiler/src/emit/guarded_u32_tests.blood) emit no bounds `cmp`, `jae` or `ud2`. An unrestricted `u64` index or a wider load still needs proof that the entire access fits. `--assumptions`, C headers and raw Rust declarations state the host obligation. C wrappers cannot check the mapping. Rust omits safe wrappers for these exports, and `bindgen --blood` rejects them because Blood slices cannot express the reservation. `--hermetic` rejects it.

On the same targets, SIMD addresses such as `[h.ptr + pb]` use byte offsets (`scale = 1`) even on `slice<T>`. Lengths still count elements. For `u64` elements, [tests](../compiler/src/emit/byte_simd_tests.blood) cover `pb = pc * 8 + d` with bounded displacement and a [byte cursor](../tests/byte_simd/x86_64.mlw) advancing by `pb += 32`. Prove room for the displacement and the whole vector on every iteration. Stores require `mut slice<T>`. Ordinary slices need no MMU contract.

The [x86-64](../tests/byte_simd/x86_64-spill.mlw) and [ARM64](../tests/byte_simd/arm64-spill.mlw) spill tests guard a byte cursor with `pb <= (h.len - 5) << 3`. When the limit's stack slot is reused, the checker retains the link from the live cursor to the scaled element bound across the join. The same check applies to multiplication by eight. A one-byte overrun still fails certification.

### Proving the answer

`mallow export-lean` embeds the artifact, policy, certificate and CFG witness for eligible x86-64 ELF, ARM64 ELF or Mach-O, Wasm32 and PTX code. [`MallowCert.Spec`](../lean/MallowCert/Spec.lean) relates successful execution to a trace at each finite depth. Acceptance is an explicit premise, checked by `#guard` in the demos. You supply the ABI inputs, memory and call replies, and a proof that the trace gives the desired answer. Exhausting trace fuel yields a prefix. Termination needs its own argument.

- [BumperCars](../examples/lean_spec_demo/README.md#what-the-theorem-says) proves an HTML table lookup, four-limb addition and pixel blending. [CrossTarget](../examples/lean_spec_demo/CrossTarget.lean) proves the x86-64 ELF, ARM64 ELF, ARM64 Mach-O and Wasm32 blend results equal `srcOver` for all **16,777,216 byte triples**.
- [`mallow import-wasm`](../lean/MallowCert/Wasm/Import.lean) decodes a closed scalar Wasm module into Lean. The [Rust oracle](../examples/wasm_oracle_demo/README.md) uses the exact 464-byte Wasm v1 output of `rustc --target wasm32-unknown-unknown`. [Equiv.lean](../examples/wasm_oracle_demo/Equiv.lean) proves the blend against those bytes on all three native formats and the HTML classifier on x86-64 for all 256 bytes. Rust compilation is trusted. V8 parity on 256 bytes and 11,000 triples is test evidence.
- [DeterministicSim](../examples/deterministic_sim/DeterministicSim.lean) proves all 32 position bits agree for one symplectic Euler step across x86-64, ARM64, Wasm32 and PTX. The proof assumes separate nearest-even operations, gradual underflow and no NaN intermediate or result. It covers PTX before driver compilation.

### Bounded and hermetic guests

- **`bounded(fuel)`** covers acyclic internal calls and [table tail-call cycles](#closed-procedure-tables) on x86-64, ARM64 and Wasm32. Each loop iteration or table transfer charges one unit of `u64` fuel. Pass the unchanged fuel argument in the same position to every bounded target. Exhaustion returns zero. Unsafe code, I/O, `requires` and `ensures` are incompatible.
- **`--hermetic`** refuses writable globals, externs, I/O, unsafe code and `guarded_u32` on x86-64, ARM64 and Wasm32. The front end and the [object checkers](#the-theorems) enforce the policy. It does not limit time.
- **Neither is a process sandbox.** [`pkg/jit`](../pkg/jit/README.md) runs guests inside a zero-`PROT_EXEC` Linux seccomp sandbox generated from Lean (`Core/SeccompBpf.lean` → `seccomp_gen.blood`), with `INT3` (`0xCC`) trap-filled pre-mapped slots, three-slice contracts (`CallShape.ThreeSlices`) and TOCTOU-hardened atomic `verify_and_publish`.

### Copy-and-patch JIT

[`Core/Stencil`](../lean/MallowCert/Core/Stencil.lean) models stitching a sequence of templates into a slot. Its [300 audited theorems](../lean/MallowCert/Core/StencilAudit.lean) include `stitch_preserves_immutable_bytes` and `stitch_branch_targets_valid`. Patch holes are disjoint and in bounds. Only declared operand bytes may change, leaving opcodes and guards intact. Branches land on stencil boundaries, backward edges spend fuel, stack depths agree across control flow and the unused tail stays `INT3`.

The [14 VM stencils](../pkg/jit/stencils/vm_stencils.mlw) are certified as hermetic x86-64 code. At runtime the broker uses a [Blood stitcher](../pkg/jit/src/stencil_jit.blood) and the generated catalog. The [tests](../pkg/jit/src/stencil_jit_tests.blood) compare the catalog with compiled bytes and execution with an interpreter. Lean checks the catalog structure. The proof relies on the templates implementing their declared effects. The Blood implementation, broker, syscall edge and kernel remain trusted. Only the separate ELF path runs the Lean object checker on each guest.

### Linux `io_uring`

[`Core/IoRing`](../lean/MallowCert/Core/IoRing.lean) has [472 audited theorems](../lean/MallowCert/Core/IoRingAudit.lean) covering ring indices, buffer and direct descriptor ownership, conservation and completion draining. A short `READ_FIXED` can cancel a soft-linked `CLOSE_DIRECT` and leave the descriptor open. `hardlink_closes_on_short_read` proves why the model uses `IOSQE_IO_HARDLINK` for that link.

[`GuardAudit`](../lean/MallowCert/GuardAudit.lean) includes **712** theorems from the two ring guard modules in its total of 1,442.

- [`Core/IoRingGuard`](../lean/MallowCert/Core/IoRingGuard.lean) (280) proves `ioRingGuard_trace_safe` across repeated calls and kernel completions. CPU access requires an owned or reclaimed buffer. Submission of a new open/read/close chain requires an owned buffer and a closed direct descriptor slot.
- [`X86/IoRingGuard`](../lean/MallowCert/X86/IoRingGuard.lean) (432) checks the actual guard instruction bytes. `x86_iouring_issued_enter_exact` restricts `0F 05` to `SYS_IO_URING_ENTER` (426) with the guarded arguments. `x86_iouring_guard_module_trace_safe` preserves the chain invariants across calls. The checker rejects soft links and tampered guard branches.

These results assume loader-isolated private state and the modeled Linux submission and completion behavior. They apply to accepted guard modules. [`pkg/iouring`](../pkg/iouring/README.md) separately certifies [ring operations](../pkg/iouring/src/ring_ops.mlw) on `volatile` memory. Its [raw syscall wrappers](../pkg/iouring/edge/linux_iouring_syscalls.mlw), host scheduling and actual kernel remain trusted. The guard proof does not certify an entire application or guarantee eventual completion.

### Floating point across four targets

[`Core/Ieee754`](../lean/MallowCert/Core/Ieee754.lean) models binary32 and binary64 with Lean `BitVec`, without Mathlib or `bv_decide`. The `FpProfile` tables describe the target's instruction behavior. For example, the Ryzen detects tininess after rounding and the M4 before it. PTX `f32` arithmetic produced `0x7fffffff` for NaNs on the tested GPU. Wasm permits other NaN choices across engines.

Even `min(-0.0, +0.0)` can disagree. x86 returns the second operand, while ARM, Wasm and PTX select negative zero. [`cinema_fma_one_ulp`](../lean/MallowCert/Core/Ieee754.lean) exhibits a one-ULP difference between a fused and a separately rounded polynomial step. A [PTX mutation](../compiler/src/emit/ptx_cfg_tv_tests.blood) from `fma.rn.f32` to `fma.rn.ftz.f32` passes safety and fails CFG-TV. The [hardware checks](../tests/ieee754_golden/README.md) test the profiles against specific machines and runtimes.

### Wasm32

Lean checks the presence of runtime bounds guards for scalar and vector accesses. Out-of-bounds accesses trap.

For [`secret` exports](../lean/MallowCert/Wasm/Ct.lean), use frame-free, unmetered leaves. Handles, lengths, control flow, addresses and integer division operands must stay public. Loaded data is private. JIT timing is outside the architectural theorem.

### PTX

The proof assumes the host launches the kernel correctly:

- Every buffer has its true length, starts on a 16-byte boundary and fits in the address space.
- Writable buffers do not overlap any other buffer.
- Buffer lengths and scalar arguments satisfy the kernel's `requires` clauses.
- The PTX you load is the PTX that was checked.

The compiler lists vector-accessed buffers as `requires_align16` in the PTX header and in `check --assumptions`. The launcher has to enforce it.

#### Write and read-write races

All four GPU backends (`PTX`, `SPIR-V`, `Metal`, `WGSL`) share [`Core/RaceFree.lean`](../lean/MallowCert/Core/RaceFree.lean) and prove:

1. **Global write-write and read-write freedom** when static indices keep accesses disjoint (including split-lane `(tid >> k, tid & (2^k - 1))` indices) or, for PTX with a bounded proof, on every legal launch of up to three workgroups. `out[i] = out[i + 1]` is rejected across all four GPU formats.
2. **Workgroup shared-memory barrier-epoch freedom:** every cross-lane read/write to shared memory must be separated by a uniform `barrier()`, including across loop backedges.
3. **Exact launches of any size (PTX):** `mallow verify k.ptx --against k.mlw --launch grid.ptl1` proves one concrete launch (grid size, buffer addresses/lengths and scalars) free of races (`checkPtxLaunch_sound`).

PTX also handles XOR swizzles (`sw` and `sw ^ 1`) and 2D tiles selected by `group_id.x / m` and `group_id.x % m`. The quotient-grid proof needs a positive divisor, enough row stride for every tile and bounds that prevent address wraparound.

Read `ptx-race:`. With `per-goal witness only`, different checks may use different launches. `--require-ptx-race-static` rejects this and the bounded scope. It accepts only all legal grids or all non-wrapping grids. Respect coherent-read requirements and excluded atomics.

What stays outside the static proof:

- **Launches beyond the reported PTX scope.** For a bounded or per-goal result, check the actual launch with `--launch grid.ptl1`.
- **Unpartitioned indices loaded from memory**, such as `out[ix[i]] = v` without a separate proof of disjoint destinations.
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

These formats accept one kernel, `u32` and `f32` storage buffers, workgroup arrays, barriers and five atomics. Up to 32 [typed scalar parameters](../lean/MallowCert/Core/GpuScalar.lean) (`u32` or `f32`) share one immutable block at four-byte offsets. Bind it after the buffers and, on Metal, their lengths. The host supplies the words and meets the declared length bounds.

- **Shared data-race checker.** All three share [`Core/RaceFree.lean`](../lean/MallowCert/Core/RaceFree.lean) with PTX, rejecting colliding global writes (`out[0] = v`), global read-write races (`out[i] = out[i + 1]`), and unsynchronized shared-memory accesses (including missing loop-backedge barriers). Indices loaded from memory stay outside the static check.
- **Floating-point results are arbitrary values** in these three safety models. These targets lack numeric CFG-TV.
- **The host contract** is the same as for PTX: true lengths, separate writable buffers and the kernel's `requires` clauses. Metal hosts also pass each buffer length as a constant and must dispatch whole threadgroups.
- **`mallow verify` can't read these files.** Lean checks them once, when they are built.

### `requires` at the boundary

On safe CPU and Wasm exports, Lean proves a violated `requires` reaches the entry trap before any store, call or normal return.

| Target | What happens |
| --- | --- |
| x86-64 | `ud2` |
| ARM64 | `brk #1` |
| Wasm32 | `unreachable` |
| GPU formats | **No entry trap.** The host must enforce every length and scalar clause. `check --assumptions` omits scalar clauses. |

An `unsafe` export has no such guard. The bindings can catch the mistake earlier and name it:

- **C:** the `mw_` wrappers use `assert`, or your own `MW_REQUIRES`. Defining `NDEBUG` removes the assert, but the kernel still traps.
- **Rust:** the safe wrappers use `assert!`.
- **Blood:** the `checked_` wrappers carry the `requires` clause. Calling the service directly skips them.

## Tested, not proved

| Evidence | What it covers |
| --- | --- |
| [Four-target oracle](../compiler/src/ir/lang_oracle_tests.blood) | 95,232 comparisons with Lean's scalar rules: 93 integer probes × 256 input pairs × 4 targets. x86-64 runs natively, ARM64 under QEMU, Wasm32 in Node and PTX on an NVIDIA GPU. It includes no SIMD or floating-point operations. |
| [Paired arithmetic oracle](../compiler/tests/arith_flags.py) | 88,520 results per target with 0 differing bits on x86-64, ARM64 and Wasm32, including boundary cases and four-limb carry and borrow chains. |
| [Guard pages](../tests/csrc/masked_guard_test.c) | 520 AVX-512 masked calls at lengths 0–129 against `PROT_NONE` pages, with exact output comparison |
| [AVX-512 VBMI/VBMI2 and opmasks](../tests/simd_vbmi_golden/run.sh) | 3,556 Zen 5 silicon cases matched [`Core/Simd`](../lean/MallowCert/Core/Simd.lean) with 0 differing bits. The suite checks the emitted mnemonics with `objdump`. |
| [IEEE-754 golden suite](../tests/ieee754_golden/README.md) | 2,786,076 results, 0 differing bits on Ryzen x86-64, M4 Pro ARM64, Node Wasm32 and RTX 5070 Ti PTX (`.rn` and `.ftz`) |
| [Euler parity](../examples/deterministic_sim/README.md) | 16,384 live states on Ryzen, Node Wasm32 and RTX 5070 Ti, 0 differing bits. ARM64 was checked in Lean. |
| [Scalar floats](../tests/scalar_float/oracle.c) | x86-64 `f32` and `f64` results compared with C |
| [Tensor Cores](../compiler/src/emit/ptx_cert_tests.blood) | INT8 matrix products on an NVIDIA GPU compared with a CPU model |
| [Live Vulkan](../compiler/src/emit/spirv_tests.blood) | Nine SPIR-V kernels pass `spirv-val`. Five run on an RTX 5070 Ti under Vulkan 1.4 and match the CPU, with the bytes around each buffer unchanged. |
| [Live Metal](../compiler/src/emit/metal_tests.blood) | Five kernels run on an Apple M4 Pro GPU and match bit for bit |
| [WGSL](../compiler/src/emit/wgsl_tests.blood) & [`pkg/paint`](../pkg/paint/README.md) | Nine shaders pass Naga; `pkg/paint`'s WGSL shader also compiles via Naga→SPIR-V and matches all 8 other targets 0-bit-diff on Vulkan 1.4 (RTX 5070 Ti). |
| [Calling conventions](../compiler/src/ir/abi_gen_tests.blood) | Where Lean's tables put arguments compared with Clang for Linux, macOS and Windows |
| Raw assembly, [x86-64](../compiler/src/emit/elf_x86_tests.blood) and [ARM64](../compiler/src/emit/arm64_obj_tests.blood) | `--allow-unsafe` bytes compared with GNU `as` and Clang, plus a native `getpid` |
| [FFmpeg `checkasm`](../benchmarks/ffmpeg_checkasm/README.md) | 22/22 checks on each of three seeds, for eight kernels |

**Private procedures.** Before expansion, the Blood front end rejects private procedures unreachable from a local export, GPU kernel or inline procedure (`E0208`). It follows calls through all target and compile-time branches and includes every target and default of a reachable table dispatch. Each file is checked separately. This is a source diagnostic, independent of the Lean artifact checks.

**Compile-time assertions.** The Blood front end evaluates `law name { expr }` during expansion. False or nonconstant laws fail with `E0205`. Within a procedure, the verifier uses known facts to prove `check static expr;` and reports `E0341` if it cannot. Neither check guarantees that a procedure computes the intended result.

## Shipped packages

The nine [kernel packages](../pkg/README.md) ship the native bytes Lean accepted in `vendor/*.S` via `mallow pack --vendor`. The Linux [ring](#linux-io_uring) and [JIT](#copy-and-patch-jit) packages have separate builds and trust boundaries.

- [`tests/smoke.sh`](../tests/smoke.sh) visits 50 top-level package `.mlw` files, runs the nine `build_pack.sh` scripts, checks vendored output and runs seven guard-page suites plus the [Blood workspace](../workspace.blood) tests. The [UTF-8 and Base64](../pkg/README.md#utf-8-and-base64) packages run their own guard tests from their pack scripts.
- **Your assembler is trusted** to turn the `.S` bytes into an object. `mallow verify` does not read `.S` files.
- **CPU dispatch is generated, not proved.** `vendor/*_pack_dispatch.c` tests CPU features with CPUID and XGETBV.
- **GPU launchers and `vendor/api.c` are handwritten and trusted.** The launchers check 16-byte alignment. They have to meet the rest of the [launch contract](#ptx) too.

## Trusted computing base

**Inside the compiler**

- The parser, macro expansion and lowering, which decide what your source means.
- Policy extraction, which states what callers may assume. [`mach_policy.blood`](../compiler/src/verify/mach_policy.blood) builds one source policy for every target.
- The [C bridge](../compiler/csrc/mw_cert.c) to Lean, and the code that writes the checked bytes to disk or into an archive.
- With `--allow-unsafe`, the raw encoder and the step that joins safe and unsafe code, in [`elf_x86.blood`](../compiler/src/emit/elf_x86.blood).

The Blood compiler's instruction selection, register allocation, optimization, object construction and certificate generation sit outside the safety trust boundary. Lean checks the emitted artifact, so a fresh safety certificate cannot excuse an overread. A safe translation can still compute the wrong result. CFG-TV additionally trusts the [IR serializers](#translation-validation-cfg-tv-and-return-values).

**Inside Lean**

- The Lean kernel, compiler and runtime (zero native `bv_decide` evaluation remains anywhere in the repository).
- The machine models for [x86-64](../lean/MallowCert/Machine.lean), [ARM64](../lean/MallowCert/Arm64Machine.lean), [Wasm32](../lean/MallowCert/WasmMachine.lean), [PTX](../lean/MallowCert/PtxMachine.lean), [SPIR-V](../lean/MallowCert/Spirv/Machine.lean), [Metal](../lean/MallowCert/Metal/Machine.lean) and [WGSL](../lean/MallowCert/Wgsl/Machine.lean). They must match real hardware.

**Outside Mallow**

- The assembler for `--emit gas` and vendored `.S` files, the linker, the loader, the Wasm engine, `ptxas`, the CUDA and Vulkan drivers, Apple's Metal compiler, the WebGPU implementation, the OS and the hardware.

**In your code**

- `unsafe` procedures and blocks.
- `extern proc` implementations and any `ensures` they declare.
- I/O completion. The source records that the host finished with a buffer. Nothing waits for it.
- GPU launchers, which must follow the [launch contract](#ptx).
- Callers, which must pass valid, disjoint memory and true lengths. `__mw_abi_*` symbols catch stale C headers at link time. In Blood that check is optional, and Rust has only a fingerprint constant to compare.

## Reproduce it

```sh
(cd lean && lake build)                        # all 20 audits and four demos
(cd lean && lake exe mw-gen-iouring --check && lake exe mw-gen-stencil --check)
./scripts/build.sh                             # ratchet, mw-gen-blood --check, target/mallow
grep -rh '^theorem ' lean/MallowCert | wc -l    # 1955
grep -rhE '^\s*(private |protected |@\[[^]]*\] ?)*theorem ' lean/MallowCert | wc -l  # 2390
target/mallow check --deny-unsafe --certify-inproc --assumptions examples/find_byte.mlw
target/mallow build --deny-unsafe --emit elf examples/find_byte.mlw -o /tmp/find.o
target/mallow verify /tmp/find.o --against examples/find_byte.mlw
bash tests/smoke.sh target/mallow               # 50 top-level package kernels, 7 guard suites, 40 workspace tests
bash tests/byte_simd/live.sh target/mallow      # native byte cursors and nested cold calls
bash tests/simd_vbmi_golden/run.sh             # requires AVX-512 VBMI and VBMI2
bash pkg/iouring/build.sh                      # Linux x86-64 with io_uring
bash pkg/jit/build.sh                          # Linux x86-64 with seccomp
(cd compiler && BLOOD_JOBS=2 blood test -k "Lang oracle")  # needs QEMU, Node and an NVIDIA GPU
```
