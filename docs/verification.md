# What Mallow proves, and what it trusts

This is the ledger behind every safety claim in this repository. If another page says more than this one, this one wins.

It describes the Wave 11 (Core Hardening) compiler on `main`. The counts and compiler behavior below were reproduced directly on this tree. Results from the live GPU, Apple and FFmpeg tests are quoted from the pages they link to.

**In one paragraph.** `mallow build` runs a Lean-verified checker, inside the compiler, on the exact output it is about to write. That holds for `elf`, `staticlib`, `macho`, `wasm`, `ptx`, `spv`, `metal` and `wgsl`. If the check fails, nothing is written. Lean proves memory safety on every target, x86-64 instruction-encoding determinism (`encode_eq_imp_step_eq`), lockstep IR-to-machine CFG translation validation (`Core/CfgTv.lean`) across x86-64, ARM64 and Wasm32 (covering loops, calls, slices, spills, globals, and scalar control flow / bounds / addresses inside x86-64 and ARM64 SIMD procedures, with transparent `tv: compared N/M procs` reporting), termination with `bounded(fuel)` on x86-64 (including across non-recursive calls), ARM64 and Wasm32 (and unconditionally on all four GPU targets), concurrent-writer safety for `volatile` parameters on x86-64, ARM64 and Wasm32, constant-time noninterference for `secret` parameters on x86-64 and ARM64, global WW/RW and shared-memory barrier-epoch race freedom across all four GPU targets (and caller-bounded `par for` chunk disjointness on x86-64), value/struct-store equivalence for eligible x86-64 procedures (`MWT2` + `mallow export-lean`), classic BPF seccomp policy compilation, and multi-call Linux syscall and GPU launch guard trace safety. It does not prove that SIMD lane values or floating-point arithmetic results are right, that unpartitioned data-dependent GPU store indices are race-free, or that the front end understood your source.

## Target × property

- **P**: proved in Lean about the emitted artifact
- **R**: enforced by a runtime check whose presence Lean verifies
- **F**: checked only by the Blood front end
- **T**: tested only
- **—**: not provided

### CPU and Wasm

| Property | x86-64 ELF | ARM64 ELF / Mach-O | Wasm32 | `--emit gas` x86-64 / ARM64 |
| --- | :---: | :---: | :---: | :---: |
| Output matches the checked code | P (`encodeProc_sound`) | P | P | —² |
| Loads and stores in bounds | P | P | R | F² |
| No writes to read-only memory | P | P | P | F² |
| No division fault | P | P | P / R | F² |
| Return address and saved registers | P | P | n/a | F² |
| Stack use is bounded | P | P | R | F² |
| Terminates | P with `bounded(fuel)` (incl. non-rec calls), else —¹⁰ | P with `bounded(fuel)` (leaf), else —¹⁰ | P with `bounded(fuel)` (leaf), else —¹⁰ | — |
| Concurrent memory (`volatile`) | P¹³ | P¹³ | P¹³ | — |
| Constant-time (`secret`) | P¹⁴ | P¹⁴ | — | — |
| No two threads write the same bytes | P⁵ (`par for` bounds) | n/a | n/a | F⁵ |
| No thread reads what another writes | P⁵ (`par for` bounds) | n/a | n/a | F⁵ |
| Buffer not reused during I/O | P⁷ | F | n/a | F |
| Scalar control flow, bounds, calls & values match IR (CFG-TV) | P¹⁵ / T | P¹⁵ / T | P¹⁵ / T | T |
| Values & struct stores match Lean spec (`export-lean`) | P⁸ / T | T | T | T |
| SIMD and float arithmetic results match the source | T | T | T | T |
| A violated export `requires` traps | P⁸ / T | T | T | T |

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
| Results match the source | T | T | T | T¹² |
| A violated `requires` traps | **—**⁹ | **—**⁹ | **—**⁹ | **—**⁹ |

1. The GPU driver, `ptxas`, Apple's compiler or the browser compiles this output afterwards, and is trusted.
2. Lean first accepts an object built from the same code. The assembly printer and your assembler are trusted.
3. This holds if the host meets the launch contract for [PTX](#ptx) or the [other formats](#spir-v-metal-and-wgsl).
4. For each workgroup, for all lanes.
5. `par for`, which only x86-64 has, proves in Lean (`checkObjectWithPolicy_par_for_sound`) that a worker given caller-supplied bounds `[lo, hi)` stays within its chunk; the host executor is trusted to launch disjoint chunks and join them.
6. Shared across all four GPU formats via [`Core/RaceFree.lean`](../lean/MallowCert/Core/RaceFree.lean): proves global write-write, global read-write, and shared-memory barrier-epoch race freedom for static disjointness (including bit-partitioned `(tid >> k, tid & (2^k - 1))` and 2D tiled indices, coherent immutable command reads on PTX, and up to 3 workgroups or any exact `--launch grid.ptl1` on PTX). See [write races](#write-and-read-write-races) for excluded dynamic-index cases.
7. The Blood verifier decides which globals stay in flight. Completion of the I/O is assumed.
8. For [eligible x86-64 procedures](#translation-validation-cfg-tv-and-return-values) (`MWT2` value, struct-store, `rodata` LUT, `mulhi`, void struct-mutating, and constant-loop graphs connected via `mallow export-lean` / `mallow diff-lean`). Everything else is tested.
9. See [`requires` at the boundary](#requires-at-the-boundary).
10. See [bounded execution](#bounded-and-hermetic-guests). Cross-call non-recursive fuel is proved on x86-64 (`bounded_module_export_terminates`); ARM64 and Wasm32 are currently leaf-only.
11. Portable GPU formats (SPIR-V, Metal, WGSL) check shift bounds and guarded integer division.
12. The WGSL text is validated by Naga; [`pkg/paint`](../pkg/paint/README.md) also translates its certified WGSL shader via Naga→SPIR-V and verifies 0-bit-diff execution on Vulkan 1.4 (RTX 5070 Ti). Browser WebGPU runtime execution is not yet automated.
13. Marking a slice, pool or pointer parameter `volatile` proves memory safety when another thread or process concurrently overwrites its bytes between any two loads (`export_safe_concurrent`, `arm64_export_safe_concurrent`, `wasm_export_safe_concurrent`).
14. Marking parameters `secret` proves architectural constant-time noninterference via shared [`Core/ConstTime.lean`](../lean/MallowCert/Core/ConstTime.lean) (`x86_const_time_sound`, `arm64_const_time_sound`): identical branch, memory-address, and division-operand traces for all confidential inputs (no calls or secret stack spills; ARM64 checks the whole object and supports `ptr<T>` stores). Speculative microarchitecture (Spectre) is not modeled.
15. Shared across all three CPU/Wasm targets via [`Core/CfgTv.lean`](../lean/MallowCert/Core/CfgTv.lean) (`cfgTv_simulation`): proves scalar control flow, bounds, memory addresses, calls, spills, and return values match `MwIr` across loops, calls, and slices — including scalar control flow / bounds / addresses inside x86-64 and ARM64 SIMD procedures (vector payloads remain opaque). Every build prints `tv: compared N/M procs`; `--tv-report`, `--require-tv`, and `--require-tv-all` expose or enforce exact per-procedure coverage.

Every cell assumes the caller passes valid, disjoint regions and the CPU has the declared features. `unsafe` code is outside every cell. "Terminates —" is literal: an infinite loop certifies on x86-64, ARM64 and Wasm32.

Static libraries hold the same checked object. The archive around it is not checked.

## The theorems

| Scope | Theorem | What acceptance means |
| --- | --- | --- |
| x86-64 ELF64 & encoding determinism | `checkObjectWithPolicy_status_sound`, `ObjectCorrespondence.export_safe`, `encode_eq_imp_step_eq`, and `encodeProc_sound` in [`Object.lean`](../lean/MallowCert/Object.lean) and [`X86/EncodeSound.lean`](../lean/MallowCert/X86/EncodeSound.lean) | These bytes encode this module, any two checked instructions with identical encoded bytes/fixups/targets/annotations have identical `stepInsn` semantics, and from any entry state meeting the policy every export stays safe for any number of steps within its stack bound. |
| Lockstep CPU/Wasm CFG translation validation | `cfgTv_simulation` ([`Core/CfgTv.lean`](../lean/MallowCert/Core/CfgTv.lean)), `x86_checkObject_cfg_tv_sound` ([`X86/CfgTv.lean`](../lean/MallowCert/X86/CfgTv.lean)), `arm64_checkObject_cfg_tv_sound` ([`Arm64/CfgTv.lean`](../lean/MallowCert/Arm64/CfgTv.lean)), `wasm_checkObject_cfg_tv_sound` ([`Wasm/CfgTvFfi.lean`](../lean/MallowCert/Wasm/CfgTvFfi.lean)) | Emitted x86-64 ELF, ARM64 ELF/Mach-O, and Wasm32 code simulates `MwIr` across loops, calls, slices, spills, globals, and (on x86-64 & ARM64) scalar control flow, bounds, and addresses inside opaque-vector SIMD procedures. |
| x86-64 return values & specs | `tvCheckProc_sound`, `RunsFor.void_post`, `AuthenticatedProc.sound`, `CalleeSpec.callSafe`, `byteSlice_fold` in [`Tv.lean`](../lean/MallowCert/Tv.lean) and [`Spec.lean`](../lean/MallowCert/Spec.lean) | Emitted machine code matches the source `MWT2` graph (including struct stores, `rodata` LUTs, `mulhi`, void procs, and constant loops), returns only when `requires` hold, and links directly to external Lean 4 specifications. |
| Return values in the ELF | `checkX86Tv_sound` in [`TvFfi.lean`](../lean/MallowCert/TvFfi.lean) | The code validated above is the exact code in the checked ELF object. |
| Termination (`bounded(fuel)`) | `bounded_export_terminates` & `bounded_module_export_terminates` ([`Object.lean`](../lean/MallowCert/Object.lean)), `arm64_bounded_export_terminates` ([`Arm64Object.lean`](../lean/MallowCert/Arm64Object.lean)), `wasm_bounded_export_terminates` ([`WasmObject.lean`](../lean/MallowCert/WasmObject.lean)) | An export marked `bounded(fuel)` halts cleanly within its fuel step bound on x86-64 (including across non-recursive calls), ARM64 (leaf, ELF & Mach-O) and Wasm32 (leaf), with no fault or trap. |
| Concurrent memory (`volatile`) | `export_safe_concurrent` ([`Object.lean`](../lean/MallowCert/Object.lean)), `arm64_export_safe_concurrent` ([`Arm64Object.lean`](../lean/MallowCert/Arm64Object.lean)), `wasm_export_safe_concurrent` ([`WasmObject.lean`](../lean/MallowCert/WasmObject.lean)) | Reads from `volatile` regions may observe arbitrary concurrent external mutations on every load without ever violating memory safety. |
| Constant-time (`secret`) | `ct_trace_eq_of_low_equiv` ([`Core/ConstTime.lean`](../lean/MallowCert/Core/ConstTime.lean)), `x86_const_time_sound` ([`X86/CtSound.lean`](../lean/MallowCert/X86/CtSound.lean)), `arm64_const_time_sound` ([`Arm64/Sound.lean`](../lean/MallowCert/Arm64/Sound.lean)) | Branch directions, memory addresses and division operands are independent of `secret` inputs on x86-64 and ARM64. |
| x86-64 `par for` & hermetic guests | `checkObjectWithPolicy_par_for_sound` and `hermetic_policy_sound` in [`Object.lean`](../lean/MallowCert/Object.lean) | `par for` workers stay inside caller-supplied chunk bounds `[lo, hi)`; `--hermetic` guests have no imports, I/O, unsafe code or writable globals. |
| ARM64 ELF64 and Mach-O | `arm64_checkObject_sound` in [`Arm64Object.lean`](../lean/MallowCert/Arm64Object.lean) | Every reachable state, including bounds-checked NEON `ldr`/`str` Q and nested calls (`mut` → read-only borrows allowed; `Safe.immutable_slice` takes an explicit read-only host-region hypothesis), can take a safe step or stops at an intended trap. Returns restore the frame. |
| Wasm32 | `checkWasmObject_sound` and `wasm_export_safe` in [`WasmObject.lean`](../lean/MallowCert/WasmObject.lean) | The bytes are canonical, every function is well typed, and whole-execution big-step safety holds across structured branches, nested calls, frame restoration, memory permissions, read-only byte preservation and explicit traps. |
| GPU data-race freedom | `Core/RaceFree.lean` + `ptx_certify_sound` / `race_static_sound` / `checkPtxLaunch_sound` / `spirv_checkObject_sound` / `metal_checkObject_sound` / `wgsl_checkObject_sound` | Shared across PTX, SPIR-V, Metal and WGSL: proves global WW, global RW, and shared-memory barrier-epoch race freedom (including bit-partitioned, 2D tiled, and coherent immutable-command-read layouts) alongside bounds, read-only preservation, barrier uniformity and termination. |
| Classic BPF seccomp policies | `compilePolicy_wf`, `compilePolicy_exact`, `compilePolicy_allow_sound`, `compilePolicy_no_prot_exec` in [`Core/SeccompBpf.lean`](../lean/MallowCert/Core/SeccompBpf.lean) | Any compiled policy (including `browserPagePolicy` and `pkg/jit`'s zero-exec filter, for any runtime `selfPid`) passes Linux cBPF bounds/DAG checks, matches the policy predicate exactly, and forbids `PROT_EXEC` on `mmap`/`mprotect`. |
| Multi-call syscall & GPU launch guards | `guard_trace_safe` ([`Core/Guard.lean`](../lean/MallowCert/Core/Guard.lean)), `gpu_launch_guard_trace_safe` ([`Core/GpuLaunchGuard.lean`](../lean/MallowCert/Core/GpuLaunchGuard.lean)), and `x86_guard_module_trace_safe` ([`X86/Guard.lean`](../lean/MallowCert/X86/Guard.lean)) | Checked x86-64 guard exports (`0F 05` `syscall` against an audited 16-syscall Linux table) preserve private-`.bss` invariants, Lock-before-Read, and W^X across **any** arbitrary sequence of host calls; `Core/GpuLaunchGuard` proves policy-bound GPU launch state-machine traces. |
| Ownership tables and traces | `certifyProtocol_sound` in [`ProtocolFfi.lean`](../lean/MallowCert/ProtocolFfi.lean) | In every state a writer is alone. Each listed trace is permitted and leaves nothing outstanding. |
| Calling conventions | `placeParams_no_overlap`, `placeParams_in_bounds` and others in [`Core/Abi.lean`](../lean/MallowCert/Core/Abi.lean) | Arguments never share a register or stack bytes, on SysV, Linux ARM64, Darwin ARM64 and Win64. |
| Scalar and layout rules | `MallowCert.Lang` in [`Lang.lean`](../lean/MallowCert/Lang.lean) | Laws for promotion, casts, shifts, integer operations and data layout |

**Shared by several targets.** The x86-64 and ARM64 back ends place arguments with the tables from `Core/Abi.lean`. The x86-64 and ARM64 checkers share the memory rules in [`Core/Caps.lean`](../lean/MallowCert/Core/Caps.lean), and with SPIR-V the bounds proofs in [`Core/DiffGraph.lean`](../lean/MallowCert/Core/DiffGraph.lean). `Core/Abi.lean` also describes Windows x64, but no back end writes Windows objects. [New ports](porting.md) start from these files.

### Blood code generated from Lean

`mw-gen-blood` writes six Blood modules directly from Lean definitions (7 cascades total). `scripts/build.sh` fails if any is stale.

| Lean source | Generated Blood | Contents |
| --- | --- | --- |
| [`Mach.lean`](../lean/MallowCert/Mach.lean) + [`Object.lean`](../lean/MallowCert/Object.lean) | [`x86_mach_gen.blood`](../compiler/src/isa/x86_mach_gen.blood) | x86-64 instructions, wire schema and safe binary encoder |
| [`Arm64Mach.lean`](../lean/MallowCert/Arm64Mach.lean) | [`arm64_mach_gen.blood`](../compiler/src/isa/arm64_mach_gen.blood) | ARM64 instructions and encoder |
| [`Lang.lean`](../lean/MallowCert/Lang.lean) | [`lang_gen.blood`](../compiler/src/ir/lang_gen.blood) | Scalar and layout rules |
| [`Protocol.lean`](../lean/MallowCert/Protocol.lean) | [`protocol_gen.blood`](../compiler/src/verify/protocol_gen.blood) | Ownership tables |
| [`Core/Abi.lean`](../lean/MallowCert/Core/Abi.lean) | [`abi_gen.blood`](../compiler/src/ir/abi_gen.blood) | C calling conventions |
| [`Core/SeccompBpf.lean`](../lean/MallowCert/Core/SeccompBpf.lean) | [`seccomp_gen.blood`](../pkg/jit/src/seccomp_gen.blood) | Classic BPF seccomp policy compiler (`browserPagePolicy` & zero-exec JIT filter) |

### Counting theorems

The two counts below measure different things, so we never quote one without the other.

- **1,718 source declarations.** This counts every `theorem` written under `lean/MallowCert/`. Of these, 1,461 lines start with `theorem ` and the other 257 carry an attribute or modifier such as `@[simp]`, `private` or `protected`.
- **23,307 distinct audited environment theorems** (24,821 summed across the 15 individual audits before subtracting 1,514 shared-module overlaps: `Core.RaceFree`'s 126 theorems are checked by all four GPU audits, `MallowCert.Lang`'s 396 theorems are checked by both `Audit` and `LangAudit`, and `Core.{Abi, Caps, ConstTime, DiffGraph}`'s 740 theorems are checked by both `Audit` and `CoreAudit`), plus **80 `LeanSpecDemo` theorems**. Environment totals include helper and equation theorems generated by Lean; they measure audit coverage, not hand-written proof count.

| Audit | Environment theorems | Native `bv_decide` checks |
| --- | ---: | ---: |
| [x86-64](../lean/MallowCert/Audit.lean) | 9,927 | 132 |
| [ARM64](../lean/MallowCert/Arm64Audit.lean) | 4,367 | none allowed |
| [PTX](../lean/MallowCert/PtxAudit.lean) | 2,607 | none allowed |
| [Wasm32](../lean/MallowCert/WasmAudit.lean) | 1,651 | 4, also counted under x86-64 |
| [Return values & specs](../lean/MallowCert/TvAudit.lean) | 1,205 | 115 |
| [SPIR-V](../lean/MallowCert/Spirv/Audit.lean) | 1,034 | none allowed |
| [Shared core](../lean/MallowCert/Core/CoreAudit.lean) | 1,015 | none allowed |
| [Syscall & GPU guards](../lean/MallowCert/GuardAudit.lean) | 730 | none allowed |
| [x86-64 CFG-TV](../lean/MallowCert/X86/CfgTvAudit.lean) | 724 | none allowed |
| [Language rules](../lean/MallowCert/LangAudit.lean) | 396 | 31, also counted under x86-64 |
| [Seccomp BPF](../lean/MallowCert/SeccompAudit.lean) | 286 | none allowed |
| [Wasm32 CFG-TV](../lean/MallowCert/Wasm/CfgTvAudit.lean) | 284 | none allowed |
| [Metal](../lean/MallowCert/Metal/Audit.lean) | 220 | none allowed |
| [Ownership protocols](../lean/MallowCert/ProtocolAudit.lean) | 218 | none allowed |
| [WGSL](../lean/MallowCert/Wgsl/Audit.lean) | 157 | none allowed |
| **15 audits (distinct)** | **23,307** *(raw sum 24,821)* | **247 unique** *(+1 demo)* |

**Axioms.** The audits fail the build on any axiom outside a fixed list. **Eleven of the fifteen audits** allow **only** Lean's standard three (`propext`, `Classical.choice` and `Quot.sound`). Four (`Audit`, `WasmAudit`, `TvAudit`, `LangAudit`) also allow closed `bv_decide` checks, where a SAT certificate is checked by compiled native code instead of the Lean kernel (247 unique checks across the 15 audits plus 1 in `LeanSpecDemo`, adding Lean's compiler to what you trust for those four).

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
| `check --assumptions` | Lists every `unsafe` procedure and block, unresolved `extern proc`, host executor and I/O completion, GPU alignment preconditions, and (when combined with `--certify-inproc`) any `uncompared-tv:` procedures skipped by CFG-TV. It does not list the rest of the [launch contract](#ptx). |
| `export-lean` / `diff-lean` | `export-lean` writes a Lean 4 module embedding the certified x86-64 ELF and `MWT2` theorem hooks (supports `--only <name>` and internal procs). `diff-lean` differentially tests a Mallow proc against a Lean definition and shrinks counterexamples before proving. |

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

All three CPU/Wasm targets (`x86-64`, `ARM64`, and `Wasm32`) run lockstep CFG-level IR-to-machine translation validation built on a single shared Lean engine ([`Core/CfgTv.lean`](../lean/MallowCert/Core/CfgTv.lean), `cfgTv_simulation`):

- **Eligible across all three targets:** integer, boolean, slice, pointer, pool, layout, and global procedures with arbitrary loops, internal calls (ABI call-return summaries preserving callee-saved registers and disjoint private spill slots), spills, and `rodata` loads. On x86-64 and ARM64, procedures containing SIMD instructions (`v128`/`v256`/`v512`, NEON, AVX2, AVX-512) are also compared for all scalar control flow, `.len` checks, bounds guards, memory addresses, calls, and spills while treating vector register payloads as opaque.
- **Not eligible (skipped transparently):** scalar floating-point ABI procedures (`floating point`), procedures exceeding the direct-register ABI limit, stack-slot / local-storage / view procedures, or target-specific runtime guards.
- **No silent skipping:** every certified `build`, `check --certify-inproc`, and `verify` prints `tv: compared N/M procs` (with skip-reason breakdown). Pass `--tv-report` to list every procedure and its status/reason, `--require-tv <proc>` (repeatable) or `--require-tv-all` to fail closed if any required procedure was not compared, or `--certify-inproc --assumptions` to surface `uncompared-tv:` lines.
- **Return values & Lean specs on x86-64 (`MWT2`):** in addition to `X86/CfgTv`, `--emit elf` runs `Tv.lean` (`MWT2`) for pure/struct-mutating integer, `bool`, `rodata` LUT, `mulhi`, and constant-loop procedures, proving return values, struct stores, and exact `requires` trapping, and linking directly to external Lean 4 specs via `mallow export-lean` and `mallow diff-lean`.
- **The starting point is the IR.** The IR serializer ([`x86_cfg_tv.blood`](../compiler/src/emit/x86_cfg_tv.blood), [`arm64_cfg_tv.blood`](../compiler/src/emit/arm64_cfg_tv.blood), [`wasm_cfg_tv.blood`](../compiler/src/emit/wasm_cfg_tv.blood), [`tv_wire.blood`](../compiler/src/verify/tv_wire.blood)) is trusted. Parsing, expansion and lowering are not covered.

The x86-64 and ARM64 models treat SIMD lane values and floating-point arithmetic results as opaque values. That proves memory safety and scalar control/address correspondence inside SIMD kernels, while leaving vector arithmetic correctness to differential tests.

### Bounded and hermetic guests

- **`bounded(fuel)`** works on **x86-64 (including non-recursive calls via `bounded_module_export_terminates`), ARM64 (leaf, ELF & Mach-O) and Wasm32 (leaf)**. It charges one unit of a `u64` argument for each loop iteration and returns 0 when it runs out. Lean proves the step bound directly on the emitted machine code (`bounded_export_terminates`, `bounded_module_export_terminates`, `arm64_bounded_export_terminates`, `wasm_bounded_export_terminates`). Cannot combine with unsafe code, I/O, `requires` or `ensures`.
- **`--hermetic`** (x86-64) refuses writable globals, externs, I/O and unsafe code, in the front end and again in Lean (`hermetic_policy_sound`). It does not limit time.
- **Neither is a process sandbox.** [`pkg/jit`](../pkg/jit/README.md) runs guests inside a zero-`PROT_EXEC` Linux seccomp sandbox generated from Lean (`Core/SeccompBpf.lean` → `seccomp_gen.blood`), with `INT3` (`0xCC`) trap-filled pre-mapped slots, three-slice contracts (`CallShape.ThreeSlices`) and TOCTOU-hardened atomic `verify_and_publish`.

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

#### Write and read-write races

All four GPU backends (`PTX`, `SPIR-V`, `Metal`, `WGSL`) share [`Core/RaceFree.lean`](../lean/MallowCert/Core/RaceFree.lean) and prove:

1. **Global write-write and read-write freedom** when static indices keep accesses disjoint (including split-lane `(tid >> k, tid & (2^k - 1))` indices) or for every legal launch of up to three workgroups on PTX. `out[i] = out[i + 1]` is rejected across all four GPU formats.
2. **Workgroup shared-memory barrier-epoch freedom:** every cross-lane read/write to shared memory must be separated by a uniform `barrier()`, including across loop backedges.
3. **Exact launches of any size (PTX):** `mallow verify k.ptx --against k.mlw --launch grid.ptl1` proves one concrete launch (grid size, buffer addresses/lengths and scalars) free of races (`checkPtxLaunch_sound`).

What stays outside the static proof:

- **More than three workgroups on PTX** without static disjointness or `--launch grid.ptl1`.
- **Indices loaded from memory,** such as `out[ix[i]] = v`, or bounded by a loaded value.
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

- **Shared data-race checker.** All three share [`Core/RaceFree.lean`](../lean/MallowCert/Core/RaceFree.lean) with PTX, rejecting colliding global writes (`out[0] = v`), global read-write races (`out[i] = out[i + 1]`), and unsynchronized shared-memory accesses (including missing loop-backedge barriers). Indices loaded from memory stay outside the static check.
- **Floating-point results are arbitrary values** in the models, as on PTX.
- **The host contract** is the same as for PTX: true lengths, separate writable buffers and the kernel's `requires` clauses. Metal hosts also pass each buffer length as a constant and must dispatch whole threadgroups.
- **`mallow verify` can't read these files.** Lean checks them once, when they are built.

### `requires` at the boundary

A violated `requires` on a safe export stops the program instead of running the body.

| Target | What happens |
| --- | --- |
| x86-64 | `ud2`. For [eligible procedures](#translation-validation-cfg-tv-and-return-values), Lean proves it traps on exactly the violating inputs. |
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
./scripts/build.sh                              # builds Lean, runs all 15 audits, builds target/mallow
grep -rh '^theorem ' lean/MallowCert | wc -l    # 1461
grep -rhE '^\s*(private |protected |@\[[^]]*\] ?)*theorem ' lean/MallowCert | wc -l  # 1718
target/mallow check --deny-unsafe --certify-inproc --assumptions examples/find_byte.mlw
target/mallow build --deny-unsafe --emit elf examples/find_byte.mlw -o /tmp/find.o
target/mallow verify /tmp/find.o --against examples/find_byte.mlw
bash tests/smoke.sh target/mallow               # all 42 pkg kernels, 7 guard suites, 43 workspace tests
(cd compiler && BLOOD_JOBS=2 blood test -k "Lang oracle")  # needs QEMU, Node and an NVIDIA GPU
```
