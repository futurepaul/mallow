# Mallow Build Status & Roadmap

[v0.2.0](https://github.com/futurepaul/mallow/releases/tag/v0.2.0) is the latest published binary release. [Build from source](../README.md#build-from-source) for the changes on `main`.

## What shipped on main

**[20 Lean audits](verification.md#counting-theorems) cover 35,033 environment theorems. Four demos add 543, for 35,576 total.** The counts include Lean-generated helpers and overlap between audits. [`ArithFlagsAudit`](../lean/MallowCert/Core/ArithFlagsAudit.lean) accounts for 300 of the audit total. Allowed axioms are `[propext, Classical.choice, Quot.sound]`. **0 `sorry`**, [`bv_decide` **0/0**, `maxHeartbeats` **29/29**](../lean/ratchet.txt).

### Hot loops and VM dispatch

| On `main` since v0.2.0 | What you can check |
| --- | --- |
| [Lowering Checker](verification.md#lowering-checker) | Inspect `--report-proc NAME` or `--lowering-report`. Require `pin lease`, `no_spill`, `no_bounds_checks` or `table match` (`E0801`–`E0804`). Warnings `W0801`–`W0804` default on. `--lowering-root-only` filters reports and warnings. `--strict-lowering` promotes warnings and `-Wno-lowering` silences them. |
| [Closed procedure tables](verification.md#closed-procedure-tables) | On x86-64 ELF, ARM64 ELF/Mach-O and Wasm32, dispatch to a handler or default without growing the stack. CFG-TV checks the destinations. Secret indices and mixed tail/non-tail cycles are rejected. |
| [Paired arithmetic](verification.md#paired-arithmetic) | On the same targets, `add_ovf`, `sub_ovf`, `mul_ovf`, `add_carry` and `sub_borrow` produce a word and a flag. [Parity tests](../compiler/tests/arith_flags.py) found 0 differing bits across 88,520 results per target. |
| [Private `cold proc`](verification.md#cold-procedures) | Native callees preserve extra integer registers and low 64-bit FP lanes. [VM and filter benchmarks](comparison.md#what-that-buys-in-a-real-application) passed `no_spill` in the hot loop. |
| [Native slices](verification.md#guarded-arenas-and-byte-offsets) | `guarded_u32` makes the MMU reservation an explicit host assumption. Independently, SIMD loads and stores accept byte offsets into word slices on x86-64 ELF and ARM64 ELF/Mach-O. |

### AVX-512 byte operations

[`Core/Simd`](../lean/MallowCert/Core/Simd.lean) models VBMI byte permutations (`vpermb`, `vpermi2b`), VBMI2 compression and expansion (`vpcompressb`, `vpexpandb`) and opmask operations. `vpmovb2m`, `vpcmpeqb` and `vpcmpgtb` produce masks. Combine them with `kand`, `kor`, `kxor` or `knot` and move them into general-purpose registers with [`kmovToGpr`](../lean/MallowCert/Mach.lean). The [Zen 5 suite](../tests/simd_vbmi_golden/run.sh) compared 3,556 hardware results with Lean and found **0 differing bits**.

[UTF-8 and Base64](../pkg/README.md#utf-8-and-base64) use CPUID dispatch to select the VBMI tier on supported x86-64 CPUs. Across native and Wasm32 tiers, 11,876,320 differential checks found no discrepancies.

### Dispatch and data layout

- [Dense runtime integer `match`](verification.md#dense-integer-match) uses bounds-checked tables on x86-64 ELF, ARM64 ELF and Mach-O, and `br_table` on Wasm32. CFG-TV checks destinations and the constant-time checker rejects secret selectors.
- [Raw `\x80` through `\xFF` escapes](../compiler/src/emit/elf_x86_tests.blood) preserve their bytes in string literals, `rodata` and `emit u8`. `mallow fmt` round-trips them without inserting Unicode replacement characters.
- On x86-64, ARM64 and Wasm32 the linker deduplicates identical immutable `rodata` at the strongest requested alignment. Mutable globals stay separate. The x86-64 workspace linker now drops unreachable dependency procedures and their dead private data.

### Linux x86-64 hosts

- [`pkg/iouring`](../pkg/iouring/README.md) ships a zero-C proactor. [`IoRingGuard`](verification.md#linux-io_uring) proves buffer and direct descriptor lifetime rules across calls to checked guard code. [`mallow-httpd`](../showcases/mallow-httpd/README.md) uses the ring package for HTTP keep-alive. [`bgrep`](../benchmarks/bgrep/README.md) uses it for single-threaded small-file walks.
- [`pkg/jit`](../pkg/README.md#copy-and-patch-jit) compiles VM bytecode from certified stencils and publishes it to pre-mapped slots without spawning a compiler. [The proof](verification.md#copy-and-patch-jit) covers the patch rules. The broker and Linux remain trusted.

### What the checker covers

| Target | Proofs on certified artifacts |
| --- | --- |
| x86-64 ELF, ARM64 ELF and Mach-O, Wasm32 | Canonical instruction encodings, memory safety, concurrent writers with `volatile`, [`--hermetic` and `bounded(fuel)` including table tail-call cycles](verification.md#bounded-and-hermetic-guests). A violated export [`requires`](verification.md#requires-at-the-boundary) traps before stores, calls or a normal return. |
| Eligible `secret` exports on all three | Architectural noninterference for branches, addresses and division operands. For [Wasm32](../lean/MallowCert/Wasm/Ct.lean), use frame-free, unmetered leaves with public control flow. JIT timing and speculation are outside the model. |
| PTX, SPIR-V, Metal and WGSL | Bounds, termination, matching barriers and [race freedom within the reported launch scope](verification.md#write-and-read-write-races). GPU hosts enforce `requires`. |
| PTX | [`Core/RaceFree`](../lean/MallowCert/Core/RaceFree.lean) handles XOR swizzles (`sw` and `sw ^ 1`), quotient/remainder grids (`group_id.x / m` and `group_id.x % m`) with stride and overflow bounds, and [one-barrier double buffering](../benchmarks/ptx_pingpong/README.md). |
| SPIR-V, Metal and WGSL | Up to 32 [typed scalar parameters](../lean/MallowCert/Core/GpuScalar.lean) (`u32` or `f32`) in one immutable block. Live Vulkan and Metal checks ran on an RTX 5070 Ti and Apple M4 Pro respectively. Naga validated WGSL. |

### Translation validation

[`Core/CfgTv`](../lean/MallowCert/Core/CfgTv.lean) checks eligible procedures on x86-64 (`X6T1`), ARM64 (`A6T1`), Wasm32 (`W3T1`) and PTX (`PXT1`). The limits are 65,536 blocks per procedure and 32,768 operations per block. Read `--tv-report`. Use `--require-tv-all` to reject skips.

- **PTX** compared **1/1 procedures** in each of 22 package kernels and [four examples](../compiler/src/emit/ptx_cfg_tv_tests.blood). It rejected safety-valid changes to arithmetic, comparisons, constants, addresses, stored values and barriers.
- **[Integer SIMD](../lean/MallowCert/Core/Simd.lean)** runs by default wherever native CFG-TV runs. SSE, AVX2, AVX-512 and NEON share lane semantics. [x86-64](../compiler/src/emit/x86_cfg_tv_tests.blood) and [ARM64](../compiler/src/emit/arm64_cfg_tv_tests.blood) rejected **14/14** mutations with fresh safety certificates, including `vpaddb` → `vpsubb` and NEON `add` → `sub`. Measured x86-64 overhead was under a millisecond.
- **[Scalar IEEE-754](../lean/MallowCert/Core/Ieee754.lean)** uses pure `BitVec` binary32 and binary64 models. All four backends check supported scalar operations, including PTX flush-to-zero modifiers. [Hardware tests](../tests/ieee754_golden/README.md) compared **2,786,076 results with 0 differing bits** across Ryzen, M4 Pro, Node Wasm32 and RTX 5070 Ti PTX `.rn` and `.ftz`. Packed floating-point SIMD and approximate GPU operations still need independent numeric tests.
- **Browser coverage** on x86-64 reached **15,490/15,629 procedures (99.11%)** across 151 roots with zero mismatches. The remaining 139 skips involved local storage or views. This measures translation coverage in that run.

### Proving the answer

`mallow export-lean` connects eligible artifacts on all four comparison targets to [`MallowCert.Spec`](../lean/MallowCert/Spec.lean). A separate proof relates each trace to the intended result.

- [BumperCars](../examples/lean_spec_demo/BumperCars.lean) proves lookup, addition and blending. [CrossTarget](../examples/lean_spec_demo/CrossTarget.lean) proves `srcOver` for all 16,777,216 byte triples on x86-64 ELF, ARM64 ELF and Mach-O, and Wasm32.
- [`mallow import-wasm`](../examples/wasm_oracle_demo/README.md) uses a pure Rust fallback compiled to Wasm as the oracle. Lean proves the native blend against the exact binary for all triples and the x86-64 HTML classifier for all 256 bytes.
- [DeterministicSim](../examples/deterministic_sim/README.md) proves **0 ULP** for the updated position in a symplectic Euler step on x86-64, ARM64, Wasm32 and PTX. It assumes separate nearest-even `f32` operations, gradual underflow and no NaN intermediates or results. Ryzen, Node Wasm32 and RTX 5070 Ti also agreed on 16,384 live states.

### Compiler and regression checks

The [expander](../compiler/src/syntax/expand.blood) resets `MAX_EXPANDED_STMTS` at each procedure (100,000 statements per procedure, 1,000,000 per module). `E0204` names the procedure that exceeded its budget. Diagnostics show a window around the caret for source lines longer than 200 characters.

The uncached compiler suite passed **910/910** tests. Both [Mallow](../skills/mallow/check.sh) and [Benchmax](../skills/benchmax/check.sh) skill checks passed. [Smoke tests](../tests/smoke.sh) passed for 50 package kernels, seven guard suites and 40 workspace tests. The separate [ring](../pkg/iouring/build.sh) and [JIT](../pkg/jit/build.sh) suites passed 6/6 and 39/39 tests respectively on Linux x86-64 with Blood 0.0.30.

Lean generates [ten Blood modules](verification.md#blood-code-generated-from-lean). [Check all three generators](verification.md#reproduce-it) when changing the compiler, `io_uring` ABI or JIT stencil catalog.

The CPU emitters record definitions, uses and clobbers for the shared allocator. An independent forward dataflow pass checks the allocation. Lean checks the final artifact against the policy, keeping register allocation and object construction [outside the safety trust boundary](verification.md#trusted-computing-base). Lean also proposes and checks invariants for x86-64, ARM64, Wasm32 and PTX.

`--emit-stats` reports instruction counts, loop stack traffic, self-moves and redundant jumps. The [corpus ledger](../scripts/corpus_ledger.py) checks for new skips and emission regressions across 25 roots and 46 root/target pairs.

## Queued next

1. Extend the CPU and Wasm call rules to split disjoint sub-slices. Replace procedure cloning in `views.blood` with `(ptr, len)` capabilities.
2. Use `--emit-stats` to reduce redundant ARM64 jumps and x86-64 stack operations inside loops.
3. Extend CFG-TV to more local storage, views and runtime guards. The separate object-level `requires` trap proof already applies.
