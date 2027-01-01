# Mallow Build Status & Roadmap

Snapshot of what is shipped on `main` (Wave 11 Lockstep Core Hardening complete).

---

## 1. What We Have Built (Merged & Verified on `main`)

### Formal Verification & Lean 4 Proof Stack (**15 Audits · 23,307 Distinct Audited Theorems · 1,718 Source Declarations · 7 Cascades**)
- **23,307 distinct audited Lean 4 environment theorems across 15 audits** (24,821 summed across individual audits before subtracting 1,514 shared-module overlaps, plus 80 `LeanSpecDemo` theorems; `0` `sorry`, `0` forbidden axioms; **11 of 15 audits** allow ONLY `[propext, Classical.choice, Quot.sound]` with zero `bv_decide`; 247 unique `bv_decide` checks total across the other four):
  - `Audit` (x86-64): **9,927** · `Arm64Audit`: **4,367** · `PtxAudit`: **2,607** · `WasmAudit`: **1,651** · `TvAudit`: **1,205** (+80 demo) · `Spirv.Audit`: **1,034** · `CoreAudit`: **1,015** · `GuardAudit`: **730** · `X86.CfgTvAudit`: **724** · `LangAudit`: **396** · `SeccompAudit`: **286** · `Wasm.CfgTvAudit`: **284** · `Metal.Audit`: **220** · `ProtocolAudit`: **218** · `Wgsl.Audit`: **157**
- **Full 3-Target Lockstep CFG-TV (`Core/CfgTv.lean`, `cfgTv_simulation`, 0 `bv_decide`):**
  - **x86-64 (`X86/CfgTv.lean`, `X6T1`, 724 theorems):** proves scalar control flow, bounds, calls, spills, globals, and scalar guards/addresses inside opaque-vector AVX2/AVX-512 procedures against `MwIr`. Catches safety-preserving ELF mutations (`8/8` + SIMD mutations).
  - **ARM64 (`Arm64/CfgTv.lean`, `A6T1`, ELF64 & Mach-O):** proves scalar control flow, bounds, calls, spills, globals, and scalar guards/addresses inside opaque-vector NEON procedures against `MwIr`. Catches real historical `80bff0a` Mach-O register-allocator bugs (`x0`, `x8`) and safety-preserving NEON mutations.
  - **Wasm32 (`Wasm/CfgTv.lean`, `W3T1`, 284 theorems):** proves scalar control flow, bounds, calls, and values against `MwIr` on the same shared `Core/CfgTv.lean` engine (`10/10` safety-preserving Wasm mutations rejected).
  - **Zero silent skips (`TvCoverageReport` CLI):** every certified `build`, `check --certify-inproc`, and `verify` prints `tv: compared N/M procs` with exact skip-reason breakdowns; `--tv-report`, `--require-tv <proc>`, `--require-tv-all`, and `--assumptions` (`uncompared-tv:`) enforce transparent coverage across all three targets.
- **X86 Encoder TCB Closure (`X86/EncodeSound.lean` + `Object.lean`):**
  - Checked inverse `checkedEncode` proving `encode_eq_imp_step_eq` and `encodeProc_sound` with only `[propext, Classical.choice, Quot.sound]`: any two checked instructions with identical bytes, fixups, branch targets, and annotations have identical `stepInsn` behavior.
- **Shared ISA-neutral `Core/` cascades (Principle #10):**
  - **`Core/RaceFree.lean`** cascaded across ALL 4 GPU targets (`PTX`, `SPIR-V`, `Metal`, `WGSL`): global WW + global RW + shared-memory barrier-epoch race freedom, bit-partitioned `(tid >> k, tid & (2^k - 1))` and 2D tiled disjointness, coherent immutable command reads, sound PTX diamond-merge path join, and bitwise-OR shared-memory bounds.
  - **`Core/GpuLaunchGuard.lean`** (`GuardAudit`, 730 theorems): policy-bound GPU launch state-machine trace safety (`gpu_launch_guard_trace_safe`) alongside multi-call Linux x86-64 syscall guards (`guard_trace_safe`, `x86_guard_module_trace_safe`).
  - **`Core/ConstTime.lean`** cascaded across x86-64 (`x86_const_time_sound`) and ARM64 (`arm64_const_time_sound`), exposed via `secret`.
  - **Concurrent `volatile` shared-memory proofs** across ALL 3 CPU/Wasm targets (`export_safe_concurrent`, `arm64_export_safe_concurrent`, `wasm_export_safe_concurrent`).
  - **`bounded(fuel)` termination proofs** across ALL 3 CPU/Wasm targets, including **cross-call non-recursive fuel on x86-64** (`bounded_module_export_terminates`), plus leaf termination on ARM64 & Wasm32.
  - **CPU `par for` caller-bounds proof** (`checkObjectWithPolicy_par_for_sound`).
  - **`Core/SeccompBpf.lean` (`SeccompAudit`, 286 theorems):** Lean-compiled classic BPF policy generator (`pkg/jit/src/seccomp_gen.blood`, proving `compilePolicy_wf`, `compilePolicy_exact`, `compilePolicy_allow_sound`, `compilePolicy_no_prot_exec`).
- **Lean Spec → Assembly Bumper Cars (`Tv.lean` + `MallowCert.Spec` + `mallow export-lean` v2 + `mallow diff-lean`):**
  - Full `MWT2` wire support for `rodata` LUTs, fixed-size structs, ordered stores, `mulhi`, void struct-mutating procs, boolean `&`/`|`/`^`, constant-count unrolled loops, bounded predicate reordering (`or-of-and-pairs`), `--only <name>`, internal procs, and counterexample-shrinking `mallow diff-lean` (verified on Lean 4.37.0 and `slean` 4.36.0).

### Targets, SIMD/Crypto ISA & Compiler Ergonomics
- **x86-64 ELF64 & Static Archives (`.a`):**
  - Hardware crypto ISA (`vaesenc`, `vaesenclast`, `vaeskeygenassist`, `vpclmulqdq`, `sha256rnds2`, `sha256msg1`, `sha256msg2` — 30,976/30,976 GNU `as` parity), 40/40 video AVX2 ops, AVX-512 VNNI `{1to16}`, intra-`.text` PC32 call resolution, `--hermetic`, `bounded(fuel)` (incl. calls), `secret`, `volatile`.
- **Apple Silicon & Linux ARM64 (ELF64 & Mach-O):**
  - Shared `regalloc.blood` + 1-to-1 rewrite (**3.0× fewer insns, 9.5× fewer spills**, up to **8.2× faster** live on M4 Pro).
  - **NEON video & hot-path cascade:** bounds-checked `ldr`/`str` Q + 27 NEON ops + `udot`/`usdot` (`458/458` Clang word parity, verified live on Apple M4 Pro and QEMU) alongside hardware crypto (`aese`, `aesmc`, `pmull`, `sha256*`) and carry arithmetic (`adds`/`adcs`/`subs`/`sbcs`).
  - Widened signed-word division guards (`SXTW -> CMP X -> SDIV W`, `csel`, odd divisors `(y|1)`, transitive `prove`, GCD loop rebinding).
- **Wasm32:** `wasm_export_safe`, `wasm_checkObject_cfg_tv_sound`, `wasm_bounded_export_terminates`, `wasm_export_safe_concurrent` (live Node / V8).
- **All 4 GPU targets (PTX, SPIR-V, Metal, WGSL):** First-class `TargetArch` + `match target`, INT8 Tensor Cores on PTX, live Vulkan 1.4, live Apple M4 Pro Metal GPU, Naga-validated WGSL, unified `Core/RaceFree.lean`, portable GPU selection phis / scalar inline returns / checked shifts & division.
- **Language & Compiler Hardening:**
  - Trailing block parameters (`body: block(...)`), read-only & writable array params (`tab: [T; N]`, `mut tab: [T; N]`), and `mut u32x4`/`f32x4` on `inline proc` (cut `mallow-llm`'s four decode kernels from 620 → 293 lines with identical bits).
  - Eliminated exponential sub-slice call cloning (`6_subslice_every_path` & 24-deep diamond certify in milliseconds and ~25 MB RSS), fixed DBM fact-retention projection (`4_real_region`), fixed `rodata`-to-`slice` static `.len` folding across all targets, isolated imported private `const`/`inline proc`/`rodata` hygiene, added `W0609` parameter-shadowing lint, and fixed nested-loop back-edge widening.
- **Stdlib & Sandboxing (`pkg/`):**
  - **`pkg/paint`** bit-exact 0-bit-diff across 26.6 MB on **all 9 CPU & GPU targets**.
  - **`pkg/jit` v3 (0 C, 33/33 live Linux tests):** Lean-generated zero-`PROT_EXEC` seccomp filter, `CallShape.ThreeSlices`, `INT3` trap-filled slots, TOCTOU-hardened atomic `verify_and_publish`.

---

## 2. Queued Next (Post-Hardening Polish)

1. **PTX CTA-uniform immutable-load early return** (`astra_batch_uniform.mlw`) and reporting the exact failing write site in `Ptx/RaceFree.lean` diagnostics.
2. **Remaining ARM64 browser roots** (remaining memory-bound / unaligned multi-byte store-to-byte-slice patterns from `mallow-browser`).
3. **Browser page-start guard adaptation** (`pageStartGuard` descriptor keep-list, socket receive, and shared-memory map before lock).
4. **Longer-term (`WISHLIST.md`):** Extend `bounded(fuel)` cross-call termination to ARM64 & Wasm32; retire `lean_cert.blood` and `solver.blood` into Lean; scalar-to-SIMD equivalence in `Tv.lean`; Colab uncontended L4/A100/H100 benchmarks.
