# Mallow Build Status & Roadmap

Snapshot of what is shipped on `main` (Wave 12–13A Lockstep Hardening, Red-Diff Cleanup, and Shared CPU `regalloc.blood` complete).

---

## 1. What We Have Built (Merged & Verified on `main`)

### Formal Verification & Lean 4 Proof Stack (**14 Audits · 23,303 Distinct Audited Theorems · 1,676 Source Declarations · 5 Generated Blood Modules**)
- **23,303 distinct audited Lean 4 environment theorems across 14 audits** (24,817 summed across individual audits before subtracting 1,514 shared-module overlaps, plus 80 `LeanSpecDemo` theorems; `0` `sorry`, `0` forbidden axioms; **10 of 14 audits** allow ONLY `[propext, Classical.choice, Quot.sound]` with zero `bv_decide`; 247 unique `bv_decide` checks total across the other four):
  - `Audit` (x86-64): **9,563** · `Arm64Audit`: **4,906** · `PtxAudit`: **2,646** · `WasmAudit`: **1,651** · `TvAudit`: **1,205** (+80 demo) · `Spirv.Audit`: **1,034** · `CoreAudit`: **1,015** · `GuardAudit`: **730** · `X86.CfgTvAudit`: **724** · `LangAudit`: **396** · `SeccompAudit`: **286** · `Wasm.CfgTvAudit`: **284** · `Metal.Audit`: **220** · `Wgsl.Audit`: **157**
- **L0 Encoder TCB Closure Across BOTH CPUs (0 `bv_decide`):**
  - **x86-64 (`X86/EncodeSound.lean` + `Object.lean`):** `encode_eq_imp_step_eq` & `encodeProc_sound`.
  - **ARM64 (`Arm64/EncodeSound.lean` + `Arm64Object.lean`):** `arm64_encode_eq_imp_step_eq` & `checkedEncoding_sound` on canonical 32-bit instruction encodings.
- **Full 3-Target Lockstep CFG-TV (`Core/CfgTv.lean`, `cfgTv_simulation`, 0 `bv_decide`):**
  - **x86-64 (`X86/CfgTv.lean`, `X6T1`, 724 theorems):** proves scalar control flow, bounds, calls, stack arguments, spills, globals, and scalar guards/addresses inside opaque-vector AVX2/AVX-512 procedures against `MwIr` (**89.0%** browser coverage, 0 mismatches).
  - **ARM64 (`Arm64/CfgTv.lean`, `A6T1`, ELF64 & Mach-O):** full parity with x86-64 including incoming & outgoing stack arguments (>8 words on Linux AAPCS64 and Darwin packed Mach-O) and opaque-vector NEON procedures (**89.1%+** browser coverage, 0 mismatches).
  - **Wasm32 (`Wasm/CfgTv.lean`, `W3T1`, 284 theorems):** proves scalar control flow, bounds, calls, and values against `MwIr` on the same shared engine.
  - **Zero silent skips (`TvCoverageReport` CLI):** every certified `build`, `check --certify-inproc`, and `verify` prints `tv: compared N/M procs` with skip-reason breakdowns; `--tv-report`, `--require-tv`, `--require-tv-all`, and `--assumptions` (`uncompared-tv:`) enforce transparent coverage.
- **Shared ISA-neutral `Core/` cascades & L1 Lockstep:**
  - **`Core/ConstTime.lean`** across x86-64 (`x86_const_time_sound`) and ARM64 (`arm64_const_time_sound`, including per-procedure `secret` masks and indexed `ptr<T>` / `slice<T>` stores — **13/13** browser ARM64 TLS roots certified!).
  - **`Core/RaceFree.lean`** across ALL 4 GPU targets (`PTX`, `SPIR-V`, `Metal`, `WGSL`): global WW + global RW + shared-memory barrier-epoch race freedom, bit-partitioned and 2D tiled disjointness, coherent immutable command reads (including CTA-uniform immutable-load early returns before `barrier()`), bitwise-OR shared bounds, and exact failing write-site diagnostics.
  - **Concurrent `volatile` shared-memory proofs** and **`bounded(fuel)` termination proofs** across ALL 3 CPU/Wasm targets (cross-call non-recursive fuel on x86-64 via `bounded_module_export_terminates`; leaf on ARM64 & Wasm32).
  - **`Core/SeccompBpf.lean` (`SeccompAudit`, 286 theorems)** and **`Core/Guard.lean` / `Core/GpuLaunchGuard.lean` / `X86/Guard.lean` (`GuardAudit`, 730 theorems)**.

### Shared CPU Backend, Primitives & Red-Diff Cleanup
- **Unified CPU Register Allocation (`regalloc.blood` shared by BOTH `x86.blood` & `arm64.blood`):**
  - Moving `x86.blood` (`-820` LOC) onto shared `regalloc.blood` cut browser x86-64 code size by **-11.83%** (`783,400 → 690,743` insns), cut x86-64 loop stack ops by **-24.05%** (`64,708 → 49,146`; `wasm_hot` `490 → 185`, `invertP256` `244 → 100`, `tls_p256` `856 → 409`), halved x86 ≥1.5× ARM64 blowups (`302 → 146`), and cut ARM64 empty jump trampolines by **-47.72%** (`6,890 → 3,602`).
- **Wave 13A Red-Diff Cleanup (`-11,394` LOC net):** deleted unlowered `own.blood`/`Protocol*` (`-1` dead audit, `-1` generated file), untrusted Blood SAT/LRAT/Farkas `solver.blood`/`equiv.blood`/`law ... equiv` (keeping plain compile-time constant `law`), `par for`/`X86/Chunks.lean`, and stale JSX docs.
- **Per-Target Safe Primitives:**
  - **x86-64:** hardware crypto (`vaes*`/`vpclmulqdq`/`sha256*`), 40/40 video AVX2 ops, AVX-512 VNNI `{1to16}`, symmetric `store_u16_le`/`store_u32_le`/`store_u64_le`.
  - **ARM64 (ELF64 & Mach-O):** bounds-checked NEON `ldr`/`str` Q + 27 NEON ops + `udot`/`usdot`, wired source-level crypto (`aese`/`aesmc`/`pmull`/`pmull2`/`sha256*`), symmetric `store_u16_le`/`store_u32_le`/`store_u64_le`, constant folding, widened division & length-minus-sum proofs (**136/143** browser ARM64 roots = **100%** of ARM64-compatible roots!).
  - **Wasm32:** `wasm_export_safe`, `wasm_checkObject_cfg_tv_sound`, `store_u16_le`/`store_u32_le`/`store_u64_le`.
  - **All 4 GPU targets:** `pkg/paint` 0-bit-diff across all 9 CPU & GPU targets; **86/86** `mallow-llm` PTX kernels certified.

---

## 2. Queued Next (Bottom-Up L0–L2 Polish)

1. **Replace `views.blood` proc-cloning magic** with plain `(ptr, len)` slice construction.
2. **Unify L2 & delete legacy `Tv.lean` (`MWT2`):** re-base `export-lean` / `Spec.lean` onto `Core/CfgTv.lean`, then delete `Tv.lean`, `TvFfi.lean`, `TvAudit.lean`, and `tv_wire.blood` (`-1,400` Blood LOC, `-115` `bv_decide` checks!).
3. **Finish L1 lockstep:** cross-call `bounded(fuel)` on ARM64 & Wasm32; ARM64 NEON lane shifts (`shl`/`ushr`/`sshr`/`sli`/`sri` for ChaCha20); guard PTX coherent-read retry so unrelated rejections don't double refusal time; shrink `lean_cert.blood`.
