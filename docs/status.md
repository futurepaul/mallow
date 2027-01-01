# Mallow Build Status & Roadmap

Snapshot of what is shipped on `main` (L0–L2 Bottom-Up Fact-Table Cascades, Zero `bv_decide` Repo-Wide, Lean-Side Invariant Inference Across All 4 Targets, Unified `Core/CfgTv` with Opaque SIMD & Float Coverage, and Verified Record-by-Emission CPU Regalloc).

---

## 1. What We Have Built (Merged & Verified on `main`)

### Formal Verification & Lean 4 Proof Stack (**13 Audits · 24,608 Audited Theorems (+242 Spec/Demo) · 1,721 Source Declarations · 0 `bv_decide` Repo-Wide · 8 Generated Blood Modules**)
- **Zero `bv_decide` across the entire repository** (all 247 legacy native `bv_decide` checks eliminated and permanently forbidden by `lean/ratchet.txt`: `bv_decide_tactic_lines=0`, `max_heartbeats_lines=29`, enforced in `lean/build_static_lib.sh --check-ratchet`). Every theorem across all **13 audits** + `Spec.lean` + `BumperCars.lean` depends **only** on `[propext, Classical.choice, Quot.sound]`, with `0` `sorry` and `0` forbidden axioms:
  - `Audit` (x86-64): **9,735** · `Arm64Audit`: **5,414** · `PtxAudit`: **2,781** · `WasmAudit`: **1,742** · `Spirv.Audit`: **1,034** · `CoreAudit`: **1,015** · `X86.CfgTvAudit`: **814** · `GuardAudit`: **730** · `LangAudit`: **377** · `Wasm.CfgTvAudit`: **303** · `SeccompAudit`: **286** · `Metal.Audit`: **220** · `Wgsl.Audit`: **157** · `Spec`/`BumperCars`: **242**
- **Eight Lean → Blood Fact-Table Cascades (`mw-gen-blood --check`):**
  - `x86_mach_gen.blood` (`Mach.lean`, incl. safe ISA polarity), `arm64_mach_gen.blood` (`Arm64Mach.lean`, incl. NEON lane shifts & crypto), `wasm_mach_gen.blood` (`WasmMach.lean`, 180 constants), `policy_wire_gen.blood` (`PolicyWire.lean`, 78 constants for `MWP1`/`A6P1`/`W3P1`/`PTP1`), `cfg_tv_gen.blood` (`CfgTvWire.lean`, 131 constants for `X6T1`/`A6T1`/`W3T1`), `lang_gen.blood`, `abi_gen.blood`, and `seccomp_gen.blood`.
- **L0 Encoder TCB Closure Across ALL THREE CPU/Wasm Targets (0 `bv_decide`):**
  - **x86-64 (`X86/EncodeSound.lean`):** `encode_eq_imp_step_eq` & `encodeProc_sound`.
  - **ARM64 (`Arm64/EncodeSound.lean`):** `arm64_encode_eq_imp_step_eq` & `checkedEncoding_sound`.
  - **Wasm32 (`Wasm/EncodeSound.lean`):** `wasm_encode_eq_imp_step_eq` & `wasm_checked_step_eq` (permanently audited by `WasmAudit`).
- **Unified 3-Target Lockstep CFG-TV (`Core/CfgTv.lean`, `cfgTv_simulation`, Legacy `Tv.lean` Deleted!):**
  - Deleted legacy straight-line `Tv.lean`, `TvFfi.lean`, `TvAudit.lean`, and `tv_wire.blood` (**−4,044 net LOC**) and re-based `Spec.lean`, `mallow export-lean`, and `examples/lean_spec_demo/BumperCars.lean` directly onto `Core/CfgTv` / `X6T1`.
  - **Opaque-SIMD & Opaque-Float (`f32`/`f64`) Scalar CFG-TV across ALL 3 targets:**
    - **x86-64 (`X6T1`, 814 theorems):** **151/151** `mallow-browser` roots certified with **0 mismatches** at **99.11% CFG-TV coverage** (`15,490 / 15,629` procs; remaining 139 skips are local-storage/views).
    - **ARM64 (`A6T1`, ELF64 & Mach-O):** full parity including >8-word stack arguments, opaque NEON, and opaque `f32`/`f64` (**0 mismatches** across float-heavy browser roots; `audio/aac` 363/363, `gfx/paint` 681/681, `css/css` 2,366/2,412).
    - **Wasm32 (`W3T1`, 303 theorems):** closed **64/64** floating-point skips (`154/170` corpus, `12/12` ledger roots, `5/5` `audio_base`).
  - **Zero silent skips:** `tv: compared N/M procs` printed by default, with `--tv-report`, `--require-tv`, `--require-tv-all`, and `--assumptions`.
- **Lean-Side Invariant Inference Across ALL 4 Targets (`lean_cert.blood` Retired, −2,117 LOC!):**
  - Built untrusted Lean-side x86 invariant proposer (`X86/Infer.lean`, RPO worklist + cached `fallPost` stepping, feeding unchanged `certifyProgram`) and deleted Blood's 2,117-line x86 abstract interpreter (`lean_cert.blood` **2,392 → 275 LOC**). Every target (`x86-64`, `ARM64`, `Wasm32`, `PTX`) now infers invariants inside Lean, with `gfx/paint` and `html/html` certifying **32% faster** than `d2c1bb8`.
- **Foolproof Proof Structure & L1 Lockstep:**
  - Both `Arm64/Bounds.lean` and `X86/Bounds.lean` refactored into self-contained proof-carrying `BoundRule` tables; ARM64 packed `i % 8` symbol IDs replaced with genuine inductive `Atom`/`Sym`/`Narrow`/`SymEdge` types.
  - **Cross-call non-recursive `bounded(fuel)` termination proofs across ALL 3 CPU/Wasm targets:** x86-64 (`bounded_module_export_terminates`), ARM64 (`arm64_bounded_export_terminates`, ELF64 & Mach-O, QEMU-verified), and Wasm32 (`wasm_bounded_export_terminates` + `wasm_bounded_calls_acyclic`, V8-verified).
  - **PTX L0/L1 hardening:** gated coherent-read retry + hoisted `epochTable` (`astra_batch_unroll_slow` refusal **2× faster**, `120.1s → 63.3s`), `selp.u64` modeling, and 1-barrier double-buffered shared memory proved (`ink_two_halves_*` 4/4 pass, 3/3 same-half mutations rejected).
  - **Front-end parity & lints:** closed `check.blood` `INT_MIN` signed-div drift (`i8..i64`) vs Lean and added `W0610` lint for unparenthesized `a + b << c` shift precedence.

### Verified Shared CPU Backend, Diagnostics & Regression Ledgers
- **Single Verified CPU Register Allocator (`regalloc.blood` shared by x86-64 GP/FP/SIMD & ARM64 GP/FP):**
  - Replaced `verify_allocation` with an **independent forward dataflow verifier** (no shared liveness/origin tables!).
  - Deleted x86-64's unverified `allocate_vec_regs`, duplicate `"vptest"` string checks, and hand-written `X86Bank.record` — **both x86-64 and ARM64 now use record-by-emission** (`regalloc` and emitter cannot drift on defs/uses/clobbers!) and shared `compute_block_loop_depths` for loop-weighted register allocation.
  - Local-maxima emission cleanup across x86-64 & ARM64 (redundant 32-bit self-moves, x86 loop constant rematerialization, empty trampolines & fallthrough jumps — x86 safe corpus **38,317 → 38,229 insns**, ARM64 direct corpus **483 → 482 words**).
- **First-Class Emission Diagnostics & Ledgers:**
  - `--emit-stats` CLI flag (`emit/stats.blood`) prints per-proc & module instruction counts, loop stack ops, self-moves, trampolines, and fallthrough jumps.
  - `scripts/corpus_ledger.py` + `tests/corpus_ledger.json` verifies 25 in-tree roots (46 root/target pairs) for zero new TV skips and monotonic emission counts in ~1.5 s.
- **Per-Target Safe Primitives:**
  - **ARM64:** added all 5 NEON immediate lane shifts (`shl`/`ushr`/`sshr`/`sli`/`sri` — 880/880 Clang parity, QEMU pass, 1/1 CFG-TV) via the `Arm64Mach.lean` → `arm64_mach_gen.blood` cascade, alongside NEON crypto & constant-time TLS (`13/13` TLS roots).

---

## 2. Queued Next

1. **Sub-region slice splitting in Lean (`views.blood` retirement):** replace `views.blood` proc-cloning with honest `(ptr, len)` sub-slice capabilities once Lean's `X86`/`Arm64`/`Wasm` `Call` rules support disjoint sub-region splitting.
2. **Remaining emission polish:** reduce ARM64's remaining empty jump trampolines & fallthroughs and close the remaining x86-64 loop-stack-op gap (`--emit-stats`-guided).
3. **Remaining CFG-TV skips:** local-storage (`storage` slots) and `requires` runtime guards (closing the final ~0.9% of browser procs).
