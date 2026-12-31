# Mallow Build Status & Roadmap

Snapshot of what is shipped on `main` (Waves 1–10A complete, commit `8d36b37`), what is launching in Wave 10B, and what is queued next.

---

## 1. What We Have Built (Merged & Verified on `main`)

### Formal Verification & Lean 4 Proof Stack (**13 Audits · 20,818 Audited Theorems · 1,449 Source Declarations · 7 Cascades**)
- **20,818 audited Lean 4 environment theorems across 13 audits** (+ 75 `LeanSpecDemo` theorems, `0` `sorry`, `0` forbidden axioms; 9 of 13 audits allow ONLY `[propext, Classical.choice, Quot.sound]`):
  - `Audit` (x86-64): **9,239** · `Arm64Audit`: **3,246** · `PtxAudit`: **2,206** · `WasmAudit`: **1,651** · `TvAudit`: **1,204** (+75 demo) · `Spirv.Audit`: **818** · `CoreAudit`: **740** · `GuardAudit`: **613** · `LangAudit`: **396** · `SeccompAudit`: **286** · `ProtocolAudit`: **218** · `Metal.Audit`: **132** · `Wgsl.Audit`: **69**
- **Shared ISA-neutral `Core/` cascades (Principle #10 — eliminating every cross-target gap):**
  - **`Core/RaceFree.lean`** cascaded across ALL 4 GPU targets (`PTX`, `SPIR-V`, `Metal`, `WGSL`): global WW + global RW + shared-memory barrier-epoch race freedom (including split-lane `(tid >> k, tid & (2^k - 1))` static `Linear.lean` separation; **58/58** `mallow-llm` kernels pass in 35 s).
  - **`Core/ConstTime.lean`** cascaded across x86-64 (`x86_const_time_sound`) and ARM64 (`arm64_const_time_sound`), exposed via `secret` surface syntax (`mallow build` with zero extra flags).
  - **Concurrent `volatile` shared-memory proofs** across ALL 3 CPU/Wasm targets (`export_safe_concurrent`, `arm64_export_safe_concurrent`, `wasm_export_safe_concurrent`), exposed via `volatile` surface syntax.
  - **`bounded(fuel)` termination proofs** across ALL 3 CPU/Wasm targets (`bounded_export_terminates` on x86-64, `arm64_bounded_export_terminates` live on Apple M4 Pro & QEMU, `wasm_bounded_export_terminates` live on Node v26/V8).
  - **CPU `par for` caller-bounds proof** (`checkObjectWithPolicy_par_for_sound` upgrading x86-64 `par for` from `F` to `P`).
  - **12th Audit & 7th Cascade — `Core/SeccompBpf.lean` (`SeccompAudit`, 286 theorems):** generic classic BPF policy compiler generating `pkg/jit/src/seccomp_gen.blood`, proving `compilePolicy_wf`, `compilePolicy_exact`, `compilePolicy_allow_sound`, and `compilePolicy_no_prot_exec` over any policy table and runtime `selfPid` (including `browserPagePolicy` 55 rules / 198 insns & `pkg/jit` zero-exec 68 insns, live on Linux 7.3.6).
  - **13th Audit — `Core/Guard.lean` + `X86/Guard.lean` (`GuardAudit`, 613 theorems):** private-`.bss` multi-call module invariant & audited 16-syscall Linux x86-64 effect table proving `guard_trace_safe` and `x86_guard_module_trace_safe` (Lock-before-Read + W^X across arbitrary host call sequences, instantiated on concrete x86-64 `pageStartGuard` & `slotPublishGuard`).
- **Lean Spec → Assembly Bumper Cars (`Tv.lean` + `MallowCert.Spec` + `mallow export-lean`):**
  - MWT2 translation validation for immutable `rodata` LUTs, fixed-size `ptr<Layout>` / `[u64; N]` structs, ordered stores, policy-proven disjoint accesses, unsigned `mulhi` (`mulhi_product`), void struct-mutating procs (`RunsFor.void_post`, `Spec.void_sound`), boolean `&`/`|`/`^`, constant-count unrolled loops, proved leaf-callee composition (`CalleeSpec.callSafe`), `ByteArray` fold/chunk bridges (`byteSlice_fold`, `byteSlice_chunks`), and generalized `orderIte` canonicalization (`is_nl`, `is_ws`, `cls` + all 4 `mallow-browser` CSS/Canvas roots verified!).
  - Verified on both Lean 4.37.0 and `slean` 4.36.0 (`examples/lean_spec_demo/BumperCars.lean`).

### Targets, Crypto ISA & Ergonomics
- **x86-64 ELF64 & Static Archives (`.a`):**
  - Hardware crypto ISA cascaded through `x86_mach_gen.blood`: `vaesenc`, `vaesenclast`, `vaeskeygenassist`, `vpclmulqdq`, `sha256rnds2`, `sha256msg1`, `sha256msg2` (`+aes`, `+pclmulqdq`, `+sha`) — **30,976/30,976** GNU `as` parity + live Zen 5 NIST AES-128, GHASH, and SHA-256 `"abc"`.
  - All **40/40 safe H.264/VP9 video AVX2 instructions**, AVX-512 VNNI `{1to16}`, intra-`.text` PC32 call resolution (`0` relocations), `--hermetic`, `bounded(fuel)`, `secret`, `volatile`.
  - `inline proc` library ergonomics (`pkg/nn` ready): vector scratch reuse by liveness, `mut` scalar/ptr params, `const` folding inside addresses, zero-copy `&table`, 10-insn bool `return g(..)`, and proper `&&`/`||` inline short-circuiting.
- **Apple Silicon & Linux ARM64 (ELF64 & Mach-O):**
  - Shared `regalloc.blood` + 1-to-1 rewrite (**3.0× fewer insns, 9.5× fewer spills**, up to **8.2× faster** live on M4 Pro).
  - Hardware crypto & carry ISA: `aese`, `aesmc`, `pmull`, `pmull2`, `sha256h`, `sha256h2`, `sha256su0`, `sha256su1`, `adds`/`adcs`/`subs`/`sbcs` — **69/69** Apple Clang parity + live M4 Pro NIST AES-128 / GHASH / SHA-256 / 256-bit arithmetic.
  - Browser Apple Silicon unblock: fixed `"arm64 value without a readable home"`, allowed `mut → ro` slice/ptr/pool borrows at `bl`, enabled uncertified `--emit asm`, widened signed/select/sum/loop bounds (**7 → 52 of 55** parseable browser ARM64 Mach-O roots certified; 48/48 live M4 Pro).
  - Full `bounded(fuel)`, `volatile`, and `secret` surface syntax wired to `A6P1`.
- **Wasm32:** `wasm_export_safe`, `wasm_bounded_export_terminates`, `wasm_export_safe_concurrent` + `volatile` surface syntax (live Node v26 / V8).
- **All 4 GPU targets (PTX, SPIR-V, Metal, WGSL):** First-class `TargetArch` + `match target`, INT8 Tensor Cores on PTX, live Vulkan 1.4 (RTX 5070 Ti), live Apple M4 Pro Metal GPU, Naga-validated WGSL, unified `Core/RaceFree.lean` across all four.
- **Stdlib & Sandboxing (`pkg/`):**
  - **`pkg/paint`** bit-exact 0-bit-diff across 26.6 MB on **all 9 CPU & GPU targets**.
  - **`pkg/jit` v3 (0 C, 33/33 live Linux 7.3.6 tests dev/release/ASan):** Lean-generated zero-`PROT_EXEC` seccomp filter, `CallShape.ThreeSlices` (6 SysV regs, 0 stack args, all 512 shapes verified), `INT3` (`0xCC`) trap-filled empty slots (`SIGTRAP` verified), TOCTOU-hardened atomic `verify_and_publish`, and `SliceArg.from_raw` overlap protection.
- **Full gate on `main`:** **13/13** Lean audits (`20,818` theorems), **723/723** uncached compiler tests (`0` lint findings), **43/43** workspace tests, **33/33** `pkg/jit` dev + release tests, `tests/smoke.sh` PASS (42 kernels, 7 guard suites), `skills/mallow/check.sh` PASS, `doc-test README.md` PASS, **4/4** `mallow-browser` CSS/Canvas roots certified.

---

## 2. Launching Next (Wave 10B)

1. **`lean-web` Bumper Cars CLI (`W10-2`):** Wire W10-1's `MWT2` wire additions (`mulhi`, void struct procs, bool `&`/`|`/`^`, constant-count unrolled loops) into `tv_wire.blood`, upgrade `mallow export-lean` (`--only NAME`, internal procs, skip-and-list with exact proc/line/construct diagnostics), implement **`mallow diff-lean`** ("run before prove" with `MallowCert.Spec`-aligned types and counterexample shrinking), and verify compatibility with `lean-web`'s `slean` toolchain.
2. **`bounded(fuel)` Across Non-Recursive Calls (`W10-4`):** Extend `bounded_export_terminates` across `callSafe` on x86-64 so interpreter loops calling helper procedures get a single end-to-end termination proof (`docs/SAFETY.md` Item 4).

---

## 3. Queued Next (Wave 11+)

- **Wire `GuardAudit` (`Core/Guard.lean` / `X86/Guard.lean`) to Mallow CLI / browser page-start guard** so `mallow-browser` can replace `edge.confine` startup with a Lean-checked Mallow guard.
- **Remaining polish from sibling swarms:** 3 remaining parseable `mallow-browser` ARM64 roots (`layout/engine`, `ui/tiles`, `css/serialize`), `Ptx/Linear.lean` modular power-of-two low-bit separation (`s1.mlw`), x86 `adc`/`sbb` carry arithmetic in `Tv.lean`, and unifying `x86.blood` onto shared `regalloc.blood`.
- **Longer-term (`WISHLIST.md`):** Retire `lean_cert.blood` (~2,400 LOC) and `solver.blood` (~2,300 LOC) into Lean; scalar-to-SIMD equivalence in `Tv.lean`; Colab uncontended L4/A100/H100 benchmarks.
