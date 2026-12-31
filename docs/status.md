# Mallow Build Status & Roadmap

Snapshot of what is shipped on `main`, what is actively wrapping up in Wave 5, and what is queued next.

---

## 1. What We Have Built (Merged & Verified on `main`)

### Formal Verification & Lean 4 Proof Stack
- **15,006 audited Lean 4 theorems across 11 audits** (`0` `sorry`, `0` forbidden axioms):
  - `Audit` (x86-64): **6,960** · `Arm64Audit`: **2,247** · `PtxAudit`: **2,054** · `WasmAudit`: **916** · `TvAudit`: **823** · `CoreAudit`: **695** · `SpirvAudit`: **576** · `LangAudit`: **396** · `ProtocolAudit`: **218** · `Metal.Audit`: **93** · `Wgsl.Audit`: **28**
- **Zero monoliths:** Modularized `X86/*` (12 modules), `Arm64/*` (7 modules), `Ptx/*` (9 modules), and `Spirv/*` (6 modules) — incremental Lean rebuilds dropped to ~2 s.
- **Shared ISA-neutral `Core/` + 5 Lean → Blood codegen cascades** (enforced by `mw-gen-blood --check`):
  1. `x86_mach_gen.blood` (x86-64 machine schema)
  2. `arm64_mach_gen.blood` (ARM64 machine schema + typed encoder)
  3. `lang_gen.blood` (layout sizes, alignments, field offsets)
  4. `protocol_gen.blood` (`Protocol.lean` ownership & channel protocols — replaced deleted 1,614-LOC `protocol.blood`)
  5. `abi_gen.blood` (`Core/Abi.lean` calling conventions — 2,300/2,300 argument words matched against Clang across Darwin ARM64, Linux ARM64, Linux x86-64, Windows x86-64)
- **In-process x86-64 Translation Validation (`Tv.lean`):** Proves scalar return equivalence (`evalMachine == Lang.eval`) including `.trap` on violated `requires` (823 theorems).

### Targets & Hardware Capabilities
- **x86-64 ELF64 & Static Archives (`.a`):**
  - Sparse block-header MWC1 v2 certs + dead-`ValId` GC + multi-hop loop-join rescue (**10–197× smaller certs**; `loop_800` `215 MB OOM → 1.09 MB / 640 ms`; `loop_400` **88× faster**; `wasm/vm.mlw` **33× faster**, `46.7 s → 1.39 s`).
  - All **40/40 safe H.264/VP9 video AVX2 instructions** + `vpsrlw_by_register` (`1,432/1,432` GNU `as` parity, live Zen 5 execution; `vpgatherdd` stays rejected).
  - AVX-512 VNNI `{1to16}` broadcasts, ZMM `vpermd`/`vpackssdw`, `prefetcht0`, `vec_bound_min`.
  - Safe-to-`extern proc` slice/mut-slice/ptr/mut-ptr borrows (unlocks OpenSSL wrappers).
  - `mallow build --emit elf|staticlib --allow-unsafe` (certifies all safe procs in mixed syscall modules, lists uncertified unsafe procs, refused by `mallow verify`).
  - **Sandboxing primitives (`--hermetic` & `bounded(fuel)`):**
    - `--hermetic` enforced in CLI + Lean (`hermetic_policy_sound`: zero mutable globals, zero externs, zero I/O, zero unsafe; immutable `rodata` LUTs permitted).
    - `bounded(fuel)` proc modifier with Lean 4 **`bounded_fuel_terminates`** & **`bounded_export_terminates`** theorems on decoded ELF64 machine code — certified `while true` guest runs natively and halts cleanly in `≤ (F + 1) * code.size` steps with zero OS signals (`fuel = 0, 5, 100`).
  - Violated export `requires` traps with `ud2` (`SIGILL`).
- **Apple Silicon & Linux ARM64 (ELF64 & Mach-O):**
  - **Shared ISA-neutral `compiler/src/emit/regalloc.blood`** (flat-bitset liveness, cached-degree graph coloring, copy coalescing, spill packing, exact used-callee-saved tracking) + 1-to-1 ARM64 rewrite (`lsr`/`lsl`/`asr #k` cascaded from `Arm64Mach.lean`, 1-to-1 instruction-shape test):
    - Battery (61 programs): `6,659 → 2,249` insns (**3.0× smaller**), `3,431 → 363` `ldr`/`str` (**9.5× fewer spills**); Case 08: `420 → 98` insns, `260 → 10` loads/stores (`0` on stack); `pkg/search/vendor/search_arm64.S` cut in half (`21,260 → 10,689 B`).
    - **Live Apple M4 Pro speedups:** `chain_find` `2.05 → 1.12 ns/step` (`1.8×`, beating `clang -O1` 1.80 ns), `chain_find_late` `5.8 → 1.12 ns/step` (**5.2×**), `memchr` **4.5×**, byte count **8.2×**, literal search **4.9×**, byte add **2.7×**; 1.9M results bit-exact.
  - **`mallow build --target arm64 --emit macho|elf|staticlib --allow-unsafe`:** `mac/02-unsafe-procs/small.mlw` + `t.c` prints `ok` on M4 Pro; `channel`/`memory`/`confine` pass **58/58 live checks** on M4 Pro; `channel_wrap`/`channel_unwrap` Lean-certified.
  - Stack-passed & spilled slices/pools/pointers beyond `x7`, Apple Darwin packed narrow stack args (verified live on M4 Pro), cross-module linked certification (`certify_arm64_linked`), 256k-insn/`u32` module caps, `topnames.mlw` `>9 min → 0.58 s`, `bswap`/`lzcnt`/`tzcnt`/`popcnt`/`mulhi` + lease inline asm (`rev`/`rev16`/`clz`/`rbit`/`cnt`/`addv`), `u8` 256-entry `rodata`, guarded division, trapping `brk #1` on violated `requires`.
  - **122/122** `mallow-browser` ARM64 battery + linked + `topnames` + case 08 objects pass offline Mach-O & ELF Lean certification (**2,247** ARM64 theorems).
- **Wasm32:** Cross-module linked certification (`emit_wasm_linked` — `css.mlw` 130 fns & `engine.mlw` 288 fns pass Lean + V8), portable `bswap`/`lzcnt`/`tzcnt`/`popcnt`/`load_*_le`.
- **NVIDIA PTX GPU (RTX 5070 Ti):**
  - `buffer<Layout>`, helper `gpu proc` calls, all 5 `buffer<u32>` atomics (live RTX 5070 Ti + `ptx_emu`), byte/`u16`/`LoadLe`/`mul.lo.64`.
  - **Lean-certified INT8 Tensor Cores** (`mma_m16n8k32_{s8,u8}`, `mma_m16n8k16_{s8,u8}`, `ldmatrix_m8n8_x4_b16`, `ld_shared_v4_u32`) with warp-uniformity proofs, live bit-exact on RTX 5070 Ti.
  - **Lean-proved write-disjointness (`Ptx/RaceFree.lean`):** Caught a real missing guard in `mallow-llm`'s attention kernels, then sped up **>10,000×** (`z64.mlw`: `>550 s → 54.0 ms` quiet / `79.6 ms` busy; `y1.mlw` `&&`-guard fixed in `3.6 ms`) + `checkPtxLaunch_sound` concrete-launch proof wired to `mallow verify --launch <ptl1>`.
- **Khronos Binary SPIR-V (`--emit spv`, Vulkan 1.4 on RTX 5070 Ti):**
  - **9th Lean Audit (`SpirvAudit`, 576 theorems)** decoding real binary `.spv` (`0x07230203`), **9/9** Khronos `spirv-val` (Vulkan 1.1 & 1.4), **5/5** live Vulkan 1.4 kernels bit-exact with canaries on RTX 5070 Ti (`2.2 ms` build).
- **Native Apple Metal (`--emit metal`, live Apple M4 Pro GPU) & WebGPU WGSL (`--emit wgsl`):**
  - **10th Lean Audit (`Metal.Audit`, 93 theorems):** compiled via `xcrun metal` + `metallib`, **5/5** kernels executed **live on Apple M4 Pro GPU** bit-exact with all canaries intact (`2.2 ms` build).
  - **11th Lean Audit (`Wgsl.Audit`, 28 theorems):** **9/9** WGSL shaders validated by Naga 31.0.1 (`2.3 ms` build).

### Packaging, Tooling, Interop & Zero-C Stack
- **`mallow pack --vendor`:** All **6 stdlib packages** (`bytes`, `search`, `audio`, `blur`, `bloom`, `cinema` — 42 kernels, 44 Lean-checked artifacts) ship exact Lean-checked machine bytes with generated CPU/GPU dispatchers (`-7,450+` net LOC; `tests/smoke.sh` 100% green).
- **`pkg/jit` (Zero-C 2-Step Broker+Tab Proof-Carrying Loader):** Pure Blood + audited Mallow syscall edge (`0` lines of C, `10/10` live tests in debug/`--release`/`--asan`) — Broker runs in-process Lean + seals `memfd` (`F_SEAL_WRITE|SHRINK|GROW|SEAL`), sends via `SCM_RIGHTS` to a `seccomp-bpf` Tab process. Security limit for writable fds documented honestly in [`pkg/jit/README.md`](../pkg/jit/README.md).
- **Standalone verification & bindings:** `mallow verify <artifact> --against <src.mlw>` (and `--cert <x.cert>`), `--emit-cert`, `--emit asm` (explicitly uncertified), `--timings`, Rust/C/Blood bindgen with `@align(N)` + `checked_*` wrappers + staticlib `.a`.
- **Radical honesty & deletions:** Deleted legacy text certificates (`-1,100` LOC), legacy `freeze` (`-1,070` LOC), untrusted `protocol.blood` (`-1,614` LOC), and hard-errored 5 lying no-op JSX tags. Added [`docs/principles.md`](principles.md), [`docs/porting.md`](porting.md), [`docs/verification.md`](verification.md), and [`WISHLIST.md`](../WISHLIST.md).
- **Real-world external validation & installed binary:** **651/651** uncached compiler tests, **0** lint findings, **42/42** `tests/smoke.sh` package kernels, **10/10** `pkg/jit` tests, **117/117** `mallow-browser` x86-64 `@root`s, and **59/59** `mallow-llm` `@root`s.
  - Installed `~/.cache/mallow/mallow`: commit **`7516dd8`**, `sha256: 673015ef7d14862d042700811e36cb95f958b6cfdb97df46f965cb09415437cd` (ready for `mallow-browser` and `mallow-llm` to pick up in the morning — neither was woken tonight).

---

## 2. What We Have Started Building (Active In-Flight Work)

**All Wave 5 lanes are finished, merged, gated, and cleaned up (`0` active subagents, `0` leftover worktrees).**

Small known items surfaced during Wave 5 that are ready for quick follow-up fixes:
- **Docs refresh:** Refresh `README.md` and `docs/verification.md` with the final Wave 5 numbers (**11 audits, 15,006 theorems**, `--hermetic`, `bounded(fuel)`, `--emit spv|metal|wgsl`, ARM64 `--allow-unsafe`, `verify --launch`).
- **3 edge bugs noted by Opus W5-5:**
  1. In an `unsafe` x86 proc, `rax = &global` puts the address in the wrong register without error (`elf_x86.blood`).
  2. On ARM64, `xs[i + j]` with two `u32` values passes `mallow check` but Lean rejects it (`Arm64/*`).
  3. `tests/corpus/examples/cross/entry.arm64.mlw` macros aren't substituted before the mixed ARM64 emitter sees them.

---

## 3. What We Want to Build Next (Prioritized Queue)

### Near-Term (Next Wave)
- **Retire JSX completely:** Delete `component` / `<Tag>` grammar and expander; replace remaining `<Unsafe>` / `<GpuDispatch>` / `<IoSubmit>` / `<IoWait>` with plain statements.
- **Unify `x86.blood` onto shared `regalloc.blood`:** Delete duplicate ~500-LOC x86 regalloc so x86-64 and ARM64 share one allocator and both enforce 1-to-1 instruction-shape tests.
- **`pkg/jit` v2 (Airtight Browser Wasm AOT Loader):**
  - Pre-mapped read-only RX `memfd` slot mode (zero `PROT_EXEC` syscalls allowed after `seccomp` even when tabs hold writable pixel `memfd`s).
  - Intra-object PC32 relative call resolution inside `.text` (zero `.rela.text` for multi-proc guests).
  - In-process `bytes → bytes` compile (no Lean) & contract-driven Lean check library APIs.
- **Portable GPU CLI + Browser Paint Demo:** Single `gpu proc` emitting PTX / SPIR-V / Metal MSL / WGSL, plus a small verified blur/blend shader running live on both Vulkan (5070 Ti) and Metal (M4 Pro).
- **Wasm32 whole-execution big-step safety theorem (`wasm_export_safe`):** Close the inductive big-step execution proof matching x86-64 and ARM64.

### Medium-Term (Compiler Speed & Trust-Boundary Shrinkage)
- **Sub-5 ms JIT-speed Lean FFI (`Array`-backed `X86/*`):** Replace `List` association lookups in `lean/MallowCert/X86/*` with `Array`s.
- **Generate safe x86-64 binary encoder in `x86_mach_gen.blood` from `Object.lean`:** Delete duplicate ~500-LOC safe encoder in `elf_x86.blood`.
- **Wasm AOT ergonomics:** `v128` register spilling (>16 live vectors), labelled `break`, dense `u32` `match` jump tables, bounded recursion, `store_u16_le/u32_le/u64_le`, and ARM64 NEON slice load/store.
- **Quiet ~25-min benchmark window (`load < 2`):** Uncontended `mallow-llm` Tensor Core prefill + decode vs `llama.cpp` CUDA (and Bloodshot 1080p60).

### Longer-Term (From [`WISHLIST.md`](../WISHLIST.md))
- **Retire `lean_cert.blood` (~2,400 LOC):** Run certificate inference directly inside Lean so certificate-vs-checker drift disappears permanently.
- **Move `solver.blood` (~2,300 LOC) into Lean:** Retire Blood-side LRAT/Farkas checker so `law` proofs trust only Lean.
- **Real strangler-fig equivalence (`Tv.lean` for loops, SIMD, floats):** Lockstep bisimulation + structured differential oracle for Blood/C/ASM → Mallow rewrites.
- **Async GPU pipelines & indirect dispatch:** `cp.async` + `Protocol.lean`, Apple `simdgroup_matrix`, indirect GPU dispatch, certified GPU scan/compaction/radix-sort primitives.
- **Spectre-v1 mask/`lfence` guest hardening mode** (showcase demo) & **optional `slean` independent Rust-kernel dual audit**.
- **Direct OS proactor ergonomics (`io_uring` / `kqueue`)** driven by `Protocol.lean` + `own<T>`, and **automated silicon differential fuzzer** (`diff-exec`) across x86-64, ARM64, Wasm32, PTX, SPIR-V, and Metal.
