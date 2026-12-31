# Mallow Build Status & Roadmap

Snapshot of what is shipped on `main`, what is actively wrapping up in Wave 5, and what is queued next.

---

## 1. What We Have Built (Merged & Verified on `main`)

### Formal Verification & Lean 4 Proof Stack
- **14,780 audited Lean 4 theorems across 9 audits** (`0` `sorry`, `0` forbidden axioms):
  - `Audit` (x86-64): **6,960** · `Arm64Audit`: **2,142** · `PtxAudit`: **2,054** · `WasmAudit`: **916** · `TvAudit`: **823** · `CoreAudit`: **695** · `SpirvAudit`: **576** · `LangAudit`: **396** · `ProtocolAudit`: **218**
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
  - Stack-passed & spilled slices/pools/pointers beyond `x7`, Apple Darwin packed narrow stack args (verified live over SSH on Apple M4 Pro!), cross-module linked certification (`certify_arm64_linked`), 256k-insn/`u32` module caps, `topnames.mlw` `>9 min → 0.58 s`, `bswap`/`lzcnt`/`tzcnt`/`popcnt`/`mulhi` + lease inline asm (`rev`/`rev16`/`clz`/`rbit`/`cnt`/`addv`), `u8` 256-entry `rodata`, guarded division, trapping `brk #1` on violated `requires`.
  - **55/55** `mallow-browser` ARM64 battery cases pass offline Mach-O & ELF Lean certification.
- **Wasm32:** Cross-module linked certification (`emit_wasm_linked` — `css.mlw` 130 fns & `engine.mlw` 288 fns pass Lean + V8), portable `bswap`/`lzcnt`/`tzcnt`/`popcnt`/`load_*_le`.
- **NVIDIA PTX GPU (RTX 5070 Ti):**
  - `buffer<Layout>`, helper `gpu proc` calls, all 5 `buffer<u32>` atomics (live RTX 5070 Ti + `ptx_emu`), byte/`u16`/`LoadLe`/`mul.lo.64`.
  - **Lean-certified INT8 Tensor Cores** (`mma_m16n8k32_{s8,u8}`, `mma_m16n8k16_{s8,u8}`, `ldmatrix_m8n8_x4_b16`, `ld_shared_v4_u32`) with warp-uniformity proofs, live bit-exact on RTX 5070 Ti.
  - **Lean-proved write-disjointness (`Ptx/RaceFree.lean`):** Caught a real missing guard in `mallow-llm`'s attention kernels, then sped up **>6,900×** (`z64.mlw`: `>550 s → 79.6 ms`; `y1.mlw` `&&`-guard fixed) + `checkPtxLaunch_sound` concrete-launch proof.
- **Khronos Binary SPIR-V (Vulkan 1.4 on RTX 5070 Ti):**
  - **9th Lean Audit (`SpirvAudit`, 576 theorems)** decoding real binary `.spv` (`0x07230203`), **9/9** Khronos `spirv-val` (Vulkan 1.1 & 1.4), **5/5** live Vulkan 1.4 kernels bit-exact with canaries on RTX 5070 Ti.

### Packaging, Tooling, Interop & Zero-C Stack
- **`mallow pack --vendor`:** All **6 stdlib packages** (`bytes`, `search`, `audio`, `blur`, `bloom`, `cinema` — 42 kernels, 44 Lean-checked artifacts) ship exact Lean-checked machine bytes with generated CPU/GPU dispatchers (`-7,450+` net LOC; `tests/smoke.sh` 100% green).
- **`pkg/jit` (Zero-C 2-Step Broker+Tab Proof-Carrying Loader):** Pure Blood + audited Mallow syscall edge (`0` lines of C, `10/10` live tests in debug/`--release`/`--asan`) — Broker runs in-process Lean + seals `memfd` (`F_SEAL_WRITE|SHRINK|GROW|SEAL`), sends via `SCM_RIGHTS` to a `seccomp-bpf` Tab process. Security limit for writable fds documented honestly in [`pkg/jit/README.md`](../pkg/jit/README.md).
- **Standalone verification & bindings:** `mallow verify <artifact> --against <src.mlw>` (and `--cert <x.cert>`), `--emit-cert`, `--emit asm` (explicitly uncertified), `--timings`, Rust/C/Blood bindgen with `@align(N)` + `checked_*` wrappers + staticlib `.a`.
- **Radical honesty & deletions:** Deleted legacy text certificates (`-1,100` LOC), legacy `freeze` (`-1,070` LOC), untrusted `protocol.blood` (`-1,614` LOC), and hard-errored 5 lying no-op JSX tags. Added [`docs/principles.md`](principles.md), [`docs/porting.md`](porting.md), [`docs/verification.md`](verification.md), and [`WISHLIST.md`](../WISHLIST.md).
- **Real-world external validation & installed binary:** **117/117** `mallow-browser` x86-64 `@root`s and **59/59** `mallow-llm` `@root`s build and certify cleanly. Current `~/.cache/mallow/mallow` is commit `6a8014b` (`sha256: 99243c5847f413354467b5665ea77c889b2bb08804f64d698c9e824cbb86e0af`, including the `>6,900×` PTX `RaceFree` speedup; `z64.mlw` < 280 ms under load).

---

## 2. What We Have Started Building (2 Disjoint Wave 5 Lanes Wrapping Up)

These two lanes are already in flight and winding down to clean commits (no new lanes are being launched tonight):

1. **Opus W5-5 (`w5-opus-arm64-regalloc-and-mac-unsafe`) — Shared `regalloc.blood`, 1-to-1 ARM64 Codegen & Mac `--allow-unsafe` Mach-O:**
   - New ISA-neutral graph-coloring + copy-coalescing `compiler/src/emit/regalloc.blood` (cascading across all CPU targets).
   - Wires `arm64.blood` onto `regalloc.blood` + 1-to-1 immediate ALU/shift forms (`lsr`/`lsl`/`asr #k` cascaded from `Arm64Mach.lean`) + leaf-proc zero-save prologues, targeting a ~5–8× speedup on M4 Pro JS (`117 s → ~15–20 s`).
   - Implements `build_mixed_arm64` for `--target arm64 --emit macho --allow-unsafe` (`mac/02-unsafe-procs` & `03-edge-modules`), verified live over SSH on the Apple M4 Pro.
2. **Astra W5-6 (`w5-astra-metal-and-wgsl-gpu`) — 10th & 11th Lean Audits: Native Apple Metal (MSL) & WebGPU WGSL:**
   - `lean/MallowCert/Metal/*` (`Metal.Audit`) + `emit/metal.blood`, compiled via `xcrun metal`/`metallib` and executed **live on the Apple M4 Pro GPU** (`5/5` kernels bit-exact with intact canaries — full Blood suite finishing now!).
   - `lean/MallowCert/Wgsl/*` (`Wgsl.Audit`) + `emit/wgsl.blood` validated `9/9` with Naga for browser-in-the-browser WebGPU demos.

### Small Merge Hooks Queued Right After W5-4/W5-5/W5-6 Land
- Wire `emit_spirv_artifact`, `emit_metal_artifact`, `emit_wgsl_artifact` (`--emit spv|metal|wgsl`) in `main.blood` & `syntax/`.
- Wire `mw_cert_check_ptx_launch` (`mallow verify --launch`) from W5-3 into `mw_cert.c`, `mach_check.blood`, and `main.blood`.
- Wire `build_mixed_arm64` (`--target arm64 --emit macho --allow-unsafe`) from W5-5 into `main.blood`.
- Refresh final theorem counts (11 audits, ~15,500+ theorems!) in `README.md` and `docs/verification.md`, run full release gate, and drop the unified Wave 5 `~/.cache/mallow/mallow` binary.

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
