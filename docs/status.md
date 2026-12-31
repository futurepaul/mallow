# Mallow Build Status & Roadmap

Snapshot of what is shipped on `main` (Waves 1–6 complete), what is active in Wave 7, and what is queued next.

---

## 1. What We Have Built (Merged & Verified on `main`)

### Formal Verification & Lean 4 Proof Stack
- **15,617 audited Lean 4 environment theorems across 11 audits** (**1,075** source `theorem` declarations, `0` `sorry`, `0` forbidden axioms):
  - `Audit` (x86-64): **7,035** · `Arm64Audit`: **2,268** · `PtxAudit`: **2,054** · `WasmAudit`: **1,431** · `TvAudit`: **823** · `CoreAudit`: **695** · `SpirvAudit`: **576** · `LangAudit`: **396** · `ProtocolAudit`: **218** · `Metal.Audit`: **93** · `Wgsl.Audit`: **28**
- **Zero monoliths:** Modularized `X86/*` (12 modules), `Arm64/*` (7 modules), `Ptx/*` (9 modules), and `Spirv/*` (6 modules) — incremental Lean rebuilds dropped to ~2 s.
- **Shared ISA-neutral `Core/` + 6 Lean → Blood codegen cascades** (5 generated modules enforced by `mw-gen-blood --check`):
  1. `x86_mach_gen.blood` (x86-64 machine schema **+ safe binary encoder generated directly from `Object.lean`**, cutting **−718 net lines** from `elf_x86.blood`!)
  2. `arm64_mach_gen.blood` (ARM64 machine schema + typed encoder)
  3. `lang_gen.blood` (layout sizes, alignments, field offsets)
  4. `protocol_gen.blood` (`Protocol.lean` ownership & channel protocols — replaced deleted 1,614-LOC `protocol.blood`)
  5. `abi_gen.blood` (`Core/Abi.lean` calling conventions — 2,300/2,300 argument words matched against Clang across Darwin ARM64, Linux ARM64, Linux x86-64, Windows x86-64)
- **Wasm32 whole-execution big-step safety theorem (`wasm_export_safe`):** Closes the inductive execution proof over structured branches, nested calls, frame restoration, memory permissions, read-only byte preservation and explicit traps (**1,431** audited Wasm theorems).
- **In-process x86-64 Translation Validation (`Tv.lean`):** Proves scalar return equivalence (`evalMachine == Lang.eval`) including `.trap` on violated `requires` (823 theorems).
- **Array-backed `X86/*` Lean FFI speedups:** Improved Lean FFI wall time across all 5 measured workloads (`vm.mlw` `120.0 → 100.5 ms`, `js.mlw` `518.8 → 447.5 ms`, `diamonds_800` `30.1 → 26.0 ms`).
- **JSX deleted completely (−880 net LOC across 72 files):** Plain `unsafe { }`, `gpu_dispatch(...)`, `gpu_wait()`, `io_submit(b)`, `io_reclaim(b)` statements everywhere; `spirv`, `metal`, and `wgsl` are first-class `TargetArch` values with `match target` and fail-closed `E0504`. Tag `last-jsx` (`7516dd8`) preserves the final JSX-capable build.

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

### Packaging, Stdlib, Sandboxing & Public Launch
- **`mallow pack --vendor` & 7 stdlib packages:** `bytes`, `search`, `audio`, `blur`, `bloom`, `cinema`, and **`pkg/paint` ("mini Skia")** — deterministic integer premultiplied RGBA8888 verified **0 bytes different across 26.6 MB (2,000 random commands + 256×256 UI scene) on ALL 9 CPU & GPU targets** (Pure Blood scalar, x86-64 base + AVX2, Apple M4 Pro ARM64, Node/V8 Wasm32, RTX 5070 Ti CUDA PTX `63 µs`, Vulkan 1.4 SPIR-V `101 µs`, Apple M4 Pro Metal GPU `362 µs`, and Naga→Vulkan 1.4 WGSL `103 µs`).
- **`pkg/jit` v2 (Airtight Zero-`PROT_EXEC` Broker+Tab Proof-Carrying Loader):** Pure Blood + audited Mallow syscall edge (`0` lines of C, **20/20** live uncached tests) — pre-mapped read-only RX `memfd` slots + `build_zero_exec_filter` closing the Linux 7.3 writable-fd bypass (`-EPERM` on all forged-code attempts from a tab holding a writable framebuffer `memfd`), `verify_elf_bytes` API, AND **intra-`.text` PC32 call resolution** (multi-procedure `call_private.mlw` compiles with 0 relocations and runs live inside a zero-`PROT_EXEC` slot!).
- **Agent skill & Colab runners:** [`skills/mallow/`](../skills/mallow/SKILL.md) with executable `check.sh` (13 commands, 16 certified blocks, 9 rejections), [`AGENTS.md`](../AGENTS.md), [`CLAUDE.md`](../CLAUDE.md), and [`benchmarks/colab/`](../benchmarks/colab/README.md).
- **Standalone verification & bindings:** `mallow verify <artifact> --against <src.mlw>` (and `--cert <x.cert>`), `--emit-cert`, `--emit asm` (explicitly uncertified), `--timings`, Rust/C/Blood bindgen with `@align(N)` + `checked_*` wrappers + staticlib `.a`.
- **Full Wave 6 gate on `main`:** **662/662** uncached compiler tests, **0** lint findings, **11/11** Lean audits (`15,617` theorems), **43/43** workspace tests, **7/7** guard-page suites (`tests/smoke.sh` PASS), **20/20** `pkg/jit` tests, `skills/mallow/check.sh` PASS.

---

## 2. What We Have Started Building (Active Wave 7 Lanes)

1. **Lean Spec → Fearless Assembly ("Bumper Cars") (`W7-1`):** Extending `Tv.lean` to `rodata` LUTs + fixed-size `ptr<Layout>` / `[u64; N]` structs, `MallowCert.Spec` + `export_lean_spec`, and 3 extensional-spec bumper-car proofs (`examples/lean_spec_demo/BumperCars.lean`) obeying [Principle 9](principles.md).
2. **Shared `Core/ConstTime.lean` + ARM64 Constant-Time Proof & Hardware Crypto ISA (`W7-2`):** ISA-neutral constant-time noninterference lattice, `arm64_const_time_sound`, generalized `TBZ`/`TBNZ`, and ARM64 `aese`/`aesmc`/`pmull`/`pmull2`/`sha256h`/`sha256h2`/`sha256su0`/`sha256su1`/`adds`/`adcs`/`subs`/`sbcs` verified live on Apple M4 Pro.
3. **x86-64 Hardware Crypto ISA Cascade (`W7-3`):** `vaesenc`, `vaesenclast`, `vaeskeygenassist`, `vpclmulqdq`, `sha256rnds2`, `sha256msg1`, `sha256msg2` cascading directly through W6-2's generated x86 encoder + live Zen 5 NIST AES-128 / GHASH / SHA-256 vectors.
4. **PTX Split-Lane Static `Linear.lean` Proof & Offset-Aware `RaceFree.lean` (`W7-4`):** Proving `(tid >> k, tid & (2^k - 1))` / warp+lane split indices statically race-free and adding subtracted-offset `0` launch candidates to fix `mallow-llm`'s `attn_fin` regression.

---

## 3. What We Want to Build Next (Prioritized Queue)

### Near-Term (Wave 7B / 8)
- **End-to-end `secret` & `declassify(...)` constant-time checking** on both x86-64 and ARM64 (wiring `X86/*` onto `Core/ConstTime.lean` + surface syntax for `mallow-browser`'s TLS port).
- **`mallow export-lean` CLI + real `vjeux/lean-web` spec integration** (`slean` dual-checked).
- **Unify `x86.blood` onto shared `regalloc.blood`:** Delete duplicate x86 regalloc so x86-64 and ARM64 share one allocator and both enforce 1-to-1 instruction-shape tests.
- **Small fixes:** ARM64 widened `u32 + u32` front-end `E0341` in `verify/check.blood`, `cross/entry.arm64.mlw` macro expansion before mixed ARM64 emit, x86 `adc`/`sbb` carry arithmetic after `Tv.lean` lands.
- **Colab uncontended GPU benchmarks** (L4/A100/H100 for Bloodshot 1080p60 & `mallow-llm` once `W7-4` lands).

### Longer-Term (From [`WISHLIST.md`](../WISHLIST.md))
- **Retire `lean_cert.blood` (~2,400 LOC):** Run certificate inference directly inside Lean so certificate-vs-checker drift disappears permanently.
- **Move `solver.blood` (~2,300 LOC) into Lean:** Retire Blood-side LRAT/Farkas checker so `law` proofs trust only Lean.
- **Real strangler-fig equivalence (`Tv.lean` for loops, SIMD, floats):** Lockstep bisimulation + structured differential oracle for Blood/C/ASM → Mallow rewrites.
- **Async GPU pipelines & indirect dispatch:** `cp.async` + `Protocol.lean`, Apple `simdgroup_matrix`, indirect GPU dispatch, certified GPU scan/compaction/radix-sort primitives.
- **Spectre-v1 mask/`lfence` guest hardening mode** (showcase demo) & **optional `slean` independent Rust-kernel dual audit**.
- **Direct OS proactor ergonomics (`io_uring` / `kqueue`)** driven by `Protocol.lean` + `own<T>`, and **automated silicon differential fuzzer** (`diff-exec`) across x86-64, ARM64, Wasm32, PTX, SPIR-V, and Metal.
