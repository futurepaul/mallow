# Decisions for Tomorrow

High-leverage choices to align on before kicking off the next wave. Each item has a clear default recommendation so we can move fast once you weigh in.

## 1. JSX Retirement Timing (`component` / `<Tag>`)
- **Context:** `inline proc` now has full parity (`mut` vector aliases, `const` params, by-value vectors, guard bounds propagation), and the 5 no-op JSX tags are already hard errors. Remaining JSX syntax (`component`, `<Unsafe>`, `<GpuDispatch>`, `<IoSubmit>`, `<IoWait>`) adds parser/expander complexity for zero safety or performance gain.
- **Decision:** Should we delete JSX completely in the next wave (replacing `<Unsafe>`/`<GpuDispatch>`/`<IoSubmit>`/`<IoWait>` with plain statements) and force `mallow-llm` / any remaining corpus files to migrate immediately?
- **Recommendation:** Yes — one clean surgical PR deleting JSX grammar + expander (`-1,500+` LOC), with a quick migration pass over any remaining `.mlw` callers.

## 2. GPU Paint & Shader Strategy (`SPIR-V` vs `Metal MSL` vs `WGSL`)
- **Context:** `SPIR-V` (Vulkan 1.4 on RTX 5070 Ti) is already merged (`SpirvAudit`, 576 theorems), and `Metal MSL` (Apple M4 Pro) + `WGSL` (WebGPU) are finishing in Wave 5. Right now their emitters exist in `compiler/src/emit/` and just need CLI/syntax wiring (`--emit spv|metal|wgsl` or unified `target gpu` emitting any GPU format from one `gpu proc` source!).
- **Decision:** Should a single `gpu proc` source compile to **all four** GPU backends (`--emit ptx`, `--emit spv`, `--emit metal`, `--emit wgsl`) without per-target source duplication, or keep separate `target ptx` / `target spirv` / `target metal` / `target wgsl` declarations?
- **Recommendation:** **Portable `gpu proc` by default** (write once, emit PTX / SPIR-V / Metal MSL / WGSL with `--emit`), keeping target-specific blocks (`match target { ptx => { mma_... } metal => { ... } }`) only for hardware-specific intrinsics like NVIDIA `mma.sync` or Apple `simdgroup_matrix`.

## 3. `pkg/jit` Next Step: Pre-Mapped Zero-`PROT_EXEC` Slots & Compiler-as-Library
- **Context:** `mallow-browser` proved on Linux 7.3 that allowing `mmap(PROT_READ|PROT_EXEC, MAP_PRIVATE)` in `seccomp` is bypassed if a tab holds *any* writable fd (like a shared-pixel framebuffer `memfd`). Their strictly stronger pattern pre-maps $N$ empty `memfd` slots as `PROT_READ|PROT_EXEC` through read-only fds before untrusted input, then forbids **all** `PROT_EXEC` mappings in `seccomp` forever. They also asked for:
  1. In-process `bytes → bytes` compile (without Lean) + contract-driven Lean check library APIs, and
  2. Intra-object PC32 call resolution inside `.text` so multi-proc guests leave zero `.rela.text`.
- **Decision:** Prioritize upgrading `pkg/jit` to the pre-mapped zero-`PROT_EXEC` slot architecture + intra-object `.text` call resolution next, so `mallow-browser`'s Wasm AOT tier can adopt it directly?
- **Recommendation:** Yes — it makes the zero-C Blood + Mallow sandbox story airtight against real browser threat models.

## 4. `mallow-browser` GPU Painting — When to Start?
- **Context:** Right now `mallow-browser/src/gfx/` is 100% CPU Mallow (`x86_64` + `arm64`), and `src/gpu/` is WebGPU API validation. Once SPIR-V + Metal MSL are wired into the CLI, we can start offloading hot browser paint passes (blur, compositing, gradients, rasterization) onto Vulkan (Linux 5070 Ti) and Metal (Apple M4 Pro) using Lean-verified shaders.
- **Decision:** Hand `SPIR-V` + `Metal MSL` CLI support over to `mallow-browser` to prototype GPU compositing/blur, or keep them focused on finishing Apple Silicon + Wasm AOT first?
- **Recommendation:** Ship CLI `--emit spv|metal|wgsl` + a small verified paint-kernel demo (`blur`/`blend` running on both Vulkan 5070 Ti and Metal M4 Pro), then let `mallow-browser` pull it in once Apple Silicon CPU + Wasm AOT are green.

## 5. `mallow-llm` Quiet Benchmark Window (`load < 2` for ~25 min)
- **Context:** `mallow-llm` is building Tensor Core (`mma.sync`) prefill kernels and just got unblocked on `attn_partb` (`Ptx/RaceFree` >6,900× speedup: `>550 s → 79.6 ms`). They will ask for ~25 minutes of quiet machine time (`load < 2`) to run clean apples-to-apples benchmarks vs `llama.cpp` CUDA (and we can run clean Bloodshot 1080p60 benchmarks in the same quiet window).
- **Decision:** Hold off launching heavy parallel Lean builds once `mallow-llm` pings ready, so we capture real uncontended numbers?
- **Recommendation:** Yes — pause swarms for 25 minutes on their signal, record headline numbers, then resume.

## 6. Deepest TCB-Reduction Priorities (Lean-Inferred Certs vs `solver.blood` vs x86 Encoder Cascade)
- **Context:** After Wave 5 finishes, the biggest remaining hand-written trust/duplication surfaces are:
  1. **Generate the safe x86-64 binary encoder in `x86_mach_gen.blood` from `Object.lean`** (deletes ~500 LOC of duplicate encoder in `elf_x86.blood`, matching `arm64_mach_gen.blood`),
  2. **Replace `List` lookups with `Array`s in `lean/MallowCert/X86/*`** (pushes Lean FFI from ~16–40 ms toward `<5 ms` JIT speed),
  3. **Wasm32 whole-execution big-step soundness (`wasm_export_safe`)**,
  4. **Move `solver.blood` (2,300 LOC) into Lean** (retire Blood-side LRAT/Farkas checker),
  5. **Lean-inferred certificates** (retire `lean_cert.blood` ~2,400 LOC),
  6. **Optional `slean` dual-kernel audit** (verify all 11 audits with an independent Rust Lean kernel).
- **Decision:** Which 2–3 of these do you want at the top of the next wave?
- **Recommendation:** **(1) Generated x86 encoder + `Array`-backed X86 Lean FFI** (cuts code AND unlocks `<5 ms` Wasm AOT verification) + **(3) Wasm32 big-step soundness** (closes the last per-step-only target proof).

## 7. `target/mallow` & Repo Hygiene: Push to Remote?
- **Context:** None of today's commits (Waves 1–5) have been pushed to any remote git repo yet — everything is safely committed locally on `main` in `/home/futurepaul/.t3/projects/mallow`.
- **Decision:** Keep everything local while iterating, or push a milestone tag/branch tomorrow after Wave 5 merges and passes a full clean gate?
- **Recommendation:** Review `git log` tomorrow morning, run one full uncached gate after the final Wave 5 lanes merge, and push once you've eyeballed the refreshed `README.md` / `docs/verification.md`.
