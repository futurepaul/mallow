# Porting Mallow: Adding an Architecture, ABI, or OS

Mallow separates **language semantics**, **calling conventions**, **object containers**, **CPU/GPU instruction sets**, and **OS syscalls** so adding a new `(hardware, OS)` pair never requires duplicating the compiler or re-proving memory safety from scratch.

Everything flows **from Lean 4 down into Blood** via `lake exe mw-gen-blood --write` (enforced by `mw-gen-blood --check` inside `lean/build_static_lib.sh`). You never hand-edit generated encoders, layout tables, or ABI tables in Blood.

## Which door do you walk through?

| What you want to add | What you touch | New `.lean` proofs? |
| --- | --- | --- |
| **1. New OS or ABI on an existing CPU** (e.g. macOS ARM64, Windows x64, FreeBSD, bare-metal) | `Core/Abi.lean` (+ container parser only if not ELF64/Mach-O64) + thin `.mlw` syscall module | Small ABI theorems only; **zero** new instruction or bounds proofs |
| **2. New instructions / ISA extension on an existing target** (e.g. AVX-512 VNNI, NEON dotprod, PTX `mma.sync`) | `<Arch>/Mach.lean`, `<Arch>/Machine.lean`, `<Arch>/Step*.lean`, `emit/<arch>.blood` | Encoding roundtrip + step preservation for the new ops only |
| **3. Brand-new CPU or GPU architecture** (e.g. RISC-V RV64GC, SPIR-V Vulkan compute) | New `<Arch>/` adapter over shared `Core/` + `emit/<arch>.blood` | Thin ISA-to-`Core/` adapter; inherits `Lang`, `Core/Abi`, `Core/DiffGraph`, `Core/Caps`, `Protocol`, and `SourcePolicy` |

---

## Case 1: New OS or ABI on an existing CPU

99% of Mallow's Lean proofs depend on the **ISA**, not the OS. Linux x86-64, macOS x86-64, and Windows x64 run the same x86-64 instructions; Linux ARM64 and Apple Silicon macOS run the same AArch64 instructions.

1. **Calling convention (`lean/MallowCert/Core/Abi.lean`):**
   - Add an `AbiKind` variant and `AbiConfig` table entry (`gpArgCount`, `fpArgCount`, `packNarrowStack`, `shadowSpaceBytes`, `stackAlign`, `sharedRegCounter`).
   - Add closed oracle theorems matching `clang -target <triple> -O2 -S` on narrow stack arguments and split pointer+length slices.
   - Run `(cd lean && lake exe mw-gen-blood --write)` — this regenerates `compiler/src/ir/abi_gen.blood` automatically.
2. **Object container (only if your OS does not use ELF64 or Mach-O64, e.g. Windows PE/COFF):**
   - Add a container parser (~150 lines) in `lean/MallowCert/<Arch>/Object.lean` that extracts `.text`, `.rodata`, `.bss`, symbols, and relocations and hands the decoded instruction stream straight to the **existing** `<Arch>/Certify.lean`.
   - Add the matching writer in `compiler/src/emit/` and wire `--emit <fmt>` in `main.blood` and `verify/artifact.blood`.
3. **OS syscalls (`pkg/os/<os>.mlw` or host edge module):**
   - Lean does not model the Linux, XNU, or NT kernels. Put raw `syscall` / `svc` wrappers in a small, isolated `unsafe proc` / `io proc` edge module (one tiny proc per syscall so `mallow check --assumptions` produces a 1-to-1 audit ledger).
   - Keep `--deny-unsafe` on all compute kernels; bind both into Blood/Rust/C via `mallow bindgen`.

---

## Case 2: New instructions or ISA extension on an existing target

1. **Define the typed instruction and binary encoder in Lean (`lean/MallowCert/<Arch>/Mach.lean`):**
   - Add the constructor to the Lean `Insn` enum and its exact byte/word encoder + decoder.
   - Prove the roundtrip lemma (`decode (encode insn) = some insn`) and check exact bytes against `as` / `clang` / `ptxas`.
   - Run `(cd lean && lake exe mw-gen-blood --write)` — this cascades the new constructor, encoder, and updated schema fingerprint into `compiler/src/isa/<arch>_mach_gen.blood`.
2. **Add concrete semantics and abstract transfer (`<Arch>/Machine.lean`, `<Arch>/Step*.lean`):**
   - For pure register instructions (most SIMD / ALU ops), state which registers are read/written and prove `step_preserves_certified` (typically a few lines).
   - For memory or warp-collective instructions, discharge the bounds/alignment/uniformity obligation using shared `Core/DiffGraph.lean` and `Core/Caps.lean` (or `Ptx` uniformity rules).
3. **Emit and test (`compiler/src/emit/<arch>.blood`, `compiler/src/isa/<arch>.blood`):**
   - Allow the instruction in `isa/<arch>.blood` with its required target feature flag.
   - Emit the generated typed constructor from `emit/<arch>.blood`.
   - Add: (a) assembler byte-parity test, (b) live hardware or QEMU bit-exact execution test, and (c) negative Lean test proving invalid operands / missing bounds are rejected.

---

## Case 3: Brand-new CPU or GPU architecture

A new architecture plugs into **five shared pieces you do not rewrite**:
- `lean/MallowCert/Lang.lean` → `compiler/src/ir/lang_gen.blood` (scalar arithmetic, casts, layout size/align/field offsets)
- `lean/MallowCert/Core/Abi.lean` → `compiler/src/ir/abi_gen.blood` (register & caller-stack parameter placement)
- `lean/MallowCert/Core/DiffGraph.lean` & `Core/Caps.lean` (relational bounds, early-return refinement, `min`/mask/div rules, stack-slot capabilities & init tracking)
- `lean/MallowCert/Protocol.lean` → `compiler/src/verify/protocol_gen.blood` (ownership / channel / slot-pool exclusivity)
- `compiler/src/verify/mach_policy.blood` (`extract_source_policy` → thin per-target wire serializer)

### Step-by-step checklist
1. **Typed ISA + Blood cascade:** Create `lean/MallowCert/<Arch>/Mach.lean` and `Export<Arch>Blood.lean`, register it in `lean/ExportMain.lean`, and generate `compiler/src/isa/<arch>_mach_gen.blood`. Blood never hand-encodes binary opcodes or re-parses assembly strings.
2. **Concrete machine model + thin certifier adapter:** Create `<Arch>/Machine.lean` (registers, flags, memory/stack step) and `<Arch>/Certify.lean` mapping each instruction onto `Core/DiffGraph` and `Core/Caps`, proving the top-level entry safety theorem (`export_safe` / `checkObject_sound`).
3. **Container checker, FFI, and audit:**
   - `<Arch>/Object.lean` parses the emitted object container byte-for-byte against `Mach.lean` and the independent source policy.
   - `<Arch>/Ffi.lean` exports `@[export mw_lean_certify_<arch>]`; wire the thin buffer-capped C shim in `compiler/csrc/mw_cert.c` and the `MwCert` method in `compiler/src/verify/mach_check.blood`.
   - `<Arch>/Audit.lean` adds a dedicated `lean_lib <Arch>Audit` target in `lean/lakefile.lean` and runs in `lean/build_static_lib.sh` asserting **0 `sorry`, 0 forbidden axioms**.
4. **Blood backend & CLI wiring:**
   - Add a thin policy wire serializer in `compiler/src/verify/mach_policy.blood` over `SourcePolicy`.
   - Implement `compiler/src/emit/<arch>.blood` emitting typed `<arch>_mach_gen.blood` instructions straight into the object writer.
   - Wire `--target <arch>` into `cmd_check`, `cmd_build`, and `mallow verify <artifact> --against <src.mlw>` (`verify/artifact.blood`).

---

## Mandatory 4-Point Done Gate

No architecture, ABI, or OS port is complete until all four hold:

1. **Lean audits green:** `(cd lean && LEAN_NUM_THREADS=2 ./build_static_lib.sh)` passes every audit with **0 `sorry`, 0 forbidden axioms** and `mw-gen-blood --check` passes for all generated Blood modules.
2. **Compiler clean:** `(cd compiler && BLOOD_JOBS=2 blood check && BLOOD_JOBS=2 blood lint && BLOOD_NO_VERDICT_CACHE=1 BLOOD_JOBS=2 blood test)` exits 0 with **0 lint findings**.
3. **Hardware / assembler parity:** Emitted machine encodings match the native assembler (`as` / `clang` / `ptxas`) byte-for-byte, and real test kernels run bit-exactly on target hardware or QEMU (including negative trap/bounds tests).
4. **Independent disk verification & honest ledger:** `mallow verify <artifact> --against <src.mlw>` accepts freshly built objects, rejects every 1-bit flip/truncation, and the target's exact guarantees and limits are documented in [docs/verification.md](verification.md).
