import Lean
import MallowCert.Core.Stencil

open MallowCert.Core.Stencil

-- Audit every theorem in `MallowCert.Core.Stencil` (including generated and private
-- declarations): 0 sorry, 0 unexpected axioms, strictly standard Lean axioms.
open Lean in
run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut stated := 0
  let mut used : List Name := []
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `MallowCert.Core.Stencil do continue
    if ci matches .axiomInfo _ then throwError "Unexpected Stencil axiom {name}"
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete Stencil declaration {name}"
    if ci.isTheorem then
      total := total + 1
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
        unless used.contains ax do used := ax :: used
      if (← Elab.Command.liftCoreM (findDeclarationRanges? name)).isSome then stated := stated + 1
  if total == 0 then throwError "Stencil missing from audit"
  logInfo m!"Audited {total} Stencil theorems, 0 native bv_decide checks, 0 forbidden axioms, 0 unexpected axioms, 0 sorry ({stated} stated in source, the rest generated). Axioms used: {used}"

#print axioms decodeI32_encodeI32
#print axioms decodeI64_encodeI64
#print axioms holes_disjoint_and_in_bounds
#print axioms stitch_length_exact
#print axioms stitch_trailing_int3
#print axioms stitch_preserves_immutable_bytes
#print axioms stitch_imm_in_range
#print axioms stitch_linked_holes_equal
#print axioms stitch_branch_targets_valid
#print axioms stitch_entry_and_terminator
#print axioms stitch_stack_safe
#print axioms stitch_rejects_invalid_catalog
#print axioms stitch_rejects_empty
#print axioms stitch_rejects_bad_stencil_id
#print axioms stitch_rejects_overflow
#print axioms stitch_rejects_missing_terminator
#print axioms stitch_rejects_bad_target
#print axioms stitch_rejects_unmetered_backward_branch
#print axioms stitch_rejects_oob_imm
#print axioms stitch_rejects_stack_violation
#print axioms vmCatalog_valid
#print axioms goldenSumHeap_ok

-- Concrete positive & negative `#guard` witnesses.
#guard catalogValid vmCatalog
#guard vmCatalog.size == 14

-- 1. Golden heap-sum program stitches cleanly, preserves INT3 padding, and relocates branches.
#guard match checkAndStitch vmCatalog goldenSumHeapProg 4096 64 with
  | .ok out =>
      out.code.size == out.totalBytes &&
      out.totalBytes == 278 &&
      out.slotImage.size == 4096 &&
      out.slotImage.data[278]! == INT3_BYTE &&
      out.slotImage.data[4095]! == INT3_BYTE &&
      -- CMP_LT_JMP at pc=2 (start=64, hole=28, next RIP=96) targets pc=5 (start=126): disp = +30
      readI32At out.slotImage (64 + 28) == 30 &&
      -- JMP_BACK_FUEL at pc=11 (start=248, hole=21, next RIP=273) targets pc=1 (start=39): disp = -234
      readI32At out.slotImage (248 + 21) == -234 &&
      -- Linked local-slot holes in ADD_I64 at pc=6 (start=144) both equal 2
      readI32At out.slotImage (144 + 3) == 2 &&
      readI32At out.slotImage (144 + 15) == 2
  | .error _ => false

-- 2. Empty program rejected.
#guard match checkAndStitch vmCatalog [] 4096 64 with
  | .error .emptyProgram => true
  | _ => false

-- 3. Unknown stencil ID rejected.
#guard match checkAndStitch vmCatalog [{ stencilId := 99 }] 4096 64 with
  | .error (.unknownStencil 0 99) => true
  | _ => false

-- 4. Missing prologue or duplicate prologue rejected.
#guard match checkAndStitch vmCatalog [{ stencilId := STENCIL_RET_ACC }] 4096 64 with
  | .error .badEntry => true
  | _ => false
#guard match checkAndStitch vmCatalog [
    { stencilId := STENCIL_PROLOGUE, immVal := 10 },
    { stencilId := STENCIL_PROLOGUE, immVal := 10 },
    { stencilId := STENCIL_RET_ACC }
  ] 4096 64 with
  | .error .badEntry => true
  | _ => false

-- 5. Missing terminator rejected.
#guard match checkAndStitch vmCatalog [
    { stencilId := STENCIL_PROLOGUE, immVal := 10 },
    { stencilId := STENCIL_LOAD_CONST, immVal := 42 }
  ] 4096 64 with
  | .error .missingTerminator => true
  | _ => false

-- 6. Slot overflow rejected.
#guard match checkAndStitch vmCatalog goldenSumHeapProg 64 64 with
  | .error (.slotOverflow 278 64) => true
  | _ => false

-- 7. OOB local slot index and zero fuel charge rejected.
#guard match checkAndStitch vmCatalog [
    { stencilId := STENCIL_PROLOGUE, immVal := 10 },
    { stencilId := STENCIL_LOAD_LOCAL, immVal := 64 },
    { stencilId := STENCIL_RET_ACC }
  ] 4096 64 with
  | .error (.immOutOfRange 1 0 64 0 63) => true
  | _ => false
#guard match checkAndStitch vmCatalog [
    { stencilId := STENCIL_PROLOGUE, immVal := 10 },
    { stencilId := STENCIL_JMP_BACK_FUEL, immVal := 0, targetIdx := 1 }
  ] 4096 64 with
  | .error (.immOutOfRange 1 0 0 1 1000) => true
  | _ => false

-- 8. OOB branch target, entry-targeting branch, and unmetered backward branch rejected.
#guard match checkAndStitch vmCatalog [
    { stencilId := STENCIL_PROLOGUE, immVal := 10 },
    { stencilId := STENCIL_CMP_LT_JMP, immVal := 0, targetIdx := 9 },
    { stencilId := STENCIL_RET_ACC }
  ] 4096 64 with
  | .error (.badBranchTarget 1 9 3) => true
  | _ => false
#guard match checkAndStitch vmCatalog [
    { stencilId := STENCIL_PROLOGUE, immVal := 10 },
    { stencilId := STENCIL_JMP_BACK_FUEL, immVal := 1, targetIdx := 0 }
  ] 4096 64 with
  | .error (.badBranchTarget 1 0 2) => true
  | _ => false
#guard match checkAndStitch vmCatalog [
    { stencilId := STENCIL_PROLOGUE, immVal := 10 },
    { stencilId := STENCIL_CMP_LT_JMP, immVal := 0, targetIdx := 1 },
    { stencilId := STENCIL_RET_ACC }
  ] 4096 64 with
  | .error (.unmeteredBackwardBranch 1 1) => true
  | _ => false

-- 9. Invalid catalog (overlapping holes / hole at offset 0) rejected.
private def badOverlapCatalog : Array StencilDef := #[
  { id := 0, name := "BAD", bytes := ByteArray.mk #[0x90, 0x00, 0x00, 0x00, 0x00, 0x00],
    holes := [
      { offset := 1, width := 4, kind := .imm32, minVal := 0, maxVal := 10 },
      { offset := 3, width := 4, kind := .imm32, minVal := 0, maxVal := 10 }
    ],
    stackDelta := 0, maxStackNeed := 0, isEntry := false, isTerminator := true,
    readsMemBounded := true, chargesFuel := false }
]
#guard !catalogValid badOverlapCatalog
#guard match checkAndStitch badOverlapCatalog [{ stencilId := 0, immVal := 1 }] 4096 64 with
  | .error .invalidCatalog => true
  | _ => false

-- 10. Abstract stack-depth underflow / overflow / CFG mismatch rejected on stack-machine stencils.
private def stackCatalog : Array StencilDef := #[
  { id := 0, name := "PUSH", bytes := ByteArray.mk #[0x90], holes := [],
    stackDelta := 1, maxStackNeed := 0, isEntry := false, isTerminator := false,
    readsMemBounded := true, chargesFuel := false },
  { id := 1, name := "ADD", bytes := ByteArray.mk #[0x90], holes := [],
    stackDelta := -1, maxStackNeed := 2, isEntry := false, isTerminator := false,
    readsMemBounded := true, chargesFuel := false },
  { id := 2, name := "HALT", bytes := ByteArray.mk #[0xc3], holes := [],
    stackDelta := 0, maxStackNeed := 1, isEntry := false, isTerminator := true,
    readsMemBounded := true, chargesFuel := false }
]
#guard catalogValid stackCatalog
#guard (checkAndStitch stackCatalog [{ stencilId := 0 }, { stencilId := 0 }, { stencilId := 1 }, { stencilId := 2 }] 4096 4).isOk
#guard match checkAndStitch stackCatalog [{ stencilId := 0 }, { stencilId := 1 }, { stencilId := 2 }] 4096 4 with
  | .error (.stackViolation 1) => true
  | _ => false
#guard match checkAndStitch stackCatalog [{ stencilId := 0 }, { stencilId := 0 }, { stencilId := 0 }, { stencilId := 2 }] 4096 2 with
  | .error (.stackViolation 2) => true
  | _ => false
