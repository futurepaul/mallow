import Lean
import MallowCert.Core.BailPurity

open MallowCert.Core.BailPurity

/-! ## Automated Module Audit (0 sorry, 0 forbidden axioms, strict standard axioms) -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut stated := 0
  let mut used : List Name := []
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `MallowCert.Core.BailPurity do continue
    if ci matches .axiomInfo _ then throwError "Unexpected axiom {name}"
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete declaration {name}"
    if ci.isTheorem then
      total := total + 1
      if (← Elab.Command.liftCoreM (findDeclarationRanges? name)).isSome then stated := stated + 1
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
        unless used.contains ax do used := ax :: used
  unless stated > 0 do throwError "Missing BailPurity theorems"
  logInfo m!"Audited {total} BailPurity theorems ({stated} in source), 0 sorry, 0 forbidden axioms"
  logInfo m!"Axioms used {used}"

/-! ## Headline Theorem Axiom Printouts -/

#print axioms checkBailPurity_sound
#print axioms checked_call
#print axioms readonly_preserves_external
#print axioms onBail_preserves_external_except
#print axioms onBail_preserves_external
#print axioms scratch_does_not_dirty
#print axioms call_readonly_compose
#print axioms call_onBail_branch_compose

/-! ## Executable certificates. Indices start at zero. -/

private def clean : PurityAbs := {}
private def dirty : PurityAbs := { dirty := true }
private def bail : PurityAbs := ⟨false, .exact 0⟩
private def other : PurityAbs := ⟨true, .notVal 0⟩

#guard checkBailPurity (.onBail 0)
  [.writeScratch 1, .setRet (.exact 0) 2, .ret] [clean, clean, bail]
#guard checkBailPurity (.onBail 0)
  [.call .readonly 1, .setRet (.exact 0) 2, .ret] [clean, clean, bail]
#guard checkBailPurity .readonly
  [.readExternal 1, .writeScratch 2, .call .readonly 3, .ret] [clean, clean, clean, clean]

-- The same store is permitted only when the tracked result excludes the sentinel.
private def storeThen (r : RetVal) : CFG := [.writeExternal 7 1, .setRet r 2, .ret]

#guard checkBailPurity (.onBail 0) (storeThen (.exact 1)) [clean, dirty, ⟨true, .exact 1⟩]
#guard checkBailPurity (.onBail 0) (storeThen (.notVal 0)) [clean, dirty, other]
#guard !checkBailPurity (.onBail 0) (storeThen (.exact 0)) [clean, dirty, ⟨true, .exact 0⟩]
#guard !checkBailPurity (.onBail 0) (storeThen .unknown) [clean, dirty, dirty]
#guard !checkBailPurity (.onBail 1) (storeThen (.exact 1)) [clean, dirty, ⟨true, .exact 1⟩]

-- The sentinel edge forwards zero cleanly. The other edge may store and
-- return the callee's nonzero value, but cannot switch to a bail result.
#guard checkBailPurity (.onBail 0)
  [.call (.onBail 0) 1 2, .ret, .writeExternal 7 3, .ret] [clean, bail, other, other]
#guard !checkBailPurity (.onBail 0)
  [.call (.onBail 0) 1 2, .ret, .setRet (.exact 0) 3, .ret]
  [clean, bail, other, ⟨true, .exact 0⟩]
#guard !checkBailPurity (.onBail 0)
  [.writeExternal 7 1, .call (.onBail 0) 2 3, .ret, .ret] [clean, dirty, bail, other]
#guard !checkBailPurity (.onBail 0)
  [.call .unrestricted 1, .setRet (.exact 0) 2, .ret] [clean, dirty, ⟨true, .exact 0⟩]
#guard !checkBailPurity .readonly [.call .unrestricted 1, .ret] [clean, dirty]

-- Unobserved results merge both outcomes. A readonly call can also
-- overwrite an earlier nonzero return value without clearing dirtiness.
#guard !checkBailPurity (.onBail 0) [.call (.onBail 0) 1, .ret] [clean, bail]
#guard !checkBailPurity (.onBail 0)
  [.writeExternal 7 1, .setRet (.exact 1) 2, .call .readonly 3, .ret]
  [clean, dirty, ⟨true, .exact 1⟩, other]
#guard checkBailPurity default [.call .unrestricted 1, .ret] [clean, dirty]

-- A clean early bail and a diamond on the non-bail path. Only one arm
-- stores. The shared return joins exact 1 with all nonzero results.
#guard checkBailPurity (.onBail 0)
  [.branch 1 3, .setRet (.exact 0) 2, .ret, .branch 4 5,
   .setRet (.exact 1) 7, .writeExternal 7 6, .setRet (.notVal 0) 7, .ret]
  [clean, clean, bail, clean, clean, clean, dirty, other]

-- A back edge revisits the clean entry. Reject both the honest dirty join
-- at the bail return and a forged clean invariant that drops the back edge.
private def loop (body : Op) : CFG := [.branch 1 2, body, .setRet (.exact 0) 3, .ret]

#guard checkBailPurity (.onBail 0) (loop (.writeScratch 0)) [clean, clean, clean, bail]
#guard !checkBailPurity (.onBail 0) (loop (.writeExternal 7 0))
  [dirty, dirty, dirty, ⟨true, .exact 0⟩]
#guard !checkBailPurity (.onBail 0) (loop (.writeExternal 7 0)) [clean, clean, clean, bail]

-- Only the explicitly exempt byte is ignored. Check malformed certificates too.
#guard checkBailPurity (.onBail 0) (storeThen (.exact 0)) [clean, clean, bail] (· == 7)
#guard !checkBailPurity (.onBail 0) (storeThen (.exact 0)) [clean, clean, bail] (· == 8)
#guard !checkBailPurity (.onBail 0) (storeThen (.exact 0)) [clean, clean, bail]
#guard !checkBailPurity .readonly [] []
#guard !checkBailPurity .readonly [.readExternal 1] [clean]
#guard !checkBailPurity .readonly [.ret] [bail]
#guard !checkBailPurity .readonly [.ret] [clean, clean]
