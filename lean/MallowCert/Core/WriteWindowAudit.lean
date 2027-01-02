import Lean
import MallowCert.Core.WriteWindow

open MallowCert.Core.WriteWindow

/-! ## Automated Module Audit (0 sorry, 0 forbidden axioms, strict standard axioms) -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut stated := 0
  let mut used : List Name := []
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `MallowCert.Core.WriteWindow do continue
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
  unless stated > 0 do throwError "Missing WriteWindow theorems"
  logInfo m!"Audited {total} WriteWindow theorems ({stated} in source), 0 sorry, 0 forbidden axioms"
  logInfo m!"Axioms used {used}"

/-! ## Headline Theorem Axiom Printouts -/

#print axioms subWindow_preservesOutside
#print axioms emptyWindow_preservesAll
#print axioms disjointWindows_nonInterfering
#print axioms checkWriteWindow_sound
#print axioms checked_call
#print axioms checked_readonly
#print axioms readonly_subWindow
#print axioms calls_compose
#print axioms onBail_compose

/-! ## Executable certificates for live objects [0, 32) and strings [32, 64) -/

private def strings : Window := (32, 64)
private def straight (w : Window) (g : CFG) : Bool :=
  checkWriteWindow w g (List.replicate g.length .unknown)

-- Read every byte of the live prefix, then fill the entire string window.
private def readLive : CFG := (List.range 32).map fun i => .readMem (.imm i) 1 (i + 1)

#guard straight strings (readLive ++ [.writeMem (.imm 32) 32 33, .ret])
#guard straight (0, 0) [.readMem (.imm 31) 1 1, .writeScratch 2, .ret]
#guard straight strings [.writeScratch 1, .writeMem (.imm 63) 1 2, .writeScratch 3, .ret]

-- A nested callee fills [start + 8, stop - 8). Empty callees need no overlap.
#guard straight (40, 56) [.writeMem (.imm 40) 16 1, .ret]
#guard straight strings [.call (40, 56) 1, .call (56, 64) 2, .ret]
#guard straight strings [.call (0, 0) 1, .call (91, 72) 2, .ret]

-- All three writes can fit the backing slice. Each violates the string window.
#guard !straight strings [.writeMem (.imm 31) 1 1, .ret]
#guard !straight strings [.writeMem (.imm 64) 1 1, .ret]
#guard !straight strings [.writeMem (.imm 60) 8 1, .ret]
#guard !straight (32, 32) [.writeMem (.imm 32) 1 1, .ret]
#guard !straight strings [.call (31, 56) 1, .ret]
#guard !straight strings [.call (40, 65) 1, .ret]

-- r0 starts at 32. Each iteration stores one byte and increments r0.
private def loop (limit : Nat) : CFG :=
  [.set 0 32 1, .branch 0 limit 2 4, .writeMem (.reg 0) 1 3, .add 0 1 1, .ret]

private def loopTable (header body : Nat) : Table :=
  [.unknown, .range 0 32 header, .range 0 32 body, .range 0 32 body, .unknown]

#guard checkWriteWindow strings (loop 64) (loopTable 64 63)
-- The back edge includes 64 even though the store never sees it.
#guard !checkWriteWindow strings (loop 64) (loopTable 63 63)
-- With a late exit the honest store fails, and forging the body fact fails too.
#guard !checkWriteWindow strings (loop 65) (loopTable 65 64)
#guard !checkWriteWindow strings (loop 65) (loopTable 65 63)

-- The full width matters for register addresses as well.
private def wide (r : Reg) (addr : Nat) : Bool :=
  checkWriteWindow strings [.set 0 addr 1, .writeMem (.reg r) 8 2, .ret]
    [.unknown, .range 0 addr addr, .unknown]

#guard wide 0 56
#guard !wide 0 60
#guard !wide 1 56

-- A load or even a readonly callee can overwrite the cursor.
private def clobber (op : Op) : Bool :=
  checkWriteWindow strings [.set 0 32 1, op, .writeMem (.reg 0) 1 3, .ret]
    [.unknown, .range 0 32 32, .range 0 32 32, .unknown]

#guard !clobber (.readMem (.imm 0) 0 2)
#guard !clobber (.call (0, 0) 2)

-- Reject missing nodes, dangling targets, forged entry bounds and extra rows.
#guard !checkWriteWindow strings [] []
#guard !checkWriteWindow strings [.ret] []
#guard !checkWriteWindow strings [.writeScratch 1] [.unknown]
#guard !checkWriteWindow strings [.ret] [.range 0 32 63]
#guard !checkWriteWindow strings [.ret] [.unknown, .unknown]
