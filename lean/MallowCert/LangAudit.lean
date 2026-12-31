import Lean
import MallowCert.Lang

open MallowCert.Lang

#guard promoteBinary .bitOr .u32 .u64 false false false == .convertBoth .u64
#guard promoteBinary .bitXor .u32 .u64 false false false == .convertBoth .u64
#guard evalConstBinOp .bitOr 5 0x700000005 64 .unsigned false == some 0x700000005
#guard evalConstBinOp .bitXor 5 0x700000005 64 .unsigned false == some 0x700000000
#guard promoteBinary .bitOr .u64 .i32 false true false == .convertRight .u64
#guard evalConstBinOp .bitOr 0 (evalCast 0xffffffff .i32 .u64) 64 .unsigned false ==
  some 0xffffffffffffffff
#guard evalConstBinOp .div 0x8000000000000000 0xffffffffffffffff 64 .signed false ==
  some 0x8000000000000000
#guard evalConstBinOp .rem 0x8000000000000000 0xffffffffffffffff 64 .signed true == some 0
#guard evalConstBinOp .rem 0xfffffffffffffff9 3 64 .signed true == some 0xffffffffffffffff
#guard evalConstBinOp .div 1 256 8 .unsigned false == none
#guard evalConstBinOp .rem 1 65536 16 .signed false == none
#guard [32,64].all fun w =>
  evalConstBinOp .shl 1 w.toUInt64 w .unsigned false == some 1 &&
  evalConstBinOp .shl 1 w.toUInt64 w .unsigned true == some 0 &&
  evalConstBinOp .shr (scalarMask w) w.toUInt64 w .unsigned true == some 0 &&
  evalConstBinOp .sar (scalarMask w) w.toUInt64 w .signed true == some (scalarMask w)
#guard evalConstBinOp .shl 1 0x700000005 64 .unsigned true == some 0
#guard evalConstBinOp .shl 1 0x700000005 64 .unsigned false == some 32
#guard evalCast 0x123480 .u8 .u64 == 128
#guard evalCast 0x123480 .i8 .i64 == 0xffffffffffffff80
#guard evalCast 0x12348000 .u16 .u64 == 32768
#guard evalCast 0x12348000 .i16 .i64 == 0xffffffffffff8000
#guard evalCast 256 .u8 .bool == 0

open Lean in
run_cmd do
  let env ← getEnv
  let mut native : NameSet := {}
  let mut thms := #[]
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `MallowCert.Lang do continue
    if let .axiomInfo ai := ci then
      let id := privateToUserName name
      unless !ai.isUnsafe && id.getPrefix.getString! == "bv_decide" &&
          id.getPrefix.getPrefix.getString! == "_native" && id.getString!.startsWith "ax_" &&
          ai.type.isAppOfArity ``Eq 3 && ai.type.getAppArgs[0]! == mkConst ``Bool &&
          ai.type.getAppArgs[1]!.isAppOfArity ``Std.Tactic.BVDecide.Reflect.verifyBVExpr 2 &&
          ai.type.appArg! == mkConst ``Bool.true do
        throwError "Unexpected Lang axiom {name}"
      native := native.insert name
    if ci.isTheorem then thms := thms.push name
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete Lang declaration {name}"
  for name in thms do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax || native.contains ax do
        throwError "{name} depends on forbidden axiom {ax}"
  logInfo m!"Audited {thms.size} Lang theorems, {native.toList.length} native bv_decide checks, 0 unexpected axioms, 0 forbidden axioms, 0 sorry"

private def types : Array ScalarTy := #[.u8,.i8,.u16,.i16,.u32,.i32,.u64,.i64,.bool]
private def ops : Array ConstBinOp := #[.add,.sub,.mul,.div,.rem,.bitAnd,.bitOr,.bitXor,
  .shl,.shr,.sar,.min,.max,.eq,.ne,.lt,.le,.gt,.ge,.and,.or]

/-- Decimal rows: src dst word, or op lhs rhs width signed ptx. Invalid input
    is distinct from a well-formed operation which has no folded value. -/
private def query (row : String) : Option String := do
  match ← (row.splitOn " ").mapM String.toNat? with
  | [src,dst,x] => return toString (evalCast x.toUInt64 (← types[src]?) (← types[dst]?))
  | [op,x,y,w,s,p] =>
    guard (s ≤ 1 && p ≤ 1)
    let r := evalConstBinOp (← ops[op]?) x.toUInt64 y.toUInt64 w
      (if s == 1 then .signed else .unsigned) (p == 1)
    return (r.map toString).getD "none"
  | _ => none

def main (args : List String) : IO Unit := do
  IO.println s!"Lang scalar schema {langSchemaFingerprint}"
  if args.isEmpty then return
  let ["--eval-batch", path] := args | throw (IO.userError "expected --eval-batch <path>")
  let out ← IO.FS.Handle.mk (path ++ ".out") .write
  for row in (← IO.FS.lines path) do
    let some result := query row | throw (IO.userError s!"invalid scalar query {row}")
    out.putStrLn result
