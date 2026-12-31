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

#guard [LayoutPrim.void, .bool, .u8, .i8, .u16, .i16, .f16, .u32, .i32, .f32, .u64, .i64, .f64,
    .f32x4, .u32x4, .v128, .v256, .v512].map (fun p => (primSize p, primAlign p)) ==
  [(0,1), (1,1), (1,1), (1,1), (2,2), (2,2), (2,2), (4,4), (4,4), (4,4), (8,8), (8,8), (8,8),
    (16,16), (16,16), (16,16), (32,32), (64,64)]
#guard (handleSize .pointer, handleAlign .pointer, handleSize .descriptor, handleAlign .descriptor) ==
  (8, 8, 16, 8)
#guard [0,1,63,64,65].map (alignUp · 64) == [0,64,64,64,128]
#guard [0,1,2].map (fun a => alignUp 7 a) == [7,7,8]
#guard alignUp 7 12 == 12 && alignUp 25 12 == 36
#guard arraySize 4 0x1fffffff == 0x7ffffffc && arraySize 4 0x20000000 == 0x7fffffff

private def probe : List LayoutField := [⟨1,1⟩, ⟨4,4⟩, ⟨8,8⟩, ⟨2,2⟩]
private def offsets (p : Bool) (fs : List LayoutField) := (placeFields p 0 fs).map (·.offset)
#guard offsets false probe == [0,4,8,16] && layoutSize false 1 probe == 24 && layoutAlign false 1 probe == 8
#guard offsets true probe == [0,1,5,13] && layoutSize true 1 probe == 15 && layoutAlign true 1 probe == 1
#guard layoutSize false 64 probe == 64 && layoutAlign false 64 probe == 64
#guard layoutSize true 16 [⟨1,1⟩, ⟨4,4⟩] == 5 && layoutAlign true 16 [⟨1,1⟩, ⟨4,4⟩] == 16
-- A layout nested by value contributes its own size and alignment.
#guard offsets false [⟨1,1⟩, ⟨64,64⟩, ⟨1,1⟩] == [0,64,128] && layoutSize false 1 [⟨1,1⟩, ⟨64,64⟩, ⟨1,1⟩] == 192
#guard layoutSize false 32 [] == 0 && layoutAlign false 0 [] == 1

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

private def prims : Array LayoutPrim := #[.u8,.i8,.u16,.i16,.u32,.i32,.u64,.i64,.f16,.f32,.f64,
  .f32x4,.u32x4,.v128,.v256,.v512,.bool,.void]

private def pairs : List Nat → Option (List LayoutField)
  | [] => some []
  | size :: align :: rest => return ⟨size, align⟩ :: (← pairs rest)
  | _ => none

/-- `prim i`, `array size count`, or `layout packed explicit (size align)*`. The
    answer for a layout is its size, its alignment, then offset:align per field.
    This evaluates the specification that the placement theorems are about. -/
private def layoutQuery : String → List Nat → Option String
  | "prim", [i] => do
    let p ← prims[i]?
    return s!"{primSize p} {primAlign p}"
  | "array", [size, count] => return s!"{arraySize size count}"
  | "layout", isPacked :: explicit :: rest => do
    guard (isPacked ≤ 1)
    let p := isPacked == 1
    let fs ← pairs rest
    let placed := (placeFields p 0 fs).map fun q => s!" {q.offset}:{q.align}"
    return s!"{layoutSize p explicit fs} {layoutAlign p explicit fs}" ++ String.join placed
  | _, _ => none

/-- Decimal rows: src dst word, op lhs rhs width signed ptx, or a named layout
    query. Invalid input is distinct from a well-formed operation which has no
    folded value. -/
private def query (row : String) : Option String := do
  let words := row.splitOn " "
  if let some kind := words.head? then
    if ["prim", "array", "layout"].contains kind then
      return ← layoutQuery kind (← words.tail.mapM String.toNat?)
  match ← words.mapM String.toNat? with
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
