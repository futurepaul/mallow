import Lean
import MallowCert.Arm64Mach

/-! Blood types and the word encoder, derived from the elaborated definitions
    in Arm64Mach.lean. Each function is specialized by constructor, so the
    arms below are the reduced Lean equations and not a second opcode table.
    An unsupported construct is a build error. -/
namespace MallowCert.ExportArm64
open Lean Meta Arm64

private def types := [``Arm64Reg, ``Arm64VReg, ``Arm64Cond, ``Arm64Width, ``Alu, ``Ext, ``Lanes, ``Neon, ``LaneShift, ``VShift, ``VectorOp,
  ``Crypto2, ``Crypto3, ``Carry, ``BitOp, ``Vec8, ``Offset, ``Access, ``ScalarFP, ``FPUnary, ``FPExpr, ``Arm64Insn]

/-- Definitions in dependency order, with the visibility of their Blood form. -/
private def functions := [
  (``Arm64Reg.code, true), (``Arm64VReg.code, true), (``Arm64Cond.code, true), (``Arm64Width.sf, false),
  (``Arm64Width.bits, true), (``Arm64Width.ft, false), (``Alu.opcode, false), (``Alu.shift, false), (``Ext.opcode, false),
  (``Crypto2.opcode, false), (``Crypto3.opcode, false), (``Carry.opcode, false),
  (``Lanes.bits, true), (``Lanes.full, true), (``Lanes.encode, false),
  (``Neon.opcode, false), (``Neon.tagBits, false), (``Neon.valid, true), (``Lanes.suffix, true),
  (``Lanes.widen, false), (``Neon.dst, true), (``shiftLanes, false), (``shiftWidth, true),
  (``VShift.src, true), (``VShift.dst, true), (``VShift.left, true), (``Crypto2.lanes, true),
  (``LaneShift.opcode, false),
  (``VShift.opcode, false), (``VShift.valid, false), (``BitOp.opcode, false), (``Vec8.opcode, false), (``Offset.encode, false), (``Access.opcode, false), (``ScalarFP.opcode, false),
  (``FPUnary.opcode, false), (``FPExpr.encode, false), (``Arm64.r3, false), (``Arm64.wide, false),
  (``encodeArm64, false), (``Offset.valid, false), (``Arm64Insn.valid, false)]

private def snake (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    if c.isUpper && !out.isEmpty then out := out.push '_'
    out := out.push c.toLower
  return out

private def bloodType (n : Name) : String :=
  let s := n.getString!
  if s.startsWith "Arm64" then s else "Arm64" ++ s

private def fnName (n : Name) : String :=
  if n == ``encodeArm64 then "arm64_word"
  else if types.contains n.getPrefix then bloodType n.getPrefix ++ "." ++ n.getString!
  else "arm64_" ++ n.getString!

private def variant (n : Name) := n.getString!.capitalize

private def ctors (n : Name) : MetaM (List Name) := do
  let .inductInfo info ← getConstInfo n | throwError "Expected an inductive type: {n}"
  return info.ctors

/-- Blood has no 12-bit integer. A BitVec field is a u32 with a range check. -/
private partial def typeName (ty : Expr) : MetaM String := do
  match ty.getAppFnArgs with
  | (``UInt32, _) | (``Nat, _) | (``BitVec, _) => return "u32"
  | (``UInt16, _) => return "u16"
  | (``Bool, _) => return "bool"
  | (``String, _) => return "str"
  | (``Option, #[a]) => return "Option<" ++ (← typeName a) ++ ">"
  | (n, _) =>
    if types.contains n then return bloodType n
    throwError "Unsupported field type {ty}"

private def localName (x : Expr) : MetaM String := do
  return snake (← x.fvarId!.getUserName).eraseMacroScopes.getString!

private def fieldsOf (ctor : Name) (k : Array Expr → MetaM α) : MetaM α := do
  forallTelescope (← getConstInfo ctor).type fun xs _ => k xs

private def braces (xs : List String) : String :=
  if xs.isEmpty then "" else " { " ++ String.intercalate ", " xs ++ " }"

private def enumDecl (n : Name) : MetaM String := do
  let mut copy := true
  let mut cases := []
  for c in ← ctors n do
    let fields ← fieldsOf c fun xs => xs.toList.mapM fun x => do
      return (← localName x) ++ ": " ++ (← typeName (← inferType x))
    if fields.any (·.endsWith ": str") then copy := false
    cases := cases ++ ["    " ++ variant c ++ braces fields]
  return (if copy then "@derive(Copy, Eq, Show)" else "@derive(Eq, Show)") ++
    "\npub enum " ++ bloodType n ++ " {\n" ++ String.intercalate "\n" cases ++ "\n}"

/-- Join arms with equal results. Names are bound only where the body uses them. -/
private def matchText (scrutinee pad : String) (arms : List (String × String)) : String := Id.run do
  let mut groups : List (List String × String) := []
  for (pat, body) in arms do
    if groups.any (·.2 == body) then
      groups := groups.map fun (ps, b) => if b == body then (ps ++ [pat], b) else (ps, b)
    else groups := groups ++ [([pat], body)]
  let mut lines := ["match " ++ scrutinee ++ " {"]
  for (ps, body) in groups do
    let mut line := ""
    for p in ps do
      if line.isEmpty then line := pad ++ "    " ++ p
      else if line.length + p.length > 100 then
        lines := lines ++ [line]
        line := pad ++ "    | " ++ p
      else line := line ++ " | " ++ p
    lines := lines ++ [line ++ " => " ++ body]
  return String.intercalate "\n" (lines ++ [pad ++ "}"])

private def infixOps : List (Name × String) := [
  (``BEq.beq, "=="), (``bne, "!="), (``LT.lt, "<"), (``Bool.and, "&&"), (``Bool.or, "||"),
  (``HOr.hOr, "|"), (``HAnd.hAnd, "&"), (``HSub.hSub, "-"), (``HXor.hXor, "^"), (``HShiftLeft.hShiftLeft, "<<"),
  (``HShiftRight.hShiftRight, ">>"), (``HMul.hMul, "*")]

private def flat := [``Bool.and, ``Bool.or, ``HOr.hOr]

private def unparen (s : String) : String := ((s.drop 1).dropEnd 1).toString

mutual

private partial def splitCases (x term : Expr) (pad : String) : MetaM String := do
  let ty ← whnf (← inferType x)
  let (n, params) := (ty.getAppFn.constName!, ty.getAppArgs)
  let arms ← (← ctors n).mapM fun c => do
    let applied := mkAppN (mkConst c (ty.getAppFn.constLevels!)) params
    forallTelescope (← inferType applied) fun xs _ => do
      let body ← render (term.replaceFVar x (mkAppN applied xs)) (pad ++ "    ")
      let used ← xs.toList.mapM fun y => do
        let name ← localName y
        let words := body.splitToList fun c => !(c.isAlphanum || c == '_')
        return if words.contains name then some name else none
      let names := used.filterMap id
      let rest := if names.length < xs.size then [".."] else []
      let pat := if n == ``Option && !names.isEmpty then "(" ++ String.intercalate ", " names ++ ")"
                 else braces (names ++ rest)
      return ("." ++ variant c ++ pat, body)
  return matchText (← localName x) pad arms

/-- Reduce a match on known constructors. Split on the variable that blocks it. -/
private partial def renderMatch (e : Expr) (pad : String) : MetaM String := do
  match ← reduceMatcher? e with
  | .reduced e => render e.headBeta pad
  | .stuck stuck =>
    let some n := stuck.getAppFn.constName? | throwError "Unsupported match {e}"
    let .recInfo info ← getConstInfo n | throwError "Unsupported match {e}"
    let major := stuck.getAppArgs[info.getMajorIdx]!
    unless major.isFVar do throwError "Unsupported discriminant {major}"
    splitCases major e pad
  | _ => throwError "Unsupported match {e}"

private partial def render (term : Expr) (pad : String) : MetaM String := do
  let e := term.consumeMData
  if e.isFVar then return ← localName e
  if let .lit (.strVal s) := e then return reprStr s
  let some n := e.getAppFn.constName? | throwError "Unsupported ARM64 term {e}"
  let args := e.getAppArgs
  let last := args.size - 1
  let arg := fun i => render args[i]! pad
  if n == ``Bool.true then return "true"
  if n == ``Bool.false then return "false"
  if n == ``OfNat.ofNat then
    let some k := args[1]!.rawNatLit? | throwError "Expected a numeral {e}"
    if k < 256 then return s!"{k}u32"
    return "0x" ++ String.ofList (Nat.toDigits 16 k) ++ "u32"
  if [``Nat.toUInt32, ``BitVec.toNat].contains n then return ← arg last
  if n == ``UInt16.toUInt32 then return (← arg last) ++ ".to_u32()"
  if n == ``Bool.not then return "!" ++ (← arg last)
  if n == ``Decidable.decide then return ← arg 0
  if n == ``Eq && args[last]! == mkConst ``Bool.true then return ← arg 1
  if n == ``ite then
    return "(if " ++ (← arg 1) ++ " { " ++ (← arg 3) ++ " } else { " ++ (← arg 4) ++ " })"
  if n == ``List.contains then
    let some (_, xs) := args[last-1]!.listLit? | throwError "Expected a list literal {e}"
    let y ← arg last
    return "(" ++ String.intercalate " || " (← xs.mapM fun x => do return (← render x pad) ++ " == " ++ y) ++ ")"
  if (← getMatcherInfo? n).isSome then return ← renderMatch e pad
  if let some op := infixOps.lookup n then
    let left ← arg (last - 1)
    let right ← arg last
    let same := fun (i : Nat) (s : String) =>
      if flat.contains n && args[i]!.consumeMData.isAppOf n then unparen s else s
    return "(" ++ same (last - 1) left ++ " " ++ op ++ " " ++ same last right ++ ")"
  if functions.any (·.1 == n) then
    return fnName n ++ "(" ++ String.intercalate ", " (← args.toList.mapM (render · pad)) ++ ")"
  if types.contains n.getPrefix && args.isEmpty then return bloodType n.getPrefix ++ "." ++ variant n
  throwError "Unsupported ARM64 primitive {n} in {e}"

end

private def functionDecl (n : Name) (exported : Bool) : MetaM String := do
  let .defnInfo info ← getConstInfo n | throwError "Expected a definition: {n}"
  lambdaTelescope info.value fun xs body => do
    -- Definitions by equations take their last argument without a binder name.
    let decls ← xs.toList.mapM fun x => do return (x.fvarId!, ← inferType x)
    let named ← decls.foldlM (init := ← getLCtx) fun ctx (id, _) => do
      let old := (← id.getUserName).eraseMacroScopes
      return ctx.setUserName id (if old.getString!.startsWith "x" then `x else old)
    withLCtx named (← getLocalInstances) do
      let params ← decls.mapM fun (id, ty) => do return (← localName (.fvar id)) ++ ": " ++ (← typeName ty)
      let text ← render body "    "
      let text := if text.startsWith "(" && !text.startsWith "(if" then unparen text else text
      return (if exported then "pub fn " else "priv fn ") ++ fnName n ++ "(" ++
        String.intercalate ", " params ++ ") -> " ++ (← typeName (← inferType body)) ++
        " {\n    " ++ text ++ "\n}"

/-- Lean's BitVec types exclude oversized immediates. Blood must test them. -/
private def fits (n : Name) (nested : List Name) : MetaM String := do
  let arms ← (← ctors n).mapM fun c => fieldsOf c fun xs => do
    let mut names := []
    let mut tests := []
    for x in xs do
      let name ← localName x
      let ty ← inferType x
      if let some w := (ty.getAppFnArgs matches (``BitVec, _)) |> fun b => if b then ty.appArg!.nat? else none then
        names := names ++ [name]
        tests := tests ++ [s!"{name} < {2^w}"]
      else if nested.contains (ty.constName?.getD .anonymous) then
        names := names ++ [name]
        tests := tests ++ [s!"{name}.fits()"]
    let rest := if names.length < xs.size then [".."] else []
    return ("." ++ variant c ++ braces (names ++ rest),
      if tests.isEmpty then "true" else String.intercalate " && " tests)
  return "priv fn " ++ bloodType n ++ ".fits(x: " ++ bloodType n ++ ") -> bool {\n    " ++
    matchText "x" "    " arms ++ "\n}"

/-- Constructors named after their mnemonic print and parse without a table. -/
private def nameFn (n : Name) : MetaM String := do
  let arms ← (← ctors n).mapM fun c => fieldsOf c fun xs => do
    if c == ``VShift.lane then return (".Lane { kind, .. }", "kind.name()")
    return ("." ++ variant c ++ (if xs.isEmpty then "" else " { .. }"), "\"" ++ c.getString! ++ "\"")
  return "pub fn " ++ bloodType n ++ ".name(x: " ++ bloodType n ++ ") -> str {\n    " ++
    matchText "x" "    " arms ++ "\n}"

private def lookup (n : Name) (fn param ty : String) (key : String → Option String) : MetaM String := do
  let arms := (← ctors n).filterMap fun c =>
    (key c.getString!).map fun k => "        " ++ k ++ " => .Some(." ++ variant c ++ ")"
  return "pub fn " ++ fn ++ "(" ++ param ++ ": " ++ ty ++ ") -> Option<" ++ bloodType n ++ "> {\n    match " ++
    param ++ " {\n" ++ String.intercalate "\n" arms ++ "\n        _ => .None\n    }\n}"

private def number (s : String) : Option String := (s.drop 1).toString.toNat?.map toString
private def quoted (s : String) : Option String := some ("\"" ++ s ++ "\"")

private def tagName [Repr α] (x : α) : String :=
  "." ++ ((reprStr x).splitOn "." |>.getLast!).capitalize

private def vectorOp : VectorOp → String
  | .neon op a => ".Neon" ++ braces ["op: " ++ tagName op, "arr: " ++ tagName a]
  | .moveV a => ".MoveV" ++ braces ["arr: " ++ tagName a]
  | .extract full => ".Extract" ++ braces [s!"full: {full}"]
  | .shift op bits =>
    let kind := match op with
      | .lane k full => ".Lane" ++ braces ["kind: " ++ tagName k, s!"full: {full}"]
      | _ => tagName op
    ".Shift" ++ braces ["op: " ++ kind, s!"bits: {bits}"]
  | .crypto2 op => ".Crypto2" ++ braces ["op: " ++ tagName op]
  | .crypto3 op => ".Crypto3" ++ braces ["op: " ++ tagName op]
  | .vec8 op => ".Vec8" ++ braces ["op: " ++ tagName op]

/-- Project the same rows into a mnemonic index for effects and a precise
    operand index for parsing. Refuse ambiguous spellings at generation. -/
private def vectorTable : MetaM String := do
  let mut specs := []
  let mut forms := []
  for row in vectorForms do
    let key := reprStr (String.intercalate "." (row.name :: row.lanes))
    if forms.any (fun (k,_) => k == key) then throwError "Duplicate vector form {key}"
    forms := forms ++ [(key, ".Some(" ++ vectorOp row.op ++ ")")]
    let name := reprStr row.name
    let count := if row.op matches .neon .tbl2 _ then 3 else row.lanes.length
    let spec := ".Some(Arm64VectorSpec" ++ braces [s!"count: {count}", s!"reads_dst: {row.readsDst}",
      "feature: " ++ reprStr row.feature] ++ ")"
    if let some old := specs.lookup name then
      unless old == spec do throwError "Inconsistent vector properties for {name}"
    else specs := specs ++ [(name,spec)]
  let crypto := Crypto3.all.map fun op =>
    (tagName op, "(" ++ String.intercalate ", " (op.lanes.map reprStr) ++ ")")
  return String.intercalate "\n\n" [
    "pub struct Arm64VectorSpec {\n    pub count: u8\n    pub reads_dst: bool\n    pub feature: str\n}",
    "pub fn arm64_vector_spec(name: str) -> Option<Arm64VectorSpec> {\n    " ++
      matchText "name" "    " (specs ++ [("_",".None")]) ++ "\n}",
    "pub fn arm64_feature(name: str) -> str {\n    if arm64_vector_spec(name) is .Some(s) { s.feature.clone() } else { \"\" }\n}",
    "pub fn arm64_neon_reads_dst(name: str) -> bool {\n    arm64_vector_spec(name) is .Some(s) && s.reads_dst\n}",
    "pub fn arm64_vector_form(key: str) -> Option<Arm64VectorOp> {\n    " ++
      matchText "key" "    " (forms ++ [("_",".None")]) ++ "\n}",
    "pub fn Arm64Crypto3.lanes(op: Arm64Crypto3) -> (str, str, str) {\n    " ++
      matchText "op" "    " crypto ++ "\n}"]

set_option maxHeartbeats 4000000 in
private def generate : MetaM String := do
  let schema := String.intercalate "\n\n" (s!"/// BRK immediate that Lean must prove unreachable.\npub const ARM64_PROOF_TRAP: u16 = {proofTrap}" ::
    (← types.mapM enumDecl) ++
    (← functions.mapM fun (n, p) => functionDecl n p) ++
    [← fits ``Offset [], ← fits ``Arm64Insn [``Offset], ← vectorTable])
  let hash : UInt64 := schema.toUTF8.data.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037
  unless hash == arm64SchemaFingerprint do
    throwError "The ARM64 instruction schema changed. Set arm64SchemaFingerprint to {hash} in Arm64Mach.lean."
  return String.intercalate "\n\n" [
    "// GENERATED FROM lean/MallowCert/Arm64Mach.lean — DO NOT EDIT BY HAND\nnamespace mallow.isa",
    s!"pub const ARM64_SCHEMA_FINGERPRINT: u64 = {hash}", schema,
    "/// Lean's encodeArm64. Out-of-range fields and register-31 aliases have no word.
pub fn Arm64Insn.encode(x: Arm64Insn) -> Option<u32> {
    if x.fits() && x.valid() { .Some(arm64_word(x)) } else { .None }
}",
    ← nameFn ``Arm64Reg, ← nameFn ``Arm64Cond, ← nameFn ``Alu, ← nameFn ``Ext, ← nameFn ``Neon, ← nameFn ``LaneShift, ← nameFn ``VShift, ← nameFn ``BitOp, ← nameFn ``Vec8,
    ← nameFn ``Crypto2, ← nameFn ``Crypto3, ← nameFn ``Carry,
    ← lookup ``Carry "arm64_carry" "name" "str" quoted,
    ← nameFn ``Access, ← nameFn ``ScalarFP,
    ← lookup ``Arm64Reg "arm64_reg" "n" "u8" number, ← lookup ``Arm64VReg "arm64_vreg" "n" "u8" number,
    ← lookup ``Arm64Cond "arm64_cond" "name" "str" quoted, ← lookup ``Alu "arm64_alu" "name" "str" quoted,
    ← lookup ``Ext "arm64_ext" "name" "str" quoted,
    ← lookup ``BitOp "arm64_bitop" "name" "str" quoted,
    ← lookup ``ScalarFP "arm64_scalar_fp" "name" "str" quoted] ++ "\n"

elab "arm64Blood%" : term => return mkStrLit (← generate)

end MallowCert.ExportArm64

set_option maxHeartbeats 4000000 in
def MallowCert.exportArm64Blood : String := arm64Blood%
