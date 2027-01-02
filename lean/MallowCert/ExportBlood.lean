import Lean
import MallowCert.Object

namespace MallowCert

private def snake (s : String) : String := Id.run do
  let mut out := ""
  let mut upper := false
  for c in s.toList do
    if c.isUpper && !upper && !out.isEmpty then out := out.push '_'
    upper := c.isUpper
    out := out.push c.toLower
  return out

private def variant (s : String) : String :=
  if ["rr", "rrr", "rri", "rrri"].contains s then s.toUpper else s.capitalize

private def tagName (c : WireCase) := "MACH_TAG_" ++ (snake c.name).toUpper

private def braces (items : List String) : String :=
  if items.isEmpty then "" else " { " ++ String.intercalate ", " items ++ " }"

private def declaration (t : WireSchema) : String := Id.run do
  let copy := !t.cases.any fun c => c.fields.any fun f => f.2.startsWith "Vec<"
  let derive := if copy then "@derive(Copy, Eq, Show)" else "@derive(Eq, Show)"
  let record := t.kind == .record
  let kind := if record then "struct" else "enum"
  let mut lines := [derive, "pub " ++ kind ++ " Mach" ++ t.name ++ " {"]
  for c in t.cases do
    let fields := c.fields.map fun (name, ty) => snake name ++ ": " ++ ty
    if record then
      lines := lines ++ fields.map ("    pub " ++ ·)
    else
      lines := lines ++ ["    " ++ variant c.name ++ braces fields]
  return String.intercalate "\n" lines ++ "\n}"

private def writeValue (ty x : String) : String :=
  match ty with
  | "u8" => s!"out.push({x})"
  | "bool" => "out.push(if " ++ x ++ " { 1 } else { 0 })"
  | "u32" => s!"out.push_u32_le({x})"
  | "i64" => s!"out.push_u64_le({x}.to_u64())"
  | name => s!"write_{snake name}(mut out, {x})"

private def writeField (indent ty x : String) : List String :=
  if ty.startsWith "Option<" then
    let inner := ((ty.drop 7).dropEnd 1).toString
    [indent ++ "if " ++ x ++ " is .Some(value) {",
     indent ++ "    out.push(1)", indent ++ "    " ++ writeValue inner "value",
     indent ++ "} else {", indent ++ "    out.push(0)", indent ++ "}"]
  else if ty.startsWith "Vec<" then
    let inner := ((ty.drop 4).dropEnd 1).toString
    [indent ++ "out.push_u32_le(" ++ x ++ ".len().to_u32())",
     indent ++ "for item in " ++ x ++ " {", indent ++ "    " ++ writeValue inner "item", indent ++ "}"]
  else [indent ++ writeValue ty x]

private def encoder (t : WireSchema) : String := Id.run do
  let ty := "Mach" ++ t.name
  let fn := if t.kind == .word then "pub fn encode_mach_insn" else if t.name == "Width" || t.name == "MaskReg" then "pub fn write_" ++ snake ty else "priv fn write_" ++ snake ty
  let param := if t.kind == .word then "insn" else "x"
  let mut lines := [fn ++ "(mut out: Vec<u8>, " ++ param ++ ": " ++ ty ++ ") {"]
  if t.kind != .record then lines := lines ++ ["    match " ++ param ++ " {"]
  for c in t.cases do
    if t.kind == .record then
      for (name, fieldTy) in c.fields do
        lines := lines ++ writeField "    " fieldTy ("x." ++ snake name)
    else
      let pat := "        ." ++ variant c.name ++ braces (c.fields.map fun f => snake f.1) ++ " => "
      let tag := if t.kind == .word then "out.push_u16_le(" ++ tagName c ++ ")"
                 else s!"out.push({c.tag})"
      if c.fields.isEmpty then lines := lines ++ [pat ++ tag]
      else
        lines := lines ++ [pat ++ "{", "            " ++ tag]
        for (name, fieldTy) in c.fields do
          lines := lines ++ writeField "            " fieldTy (snake name)
        lines := lines ++ ["        }"]
  if t.kind != .record then lines := lines ++ ["    }"]
  return String.intercalate "\n" lines ++ "\n}"

/-- Source recognition and GAS printing use the same permanent wire names.
    The caller still checks features, operands and memory obligations. -/
private def vecAPI (parser : String) (t : WireSchema) : String :=
  let ty := "Mach" ++ t.name
  let parse := t.cases.map fun c => "        \"" ++ c.name ++ "\" => .Some(." ++ variant c.name ++ ")"
  let names := t.cases.map fun c => "        ." ++ variant c.name ++ " => \"" ++ c.name ++ "\""
  let vis := if ["sse_op", "vec_to_gpr_op", "gpr_to_vec_op"].contains parser then "priv" else "pub"
  let items := t.cases.zipIdx.map fun (c, i) =>
    (if i % 7 == 0 then "\n        " else " ") ++ "." ++ variant c.name ++ ","
  String.intercalate "\n" ([
    "priv fn all_" ++ parser ++ "s() -> Vec<" ++ ty ++ "> {",
    "    [" ++ String.join items ++ "\n    ]", "}", "",
    vis ++ " fn " ++ parser ++ "(mnemonic: str) -> Option<" ++ ty ++ "> {",
    "    match mnemonic {"] ++ parse ++ [
    "        _ => .None", "    }", "}", "",
    "pub fn " ++ ty ++ ".mnem(op: " ++ ty ++ ") -> str {",
    "    match op {"] ++ names ++ ["    }", "}"])

/-- The closed memory subset shares opcodes with its register equivalents. -/
private def vecAPIs : List String :=
  let regs := Mach.vecMemAluOpWire.schema.cases.map fun c =>
    "        ." ++ variant c.name ++ " => ." ++ variant c.name
  let compact := Mach.vecRRROpWire.ctors.filterMap fun c => do
    let (op, _) ← c.read.run ⟨ByteArray.empty, 0⟩
    guard op.compactVex
    return "        ." ++ variant c.spec.name ++ " => true"
  let numbers := Mach.vecRegWire.schema.cases.map fun c =>
    s!"        .{variant c.name} => {c.tag}"
  let lookup := Mach.vecRegWire.schema.cases.map fun c =>
    s!"        {c.tag} => .Some(.{variant c.name})"
  let masks := Mach.maskRegWire.schema.cases.map fun c => s!"        .{variant c.name} => {c.tag}"
  let maskLookup := Mach.maskRegWire.schema.cases.map fun c => s!"        {c.tag} => .Some(.{variant c.name})"
  [String.intercalate "\n" (["pub fn MachMaskReg.number(reg: MachMaskReg) -> u8 {", "    match reg {"] ++ masks ++ ["    }", "}"]),
   String.intercalate "\n" (["pub fn mask_reg(n: u8) -> Option<MachMaskReg> {", "    match n {"] ++ maskLookup ++ ["        _ => .None", "    }", "}"]),
   String.intercalate "\n" (["pub fn MachVecReg.number(reg: MachVecReg) -> u8 {",
     "    match reg {"] ++ numbers ++ ["    }", "}"]),
   String.intercalate "\n" (["pub fn vec_reg(n: u8) -> Option<MachVecReg> {",
     "    match n {"] ++ lookup ++ ["        _ => .None", "    }", "}"]),
   vecAPI "vec_to_gpr_op" Mach.vecToGprOpWire.schema,
   vecAPI "gpr_to_vec_op" Mach.gprToVecOpWire.schema,
   vecAPI "sha_op" Mach.shaOpWire.schema,
   vecAPI "sse_op" Mach.sseOpWire.schema,
   vecAPI "vec_rri_op" Mach.vecRRIOpWire.schema,
   vecAPI "vec_rrri_op" Mach.vecRRRIOpWire.schema,
   vecAPI "vec_load_op" Mach.vecLoadOpWire.schema,
   vecAPI "vec_store_op" Mach.vecStoreOpWire.schema,
   vecAPI "vec_rr_op" Mach.vecRROpWire.schema,
   vecAPI "vec_rrr_op" Mach.vecRRROpWire.schema,
   vecAPI "vec_mask_rr_op" Mach.vecMaskRROpWire.schema,
   vecAPI "mask_alu_op" Mach.maskAluOpWire.schema,
   String.intercalate "\n" (["pub fn MachVecRRROp.compact_vex(op: MachVecRRROp) -> bool {",
     "    match op {"] ++ compact ++ ["        _ => false", "    }", "}"]),
   vecAPI "vec_mem_alu_op" Mach.vecMemAluOpWire.schema,
   String.intercalate "\n" ([
     "pub fn MachVecMemAluOp.rrr(op: MachVecMemAluOp) -> MachVecRRROp {",
     "    match op {"] ++ regs ++ ["    }", "}"])]


/-! Translate the executable equations in Object.lean. ByteArray prefixes
    and Encoding values form a linear builder: emit directly into the
    caller's buffer, keeping at most one pending patch. No opcode data
    lives in this exporter. Unsupported Lean terms fail the build. -/
namespace ExportX86
open Lean Meta

private def obj (s : Name) := mkPrivateNameCore `MallowCert.Object (`MallowCert.X86 ++ s)

private def helpers := [
  ``Width.wide, ``Mach.scaleOK, ``Mach.dispOK, ``Mach.immOK, ``Mach.isShift,
  ``Mach.VecOperand.vex, ``Mach.VecLoadOp.maskLane, ``Mach.VecStoreOp.maskLane,
  ``Mach.VecRRROp.countShift, ``Mach.VecRRROp.evexOK, ``Mach.VecRRROp.widthOK,
  ``Mach.VecLoadOp.evexOK, ``Mach.VecLoadOp.valid, ``Mach.VecStoreOp.valid,
  ``Mach.VecToGprOp.valid, ``Mach.VecPureOp.valid] ++
  [`encodable, `addressFits, `gpr, `cc, `rm, `stack, `rxb, `modrm, `rex, `legacy, `rawLegacy, `pair, `extend,
   `scalar, `digit, `vex, `evex, `vector, `bmi, `transfer, `scalarFloat, `sse, `vecLoad, `rrr,
   `rrrPrefix, `pureVec].map obj ++ [``X86.encodeMachInsnBytes]

private def func (n : Name) : String :=
  if n == ``X86.encodeMachInsnBytes then "encode_x86_insn"
  else if (`MallowCert.Mach).isPrefixOf n && n.getPrefix != `MallowCert.Mach then
    "x86_" ++ snake n.getPrefix.getString! ++ "_" ++ snake n.getString!
  else "x86_" ++ snake n.getString!

private def machType (n : Name) : Option String :=
  let name := if n == ``MachInsn then "Insn" else n.getString!
  if machSchema.any (·.name == name) then some ("Mach" ++ name) else none

private def tyName (ty : Expr) : MetaM String := do
  let ty ← whnf ty
  match ty.getAppFnArgs with
  | (``UInt8, _) => return "u8"
  | (``UInt16, _) => return "u16"
  | (``UInt32, _) | (``Nat, _) => return "u32"
  | (``UInt64, _) => return "u64"
  | (``Int64, _) | (``Int, _) => return "i64"
  | (``Bool, _) => return "bool"
  | (``Option, #[a]) =>
    if a == mkConst ``Reg then return "Option<MachReg>"
    throwError "Unexpected x86 optional field {ty}"
  | (n, _) =>
    if n == obj `RM then return "X86RM"
    if let some t := machType n then return t
    throwError "Unsupported x86 type {ty}"

private def builder (ty : Expr) : MetaM Bool := do
  let ty ← whnf ty
  return ty.isConstOf ``ByteArray || ty.isConstOf ``X86.Encoding ||
    (ty.isAppOf ``Option && ty.appArg!.isConstOf ``X86.Encoding)

private def ident (x : Expr) : MetaM String := do
  let n := (← x.fvarId!.getUserName).eraseMacroScopes.getString!
  return if n.startsWith "x_" then "x" else snake n

private def binOps : List (Name × String) := [
  (``BEq.beq, "=="), (``bne, "!="), (``LT.lt, "<"), (``LE.le, "<="), (``GE.ge, ">="), (``GT.gt, ">"),
  (``Bool.and, "&&"), (``Bool.or, "||"), (``HOr.hOr, "|"), (``HAnd.hAnd, "&"), (``HXor.hXor, "^"),
  (``HShiftLeft.hShiftLeft, "<<"), (``HShiftRight.hShiftRight, ">>"),
  (``HAdd.hAdd, "+"), (``HSub.hSub, "-"), (``HMul.hMul, "*"), (``HDiv.hDiv, "/"), (``HMod.hMod, "%")]

private def lines (pad : String) (xs : List String) :=
  String.intercalate ("\n" ++ pad) (xs.filter (!·.isEmpty))

private def block (pad body : String) :=
  if body.isEmpty then "{}" else "{\n" ++ pad ++ "    " ++ body ++ "\n" ++ pad ++ "}"

private def needsBlock (s : String) := s.isEmpty || s.contains '\n'

private def matchBody (pad scrut : String) (arms : List (String × String)) : String := Id.run do
  let mut groups : List (List String × String) := []
  for (pat, body) in arms do
    if groups.any (·.2 == body) then
      groups := groups.map fun (ps, b) => if b == body then (ps ++ [pat], b) else (ps, b)
    else groups := groups ++ [([pat], body)]
  let mut rows := ["match " ++ scrut ++ " {"]
  for (ps, body) in groups do
    let mut row := ""
    for p in ps do
      if row.isEmpty then row := pad ++ "    " ++ p
      else if row.length + p.length > 102 then
        rows := rows ++ [row]
        row := pad ++ "    | " ++ p
      else row := row ++ " | " ++ p
    rows := rows ++ [row ++ " => " ++ if needsBlock body then block (pad ++ "    ") body else body]
  return String.intercalate "\n" (rows ++ [pad ++ "}"])

mutual

private partial def renderMatch (e : Expr) (pad : String) : MetaM String := do
  match ← reduceMatcher? e with
  | .reduced t => render t.headBeta pad
  | .stuck stuck =>
    let some n := stuck.getAppFn.constName? | throwError "Unsupported x86 match {e}"
    let .recInfo info ← getConstInfo n | throwError "Expected a recursor in {e}"
    let x := stuck.getAppArgs[info.getMajorIdx]!
    let ty ← whnf (← inferType x)
    let owner := ty.getAppFn.constName!
    let .inductInfo ind ← getConstInfo owner | throwError "Expected x86 enum {ty}"
    let arms ← ind.ctors.mapM fun c => do
      let ctor := mkAppN (mkConst c ty.getAppFn.constLevels!) ty.getAppArgs
      forallTelescope (← inferType ctor) fun xs _ => do
        let inst := mkAppN ctor xs
        let t := e.replace fun y => if y == x then some inst else none
        unless t != e do throwError "Cannot specialize x86 match {e} at {x}"
        let body ← render t (pad ++ "        ")
        let words := body.splitToList fun ch => !(ch.isAlphanum || ch == '_')
        let fields ← xs.toList.mapM ident
        let used := fields.filter words.contains
        let pat := if owner == obj `RM || owner == ``Option then
            if fields.isEmpty then "" else "(" ++ (used.headD "_") ++ ")"
          else braces (used ++ if used.length == fields.length then [] else [".."])
        return ("." ++ variant c.getString! ++ pat, body)
    return matchBody pad (← render x pad) arms
  | _ => throwError "Cannot reduce x86 match {e}"

private partial def render (term : Expr) (pad : String) : MetaM String := do
  let e := term.consumeMData.headBeta
  let deeper := pad ++ "    "
  if e.isFVar then
    if ← builder (← inferType e) then return ""
    return ← ident e
  if let .letE name ty val body _ := e then
    if val.isLambda then return ← render (body.instantiate1 val) pad
    return ← withLocalDeclD name ty fun x => do
      let rhs ← render val pad
      let head ← if ← builder ty then pure rhs else
        pure ("let " ++ (← ident x) ++ ": " ++ (← tyName ty) ++ " = " ++ rhs)
      return lines pad [head, ← render (body.instantiate1 x) pad]
  let some n := e.getAppFn.constName? | throwError "Unsupported x86 term {e}"
  let args := e.getAppArgs
  let last := args.size - 1
  let arg := fun i => render args[i]! pad
  if n == ``Bool.true then return "true"
  if n == ``Bool.false then return "false"
  if n == ``OfNat.ofNat then
    let some k := args[1]!.rawNatLit? | throwError "Expected an x86 numeral {e}"
    let num := if k < 10 then toString k else "0x" ++ String.ofList (Nat.toDigits 16 k)
    return num ++ (← tyName args[0]!)
  if n == ``Neg.neg then return "-" ++ (← arg last)
  if n == ``Bool.not then return "!" ++ (← arg last)
  if n == ``Decidable.decide then return ← arg 0
  if n == ``Eq && args[last]! == mkConst ``Bool.true then return ← arg 1
  if n == ``ite then
    let cond ← arg 1
    if ← builder (← inferType e) then
      let yes ← render args[3]! deeper
      let no ← render args[4]! deeper
      return "if " ++ cond ++ " " ++ block pad yes ++ if no.isEmpty then "" else " else " ++ block pad no
    return "(if " ++ cond ++ " { " ++ (← arg 3) ++ " } else { " ++ (← arg 4) ++ " })"
  if (← getMatcherInfo? n).isSome then return ← renderMatch e pad
  if let some op := binOps.lookup n then
    return "(" ++ (← arg (last-1)) ++ " " ++ op ++ " " ++ (← arg last) ++ ")"
  if n == ``Pure.pure || n == ``Id.run then return ← arg last
  if n == ``Bind.bind && args[4]!.isAppOf ``guard then
    let cond ← render args[4]!.getAppArgs[2]! pad
    let next := mkApp args[5]! (mkConst ``Unit.unit)
    return lines pad ["if !(" ++ cond ++ ") { return .Invalid }", ← render next pad]
  if n == ``Option.isSome then return (← arg last) ++ ".is_some()"
  if n == ``Option.isNone then return (← arg last) ++ ".is_none()"
  if n == ``Option.some then return ".Some(" ++ (← arg last) ++ ")"
  if n == ``Option.none then return ".None"
  if n == ``Option.getD && args[last-1]!.isAppOf ``Option.map then
    let m := args[last-1]!.getAppArgs
    unless m[2]!.isConstOf (obj `gpr) do throwError "Unexpected option map {e}"
    return "(if " ++ (← render m[3]! pad) ++ " is .Some(reg) { x86_gpr(reg) } else { " ++ (← arg last) ++ " })"
  if n == ``Nat.cast then return (← arg last) ++ ".to_i64()"
  if n == ``UInt32.toNat || n == ``Nat.toUInt32 || n == ``Int64.toInt || n == ``Int.toInt64 then return ← arg last
  if n == ``Array.size then return (← arg last) ++ ".len().to_u32()"
  if n == ``Int64.abs then
    let v ← arg last
    return "(if " ++ v ++ " < 0 { 0 - " ++ v ++ " } else { " ++ v ++ " })"
  if n == ``Min.min then return "std.num.min(" ++ (← arg (last-1)) ++ ", " ++ (← arg last) ++ ")"
  if [``UInt16.toUInt8, ``UInt32.toUInt8, ``UInt64.toUInt8].contains n then return (← arg last) ++ ".to_u8()"
  if n == ``UInt8.toUInt32 then return (← arg last) ++ ".to_u32()"
  if n == ``UInt64.toInt64 then return (← arg last) ++ ".to_i64()"
  if [``UInt8.toUInt64, ``UInt32.toUInt64, ``Int64.toUInt64].contains n then return (← arg last) ++ ".to_u64()"
  if n == ``Nat.toUInt8 && args[last]!.isAppOf ``Fin.val then
    let v := args[last]!.appArg!
    unless v.isAppOf ``MaskReg.index do throwError "Unexpected Fin index {e}"
    return (← render v.appArg! pad) ++ ".number()"
  if n == obj `vr || n == ``Mach.VecOperand.number then return (← arg last) ++ ".reg.number()"
  if n == ``Mach.VecWidth.bytes then return (← arg last) ++ ".bytes().to_u8()"
  if n == ``Width.bytes then return (← arg last) ++ ".bytes()"
  if n == ``Mach.VecRRROp.compactVex then return (← arg last) ++ ".compact_vex()"
  if n == ``Mach.VecMemAluOp.rrr then return (← arg last) ++ ".rrr()"
  if n == ``Mach.Address.mk then
    let fields := getStructureFields (← getEnv) ``Mach.Address
    let fs ← (fields.zip args).toList.mapM fun (f, v) => do return snake f.getString! ++ ": " ++ (← render v pad)
    return "MachAddress" ++ braces fs
  if n == obj `RM.reg || n == obj `RM.mem then return "X86RM." ++ variant n.getString! ++ "(" ++ (← arg 0) ++ ")"
  if n.getPrefix == `MallowCert.Mach.Address || [``Mach.VecOperand.w, ``Mach.Mem.width,
      ``Mach.Mem.addr, ``Mach.VecMem.bytes, ``Mach.VecMem.addr].contains n then
    return (← arg 0) ++ "." ++ snake n.getString!
  if n == ``ByteArray.empty then return ""
  if n == ``X86.Encoding.bytes then return ← arg 0
  if n == ``X86.zeroBytes then return "x86_zero_bytes(mut buf, " ++ (← arg last) ++ ")"
  if n == ``ByteArray.mk || n == obj `literal then
    let some (_, xs) := args[0]!.arrayLit? | throwError "Expected byte literal {e}"
    return lines pad (← xs.mapM fun a => do return "buf.push_byte(" ++ (← render a pad) ++ ")")
  if n == ``ByteArray.push then return lines pad [← arg 0, "buf.push_byte(" ++ (← arg 1) ++ ")"]
  if n == ``HAppend.hAppend then return lines pad [← arg (last-1), ← arg last]
  if n == ``X86.le then return lines pad [← arg 0, "x86_le(mut buf, " ++ (← arg 1) ++ ", " ++ (← arg 2) ++ ")"]
  if n == obj `imm then
    let body := (← getConstInfo n).value!
    return ← render (mkAppN body args).headBeta pad
  if n == ``X86.Encoding.mk then
    let mut patch := ""
    if args[1]!.isAppOf ``Option.some then
      let f := args[1]!.appArg!.getAppArgs
      let target := f[1]!
      let id ← render target.appArg! pad
      if target.isAppOf ``X86.Target.global && f[0]!.isAppOf ``ByteArray.size then
        patch := "patch = .Global { offset: buf.len(), id: " ++ id ++ ", addend: " ++ (← render f[2]! pad) ++ " }"
      else if target.isAppOf ``X86.Target.callee then
        patch := "patch = .Callee { offset: buf.len() + " ++ (← render f[0]! pad) ++ ".to_u64(), id: " ++ id ++
          ", addend: " ++ (← render f[2]! pad) ++ " }"
      else throwError "Unsupported fixup {e}"
    else if args[2]!.isAppOf ``Option.some then
      patch := "patch = .Branch(" ++ (← render args[2]!.appArg! pad) ++ ")"
    else if args[3]!.isAppOf ``Option.some then
      let t := args[3]!.appArg!.getAppArgs
      patch := "patch = .Table { jae_stop: buf.len() + " ++ (← render t[0]! pad) ++ ".to_u64(), tbl_offset: buf.len() + " ++
        (← render t[1]! pad) ++ ".to_u64() }"
    else unless (args[1]!.isAppOf ``Option.none && args[2]!.isAppOf ``Option.none && args[3]!.isAppOf ``Option.none) ||
        (args[1]!.isAppOf ``X86.Encoding.fixup && args[2]!.isAppOf ``X86.Encoding.branch && args[3]!.isAppOf ``X86.Encoding.table) do
      throwError "Unsupported patch {e}"
    return lines pad [patch, ← arg 0]
  if helpers.contains n then
    let mut pre := []
    let mut params := []
    if ← builder (← inferType e) then
      params := if n == obj `rex then ["mut buf"] else ["mut buf", "mut patch"]
    for a in args do
      if ← builder (← inferType a) then pre := pre ++ [← render a pad]
      else params := params ++ [← render a pad]
    return lines pad (pre ++ [func n ++ "(" ++ String.intercalate ", " params ++ ")"])
  if args.isEmpty then
    if let some t := machType n.getPrefix then return t ++ "." ++ variant n.getString!
  throwError "Unsupported x86 primitive {n} in {e}"

end

private def functionDecl (n : Name) : MetaM String := do
  let entry := n == ``X86.encodeMachInsnBytes
  let info ← getConstInfo n
  lambdaTelescope info.value! fun xs body => do
    let push ← builder (← inferType body)
    let mut params := if push then ["mut buf: std.bytes.Bytes"] else []
    if push && !entry && n != obj `rex then params := params ++ ["mut patch: X86Patch"]
    for x in xs do
      let ty ← inferType x
      unless ← builder ty do params := params ++ [(← ident x) ++ ": " ++ (← tyName ty)]
    let ret ← if entry then pure " -> X86Patch" else if push then pure "" else
      pure (" -> " ++ (← tyName (← inferType body)))
    let mut code ← render body "    "
    if entry then code := lines "    " ["let patch: X86Patch = .None", code, "patch"]
    if n == obj `modrm then
      code := lines "    " ["if m is .Mem(addr) && !x86_address_fits(addr) { patch = .Invalid; return }", code]
    let raw := [`gpr, `rm, `rex, `rawLegacy, `pair, `extend, `scalar].map obj
    let vis := if entry || raw.contains n || n == ``Mach.immOK then "pub" else "priv"
    return vis ++ " fn " ++ func n ++ "(" ++ String.intercalate ", " params ++ ")" ++ ret ++ " " ++ block "" code

private def generate : MetaM String := do
  let defs ← helpers.mapM fun n => do
    try functionDecl n catch ex => throwError "Generating {n}: {ex.toMessageData}"
  return String.intercalate "\n\n" (["/// One pending patch per instruction, with offsets into the caller's buffer.
@derive(Copy, Eq, Show)
pub enum X86Patch {
    None
    Invalid
    Global { offset: u64, id: u32, addend: i64 }
    Callee { offset: u64, id: u32, addend: i64 }
    Branch(u32)
    Table { jae_stop: u64, tbl_offset: u64 }
}

@derive(Copy)
pub enum X86RM {
    Reg(u8)
    Mem(MachAddress)
}

priv fn x86_le(mut buf: std.bytes.Bytes, n: u32, value: u64) {
    for i in 0..n { buf.push_byte((value >> (8 * i)).to_u8()) }
}

priv fn x86_zero_bytes(mut buf: std.bytes.Bytes, n: u32) {
    for _ in 0..n { buf.push_byte(0u8) }
}"] ++ defs)

elab "x86Blood%" : term => return mkStrLit (← generate)

/-! The wire enums are exhaustive. Classify their constructors before merging
    the register, immediate and memory forms that share a source spelling.
    Internal scalar codegen operations must not enlarge the inline allowlist. -/
namespace Safe
open Mach

private def entries (wire : WireType α) (f : α → β) : List (String × β) :=
  wire.ctors.filterMap fun c => do
    let (op, _) ← c.read.run ⟨ByteArray.empty, 0⟩
    return (c.spec.name, f op)

private inductive X86InsnClass where
  | Alu | ShiftCl | ShiftBmi2 | MulDiv | Move | WidenMove | Cmov | CmpTest
  | BitCount | VecPure | VecGprToVec | VecZeroUpper | NopFence | Internal
  deriving BEq, ToExpr

private inductive X86Feature where
  | Base | Bmi2 | Avx2 | Evex | Vnni | Vbmi | Vbmi2 | F16c | Sha | Aes | Pclmulqdq
  deriving BEq, ToExpr

private inductive X86OperandAccess where
  | None | Read | Write | ReadWrite
  deriving BEq, ToExpr

private def enumName [ToExpr α] (x : α) := (toExpr x).constName!.getString!

elab "safeEnums%" : term => do
  let defs ← [``X86InsnClass, ``X86Feature, ``X86OperandAccess].mapM fun n => do
    let .inductInfo info ← getConstInfo n | throwError "Expected an enum: {n}"
    let names := info.ctors.map fun c => "    " ++ c.getString!
    return "@derive(Copy, Eq, Show)\npub enum " ++ n.getString! ++ " {\n" ++
      String.intercalate "\n" names ++ "\n}"
  return mkStrLit (String.intercalate "\n\n" defs)

private structure Spec where
  kind : X86InsnClass := .VecPure
  lo : Nat := 2
  hi : Nat := 2
  feature : X86Feature := .Avx2
  flags : Bool := false
  access : X86OperandAccess := .Write
  floatMove : Bool := false
  floatAlu : Bool := false
  bw : Bool := false
  deriving BEq

private def scalar (kind : X86InsnClass) (n : Nat) (access : X86OperandAccess) (flags := false) : Spec :=
  { kind, lo := n, hi := n, feature := .Base, flags, access }

private def scalarRows : List (String × Spec) :=
  entries aluOpWire (fun op => scalar (if isShift op then .ShiftCl else .Alu) 2 .ReadWrite true) ++
  entries fenceOpWire (fun _ => scalar .NopFence 0 .None) ++
  (entries scalarOpWire (fun _ => scalar .BitCount 2 .Write true)).filter (·.1 != "crc32") ++
  [(["inc", "dec", "neg", "not"], scalar .Alu 1 .ReadWrite true),
   (["bswap"], scalar .Alu 1 .ReadWrite),
   (["imul"], { scalar .Alu 2 .ReadWrite true with hi := 3 }),
   (["mul", "div", "idiv"], scalar .MulDiv 1 .Read true),
   (["cdq", "cqo", "nop"], scalar .NopFence 0 .None),
   (["shlx", "shrx", "sarx"], { scalar .ShiftBmi2 3 .Write with feature := .Bmi2 }),
   (["mov", "lea"], scalar .Move 2 .Write),
   (["xchg"], scalar .Move 2 .ReadWrite),
   (["movzx", "movsx", "movsxd"], scalar .WidenMove 2 .Write),
   (["cmp", "test"], scalar .CmpTest 2 .Read true),
   (["prefetcht0"], scalar .NopFence 1 .Read)].flatMap fun (names, spec) =>
     names.map (·, spec)

-- Retain the original 2..3 source arity for the older AVX2 family.
-- The emitter checks the exact shape against VecPureOp.valid.
private def rr : VecRROp → Spec
  | .vmovdqa | .vmovdqu | .vpmovzxbd | .vpabsw => { hi := 3 }
  | .vpmovzxbw => { hi := 3, bw := true }
  | .vptest => { hi := 3, access := .Read, flags := true }
  | .vmovq => { kind := .VecGprToVec, feature := .Base }
  | .vpbroadcastb => { kind := .VecGprToVec, bw := true }
  | .vpbroadcastw | .vpbroadcastd | .vpbroadcastq => { kind := .VecGprToVec }
  | .vmovups | .vmovaps | .vbroadcastss => { floatMove := true }
  | .vmovdqu8 => { feature := .Evex, bw := true }
  | .vmovdqu32 | .vmovdqu64 | .vmovdqa32 | .vmovdqa64 => { feature := .Evex }
  | .vpmovdb => {} -- source must be ZMM, checked separately from the narrow AVX2 gate
  | .vcvtph2ps => { feature := .F16c }
  | .vpmovsxbw => { bw := true }
  | .vpmovsxbd | .vcvtdq2ps | .vcvtps2dq | .vsqrtps | .vpabsb | .vpmovsxwd | .vpmovzxwd => {}

private def three : Spec := { lo := 3, hi := 3 }

private def rrr : VecRRROp → Spec
  | .vpand | .vpandn | .vpor | .vpxor | .vpcmpeqb | .vpcmpeqw | .vpcmpeqd | .vpcmpeqq
  | .vpaddd | .vpaddq | .vpsubw | .vpsubd | .vpsubq | .vpmulld | .vpsadbw | .vpunpcklbw
  | .vpunpckhbw | .vpslld | .vpsrld | .vpsrad | .vpminub | .vpmaxub | .vpminsd | .vpmaxsd
  | .vpminsw | .vpmaxsw | .vpcmpgtw => { hi := 3 }
  | .vpaddb | .vpaddw | .vpsubb | .vpmaddubsw | .vpmaddwd | .vpshufb
  | .vpsllw | .vpsrlw | .vpsraw => { hi := 3, bw := true }
  | .vaddss | .vsubss | .vmulss | .vminss | .vmaxss | .vaddps | .vsubps | .vmulps
  | .vminps | .vmaxps | .vdivps | .vaddpd => { three with floatAlu := true }
  | .vfmadd231ps => { three with floatAlu := true, access := .ReadWrite }
  | .vpandd | .vpord | .vpxord => { three with feature := .Evex }
  | .vpdpbusd => { three with feature := .Vnni, access := .ReadWrite }
  | .vpackssdw => { three with bw := true }
  | .vaesenc | .vaesenclast => { three with feature := .Aes }
  | .vpermb => { three with feature := .Vbmi }
  | .vpermi2b => { three with feature := .Vbmi, access := .ReadWrite }
  | .vmovss => { floatMove := true } -- only the two-operand memory form is inline
  | .vmovsd | .vdivss => { three with kind := .Internal }
  | .vpsignb | .vpacksswb | .vpermd | .vpmullw | .vpackuswb | .vpcmpgtb | .vpcmpgtd
  | .vpunpcklwd | .vpunpckhwd | .vpunpckldq | .vpunpckhdq | .vpunpcklqdq | .vpunpckhqdq
  | .vpackusdw | .vpmulhrsw | .vpmulhuw | .vpmulhw | .vpmuludq | .vpavgb | .vpaddsw
  | .vpaddusb | .vpsubsw | .vpsubusb | .vpmaxsb | .vpminsb | .vpminuw | .vphaddd
  | .vpsignw | .vpsllvd | .vpsravd | .vpsrlvd => three

private def rri : VecRRIOp → Spec
  | .vpshufd | .vextracti128 => { hi := 3 }
  | .vpslld => rrr .vpslld | .vpsrld => rrr .vpsrld | .vpsrad => rrr .vpsrad
  | .vpsllw => rrr .vpsllw | .vpsrlw => rrr .vpsrlw | .vpsraw => rrr .vpsraw
  | .vextracti64x4 => { three with feature := .Evex }
  | .vaeskeygenassist => { three with feature := .Aes }
  | .vpermq | .vpshuflw | .vpslldq | .vpsrldq | .vpsrlq => three

private def four : Spec := { lo := 4, hi := 4 }

private def vecRows : List (String × Spec) :=
  entries vecRROpWire rr ++ entries vecRRROpWire rrr ++ entries vecMaskRROpWire (fun _ => { feature := .Vbmi2 }) ++ entries vecRRIOpWire rri ++
  entries vecRRRIOpWire (fun op => match op with
    | .vpclmulqdq => { four with feature := .Pclmulqdq }
    | .vinserti128 | .vperm2i128 | .vpalignr | .vpblendd | .vpblendw => four) ++
  entries shaOpWire (fun op =>
    { feature := .Sha, access := .ReadWrite, hi := if op == .sha256rnds2 then 3 else 2 }) ++
  entries vecToGprOpWire (fun op => match op with
    | .movd | .movq | .vmovd | .vmovq => rr .vmovq
    | .vpmovmskb | .vmovmskps | .vmovmskpd => { hi := 3 }
    | .cvttss2si | .cvttsd2si => { kind := .Internal, feature := .Base }) ++
  entries gprToVecOpWire (fun op => match op with
    | .movd | .movq | .vmovd | .vmovq => rr .vmovq
    | .cvtsi2ss | .cvtsi2sd => { kind := .Internal, feature := .Base }) ++
  entries sseOpWire (fun op => match op with
    | .ucomiss | .ucomisd => scalar .Internal 2 .Read true
    | .movaps => scalar .Internal 2 .Write
    | _ => scalar .Internal 2 .ReadWrite) ++
  [("vbroadcasti128", {}), ("vpblendvb", four), ("vzeroupper", scalar .VecZeroUpper 0 .None)]

private def vectors := vecRows.eraseDups

-- Overlapping forms must agree. Every opcode needs metadata, including
-- internal operations and the standalone VecPureOp cases without an op field.
#guard ((scalarRows ++ vectors).map Prod.fst).Nodup
#guard machSchema.all fun t =>
  if t.name == "VecPureOp" then
    t.cases.all fun c => c.fields.any (·.1 == "op") || vectors.any (·.1 == c.name)
  else if t.name.endsWith "Op" && (t.name.startsWith "Vec" ||
      ["GprToVecOp", "ShaOp", "SseOp"].contains t.name) then
    t.cases.all fun c => vectors.any (·.1 == c.name)
  else true

private def specText (s : Spec) : String :=
  ".Some(X86InsnSpec { class: ." ++ enumName s.kind ++ s!", min_ops: {s.lo}, max_ops: {s.hi}, " ++
  s!"feature: .{enumName s.feature}, op0: .{enumName s.access}, clobbers_flags: {s.flags}" ++ " })"

private def lookup : String :=
  let rows := (scalarRows ++ vectors).map fun (name, s) => (reprStr name, specText s)
  let cmov := specText (scalar .Cmov 2 .ReadWrite)
  "pub fn x86_insn_metadata(m: str) -> Option<X86InsnSpec> {\n    " ++
    matchBody "    " "m" (rows ++ [("_", "if m.starts_with(\"cmov\") { " ++ cmov ++ " } else { .None }")]) ++ "\n}"

private def predicate (name : String) (names : List String) : String :=
  let rows := names.eraseDups.map fun n => (reprStr n, "true")
  let vis := if ["evex_only", "requires_zmm", "supports_zmm"].contains name then "priv" else "pub"
  vis ++ " fn " ++ name ++ "(m: str) -> bool {\n    " ++
    matchBody "    " "m" (rows ++ [("_", "false")]) ++ "\n}"

private def selected (rows : List (String × α)) (p : α → Bool) :=
  (rows.filter fun (_, a) => p a).map Prod.fst

-- Ask the same validity equations as the encoder about mixed widths (including
-- ZMM sources) and narrow high-bank operands. Zero is a legal immediate here.
private def forms :=
  entries vecRROpWire (fun op d s => VecPureOp.rr op d s) ++
  entries vecMaskRROpWire (fun op d s => VecPureOp.maskRR op d s .k1 true) ++
  entries vecRRIOpWire (fun op d s => VecPureOp.rri op d s 0) ++
  entries vecRRROpWire (fun op d s => VecPureOp.rrr op d d s) ++
  entries vecRRRIOpWire (fun op d s => VecPureOp.rrri op d d s 0)

private def supported (reg : VecReg) (wide : Bool) : List String :=
  let widths := (entries vecWidthWire id).map Prod.snd
  selected forms fun form => widths.any fun d => widths.any fun s =>
    ((d == .w512 || s == .w512) == wide) && (form ⟨reg, d⟩ ⟨reg, s⟩).valid

def api : List String :=
  let evex := selected vectors (·.feature == .Evex)
  let loads := vecLoadOpWire.schema.cases.map (·.name)
  let narrow := supported .v0 false
  let wide := supported .v0 true
  [safeEnums%, lookup, predicate "float_move" (selected vectors (·.floatMove)),
   predicate "float_alu" (selected vectors (·.floatAlu)),
   predicate "vex_crypto" (selected vectors (fun s => s.feature == .Aes || s.feature == .Pclmulqdq)),
   predicate "reads_vec_dst" (selected vectors (fun s => s.kind != .Internal && s.access == .ReadWrite)),
   predicate "evex_move" (evex.filter loads.contains),
   predicate "evex_only" evex,
   predicate "requires_zmm" (wide.filter (!narrow.contains ·)),
   predicate "evex_vl_op" (supported .v16 false),
   predicate "evex_bw_op" (selected vectors (·.bw)),
   predicate "supports_zmm" wide]

end Safe
end ExportX86

set_option maxHeartbeats 4000000 in
private def nativeEncoder : String := x86Blood%

def exportBlood : String :=
  let header := String.intercalate "\n" [
    "// GENERATED FROM lean/MallowCert/{Mach,Object,ExportBlood}.lean — DO NOT EDIT BY HAND",
    "namespace mallow.isa", "",
    s!"pub const MACH_WIRE_MAGIC: u32 = {machWireMagic}",
    s!"pub const MACH_WIRE_VERSION: u16 = {machWireVersion}",
    s!"pub const MACH_SCHEMA_FINGERPRINT: u64 = {machSchemaFingerprint}",
    s!"pub const CERT_WIRE_MAGIC: u32 = {certWireMagic}",
    s!"pub const POLICY_WIRE_MAGIC: u32 = {policyWireMagic}",
    s!"pub const CERT_WIRE_VERSION: u16 = {certWireVersion}",
    s!"pub const CERT_SCHEMA_FINGERPRINT: u64 = {certSchemaFingerprint}",
    s!"pub const MACH_INSN_COUNT: u64 = {Mach.machInsnWire.ctors.length}"]
  let tags := Mach.machInsnWire.schema.cases.map fun c =>
    s!"pub const {tagName c}: u16 = {c.tag}"
  let api := "pub fn encode_mach_stream(insns: [MachInsn]) -> Vec<u8> {
    let out: Vec<u8> = []
    out.push_u32_le(MACH_WIRE_MAGIC)
    out.push_u16_le(MACH_WIRE_VERSION)
    out.push_u64_le(MACH_SCHEMA_FINGERPRINT)
    out.push_u32_le(insns.len().to_u32())
    for insn in insns { encode_mach_insn(mut out, insn) }
    out
}
"
  String.intercalate "\n\n" ([header, String.intercalate "\n" tags] ++
    machSchema.map declaration ++ machSchema.map encoder ++ vecAPIs ++ ExportX86.Safe.api ++ [nativeEncoder, api])

end MallowCert
