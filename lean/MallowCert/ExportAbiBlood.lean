import Lean
import MallowCert.Core.Abi
import MallowCert.Module
import MallowCert.X86.Cold
import MallowCert.Arm64.Cold

/-! Lowers the executable definitions of Core/Abi.lean to Blood by inspecting elaborated
    terms. Unsupported constructs are build errors. No register count, slot size or
    placement rule is written down here. `lang_align_up` comes from lang_gen.blood, which
    is generated from the same Lean definition. -/
namespace MallowCert.ExportAbi
open Lean Meta Core

private def snake (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    if c.isUpper && !out.isEmpty then out := out.push '_'
    out := out.push c.toLower
  return out

private def enums := [``AbiKind, ``AbiScalarKind, ``AbiParamShape, ``AbiArgLoc]
private def structs := [``AbiParamLoc, ``AbiConfig, ``AbiCursor]

/-- The API used by a code generator. The rest is private to the generated file. -/
private def exported := [``abiConfig, ``scalarBytes, ``scalarIsFloat, ``placeParams, ``frameBytes]

private def scalarFns := [``abiConfig, ``scalarBytes, ``scalarIsFloat, ``slotAlign, ``inRegister,
  ``stackOffset, ``placeWord, ``advanceWord, ``placeParam, ``advanceParam, ``startCursor]
/-- Structural recursions over the parameter list, lowered to loops. -/
private def loops := [``placeFrom, ``endFrom]
private def entries := [``placeParams, ``frameBytes]
private def functions := scalarFns ++ loops ++ entries

private def fnName (n : Name) : String :=
  let s := snake n.getString!
  if s.startsWith "abi_" then s else "abi_" ++ s

private partial def typeName (ty : Expr) : MetaM String := do
  if ty == mkConst ``Nat then return "u64"
  if ty == mkConst ``Bool then return "bool"
  if ty.isAppOfArity ``Option 1 then return s!"Option<{← typeName ty.appArg!}>"
  if ty.isAppOfArity ``List 1 then return s!"Vec<{← typeName ty.appArg!}>"
  if let some n := ty.constName? then
    if enums.contains n || structs.contains n then return n.getString!
  throwError "Unsupported ABI type {ty}"

private def constructors (n : Name) : MetaM (List Name) := do
  let .inductInfo info ← getConstInfo n | throwError "Expected an enum: {n}"
  return info.ctors

private def variant (n : Name) := n.getString!.capitalize

private def localName (x : Expr) : MetaM String := return snake (← x.fvarId!.getUserName).getString!

private def isRecord (n : Name) : MetaM Bool := do
  forallTelescope (← getConstInfo n).type fun xs _ => return xs.size > 1

private def enumDecl (n : Name) : MetaM String := do
  let cases ← (← constructors n).mapM fun ctor => do
    forallTelescope (← getConstInfo ctor).type fun xs _ => do
      let fields ← xs.toList.mapM fun x => return s!"{← localName x}: {← typeName (← inferType x)}"
      let types ← xs.toList.mapM fun x => do typeName (← inferType x)
      return "    " ++ variant ctor ++
        (if xs.isEmpty then "" else if xs.size == 1 then s!"({", ".intercalate types})"
         else " { " ++ ", ".intercalate fields ++ " }")
  return s!"@derive(Copy, Eq, Show)\npub enum {n.getString!} \{\n" ++ "\n".intercalate cases ++ "\n}"

private def structDecl (n : Name) : MetaM String := do
  let .inductInfo info ← getConstInfo n | throwError "Expected a structure: {n}"
  let fields ← forallTelescope (← getConstInfo info.ctors.head!).type fun xs _ =>
    xs.toList.mapM fun x => return s!"    pub {← localName x}: {← typeName (← inferType x)}"
  let vis := if n == ``AbiCursor then "priv" else "pub"
  let fields := if vis == "priv" then fields.map (·.replace "    pub " "    ") else fields
  -- A location pair is too large to copy implicitly.
  let copy := if n == ``AbiParamLoc then "" else "Copy, "
  return s!"@derive({copy}Eq, Show)\n{vis} struct {n.getString!} \{\n" ++ "\n".intercalate fields ++ "\n}"

private def infixOps : List (Name × String) := [
  (``LT.lt, "<"), (``Bool.and, "&&"), (``Bool.or, "||"), (``HAdd.hAdd, "+")]

mutual
private partial def renderMatch (e : Expr) (pos : Nat) (pad : String) : MetaM String := do
  let args := e.getAppArgs
  let ty ← inferType args[pos]!
  unless enums.contains ty.constName! do throwError "Expected a match on one enum {e}"
  let mut arms : List (List String × String) := []
  for ctor in ← constructors ty.constName! do
    let (pat, rhs) ← forallTelescope (← getConstInfo ctor).type fun xs _ => do
      let applied := mkAppN e.getAppFn (args.set! pos (mkAppN (mkConst ctor) xs))
      let .reduced rhs ← reduceMatcher? applied | throwError "Cannot reduce {applied}"
      unless xs.size ≤ 1 do throwError "Unsupported pattern {ctor}"
      let binders ← xs.toList.mapM localName
      let pat := "." ++ variant ctor ++ (if xs.isEmpty then "" else s!"({", ".intercalate binders})")
      return (pat, ← render rhs.headBeta (pad ++ "    "))
    -- Constructors that share a body become one arm.
    arms := match arms with
      | (pats, body) :: rest => if body == rhs then (pats ++ [pat], body) :: rest else ([pat], rhs) :: arms
      | [] => [([pat], rhs)]
  let lines := arms.reverse.map fun (pats, body) => s!"{pad}    {" | ".intercalate pats} => {body}"
  return s!"match {← render args[pos]! pad} \{\n" ++ "\n".intercalate lines ++ s!"\n{pad}}"

private partial def render (term : Expr) (pad : String) : MetaM String := do
  let e := term.consumeMData
  if e.isFVar then return ← localName e
  if let .lit (.natVal k) := e then return toString k
  if let .proj s i x := e then
    return s!"{← render x pad}.{snake (getStructureFields (← getEnv) s)[i]!.getString!}"
  let some n := e.getAppFn.constName? | throwError "Unsupported ABI term {e}"
  let args := e.getAppArgs
  let last := args.size - 1
  let arg := fun i => render args[i]! pad
  if n == ``Bool.true then return "true"
  if n == ``Bool.false then return "false"
  if n == ``Option.none then return ".None"
  if n == ``Option.some then return s!".Some({← arg last})"
  if n == ``OfNat.ofNat then
    unless args[0]! == mkConst ``Nat do throwError "Expected a Nat numeral {e}"
    let some k := args[1]!.rawNatLit? | throwError "Expected a numeral {e}"
    return toString k
  if n == ``Bool.not then return "!" ++ (← arg last)
  if n == ``Decidable.decide then return ← arg 0
  if n == ``Eq && args[last]! == mkConst ``Bool.true then return ← arg 1
  if n == ``ite then
    let inner := pad ++ "    "
    let cond ← arg 1
    let yes ← render args[3]! inner
    let no ← render args[4]! inner
    if !yes.contains '\n' && !no.contains '\n' && yes.length + no.length < 56 then
      return s!"if {cond} \{ {yes} } else \{ {no} }"
    return s!"if {cond} \{\n{inner}{yes}\n{pad}} else \{\n{inner}{no}\n{pad}}"
  if let some info ← getMatcherInfo? n then
    unless info.numDiscrs == 1 do throwError "Expected a single match {e}"
    return ← renderMatch e info.getFirstDiscrPos pad
  if let some op := infixOps.lookup n then
    if n == ``LT.lt || n == ``HAdd.hAdd then
      unless (← inferType args[last]!) == mkConst ``Nat do throwError "Unsupported arithmetic {e}"
    -- Blood's checked operators trap where Nat would grow past u64.
    return s!"({← arg (last - 1)} {op} {← arg last})"
  if n == ``Max.max then
    unless (← inferType e) == mkConst ``Nat do throwError "Unsupported arithmetic {e}"
    return s!"std.num.max({← arg (last - 1)}, {← arg last})"
  if n == ``Lang.alignUp then return s!"lang_align_up({← arg 0}, {← arg 1})"
  if let some info ← getProjectionFnInfo? n then
    if structs.contains n.getPrefix && !info.fromClass then
      return s!"{← arg last}.{snake n.getString!}"
  if let .ctorInfo info ← getConstInfo n then
    if structs.contains info.induct then
      let inner := pad ++ "    "
      let names := (getStructureFields (← getEnv) info.induct).toList
      let fields ← names.zip args.toList |>.mapM fun (f, x) =>
        return s!"{inner}{snake f.getString!}: {← render x inner}"
      return s!"{info.induct.getString!} \{\n" ++ "\n".intercalate fields ++ s!"\n{pad}}"
    if enums.contains info.induct then
      if args.isEmpty then return "." ++ variant n
      let shown ← args.toList.mapM (render · pad)
      if !(← isRecord n) then return s!".{variant n}({", ".intercalate shown})"
      let names ← forallTelescope info.type fun xs _ => xs.toList.mapM localName
      return s!".{variant n} \{ " ++ ", ".intercalate (names.zipWith (fun f x => s!"{f}: {x}") shown) ++ " }"
  if functions.contains n then
    return s!"{fnName n}({", ".intercalate (← args.toList.mapM (render · pad))})"
  throwError "Unsupported ABI primitive {n} in {e}"
end

private def signature (n : Name) (xs : Array Expr) (ret : Expr) : MetaM String := do
  let params ← xs.toList.mapM fun x => return s!"{← localName x}: {← typeName (← inferType x)}"
  let vis := if exported.contains n then "pub" else "priv"
  return s!"{vis} fn {fnName n}({", ".intercalate params}) -> {← typeName ret} \{\n    "

private def functionDecl (n : Name) : MetaM String := do
  let .defnInfo info ← getConstInfo n | throwError "Expected a definition: {n}"
  lambdaTelescope info.value fun xs body => do
    return (← signature n xs (← inferType body)) ++ (← render body "    ") ++ "\n}"

/-- `f cfg c [] = base` and `f cfg c (p :: ps) = step (f cfg (next c p) ps)`, where `step` is
    the identity or conses a value. Read from the equations Lean proved for `f`. -/
private def loopDecl (n : Name) : MetaM String := do
  let some #[nil, cons] ← getEqnsFor? n | throwError "Expected two equations for {n}"
  let (header, base) ← forallTelescope (← getConstInfo nil).type fun _ eq => do
    let some (_, lhs, rhs) := eq.eq? | throwError "Expected an equation"
    let args := lhs.getAppArgs
    unless args.size == 3 && args[2]!.isAppOf ``List.nil do throwError "Expected the empty list {lhs}"
    withLocalDeclD `params (← inferType args[2]!) fun ps => do
      let header ← signature n #[args[0]!, args[1]!, ps] (← inferType rhs)
      return (header, ← if rhs.isAppOf ``List.nil then pure "out" else render rhs "")
  forallTelescope (← getConstInfo cons).type fun _ eq => do
    let some (_, lhs, rhs) := eq.eq? | throwError "Expected an equation"
    let state := lhs.getAppArgs[1]!
    let some (_, p, ps) := lhs.getAppArgs[2]!.app3? ``List.cons | throwError "Expected a list {lhs}"
    let (pushed, next) := match rhs.app3? ``List.cons with
      | some (_, x, rest) => (some x, rest)
      | none => (none, rhs)
    unless pushed.isSome == (base == "out") do throwError "Mismatched accumulator in {n}"
    let args := next.getAppArgs
    unless next.isAppOf n && args[0]! == lhs.getAppArgs[0]! && args[2]! == ps do
      throwError "Expected a tail call {next}"
    let start ← localName state
    let returned := if base == start then "at" else base
    let out ← if pushed.isNone then pure "" else do
      pure s!"let out: {← typeName (← inferType rhs)} = []\n    "
    withLocalDeclD `at (← inferType state) fun cur => do
      let show_ := fun e : Expr => render (e.replaceFVar state cur) "        "
      let push ← match pushed with
        | some x => pure s!"        out.push({← show_ x})\n"
        | none => pure ""
      return s!"{header}{out}let at = {start}\n    for {← localName p} in params \{\n{push}" ++
        s!"        at = {← show_ args[1]!}\n    }\n    {returned}\n}"

private def mask (indices : List Nat) : Nat :=
  indices.foldl (fun bits i => bits ||| (1 <<< i)) 0

private def generate : MetaM String := do
  let mut sections := ["// GENERATED FROM lean/MallowCert/Core/Abi.lean — DO NOT EDIT BY HAND\nnamespace mallow.ir",
    s!"pub const ABI_SCHEMA_FINGERPRINT: u64 = {abiSchemaFingerprint}",
    "// Extra volatile homes that survive a private cold call, before argument setup.\n" ++
    s!"pub const X86_COLD_GP: u64 = {mask (coldSavedGpr.map Reg.toNat)}\n" ++
    s!"pub const X86_COLD_FP: u64 = {mask (List.range' 1 X86.Cold.count)}\n" ++
    s!"pub const ARM64_COLD_GP: u64 = {mask (Arm64.coldX.map (·.code.toNat))}\n" ++
    s!"pub const ARM64_COLD_FP: u64 = {mask Arm64.Cold.lanes}"]
  for n in enums do sections := sections ++ [← enumDecl n]
  for n in structs do sections := sections ++ [← structDecl n]
  sections := sections ++ (← scalarFns.mapM functionDecl) ++ (← loops.mapM loopDecl) ++
    (← entries.mapM functionDecl)
  return "\n\n".intercalate sections ++ "\n"

elab "abiBlood%" : term => return mkStrLit (← generate)

end MallowCert.ExportAbi

def MallowCert.exportAbiBlood : String := abiBlood%
