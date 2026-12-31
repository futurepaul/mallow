import Lean
import MallowCert.Lang

/-! A small, closed translator for Lang's executable definitions. We inspect
    elaborated terms, including the types of arithmetic operators. Unsupported
    constructs are build errors. No promotion tables or folding cases live here. -/
namespace MallowCert.ExportLang
open Lean Meta Lang

private def snake (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    if c.isUpper && !out.isEmpty then out := out.push '_'
    out := out.push c.toLower
  return out

private def functions := [
  ``storageBits, ``isNarrowStorage, ``isFloat, ``isInt, ``signedness, ``isSignedInt,
  ``computeWidth, ``ComputeWidth.bits, ``computeBits, ``narrowsCopy, ``canonicalComputeTy, ``floatBinaryAllowed, ``floatCastEndpoint,
  ``floatCastAllowed, ``scalarMask, ``literalFits, ``signExtendWord, ``truthWord, ``canonicalWord,
  ``evalCast, ``maskShiftCount, ``needsShiftClamp, ``validWidth, ``resolveOp, ``quotientOrRem, ``shiftWord,
  ``lessWord, ``evalConstBinOp, ``promoteArith, ``promoteBitwise, ``bitwise, ``arithmetic,
  ``promoteBinary, ``compoundUsesDest, ``comparisonNeedsCast,
  ``primSize, ``primAlign, ``handleSize, ``handleAlign, ``alignUp, ``arraySize, ``fieldAlign,
  ``nextFieldOffset, ``fieldEnd, ``finishLayoutAlign, ``finishLayoutSize]

private def promotion (n : Name) : Bool :=
  [``promoteArith, ``promoteBitwise, ``promoteBinary].contains n

private def fnName (n : Name) : String :=
  if n == ``evalConstBinOp then "lang_fold_integer"
  else if n == ``evalCast then "lang_eval_const_cast"
  else "lang_" ++ (snake n.getString!).replace "_allowed" ""

private def enums := [``ScalarTy, ``TargetKind, ``ScalarBinOp, ``ConstBinOp, ``PromoteDecision,
  ``ComputeWidth, ``Signedness, ``LayoutPrim, ``HandleShape]

private def typeName (ty : Expr) : MetaM String := do
  if ty == mkConst ``UInt64 || ty == mkConst ``Nat then return "u64"
  if ty == mkConst ``Int64 then return "i64"
  if ty == mkConst ``Bool then return "bool"
  if ty.isAppOf ``Option && ty.appArg! == mkConst ``UInt64 then return "Option<u64>"
  if ty == mkConst ``ScalarTy then return "LangScalarTy"
  if ty == mkConst ``TargetKind then return "LangTarget"
  if ty == mkConst ``ScalarBinOp then return "LangBinOp"
  if ty == mkConst ``ConstBinOp then return "LangConstBinOp"
  if ty == mkConst ``PromoteDecision then return "LangPromote"
  if ty == mkConst ``ComputeWidth then return "ComputeWidth"
  if ty == mkConst ``Signedness then return "Signedness"
  if ty == mkConst ``LayoutPrim then return "LangLayoutPrim"
  if ty == mkConst ``HandleShape then return "LangHandleShape"
  throwError "Unsupported scalar type {ty}"

private def constructors (n : Name) : MetaM (List Name) := do
  let .inductInfo info ← getConstInfo n | throwError "Expected an enum: {n}"
  return info.ctors

private def variant (n : Name) := n.getString!.capitalize

private def enumDecl (n : Name) (name : String) : MetaM String := do
  let cases ← (← constructors n).mapM fun ctor => do
    forallTelescope (← getConstInfo ctor).type fun xs _ => do
      let fields ← xs.toList.mapM fun x => do typeName (← inferType x)
      return "    " ++ variant ctor ++
        (if fields.isEmpty then "" else "(" ++ String.intercalate ", " fields ++ ")")
  return "@derive(Copy, Eq, Show)\npub enum " ++ name ++ " {\n" ++
    String.intercalate "\n" cases ++ "\n}"

/-- The only mappings to the surface language are by constructor name.
    A missing or renamed syntax variant then fails Blood's exhaustiveness check.
    `more` holds arms for surface variants that share a Lean constructor. -/
private def bridge (n : Name) (fn src dst : String) (optional := false)
    (more : List String := []) : MetaM String := do
  let mut cases := (← constructors n).map fun ctor =>
    let v := "." ++ variant ctor
    "        " ++ v ++ " => " ++ (if optional then ".Some(" ++ v ++ ")" else v)
  cases := cases ++ more.map ("        " ++ ·)
  if optional then cases := cases ++ ["        _ => .None"]
  return "pub fn " ++ fn ++ "(x: " ++ src ++ ") -> " ++ dst ++ " {\n    match x {\n" ++
    String.intercalate "\n" cases ++ "\n    }\n}"

private def infixOps : List (Name × String) := [
  (``BEq.beq, "=="), (``bne, "!="), (``LT.lt, "<"), (``LE.le, "<="),
  (``GT.gt, ">"), (``GE.ge, ">="), (``Bool.and, "&&"), (``Bool.or, "||"),
  (``HAnd.hAnd, "&"), (``HOr.hOr, "|"), (``HXor.hXor, "^"),
  (``HShiftLeft.hShiftLeft, "<<"), (``HShiftRight.hShiftRight, ">>"),
  (``HDiv.hDiv, "/"), (``HMod.hMod, "%")]

private def localName (x : Expr) : MetaM String := do
  return snake (← x.fvarId!.getUserName).getString!

private partial def render (term : Expr) (pad : String) : MetaM String := do
  let e := term.consumeMData
  if e.isFVar then return ← localName e
  if let .letE n t val body _ := e then
    return ← withLocalDeclD n t fun x => do
      return "let " ++ (← localName x) ++ ": " ++ (← typeName t) ++ " = " ++
        (← render val pad) ++ "\n" ++ pad ++ (← render (body.instantiate1 x) pad)
  let some n := e.getAppFn.constName? | throwError "Unsupported Lang term {e}"
  let args := e.getAppArgs
  let last := args.size - 1
  let arg := fun i => render args[i]! pad
  if n == ``Bool.true then return "true"
  if n == ``Bool.false then return "false"
  if n == ``Option.none then return ".None"
  if n == ``Option.some then return ".Some(" ++ (← arg last) ++ ")"
  if n == ``OfNat.ofNat then
    let some k := args[1]!.rawNatLit? | throwError "Expected a numeral {e}"
    return toString k ++ (← typeName args[0]!)
  if n == ``Int64.minValue then return "std.i64.MIN"
  if n == ``Nat.toUInt64 then return ← arg last
  if n == ``UInt64.toInt64 then return (← arg last) ++ ".to_i64()"
  if n == ``Int64.toUInt64 then return (← arg last) ++ ".to_u64()"
  if n == ``Bool.not then return "!" ++ (← arg last)
  if n == ``Neg.neg then return "-" ++ (← arg last)
  if n == ``Decidable.decide then return ← arg 0
  if n == ``Eq && args[last]! == mkConst ``Bool.true then return ← arg 1
  if n == ``ite then
    let inner := pad ++ "    "
    let yes ← render args[3]! inner
    if args[4]!.isAppOf ``ite then
      return "if " ++ (← arg 1) ++ " {\n" ++ inner ++ yes ++ "\n" ++ pad ++ "} else " ++ (← arg 4)
    let no ← render args[4]! inner
    if !yes.contains '\n' && !no.contains '\n' && yes.length + no.length < 48 then
      return "if " ++ (← arg 1) ++ " { " ++ yes ++ " } else { " ++ no ++ " }"
    return "if " ++ (← arg 1) ++ " {\n" ++ inner ++ yes ++ "\n" ++ pad ++ "} else {\n" ++
      inner ++ no ++ "\n" ++ pad ++ "}"
  if let some info ← getMatcherInfo? n then
    let pos := info.getFirstDiscrPos
    let ty ← inferType args[pos]!
    unless info.numDiscrs == 1 && enums.contains ty.constName! do
      throwError "Expected a single enum match {e}"
    let mut out := "match " ++ (← arg pos) ++ " {"
    for ctor in ← constructors ty.constName! do
      let applied := mkAppN e.getAppFn (args.set! pos (mkConst ctor))
      let .reduced rhs ← reduceMatcher? applied | throwError "Cannot reduce {applied}"
      out := out ++ "\n" ++ pad ++ "    ." ++ variant ctor ++ " => " ++
        (← render rhs.headBeta (pad ++ "    "))
    return out ++ "\n" ++ pad ++ "}"
  if let some op := infixOps.lookup n then
    let left ← arg (last - 1)
    let flat := (n == ``Bool.and || n == ``Bool.or) && args[last - 1]!.isAppOf n
    let lhs := if flat then ((left.drop 1).dropEnd 1).toString else left
    return "(" ++ lhs ++ " " ++ op ++ " " ++ (← arg last) ++ ")"
  if n == ``Min.min || n == ``Max.max then
    return "std.num." ++ (if n == ``Min.min then "min(" else "max(") ++
      (← arg (last - 1)) ++ ", " ++ (← arg last) ++ ")"
  if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul].contains n then
    let x ← arg (last - 1)
    let y ← arg last
    if n == ``HSub.hSub && (← inferType e) == mkConst ``Nat then
      return "(std.num.max(" ++ x ++ ", " ++ y ++ ") - " ++ y ++ ")"
    -- Nat has no overflow. Blood's checked operators trap instead of wrapping.
    if (← inferType e) == mkConst ``Nat then
      return "(" ++ x ++ (if n == ``HAdd.hAdd then " + " else " * ") ++ y ++ ")"
    unless (← inferType e) == mkConst ``UInt64 do throwError "Unsupported arithmetic {e}"
    let op := if n == ``HAdd.hAdd then "add" else if n == ``HSub.hSub then "sub" else "mul"
    return x ++ ".wrapping_" ++ op ++ "(" ++ y ++ ")"
  if functions.contains n || enums.contains n.getPrefix then
    let name := if promotion n then fnName n ++ "_impl"
                else if functions.contains n then fnName n else "." ++ variant n
    if args.isEmpty then return name
    return name ++ "(" ++ String.intercalate ", " (← args.toList.mapM (render · pad)) ++ ")"
  throwError "Unsupported Lang primitive {n} in {e}"

private def functionDecl (n : Name) : MetaM String := do
  let .defnInfo info ← getConstInfo n | throwError "Expected a definition: {n}"
  lambdaTelescope info.value fun xs body => do
    let params ← xs.toList.mapM fun x => do
      return (← localName x) ++ ": " ++ (← typeName (← inferType x))
    let ret ← typeName (← inferType body)
    let internal := promotion n || [``quotientOrRem, ``shiftWord, ``lessWord,
      ``validWidth, ``floatCastEndpoint].contains n
    let name := fnName n ++ (if promotion n then "_impl" else "")
    let impl := (if internal then "priv fn " else "pub fn ") ++ name ++ "(" ++
      String.intercalate ", " params ++ ") -> " ++ ret ++ " {\n    " ++ (← render body "    ") ++ "\n}"
    if !promotion n then return impl
    let fields ← xs.toList.mapM fun x => do
      return (if (← inferType x) == mkConst ``Bool then "fits." else "") ++ (← localName x)
    let api := params.filter (fun p => !p.endsWith ": bool") ++ ["fits: LangLiteralFits"]
    return impl ++ "\n\npub fn " ++ fnName n ++ "(" ++ String.intercalate ", " api ++ ") -> " ++
      ret ++ " {\n    " ++ name ++ "(" ++ String.intercalate ", " fields ++ ")\n}"

private def generate : MetaM String := do
  let mut sections := ["// GENERATED FROM lean/MallowCert/Lang.lean — DO NOT EDIT BY HAND\nnamespace mallow.ir",
    s!"pub const LANG_SCHEMA_FINGERPRINT: u64 = {langSchemaFingerprint}"]
  for n in enums do sections := sections ++ [← enumDecl n (← typeName (mkConst n))]
  sections := sections ++ ["@derive(Copy)\npub struct LangLiteralFits {\n    pub rhs_fits_l: bool\n    pub lhs_fits_r: bool\n    pub rhs_fits_mask: bool\n}"]
  -- ConstBinOp is a public IR API used by syntax expansion and the PTX emulator.
  sections := sections ++ [← enumDecl ``ConstBinOp "ConstBinOp",
    ← bridge ``ScalarTy "lang_scalar_ty" "mallow.syntax.PrimType" "Option<LangScalarTy>" true,
    ← bridge ``ScalarTy "lang_prim" "LangScalarTy" "mallow.syntax.PrimType",
    -- Shader targets share the PTX model. Their own checkers judge the artifact.
    ← bridge ``TargetKind "lang_target" "mallow.syntax.TargetArch" "LangTarget"
      (more := [".Spirv | .Metal | .Wgsl => .Ptx"]),
    ← bridge ``ScalarBinOp "lang_bin_op" "mallow.syntax.BinOp" "LangBinOp",
    ← bridge ``ConstBinOp "lang_const_op" "ConstBinOp" "LangConstBinOp",
    ← bridge ``ConstBinOp "lang_ir_op" "LangConstBinOp" "ConstBinOp",
    ← bridge ``LayoutPrim "lang_layout_prim" "mallow.syntax.PrimType" "LangLayoutPrim"]
  return String.intercalate "\n\n" (sections ++ (← functions.mapM functionDecl)) ++ "\n"

elab "langBlood%" : term => return mkStrLit (← generate)

end MallowCert.ExportLang

def MallowCert.exportLangBlood : String := langBlood%
