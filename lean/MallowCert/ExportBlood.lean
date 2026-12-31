import MallowCert.Wire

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
  String.intercalate "\n" ([
    "pub fn " ++ parser ++ "(mnemonic: str) -> Option<" ++ ty ++ "> {",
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
   vecAPI "sse_op" Mach.sseOpWire.schema,
   vecAPI "vec_rri_op" Mach.vecRRIOpWire.schema,
   vecAPI "vec_rrri_op" Mach.vecRRRIOpWire.schema,
   vecAPI "vec_load_op" Mach.vecLoadOpWire.schema,
   vecAPI "vec_store_op" Mach.vecStoreOpWire.schema,
   vecAPI "vec_rr_op" Mach.vecRROpWire.schema,
   vecAPI "vec_rrr_op" Mach.vecRRROpWire.schema,
   String.intercalate "\n" (["pub fn MachVecRRROp.compact_vex(op: MachVecRRROp) -> bool {",
     "    match op {"] ++ compact ++ ["        _ => false", "    }", "}"]),
   vecAPI "vec_mem_alu_op" Mach.vecMemAluOpWire.schema,
   String.intercalate "\n" ([
     "pub fn MachVecMemAluOp.rrr(op: MachVecMemAluOp) -> MachVecRRROp {",
     "    match op {"] ++ regs ++ ["    }", "}"])]

def exportBlood : String :=
  let header := String.intercalate "\n" [
    "// GENERATED FROM lean/MallowCert/Mach.lean — DO NOT EDIT BY HAND",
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
    machSchema.map declaration ++ machSchema.map encoder ++ vecAPIs ++ [api])

end MallowCert
