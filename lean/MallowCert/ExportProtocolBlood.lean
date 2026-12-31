import MallowCert.Protocol

/-! Blood tables and MWPR1 constants, evaluated from the definitions in Protocol.lean.
    No role, state, permission or transition is written down here. -/
namespace MallowCert.ExportProtocol
open Protocol

private def snake (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    if c.isUpper && !out.isEmpty then out := out.push '_'
    out := out.push c.toLower
  return out

private def upper (s : String) : String := (snake s).toUpper
private def quoted (s : String) : String := "\"" ++ s ++ "\""
private def list (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

private def accessName : Access → String
  | .none => "None" | .read => "Read" | .readWrite => "ReadWrite"

private def constant (name ty : String) (value : Nat) : String := s!"pub const {name}: {ty} = {value}"

/-- `Protocol.access`, so the exported matrix is the one the theorems speak about. -/
private def table (P : Protocol) : String :=
  let rows := (List.range P.states.length).map fun st =>
    "            " ++ list ((List.range P.roles.length).map fun r => "." ++ accessName (P.access st r))
  let trans := P.trans.map fun t => "            ProtocolStep { name: " ++ quoted t.name ++
    s!", actor: {t.actor}, from_state: {t.fromSt}, to_state: {t.toSt} }"
  "\n".intercalate [
    s!"pub fn {snake P.name}_table() -> ProtocolTable \{",
    "    ProtocolTable {",
    s!"        name: {quoted P.name}",
    s!"        roles: {list (P.roles.map quoted)}",
    s!"        states: {list (P.states.map quoted)}",
    "        access: [", ",\n".intercalate rows, "        ]",
    "        transitions: [", ",\n".intercalate trans, "        ]",
    s!"        terminal: {list (P.terminal.map toString)}",
    "    }", "}"]

/-- Positions in the table, so Blood never spells an index. -/
private def positions (P : Protocol) (id : Nat) : String :=
  let index (kind : String) (names : List String) := names.zipIdx.map fun (name, i) =>
    constant s!"{upper P.name}_{kind}_{upper name}" "u64" i
  "\n".intercalate (constant s!"{upper P.name}_PROTOCOL_ID" "u64" id ::
    index "ROLE" P.roles ++ index "STATE" P.states)

private def types : List String := [
  "/// What a role may do to a region.
@derive(Copy, Eq, Show)
pub enum RoleAccess { " ++ ", ".intercalate ([.none, .read, .readWrite].map accessName) ++ " }",
  "/// The byte that stands for an access in MWPR1.
pub fn RoleAccess.code(a: RoleAccess) -> u8 {
    match a {\n" ++ "\n".intercalate ([Access.none, .read, .readWrite].map fun a =>
      s!"        .{accessName a} => {a.code}") ++ "\n    }\n}",
  "@derive(Eq)
pub struct ProtocolStep {
    pub name: str
    pub actor: u64
    pub from_state: u64
    pub to_state: u64
}",
  "/// `access` is indexed by state, then role. State zero is the initial state.
@derive(Eq)
pub struct ProtocolTable {
    pub name: str
    pub roles: Vec<str>
    pub states: Vec<str>
    pub access: Vec<Vec<RoleAccess>>
    pub transitions: Vec<ProtocolStep>
    pub terminal: Vec<u64>
}"]

private def text : String :=
  let header := "\n".intercalate [
    "// GENERATED FROM lean/MallowCert/Protocol.lean — DO NOT EDIT BY HAND",
    "namespace mallow.verify", "",
    constant "PROTOCOL_WIRE_MAGIC" "u32" protocolWireMagic.toNat,
    constant "PROTOCOL_WIRE_VERSION" "u16" protocolWireVersion.toNat,
    constant "PROTOCOL_SCHEMA_FINGERPRINT" "u64" protocolSchemaFingerprint.toNat,
    constant "PROTOCOL_WIRE_STEP" "u8" stepTag.toNat,
    constant "PROTOCOL_WIRE_READ" "u8" readTag.toNat,
    constant "PROTOCOL_WIRE_WRITE" "u8" writeTag.toNat]
  "\n\n".intercalate ([header] ++ types ++
    builtins.zipIdx.flatMap (fun (P, i) => [positions P i, table P]) ++
    ["/// Every certificate starts with these tables, in this order.
pub fn builtin_protocol_tables() -> Vec<ProtocolTable> {
    " ++ list (builtins.map fun P => snake P.name ++ "_table()") ++ "\n}"]) ++ "\n"

end MallowCert.ExportProtocol

def MallowCert.exportProtocolBlood : String := MallowCert.ExportProtocol.text
