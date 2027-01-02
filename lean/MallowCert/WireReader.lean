import MallowCert.PolicyWire

/- Primitive MWM1 readers. No dependency on Lean's elaborator or the text parser. -/
namespace MallowCert

structure WireReader where
  bytes : ByteArray
  pos : Nat := 0

abbrev WireDecode := StateT WireReader Option

def WireReader.remaining (r : WireReader) : Nat := r.bytes.size - r.pos

def WireReader.byte : WireDecode UInt8 := fun r =>
  if h : r.pos < r.bytes.size then
    some (r.bytes[r.pos], { r with pos := r.pos + 1 })
  else none

-- Check once per scalar. Per-byte StateT updates dominate large certificates.
@[inline] private def load16 (b : ByteArray) (p : Nat) (h : p + 2 ≤ b.size) : UInt16 :=
  b[p].toUInt16 ||| (b[p+1].toUInt16 <<< 8)

@[inline] private def load32 (b : ByteArray) (p : Nat) (h : p + 4 ≤ b.size) : UInt32 :=
  (load16 b p (by omega)).toUInt32 ||| ((load16 b (p+2) h).toUInt32 <<< 16)

def WireReader.u16 : WireDecode UInt16 := fun r =>
  if h : r.pos + 2 ≤ r.bytes.size then some (load16 r.bytes r.pos h, {r with pos := r.pos + 2})
  else none

def WireReader.u32 : WireDecode UInt32 := fun r =>
  if h : r.pos + 4 ≤ r.bytes.size then some (load32 r.bytes r.pos h, {r with pos := r.pos + 4})
  else none

def WireReader.u64 : WireDecode UInt64 := fun r =>
  if h : r.pos + 8 ≤ r.bytes.size then
    let lo := load32 r.bytes r.pos (by omega)
    let hi := load32 r.bytes (r.pos+4) h
    some (lo.toUInt64 ||| (hi.toUInt64 <<< 32), {r with pos := r.pos + 8})
  else none

/-- The same typed field supplies the decoder and the schema used by Blood. -/
class WireField (α : Type) where
  name : String
  read : WireDecode α

instance : WireField UInt8 := ⟨"u8", WireReader.byte⟩
instance : WireField UInt32 := ⟨"u32", WireReader.u32⟩
instance : WireField Int64 := ⟨"i64", do return (← WireReader.u64).toInt64⟩
instance : WireField Bool := ⟨"bool", do
  match ← WireReader.byte with
  | PolicyWire.flagOff => return false
  | PolicyWire.flagOn => return true
  | _ => failure⟩

instance [f : WireField α] : WireField (Option α) :=
  ⟨"Option<" ++ f.name ++ ">", do
    if ← WireField.read (α := Bool) then return some (← f.read)
    else return none⟩

/-- All elements occupy at least one byte. Bound nested lists independently
    of the top-level instruction count, before allocating any storage. -/
instance [f : WireField α] : WireField (Array α) :=
  ⟨"Vec<" ++ f.name ++ ">", do
    let n := (← WireReader.u32).toNat
    guard (n ≤ 4096 && n ≤ (← get).remaining)
    let mut xs := #[]
    for _ in [:n] do xs := xs.push (← f.read)
    return xs⟩

structure WireCase where
  tag : UInt16
  name : String
  fields : List (String × String) := []

inductive WireKind where
  | record | byte | word
  deriving BEq

structure WireSchema where
  name : String
  kind : WireKind
  cases : List WireCase

structure WireCtor (α : Type) where
  spec : WireCase
  read : WireDecode α

def WireCtor.field [f : WireField α] (c : WireCtor (α → β)) (name : String) : WireCtor β :=
  ⟨{ c.spec with fields := c.spec.fields ++ [(name, f.name)] }, c.read <*> f.read⟩

structure WireType (α : Type) where
  name : String
  kind : WireKind
  ctors : List (WireCtor α)
  tagOf : α → UInt16

def WireType.schema (t : WireType α) : WireSchema :=
  ⟨t.name, t.kind, t.ctors.map (·.spec)⟩

@[instance_reducible] def WireType.asField (t : WireType α) : WireField α :=
  ⟨"Mach" ++ t.name, do
    let tag ← match t.kind with
      | .record => pure 0
      | .byte => do pure (← WireReader.byte).toUInt16
      | .word => WireReader.u16
    let some c := t.ctors.find? (·.spec.tag == tag) | failure
    c.read⟩

/- A row names the actual Lean constructor and its fields in wire order.
    Applying the constructor infers every field type. The reverse match makes
    a missing row a compile error, including for existing Machine enums. -/
open Lean in
macro "wireType% " ty:ident kind:ident "[" rows:(num ":" ident "(" ident,* ")"),* "]" : term => do
  let mut ctors := #[]
  let mut alts := #[]
  for row in rows.getElems do
    let tag : TSyntax `num := ⟨row.raw[0]⟩
    let name := row.raw[2].getId
    let ctor := mkIdent (ty.getId ++ name)
    let mut c ← `(WireCtor.mk ⟨$tag, $(quote name.toString), []⟩ (pure $ctor))
    let mut args := #[]
    for field in row.raw[4].getSepArgs do
      c ← `(WireCtor.field $c $(quote field.getId.toString))
      args := args.push (← `(_))
    let pat ← `($ctor $args*)
    ctors := ctors.push c
    let `(fun $as:matchAlt*) ← `(fun | $pat => $tag) | Macro.throwUnsupported
    alts := alts ++ as
  let name := (ty.getId.toString.splitOn ".").getLast!
  let name := if name == "MachInsn" then "Insn" else name
  let k := mkIdent (`MallowCert.WireKind ++ kind.getId)
  `(WireType.mk $(quote name) $k [$ctors,*] (fun x : $ty => match x with $alts:matchAlt*))

end MallowCert
