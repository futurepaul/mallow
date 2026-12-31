import MallowCert.Wire

namespace MallowCert

/-- Optional export attributes, independently supplied by the policy author.
    Bit positions 0..15 are Reg.toNat. Bit 16 denotes memory contents, bit
    17 the caller stack, 32..63 vector inputs. Some 0 still requires CT. -/
structure X86Attributes where
  name : String
  mask : Option Nat := none
  regions : List RegionSpec := []

structure X86Policy where
  base : ModulePolicy
  attributes : List X86Attributes := []

def X86Policy.regions (p : X86Policy) (name : String) : List RegionSpec :=
  ((p.attributes.find? (·.name == name)).map (·.regions)).getD []

namespace X86Policy
open WireReader

/-- Extension v2 uses an otherwise invalid export count before the unchanged
    MWP1 payload (including any v1 budgets). Truncation fails closed. A
    volatile bit belongs to the export's pointer/slice region ID, independent
    of its write permission and GP vs caller-stack placement. -/
private def extension : WireDecode (List X86Attributes) := do
  guard ((← u32) == policyWireMagic && (← u64) == certSchemaFingerprint)
  guard ((← u32) == 0xfffffffe)
  let n := (← u32).toNat
  guard (0 < n && n ≤ 4096)
  let mut xs := []
  for _ in [:n] do
    let len := (← u32).toNat
    let r ← get
    guard (0 < len && len ≤ 4096 && len ≤ r.remaining)
    let some name := String.fromUTF8? (r.bytes.extract r.pos (r.pos + len)) | failure
    set { r with pos := r.pos + len }
    let mask ← if ← WireField.read (α := Bool) then do
      let bits := (← u64).toNat
      guard (bits &&& 0xfffc0000 == 0)
      pure (some bits)
    else pure none
    let count := (← u32).toNat
    guard (count ≤ 262)
    let mut regions := []
    for _ in [:count] do
      regions := (⟨(← u32).toNat, ← WireField.read⟩ : RegionSpec) :: regions
    guard (regions.map RegionSpec.rid).Nodup
    xs := ⟨name,mask,regions⟩ :: xs
  guard (xs.map X86Attributes.name).Nodup
  return xs

def valid (p : PublicPolicy) (row : X86Attributes) : Bool :=
  p.exports.any fun x =>
    let caps := Reg.all.map x.cap ++ x.callerArgs.map (·.slot.cap)
    x.name == row.name && row.regions.all fun spec =>
      caps.any fun
        | .ptrRegion rid _ _ [] | .sliceRegion rid .. => rid == spec.rid
        | _ => false

def decodeExtension (bytes : ByteArray) : Option X86Policy := do
  guard (bytes.size ≤ 128 * 1024 * 1024)
  let (rows,r) ← extension.run ⟨bytes,0⟩
  let base ← decodeModulePolicy (bytes.extract 0 12 ++ bytes.extract r.pos bytes.size)
  guard (rows.all (valid base.toPublicPolicy))
  return ⟨base,rows⟩

end X86Policy

def decodeX86Policy (bytes : ByteArray) : Option X86Policy :=
  match decodeModulePolicy bytes with
  | some base => some ⟨base,[]⟩
  | none => X86Policy.decodeExtension bytes

theorem decodeX86Policy_legacy {bytes p} (h : decodeModulePolicy bytes = some p) :
    decodeX86Policy bytes = some ⟨p,[]⟩ := by simp [decodeX86Policy,h]

end MallowCert
