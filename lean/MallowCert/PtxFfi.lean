import MallowCert.PtxCertify
import MallowCert.WireReader

namespace MallowCert.Ptx

/- PTX wire v1. Little endian. Strings are u32 byte length + UTF-8, lists
   start with u32 counts. No NUL terminators, padding or trailing data.
   PTP1: entry, threads:u32, [name, writable:u8, atLeast, maxCount:u64],
         [f32 parameter name]. Buffers have stride 4 and alignment 16.
   PTC1: canonical PTX string. The symbolic proof is reconstructed from
         this witness. The separate object argument is exactly what CUDA
         will receive, and must equal the checked rendering byte for byte. -/

private def readString (limit : Nat) : WireDecode String := do
  let n := (← WireReader.u32).toNat
  let r ← get
  guard (n ≤ limit && n ≤ r.remaining)
  set {r with pos := r.pos + n}
  let some s := String.fromUTF8? (r.bytes.extract r.pos (r.pos+n)) | failure
  return s

private def readIdent : WireDecode String := do
  let s ← readString 1024
  guard (ident s)
  return s

private def readList (item : WireDecode α) : WireDecode (List α) := do
  let n := (← WireReader.u32).toNat
  guard (n ≤ 256 && n ≤ (← get).remaining)
  let mut xs := []
  for _ in [:n] do xs := (← item) :: xs
  return xs.reverse

private def framed (magic : UInt32) (body : WireDecode α) (bytes : ByteArray) : Option α := do
  let (tag,r) ← WireReader.u32.run ⟨bytes,0⟩
  guard (tag == magic)
  let (result,r) ← body.run r
  guard (r.pos == bytes.size)
  return result

def decodePtxPolicy := framed 0x31505450 do
  let entry ← readIdent
  let threads := (← WireReader.u32).toNat
  let buffers ← readList (α := BufferSpec) do
    return ⟨← readIdent,← WireField.read,← readIdent,(← WireReader.u64).toNat⟩
  let names := buffers.map BufferSpec.name
  guard (names.Nodup && buffers.all fun b => names.contains b.atLeast)
  let floats ← readList readIdent
  return PtxPolicy.mk entry threads buffers floats

def decodePtxCert (bytes : ByteArray) : Option PtxModule := do
  decodePtx (← framed 0x31435450 (readString (1024*1024)) bytes)

/-- ABI status codes match mw_cert.c. Owned ByteArray references. -/
@[export mw_lean_check_ptx]
def checkPtx (policy cert ptx : ByteArray) : UInt32 :=
  match decodePtxPolicy policy, decodePtxCert cert with
  | some p, some m =>
    if (renderPtx m).toUTF8 == ptx && certify m p then 0 else 1
  | _,_ => 2

theorem checkPtx_sound {policy cert ptx} (ok : checkPtx policy cert ptx = 0) :
    ∃ p m, decodePtxPolicy policy = some p ∧ decodePtxCert cert = some m ∧
      (renderPtx m).toUTF8 = ptx ∧ certify m p = true := by
  unfold checkPtx at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨_,_,by assumption,by assumption,h⟩

end MallowCert.Ptx
