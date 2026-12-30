import MallowCert.WasmObject

namespace MallowCert.Wasm

/- All counts, lengths and indices use canonical unsigned LEB32. The
   policy is supplied independently by the source compiler. MWP v1:
   pages, stack floor, vec(contract), vec(name/index), vec(address/data).
   A contract contains a Wasm signature, frame size and vec(grant).
   The frame grant is implicit. Slice lengths immediately follow bases. -/
private def readGrant : Reader Grant := do
  let tag ← byte
  let mode ← byte
  guard (mode ≤ 1)
  let base ← readU
  let size ← readU
  let region ← match tag with
    | 0 => pure (Region.slice base (base+1) size)
    | 1 => pure (.ptr base size)
    | 2 => pure (.static base size)
    | _ => failure
  return ⟨region, mode == 1⟩

private def readContract : Reader Contract := do
  let sig ← readSig
  let frame ← readU
  let grants ← readVec readGrant
  return { sig, frame, grants := if frame == 0 then grants else ⟨.frame frame,true⟩ :: grants }

private def readPolicy : Reader Policy := do
  expect [0x4d,0x57,0x50,1]
  let pages ← readU
  let floor ← readU
  let funcs ← readVec readContract
  let exports ← readVec do
    let some name := String.fromUTF8? ⟨(← readChunk).toArray⟩ | failure
    return (name, ← readU)
  let segments ← readVec do return Segment.mk (← readU) (← readChunk)
  return { pages, floor, funcs, exports, segments }

def decodeWasmPolicy (wire : ByteArray) : Option Policy := full readPolicy wire.toList

/-- MWC v1 pins one sized locals/instruction body per source contract.
    Decode the witness independently of the object. Its ABI, memory
    layout, exports and data are determined entirely by the policy. -/
private def readCert (p : Policy) : Reader WasmModule := do
  expect [0x4d,0x57,0x43,1]
  guard ((← readU) == p.funcs.length)
  let funcs ← p.funcs.mapM fun c => sub (readBody p c c.sig)
  return ⟨p.pages, funcs, p.exports, p.segments⟩

def decodeWasmCert (p : Policy) (wire : ByteArray) : Option WasmModule :=
  full (readCert p) wire.toList

/-- ABI status: 0 certified, 1 rejected, 2 malformed policy or certificate. -/
@[export mw_lean_check_wasm_object]
def checkWasmObjectStatus (policy cert wasm : ByteArray) : UInt32 :=
  match decodeWasmPolicy policy with
  | none => 2
  | some p =>
    match decodeWasmCert p cert with
    | none => 2
    | some m => if checkWasmObject p m wasm then 0 else 1

theorem checkWasmObjectStatus_sound {policy cert wasm}
    (ok : checkWasmObjectStatus policy cert wasm = 0) :
    ∃ p m, decodeWasmPolicy policy = some p ∧ decodeWasmCert p cert = some m ∧
      wasm = encode m ∧ parse p wasm = some m ∧ SafeWasmModule p m := by
  unfold checkWasmObjectStatus at ok
  split at ok
  · contradiction
  next p hp =>
    split at ok
    · contradiction
    next m hm =>
      split at ok
      · exact ⟨p, m, hp, hm, checkWasmObject_sound (by assumption)⟩
      · contradiction

theorem reject_changed_object {policy cert wasm other}
    (ok : checkWasmObjectStatus policy cert wasm = 0) (diff : other ≠ wasm) :
    checkWasmObjectStatus policy cert other = 1 := by
  obtain ⟨p,m,hp,hm,eq,_,_⟩ := checkWasmObjectStatus_sound ok
  simp [checkWasmObjectStatus, hp, hm, checkWasmObject, show other ≠ encode m by rwa [← eq]]

end MallowCert.Wasm
