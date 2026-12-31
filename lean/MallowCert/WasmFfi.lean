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

/-- The in-process ABI exposes the same whole-execution theorem on the
    decoded source policy, certificate and independently parsed raw bytes. -/
theorem wasm_status_sound {policy cert wasm} (ok : checkWasmObjectStatus policy cert wasm = 0) :
    ∃ p m, decodeWasmPolicy policy = some p ∧ decodeWasmCert p cert = some m ∧
      wasm = encode m ∧ parse p wasm = some m ∧
      ∀ name args mem c, WasmPolicyEntry p name args mem c →
        ∃ s, start m mem name args = .ok s ∧ MemWF p c.external s ∧ ∀ n,
          WasmSafeExec p m (c.grants.filterMap (authority s)) mem.sp c.sig.result.toList n s ∧
          SafeResult p mem.sp c.sig.result.toList (run m s n) := by
  unfold checkWasmObjectStatus at ok
  split at ok
  · contradiction
  next p hp =>
    split at ok
    · contradiction
    next m hm =>
      split at ok
      · exact ⟨p,m,hp,hm,wasm_checkObject_sound (by assumption)⟩
      · contradiction

theorem reject_changed_object {policy cert wasm other}
    (ok : checkWasmObjectStatus policy cert wasm = 0) (diff : other ≠ wasm) :
    checkWasmObjectStatus policy cert other = 1 := by
  obtain ⟨p,m,hp,hm,eq,_,_⟩ := checkWasmObjectStatus_sound ok
  simp [checkWasmObjectStatus, hp, hm, checkWasmObject, show other ≠ encode m by rwa [← eq]]

private def funcName (p : Policy) (k : Nat) : String :=
  ((p.exports.find? (·.2 == k)).map Prod.fst).getD s!"#{k}"

private def explainCert (p : Policy) (cert : ByteArray) : String := Id.run do
  let header : Reader Nat := do expect [0x4d,0x57,0x43,1]; readU
  let some (n,rest) := header.run cert.toList | return "malformed MWC v1 header"
  if n != p.funcs.length then return s!"expected {p.funcs.length} bodies, got {n}"
  let mut remaining := rest
  for c in p.funcs, k in [:n] do
    let some (_,tail) := (sub (readBody p c c.sig)).run remaining
      | return s!"proc '{funcName p k}': invalid body or unsupported instruction"
    remaining := tail
  return "trailing bytes after MWC v1 bodies"

@[export mw_lean_explain_wasm_object]
def explainWasmObject (policy cert wasm : ByteArray) : String := Id.run do
  let some p := decodeWasmPolicy policy | return "wasm32 policy decode: malformed MWP v1"
  let some m := decodeWasmCert p cert | return "wasm32 wire decode: " ++ explainCert p cert
  let bytes := encode m
  for i in [:max bytes.size wasm.size] do
    if bytes[i]? != wasm[i]? then return s!"wasm32 object differs from canonical module at byte {i}"
  if parse p wasm != some m then return "wasm32 object parse failed"
  for c in p.funcs, f in m.funcs, k in [:m.funcs.length] do
    if checkFunc p c f then continue
    let name := funcName p k
    if !c.grants.all (grantOK p c) then return s!"wasm32 proc '{name}': invalid memory grant"
    let mut t : Types := {}
    for i in f.code, pc in [:f.code.length] do
      let op := (((reprStr i).replace "MallowCert.Wasm.WasmInsn." "").takeWhile (fun c : Char => !c.isWhitespace)).toString
      let loc := s!"wasm32 proc '{name}', PC {pc} ({op})"
      let some u := transfer p c f t i | do
        if !frameReady c t i then return loc ++ ": missing or incomplete frame initialization"
        if let .call idx := i then return loc ++ s!": call contract mismatch for '{funcName p idx}'"
        return loc ++ ": operand type or control stack mismatch"
      if !checkInsn c i then
        if let .mem .. := i then return loc ++ ": memory bounds or permission not proven"
        return loc ++ ": division guard not proven"
      t := u
    return s!"wasm32 proc '{name}': invalid frame, signature or unclosed control stack"
  return "wasm32 module certification: invalid memory layout, data segments or exports"

end MallowCert.Wasm
