import MallowCert.PolicyRequires
import MallowCert.WasmObject

namespace MallowCert.Wasm
open PolicyWire

/- All counts, lengths and indices use canonical unsigned LEB32. The
   policy is supplied independently by the source compiler. MWP v1:
   pages, stack floor, vec(contract), vec(name/index), vec(address/data).
   A contract contains a Wasm signature, frame size and vec(grant).
   The frame grant is implicit. Slice lengths immediately follow bases. -/
private def readGrant : Reader Grant := do
  let tag ← byte
  let mode ← byte
  guard (mode == flagOff || mode == flagOn)
  let base ← readU
  let size ← readU
  let region ← match tag with
    | wasmSlice => pure (Region.slice base (base+1) size)
    | wasmPtr => pure (.ptr base size)
    | wasmStatic => pure (.static base size)
    | _ => failure
  return ⟨region, mode == flagOn⟩

private def readContract : Reader Contract := do
  let sig ← readSig
  let frame ← readU
  let grants ← readVec readGrant
  return { sig, frame, grants := if frame == 0 then grants else ⟨.frame frame,true⟩ :: grants }

/-- MWP v2 keeps the v1 payload and follows it with exactly one extension
    per body. Zero means unbounded, otherwise the tag is 1 + parameter.
    Volatile bases are sorted, unique ABI indices of exported handles.
    With the CT flag each row also carries a vector of secret ABI indices.
    Hermetic checking is independent of the version and has no trailer. -/
private def readProtection (c : Contract) (visible ct : Bool) : Reader Protection := do
  let tag ← readU
  let fuel := if tag == wasmNoFuel.toNat then none else some (tag - wasmFuelBias.toNat)
  if let some k := fuel then guard (c.sig.args[k]? == some .i64)
  let shared ← readVec readU
  guard (shared.isEmpty || visible)
  guard (decide (shared.Pairwise (· < ·)))
  for b in shared do
    guard (c.grants.any fun g => g.region.param == some b)
  let secret ← if ct then readVec readU else pure []
  guard (secret.isEmpty || visible)
  guard (decide (secret.Pairwise (· < ·)) && secret.all (· < c.sig.args.length))
  return { fuel, shared, secret }

private def readPolicy : Reader WasmPolicy := do
  expect wasmMagic.toUTF8.toList
  let raw ← byte
  let hermetic := raw &&& wasmHermetic != 0
  let ct := raw &&& wasmConstTime != 0
  let hasTable := raw &&& wasmTable != 0
  let version := raw &&& ~~~(wasmRequires ||| wasmHermetic ||| wasmConstTime ||| wasmTable)
  guard (!ct || version == wasmProtectedVersion)
  guard (version == wasmVersion || version == wasmProtectedVersion)
  let pages ← readU
  let floor ← readU
  let funcs ← readVec readContract
  let exports ← readVec do
    let some name := String.fromUTF8? ⟨(← readChunk).toArray⟩ | failure
    return (name, ← readU)
  let segments ← readVec do return Segment.mk (← readU) (← readChunk)
  let predicates ← if raw &&& wasmRequires == 0 then pure [] else do
    let rows ← funcs.zipIdx.mapM fun (_,k) => do
      let bs := ByteArray.mk (← readChunk).toArray
      let some (ps,r) := readRequires.run ⟨bs,0⟩ | failure
      guard (r.remaining == 0 && (ps.isEmpty || exports.any (·.2 == k)))
      pure ps
    guard (rows.any fun ps => !ps.isEmpty)
    pure rows
  let protection ← if version == wasmVersion then pure [] else do
    let rows ← funcs.zipIdx.mapM fun (c,k) => readProtection c (exports.any (·.2 == k)) ct
    guard (if ct then rows.any fun a => !a.secret.isEmpty else rows.any fun a => a.fuel.isSome || !a.shared.isEmpty)
    pure rows
  let table ← if !hasTable then pure [] else do
    let ts ← readVec readU
    guard (!ts.isEmpty && ts.length ≤ 16384 && ts.all (· < funcs.length))
    pure ts
  return { hermetic, pages, floor, funcs, exports, segments, table, protection, predicates }

def decodeWasmPolicy (wire : ByteArray) : Option WasmPolicy := full readPolicy wire.toList

/-- MWC v1 pins one sized locals/instruction body per source contract.
    Decode the witness independently of the object. Its ABI, memory
    layout, exports and data are determined entirely by the policy. -/
private def readCert (p : WasmPolicy) : Reader WasmModule := do
  expect [0x4d,0x57,0x43,1]
  guard ((← readU) == p.funcs.length)
  let funcs ← p.funcs.zipIdx.mapM fun (c,k) => sub (readBody p.toPolicy c c.sig (p.mode k).fuel.isSome)
  return { pages := p.pages, funcs, exports := p.exports, segments := p.segments, table := p.table }

def decodeWasmCert (p : WasmPolicy) (wire : ByteArray) : Option WasmModule :=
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

/-- Recover the exact premise of the termination and concurrent execution
    theorems from success at the exported native ABI. -/
theorem wasm_status_checked {policy cert wasm} (ok : checkWasmObjectStatus policy cert wasm = 0) :
    ∃ p m, decodeWasmPolicy policy = some p ∧ decodeWasmCert p cert = some m ∧
      checkWasmObject p m wasm = true := by
  unfold checkWasmObjectStatus at ok
  split at ok
  · contradiction
  next p hp =>
    split at ok
    · contradiction
    next m hm =>
      split at ok
      · exact ⟨p, m, hp, hm, by assumption⟩
      · contradiction

theorem checkWasmObjectStatus_sound {policy cert wasm}
    (ok : checkWasmObjectStatus policy cert wasm = 0) :
    ∃ p m, decodeWasmPolicy policy = some p ∧ decodeWasmCert p cert = some m ∧
      wasm = encode m p.shared ∧ parse p wasm = some m ∧ SafeWasmModule p.toPolicy m := by
  obtain ⟨p,m,hp,hm,checked⟩ := wasm_status_checked ok
  exact ⟨p,m,hp,hm,checkWasmObject_sound checked⟩

/-- The in-process ABI exposes the same whole-execution theorem on the
    decoded source policy, certificate and independently parsed raw bytes. -/
theorem wasm_status_sound {policy cert wasm} (ok : checkWasmObjectStatus policy cert wasm = 0) :
    ∃ p m, decodeWasmPolicy policy = some p ∧ decodeWasmCert p cert = some m ∧
      wasm = encode m p.shared ∧ parse p wasm = some m ∧
      ∀ name args mem c, WasmPolicyEntry p.toPolicy name args mem c →
        ∃ s, start m mem name args = .ok s ∧ MemWF p.toPolicy c.external s ∧ ∀ n,
          WasmSafeExec p.toPolicy m (c.grants.filterMap (authority s)) mem.sp c.sig.result.toList n s ∧
          SafeResult p.toPolicy mem.sp c.sig.result.toList (run m s n) := by
  obtain ⟨p,m,hp,hm,checked⟩ := wasm_status_checked ok
  exact ⟨p,m,hp,hm,wasm_checkObject_sound checked⟩

theorem reject_changed_object {policy cert wasm other}
    (ok : checkWasmObjectStatus policy cert wasm = 0) (diff : other ≠ wasm) :
    checkWasmObjectStatus policy cert other = 1 := by
  obtain ⟨p,m,hp,hm,eq,_,_⟩ := checkWasmObjectStatus_sound ok
  simp [checkWasmObjectStatus, hp, hm, checkWasmObject, show other ≠ encode m p.shared by rwa [← eq]]

private def funcName (p : WasmPolicy) (k : Nat) : String :=
  ((p.exports.find? (·.2 == k)).map Prod.fst).getD s!"#{k}"

private def explainCert (p : WasmPolicy) (cert : ByteArray) : String := Id.run do
  let header : Reader Nat := do expect [0x4d,0x57,0x43,1]; readU
  let some (n,rest) := header.run cert.toList | return "malformed MWC v1 header"
  if n != p.funcs.length then return s!"expected {p.funcs.length} bodies, got {n}"
  let mut remaining := rest
  for c in p.funcs, k in [:n] do
    let some (_,tail) := (sub (readBody p.toPolicy c c.sig (p.mode k).fuel.isSome)).run remaining
      | return s!"proc '{funcName p k}': invalid body or unsupported instruction"
    remaining := tail
  return "trailing bytes after MWC v1 bodies"

@[export mw_lean_explain_wasm_object]
def explainWasmObject (policy cert wasm : ByteArray) : String := Id.run do
  let some p := decodeWasmPolicy policy | return "wasm32 policy decode: malformed MWP v1/v2"
  let some m := decodeWasmCert p cert | return "wasm32 wire decode: " ++ explainCert p cert
  let bytes := encode m p.shared
  for i in [:max bytes.size wasm.size] do
    if bytes[i]? != wasm[i]? then return s!"wasm32 object differs from canonical module at byte {i}"
  if parse p wasm != some m then return "wasm32 object parse failed"
  let bounded := p.protection.any fun a => a.fuel.isSome
  if bounded && !acyclicCalls m then return "wasm32 fuel: cyclic or unknown call target"
  let costs := if bounded then helperCosts m else #[]
  for c in p.funcs, f in m.funcs, k in [:m.funcs.length] do
    let name := funcName p k
    if !Ct.accepts c (p.mode k) f then
      return s!"wasm32 proc '{name}': constant-time check failed (private address, division or unsupported control flow)"
    if !Guards.check (p.predicates[k]?.getD []) f then
      return s!"wasm32 proc '{name}': invalid requires guard"
    if (p.mode k).fuel.isSome && !callsReady costs f then
      return s!"wasm32 proc '{name}': fuel requires loop-free, non-trapping callees"
    if !checkMeter m (fun idx => (p.mode idx).fuel) costs c f (p.mode k).fuel then return s!"wasm32 proc '{name}': invalid fuel prologue or loop debit"
    if !checkTailSlots m f then return s!"wasm32 proc '{name}': invalid table slot or signature"
    if checkFunc p.toPolicy c f then continue
    if !c.grants.all (grantOK p.toPolicy c) then return s!"wasm32 proc '{name}': invalid memory grant"
    let mut t : Types := {}
    for i in f.code, pc in [:f.code.length] do
      let op := (((reprStr i).replace "MallowCert.Wasm.WasmInsn." "").takeWhile (fun c : Char => !c.isWhitespace)).toString
      let loc := s!"wasm32 proc '{name}', PC {pc} ({op})"
      let some u := transfer p.toPolicy c f t i | do
        if !frameReady c t i then return loc ++ ": missing or incomplete frame initialization"
        if let .call idx := i then return loc ++ s!": call contract mismatch for '{funcName p idx}'"
        if let .returnCallIndirect _ := i then return loc ++ ": table tail-call contract or frame mismatch"
        return loc ++ ": operand type or control stack mismatch"
      if !checkInsn c i then
        if let .mem .. := i then return loc ++ ": memory bounds or permission not proven"
        return loc ++ ": division guard not proven"
      t := u
    return s!"wasm32 proc '{name}': invalid frame, signature or unclosed control stack"
  return "wasm32 module certification: invalid memory layout, data segments or exports"

end MallowCert.Wasm
