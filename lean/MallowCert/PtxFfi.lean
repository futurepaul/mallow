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

/-- Replay the bounded traversal with the same transfer predicates, retaining
    the first failed obligation. No report here can authorize execution. -/
private def diagnose (m : PtxModule) (p : PtxPolicy) :
    Nat → Nat → Nat → Symbols → Path → Option Loop → Except String Report
  | 0, _, pc, _, _, _ => .error s!"PC {pc}: control-flow budget exceeded"
  | n+1, splits, pc, s, path, lp => do
    let failAt := fun msg => Except.error s!"PC {pc} ({((m.code[pc]?).map PtxInsn.render).getD "<end>" |>.trimAscii}): {msg}"
    if splits == 0 then return ← failAt "branch budget exceeded"
    let act := fetch m pc
    let go := diagnose m p n (if let .branch .. := act then splits-1 else splits)
    if let some l := lp.filter (·.pc == pc) then
      if !l.backOK p path s then
        if !l.kept s then return ← failAt "loop modifies a preserved register"
        if let .low (.bin .add32 (.low .idx) (.num step)) := s l.counter then
          if step == 0 || step % 4 != 0 then return ← failAt "loop stride must be a positive multiple of four"
          if let some b := p.buffers.find? (fun b => path.contains (loopGuard b.name)) then
            return ← failAt s!"no-wrap bound not proven: {b.name}.len + {step} must be below 2^32"
        return ← failAt "unsupported induction step or missing loop length guard"
      return ⟨true,none⟩
    if let some l := suggest m pc s then
      let .jump dest := act | return ← failAt "unsupported loop header"
      if !(l.pc == pc && l.entryOK s) then return ← failAt "loop entry invariant failed"
      let some r := closeLoop (← go dest l.header [] (some l)) | return ← failAt "loop has no exit schedule"
      return r
    match act with
    | .fault => failAt "unsupported or invalid instruction"
    | .ret => return ⟨false,some .done⟩
    | .assign d x =>
      let term := substTerm s x
      if (term.spend 256).isNone then return ← failAt "symbolic expression budget exceeded"
      go (pc+1) (put s d term) path lp
    | .forget ds => go (pc+1) (overwrite s ds (fun _ => .top)) path lp
    | .jump dest => go dest s path lp
    | .branch d yes no =>
      if !(s d).known then return ← failAt "unknown branch predicate"
      let a ← go yes s (s d :: path) lp
      let b ← go no s path lp
      let some r := merge (s d) a b | return ← failAt "divergent barrier or warp synchronization"
      return r
    | .sync ds =>
      let some r := pushSync pc (← go (pc+1) (overwrite s ds (fun _ => .top)) path lp)
        | return ← failAt "synchronization inside loop"
      return r
    | .mem w sp t a ds =>
      if !memoryOK m p path sp t w (s a) then return ← failAt "memory bounds, alignment or permissions not proven"
      go (pc+1) (overwrite s ds (fun _ => .top)) path lp
    | .divide t d _ y =>
      if !divOK t (substTerm s y) then return ← failAt "division guard not proven"
      go (pc+1) (overwrite s [d] (fun _ => .top)) path lp

@[export mw_lean_explain_ptx]
def explainPtx (policy cert ptx : ByteArray) : String := Id.run do
  let some p := decodePtxPolicy policy | return "PTX policy decode: malformed PTP1"
  let loc := s!"PTX kernel '{p.entry}'"
  let some m := decodePtxCert cert | return loc ++ ": PTC1 decode failed (noncanonical or unsupported PTX)"
  let bytes := (renderPtx m).toUTF8
  for i in [:max bytes.size ptx.size] do
    if bytes[i]? != ptx[i]? then return s!"{loc}: text differs from certificate at byte {i}"
  if !structureOK m p then
    for ins in m.code, pc in [:m.code.size] do
      if !wellFormed m ins then return s!"{loc}, PC {pc} ({ins.render.trimAscii}): invalid operands"
    return loc ++ ": entry, workgroup, ABI, declarations or code size do not satisfy PTP1"
  match diagnose m p (m.code.size + 1) 14 0 (fun _ => .top) [] none with
  | .error reason => return s!"{loc}, {reason}"
  | .ok _ => return loc ++ ": incomplete synchronization schedule"

end MallowCert.Ptx
