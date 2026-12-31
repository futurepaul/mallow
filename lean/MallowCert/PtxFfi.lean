import MallowCert.PtxCertify
import MallowCert.WireReader

namespace MallowCert.Ptx

/- PTX wire v1. Little endian. Strings are u32 byte length + UTF-8, lists
   start with u32 counts. No NUL terminators, padding or trailing data.
   PTP1: entry, threads:u32, [element, writable:u8, atLeast, maxCount:u64],
         [scalar name]. Legacy bare names are f32. Integer names use a
         u32:, s32: or u64: prefix in the same ordered string list.
         An element is a bare name for a four-byte stride, and otherwise
         "<stride>:<name>" with a canonical decimal stride. atLeast is always
         a bare name. Every buffer has alignment 16.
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

private def readElement : WireDecode (String × Nat) := do
  let raw ← readString 1045
  let (name,stride) ← match raw.splitOn ":" with
    | [name] => pure (name,4)
    | [digits,name] =>
      let some n := digits.toNat? | failure
      guard (0 < n && n < 2^32 && n != 4 && toString n == digits)
      pure (name,n)
    | _ => failure
  guard (ident name && name.utf8ByteSize ≤ 1024)
  return (name,stride)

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
    let (name,stride) ← readElement
    return ⟨name,← WireField.read,← readIdent,(← WireReader.u64).toNat,stride⟩
  let names := buffers.map BufferSpec.name
  guard (names.Nodup && buffers.all fun b => names.contains b.atLeast)
  let scalars ← readList do
    let raw ← readString 1028
    let (ty,name) ← match raw.splitOn ":" with
      | [name] => pure (PtxType.f32,name)
      | ["u32",name] => pure (.u32,name)
      | ["s32",name] => pure (.s32,name)
      | ["u64",name] => pure (.u64,name)
      | _ => failure
    guard (ident name && name.utf8ByteSize ≤ 1024)
    guard (scalarOK ty name)
    return (ty,name)
  return PtxPolicy.mk entry threads buffers scalars

def decodePtxCert (bytes : ByteArray) : Option PtxModule := do
  decodePtx (← framed 0x31435450 (readString (2*1024*1024)) bytes)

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
    Nat → Nat → Nat → Symbols → Path → List Loop → Except String Report
  | 0, _, pc, _, _, _ => .error s!"PC {pc}: control-flow budget exceeded"
  | n+1, splits, pc, s, path, lp => do
    let failAt := fun msg => Except.error s!"PC {pc} ({((m.code[pc]?).map PtxInsn.render).getD "<end>" |>.trimAscii}): {msg}"
    if splits == 0 then return ← failAt "branch budget exceeded"
    let act := fetch m pc
    let go := diagnose m p n splits
    if let some l := lp.find? (·.pc == pc) then
      if !l.backOK p path s then
        if !l.kept s then return ← failAt "loop modifies a preserved register"
        return ← failAt "loop stride, guard or no-wrap bound not proven"
      return l.returned s
    if let some l := suggest m pc n s then
      let .jump dest := act | return ← failAt "unsupported loop header"
      if !(l.pc == pc && l.id == n && l.entryOK s) then return ← failAt "loop entry invariant failed"
      let some r := closeLoop l (← go dest l.header (l.facts ++ path) (l :: lp))
        | return ← failAt "synchronization inside loop, nested in a loop whose iterations differ between lanes"
      return r
    match act with
    | .fault =>
      if (m.code[pc]?).any PtxInsn.collective && m.threads % 32 != 0 then
        failAt s!"warp instruction needs a workgroup of full warps, not {m.threads} threads"
      else failAt "unsupported or invalid instruction"
    | .ret => return ⟨[],some .done,0,[]⟩
    | .assign d x => go (pc+1) (put s d (record n s d x)) path lp
    | .forget ds => go (pc+1) (fresh n s ds) path lp
    | .jump dest => go dest s path lp
    | .branch d yes no =>
      if !(s d).known then return ← failAt "unknown branch predicate"
      let a ← diagnose m p n (splits-1) yes s (assume true (s d) path) lp
      let b ← diagnose m p n (splits-1-a.cost) no s (assume false (s d) path) lp
      let some r := merge (s d) a b | return ← failAt "divergent barrier or warp synchronization"
      return r
    | .sync ds =>
      let some r := pushSync pc (← go (pc+1) (fresh n s ds) path lp)
        | return ← failAt "synchronization inside loop whose iterations differ between lanes"
      return r
    | .gather a ds =>
      if !memoryOK m p path .shared .v4_u32 false (s a) then
        return ← failAt "shared row bounds or 16-byte alignment not proven"
      let some r := pushSync pc (← go (pc+1) (loaded n s ds) path lp)
        | return ← failAt "synchronization inside loop whose iterations differ between lanes"
      return r
    | .mem w sp t a ds =>
      if !memoryOK m p path sp t w (s a) then return ← failAt "memory bounds, alignment or permissions not proven"
      return (← go (pc+1) (loaded n s ds) path lp).log (storeSites pc path sp t w (s a))
    | .atomic _ d a _ _ =>
      if !memoryOK m p path .global .u32 true (s a) then
        return ← failAt "atomic bounds, alignment or write permission not proven"
      go (pc+1) (loaded n s [d]) path lp
    | .divide t d x y rem =>
      if !divOK path t (substTerm s y) then return ← failAt "division guard not proven"
      let next := if t == .u32 then put s d (record n s d (.bin (if rem then .rem32 else .div32) x y))
        else fresh n s [d]
      go (pc+1) next path lp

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
  match diagnose m p (m.code.size + 1) branchBudget 0 (fun _ => .top) [] [] with
  | .error reason => return s!"{loc}, {reason}"
  | .ok rep =>
    if rep.out.isNone then return loc ++ ": incomplete synchronization schedule"
    let some s := racy m p (inside rep.sites) | return loc ++ ": accepted"
    let ins := ((m.code[s.pc]?).map PtxInsn.render).getD "" |>.trimAscii
    return s!"{loc}, PC {s.pc} ({ins}): distinct invocations may store to the same bytes of buffer '{s.name}' (write race)"

end MallowCert.Ptx
