import MallowCert.PolicyWire
import MallowCert.PtxCertify
import MallowCert.WireReader

namespace MallowCert.Ptx
open PolicyWire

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
  let s ← readString ptxMaxName.toNat
  guard (ident s)
  return s

private def readElement : WireDecode (String × Nat) := do
  let raw ← readString ptxMaxElement.toNat
  let (name,stride) ← match raw.splitOn ptxSeparator with
    | [name] => pure (name,ptxStride.toNat)
    | [digits,name] =>
      let some n := digits.toNat? | failure
      guard (0 < n && n < 2^32 && n != ptxStride.toNat && toString n == digits)
      pure (name,n)
    | _ => failure
  guard (ident name && name.utf8ByteSize ≤ ptxMaxName.toNat)
  return (name,stride)

private def readList (item : WireDecode α) : WireDecode (List α) := do
  let n := (← WireReader.u32).toNat
  guard (n ≤ ptxMaxArgs.toNat && n ≤ (← get).remaining)
  let mut xs := []
  for _ in [:n] do xs := (← item) :: xs
  return xs.reverse

private def framed (magic : UInt32) (body : WireDecode α) (bytes : ByteArray) : Option α := do
  let (tag,r) ← WireReader.u32.run ⟨bytes,0⟩
  guard (tag == magic)
  let (result,r) ← body.run r
  guard (r.pos == bytes.size)
  return result

def decodePtxPolicy := framed ptxMagic do
  let entry ← readIdent
  let threads := (← WireReader.u32).toNat
  let buffers ← readList (α := BufferSpec) do
    let (name,stride) ← readElement
    return ⟨name,← WireField.read,← readIdent,(← WireReader.u64).toNat,stride⟩
  let names := buffers.map BufferSpec.name
  guard (names.Nodup && buffers.all fun b => names.contains b.atLeast)
  let scalars ← readList do
    let raw ← readString ptxMaxScalar.toNat
    let (ty,name) ← match raw.splitOn ptxSeparator with
      | [name] => pure (PtxType.f32,name)
      | [ptxU32,name] => pure (.u32,name)
      | [ptxS32,name] => pure (.s32,name)
      | [ptxU64,name] => pure (.u64,name)
      | _ => failure
    guard (ident name && name.utf8ByteSize ≤ ptxMaxName.toNat)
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

/-- Separate from the status ABI. Low byte is the tier, bits 8 and 9
    indicate coherent reads and excluded atomic events, and the high
    word carries the non-wrapping limit when applicable. Zero fails closed. -/
def raceScopeWire (m : PtxModule) (p : PtxPolicy) : UInt64 :=
  let scope := raceScope m p
  let tag : Nat := match scope with
    | .allGrids => 1
    | .allGridsCoherent => 2
    | .nonWrappingGrids => 3 ||| (nonWrappingGrid m <<< 32)
    | .bounded3Cta => 4
    | .witnessOnly => 5
  let coherent := scope == .allGridsCoherent || needsCoherence m p
  (tag ||| (if coherent then 256 else 0) ||| (if m.code.any (· matches .atom ..) then 512 else 0)).toUInt64

@[export mw_lean_ptx_race_scope]
def ptxRaceScope (policy cert ptx : ByteArray) : UInt64 :=
  match decodePtxPolicy policy, decodePtxCert cert with
  | some p, some m =>
    if (renderPtx m).toUTF8 == ptx && certify m p then raceScopeWire m p else 0
  | _,_ => 0

theorem ptxRaceScope_sound {policy cert ptx} (ok : ptxRaceScope policy cert ptx ≠ 0) :
    ∃ p m, decodePtxPolicy policy = some p ∧ decodePtxCert cert = some m ∧
      (renderPtx m).toUTF8 = ptx ∧ certify m p ∧
      ptxRaceScope policy cert ptx = raceScopeWire m p ∧ (raceScope m p).Guarantee m p := by
  generalize h : ptxRaceScope policy cert ptx = wire at *
  unfold ptxRaceScope at h
  split at h <;> try exact absurd h.symm ok
  split at h <;> try exact absurd h.symm ok
  rename_i accepted
  obtain ⟨text,certified⟩ := Bool.and_eq_true_iff.mp accepted
  exact ⟨_,_,by assumption,by assumption,beq_iff_eq.mp text,certified,h.symm,raceScope_sound certified⟩

/-- PTL1, little endian: blocks:u32, [base:u64, count:u64], [bits:u64].
    Both lists have u32 lengths and follow PTP1 order. Counts are elements.
    Pass s32 and f32 as zero-extended raw bits. Use actual device addresses
    so layout and any address-dependent predicates refer to this dispatch.
    Shared symbols use the machine's zero-based shared address space. -/
def decodePtxLaunch (p : PtxPolicy) := framed 0x314C5450 do
  let blocks := (← WireReader.u32).toNat
  let args ← readList do return ((← WireReader.u64).toNat,(← WireReader.u64).toNat)
  let bits ← readList do return (← WireReader.u64).toNat
  guard (args.length == p.buffers.length && bits.length == p.scalars.length)
  let buffers := p.buffers.zipWith (fun b (base,count) =>
    Buffer.mk b.name base count b.stride b.writable) args
  let values := p.scalars.zip bits
  guard (values.all fun ((ty,_),n) => n < ty.modulus)
  let params := values.map fun ((_,name),n) => (name,n)
  return Launch.mk blocks buffers (fun _ => 0) (fun n => (params.lookup n).getD 0)

/-- The PTX bytes themselves are the witness. No separate PTC1 is needed.
    Like `checkPtx`, this consumes three owned Lean ByteArray references. -/
@[export mw_cert_check_ptx_launch]
def checkPtxLaunch (policy ptx descriptor : ByteArray) : UInt32 :=
  match decodePtxPolicy policy, (String.fromUTF8? ptx).bind decodePtx with
  | some p, some m =>
    match decodePtxLaunch p descriptor with
    | some a => if (renderPtx m).toUTF8 == ptx && certifyLaunch m p a then 0 else 1
    | none => 2
  | _,_ => 2

/-- Acceptance binds the exact text, policy and PTL1 launch to both
    `ptx_certify_sound` and write disjointness with no buffer exceptions. -/
theorem checkPtxLaunch_sound {policy ptx descriptor}
    (ok : checkPtxLaunch policy ptx descriptor = 0) :
    ∃ p m a, decodePtxPolicy policy = some p ∧ (renderPtx m).toUTF8 = ptx ∧
      decodePtxLaunch p descriptor = some a ∧ certify m p ∧ launchOK p a ∧ raceOK m p a ∧
      (∀ name size, (name,size) ∈ m.shared →
        a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64) ∧
      (∀ op d addr args, PtxInsn.atom op d addr args ∉ m.code) ∧ WriteRaceFree m a [] := by
  unfold checkPtxLaunch at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i h
  obtain ⟨text,cert⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨_,_,_,by assumption,beq_iff_eq.mp text,by assumption,certifyLaunch_sound cert⟩

@[export mw_lean_explain_ptx_launch]
def explainPtxLaunch (policy ptx descriptor : ByteArray) : String := Id.run do
  let some p := decodePtxPolicy policy | return "Malformed PTP1 policy"
  let some m := (String.fromUTF8? ptx).bind decodePtx | return "Noncanonical or unsupported PTX"
  let some a := decodePtxLaunch p descriptor | return "Malformed PTL1 or argument types/counts disagree with PTP1"
  if !launchOK p a then return "Invalid grid, buffer length, alignment or aliasing"
  if m.code.any (· matches .atom ..) then return "Concrete write disjointness does not cover atomic writes"
  if (scatterIssue m p (tracked m p)).isSome then return "Unproved data-dependent store"
  return s!"PTX kernel '{p.entry}' failed certification or write disjointness for this launch"

/-- In diagnostic replay only, ask the existing scalar loop heuristic
    for the backedge and stride. The temporary comparison is never checked
    or executed. A vector guard computes its left operand in the header. -/
private def inclusiveUnitLoop (m : PtxModule) (pc id : Nat) (s : Symbols) : Bool := Id.run do
  let some (.label _) := m.code[pc]? | return false
  let body := m.code.extract pc m.code.size
  let some n := body.findIdx? (· matches .setp .. | .bra .. | .trap .. | .ret) | return false
  let some (.setp .le .u32 d (.reg i) bound) := body[n]? | return false
  if (body.extract 0 n).any (fun op => (writes op).contains i) then return false
  let code := m.code.set! (pc+n) (.setp .lt .u32 d (.reg i) bound)
  let some l := suggest (loopHints {m with code}) pc id s | return false
  return l.counter == i && l.modulus == some (.num 1)

/-- Replay the bounded traversal with the same transfer predicates, retaining
    the first failed obligation. No report here can authorize execution. -/
private def diagnose (m : PtxModule) (p : PtxPolicy) (labels : Array Nat) (hints : LoopHints) :
    Nat → Nat → Nat → Symbols → Path → List Loop → Except String Report
  | 0, _, pc, _, _, _ => .error s!"PC {pc}: control-flow budget exceeded"
  | n+1, splits, pc, s, path, lp => do
    let failAt := fun msg => Except.error s!"PC {pc} ({((m.code[pc]?).map PtxInsn.render).getD "<end>" |>.trimAscii}): {msg}"
    if splits == 0 then return ← failAt s!"PTX branch budget exhausted at {branchBudget}"
    let act := fetch m pc
    let go := diagnose m p labels hints n splits
    if let some l := lp.find? (·.pc == pc) then
      if !l.backOK p path s then
        if !l.kept s then return ← failAt "loop modifies a preserved register"
        return ← failAt "loop stride, guard or no-wrap bound not proven"
      return l.returned s
    if let some l := suggest hints pc n s then
      let .jump dest := act | return ← failAt "unsupported loop header"
      if !(l.pc == pc && l.id == n && l.entryOK s) then return ← failAt "loop entry invariant failed"
      let some r := closeLoop l (← go dest l.header (l.facts ++ path) (l :: lp))
        | return ← failAt "synchronization inside loop, nested in a loop whose iterations differ between lanes"
      return r
    if inclusiveUnitLoop m pc n s then
      return ← failAt "unsupported inclusive u32 loop guard 'j <= bound' (unit increment can wrap when bound == UINT32_MAX; use an exclusive bound '< bound + 1' after establishing that bound + 1 fits in u32)"
    match act with
    | .fault =>
      if (m.code[pc]?).any PtxInsn.collective && m.threads % 32 != 0 then
        failAt s!"warp instruction needs a workgroup of full warps, not {m.threads} threads"
      else failAt "unsupported or invalid instruction"
    | .ret => return ⟨[],some .done,0,[]⟩
    | .assign d x => go (pc+1) (s.put d (record n s d x)) path lp
    | .forget ds => go (pc+1) (fresh n s ds) path lp
    | .jump dest => go dest s path lp
    | .branch d yes no =>
      if !(s d).known then return ← failAt "unknown branch predicate"
      if (s d).literal then return ← go (if (s d).literalValue ≠ 0 then yes else no) s path lp
      if let some (stop,a,b) := diamond m p labels s path (s d) yes no then
        let joined := joinRegs n s a b
        let tail ← diagnose m p labels hints n (splits-1) stop joined path lp
        return {(tail.log (a.sites ++ b.sites)) with cost := tail.cost + 1}
      let a ← diagnose m p labels hints n (splits-1) yes s (assume true (s d) path) lp
      let b ← diagnose m p labels hints n (splits-1-a.cost) no s (assume false (branchTest (s d)) path) lp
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
      let next := if t == .u32 then s.put d (record n s d (.bin (if rem then .rem32 else .div32) x y))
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
  if let some reason := structureIssue m p then return s!"{loc}: {reason}"
  -- Use the successful traversal's sites, including an immutable-read
  -- retry. Only replay transfer failures when neither pass succeeded.
  match explore m p with
  | none =>
    match diagnose m p (epochTable m) (loopHints m) (m.code.size + 1) branchBudget 0 {base := fun _ => .top} [] [] with
    | .error reason => return s!"{loc}, {reason}"
    | .ok _ => return loc ++ ": incomplete synchronization schedule"
  | some rep =>
    if rep.out.isNone then return loc ++ ": incomplete synchronization schedule"
    let some s := raceIssue m p (summarize rep.sites) | return loc ++ ": accepted"
    if stripProof m p then return loc ++ ": accepted"
    let ins := ((m.code[s.pc]?).map PtxInsn.render).getD "" |>.trimAscii
    return s!"{loc}, PC {s.pc} ({ins}): distinct invocations may store to the same bytes of buffer '{s.name}' (write race)"

end MallowCert.Ptx
