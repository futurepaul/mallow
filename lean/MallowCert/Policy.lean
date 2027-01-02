import MallowCert.Module

namespace MallowCert

/-- Source ABI, in SysV argument order. Value IDs for length words and
    caller slots are canonical, so equality also checks their pairing. -/
structure ExportPolicy where
  name : String
  io : Bool
  rdi : RegCap := .scalar
  rsi : RegCap := .scalar
  rdx : RegCap := .scalar
  rcx : RegCap := .scalar
  r8 : RegCap := .scalar
  r9 : RegCap := .scalar
  callerArgs : List CallerArg := []
  transfers : Bool := false
  retained : List RegionId := []

/-- The source allowlist authenticates the symbol and I/O kind. The host
    audits the signature against the call annotations and promises synchronous
    non-I/O borrows, the SysV frame contract and ExternEffect on return. -/
structure ImportPolicy where
  name : String
  io : Bool
  deriving DecidableEq

structure PublicPolicy where
  exports : List ExportPolicy
  imports : List ImportPolicy
  publicGlobals : List GlobalSpec
  /-- Parallel to publicGlobals. MWP1 authenticates names and immutable data
      directly from the source, independently of the machine certificate. -/
  objects : List (String × ByteArray) := []

def ExportPolicy.cap (x : ExportPolicy) : Reg → RegCap
  | .rdi => x.rdi
  | .rsi => x.rsi
  | .rdx => x.rdx
  | .rcx => x.rcx
  | .r8 => x.r8
  | .r9 => x.r9
  | _ => .scalar

/-- No extra entry liveness assumptions may be smuggled in via the proof. -/
def entryRegions (p : PublicPolicy) (x : ExportPolicy) : List RegionId :=
  p.publicGlobals.map GlobalSpec.rid ++ Reg.all.filterMap (regionOf ∘ x.cap) ++
    x.callerArgs.filterMap (regionOf ∘ Slot.cap ∘ CallerArg.slot)

def matchesExport (p : PublicPolicy) (x : ExportPolicy) (b : ProcBundle) : Bool :=
  b.exported && decide (b.name = x.name) && decide (b.io = x.io) &&
  decide (b.cert.callerArgs = x.callerArgs) && decide (b.transfers = x.transfers) &&
  decide (b.retained = x.retained) && (x.io || (!x.transfers && x.retained.isEmpty)) &&
  match b.cert.invs[0]? with
  | none => false
  | some e =>
    Reg.all.all (fun r => decide (e.regCaps r = x.cap r)) &&
    (entryRegions p x).all (fun id => decide (id < b.cert.maxRid)) &&
    e.liveRegs.all (fun id => decide (id ∈ entryRegions p x)) &&
    (Reg.all.filterMap (regionOf ∘ x.cap) ++ x.callerArgs.filterMap (regionOf ∘ Slot.cap ∘ CallerArg.slot)).all
      (fun id => e.liveRegs.contains id && !x.retained.contains id)

/-- Exports are closed in both directions. Imports are an allowlist since
    not every declared extern need be used. The global table includes all
    static objects, even private data referenced only by a local body. -/
def policyMatches (p : PublicPolicy) (m : ProgramModule) : Bool :=
  decide (p.exports.map ExportPolicy.name).Nodup &&
  decide (p.publicGlobals.map GlobalSpec.rid).Nodup &&
  decide (m.publicGlobals = p.publicGlobals) &&
  m.imports.all (fun i => decide (ImportPolicy.mk i.1 i.2 ∈ p.imports)) &&
  m.procs.all (fun b =>
    b.cert.globals.all (fun g => decide (g ∈ p.publicGlobals)) &&
    (!b.exported || p.exports.any (fun x => matchesExport p x b))) &&
  p.exports.all (fun x => m.procs.any (matchesExport p x))

def checkModuleWithPolicy (p : PublicPolicy) (m : ProgramModule) : Bool :=
  policyMatches p m && certifyModule m

/-- The caller supplies the source contract. No facts from the certificate's
    abstract entry state occur in these hypotheses. -/
structure PolicyEntry (p : PublicPolicy) (x : ExportPolicy) (maxRid : Nat)
    (s : MachineState) (words : ValId → BitVec 64) : Prop where
  pc : s.pc = 0
  mem : MemWF maxRid p.publicGlobals s.mem
  sp : s.mem.spDelta = 0
  saved : s.entry = s.regs
  caps : ∀ r, CapValid maxRid s.mem (abiEnv s.regs words) (s.regs.get r) (x.cap r)
  live : ∀ id ∈ entryRegions p x, ∃ r, s.mem.regions id = some r ∧
    r.alive = true ∧ r.inFlight = false ∧ r.base.toNat + r.span < 2^64
  args : ∀ a ∈ x.callerArgs, s.slots a.slot.off = some (abiEnv s.regs words a.slot.vid) ∧
    CapValid maxRid s.mem (abiEnv s.regs words) (abiEnv s.regs words a.slot.vid) a.slot.cap

def ModulePolicySound (p : PublicPolicy) (m : ProgramModule) : Prop :=
    m.publicGlobals = p.publicGlobals ∧
    (∀ i ∈ m.imports, ImportPolicy.mk i.1 i.2 ∈ p.imports) ∧
    (∀ b ∈ m.procs, (∀ g ∈ b.cert.globals, g ∈ p.publicGlobals) ∧
      (b.exported = true → ∃ x ∈ p.exports, matchesExport p x b = true)) ∧
    (∀ b, ¬ Relation.TransGen (CallEdge m) b b) ∧
    ∀ x ∈ p.exports, ∃ b ∈ m.procs, b.exported = true ∧ b.name = x.name ∧ b.io = x.io ∧
      b.transfers = x.transfers ∧ b.retained = x.retained ∧
      ∀ s words, PolicyEntry p x b.cert.maxRid s words →
        (∀ n, callStackSafe m b s n { cur := b, active := s }) ∧
        (∀ n, moduleSafe m n b s) ∧
        (∀ depth, StackUse m b s depth → depth ≤ b.totalStackBound ∧ b.totalStackBound ≤ m.stackBound)

theorem checkModuleWithPolicy_sound {p : PublicPolicy} {m : ProgramModule}
    (h : checkModuleWithPolicy p m = true) : ModulePolicySound p m := by
  obtain ⟨pol, cert⟩ := Bool.and_eq_true_iff.mp h
  simp only [policyMatches, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, Bool.or_eq_true] at pol
  obtain ⟨⟨⟨⟨⟨_, _⟩, globals⟩, imports⟩, bodies⟩, exports⟩ := pol
  refine ⟨globals, imports, fun b hb => ⟨(bodies b hb).1, fun ex => ?_⟩,
    certifyModule_acyclic cert, ?_⟩
  · exact (bodies b hb).2.resolve_left (by simp [ex])
  intro x hx
  obtain ⟨b, hb, matchB⟩ := exports x hx
  cases he : b.cert.invs[0]? with
  | none => simp [matchesExport, he] at matchB
  | some e =>
    simp only [matchesExport, he, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at matchB
    obtain ⟨⟨⟨⟨⟨⟨⟨ex, name⟩, io⟩, args⟩, tr⟩, retained⟩, _⟩, ⟨⟨caps, lt⟩, live⟩, _⟩ := matchB
    refine ⟨b, hb, ex, name, io, tr, retained, ?_⟩
    intro s words entry
    have checks := cert
    simp only [certifyModule, Bool.and_eq_true, List.all_eq_true] at checks
    obtain ⟨⟨pos, checked⟩, _⟩ := checks.2 b hb
    simp only [certifyProgram, Bool.and_eq_true, decide_eq_true_eq] at pos
    have hp : s.pc < b.prog.size := by rw [entry.pc]; exact pos.1.1
    have sat := exportedEntry (s := s) (words := words) checked ex he
      (entry.mem.restrict (bodies b hb).1) entry.sp entry.saved
      (fun r => by rw [caps r (Reg.mem_all r)]; exact entry.caps r)
      (fun id hid => ⟨lt id (live id hid), entry.live id (live id hid)⟩)
      (by rw [args]; exact entry.args)
    have init := And.intro (show b.cert.invs[s.pc]? = some e by rw [entry.pc, he]) sat
    exact ⟨certifyModule_callStack_sound cert hb entry.pc he sat,
      fun n => certifyModule_sound cert n b hb s hp ⟨e, _, init⟩,
      fun _ use => certifyModule_stack cert use hb hp ⟨e, _, init⟩⟩

private def examplePolicy : PublicPolicy := ⟨[{ name := "f", io := false }], [], [], []⟩
private def emptyModule : ProgramModule := ⟨[], [], [], 0⟩

#guard !policyMatches examplePolicy emptyModule
#guard !policyMatches { examplePolicy with exports := [] } { emptyModule with imports := [("g", false)] }
#guard !policyMatches { examplePolicy with exports := [] }
  { emptyModule with publicGlobals := [⟨0, 8, true, 8, [], true⟩] }

private def importPolicy : PublicPolicy := ⟨[], [⟨"g", false⟩], [], []⟩

#guard policyMatches importPolicy emptyModule
#guard policyMatches importPolicy { emptyModule with imports := [("g", false)] }
#guard !policyMatches importPolicy { emptyModule with imports := [("g", true)] }

private def ioExport : ExportPolicy := { name := "io", io := true, transfers := true }
private def ioBundle : ProcBundle :=
  let e : AbsState := ⟨Reg.toNat, fun _ => .scalar, [], [], [], [], [], [], [], [], .none, none, 0, 0, [], 16, []⟩
  ⟨"io", true, true, true, [], #[.ret], ⟨0, [], #[e], #[], #[], [], []⟩, 0, 0, 0, .none⟩

#guard matchesExport examplePolicy ioExport ioBundle
#guard !matchesExport examplePolicy ioExport { ioBundle with retained := [0] }
#guard !matchesExport examplePolicy ioExport { ioBundle with transfers := false }
#guard !matchesExport examplePolicy { ioExport with io := false } { ioBundle with io := false }

end MallowCert
