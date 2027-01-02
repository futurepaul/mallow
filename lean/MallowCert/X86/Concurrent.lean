import MallowCert.Policy

/-! The environment can change every byte of a shared buffer before every
    instruction. No byte of a region occurs in Satisfies. In particular loads
    produce fresh values, and only registers and private spills retain facts.
    The continuation invariant below additionally records the current local
    execution path, so auxiliary checks can reason about actual call sites. -/
namespace MallowCert

abbrev Interference := RegionId → Nat → UInt8

/-- Name the physical grants at entry. Borrowing can change region IDs.
    Only plain data can be shared: MWP1 slices and plain pointers have no
    protected pointer fields. -/
def sharedRegion (specs : List RegionSpec) (entry : Mem) (r : Region) : Bool :=
  r.fields.isEmpty && specs.any fun spec => spec.volatile &&
    (entry.regions spec.rid).any fun src => src.base == r.base && src.len == r.len

def Mem.refresh (m : Mem) (shared : Region → Bool) (data : Interference) : Mem :=
  { m with regions := fun i => (m.regions i).map fun r =>
      if shared r && r.fields.isEmpty then { r with bytes := data i } else r }

theorem Mem.refresh_spec {m : Mem} {i r} (h : m.regions i = some r) (shared data) :
    (m.refresh shared data).regions i = some
      (if shared r && r.fields.isEmpty then { r with bytes := data i } else r) := by
  simp [refresh,h]

theorem Mem.refresh_stable {m : Mem} {i r shared} (h : m.regions i = some r)
    (fixed : shared r = false) (data) :
    (m.refresh shared data).regions i = some r := by
  simp [refresh_spec h,fixed]

theorem Mem.refresh_shared {m : Mem} {i r shared} (h : m.regions i = some r)
    (active : shared r = true) (plain : r.fields = []) (data) :
    (m.refresh shared data).regions i = some {r with bytes := data i} := by
  simp [refresh_spec h,active,plain]

theorem Mem.refresh_effect (m : Mem) (shared data) : ExternEffect m (m.refresh shared data) := by
  refine ⟨fun i => ?_,rfl,fun i r hr => ?_⟩
  · cases hr : m.regions i with
    | none => simp [RegionEffect, refresh,hr]
    | some r =>
      rw [refresh_spec hr]
      split
      · rename_i h
        exact ⟨_,_,rfl,by simp [List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp h).2]⟩
      · exact RegionEffect.refl _
  · rw [refresh_spec hr]
    split <;> exact ⟨_,rfl⟩

/-- The ordinary module transition, including actual internal calls, tail
    jumps and returns. No environment step can touch a saved frame. -/
def stepConcurrent (m : ProgramModule) (q : ModuleState) (shared : Region → Bool)
    (data : Interference) (stack : Int → UInt8) : ModuleResult :=
  stepModule m {q with active := {q.active with mem := q.active.mem.refresh shared data}} stack

/-- Local history since entry or the most recent call. On return from a
    callee we can forget everything except the ordinary safety certificate. -/
inductive LocalPath (b : ProcBundle) : MachineState → Prop
  | start {s} : s.pc = 0 → LocalPath b s
  | resume {s pc name io args tailCall result} :
      b.prog[pc]? = some (.callSafe name io args tailCall result) →
      s.pc = pc + 1 → LocalPath b s
  | change {s shared data} : LocalPath b s →
      LocalPath b {s with mem := s.mem.refresh shared data}
  | next {s t} : LocalPath b s → AtInvariant b s →
      stepConcrete b.prog s b.cert.maxRid = .next t → LocalPath b t

def ConcurrentSafe (m : ProgramModule) (root : ProcBundle) (initial : MachineState)
    (shared : Region → Bool) : Nat → ModuleState → Prop
  | 0, q => q.stackDepth ≤ m.stackBound
  | n+1, q => q.stackDepth ≤ m.stackBound ∧ q.cur ∈ m.procs ∧
      LocalPath q.cur q.active ∧ AtInvariant q.cur q.active ∧
      (∀ fuel, moduleSafe m fuel q.cur q.active) ∧ ∀ data stack,
      match stepConcurrent m q shared data stack with
      | .next t => ConcurrentSafe m root initial shared n t
      | .halted t => CleanHalt root initial t
      | .trap => True
      | .fault => False

namespace Concurrent
private theorem effect_update {m : Mem} {i r data fl} (hr : m.regions i = some r)
    (fields : ∀ f ∈ r.fields, ∀ k, f.1 ≤ k ∧ k < f.2 → data k = r.bytes k) :
    MemEffect m { m with regions := fun j =>
      if j == i then some { r with bytes := data, inFlight := fl } else m.regions j } := by
  intro j
  by_cases eq : j = i
  · subst j; simp only [hr, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, _, rfl, fields⟩
  · simp only [beq_false_of_ne eq, Bool.false_eq_true, ↓reduceIte]
    exact RegionEffect.refl _

private theorem effect_mark {m n addr k} (h : stepConcrete.mark addr k m = some n) :
    MemEffect m n := by
  induction k with
  | zero => cases h
  | succ k ih =>
    unfold stepConcrete.mark at h
    split at h
    · rename_i r hr
      split at h
      · cases h; exact effect_update hr (fun _ _ _ _ => rfl)
      · exact ih h
    · exact ih h

private theorem effect_unmark {s m n addr k} (h : stepConcrete.unmark s addr k m = some n) :
    MemEffect m n := by
  induction k with
  | zero => cases h
  | succ k ih =>
    unfold stepConcrete.unmark at h
    split at h
    · rename_i r hr
      split at h
      · cases h; exact effect_update hr (fun _ _ _ _ => rfl)
      · exact ih h
    · exact ih h

private theorem masked_effect {maxRid wr lane reg k z m n s t}
    (h : maskedLanes maxRid wr lane reg k z m n s = some t) :
    t.entry = s.entry ∧ MemEffect s.mem t.mem := by
  induction n generalizing s with
  | zero => cases h; exact ⟨rfl, MemEffect.refl _⟩
  | succ j ih =>
    rw [maskedLanes] at h
    dsimp only at h
    split at h
    · split at h <;> (have e := ih h; exact e)
    · split at h
      · contradiction
      split at h
      · contradiction
      rename_i rid r hf
      split at h
      · rename_i hw
        rw [hw] at hf
        obtain ⟨entry,eff⟩ := ih h
        refine ⟨entry, MemEffect.trans ?_ eff⟩
        have fields := rawStore_preserves_fields (s.vregs reg >>> (8*(j*lane))) hf
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at fields
        exact effect_update (findValidRegion_spec hf).1 fields
      · have e := ih h; exact e

private def stepEffect (s : MachineState) (ins : Option Insn) : StepResult → Prop
  | .halted => ins = some .ret ∨
      ∃ idx sc ba d ts io args, ins = some (.tailCallTable idx sc ba d ts io args)
  | .next t => t.entry = s.entry ∧ MemEffect s.mem t.mem
  | .trap | .fault => True

set_option maxHeartbeats 1200000 in
private theorem concrete_effect (prog s maxRid) :
    stepEffect s prog[s.pc]? (stepConcrete prog s maxRid) := by
  unfold stepConcrete
  cases hi : prog[s.pc]? with
  | none => trivial
  | some ins =>
    simp only
    split
    · trivial
    -- Most instructions preserve regions definitionally. The remaining
    -- cases are stores and the ownership operations.
    cases ins <;> dsimp only <;>
      repeat' first
        | exact True.intro
        | exact ⟨rfl, fun _ => RegionEffect.refl _⟩
        | exact Or.inl rfl
        | exact Or.inr ⟨_, _, _, _, _, _, _, rfl⟩
        | split
    all_goals
      first
      | rename_i hf
        exact ⟨rfl, effect_update (findValidRegion_spec hf).1 (rawStore_preserves_fields _ hf)⟩
      | rename_i hf; have e := masked_effect hf; exact e
      | exact ⟨rfl, effect_mark (by assumption)⟩
      | exact ⟨rfl, effect_unmark (by assumption)⟩

theorem next_effect {p s k t} (h : stepConcrete p s k = .next t) : MemEffect s.mem t.mem := by
  have eff := concrete_effect p s k
  rw [h] at eff
  exact eff.2

private structure Ready (m : ProgramModule) (q : ModuleState) (k : MachineState → Prop) : Prop where
  member : q.cur ∈ m.procs
  inv : AtInvariant q.cur q.active
  path : LocalPath q.cur q.active
  budget : frameDepth q.frames + q.cur.totalStackBound ≤ m.stackBound
  cont : ∀ t, t.entry = q.active.entry → MemEffect q.active.mem t.mem →
    returnsCleanly q.cur t → k (finishTail q.path t)

/-- Interpret each suspended call by what it must establish when a
    concrete return reaches it. Only the proof recurses over frames. -/
private def Pending (m : ProgramModule) (root : ProcBundle) (initial : MachineState) :
    List CallFrame → MachineState → Prop
  | [], t => CleanHalt root initial t
  | f :: fs, t =>
    Ready m ⟨f.caller, resume f.caller f.saved f.regionMap t, fs, f.path⟩ (Pending m root initial fs)

private def StackInvariant (m : ProgramModule) (root : ProcBundle) (initial : MachineState)
    (q : ModuleState) : Prop :=
  Ready m q (Pending m root initial q.frames)

private def ResultInvariant (m : ProgramModule) (root : ProcBundle) (initial : MachineState) :
    ModuleResult → Prop
  | .next q => StackInvariant m root initial q
  | .halted t => CleanHalt root initial t
  | .trap => True
  | .fault => False

private theorem Ready.advance {m q k t} (h : Ready m q k) (inv : AtInvariant q.cur t)
    (path : LocalPath q.cur t) (entry : t.entry = q.active.entry) (effect : MemEffect q.active.mem t.mem) :
    Ready m { q with active := t } k :=
  ⟨h.member, inv, path, h.budget, fun u eq eff => h.cont u (eq.trans entry) (effect.trans eff)⟩

private theorem checkedProc {m b} (cert : certifyModule m = true) (hb : b ∈ m.procs) :
    (certifyProgram b.prog b.cert = true ∧ checkEntry b = true) ∧
    ∀ pc, pc < b.prog.size → checkLink m b pc = true := by
  simp only [certifyModule, Bool.and_eq_true, List.all_eq_true, List.mem_range] at cert
  exact cert.2 b hb

private theorem ready_return {m q k} (cert : certifyModule m = true) (h : Ready m q k)
    (ret : q.cur.prog[q.active.pc]? = some .ret) : k (finishTail q.path q.active) := by
  obtain ⟨hp, _, _, ha, hs⟩ := h.inv
  have checks := checkedProc cert h.member
  exact h.cont _ rfl (MemEffect.refl _)
    (return_sound hp ha hs checks.1.1 (checks.2 _ hp) ret)

private theorem local_preserves {m root initial q} (cert : certifyModule m = true)
    (h : StackInvariant m root initial q)
    (notTail : ∀ idx sc ba d ts io args,
      q.cur.prog[q.active.pc]? ≠ some (.tailCallTable idx sc ba d ts io args)) :
    ResultInvariant m root initial (localStep q) := by
  obtain ⟨hp, a, env, ha, hs⟩ := h.inv
  have step := step_preserves_certified q.cur.prog q.cur.cert (checkedProc cert h.member).1.1
    q.active hp env ⟨a, ha, hs⟩
  have eff := concrete_effect q.cur.prog q.active q.cur.cert.maxRid
  unfold localStep
  cases hx : stepConcrete q.cur.prog q.active q.cur.cert.maxRid <;> rw [hx] at step eff
  case fault => exact step
  case trap => trivial
  case next => exact h.advance step (.next h.path h.inv hx) eff.1 eff.2
  case halted =>
    rcases eff with hret | ⟨idx, sc, ba, d, ts, io, args, htail⟩
    · have done := ready_return cert h hret
      cases hf : q.frames <;> rw [hf] at done <;> exact done
    · exact absurd htail (notTail idx sc ba d ts io args)

private theorem depth_bound {m root initial q} (cert : certifyModule m = true)
    (h : StackInvariant m root initial q) : q.stackDepth ≤ m.stackBound := by
  apply Nat.le_trans _ h.budget
  apply Nat.add_le_add_left
  apply (certifyModule_stack cert _ h.member h.inv.1 h.inv.2).1
  split
  · exact .call (by assumption)
  · exact .tailTable (by assumption)
  · exact .here

private theorem enter_preserves {m root initial q c a env name io args tailCall result}
    (cert : certifyModule m = true) (h : StackInvariant m root initial q)
    (ha : q.cur.cert.invs[q.active.pc]? = some a)
    (hs : Satisfies q.cur.cert.maxRid q.cur.cert.globals q.active a env)
    (ins : q.cur.prog[q.active.pc]? = some (.callSafe name io args tailCall result))
    (find : m.procs.find? (·.name == name) = some c) (bytes) :
    ∃ e, c.cert.invs[0]? = some e ∧
      StackInvariant m root initial (enterModule q c (regionMap a e c) tailCall bytes) := by
  have hp := h.inv.1
  have checks := checkedProc cert h.member
  have link := checks.2 _ hp
  cases h0 : q.cur.cert.invs[0]? with
  | none => simp [checkLink, h0] at link
  | some _ =>
    simp only [checkLink, ins, ha, h0, linked, find, Bool.and_eq_true] at link
    have agrees := of_decide_eq_true link.2
    simp only [ProgramModule.resultOf, find] at agrees
    have link := link.1
    have target := link.2
    have hc := List.mem_of_find?_eq_some find
    have ⟨pos, shape⟩ := (checkedProc cert hc).1
    cases he : c.cert.invs[0]? with
    | none => simp [checkTarget, he] at target
    | some e =>
      refine ⟨e, rfl, ?_⟩
      have view := buildCalleeMem_frameView hs he target
      have ht := target
      simp only [checkTarget, he, Bool.and_eq_true] at ht
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, req⟩, sep⟩, avail⟩, _⟩, _⟩ := ht
      simp only [checkEntry, he, Bool.and_eq_true] at shape
      simp only [certifyProgram, Bool.and_eq_true, decide_eq_true_eq] at pos
      let ρ := regionMap a e c
      have init : AtInvariant c (invoke q.active (buildCalleeMem ρ q.active.mem) bytes) :=
        ⟨pos.1.1, e, _, he, transferEntry (s := q.active) shape.1 (checkRequires_sound hs sep req)
          (globalsAvailable_sound (b := q.cur) hs avail) view⟩
      have resumeOK (t : MachineState) (entry : t.entry = q.active.regs)
          (eff : MemEffect (buildCalleeMem ρ q.active.mem) t.mem) (clean : returnsCleanly c t) :=
        h.advance (writeBack_preserves checks.1.1 hp ha hs ins he target agrees entry clean eff)
          (.resume ins rfl) rfl (writeBack_effect eff)
      have cost := (stackChecks cert h.member).2 _ hp
      simp only [checkStackAt, ins, ha, find, Bool.and_eq_true, decide_eq_true_eq] at cost
      have bound := Nat.le_trans (Nat.add_le_add_left cost.2.2 _) h.budget
      rw [← hs.spDelta, ← Nat.add_assoc] at bound
      cases tailCall with
      | false =>
        refine ⟨hc, init, .start rfl, bound, ?_⟩
        intro t entry eff clean
        exact resumeOK t entry eff clean
      | true =>
        simp only [validCallFrame, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at link
        have ret := link.1.1.2
        refine ⟨hc, init, .start rfl, Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) bound, ?_⟩
        intro t entry eff clean
        change Pending m root initial q.frames (finishTail (extendTail q.path q.cur q.active ρ) t)
        rw [finishTail_extend]
        exact ready_return cert (resumeOK t entry eff clean) ret

private theorem enterTail_preserves {m root initial q a env idx scratch base defName targets io args}
    (cert : certifyModule m = true) (h : StackInvariant m root initial q)
    (ha : q.cur.cert.invs[q.active.pc]? = some a)
    (hs : Satisfies q.cur.cert.maxRid q.cur.cert.globals q.active a env)
    (ins : q.cur.prog[q.active.pc]? = some (.tailCallTable idx scratch base defName targets io args))
    (bytes) :
    let name := targets[(q.active.regs.get idx).toNat]?.getD defName
    ∃ c e, m.procs.find? (·.name == name) = some c ∧ c.cert.invs[0]? = some e ∧
      StackInvariant m root initial
        (enterModule { q with active := dispatchState q.active scratch base } c
          (regionMap (a.writeScalars scratch base) e c) true bytes) := by
  intro name
  have hp := h.inv.1
  have checks := checkedProc cert h.member
  have link := checks.2 _ hp
  have hmem : name ∈ defName :: targets.toList := by
    simp only [name]
    cases hg : targets[(q.active.regs.get idx).toNat]? with
    | none => simp
    | some t =>
      simp only [Option.getD_some, List.mem_cons]
      exact Or.inr (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))
  cases h0 : q.cur.cert.invs[0]? with
  | none => simp [checkLink, h0] at link
  | some e0 =>
    simp only [checkLink, ins, ha, h0, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      Bool.or_eq_true] at link
    obtain ⟨⟨⟨⟨⟨⟨hsp0, hsc⟩, hba⟩, _⟩, hlive⟩, hglob⟩, hall⟩ := link
    have hname := hall name hmem
    cases find : m.procs.find? (·.name == name) with
    | none => simp [find] at hname
    | some c =>
      simp only [find] at hname
      have hc := List.mem_of_find?_eq_some find
      have ⟨pos, shape⟩ := (checkedProc cert hc).1
      cases he : c.cert.invs[0]? with
      | none => simp [checkTailTarget, he] at hname
      | some e =>
        refine ⟨c, e, rfl, he, ?_⟩
        have hwf : a.wf = true := by
          have hck := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checks.1.1).2 q.active.pc (List.mem_range.mpr hp)
          rw [ins, ha] at hck
          have hci := (Bool.and_eq_true_iff.mp hck).2
          cases h1 : a.wf
          · simp [checkInsn, ha, h1] at hci
          · rfl
        obtain ⟨env', hs'⟩ := dispatchState_satisfies scratch base hwf hs
        have ht := hname
        simp only [checkTailTarget, he, Bool.and_eq_true] at ht
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, req⟩, sep⟩, avail⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := ht
        have view := buildCalleeMem_frameView_of_sep (b := q.cur) (c := c) hs' sep avail
        simp only [checkEntry, he, Bool.and_eq_true] at shape
        simp only [certifyProgram, Bool.and_eq_true, decide_eq_true_eq] at pos
        let a' := a.writeScalars scratch base
        let s' := dispatchState q.active scratch base
        let ρ := regionMap a' e c
        have init : AtInvariant c (invoke s' (buildCalleeMem ρ s'.mem) bytes) :=
          ⟨pos.1.1, e, _, he, transferEntry (s := s') shape.1 (checkRequires_sound hs' sep req)
            (globalsAvailable_sound (b := q.cur) hs' avail) view⟩
        have cost := (stackChecks cert h.member).2 _ hp
        simp only [checkStackAt, ins, ha, Bool.and_eq_true, List.all_eq_true] at cost
        have hcb := cost.2.2 name hmem
        simp only [find, decide_eq_true_eq] at hcb
        have bound : frameDepth q.frames + c.totalStackBound ≤ m.stackBound :=
          Nat.le_trans (Nat.add_le_add_left hcb _) h.budget
        refine ⟨hc, init, .start rfl, bound, ?_⟩
        intro t entry eff clean
        change Pending m root initial q.frames (finishTail (extendTail q.path q.cur s' ρ) t)
        rw [finishTail_extend]
        have hclean := tailReturn_clean checks.1.1 hp h0 ha hs ins he hsp0 hsc hba hlive hglob hname entry clean
        have heff : MemEffect q.active.mem (resume q.cur s' ρ t).mem :=
          writeBack_effect eff
        exact h.cont _ rfl heff hclean

private theorem stepModule_preserves {m root initial q} (cert : certifyModule m = true)
    (h : StackInvariant m root initial q) (bytes) :
    ResultInvariant m root initial (stepModule m q bytes) := by
  unfold stepModule
  split
  · rename_i name io args tailCall result ins
    split
    · exact local_preserves cert h (by intro _ _ _ _ _ _ _ ht; rw [ins] at ht; cases ht)
    · rename_i c find
      obtain ⟨_, a, _, ha, hs⟩ := h.inv
      obtain ⟨e, he, ready⟩ := enter_preserves cert h ha hs ins find bytes
      rw [ha, he]
      exact ready
  · rename_i idx sc ba defName targets io args ins
    obtain ⟨_, a, _, ha, hs⟩ := h.inv
    obtain ⟨c, e, find, he, ready⟩ := enterTail_preserves cert h ha hs ins bytes
    simp only [find, ha, he]
    exact ready
  · rename_i hnot1 hnot2
    exact local_preserves cert h (fun idx sc ba d ts io args ht => hnot2 idx sc ba d ts io args ht)

theorem safe {m b s} (cert : certifyModule m = true) (member : b ∈ m.procs)
    (init : AtInvariant b s) (pc : s.pc = 0) (shared : Region → Bool) (n : Nat) :
    ConcurrentSafe m b s shared n {cur := b, active := s} := by
  have loop : ∀ q, StackInvariant m b s q → ConcurrentSafe m b s shared n q := by
    induction n with
    | zero => exact fun _ h => depth_bound cert h
    | succ n ih =>
      intro q h
      refine ⟨depth_bound cert h,h.member,h.path,h.inv,
        fun k => certifyModule_sound cert k _ h.member _ h.inv.1 h.inv.2,fun data stack => ?_⟩
      obtain ⟨hp,a,env,ha,hs⟩ := h.inv
      have eff := q.active.mem.refresh_effect shared data
      have changed := h.advance (t := {q.active with mem := q.active.mem.refresh shared data})
        ⟨hp,a,env,ha,eff.preserves hs⟩ (.change h.path) rfl eff.effect
      have step := stepModule_preserves (root := b) (initial := s) cert changed stack
      unfold stepConcurrent
      cases hx : stepModule _ _ _ <;> rw [hx] at step
      case next t => exact ih t step
      all_goals exact step
  exact loop _ ⟨member,init,.start pc,by simpa [frameDepth] using (stackChecks cert member).1.2,
    fun _ eq eff clean => ⟨eq,eff,clean⟩⟩

end Concurrent
end MallowCert
