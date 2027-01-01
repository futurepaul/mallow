import MallowCert.Ptx.Check

/-! Soundness of symbolic execution, including loop re-entry and the log of memory accesses. -/

namespace MallowCert.Ptx

open Core (AccessKind AccessSpace)

/-- Every access is accounted for. Only an immutable global input can be
    discharged without a log entry. Atomics are separate machine events. -/
def LoggedAccess (S : List Site) (m : PtxModule) (u : Input) (phase : Nat)
    (sp : Space) (addr width : Nat) (w : Bool) : Prop :=
  if sp == .shared then
    ∃ name size, (name,size) ∈ m.shared ∧ u.launch.sharedBase name ≤ addr ∧
      addr + width ≤ u.launch.sharedBase name + size ∧
      ∃ s ∈ S, s.hits u (.shared name phase) (.ofWrite w) (addr - u.launch.sharedBase name) width
  else
    ∃ name, let b := u.launch.buf name
      b ∈ u.launch.buffers ∧ (w → b.writable) ∧ b.base ≤ addr ∧ addr + width ≤ b.base + b.bytes ∧
      (b.writable → ∃ s ∈ S, s.hits u (.global name) (.ofWrite w) (addr - b.base) width)

def Logged (S : List Site) (m : PtxModule) (u : Input) (phase : Nat) : Event → Prop
  | .access sp addr t w => LoggedAccess S m u phase sp addr t.bytes w
  | .gather _ addr => LoggedAccess S m u phase .shared addr 16 false
  | _ => True

/-- Retain the actual symbol used by the address calculation. The existential
    in Safe alone need not identify it if shared bases are zero-based. -/
theorem shared_bounds {m p u path name x width} (v : Valid m p u) (h : Holds u path)
    (ok : sharedOK m path name x width) :
    ∃ size, (name,size) ∈ m.shared ∧ x.val u + width ≤ size ∧
      (Term.bin .add64 (.shared name) x).val u = u.launch.sharedBase name + x.val u := by
  simp only [sharedOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Option.any_eq_true,
    List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨name,size⟩,hb,rfl,cases⟩ := ok
  obtain ⟨al,bound⟩ := v.shared name size hb
  suffices small : x.val u + width ≤ size by
    refine ⟨size,hb,small,?_⟩
    simp only [Term.val,Term.eval,Bin.eval] at small ⊢
    exact Nat.mod_eq_of_lt (by omega)
  rcases cases with ⟨rfl,n,hn,ha,hs⟩ | he
  · exact Nat.le_trans (Nat.add_le_add_right (shared_limit_sound v h hn ha).1 _) hs
  obtain ⟨⟨i,c⟩,hi,he⟩ := he
  have small : i.val u * 4 + c + width ≤ size := by
    rcases he with he | ⟨rfl,he⟩
    · have := (extent_sound h al he).1
      simp only [Term.val,Term.eval] at this ⊢
      omega
    · exact (bounded_sound v h al he).1
  rwa [element_at_sound u hi (by omega)]

theorem Clock.env_sound (c : Clock) (u : Input) :
    (c.env (((c.header.map u.rounds).getD 0 % 2^32 + c.ticks) % 2)).holds u := by
  intro x hx
  unfold Clock.env at hx
  split at hx
  · contradiction
  rename_i pc e
  cases List.mem_singleton.mp hx
  simp only [Term.val,Term.eval,Bin.eval,e,Option.map_some,Option.getD_some]
  rw [show 1 = 2^1-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem access_logged {c : Clock} {S m p u path sp t w s r d pc} (v : Valid m p u) (h : Holds u path)
    (hr : Models u s r) (ok : memoryOK m p path sp t w (s d))
    (sub : ∀ x ∈ c.sites pc path sp t w (s d) p (epoch m pc), x ∈ S) :
    LoggedAccess S m u (phaseKey (epoch m pc) (c.count u)) sp (r d) t.bytes w := by
  obtain ⟨k,ok⟩ := Bool.and_eq_true_iff.mp ok
  rw [hr d k]
  unfold LoggedAccess
  split at ok
  · rename_i name x he
    obtain ⟨ng,valid⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨mem,wr,eq,fit,_⟩ := global_bounds v h valid
    rw [ite_eq_right (show ¬ (sp == .shared) = true by cases sp <;> first | decide | contradiction),he,eq]
    refine ⟨name,mem,wr,Nat.le_add_right ..,by omega,fun hw => ?_⟩
    obtain ⟨b,hb,test⟩ := List.any_eq_true.mp valid
    have hn := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).1
    have writable : p.buffers.any (fun b => b.name == name && b.writable) := by
      apply List.any_eq_true.mpr
      exact ⟨b,hb,Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hn,by
        rw [← (buffer_facts v hb).2.2.2.2.1,hn]; exact hw⟩⟩
    rw [he] at sub
    simp only [Clock.sites,ite_self,storeSites,Option.all_some,writable,Bool.or_true,↓reduceIte,List.mem_singleton] at sub
    exact ⟨_,sub _ rfl,rfl,rfl,rfl,u.ghosts,u.rounds,h,Nat.add_sub_cancel_left ..⟩
  · rename_i name x he
    obtain ⟨sh,valid⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨size,mem,fit,eq⟩ := shared_bounds v h valid
    rw [ite_eq_left sh,he,eq]
    rw [he] at sub
    refine ⟨name,size,mem,Nat.le_add_right ..,by omega,?_⟩
    cases enabled : c.enabled
    · simp only [Clock.sites,Clock.count,enabled,Bool.false_eq_true,↓reduceIte,phaseKey] at sub ⊢
      exact ⟨_,sub _ List.mem_cons_self,rfl,rfl,rfl,u.ghosts,u.rounds,h,Nat.add_sub_cancel_left ..⟩
    · simp only [Clock.sites,Clock.count,enabled,↓reduceIte,phaseKey] at sub ⊢
      let n := (c.header.map u.rounds).getD 0 % 2^32 + c.ticks
      have bit : n % 2 ∈ [0,1] := by simp; omega
      refine ⟨_,sub _ (List.mem_map_of_mem bit),rfl,rfl,rfl,u.ghosts,u.rounds,h,?_⟩
      exact (Nat.add_sub_cancel_left ..).trans (plug_val (c.env_sound u) x).symm
  · contradiction

def barriers (m : PtxModule) (es : List Event) := (syncs es).filter (barrier m)

/-- The exact dynamic epoch is the length of the executed barrier prefix.
    Its last PC determines the conservative label used at check time. -/
def phaseAfter (m : PtxModule) (pc : Nat) (pre : List Event) :=
  (barriers m pre).foldl (fun _ q => epoch m (q+1)) (epoch m pc)

theorem phase_step {m u pc r data e dest t}
    (step : advance u pc r data (fetch m pc) = some (e,dest,t)) (pre : List Event) :
    phaseAfter m pc (e :: pre) = phaseAfter m dest pre := by
  have edge := @epoch_edge m pc
  cases hf : fetch m pc <;> rw [hf,advance] at step <;> try contradiction
  all_goals cases Option.some.inj step
  case sync ds =>
    by_cases b : barrier m pc
    · simp [phaseAfter,barriers,syncs,Event.syncPC,b]
    · simp [phaseAfter,barriers,syncs,Event.syncPC,b,edge (dst := pc+1) (by simp [epochEdges,hf,b])]
  case gather =>
    by_cases b : barrier m pc
    · simp [phaseAfter,barriers,syncs,Event.syncPC,b]
    · simp [phaseAfter,barriers,syncs,Event.syncPC,b,edge (dst := pc+1) (by simp [epochEdges,hf])]
  all_goals
    simp only [phaseAfter,barriers,syncs,List.filterMap_cons,Event.syncPC]
    congr 1
    apply edge
    simp [epochEdges,hf]
    <;> grind

/-- The second traversal is conditional on consistency at *actual* read
    events. This prefix relation follows the very same machine steps and
    oracle times as Executes, including repeated visits in loops. -/
inductive Future (m : PtxModule) (u : Input) (data : Oracle) :
    Nat → Nat → Regs → Nat → Nat → Regs → Prop
  | here {k pc r} : Future m u data k pc r k pc r
  | next {k pc r e dest t j q regs}
      (step : advance u pc r (data k) (fetch m pc) = some (e,dest,t))
      (tail : Future m u data (k+1) dest t j q regs) : Future m u data k pc r j q regs

/-- Every actual single-word ld.global.u32 from a read-only allocation
    returns the launch image at that buffer and byte offset, across lanes,
    CTAs and loop iterations. No constraint on shared or writable loads. -/
def ConsistentReads (m : PtxModule) (u : Input) (data : Oracle) (k pc : Nat) (r : Regs) :=
  ∀ {j q regs}, Future m u.real data k pc r j q regs →
    ∀ a d, fetch m q = .mem false .global .u32 a [d] →
    ∀ name off, (u.launch.buf name) ∈ u.launch.buffers → (u.launch.buf name).writable = false →
      regs a = (u.launch.buf name).base + off → off + 4 ≤ (u.launch.buf name).bytes →
      data j d = u.launch.roMem name off

structure Evidence where
  sites : List Site
  immutable : Bool
  splitPhase : Bool := false

def Evidence.start (S : Evidence) (n : Nat) := if S.splitPhase then some n else none

def advanceCount (m : PtxModule) (e : Event) (count : Option Nat) :=
  match e.syncPC with
  | some pc => if barrier m pc then count.map (·+1) else count
  | none => count

theorem clock_step (m : PtxModule) (pc ticks : Nat) (lp : List Loop) (b : Bool) (u : Input)
    (e : Event) (he : e.syncPC = some pc) :
    (clock b lp (tick m pc ticks)).count u = advanceCount m e ((clock b lp ticks).count u) := by
  cases b <;> cases hb : barrier m pc <;>
    simp [advanceCount,he,hb,clock,Clock.count,tick,Nat.add_assoc]

def Good (S : Evidence) (m : PtxModule) (u : Input) (data : Oracle) (k pc : Nat) (r : Regs)
    (goal : List Nat) (count : Option Nat := none) :=
  (S.immutable → ConsistentReads m u data k pc r) →
  ∃ es, Executes m u.real data k pc r es ∧ (∀ e ∈ es, Safe m u.launch e) ∧
    (∀ pre e post, es = pre ++ e :: post → Logged S.sites m u (phaseKey (phaseAfter m pc pre) (count.map (· + (barriers m pre).length))) e) ∧ syncs es = goal

theorem Good.next {S : Evidence} {m u data k pc r e dest t rest goal count}
    (exec : advance u.real pc r (data k) (fetch m pc) = some (e,dest,t))
    (safe : Safe m u.launch e ∧ Logged S.sites m u (phaseKey (epoch m pc) count) e)
    (tail : Good S m u data (k+1) dest t rest (advanceCount m e count))
    (eq : (e.syncPC.toList ++ rest) = goal) : Good S m u data k pc r goal count := by
  intro consistent
  obtain ⟨es,run,h,logs,hs⟩ := tail fun mode _ _ _ steps => consistent mode (.next exec steps)
  refine ⟨_,.next exec run,by simpa [safe.1] using h,?_,?_⟩
  · intro pre ev post at_
    cases pre with
    | nil => cases at_; simpa [phaseAfter,barriers,syncs] using safe.2
    | cons x xs =>
      cases at_
      rw [phase_step exec]
      have log := logs xs ev post rfl
      suffices (count.map (· + (barriers m (e :: xs)).length)) =
          (advanceCount m e count).map (· + (barriers m xs).length) by rwa [this]
      cases h : e.syncPC with
      | none => simp [advanceCount,h,barriers,syncs]
      | some q =>
        cases count <;> cases hb : barrier m q <;>
          simp [advanceCount,h,hb,barriers,syncs] <;> omega
  · rw [← eq,← hs]
    cases e <;> rfl

/-- The rest of the schedule when a lane returns to the header with `r`. -/
def Loop.goal (l : Loop) (again : Cont) (r : Regs) : List Nat :=
  if l.turn then again.turn l.pc (r l.counter) else again.again l.id

def Resume (S : Evidence) (m : PtxModule) (u : Input) (data : Oracle) (lp : List Loop)
    (again : Cont) (n : Nat) :=
  ∀ l ∈ lp, n ≤ l.id ∧ ∀ k r, l.index.val u < r l.counter → l.inv (r l.counter) →
    l.preserves u r → l.cong u (r l.counter) (l.index.val u) →
    Good S m u data k l.pc r (l.goal again r) (S.start (r l.counter))

/-- Universally quantify all unused snapshots, and the counters of all loops
    that are not open. Consequently a new load cannot accidentally inherit a
    bound on a previous register value. -/
def State (S : Evidence) (m : PtxModule) (u : Input) (data : Oracle) (lp : List Loop)
    (again : Cont) (n : Nat) (s : Symbols) (path : Path) (r : Regs) :=
  ∀ (g : Oracle) (ρ : Nat → Nat), (∀ j, n ≤ j → g j = u.ghosts j) →
    (∀ l ∈ lp, ρ l.pc = u.rounds l.pc) →
    let w := {u with ghosts := g, rounds := ρ}
    Models w s r ∧ Holds w path ∧ Resume S m w data lp again n

def bindGhost (u : Input) (n : Nat) (r : Regs) : Input :=
  { u with ghosts := fun j => if j = n then r else u.ghosts j }

theorem State.next {S m u data lp again n s path r t r'}
    (st : State S m u data lp again (n+1) s path r)
    (transfer : ∀ w : Input, w.real = u.real → w.ghosts n = r' → Models w s r → Models w t r') :
    State S m (bindGhost u n r') data lp again n t path r' := by
  intro g ρ hg hρ
  obtain ⟨hm,hp,hr⟩ := st g ρ
    (fun j hj => by rw [hg j (by omega)]; simp [bindGhost,show j ≠ n by omega]) hρ
  refine ⟨transfer _ rfl (by simpa [bindGhost] using hg n (by omega)) hm,hp,?_⟩
  intro l hl
  exact ⟨Nat.le_of_succ_le (hr l hl).1,(hr l hl).2⟩

theorem model_fresh {w s r n ds result} (hg : Input.ghosts w n = overwrite r ds result)
    (hm : Models w s r) : Models w (fresh n s ds) (overwrite r ds result) := by
  intro i
  simp only [fresh,Symbols.read_overwrite,overwrite]
  split
  · rename_i h
    simp only [Term.val,Term.eval,hg,overwrite,h,↓reduceIte,implies_true]
  · exact hm i

theorem model_loaded {w s r n ds result} (hg : Input.ghosts w n = overwrite r ds result)
    (hm : Models w s r) : Models w (loaded n s ds) (overwrite r ds result) := by
  intro i
  simp only [loaded,Symbols.read_overwrite,overwrite]
  split
  · rename_i h
    simp only [Term.val,Term.eval,hg,overwrite,h,↓reduceIte,implies_true]
  · exact hm i

theorem model_record {w s r n d x} (hg : Input.ghosts w n = put r d (x.eval w.real r))
    (hm : Models w s r) : Models w (s.put d (record n s d x)) (put r d (x.eval w.real r)) := by
  simp only [record]
  split
  · exact model_put hm d x
  · intro i
    simp only [Symbols.read_put,put]
    split
    · subst i
      simp [Term.val,Term.eval,hg,put]
    · exact hm i

theorem Report.rebind {S u again goal} {a : Report} (fit : Report.fits S u again goal a)
    (n r) : a.fits S (bindGhost u n r) again goal :=
  ⟨fit.1,fun s hs => (fit.2.1 s hs).trans (Schedule.eval_common (by rfl) _ s),fit.2.2⟩

theorem fits_log {S u again goal} {a : Report} {new} (fit : Report.fits S u again goal (a.log new)) :
    a.fits S u again goal ∧ ∀ s ∈ new, s ∈ S :=
  ⟨⟨fit.1,fit.2.1,fun s h => fit.2.2 s (List.mem_append_right _ h)⟩,
    fun s h => fit.2.2 s (List.mem_append_left _ h)⟩

theorem verdict_bind {α β} {r : Except Refusal α} {f : α → Except Refusal β} {y} :
    (r >>= f) = .ok y ↔ ∃ x, r = .ok x ∧ f x = .ok y := by
  cases r <;> simp [bind,Except.bind]

theorem verdict_map {r : Verdict} {f : Report → Report} {y} :
    (f <$> r) = .ok y ↔ ∃ x, r = .ok x ∧ f x = y := by
  cases r <;> simp [Functor.map,Except.map]

theorem result_ok {x why y} : result x why = .ok y ↔ x = some y := by
  cases x <;> simp [result]

theorem read_ok {candidate x y} : onRead candidate x = .ok y ↔ x = .ok y := by
  cases x with
  | ok => simp [onRead]
  | error e => cases e <;> simp [onRead] <;> split <;> simp

def Sound (S : Evidence) (m : PtxModule) (p : PtxPolicy) (n : Nat) (go : Checker) :=
  ∀ {ticks pc s path lp report}, go ticks pc s path lp = .ok report →
  ∀ {u data k r again goal}, Valid m p u → State S m u data lp again n s path r →
    report.fits S.sites u again goal → Good S m u data k pc r goal ((clock S.splitPhase lp ticks).count u)

theorem Valid.rebind {m p u} (v : Valid m p u) (n r) : Valid m p (bindGhost u n r) :=
  ⟨v.launch,v.cta,v.tid,v.threads,v.shared⟩

theorem Sound.next {S m p n go} (ih : Sound S m p n go) {ticks pc s path lp report}
    (ok : go ticks pc s path lp = .ok report)
    {u data k r again goal} (v : Valid m p u)
    (st : State S m (bindGhost u n r) data lp again n s path r)
    (fit : report.fits S.sites u again goal) : Good S m u data k pc r goal ((clock S.splitPhase lp ticks).count u) :=
  ih ok (u := bindGhost u n r) (v.rebind _ _) st (Report.rebind fit _ _)

theorem State.map {S m u data lp again n s path r t r'}
    (st : State S m u data lp again n s path r)
    (transfer : ∀ w : Input, w.real = u.real → Models w s r → Models w t r') :
    State S m u data lp again n t path r' := by
  intro g ρ hg hρ
  obtain ⟨hm,hp,hr⟩ := st g ρ hg hρ
  exact ⟨transfer _ rfl hm,hp,hr⟩

theorem model_forget {w s r ds result} (hm : Models w s r) :
    Models w (s.overwrite ds fun _ => .top) (overwrite r ds result) := by
  intro i
  simp only [Symbols.read_overwrite,overwrite]
  split
  · intro h; contradiction
  · exact hm i

/-- Every instruction on the chosen arm is executed, and contributes to
    the same safety and dynamic access log as a normal checker step. -/
theorem arm_sound {ticks S m p u data lp again n path stop fuel pc s result k r goal changed nested} {initial : Symbols}
    (ok : arm m p (epochTable m) stop (clock S.splitPhase lp ticks) fuel path nested pc s changed = some result)
    (same : ∀ d, d ∉ changed → s d = initial d)
    (v : Valid m p u) (st : State S m u data lp again n s path r)
    (sub : result.sites ⊆ S.sites)
    (next : ∀ k' r' (regs : Symbols) path', (∀ d, d ∉ result.changed → regs d = initial d) →
      State S m u data lp again n regs path' r' →
      Good S m u data k' stop r' goal ((clock S.splitPhase lp ticks).count u)) : Good S m u data k pc r goal ((clock S.splitPhase lp ticks).count u) := by
  induction fuel generalizing pc s k r result changed path nested with
  | zero =>
    rw [arm] at ok
    split at ok <;> try contradiction
    rename_i eq; subst pc; cases Option.some.inj ok; exact next k r s path same st
  | succ fuel ih =>
    rw [arm] at ok
    split at ok
    · rename_i eq; subst pc; cases Option.some.inj ok; exact next k r s path same st
    cases hf : fetch m pc <;> rw [hf] at ok <;> try contradiction
    case jump dst =>
      exact Good.next (rest := goal) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩) (ih ok same st sub next) rfl
    case branch d yes no =>
      simp only [bind,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨_,test,a,ha,b,hb,ok⟩ := ok
      split at test <;> try contradiction
      rename_i valid
      have known := (Bool.and_eq_true_iff.mp valid).2
      cases Option.some.inj ok
      refine Good.next (rest := goal) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩) ?_ rfl
      split
      · rename_i ht
        refine ih ha same ?_ (fun _ h => sub (List.mem_append_left _ h))
          (fun k' r' regs path' keep => next k' r' regs path' (fun i h => keep i (fun e => h (List.mem_append_left _ e))))
        intro g ρ hg hρ
        obtain ⟨hm,hp,hr⟩ := st g ρ hg hρ
        exact ⟨hm,assume_sound _ _ _ hp (by simpa [← hm _ known] using ht),hr⟩
      · rename_i ht
        refine ih hb same ?_ (fun _ h => sub (List.mem_append_right _ h))
          (fun k' r' regs path' keep => next k' r' regs path' (fun i h => keep i (fun e => h (List.mem_append_right _ e))))
        intro g ρ hg hρ
        obtain ⟨hm,hp,hr⟩ := st g ρ hg hρ
        exact ⟨hm,assume_sound _ _ _ hp (by simpa [← hm _ known] using ht),hr⟩
    case assign d x =>
      dsimp only at ok
      split at ok <;> try contradiction
      refine Good.next (rest := goal) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩)
        (ih ok ?_ (st.map ?_) sub next) rfl
      · intro i hi; simp only [List.mem_cons,not_or] at hi; simpa [put,hi.1] using same i hi.2
      intro w he hm; rw [← he]; exact model_put hm d x
    case forget ds =>
      refine Good.next (rest := goal) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩)
        (ih ok ?_ (st.map fun _ _ hm => model_forget hm) sub next) rfl
      intro i hi; simp only [List.mem_append,not_or] at hi
      simpa [overwrite,hi.1] using same i hi.2
    case mem w sp t a ds =>
      simp only [bind,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨_,safe,tail,got,ok⟩ := ok
      split at safe <;> try contradiction
      rename_i test
      cases Option.some.inj ok
      obtain ⟨hm,h,_⟩ := st u.ghosts u.rounds (by simp) (by simp)
      have facts := accessPath_sound v h (s a)
      refine Good.next (rest := goal) (by rw [hf,advance])
        ⟨memory_sound v facts hm test,
          access_logged v facts hm test (fun _ mem => sub (List.mem_append_left _ mem))⟩
        (ih got ?_ (st.map fun _ _ hd => model_forget hd)
          (fun _ mem => sub (List.mem_append_right _ mem)) next) rfl

      intro i hi; simp only [List.mem_append,not_or] at hi
      simpa [overwrite,hi.1] using same i hi.2

theorem joinRegs_sound {n u r} {s regs : Symbols} {a b : Arm} (hg : Input.ghosts u n = r)
    (same : ∀ d, d ∉ a.changed ++ b.changed → regs d = s d)
    (h : Models u regs r) : Models u (joinRegs n s a b) r := by
  intro d
  simp only [joinRegs,loaded,Symbols.read_overwrite]
  split
  · simp [Term.val,Term.eval,hg]
  · rename_i hd
    rw [← same d (by simpa using hd)]
    exact h d

theorem diamond_sound {S m p n go} (ih : Sound S m p n go)
    {ticks pc} {s : Symbols} {path lp report u data k r again goal d yes no stop a b}
    (hf : fetch m pc = .branch d yes no) (known : (s d).known)
    (arms : diamond m p (epochTable m) s path (s d) yes no (clock S.splitPhase lp ticks) = some (stop,a,b))
    (ok : go ticks stop (joinRegs n s a b) path lp = .ok report)
    (v : Valid m p u) (st : State S m u data lp again (n+1) s path r)
    (fit : (report.log (a.sites ++ b.sites)).fits S.sites u again goal) :
    Good S m u data k pc r goal ((clock S.splitPhase lp ticks).count u) := by
  simp only [diamond,bind,Option.bind_eq_some_iff] at arms
  obtain ⟨_,_,_,ha,_,hb,_,_,arms⟩ := arms
  cases Option.some.inj arms
  obtain ⟨tail,logs⟩ := fits_log fit
  have join {path' k' r'} {regs : Symbols} (same : ∀ d, d ∉ a.changed ++ b.changed → regs d = s d)
      (hs : State S m u data lp again (n+1) regs path' r') :
      Good S m u data k' stop r' goal ((clock S.splitPhase lp ticks).count u) := by
    apply Sound.next ih ok v _ tail
    have joined := hs.next (t := joinRegs n s a b)
      (r' := r') (fun _ _ hg hm => joinRegs_sound hg same hm)
    intro g ρ hg hρ
    obtain ⟨hm,_,res⟩ := joined g ρ hg hρ
    have hp := (st g ρ (fun j hj => by rw [hg j (by omega)]; simp [bindGhost,show j ≠ n by omega]) hρ).2.1
    exact ⟨hm,hp,res⟩
  refine Good.next (rest := goal) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩) ?_ rfl
  split
  · rename_i ht
    refine arm_sound (initial := s) ha (fun _ _ => rfl) v ?_ (fun _ h => logs _ (List.mem_append_left _ h))
      (fun _ _ _ _ same => join (fun d hd => same d (fun h => hd (List.mem_append_left _ h))))
    intro g ρ hg hρ
    obtain ⟨hm,hp,hr⟩ := st g ρ hg hρ
    exact ⟨hm,assume_sound _ _ _ hp (by simpa [← hm _ known] using ht),hr⟩
  · rename_i ht
    refine arm_sound (initial := s) hb (fun _ _ => rfl) v ?_ (fun _ h => logs _ (List.mem_append_right _ h))
      (fun _ _ _ _ same => join (fun d hd => same d (fun h => hd (List.mem_append_right _ h))))
    intro g ρ hg hρ
    obtain ⟨hm,hp,hr⟩ := st g ρ hg hρ
    exact ⟨hm,assume_sound _ _ _ hp (by simpa [← hm _ known] using ht),hr⟩

theorem inspect_sound {S m p n budget go} (ih : ∀ b, Sound S m p n (go b)) {ticks pc s path lp report}
    (ok : inspect m p (epochTable m) S.immutable S.splitPhase n budget go ticks pc s path lp (fetch m pc) = .ok report)
    {u data k r again goal} (v : Valid m p u) (st : State S m u data lp again (n+1) s path r)
    (fit : report.fits S.sites u again goal) : Good S m u data k pc r goal ((clock S.splitPhase lp ticks).count u) := by
  obtain ⟨hr,h,_⟩ := st u.ghosts u.rounds (by simp) (by simp)
  cases hf : fetch m pc <;> rw [hf,inspect] at ok
  case fault => contradiction
  case ret =>
    cases Except.ok.inj ok
    intro _
    exact ⟨[],.ret hf,by simp,by simp,(fit.2.1 _ rfl).symm⟩
  case assign d x =>
    refine Good.next (rest := goal) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩)
      (Sound.next (ih _) ok v (st.next ?_) fit) rfl
    intro w he hg hm
    rw [← he] at hg ⊢
    exact model_record hg hm
  case forget ds =>
    exact Good.next (rest := goal) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩)
      (Sound.next (ih _) ok v (st.next fun _ _ hg hm => model_fresh hg hm) fit) rfl
  case jump dest =>
    exact Good.next (rest := goal) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩)
      (Sound.next (ih _) ok v (st.next fun _ _ _ hm => hm) fit) rfl
  case gather a ds =>
    split at ok <;> try contradiction
    rename_i safe
    have hm : memoryOK m p path .shared .v4_u32 false (s a) := by simpa using safe
    simp only [verdict_bind,result_ok,pure,Except.pure,Except.ok.injEq] at ok
    obtain ⟨rep,ha,tail,hp,rfl⟩ := ok
    obtain ⟨fit,sub⟩ := fits_log fit
    obtain ⟨tail,eq,ft⟩ := sync_sound hp fit
    exact Good.next (e := .gather pc (r a)) (rest := tail) (by rw [hf,advance])
      ⟨memory_sound v h hr hm,access_logged v h hr hm sub⟩
      (by rw [← clock_step _ pc _ _ _ _ _ rfl]; exact Sound.next (ih _) ha v (st.next fun _ _ hg he => model_loaded hg he) ft) eq.symm
  case mem w sp t a ds =>
    split at ok <;> try contradiction
    rename_i hm
    obtain ⟨rep,got,rfl⟩ := verdict_map.mp (read_ok.mp ok)
    obtain ⟨fit,sub⟩ := fits_log fit
    have h := accessPath_sound v h (s a)
    intro consistent
    refine Good.next (rest := goal) (by rw [hf,advance])
      ⟨memory_sound v h hr hm,access_logged v h hr hm sub⟩
      (Sound.next (ih _) got v (st.next ?_) fit) rfl consistent
    intro z he hg model
    unfold afterMemory
    split
    · rename_i mode
      split
      · rename_i d name off addr
        split
        · rename_i test
          simp only [uniformSource,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,Bool.not_eq_true'] at test
          obtain ⟨_,b,hb,eq,readonly⟩ := test
          subst name
          have known := (Bool.and_eq_true_iff.mp hm).1
          rw [addr] at hm h
          have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hm).2).2
          obtain ⟨mem,_,bound,within,_⟩ := global_bounds v h valid
          have actual : r a = (u.launch.buf b.name).base + off.val u := by rw [hr a known,addr,bound]
          have value := consistent mode .here a d hf b.name (off.val u) mem
            ((buffer_facts v hb).2.2.2.2.1.trans readonly) actual within
          have launch : z.launch = u.launch := (congrArg Input.launch he : z.real.launch = u.real.launch)
          intro i
          by_cases e : i = d
          · subst i
            -- Even under fresh ghost bindings the address term denotes
            -- the actual machine register, including at a loop backedge.
            simp only [Symbols.read_put,overwrite,show [d].contains d = true by simp,↓reduceIte]
            split
            · rename_i lit
              rw [show off.val u = off.literalValue from literal_val lit _ _] at value
              simpa [Term.val,Term.eval,Term.known,launch,Launch.roMem,Term.literalValue] using value
            · intro _
              change data k d = z.launch.roMem b.name ((s a).val z - (z.launch.buf b.name).base)
              rw [launch,← model a known,actual,Nat.add_sub_cancel_left]
              exact value
          · simpa [put,overwrite,e,Ne.symm e] using model i
        · exact model_loaded hg model
      · exact model_loaded hg model
    · exact model_loaded hg model
  case atomic op d a x y =>
    split at ok <;> try contradiction
    rename_i hm
    exact Good.next (rest := goal) (by rw [hf,advance]) ⟨atomic_sound v h hr hm,trivial⟩
      (Sound.next (ih _) ok v (st.next fun _ _ hg he => model_loaded hg he) fit) rfl
  case divide t d x y rem =>
    split at ok <;> try contradiction
    rename_i hd
    refine Good.next (rest := goal) (by rw [hf,advance]; rfl) ⟨div_sound hr h hd,trivial⟩
      (Sound.next (ih _) ok v (st.next ?_) fit) rfl
    intro w he hg hm
    rw [← he] at hg ⊢
    by_cases ht : (t == PtxType.u32) = true <;> simp only [ht,↓reduceIte] at hg ⊢
    · exact model_record (x := .bin (if rem then .rem32 else .div32) x y) hg hm
    · exact model_fresh hg hm
  case sync ds =>
    simp only [verdict_bind,result_ok] at ok
    obtain ⟨a,ha,hp⟩ := ok
    obtain ⟨tail,eq,ft⟩ := sync_sound hp fit
    exact Good.next (e := .sync pc) (rest := tail) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩)
      (by rw [← clock_step _ pc _ _ _ _ _ rfl]; exact Sound.next (ih _) ha v (st.next fun _ _ hg hm => model_fresh hg hm) ft) eq.symm
  case branch d yes no =>
    split at ok <;> try contradiction
    rename_i test
    have known : (s d).known := by simpa using test
    split at ok
    · rename_i lit
      have eq : r d = (s d).literalValue := (hr _ known).trans (literal_val lit _ _)
      exact Good.next (rest := goal) (by rw [hf,advance,eq]) (by exact ⟨trivial,trivial⟩)
        (Sound.next (ih _) ok v (st.next fun _ _ _ hm => hm) fit) rfl
    split at ok
    · rename_i stop a b arms
      obtain ⟨tail,ht,rfl⟩ := verdict_map.mp (read_ok.mp ok)
      split at arms <;> try contradiction
      exact diamond_sound (ih _) hf known arms ht v st fit
    simp only [verdict_bind,result_ok] at ok
    obtain ⟨a,ha,b,hb,hm⟩ := ok
    obtain ⟨fa,fb⟩ := merge_sound hm fit
    have st' := st.next (t := s) (r' := r) fun _ _ _ hm => hm
    refine Good.next (rest := goal) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩) ?_ rfl
    split
    · rename_i ht
      refine Sound.next (ih _) ha v ?_ (fa ((hr _ known) ▸ ht))
      intro g ρ hg hρ
      obtain ⟨hg',hp,hres⟩ := st' g ρ hg hρ
      exact ⟨hg',assume_sound _ _ _ hp (by simpa [← hg' _ known] using ht),hres⟩
    · rename_i ht
      refine Sound.next (ih _) hb v ?_ (fb (by rw [← hr _ known]; simpa using ht))
      intro g ρ hg hρ
      obtain ⟨hg',hp,hres⟩ := st' g ρ hg hρ
      exact ⟨hg',assume_sound _ _ _ hp (by simpa [← hg' _ known] using ht),hres⟩

theorem index_eval {l : Loop} {w : Input} {r : Regs} (hg : w.ghosts l.id = r)
    (ht : l.turn → w.rounds l.pc = r l.counter) (hi : l.inv (r l.counter)) :
    l.index.val w = r l.counter := by
  unfold Loop.index
  split
  · rename_i h
    exact (congrArg (· % 2^32) (ht h)).trans (Nat.mod_eq_of_lt hi.1)
  split
  · rename_i hv
    have := hi.2 hv
    unfold IndexOK at this
    simp [Term.val,Term.eval,hg]
    omega
  · exact (congrArg (fun f : Regs => f l.counter % 2^32) hg).trans (Nat.mod_eq_of_lt hi.1)

/-- One arrival at the header with the registers `regs`. The body may assume
    the header's symbols and facts. It must hand any later arrival back to
    `resume`, and every return to an outer loop to the outer continuation. -/
theorem header_state {S m p} {l : Loop} {u data r again next lp path s} {ρ : Nat → Nat} {regs : Regs}
    (v : Valid m p u) (st : State S m u data lp again (l.id+1) s path r) (entry : l.entryOK s)
    (hi : l.inv (regs l.counter)) (hcong : l.cong u (regs l.counter) (r l.counter))
    (kept : ∀ d ∈ l.keep, regs d = r d) (outer : ∀ o ∈ lp, ρ o.pc = u.rounds o.pc)
    (count : l.turn → ρ l.pc = regs l.counter)
    (others : ∀ o ∈ lp, l.id < o.id → ∀ r', o.goal next r' = o.goal again r')
    (resume : ∀ k (regs' : Regs), regs l.counter < regs' l.counter → l.inv (regs' l.counter) →
      l.cong u (regs' l.counter) (r l.counter) → (∀ d ∈ l.keep, regs' d = r d) →
      Good S m u data k l.pc regs' (l.goal next regs') (S.start (regs' l.counter))) :
    State S m (bindGhost {u with rounds := ρ} l.id regs) data (l :: lp) next l.id l.header
      (l.facts ++ path) regs := by
  intro g σ hg hσ
  have snap : g l.id = regs := by simpa [bindGhost] using hg l.id (by omega)
  have turned : l.turn → σ l.pc = regs l.counter := fun h => (hσ l (by simp)).trans (count h)
  obtain ⟨hm,hp,back⟩ := st g σ (fun j hj => by
      rw [hg j (by omega)]; simp [bindGhost,show j ≠ l.id by omega])
    fun o ho => (hσ o (List.mem_cons_of_mem _ ho)).trans (outer o ho)
  let w : Input := {u with ghosts := g, rounds := σ}
  have vi : Valid m p w := ⟨v.launch,v.cta,v.tid,v.threads,v.shared⟩
  obtain ⟨preserved,start,first,fixed,_⟩ := entry_sound vi hm entry
  have idx := index_eval (w := w) snap turned hi
  refine ⟨?_,?_,?_⟩
  · intro d
    simp only [Loop.header,Symbols.read_put,Symbols.read_overwrite,Symbols.read_base]
    split
    · subst d; exact fun _ => idx.symm
    · split
      · rename_i hd
        have hd' := List.contains_iff_mem.mp hd
        exact fun _ => (kept d hd').trans (preserved d hd')
      · exact fun _ => (congrFun snap d).symm
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · unfold Loop.facts at hx
      split at hx
      · contradiction
      · rename_i M hM
        cases List.mem_singleton.mp hx
        have e := hcong M hM
        rw [← const_val (fixed M hM) (u := w) (v := u) rfl,first,← idx] at e
        have small := start.1
        rw [first] at small
        have := hi.1
        rw [← idx] at this
        have eq : l.index.val w % 2^32 % (M.val w % 2^32) =
            (l.saved l.counter).val w % 2^32 % (M.val w % 2^32) := by
          rw [Nat.mod_eq_of_lt this,Nat.mod_eq_of_lt small,e]
        exact Nat.ne_of_gt (Nat.lt_of_lt_of_eq Nat.zero_lt_one (ite_eq_left eq).symm)
    · exact hp x hx
  · intro other mem
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨Nat.le_refl _,fun k' regs' lt hi' hk hc => ?_⟩
      refine resume k' regs' (idx ▸ lt) hi' (fun M hM => ?_) fun d hd =>
        (hk d hd).trans (preserved d hd).symm
      have e := hc M hM
      have f := const_val (fixed M hM) (u := w) (v := u) rfl
      exact (f ▸ e).trans ((congrArg (· % _) idx).trans (hcong M hM))
    · obtain ⟨hge,hr⟩ := back other mem
      refine ⟨by omega,fun k' regs' lt hi' hk hc => ?_⟩
      rw [others other mem (by omega)]
      exact hr k' regs' lt hi' hk hc

/-- Returning to an inner header decreases its own rank. A return to an
    outer header must instead discharge the outer continuation unchanged. -/
theorem loop_sound {ticks S m p go} {l : Loop} (ih : Sound S m p l.id go) {dest report closed path lp}
    (hf : fetch m l.pc = .jump dest) (ok : go 0 dest l.header (l.facts ++ path) (l :: lp) = .ok report)
    (hc : closeLoop l report = some closed) (new : lp.find? (·.pc == l.pc) = none)
    {u data k r again goal s} (v : Valid m p u)
    (st : State S m u data lp again (l.id+1) s path r) (entry : l.entryOK s)
    (ec : (clock S.splitPhase lp ticks).entry l)
    (fit : closed.fits S.sites u again goal) :
    Good S m u data k l.pc r goal ((clock S.splitPhase lp ticks).count u) := by
  obtain ⟨_,start,first,_,uni⟩ := entry_sound v (st u.ghosts u.rounds (by simp) (by simp)).1 entry
  have startCount : (clock S.splitPhase lp ticks).count u = S.start (r l.counter) := by
    cases h : S.splitPhase
    · simp [Evidence.start,h,clock,Clock.count]
    simp [clock,Clock.entry,h] at ec
    obtain ⟨⟨⟨rfl,rfl⟩,_⟩,he⟩ := ec
    simp [clock,Clock.count,Evidence.start,h,first,he,Term.val,Term.eval]
  rw [startCount]
  have apart : ∀ o ∈ lp, o.pc ≠ l.pc := by simpa using new
  unfold closeLoop at hc
  split at hc
  · -- All lanes are in the same round, whose counter selects the schedule.
    rename_i ht
    simp only [bind,guard,pure,Option.bind_eq_some_iff] at hc
    obtain ⟨_,hb,body,hout,he⟩ := hc
    cases Option.some.inj he
    replace hb : report.back = [] := by
      cases e : report.back with
      | nil => rfl
      | cons => simp [e] at hb
    let F : (Nat → List Nat) → Nat → List Nat := fun next i => body.eval (u.turn l.pc i)
      fun q j => if q = l.pc then next j else again.turn q j
    have whole : goal = turns F (r l.counter) := by
      rw [fit.2.1 _ rfl,Schedule.eval,uniform_val (uni ht),first]
    rw [whole]
    suffices run : ∀ regs : Regs, l.inv (regs l.counter) → l.cong u (regs l.counter) (r l.counter) →
        (∀ d ∈ l.keep, regs d = r d) → ∀ k, Good S m u data k l.pc regs (turns F (regs l.counter)) (S.start (regs l.counter)) by
      exact run r start (fun _ _ => rfl) (by simp) k
    intro regs
    induction regs using (measure (fun regs : Regs => 2^32 - regs l.counter)).wf.induction with
    | h regs recur =>
      intro hi hcong kept k
      let next : Cont := ⟨again.again,fun q j => if q = l.pc then
        (if regs l.counter < j ∧ j < 2^32 then turns F j else []) else again.turn q j⟩
      rw [turns]
      refine Good.next (rest := _) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩) ?_ rfl
      have count : S.start (regs l.counter) =
          (clock S.splitPhase (l :: lp) 0).count (u.turn l.pc (regs l.counter)) := by
        simp [Evidence.start,clock,Clock.count,Input.turn,Nat.mod_eq_of_lt hi.1]
      change Good _ _ _ _ _ _ _ _ (S.start (regs l.counter))
      rw [count]
      refine ih ok (u := bindGhost (u.turn l.pc (regs l.counter)) l.id regs) (again := next)
        ⟨v.launch,v.cta,v.tid,v.threads,v.shared⟩ ?_ ?_
      · refine header_state v st entry hi hcong kept (fun o ho => by simp [apart o ho])
          (fun _ => by simp) (fun o ho _ r' => ?_) fun k' regs' lt hi' hc' hk => ?_
        · simp [Loop.goal,next,apart o ho]
        · have := hi'.1
          simp only [Loop.goal,ht,next,↓reduceIte,lt,this,and_self]
          exact recur regs' (by change 2^32 - _ < 2^32 - _; omega) hi' hc' hk k'
      · refine ⟨by simp [hb],fun s hs => ?_,fit.2.2⟩
        cases hout.symm.trans hs
        exact Schedule.eval_common (by rfl) _ _
  · -- Lanes may leave after different rounds, so no round synchronizes.
    rename_i ht
    cases Option.some.inj hc
    let next : Cont := ⟨fun id => if id = l.id then goal else again.again id,again.turn⟩
    have fits : report.fits S.sites u next goal := by
      refine ⟨fun id hid => ?_,fit.2⟩
      simp only [next]
      split
      · rfl
      · exact fit.1 id (by simp [*])
    suffices run : ∀ regs : Regs, l.inv (regs l.counter) → l.cong u (regs l.counter) (r l.counter) →
        (∀ d ∈ l.keep, regs d = r d) → ∀ k, Good S m u data k l.pc regs goal (S.start (regs l.counter)) by
      exact run r start (fun _ _ => rfl) (by simp) k
    intro regs
    induction regs using (measure (fun regs : Regs => 2^32 - regs l.counter)).wf.induction with
    | h regs recur =>
      intro hi hcong kept k
      refine Good.next (rest := goal) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩)
        ?_ rfl
      have off : S.splitPhase = false := by
        cases he : S.splitPhase
        · rfl
        simp [Clock.entry,clock,he,ht] at ec
      have count : S.start (regs l.counter) = (clock S.splitPhase (l :: lp) 0).count u := by
        simp [off,Evidence.start,clock,Clock.count]
      change Good _ _ _ _ _ _ _ _ (S.start (regs l.counter))
      rw [count]
      refine Sound.next ih ok v ?_ fits
      refine header_state (ρ := u.rounds) v st entry hi hcong kept (fun _ _ => rfl)
        (fun h => absurd h ht) (fun o _ ho r' => ?_) fun k' regs' lt hi' hc' hk => ?_
      · simp [Loop.goal,next,show o.id ≠ l.id by omega]
      · have := hi'.1
        simp only [Loop.goal,ht,next,↓reduceIte,Bool.false_eq_true]
        exact recur regs' (by change 2^32 - _ < 2^32 - _; omega) hi' hc' hk k'

theorem check_sound (S m p n budget) : Sound S m p n (checkWith ⟨m,p,epochTable m,S.immutable,S.splitPhase,loopHints m⟩ n budget) := by
  induction n generalizing budget with
  | zero => intro ticks pc s path lp report h; contradiction
  | succ n ih =>
    intro ticks pc s path lp report ok u data k r again goal v st fit
    rw [checkWith] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok
    · rename_i l eq
      split at ok <;> try contradiction
      rename_i hk
      have valid : l.backOK p path s := by simpa using hk
      split at ok <;> try contradiction
      rename_i bc
      cases Except.ok.inj ok
      obtain ⟨hm,h,resume⟩ := st u.ghosts u.rounds (by simp) (by simp)
      obtain ⟨keep,lt,hi,hc,shared⟩ := back_sound v hm h valid
      have he : l.pc = pc := by simpa using List.find?_some eq
      have back : goal = l.goal again r := by
        unfold Loop.returned at fit
        unfold Loop.goal
        split at fit <;> rename_i ht <;> simp only [ht,↓reduceIte,Bool.false_eq_true]
        · rw [fit.2.1 _ rfl,Schedule.eval,shared ht]
        · exact fit.1 l.id (by simp)
      have count : (clock S.splitPhase lp ticks).count u = S.start (r l.counter) := by
        cases flag : S.splitPhase
        · simp [Evidence.start,flag,clock,Clock.count]
        simp only [clock,Clock.back,flag,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at bc
        obtain ⟨⟨⟨head,rfl⟩,turn⟩,step⟩ := bc
        have known := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1).1).2
        have val := congrArg (Term.val u) step
        rw [narrow_val,← hm _ known,Nat.mod_eq_of_lt hi.1] at val
        simp [clock,Clock.count,Evidence.start,flag,head]
        simp only [Loop.index,turn,↓reduceIte,Term.val,Term.eval,Bin.eval] at val lt
        omega
      rw [back,count,← he]
      exact (resume l (List.mem_of_find?_eq_some eq)).2 k r lt hi keep hc
    · rename_i none_
      replace none_ := Option.eq_none_iff_forall_ne_some.mpr none_
      split at ok
      · rename_i l hs
        split at ok <;> try contradiction
        rename_i dest hf
        split at ok <;> try contradiction
        rename_i entry
        simp only [Bool.and_eq_true,beq_iff_eq] at entry
        obtain ⟨⟨rfl,rfl⟩,entry⟩ := entry
        split at ok <;> try contradiction
        rename_i ec
        obtain ⟨rep,hrep,closed⟩ := verdict_bind.mp ok
        exact loop_sound (ih _) hf hrep (result_ok.mp closed) none_ v st entry ec fit
      · exact inspect_sound ih ok v st fit

end MallowCert.Ptx
