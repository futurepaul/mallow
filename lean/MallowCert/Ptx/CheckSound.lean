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

theorem access_logged {S m p u path sp t w s r d pc} (v : Valid m p u) (h : Holds u path)
    (hr : Models u s r) (ok : memoryOK m p path sp t w (s d))
    (sub : ∀ x ∈ storeSites pc path sp t w (s d) (some p) (epoch m pc), x ∈ S) :
    LoggedAccess S m u (epoch m pc) sp (r d) t.bytes w := by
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
    simp only [storeSites,Option.all_some,writable,Bool.or_true,↓reduceIte,List.mem_singleton] at sub
    exact ⟨_,sub _ rfl,rfl,rfl,rfl,u.ghosts,u.rounds,h,Nat.add_sub_cancel_left ..⟩
  · rename_i name x he
    obtain ⟨sh,valid⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨size,mem,fit,eq⟩ := shared_bounds v h valid
    rw [ite_eq_left sh,he,eq]
    rw [he] at sub
    exact ⟨name,size,mem,Nat.le_add_right ..,by omega,_,sub _ List.mem_cons_self,
      rfl,rfl,rfl,u.ghosts,u.rounds,h,Nat.add_sub_cancel_left ..⟩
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

def Good (S : List Site) (m : PtxModule) (u : Input) (data : Oracle) (k pc : Nat) (r : Regs)
    (goal : List Nat) :=
  ∃ es, Executes m u.real data k pc r es ∧ (∀ e ∈ es, Safe m u.launch e) ∧
    (∀ pre e post, es = pre ++ e :: post → Logged S m u (phaseAfter m pc pre) e) ∧ syncs es = goal

theorem Good.next {S m u data k pc r e dest t rest goal}
    (exec : advance u.real pc r (data k) (fetch m pc) = some (e,dest,t))
    (safe : Safe m u.launch e ∧ Logged S m u (epoch m pc) e) (tail : Good S m u data (k+1) dest t rest)
    (eq : (e.syncPC.toList ++ rest) = goal) : Good S m u data k pc r goal := by
  obtain ⟨es,run,h,logs,hs⟩ := tail
  refine ⟨_,.next exec run,by simpa [safe.1] using h,?_,?_⟩
  · intro pre ev post at_
    cases pre with
    | nil => cases at_; exact safe.2
    | cons x xs =>
      cases at_
      rw [phase_step exec]
      exact logs _ _ _ rfl
  · rw [← eq,← hs]
    cases e <;> rfl

/-- The rest of the schedule when a lane returns to the header with `r`. -/
def Loop.goal (l : Loop) (again : Cont) (r : Regs) : List Nat :=
  if l.turn then again.turn l.pc (r l.counter) else again.again l.id

def Resume (S : List Site) (m : PtxModule) (u : Input) (data : Oracle) (lp : List Loop)
    (again : Cont) (n : Nat) :=
  ∀ l ∈ lp, n ≤ l.id ∧ ∀ k r, l.index.val u < r l.counter → l.inv (r l.counter) →
    l.preserves u r → l.cong u (r l.counter) (l.index.val u) →
    Good S m u data k l.pc r (l.goal again r)

/-- Universally quantify all unused snapshots, and the counters of all loops
    that are not open. Consequently a new load cannot accidentally inherit a
    bound on a previous register value. -/
def State (S : List Site) (m : PtxModule) (u : Input) (data : Oracle) (lp : List Loop)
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
  unfold fresh overwrite
  split
  · rename_i h
    simp only [Term.val,Term.eval,hg,overwrite,h,↓reduceIte,implies_true]
  · exact hm i

theorem model_loaded {w s r n ds result} (hg : Input.ghosts w n = overwrite r ds result)
    (hm : Models w s r) : Models w (loaded n s ds) (overwrite r ds result) := by
  intro i
  unfold loaded overwrite
  split
  · rename_i h
    simp only [Term.val,Term.eval,hg,overwrite,h,↓reduceIte,implies_true]
  · exact hm i

theorem model_record {w s r n d x} (hg : Input.ghosts w n = put r d (x.eval w.real r))
    (hm : Models w s r) : Models w (put s d (record n s d x)) (put r d (x.eval w.real r)) := by
  simp only [record]
  split
  · exact model_put hm d x
  · intro i
    unfold put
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

def Sound (S : List Site) (m : PtxModule) (p : PtxPolicy) (n : Nat) (go : Checker) :=
  ∀ {pc s path lp report}, go pc s path lp = some report →
  ∀ {u data k r again goal}, Valid m p u → State S m u data lp again n s path r →
    report.fits S u again goal → Good S m u data k pc r goal

theorem Valid.rebind {m p u} (v : Valid m p u) (n r) : Valid m p (bindGhost u n r) :=
  ⟨v.launch,v.cta,v.tid,v.threads,v.shared⟩

theorem Sound.next {S m p n go} (ih : Sound S m p n go) {pc s path lp report}
    (ok : go pc s path lp = some report)
    {u data k r again goal} (v : Valid m p u)
    (st : State S m (bindGhost u n r) data lp again n s path r)
    (fit : report.fits S u again goal) : Good S m u data k pc r goal :=
  ih ok (u := bindGhost u n r) (v.rebind _ _) st (Report.rebind fit _ _)

theorem inspect_sound {S m p n budget go} (ih : ∀ b, Sound S m p n (go b)) {pc s path lp report}
    (ok : inspect m p (epochTable m) n budget go pc s path lp (fetch m pc) = some report)
    {u data k r again goal} (v : Valid m p u) (st : State S m u data lp again (n+1) s path r)
    (fit : report.fits S u again goal) : Good S m u data k pc r goal := by
  obtain ⟨hr,h,_⟩ := st u.ghosts u.rounds (by simp) (by simp)
  cases hf : fetch m pc <;> rw [hf,inspect] at ok
  case fault => contradiction
  case ret =>
    cases Option.some.inj ok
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
    simp only [bind,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,safe,rep,ha,tail,hp,ok⟩ := ok
    cases Option.some.inj ok
    obtain ⟨fit,sub⟩ := fits_log fit
    split at safe <;> try contradiction
    rename_i hm
    obtain ⟨tail,eq,ft⟩ := sync_sound hp fit
    exact Good.next (e := .gather pc (r a)) (rest := tail) (by rw [hf,advance])
      ⟨memory_sound v h hr hm,access_logged v h hr hm sub⟩
      (Sound.next (ih _) ha v (st.next fun _ _ hg he => model_loaded hg he) ft) eq.symm
  case mem w sp t a ds =>
    split at ok <;> try contradiction
    rename_i hm
    obtain ⟨rep,got,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨fit,sub⟩ := fits_log fit
    have h := accessPath_sound v h (s a)
    exact Good.next (rest := goal) (by rw [hf,advance])
      ⟨memory_sound v h hr hm,access_logged v h hr hm sub⟩
      (Sound.next (ih _) got v (st.next fun _ _ hg he => model_loaded hg he) fit) rfl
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
    simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,ha,hp⟩ := ok
    obtain ⟨tail,eq,ft⟩ := sync_sound hp fit
    exact Good.next (e := .sync pc) (rest := tail) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩)
      (Sound.next (ih _) ha v (st.next fun _ _ hg hm => model_fresh hg hm) ft) eq.symm
  case branch d yes no =>
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨known,a,ha,b,hb,hm⟩ := ok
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
      Good S m u data k l.pc regs' (l.goal next regs')) :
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
    unfold Loop.header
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
theorem loop_sound {S m p go} {l : Loop} (ih : Sound S m p l.id go) {dest report closed path lp}
    (hf : fetch m l.pc = .jump dest) (ok : go dest l.header (l.facts ++ path) (l :: lp) = some report)
    (hc : closeLoop l report = some closed) (new : lp.find? (·.pc == l.pc) = none)
    {u data k r again goal s} (v : Valid m p u)
    (st : State S m u data lp again (l.id+1) s path r) (entry : l.entryOK s)
    (fit : closed.fits S u again goal) : Good S m u data k l.pc r goal := by
  obtain ⟨_,start,first,_,uni⟩ := entry_sound v (st u.ghosts u.rounds (by simp) (by simp)).1 entry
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
        (∀ d ∈ l.keep, regs d = r d) → ∀ k, Good S m u data k l.pc regs (turns F (regs l.counter)) by
      exact run r start (fun _ _ => rfl) (by simp) k
    intro regs
    induction regs using (measure (fun regs : Regs => 2^32 - regs l.counter)).wf.induction with
    | h regs recur =>
      intro hi hcong kept k
      let next : Cont := ⟨again.again,fun q j => if q = l.pc then
        (if regs l.counter < j ∧ j < 2^32 then turns F j else []) else again.turn q j⟩
      rw [turns]
      refine Good.next (rest := _) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩) ?_ rfl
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
    have fits : report.fits S u next goal := by
      refine ⟨fun id hid => ?_,fit.2⟩
      simp only [next]
      split
      · rfl
      · exact fit.1 id (by simp [*])
    suffices run : ∀ regs : Regs, l.inv (regs l.counter) → l.cong u (regs l.counter) (r l.counter) →
        (∀ d ∈ l.keep, regs d = r d) → ∀ k, Good S m u data k l.pc regs goal by
      exact run r start (fun _ _ => rfl) (by simp) k
    intro regs
    induction regs using (measure (fun regs : Regs => 2^32 - regs l.counter)).wf.induction with
    | h regs recur =>
      intro hi hcong kept k
      refine Good.next (rest := goal) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩)
        (Sound.next ih ok v ?_ fits) rfl
      refine header_state (ρ := u.rounds) v st entry hi hcong kept (fun _ _ => rfl)
        (fun h => absurd h ht) (fun o _ ho r' => ?_) fun k' regs' lt hi' hc' hk => ?_
      · simp [Loop.goal,next,show o.id ≠ l.id by omega]
      · have := hi'.1
        simp only [Loop.goal,ht,next,↓reduceIte,Bool.false_eq_true]
        exact recur regs' (by change 2^32 - _ < 2^32 - _; omega) hi' hc' hk k'

theorem check_sound (S m p n budget) : Sound S m p n (checkWith m p (epochTable m) n budget) := by
  induction n generalizing budget with
  | zero => intro pc s path lp report h; contradiction
  | succ n ih =>
    intro pc s path lp report ok u data k r again goal v st fit
    rw [checkWith] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok
    · rename_i l eq
      split at ok <;> try contradiction
      rename_i hk
      cases Option.some.inj ok
      obtain ⟨hm,h,resume⟩ := st u.ghosts u.rounds (by simp) (by simp)
      obtain ⟨keep,lt,hi,hc,shared⟩ := back_sound v hm h hk
      have he : l.pc = pc := by simpa using List.find?_some eq
      have back : goal = l.goal again r := by
        unfold Loop.returned at fit
        unfold Loop.goal
        split at fit <;> rename_i ht <;> simp only [ht,↓reduceIte,Bool.false_eq_true]
        · rw [fit.2.1 _ rfl,Schedule.eval,shared ht]
        · exact fit.1 l.id (by simp)
      rw [back,← he]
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
        obtain ⟨rep,hrep,closed⟩ := Option.bind_eq_some_iff.mp ok
        exact loop_sound (ih _) hf hrep closed none_ v st entry fit
      · exact inspect_sound ih ok v st fit

end MallowCert.Ptx
