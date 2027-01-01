import MallowCert.Ptx.CheckSound
import MallowCert.Ptx.RaceFree

/-! Machine progress, access disjointness and synchronization.

`ptx_certify_sound` and `ptx_warp_sound` lift the per-lane execution proof to the machine.
`race_sound` and `race_static_sound` cover concrete launches and bounded grids respectively.
-/

namespace MallowCert.Ptx

/-- Each PC occurrence is reached by every lane, in order, before return.
    Equality of counts alone would permit distinct static barrier sites. -/
def Invariant {n} (m : PtxModule) (a : Launch) (s : PtxMachine n) : Prop :=
  (∀ i, ∀ e ∈ s.remaining i, Safe m a e) ∧
  ∀ i j, syncs (s.remaining i) = syncs (s.remaining j)

theorem preserved {n} {m : PtxModule} {a : Launch} {s t : PtxMachine n}
    (h : Invariant m a s) (st : Step s t) : Invariant m a t := by
  obtain ⟨safe,uniform⟩ := h
  cases st with
  | localStep i e tail data head localOnly =>
    have eq : syncs tail = syncs (s.remaining i) := by simp [head, syncs, localOnly]
    constructor
    · intro j ev he
      simp only at he
      split at he
      · subst j; apply safe i; rw [head]; exact List.mem_cons_of_mem _ he
      · exact safe j ev he
    · intro j k
      simp only
      split <;> split <;> (try rw [eq]) <;> apply uniform
  | rendezvous pc heads tails all same =>
    constructor
    · intro j ev he
      apply safe j
      rw [all j]
      exact List.mem_cons_of_mem _ he
    · intro j k
      have hjk := uniform j k
      simpa [all, syncs, same] using hjk

/-- If anyone is still active there is an enabled local step or a unanimous
    rendezvous. An early return opposite a pending barrier is impossible. -/
theorem progress {n} {m : PtxModule} {a : Launch} {s : PtxMachine n}
    (h : Invariant m a s) :
    (∀ i, s.active i = false) ∨ ∃ t, Step s t := by
  classical
  by_cases localReady : ∃ i e tail, s.remaining i = e :: tail ∧ e.syncPC = none
  · obtain ⟨i,e,tail,hd,he⟩ := localReady
    exact .inr ⟨_,.localStep i e tail (fun _index => 0) hd he⟩
  have ready : ∀ i, s.remaining i = [] ∨
      ∃ e pc tail, s.remaining i = e :: tail ∧ e.syncPC = some pc := by
    intro i
    cases hd : s.remaining i with
    | nil => exact .inl rfl
    | cons e tail =>
      cases he : e.syncPC with
      | none => exact False.elim (localReady ⟨i,e,tail,hd,he⟩)
      | some pc => exact .inr ⟨e,pc,tail,rfl,he⟩
  by_cases done : ∀ i, s.remaining i = []
  · exact .inl (by simp [PtxMachine.active, done])
  right
  obtain ⟨i,hi⟩ := Classical.not_forall.mp done
  obtain ⟨e,pc,tail,hd,he⟩ := (ready i).resolve_left hi
  have meet (j) : ∃ f rest, s.remaining j = f :: rest ∧ f.syncPC = some pc := by
    have eq := h.2 i j
    rcases ready j with hj | ⟨f,pc',tail',hj,hf⟩
    · simp [hd,hj,syncs,he] at eq
    · simp [hd,hj,syncs,he,hf] at eq
      exact ⟨f,tail',hj,by rw [hf,eq.1]⟩
  obtain ⟨heads,meet⟩ := Classical.axiomOfChoice meet
  obtain ⟨tails,meet⟩ := Classical.axiomOfChoice meet
  exact ⟨_,.rendezvous pc heads tails (fun j => (meet j).1) fun j => (meet j).2⟩

def work {n} (s : PtxMachine n) : Nat :=
  ((List.finRange n).map fun i => (s.remaining i).length).sum

private theorem sum_decreases {n} (f g : Fin n → Nat) (le : ∀ i, f i ≤ g i)
    (i : Fin n) (lt : f i < g i) (is : List (Fin n)) :
    (is.map f).sum ≤ (is.map g).sum ∧ (i ∈ is → (is.map f).sum < (is.map g).sum) := by
  induction is with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    have := le j
    refine ⟨by omega, ?_⟩
    rintro (rfl | h)
    · omega
    · have := ih.2 h
      omega

/-- Even an adversarial scheduler cannot postpone a barrier forever. -/
theorem work_decreases {n} (hn : 0 < n) {s t : PtxMachine n} (st : Step s t) :
    work t < work s := by
  have decreases : (∀ i, (t.remaining i).length ≤ (s.remaining i).length) ∧
      ∃ i, (t.remaining i).length < (s.remaining i).length := by
    cases st with
    | localStep i e tail data head localOnly =>
      constructor
      · intro j
        simp only
        split
        · subst j; simp [head]
        · exact Nat.le_refl _
      · exact ⟨i,by simp [head]⟩
    | rendezvous pc heads tails all same =>
      exact ⟨by simp [all],⟨0,hn⟩,by simp [all]⟩
  obtain ⟨le,i,lt⟩ := decreases
  exact (sum_decreases _ _ le i lt _).2 (List.mem_finRange i)

inductive Reach {n} (s : PtxMachine n) : PtxMachine n → Prop where
  | initial : Reach s s
  | next {t u} : Reach s t → Step t u → Reach s u

theorem reachable_safe {n} {m : PtxModule} {a : Launch} {s t : PtxMachine n}
    (init : Invariant m a s) (r : Reach s t) : Invariant m a t := by
  induction r with
  | initial => exact init
  | next _ st ih => exact preserved ih st

def laneInput (a : Launch) (cta : Nat) (i : Fin n) : Input := ⟨a,cta,i.val,fun _ _ => 0,fun _ => 0⟩

theorem explore_threads {m p rep} (ok : explore m p = some rep) :
    0 < m.threads ∧ m.threads ≤ 1024 := by
  simp [explore,guard,Option.bind_eq_some_iff] at ok
  have hs := ok.1
  apply Classical.byContradiction
  intro bad
  simp [structureOK,structureIssue,bad] at hs

/-- Recover the clock selected by proof search, without rerunning the
    traversal in the executable checker. -/
def usesClock (m : PtxModule) (p : PtxPolicy) :=
  tryClock m && (runCheck m p (needsCoherence m p) true).toOption.isSome

theorem verdict_some {x : Verdict} {r} : x.toOption = some r ↔ x = .ok r := by
  cases x <;> simp [Except.toOption]

theorem chosen_ok {m p rep} (ok : (chosen m p).toOption = some rep) :
    runCheck m p (needsCoherence m p) (usesClock m p) = .ok rep := by
  have mode : chosen m p = traversal m p (needsCoherence m p) := by
    unfold chosen needsCoherence
    cases h : traversal m p false with
    | ok => simp [h]
    | error e => cases e <;> simp [h]
  rw [mode,verdict_some] at ok
  unfold usesClock
  unfold traversal at ok
  split at ok
  · rename_i on
    cases h : runCheck m p (needsCoherence m p) true with
    | ok => simpa [on,Except.toOption,h] using (show runCheck m p (needsCoherence m p) true = .ok rep by
        simpa [h] using ok)
    | error e => cases e <;> simp [on,Except.toOption,h] at ok ⊢ <;> assumption
  · rename_i off; simpa [off] using ok

theorem lane_sound {m p rep plan} (ok : explore m p = some rep) (hout : rep.out = some plan)
    {u} (v : Valid m p u) (data : Oracle) (r : Regs) :
    Good ⟨rep.sites,needsCoherence m p,usesClock m p⟩ m u data 0 0 r (plan.eval u fun _ _ => [])
      (if usesClock m p then some 0 else none) := by
  simp [explore,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,hgo,hb⟩ := ok
  exact check_sound ⟨rep.sites,needsCoherence m p,usesClock m p⟩ m p _ _ (chosen_ok hgo) v
    (again := ⟨fun _ => [],fun _ _ => []⟩)
    (by simp [State,Models,Term.known,Holds,Resume]) (by simp [Report.fits,hb,hout])

theorem executes_unique {m u data k pc r xs ys}
    (a : Executes m u data k pc r xs) (b : Executes m u data k pc r ys) : xs = ys := by
  induction a generalizing ys with
  | ret h =>
    cases b with
    | ret => rfl
    | next h' _ => simp [h,advance] at h'
  | next h _ ih =>
    cases b with
    | ret h' => simp [h',advance] at h
    | next h' tail =>
      rw [h] at h'
      cases Option.some.inj h'
      exact congrArg _ (ih tail)

open Core (AccessKind AccessSpace)
open Core.RaceFree (Apart)

/-- Only an execution checked by the coherent traversal requires an
    immutable image. This condition is vacuous in the ordinary pass. -/
def ReadContract (ro : Bool) (m : PtxModule) (u : Input) (data : Oracle) (r : Regs) :=
  ro → ConsistentReads m u data 0 0 r

/-- Traces of any two different invocations in a dispatch. Reads
    of immutable inputs need no log, since layout separates them from every
    writable buffer. The first access can be either the read or the write. -/
def GlobalRaceFree (m : PtxModule) (a : Launch) (except : List String) (ro := false) : Prop :=
  ∀ (c₁ c₂ : Nat) (t₁ t₂ : Fin m.threads), c₁ < a.blocks → c₂ < a.blocks → (c₁,t₁) ≠ (c₂,t₂) →
  ∀ (d₁ d₂ : Oracle) (r₁ r₂ : Regs) (es₁ es₂ : List Event),
    ReadContract ro m (laneInput a c₁ t₁) d₁ r₁ → ReadContract ro m (laneInput a c₂ t₂) d₂ r₂ →
    Executes m (laneInput a c₁ t₁) d₁ 0 0 r₁ es₁ → Executes m (laneInput a c₂ t₂) d₂ 0 0 r₂ es₂ →
  ∀ sp₁ sp₂ x₁ x₂ ty₁ ty₂ w₁ w₂,
    .access sp₁ x₁ ty₁ w₁ ∈ es₁ → .access sp₂ x₂ ty₂ w₂ ∈ es₂ →
    sp₁ ≠ .shared → sp₂ ≠ .shared → (w₁ = true ∨ w₂ = true) →
    (∀ n ∈ except, ¬ ((a.buf n).base ≤ x₁ ∧ x₁ + ty₁.bytes ≤ (a.buf n).base + (a.buf n).bytes)) →
    Apart x₁ ty₁.bytes x₂ ty₂.bytes

def SharedAccess : Event → Nat → Nat → Bool → Prop
  | .access .shared addr ty w, x, width, write => x = addr ∧ width = ty.bytes ∧ write = w
  | .gather _ addr, x, width, write => x = addr ∧ width = 16 ∧ write = false
  | _, _, _, _ => False

/-- The machine admits arbitrary symbol bases (even all zero). For physical
    byte disjointness, distinct shared symbols must occupy disjoint storage. -/
def SharedLayout (m : PtxModule) (a : Launch) : Prop :=
  ∀ n i, (n,i) ∈ m.shared → ∀ k j, (k,j) ∈ m.shared → n ≠ k →
    Apart (a.sharedBase n) i (a.sharedBase k) j

/-- Dynamic occurrences are indexed by the exact count of preceding
    bar.sync instructions, including all earlier loop iterations. -/
def SharedRaceFree (m : PtxModule) (a : Launch) (ro := false) : Prop :=
  ∀ (c : Nat) (t₁ t₂ : Fin m.threads), c < a.blocks → t₁ ≠ t₂ →
  ∀ (d₁ d₂ : Oracle) (r₁ r₂ : Regs) (pre₁ pre₂ : List Event) (e₁ e₂ : Event) (post₁ post₂ : List Event),
    ReadContract ro m (laneInput a c t₁) d₁ r₁ → ReadContract ro m (laneInput a c t₂) d₂ r₂ →
    Executes m (laneInput a c t₁) d₁ 0 0 r₁ (pre₁ ++ e₁ :: post₁) →
    Executes m (laneInput a c t₂) d₂ 0 0 r₂ (pre₂ ++ e₂ :: post₂) →
    (barriers m pre₁).length = (barriers m pre₂).length →
  ∀ x y i j w z, SharedAccess e₁ x i w → SharedAccess e₂ y j z → (w = true ∨ z = true) →
    Apart x i y j ∨ ∃ n k l r, n ≠ k ∧ (n,l) ∈ m.shared ∧ (k,r) ∈ m.shared ∧
      a.sharedBase n ≤ x ∧ x+i ≤ a.sharedBase n+l ∧ a.sharedBase k ≤ y ∧ y+j ≤ a.sharedBase k+r

theorem SharedRaceFree.physical {m a} (h : SharedRaceFree m a) (layout : SharedLayout m a)
    {c t₁ t₂} (hc : c < a.blocks) (ne : t₁ ≠ t₂) {d₁ d₂ r₁ r₂ pre₁ pre₂ e₁ e₂ post₁ post₂}
    (r : Executes m (laneInput a c (t₁ : Fin m.threads)) d₁ 0 0 r₁ (pre₁ ++ e₁ :: post₁))
    (s : Executes m (laneInput a c (t₂ : Fin m.threads)) d₂ 0 0 r₂ (pre₂ ++ e₂ :: post₂))
    (phase : (barriers m pre₁).length = (barriers m pre₂).length)
    {x y i j w z} (hx : SharedAccess e₁ x i w) (hy : SharedAccess e₂ y j z)
    (conflict : w = true ∨ z = true) : Apart x i y j := by
  rcases h _ _ _ hc ne _ _ _ _ _ _ _ _ _ _ (by simp [ReadContract]) (by simp [ReadContract]) r s phase _ _ _ _ _ _ hx hy conflict with
    apart | ⟨n,k,l,r,diff,hn,hk,_,_,_,_⟩
  · exact apart
  · have := layout n l hn k r hk diff
    unfold Apart at *
    omega

/-- Kept as the PTL1 interface name. This includes both read-write and
    write-write conflicts, globally and in each workgroup epoch. -/
def WriteRaceFree (m : PtxModule) (a : Launch) (except : List String) (ro := false) : Prop :=
  GlobalRaceFree m a except ro ∧ SharedRaceFree m a ro

theorem buf_name (a : Launch) (n : String) : (a.buf n).name = n := by
  unfold Launch.buf
  cases h : a.buffers.find? (·.name == n) with
  | none => rfl
  | some b => simpa using List.find?_some h

theorem certify_analyze {m p} (ok : certify m p) : (analyze m p).isSome := by
  obtain ⟨rep,hx,ok⟩ := (Option.any_eq_true ..).mp ok
  simp only [analyze,hx,Option.bind_some]
  exact (Bool.and_eq_true_iff.mp ok).1

theorem analyzed {m p} (cert : (analyze m p).isSome) : (explore m p).any (·.out.isSome) := by
  obtain ⟨plan,h⟩ := Option.isSome_iff_exists.mp cert
  obtain ⟨rep,hx,hout⟩ := Option.bind_eq_some_iff.mp h
  exact (Option.any_eq_true ..).mpr ⟨rep,hx,by simp [hout]⟩

theorem lanes_small {m p} (cert : (analyze m p).isSome) : m.threads ≤ 2^31 := by
  obtain ⟨rep,hx,_⟩ := (Option.any_eq_true ..).mp (analyzed cert)
  have := (explore_threads hx).2
  omega

theorem grid_small {p a} (launch : launchOK p a) : a.blocks ≤ 2^31 := by
  simp only [launchOK,Bool.and_eq_true,decide_eq_true_eq] at launch
  omega

def RaceProof (m : PtxModule) (p : PtxPolicy) (a : Launch) :=
  raceOK m p a ∨ ∃ grid, a.blocks ≤ grid ∧ raceStatic m p grid

theorem group_disjoint {m p a} (cert : (analyze m p).isSome) (launch : launchOK p a)
    (race : RaceProof m p a)
    {u v : Input} (lu : u.launch = a) (lv : v.launch = a) (cu : u.cta < a.blocks) (cv : v.cta < a.blocks)
    (tu : u.tid < m.threads) (tv : v.tid < m.threads)
    {s t : Site} (hs : s ∈ tracked m p) (ht : t ∈ tracked m p) (same : s.space = t.space)
    (ne : s.space.distinct (u.cta,u.tid) (v.cta,v.tid)) (conflict : s.kind.conflicts t.kind)
    (pu : Holds u s.path) (pv : Holds v t.path) (sw : 0 < s.width) (tw : 0 < t.width) :
    Apart (s.offset.val u) s.width (t.offset.val v) t.width := by
  have ms : s ∈ (tracked m p).filter (·.space == s.space) := by simp [hs]
  have mt : t ∈ (tracked m p).filter (·.space == s.space) := by simp [ht,same]
  have cta : s.space.localOnly → u.cta = v.cta := by
    intro h
    simp [Core.AccessSpace.distinct,h] at ne
    exact ne.1
  rcases race with race | ⟨grid,fits,race⟩
  · unfold raceOK raceOn at race
    have checked := Core.RaceFree.groups_sound race hs ht same conflict
    have ms' := List.mem_filter.mpr ⟨ms,possible_of_holds lu pu⟩
    have mt' := List.mem_filter.mpr ⟨mt,possible_of_holds lv pv⟩
    rcases Bool.or_eq_true_iff.mp checked with ok | ok
    · exact linear_sound ok ms' mt' ⟨lu ▸ atLaunch_sound a,cu,tu,grid_small launch,lanes_small cert⟩
        ⟨lv ▸ atLaunch_sound a,cv,tv,grid_small launch,lanes_small cert⟩
        (lu.trans lv.symm) pu pv (Core.AccessSpace.ne ne) cta conflict sw tw
    · exact listed_sound ok ms' mt' lu lv cu cv tu tv ne conflict pu pv
  · obtain ⟨small,race⟩ := Bool.and_eq_true_iff.mp race
    have checked := Core.RaceFree.groups_sound race hs ht same conflict
    exact linear_sound checked ms mt
      ⟨atCompile_sound _,Nat.lt_of_lt_of_le cu fits,tu,of_decide_eq_true small,lanes_small cert⟩
      ⟨atCompile_sound _,Nat.lt_of_lt_of_le cv fits,tv,of_decide_eq_true small,lanes_small cert⟩
      (lu.trans lv.symm) pu pv (Core.AccessSpace.ne ne) cta conflict sw tw

theorem hits_disjoint {m p a} (cert : (analyze m p).isSome) (launch : launchOK p a)
    (race : RaceProof m p a) {sp : AccessSpace} {c d} {u v : Fin m.threads}
    (cu : c < a.blocks) (cv : d < a.blocks)
    (ne : sp.distinct (c,u.val) (d,v.val))
    {x y i j w z} (conflict : w = true ∨ z = true) (pos : 0 < i) (pos' : 0 < j)
    (s : ∃ s ∈ stores m p, s.hits (laneInput a c u) sp (.ofWrite w) x i)
    (t : ∃ t ∈ stores m p, t.hits (laneInput a d v) sp (.ofWrite z) y j) :
    Apart x i y j := by
  obtain ⟨s,ms,hs⟩ := s
  obtain ⟨t,mt,ht⟩ := t
  obtain ⟨s,ms,ss,ks,ws,g,ρ,ps,es⟩ := summarize_hits ms hs
  obtain ⟨t,mt,st,kt,wt,g',ρ',pt,et⟩ := summarize_hits mt ht
  rw [es,et,← ws,← wt]
  apply group_disjoint cert launch race (u := {laneInput a c u with ghosts := g, rounds := ρ})
    (v := {laneInput a d v with ghosts := g', rounds := ρ'}) rfl rfl cu cv u.isLt v.isLt
    ms mt (ss.trans st.symm) _ _ ps pt (by omega) (by omega)
  · rw [ss]; exact ne
  · rw [ks,kt,AccessKind.conflicts_iff]
    simpa [AccessKind.ofWrite] using conflict

/-- Translate an exact dynamic barrier count to its static class. The
    filter excludes warp collectives, including matrix row loads. -/
def Schedule.label (plan : Schedule) (m : PtxModule) (u : Input) (n : Nat) (splitPhase := false) :=
  phaseKey ((((plan.eval u fun _ _ => []).filter (barrier m)).take n).foldl
    (fun _ q => epoch m (q+1)) (epoch m 0)) (if splitPhase then some n else none)

theorem Schedule.label_common {u v : Input} (same : common u = common v) (plan : Schedule) (m n) {splitPhase} :
    plan.label m u n splitPhase = plan.label m v n splitPhase := by
  simp only [label,Schedule.eval_common same]

/-- Every occurrence in every execution has a matching site, indexed for
    shared memory by the exact number of barriers that precede the access.
    This includes repeated visits to the same PC across loop iterations. -/
theorem execution_logged {m p rep plan u data r es} (ok : explore m p = some rep)
    (hout : rep.out = some plan) (v : Valid m p u)
    (reads : ReadContract (needsCoherence m p) m u data r) (run : Executes m u.real data 0 0 r es) :
    ∀ pre e post, es = pre ++ e :: post →
      Logged (stores m p) m u (plan.label m u (barriers m pre).length (usesClock m p)) e := by
  obtain ⟨es',run',_,log,schedule⟩ := lane_sound ok hout v data r reads
  rw [executes_unique run run']
  intro pre e post eq
  have pref : ((plan.eval u fun _ _ => []).filter (barrier m)).take (barriers m pre).length =
      barriers m pre := by
    rw [← schedule,eq]
    simp [syncs,barriers]
  specialize log pre e post eq
  cases flag : usesClock m p <;>
    simpa [Schedule.label,pref,phaseAfter,stores,ok,flag] using log

theorem shared_log {S m u phase e x i w} (log : Logged S m u phase e) (access : SharedAccess e x i w) :
    0 < i ∧ LoggedAccess S m u phase .shared x i w := by
  cases e with
  | access sp addr ty write =>
    cases sp <;> try contradiction
    obtain ⟨rfl,rfl,rfl⟩ := access
    exact ⟨by cases ty <;> decide,log⟩
  | gather =>
    obtain ⟨rfl,rfl,rfl⟩ := access
    exact ⟨by decide,log⟩
  | _ => contradiction

theorem access_disjoint {m p a} (cert : (analyze m p).isSome) (launch : launchOK p a)
    (race : RaceProof m p a)
    (shared : ∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64) :
    WriteRaceFree m a [] (needsCoherence m p) := by
  obtain ⟨rep,hx,hout⟩ := (Option.any_eq_true ..).mp (analyzed cert)
  obtain ⟨plan,hout⟩ := Option.isSome_iff_exists.mp hout
  have logs (c) (t : Fin m.threads) (hc : c < a.blocks) (d r es)
      (reads : ReadContract (needsCoherence m p) m (laneInput a c t) d r)
      (run : Executes m (laneInput a c t) d 0 0 r es) :
      ∀ pre e post, es = pre ++ e :: post →
        Logged (stores m p) m (laneInput a c t)
          (plan.label m (laneInput a c t) (barriers m pre).length (usesClock m p)) e :=
    execution_logged hx hout (u := laneInput a c t) ⟨launch,hc,t.isLt,(explore_threads hx).2,shared⟩ reads run
  constructor
  · intro c d u v cu cv ne d₁ d₂ r₁ r₂ xs ys read₁ read₂ rx ry sp sq x y i j w z ex ey gx gy conflict out
    obtain ⟨pre,e,eq⟩ := List.append_of_mem ex
    obtain ⟨pre',e',eq'⟩ := List.append_of_mem ey
    have lx := logs c u cu _ _ _ read₁ rx _ _ _ eq
    have ly := logs d v cv _ _ _ read₂ ry _ _ _ eq'
    have ng {s : Space} (h : s ≠ .shared) : (s == .shared) = false := by
      cases s <;> first | rfl | contradiction
    simp only [Logged,LoggedAccess,ng gx,ng gy,Bool.false_eq_true,↓reduceIte,laneInput] at lx ly
    obtain ⟨n,hn,wn,bx,fx,lx⟩ := lx
    obtain ⟨k,hk,wk,by_,fy,ly⟩ := ly
    have wr := conflict.imp wn wk
    by_cases same : n = k
    · subst k
      have hw := wr.elim id id
      have pos (t : PtxType) : 0 < t.bytes := by cases t <;> decide
      have dis := hits_disjoint cert launch race (sp := .global n) (u := u) (v := v) cu cv
        (fun eq => ne (by simpa [Fin.ext_iff] using eq)) conflict (pos i) (pos j) (lx hw) (ly hw)
      unfold Apart at *
      omega
    · have lay : layout a.buffers := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp launch).1).1 |>
        fun h => (Bool.and_eq_true_iff.mp h).2
      have := physical_disjoint lay hn hk (by rwa [buf_name,buf_name]) wr
      unfold Apart
      omega
  · intro c u v hc ne d₁ d₂ r₁ r₂ pre pre' e e' post post' read₁ read₂ rx ry count x y i j w z ex ey conflict
    obtain ⟨pos,lx⟩ := shared_log (logs c u hc _ _ _ read₁ rx _ _ _ rfl) ex
    obtain ⟨pos',ly⟩ := shared_log (logs c v hc _ _ _ read₂ ry _ _ _ rfl) ey
    rw [← count,Schedule.label_common (u := laneInput a c v) (v := laneInput a c u) rfl] at ly
    simp only [LoggedAccess,show (Space.shared == Space.shared) = true from rfl,↓reduceIte,laneInput] at lx ly
    obtain ⟨n,l,hn,bx,fx,lx⟩ := lx
    obtain ⟨k,r,hk,by_,fy,ly⟩ := ly
    by_cases eq : n = k
    · subst k
      have dis := hits_disjoint cert launch race (sp := .shared n (plan.label m (laneInput a c u) (barriers m pre).length (usesClock m p)))
        (u := u) (v := v) hc hc ⟨rfl,fun h => ne (Fin.ext h)⟩ conflict pos pos' lx ly
      left
      unfold Apart at *
      omega
    · exact .inr ⟨n,k,l,r,eq,hn,hk,bx,fx,by_,fy⟩

theorem race_sound {m p a} (cert : (analyze m p).isSome) (launch : launchOK p a) (race : raceOK m p a)
    (shared : ∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64) :
    WriteRaceFree m a [] (needsCoherence m p) :=
  access_disjoint cert launch (.inl race) shared

theorem race_static_sound {m p a grid} (cert : (analyze m p).isSome) (launch : launchOK p a)
    (race : raceStatic m p grid) (fits : a.blocks ≤ grid)
    (shared : ∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64) :
    WriteRaceFree m a [] (needsCoherence m p) :=
  access_disjoint cert launch (.inr ⟨grid,fits,race⟩) shared

/-- The launch itself was checked. There are no omitted output buffers and
    no atomic instructions whose writes would lie outside `WriteRaceFree`. -/
theorem certifyLaunch_sound {m p a} (ok : certifyLaunch m p a) :
    certify m p ∧ launchOK p a ∧ raceOK m p a ∧
    (∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64) ∧
    (∀ op d addr args, PtxInsn.atom op d addr args ∉ m.code) ∧ WriteRaceFree m a [] := by
  simp only [certifyLaunch,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨⟨⟨launch,sh⟩,ordinary⟩,rep,hx,⟨⟨mode,out⟩,free⟩,race⟩ := ok
  have shared : ∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64 := by
    intro name size mem
    simpa using List.all_eq_true.mp sh _ mem
  have cert : certify m p := (Option.any_eq_true ..).mpr ⟨rep,hx,Bool.and_eq_true_iff.mpr ⟨out,Bool.or_eq_true_iff.mpr (.inl free)⟩⟩
  have checked : raceOK m p a := by simpa [raceOK,tracked,stores,hx] using race
  refine ⟨cert,launch,checked,shared,?_,?_⟩
  · intro op d addr args mem
    have := List.all_eq_true.mp ordinary (.atom op d addr args) (by simpa using mem)
    contradiction
  · simpa [show needsCoherence m p = false by simpa using mode] using race_sound (certify_analyze cert) launch checked shared

theorem uncovered_sound {m p sites todo launches}
    (sub : ∀ s ∈ todo, s ∈ sites) (ok : uncovered m p sites launches todo = none) :
    ∀ s ∈ todo, ∃ t ∈ sites, t.goal = s.goal ∧ ∃ a, launchOK p a ∧ t.feasible m a ∧ raceOn m p a sites := by
  induction launches generalizing todo with
  | nil =>
    cases todo with
    | nil => simp
    | cons => contradiction
  | cons a rest ih =>
    rw [uncovered] at ok
    split at ok
    · rename_i empty; simp [List.isEmpty_iff.mp empty]
    dsimp only at ok
    split at ok
    · rename_i checked
      obtain ⟨⟨_,launch⟩,race⟩ := by simpa only [Bool.and_eq_true] using checked
      intro s hs
      by_cases hit : s.goal ∈ reachedGoals m a todo
      · obtain ⟨t,mem,ht⟩ := List.any_eq_true.mp (List.mem_filter.mp hit).2
        obtain ⟨eq,reach⟩ := Bool.and_eq_true_iff.mp ht
        exact ⟨t,sub t mem,beq_iff_eq.mp eq,a,launch,reach,race⟩
      · exact ih (fun t ht => sub _ (List.mem_filter.mp ht).1) ok s (by simp [hs,hit])
    · exact ih sub ok

/-- A store indexed by loaded data needs no candidate launch. For every
    non-wrapping grid, its bytes are apart from every other invocation's
    logged accesses to the same allocation, for arbitrary load snapshots. -/
theorem certify_scatter_disjoint {m p} (ok : certify m p) (ordinary : stripProof m p = false)
    {a} (launch : launchOK p a) (fits : a.blocks*m.threads ≤ 2^32)
    {s t : Site} (ms : s ∈ tracked m p) (mt : t ∈ tracked m p)
    (data : s.scattered) (write : s.kind = .write) (same : s.space = t.space)
    {u v : Input} (lu : u.launch = a) (lv : v.launch = a) (cu : u.cta < a.blocks)
    (cv : v.cta < a.blocks) (tu : u.tid < m.threads) (tv : v.tid < m.threads)
    (ne : s.space.distinct (u.cta,u.tid) (v.cta,v.tid))
    (pu : Holds u s.path) (pv : Holds v t.path) (sw : 0 < s.width) (tw : 0 < t.width) :
    Apart (s.offset.val u) s.width (t.offset.val v) t.width := by
  have lanes := lanes_small (certify_analyze ok)
  obtain ⟨rep,hx,ok⟩ := (Option.any_eq_true ..).mp ok
  have free := Option.isNone_iff_eq_none.mp ((Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).resolve_right (by simp [ordinary]))
  have eq : summarize rep.sites = tracked m p := by simp [tracked,stores,hx]
  rw [eq,raceIssue] at free
  split at free <;> try contradiction
  rename_i clean
  have test := List.find?_eq_none.mp clean s ms
  simp only [write,data,beq_self_eq_true,Bool.true_and,Bool.not_eq_true] at test
  have grid := Nat.le_min.mpr ⟨grid_small launch,
    ((Nat.le_div_iff_mul_le (show 0 < m.threads by omega)).mpr fits)⟩
  exact linear_sound (by simpa using test :
      linear ⟨atCompile,nonWrappingGrid m,m.threads⟩ p
        ((tracked m p).filter (·.space == s.space)) s.space.localOnly)
    (by simp [ms]) (by simp [mt,same])
    ⟨atCompile_sound _,Nat.lt_of_lt_of_le cu grid,tu,Nat.min_le_left ..,lanes⟩
    ⟨atCompile_sound _,Nat.lt_of_lt_of_le cv grid,tv,Nat.min_le_left ..,lanes⟩
    (lu.trans lv.symm) pu pv (Core.AccessSpace.ne ne)
    (fun h => by simp [Core.AccessSpace.distinct,h] at ne; exact ne.1)
    (by simp [Core.AccessKind.conflicts_iff,write]) sw tw

/-- Shared accesses in the immutable pass use the same dynamic barrier
    count and conflict rule as SharedRaceFree. -/
def CoherentShared (m : PtxModule) (a : Launch) : Prop :=
  ∀ (c : Nat) (t₁ t₂ : Fin m.threads), c < a.blocks → t₁ ≠ t₂ →
  ∀ (d₁ d₂ : Oracle) (r₁ r₂ : Regs) (pre₁ pre₂ : List Event) (e₁ e₂ : Event) (post₁ post₂ : List Event),
    ConsistentReads m (laneInput a c t₁) d₁ 0 0 r₁ → ConsistentReads m (laneInput a c t₂) d₂ 0 0 r₂ →
    Executes m (laneInput a c t₁) d₁ 0 0 r₁ (pre₁ ++ e₁ :: post₁) →
    Executes m (laneInput a c t₂) d₂ 0 0 r₂ (pre₂ ++ e₂ :: post₂) →
    (barriers m pre₁).length = (barriers m pre₂).length →
  ∀ x y i j w z, SharedAccess e₁ x i w → SharedAccess e₂ y j z → (w = true ∨ z = true) →
    Apart x i y j ∨ ∃ n k l r, n ≠ k ∧ (n,l) ∈ m.shared ∧ (k,r) ∈ m.shared ∧
      a.sharedBase n ≤ x ∧ x+i ≤ a.sharedBase n+l ∧ a.sharedBase k ≤ y ∧ y+j ≤ a.sharedBase k+r

/-- All conflicting accesses for a single immutable image, across the
    entire dispatch range. Mutable loads still have arbitrary results. -/
def StripFree (m : PtxModule) (p : PtxPolicy) : Prop :=
  (∀ op d addr args, PtxInsn.atom op d addr args ∉ m.code) ∧
  ∀ (a : Launch), launchOK p a →
    (∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64) →
  CoherentShared m a ∧
  (∀ (c₁ c₂ : Nat) (t₁ t₂ : Fin m.threads), c₁ < a.blocks → c₂ < a.blocks → (c₁,t₁) ≠ (c₂,t₂) →
  ∀ (d₁ d₂ : Oracle) (r₁ r₂ : Regs) (es₁ es₂ : List Event),
    ConsistentReads m (laneInput a c₁ t₁) d₁ 0 0 r₁ → ConsistentReads m (laneInput a c₂ t₂) d₂ 0 0 r₂ →
    Executes m (laneInput a c₁ t₁) d₁ 0 0 r₁ es₁ → Executes m (laneInput a c₂ t₂) d₂ 0 0 r₂ es₂ →
  ∀ sp₁ sp₂ x₁ x₂ ty₁ ty₂ w₁ w₂,
    .access sp₁ x₁ ty₁ w₁ ∈ es₁ → .access sp₂ x₂ ty₂ w₂ ∈ es₂ →
    sp₁ ≠ .shared → sp₂ ≠ .shared → (w₁ = true ∨ w₂ = true) → Apart x₁ ty₁.bytes x₂ ty₂.bytes)

theorem stripProof_sound {m p} (ok : stripProof m p) : StripFree m p := by
  simp only [stripProof,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,List.isEmpty_iff,
    Option.isSome_iff_exists,List.all_eq_true] at ok
  obtain ⟨⟨size,ordinary⟩,rep,hgo,⟨back,plan,hout⟩,groups⟩ := ok
  refine ⟨fun op d addr args mem => ?_,?_⟩
  · have := ordinary (.atom op d addr args) (by simpa using mem)
    contradiction
  intro a launch shared
  have apart {sp : AccessSpace} {c d} {u v : Fin m.threads}
      (cu : c < a.blocks) (cv : d < a.blocks) (ne : sp.distinct (c,u.val) (d,v.val))
      {x y i j w z} (conflict : w = true ∨ z = true) (pos : 0 < i) (pos' : 0 < j)
      (s : ∃ s ∈ rep.sites, s.hits (laneInput a c u) sp (.ofWrite w) x i)
      (t : ∃ t ∈ rep.sites, t.hits (laneInput a d v) sp (.ofWrite z) y j) :
      Apart x i y j := by
    obtain ⟨s,ms,ss,ks,ws,g,ρ,ps,es⟩ := s
    obtain ⟨t,mt,st,kt,wt,g',ρ',pt,et⟩ := t
    have conf : s.kind.conflicts t.kind := by
      rw [ks,kt,AccessKind.conflicts_iff]
      simpa [AccessKind.ofWrite] using conflict
    have group := Core.RaceFree.groups_sound groups ms mt (ss.trans st.symm) conf
    rw [es,et,← ws,← wt]
    have grid := grid_small launch
    apply coherentGroup_sound (u := {laneInput a c u with ghosts := g, rounds := ρ})
      (v := {laneInput a d v with ghosts := g', rounds := ρ'}) group
      (by simp [ms]) (by simp [mt,st,ss])
      ⟨atCompile_sound _,Nat.lt_of_lt_of_le cu grid,u.isLt,Nat.le_refl _,by dsimp; omega⟩
      ⟨atCompile_sound _,Nat.lt_of_lt_of_le cv grid,v.isLt,Nat.le_refl _,by dsimp; omega⟩
      rfl ps pt (AccessSpace.ne ne) _ conf (by omega) (by omega)
    intro h
    rw [ss] at h
    simp [AccessSpace.distinct,h] at ne
    exact ne.1
  have logs (g) (t : Fin m.threads) (hc : g < a.blocks) (data r es)
      (consistent : ConsistentReads m (laneInput a g t) data 0 0 r)
      (run : Executes m (laneInput a g t) data 0 0 r es) :
      ∀ pre e post, es = pre ++ e :: post →
        Logged rep.sites m (laneInput a g t) (plan.label m (laneInput a g t) (barriers m pre).length) e := by
    have valid : Valid m p (laneInput a g t) := ⟨launch,hc,t.isLt,size,shared⟩
    obtain ⟨events,ran,_,logged,schedule⟩ := check_sound ⟨rep.sites,true,false⟩ m p _ _ (verdict_some.mp hgo) valid
      (data := data) (r := r) (k := 0) (again := ⟨fun _ => [],fun _ _ => []⟩)
      (goal := plan.eval (laneInput a g t) fun _ _ => [])
      (by simp [State,Models,Term.known,Holds,Resume]) (by simp [Report.fits,back,hout])
      (fun _ => consistent)
    rw [executes_unique run ran]
    intro pre e post eq
    have pref : ((plan.eval (laneInput a g t) fun _ _ => []).filter (barrier m)).take
        (barriers m pre).length = barriers m pre := by
      rw [← schedule,eq]
      simp [syncs,barriers]
    simpa [Schedule.label,pref,phaseAfter,Clock.count,clock] using logged pre e post eq
  constructor
  · intro c u v hc ne d₁ d₂ r₁ r₂ pre pre' e e' post post' coherent₁ coherent₂ rx ry count x y i j w z ex ey conflict
    obtain ⟨pos,lx⟩ := shared_log (logs c u hc _ _ _ coherent₁ rx _ _ _ rfl) ex
    obtain ⟨pos',ly⟩ := shared_log (logs c v hc _ _ _ coherent₂ ry _ _ _ rfl) ey
    rw [← count,Schedule.label_common (u := laneInput a c v) (v := laneInput a c u) rfl] at ly
    simp only [LoggedAccess,show (Space.shared == Space.shared) = true from rfl,↓reduceIte,laneInput] at lx ly
    obtain ⟨n,l,hn,bx,fx,lx⟩ := lx
    obtain ⟨k,r,hk,by_,fy,ly⟩ := ly
    by_cases eq : n = k
    · subst k
      have dis := apart (sp := .shared n (plan.label m (laneInput a c u) (barriers m pre).length))
        (u := u) (v := v) hc hc ⟨rfl,fun h => ne (Fin.ext h)⟩ conflict pos pos' lx ly
      left
      unfold Apart at *
      omega
    · exact .inr ⟨n,k,l,r,eq,hn,hk,bx,fx,by_,fy⟩

  intro c d u v cu cv ne d₁ d₂ r₁ r₂ xs ys coherent₁ coherent₂ rx ry sp sq x y i j w z ex ey gx gy conflict
  obtain ⟨pre,post,ex⟩ := List.append_of_mem ex
  obtain ⟨pre',post',ey⟩ := List.append_of_mem ey
  have lx := logs c u cu _ _ _ coherent₁ rx _ _ _ ex
  have ly := logs d v cv _ _ _ coherent₂ ry _ _ _ ey
  have ng {s : Space} (h : s ≠ .shared) : (s == .shared) = false := by
    cases s <;> first | rfl | contradiction
  simp only [Logged,LoggedAccess,ng gx,ng gy,Bool.false_eq_true,↓reduceIte,laneInput] at lx ly
  obtain ⟨n,hn,wn,bx,fx,lx⟩ := lx
  obtain ⟨k,hk,wk,by_,fy,ly⟩ := ly
  have wr := conflict.imp wn wk
  by_cases same : n = k
  · subst k
    have hw := wr.elim id id
    have pos (t : PtxType) : 0 < t.bytes := by cases t <;> decide
    have dis := apart (sp := .global n) (u := u) (v := v) cu cv
      (fun eq => ne (by simpa [Fin.ext_iff] using eq)) conflict (pos i) (pos j) (lx hw) (ly hw)
    unfold Apart at *
    omega
  · have lay : layout a.buffers := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp launch).1).1 |>
      fun h => (Bool.and_eq_true_iff.mp h).2
    have := physical_disjoint lay hn hk (by rwa [buf_name,buf_name]) wr
    unfold Apart
    omega

def RaceWitnesses (m : PtxModule) (p : PtxPolicy) : Prop :=
    ∀ s ∈ tracked m p, s.dead = false → ∃ t ∈ tracked m p, t.goal = s.goal ∧ ∃ a, launchOK p a ∧
      t.feasible m a ∧ ((∀ name size, (name,size) ∈ m.shared →
        a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64) →
      WriteRaceFree m a [] (needsCoherence m p))

private theorem ordinary_races {m p} (ok : certify m p) (ordinary : ¬ stripProof m p) :
    raceStatic m p 3 ∨ RaceWitnesses m p := by
  have cert := certify_analyze ok
  obtain ⟨rep,hx,ok⟩ := (Option.any_eq_true ..).mp ok
  have free := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).resolve_right ordinary
  have none_ := Option.isNone_iff_eq_none.mp free
  have eq : summarize rep.sites = tracked m p := by simp [tracked,stores,hx]
  rw [eq] at none_
  unfold raceIssue at none_
  split at none_ <;> try contradiction
  split at none_
  · exact .inl (by assumption)
  · refine .inr fun s hs live => ?_
    obtain ⟨t,ht,same,a,launch,reach,race⟩ :=
      uncovered_sound (fun _ h => (List.mem_filter.mp h).1) none_ s (by simp [hs,live])
    exact ⟨t,ht,same,a,launch,reach,race_sound cert launch race⟩

def GridRaceFree (m : PtxModule) (p : PtxPolicy) (grid : Nat) : Prop :=
  ∀ a, launchOK p a → a.blocks ≤ grid → (∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64) →
    WriteRaceFree m a [] (needsCoherence m p)

def RaceScope.Guarantee (m : PtxModule) (p : PtxPolicy) : RaceScope → Prop
  | .allGrids => GridRaceFree m p (2^31)
  | .allGridsCoherent => StripFree m p
  | .nonWrappingGrids => GridRaceFree m p (nonWrappingGrid m)
  | .bounded3Cta => GridRaceFree m p 3
  | .witnessOnly => RaceWitnesses m p

theorem raceScope_sound {m p} (ok : certify m p) :
    (raceScope m p).Guarantee m p := by
  have grids {grid} (h : raceStatic m p grid) : GridRaceFree m p grid :=
    fun _ launch fits shared => race_static_sound (certify_analyze ok) launch h fits shared
  unfold raceScope
  split
  · exact grids (by assumption)
  split
  · exact stripProof_sound (by assumption)
  rename_i ordinary
  split
  · exact grids (by assumption)
  split
  · exact grids (by assumption)
  · exact (ordinary_races ok ordinary).resolve_left (by assumption)

/-- Immutable layouts are checked for all launches with coherent reads.
    Otherwise every launch of up to three groups is race-free or each live
    global PC and shared array/epoch/kind has a legal race-free witness.
    In both ordinary cases `certify_scatter_disjoint` additionally requires
    a static proof for destinations indexed by loaded data. -/
theorem certify_races {m p} (ok : certify m p) :
    StripFree m p ∨
    GridRaceFree m p 3 ∨ RaceWitnesses m p := by
  by_cases strip : stripProof m p
  · exact .inl (stripProof_sound strip)
  exact .inr ((ordinary_races ok strip).imp_left fun h _ launch fits shared =>
    race_static_sound (certify_analyze ok) launch h fits shared)

/-- Instructions that a whole warp executes together. -/
def PtxInsn.collective : PtxInsn → Bool
  | .warp .. | .mma .. | .ldmatrix .. => true
  | _ => false

/-- A collective instruction needs full warps. Otherwise it is a fault, and no
    execution has an event for it. -/
theorem collective_full {m : PtxModule} {pc : Nat} {op : PtxInsn} (code : m.code[pc]? = some op)
    (coll : op.collective) (live : fetch m pc ≠ .fault) : m.threads % 32 = 0 := by
  unfold fetch at live
  simp only [code,Option.map_some,Option.getD_some] at live
  cases op
  case warp | mma | ldmatrix =>
    simp only [lower] at live
    split at live
    · exact beq_iff_eq.mp (by assumption)
    · exact absurd rfl live
  all_goals exact Bool.noConfusion coll

/-- An event carries the location of a synchronizing instruction only if the
    lane really executed the instruction there. -/
theorem executes_sync {m u data k pc r es} (run : Executes m u data k pc r es) :
    ∀ e ∈ es, ∀ at_, e.syncPC = some at_ →
      (∃ ds, fetch m at_ = .sync ds) ∨ ∃ a ds, fetch m at_ = .gather a ds := by
  induction run with
  | ret => intro e he; contradiction
  | @next k pc r e dest s es h rest ih =>
    intro e' he' at_ sync
    rcases List.mem_cons.mp he' with rfl | he'
    · cases hf : fetch m pc <;> rw [hf,advance] at h <;>
        first
        | contradiction
        | (cases Option.some.inj h
           first
           | (cases Option.some.inj sync
              first
              | exact .inl ⟨_,hf⟩
              | exact .inr ⟨_,_,hf⟩)
           | contradiction)
    · exact ih e' he' at_ sync

/-- Position of a rendezvous in one lane, matched in another lane. -/
theorem syncs_split {xs ys : List Event} (same : syncs xs = syncs ys) {pre e post pc}
    (hx : xs = pre ++ e :: post) (he : e.syncPC = some pc) :
    ∃ pre' e' post', ys = pre' ++ e' :: post' ∧ e'.syncPC = some pc ∧ syncs pre' = syncs pre := by
  subst hx
  have eq : syncs ys = syncs pre ++ pc :: syncs post := by
    rw [← same]
    simp [syncs,he]
  clear same
  generalize syncs pre = before at eq
  induction ys generalizing before with
  | nil => simp [syncs] at eq
  | cons y ys ih =>
    cases hy : y.syncPC with
    | none =>
      obtain ⟨pre',e',post',rfl,he',hp⟩ := ih before (by simpa [syncs,hy] using eq)
      exact ⟨y :: pre',e',post',rfl,he',by simpa [syncs,hy] using hp⟩
    | some q =>
      cases before with
      | nil =>
        simp [syncs,hy] at eq
        exact ⟨[],y,ys,rfl,by rw [hy,eq.1],rfl⟩
      | cons b before =>
        simp [syncs,hy] at eq
        obtain ⟨pre',e',post',rfl,he',hp⟩ := ih before (by simpa [syncs] using eq.2)
        exact ⟨y :: pre',e',post',rfl,he',by simp only [syncs] at hp; simp [syncs,hy,hp,eq.1]⟩

/-- For any legal launch and arbitrary initial registers. When the ordinary
    traversal succeeds, all load results are arbitrary. Otherwise each lane's
    actual immutable global word reads must agree with the same launch image
    at their buffer and byte offset (ConsistentReads). All lanes
    terminate. Every possible execution has the certified schedule. At every
    reachable state either the CTA has returned or a step is enabled and
    every possible step strictly decreases the remaining work. -/
theorem ptx_certify_sound {m p} (ok : certify m p)
    (a : Launch) (cta : Nat) (launch : launchOK p a) (hc : cta < a.blocks)
    (shared : ∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64)
    (data : Fin m.threads → Oracle) (regs : Fin m.threads → Regs)
    (reads : ∀ i, ReadContract (needsCoherence m p) m (laneInput a cta i) (data i) (regs i))
    (g sh : Nat → UInt8) :
    layout a.buffers = true ∧
    (∀ i : Fin m.threads, ∃ es, Executes m (laneInput a cta i) (data i) 0 0 (regs i) es) ∧
    ∀ traces : Fin m.threads → List Event,
      (∀ i, Executes m (laneInput a cta i) (data i) 0 0 (regs i) (traces i)) →
      ∀ t, Reach ⟨traces,g,sh⟩ t →
        Invariant m a t ∧ ((∀ i, t.active i = false) ∨ ∃ u, Step t u) ∧
          ∀ u, Step t u → work u < work t := by
  obtain ⟨plan,ha⟩ := Option.isSome_iff_exists.mp (certify_analyze ok)
  obtain ⟨rep,hx,hout⟩ := Option.bind_eq_some_iff.mp ha
  have hn := explore_threads hx
  have lanes (i : Fin m.threads) := lane_sound hx hout (u := laneInput a cta i)
    ⟨launch,hc,i.isLt,hn.2,shared⟩ (data i) (regs i) (reads i)
  refine ⟨by simp only [launchOK,Bool.and_eq_true] at launch; exact launch.1.1.2,
    fun i => ?_,?_⟩
  · obtain ⟨es,run,_⟩ := lanes i
    exact ⟨es,run⟩
  intro traces runs t reach
  have facts (i : Fin m.threads) :
      (∀ e ∈ traces i, Safe m a e) ∧ syncs (traces i) =
        plan.eval ⟨a,cta,0,fun _ _ => 0,fun _ => 0⟩ fun _ _ => [] := by
    obtain ⟨es,run,safe,_,eq⟩ := lanes i
    rw [executes_unique (runs i) run]
    exact ⟨safe,eq.trans (Schedule.eval_common (by rfl) _ plan)⟩
  have inv := reachable_safe (m := m) (a := a)
    ⟨fun i => (facts i).1, fun i j => (facts i).2.trans (facts j).2.symm⟩ reach
  exact ⟨inv,progress inv,fun _ st => work_decreases hn.1 st⟩

/-- What `mma.sync`, `ldmatrix`, shuffles and votes require of a warp. Take any
    complete executions of one group under the same read contract. If a
    lane reaches such an instruction, then its warp has all 32 lanes, and each of
    them reaches the same instruction after the same rendezvous as this lane.
    Thus none has returned before or waits elsewhere. This holds separately for
    every dynamic instance, such as each round of a loop, and does not depend on
    how the lanes interleave. A lane's own row of an `ldmatrix` is 16-byte
    aligned and inside one shared array, whatever the launch. -/
theorem ptx_warp_sound {m p} (ok : certify m p)
    (a : Launch) (cta : Nat) (launch : launchOK p a) (hc : cta < a.blocks)
    (shared : ∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64)
    (data : Fin m.threads → Oracle) (regs : Fin m.threads → Regs) (traces : Fin m.threads → List Event)
    (reads : ∀ i, ReadContract (needsCoherence m p) m (laneInput a cta i) (data i) (regs i))
    (runs : ∀ i, Executes m (laneInput a cta i) (data i) 0 0 (regs i) (traces i))
    (i : Fin m.threads) {pre e post pc op} (here : traces i = pre ++ e :: post)
    (sync : e.syncPC = some pc) (code : m.code[pc]? = some op) (coll : op.collective) :
    m.threads % 32 = 0 ∧
    (∀ lane < 32, ∃ j : Fin m.threads, j.val = i.val / 32 * 32 + lane ∧
      ∃ pre' e' post', traces j = pre' ++ e' :: post' ∧ e'.syncPC = some pc ∧ syncs pre' = syncs pre) ∧
    ∀ addr, e = .gather pc addr → addr % 16 = 0 ∧ ∃ name size, (name,size) ∈ m.shared ∧
      a.sharedBase name ≤ addr ∧ addr + 16 ≤ a.sharedBase name + size := by
  have inv := ((ptx_certify_sound ok a cta launch hc shared data regs reads (fun _ => 0) (fun _ => 0)).2.2
    traces runs _ .initial).1
  have live : fetch m pc ≠ .fault := by
    rcases executes_sync (runs i) e (by simp [here]) pc sync with ⟨_,h⟩ | ⟨_,_,h⟩ <;> simp [h]
  have full := collective_full code coll live
  refine ⟨full,fun lane hl => ?_,fun addr he => ?_⟩
  · have := i.isLt
    exact ⟨⟨i.val / 32 * 32 + lane,by omega⟩,rfl,syncs_split (inv.2 i _) here sync⟩
  · have safe := inv.1 i e (by simp [here])
    rw [he] at safe
    exact ⟨safe.1,safe.2.2⟩

end MallowCert.Ptx
