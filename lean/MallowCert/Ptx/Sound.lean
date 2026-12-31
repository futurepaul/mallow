import MallowCert.Ptx.CheckSound
import MallowCert.Ptx.RaceFree

/-! Machine progress, write disjointness and synchronization.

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
  simp only [structureOK,Bool.and_eq_true,decide_eq_true_eq] at hs
  grind

theorem lane_sound {m p rep plan} (ok : explore m p = some rep) (hout : rep.out = some plan)
    {u} (v : Valid m p u) (data : Oracle) (r : Regs) :
    Good rep.sites m u data 0 0 r (plan.eval u fun _ _ => []) := by
  simp [explore,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,hgo,hb⟩ := ok
  exact check_sound rep.sites m p _ _ hgo v (again := ⟨fun _ => [],fun _ _ => []⟩)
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

/-- Distinct invocations of one dispatch never store to a common byte with
    non-atomic global stores. The invocations are arbitrary: any two lanes of
    any two groups, with arbitrary contents of memory, initial registers and
    results of loads, atomics, shuffles and floating operations. The claim
    omits stores into the buffers `except`. It says nothing about loads. -/
def WriteRaceFree (m : PtxModule) (a : Launch) (except : List String) : Prop :=
  ∀ (c₁ c₂ : Nat) (t₁ t₂ : Fin m.threads), c₁ < a.blocks → c₂ < a.blocks → (c₁,t₁) ≠ (c₂,t₂) →
  ∀ (d₁ d₂ : Oracle) (r₁ r₂ : Regs) (es₁ es₂ : List Event),
    Executes m (laneInput a c₁ t₁) d₁ 0 0 r₁ es₁ → Executes m (laneInput a c₂ t₂) d₂ 0 0 r₂ es₂ →
  ∀ sp₁ sp₂ x₁ x₂ ty₁ ty₂, .access sp₁ x₁ ty₁ true ∈ es₁ → .access sp₂ x₂ ty₂ true ∈ es₂ →
    sp₁ ≠ .shared → sp₂ ≠ .shared →
    (∀ n ∈ except, ¬ ((a.buf n).base ≤ x₁ ∧ x₁ + ty₁.bytes ≤ (a.buf n).base + (a.buf n).bytes)) →
    x₁ + ty₁.bytes ≤ x₂ ∨ x₂ + ty₂.bytes ≤ x₁

theorem buf_name (a : Launch) (n : String) : (a.buf n).name = n := by
  unfold Launch.buf
  cases h : a.buffers.find? (·.name == n) with
  | none => rfl
  | some b => simpa using List.find?_some h

theorem group_disjoint {m p a} (engine : ∀ n ∈ ((tracked m p).map Site.name).eraseDups,
      let g := ((tracked m p).filter (·.name == n)).filter (Site.possible a)
      (∃ (k : Shape) (all : List Site), g ⊆ all ∧ linear k p all ∧ ∀ u : Input, u.launch = a → u.cta < a.blocks → u.tid < m.threads →
        k.sound u) ∨ listed m a g)
    {u v : Input} (lu : u.launch = a) (lv : v.launch = a) (cu : u.cta < a.blocks) (cv : v.cta < a.blocks)
    (tu : u.tid < m.threads) (tv : v.tid < m.threads) (ne : (u.cta,u.tid) ≠ (v.cta,v.tid))
    {s t : Site} (hs : s ∈ tracked m p) (ht : t ∈ tracked m p) (same : s.name = t.name)
    (pu : Holds u s.path) (pv : Holds v t.path) (sw : 0 < s.width) (tw : 0 < t.width) :
    s.offset.val u + s.width ≤ t.offset.val v ∨ t.offset.val v + t.width ≤ s.offset.val u := by
  have ms : s ∈ ((tracked m p).filter (·.name == s.name)).filter (Site.possible a) :=
    List.mem_filter.mpr ⟨by simp [hs],possible_of_holds lu pu⟩
  have mt : t ∈ ((tracked m p).filter (·.name == s.name)).filter (Site.possible a) :=
    List.mem_filter.mpr ⟨by simp [ht,same],possible_of_holds lv pv⟩
  rcases engine s.name (by simpa using ⟨s,hs,rfl⟩) with ⟨k,_,sub,ok,sound⟩ | ok
  · exact linear_sound ok (sub ms) (sub mt) (sound u lu cu tu) (sound v lv cv tv)
      (lu.trans lv.symm) pu pv ne sw tw
  · exact listed_sound ok ms mt lu lv cu cv tu tv ne pu pv

theorem write_disjoint {m p a} (cert : (explore m p).any (·.out.isSome)) (launch : launchOK p a)
    (shared : ∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64)
    (engine : ∀ n ∈ ((tracked m p).map Site.name).eraseDups,
      let g := ((tracked m p).filter (·.name == n)).filter (Site.possible a)
      (∃ (k : Shape) (all : List Site), g ⊆ all ∧ linear k p all ∧ ∀ u : Input, u.launch = a → u.cta < a.blocks → u.tid < m.threads →
        k.sound u) ∨ listed m a g) :
    WriteRaceFree m a (scattered m p) := by
  obtain ⟨rep,hx,hout⟩ := (Option.any_eq_true ..).mp cert
  obtain ⟨plan,hout⟩ := Option.isSome_iff_exists.mp hout
  intro c₁ c₂ t₁ t₂ hc₁ hc₂ ne d₁ d₂ r₁ r₂ es₁ es₂ run₁ run₂ sp₁ sp₂ x₁ x₂ ty₁ ty₂ e₁ e₂ g₁ g₂ out
  have hn := (explore_threads hx).2
  have site (c) (t : Fin m.threads) (hc : c < a.blocks) (d r es) (run : Executes m (laneInput a c t) d 0 0 r es)
      (sp : Space) (x : Nat) (ty : PtxType) (e : .access sp x ty true ∈ es) (g : sp ≠ .shared) :
      ∃ s ∈ summarize (stores m p), s.hits (laneInput a c t) x ty.bytes := by
    obtain ⟨es',run',safe,_⟩ := lane_sound hx hout (u := laneInput a c t) ⟨launch,hc,t.isLt,hn,shared⟩ d r
    rw [executes_unique run run'] at e
    obtain ⟨s,mem,h⟩ := (safe _ e).2 g
    exact summarize_hits (by simpa [stores,hx] using mem) h
  obtain ⟨s,ms,hs⟩ := site c₁ t₁ hc₁ d₁ r₁ es₁ run₁ sp₁ x₁ ty₁ e₁ g₁
  obtain ⟨t,mt,ht⟩ := site c₂ t₂ hc₂ d₂ r₂ es₂ run₂ sp₂ x₂ ty₂ e₂ g₂
  obtain ⟨ws,bs,wr,_,gs,ρs,ps,eqs,fs⟩ := hs
  obtain ⟨wt,bt,_,_,gt,ρt,pt,eqt,ft⟩ := ht
  have pos (t : PtxType) : 0 < t.bytes := by cases t <;> decide
  have lay : layout a.buffers := by
    simp only [launchOK,Bool.and_eq_true] at launch
    exact launch.1.1.2
  let u : Input := {laneInput a c₁ t₁ with ghosts := gs, rounds := ρs}
  let v : Input := {laneInput a c₂ t₂ with ghosts := gt, rounds := ρt}
  change x₁ = (a.buf s.name).base + s.offset.val u at eqs
  change x₂ = (a.buf t.name).base + t.offset.val v at eqt
  change s.offset.val u + ty₁.bytes ≤ (a.buf s.name).bytes at fs
  change t.offset.val v + ty₂.bytes ≤ (a.buf t.name).bytes at ft
  by_cases same : s.name = t.name
  · have keep : s.name ∉ scattered m p := fun mem => out _ mem (by omega)
    have ks : s ∈ tracked m p := List.mem_filter.mpr ⟨ms,by simpa [scattered] using keep⟩
    have kt : t ∈ tracked m p := List.mem_filter.mpr ⟨mt,by simpa [scattered] using same ▸ keep⟩
    have := group_disjoint engine (u := u) (v := v) rfl rfl hc₁ hc₂ t₁.isLt t₂.isLt
      (fun h => ne (by simpa [u,v,laneInput,Fin.ext_iff] using h)) ks kt same ps pt (ws ▸ pos _) (wt ▸ pos _)
    rw [← same] at eqt
    rw [ws,wt] at this
    omega
  · have := physical_disjoint lay bs bt (by rwa [laneInput,laneInput,buf_name,buf_name]) (.inl wr)
    change (a.buf s.name).base + (a.buf s.name).bytes ≤ (a.buf t.name).base ∨
      (a.buf t.name).base + (a.buf t.name).bytes ≤ (a.buf s.name).base at this
    omega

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

/-- Any launch that passes `raceOK` is free of write races. -/
theorem race_sound {m p a} (cert : (analyze m p).isSome) (launch : launchOK p a) (race : raceOK m p a)
    (shared : ∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64) :
    WriteRaceFree m a (scattered m p) := by
  refine write_disjoint (analyzed cert) launch shared fun n hn => ?_
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp race n hn) with ok | ok
  · exact .inl ⟨_,_,List.Subset.refl _,ok,fun u hu hc ht => ⟨hu ▸ atLaunch_sound a,hc,ht,grid_small launch,lanes_small cert⟩⟩
  · exact .inr ok

/-- A kernel that passes `raceStatic` is free of write races in every legal
    launch up to that many groups. -/
theorem race_static_sound {m p a grid} (cert : (analyze m p).isSome) (launch : launchOK p a)
    (race : raceStatic m p grid) (fits : a.blocks ≤ grid)
    (shared : ∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64) :
    WriteRaceFree m a (scattered m p) := by
  obtain ⟨small,race⟩ := Bool.and_eq_true_iff.mp race
  refine write_disjoint (analyzed cert) launch shared fun n hn =>
    .inl ⟨_,_,fun _ h => (List.mem_filter.mp h).1,List.all_eq_true.mp race n hn,?_⟩
  exact fun u hu hc ht => ⟨hu ▸ atCompile_sound a,Nat.lt_of_lt_of_le hc fits,ht,
    of_decide_eq_true small,lanes_small cert⟩

/-- The launch itself was checked. There are no omitted output buffers and
    no atomic instructions whose writes would lie outside `WriteRaceFree`. -/
theorem certifyLaunch_sound {m p a} (ok : certifyLaunch m p a) :
    certify m p ∧ launchOK p a ∧ raceOK m p a ∧
    (∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64) ∧
    (∀ op d addr args, PtxInsn.atom op d addr args ∉ m.code) ∧ WriteRaceFree m a [] := by
  simp only [certifyLaunch,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨⟨⟨launch,sh⟩,ordinary⟩,rep,hx,⟨⟨out,all⟩,free⟩,race⟩ := ok
  have shared : ∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64 := by
    intro name size mem
    simpa using List.all_eq_true.mp sh _ mem
  have cert : certify m p := (Option.any_eq_true ..).mpr ⟨rep,hx,Bool.and_eq_true_iff.mpr ⟨out,free⟩⟩
  have checked : raceOK m p a := by simpa [raceOK,tracked,stores,hx] using race
  refine ⟨cert,launch,checked,shared,?_,?_⟩
  · intro op d addr args mem
    have := List.all_eq_true.mp ordinary (.atom op d addr args) (by simpa using mem)
    contradiction
  · have none_ : scattered m p = [] := by simp [scattered,stores,hx,List.isEmpty_iff.mp all]
    rw [← none_]
    exact race_sound (certify_analyze cert) launch checked shared

theorem uncovered_sound {m p sites todo launches}
    (sub : ∀ s ∈ todo, s ∈ sites) (ok : uncovered m p sites launches todo = none) :
    ∀ s ∈ todo, ∃ t ∈ sites, t.pc = s.pc ∧ ∃ a, launchOK p a ∧ t.feasible m a ∧ raceOn m p a sites := by
  induction launches generalizing todo with
  | nil => simp [uncovered] at ok; simp [ok]
  | cons a rest ih =>
    rw [uncovered] at ok
    split at ok
    · rename_i empty; simp [List.isEmpty_iff.mp empty]
    dsimp only at ok
    split at ok
    · rename_i checked
      obtain ⟨⟨_,launch⟩,race⟩ := by simpa only [Bool.and_eq_true] using checked
      intro s hs
      by_cases hit : s.pc ∈ reachedPCs m a todo
      · obtain ⟨t,mem,ht⟩ := List.any_eq_true.mp (List.mem_filter.mp hit).2
        obtain ⟨eq,reach⟩ := Bool.and_eq_true_iff.mp ht
        exact ⟨t,sub t mem,beq_iff_eq.mp eq,a,launch,reach,race⟩
      · exact ih (fun t ht => sub _ (List.mem_filter.mp ht).1) ok s (by simp [hs,hit])
    · exact ih sub ok

/-- What a certificate says about races without knowing the launch. Either
    every launch of up to three groups is free of them, or each store that can
    run at all has a legal launch that reaches it and is free of them. For a
    particular launch, use `race_sound` or `race_static_sound`. -/
theorem certify_races {m p} (ok : certify m p) :
    (∀ a, launchOK p a → a.blocks ≤ 3 → (∀ name size, (name,size) ∈ m.shared →
        a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64) →
      WriteRaceFree m a (scattered m p)) ∨
    ∀ s ∈ tracked m p, s.dead = false → ∃ t ∈ tracked m p, t.pc = s.pc ∧ ∃ a, launchOK p a ∧
      t.feasible m a ∧ ((∀ name size, (name,size) ∈ m.shared →
        a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64) →
      WriteRaceFree m a (scattered m p)) := by
  have cert := certify_analyze ok
  obtain ⟨rep,hx,ok⟩ := (Option.any_eq_true ..).mp ok
  have none_ := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp ok).2
  have eq : inside rep.sites = tracked m p := by simp [tracked,stores,hx]
  rw [eq] at none_
  unfold racy at none_
  split at none_
  · rename_i static
    exact .inl fun a launch fits shared => race_static_sound cert launch static fits shared
  · refine .inr fun s hs live => ?_
    obtain ⟨t,ht,same,a,launch,reach,race⟩ :=
      uncovered_sound (fun _ h => (List.mem_filter.mp h).1) none_ s (by simp [hs,live])
    exact ⟨t,ht,same,a,launch,reach,race_sound cert launch race⟩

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

/-- Any legal grid, descriptor lengths, physical addresses, arbitrary bytes,
    initial register contents and per-instruction read results. All lanes
    terminate. Every possible execution has the certified schedule. At every
    reachable state either the CTA has returned or a step is enabled and
    every possible step strictly decreases the remaining work. -/
theorem ptx_certify_sound {m p} (ok : certify m p)
    (a : Launch) (cta : Nat) (launch : launchOK p a) (hc : cta < a.blocks)
    (shared : ∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64)
    (data : Fin m.threads → Oracle) (regs : Fin m.threads → Regs)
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
    ⟨launch,hc,i.isLt,hn.2,shared⟩ (data i) (regs i)
  refine ⟨by simp only [launchOK,Bool.and_eq_true] at launch; exact launch.1.1.2,
    fun i => ?_,?_⟩
  · obtain ⟨es,run,_⟩ := lanes i
    exact ⟨es,run⟩
  intro traces runs t reach
  have facts (i : Fin m.threads) :
      (∀ e ∈ traces i, Safe m a e) ∧ syncs (traces i) =
        plan.eval ⟨a,cta,0,fun _ _ => 0,fun _ => 0⟩ fun _ _ => [] := by
    obtain ⟨es,run,safe,eq⟩ := lanes i
    rw [executes_unique (runs i) run]
    exact ⟨fun e he => (safe e he).1,eq.trans (Schedule.eval_common (by rfl) _ plan)⟩
  have inv := reachable_safe (m := m) (a := a)
    ⟨fun i => (facts i).1, fun i j => (facts i).2.trans (facts j).2.symm⟩ reach
  exact ⟨inv,progress inv,fun _ st => work_decreases hn.1 st⟩

/-- What `mma.sync`, `ldmatrix`, shuffles and votes require of a warp. Take any
    complete executions of the lanes of one group, with arbitrary memory. If a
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
    (runs : ∀ i, Executes m (laneInput a cta i) (data i) 0 0 (regs i) (traces i))
    (i : Fin m.threads) {pre e post pc op} (here : traces i = pre ++ e :: post)
    (sync : e.syncPC = some pc) (code : m.code[pc]? = some op) (coll : op.collective) :
    m.threads % 32 = 0 ∧
    (∀ lane < 32, ∃ j : Fin m.threads, j.val = i.val / 32 * 32 + lane ∧
      ∃ pre' e' post', traces j = pre' ++ e' :: post' ∧ e'.syncPC = some pc ∧ syncs pre' = syncs pre) ∧
    ∀ addr, e = .gather pc addr → addr % 16 = 0 ∧ ∃ name size, (name,size) ∈ m.shared ∧
      a.sharedBase name ≤ addr ∧ addr + 16 ≤ a.sharedBase name + size := by
  have inv := ((ptx_certify_sound ok a cta launch hc shared data regs (fun _ => 0) (fun _ => 0)).2.2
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
