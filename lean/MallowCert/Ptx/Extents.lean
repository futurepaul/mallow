import MallowCert.Ptx.State

/-! Enumeration and overlap checking of byte ranges for a concrete launch. -/

namespace MallowCert.Ptx

/-- Byte offsets `[lo,hi)` written by the invocation `owner`. -/
structure Extent where
  lo : Nat
  hi : Nat
  owner : Nat × Nat
  kind : Core.AccessKind

/-- One sweep over extents sorted by `lo`. Everything seen so far ends at `hi`,
    and extents not owned by `owner` ended before the current one began. -/
def sweep : List Extent → Nat → Nat × Nat → Bool
  | [],_,_ => true
  | e :: es,hi,owner =>
    if e.owner == owner then sweep es (max hi e.hi) owner
    else hi ≤ e.lo && sweep es e.hi e.owner

theorem sweep_sound {es hi owner} (sorted : es.Pairwise (·.lo ≤ ·.lo)) (ok : sweep es hi owner) :
    (∀ e ∈ es, e.owner = owner ∨ hi ≤ e.lo) ∧ es.Pairwise fun a b => a.owner = b.owner ∨ a.hi ≤ b.lo := by
  induction es generalizing hi owner with
  | nil => simp
  | cons e es ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    rw [sweep] at ok
    split at ok
    · rename_i same
      have same := beq_iff_eq.mp same
      obtain ⟨all,pairs⟩ := ih rest ok
      refine ⟨fun x hx => ?_,List.pairwise_cons.mpr ⟨fun x hx => ?_,pairs⟩⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact .inl same
        · exact (all x hx).imp id (by omega)
      · exact (all x hx).imp (same.trans ·.symm) (by omega)
    · obtain ⟨le,ok⟩ := Bool.and_eq_true_iff.mp ok
      have le := of_decide_eq_true le
      obtain ⟨all,pairs⟩ := ih rest ok
      refine ⟨fun x hx => ?_,List.pairwise_cons.mpr ⟨fun x hx => (all x hx).imp (·.symm) id,pairs⟩⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr le
      · exact .inr (Nat.le_trans le (first x hx))

def apart (es : List Extent) : Bool :=
  match es.mergeSort fun a b => a.lo ≤ b.lo with
  | [] => true
  | e :: es => sweep es e.hi e.owner

theorem pairwise_either {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b} (ha : a ∈ l)
    (hb : b ∈ l) : a = b ∨ R a b ∨ R b a := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact .inl rfl
    · exact .inr (.inl (first _ hb'))
    · exact .inr (.inr (first _ ha'))
    · exact ih rest ha' hb'

theorem apart_sound {es a b} (ok : apart es) (ha : a ∈ es) (hb : b ∈ es) (ne : a.owner ≠ b.owner) :
    a.hi ≤ b.lo ∨ b.hi ≤ a.lo := by
  have sorted := List.pairwise_mergeSort (le := fun a b : Extent => decide (a.lo ≤ b.lo))
    (by simp; omega) (by simp; omega) es
  simp only [decide_eq_true_eq] at sorted
  rw [← List.mem_mergeSort (le := fun a b : Extent => decide (a.lo ≤ b.lo))] at ha hb
  unfold apart at ok
  split at ok
  · rename_i e; rw [e] at ha; contradiction
  · rename_i e es' eq
    rw [eq] at ha hb sorted
    obtain ⟨_,rest⟩ := List.pairwise_cons.mp sorted
    have ⟨all,pairs⟩ := sweep_sound rest ok
    have full := List.pairwise_cons.mpr ⟨fun x hx => (all x hx).imp (·.symm) id,pairs⟩
    rcases pairwise_either full ha hb with rfl | h | h
    · contradiction
    · exact .inl (h.resolve_left ne)
    · exact .inr (h.resolve_left ne.symm)

/-- Fast sorted sweep first. Shared allocations are private per CTA.
    If distinct readers overlap, retry just the conflicting pairs. -/
def sweepOwner (sp : Core.AccessSpace) (a : Extent) : Extent :=
  if sp.localOnly then {a with owner := (0,a.owner.2)} else a

def checkedExtents (sp : Core.AccessSpace) (es : List Extent) :=
  (if sp.localOnly then apart (es.map (sweepOwner sp)) else apart es) ||
    (es.length ≤ 4096 && Core.RaceFree.pairs Extent.kind (fun a b =>
      a.owner == b.owner || (sp.localOnly && a.owner.1 != b.owner.1) ||
      a.hi ≤ b.lo || b.hi ≤ a.lo) es)

theorem checkedExtents_sound {sp es a b} (ok : checkedExtents sp es)
    (ha : a ∈ es) (hb : b ∈ es) (ne : sp.distinct a.owner b.owner)
    (conflict : a.kind.conflicts b.kind) : a.hi ≤ b.lo ∨ b.hi ≤ a.lo := by
  rcases Bool.or_eq_true_iff.mp ok with fast | slow
  · split at fast
    · rename_i sh
      simp only [Core.AccessSpace.distinct,sh,↓reduceIte] at ne
      have := apart_sound fast (List.mem_map_of_mem ha) (List.mem_map_of_mem hb)
      simpa [sweepOwner,sh,ne.2] using this
    · exact apart_sound fast ha hb (Core.AccessSpace.ne ne)
  · have := Core.RaceFree.pairs_sound (Bool.and_eq_true_iff.mp slow).2 ha hb conflict
    have diff := Core.AccessSpace.ne ne
    cases h : sp.localOnly <;> simp [Core.AccessSpace.distinct,h,diff] at ne this <;> grind

/-- The immutable input image is shared, but its contents are never
    supplied by a candidate launch. This includes a literal-offset read
    encoded by roKey for the static command layout proofs. -/
def imageKey (name : String) := name.startsWith "ro:"

/-- Words unavailable to a launch witness. -/
def unknowns : Term → List Term
  | .low (.sym i r) => [.low (.sym i r)]
  | .low (.idx i r) => [.low (.idx i r)]
  | .low (.ro n a) => [.low (.ro n a)]
  | .low (.load i r) => [.low (.load i r)]
  | .low (.round pc) => [.low (.round pc)]
  | .low x => unknowns x
  | .bin _ x y => unknowns x ++ unknowns y
  | .tri _ x y z => unknowns x ++ unknowns y ++ unknowns z
  | .sym i r => [.sym i r]
  | .idx i r => [.idx i r]
  | .scalar name => if imageKey name then [.scalar name] else []
  | .ro n a => [.ro n a]
  | .load i r => [.load i r]
  | .round pc => [.round pc]
  | _ => []

/-- A function of the supplied launch arguments, group and lane alone. -/
def Term.closed : Term → Bool
  | .scalar name => !imageKey name
  | .sym .. | .idx .. | .load .. | .ro .. | .round .. | .reg .. | .top => false
  | .low x => x.closed
  | .bin _ x y => x.closed && y.closed
  | .tri _ x y z => x.closed && y.closed && z.closed
  | _ => true

theorem closed_val {t : Term} (h : t.closed) (u : Input) : t.val u.real = t.val u := by
  unfold Term.val
  induction t <;> simp_all [Term.closed,Term.eval,Input.real]

abbrev Env := List (Term × Nat)
def Env.holds (e : Env) (u : Input) := ∀ x ∈ e, x.1.val u = x.2

def substituteEnv (e : Env) (t : Term) : Term :=
  match e.lookup t with
  | some n => .num n
  | none => match t with
    | .low x => .low (substituteEnv e x)
    | .bin op x y => .bin op (substituteEnv e x) (substituteEnv e y)
    | .tri op x y z => .tri op (substituteEnv e x) (substituteEnv e y) (substituteEnv e z)
    | t => t

theorem lookup_mem {e : Env} {t n} (h : e.lookup t = some n) : (t,n) ∈ e := by
  induction e with
  | nil => contradiction
  | cons x e ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i eq
      cases Option.some.inj h
      cases beq_iff_eq.mp eq
      simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem substituteEnv_val {e : Env} {u : Input} (h : e.holds u) (t : Term) : (substituteEnv e t).val u = t.val u := by
  have hit {t n} (eq : e.lookup t = some n) : (Term.num n).val u = t.val u := (h _ (lookup_mem eq)).symm
  induction t <;> unfold substituteEnv <;> split <;> (try exact hit (by assumption)) <;>
    simp_all [Term.val,Term.eval]

/-- Straight-line stores have no unknowns. Avoid rebuilding the expression
    tree for every fact and offset in every invocation of such a plan. -/
def plug (e : Env) (t : Term) : Term := if e.isEmpty then t else substituteEnv e t

theorem plug_val {e : Env} {u : Input} (h : e.holds u) (t : Term) : (plug e t).val u = t.val u := by
  unfold plug
  split
  · rfl
  · exact substituteEnv_val h t

/-- An upper bound of an unknown, itself free of unknowns. -/
def boundOf (path : Path) (x : Term) : Option Term :=
  path.findSome? fun
    | .bin .lt y b => if y == x && b.closed then some b else none
    | .bin .le (.bin .add64 y (.num c)) b =>
      if y == x && b.closed && word y && 0 < c && c < 2^32 then some b else none
    | _ => none

/-- The values `first`, `first + step`, ... below `limit`. -/
structure Range where
  limit : Term
  step : Term
  first : Term

def Range.closed (r : Range) : Bool := r.limit.closed && r.step.closed && r.first.closed

def Range.count (r : Range) (u : Input) : Nat := r.limit.val u / (r.step.val u % 2^32) + 1

def Range.values (r : Range) (u : Input) : List Nat :=
  let step := r.step.val u % 2^32
  (List.range (r.count u)).map fun k => r.first.val u % 2^32 % step + step * k

def Range.holds (r : Range) (u : Input) (n : Nat) : Prop :=
  n < r.limit.val u ∧ n % (r.step.val u % 2^32) = r.first.val u % 2^32 % (r.step.val u % 2^32)

theorem Range.complete {r : Range} {u : Input} {n} (h : r.holds u n) : n ∈ r.values u := by
  obtain ⟨lt,eq⟩ := h
  simp only [Range.values,Range.count,List.mem_map,List.mem_range]
  refine ⟨n / (r.step.val u % 2^32),Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt lt)),?_⟩
  rw [← eq]
  exact Nat.mod_add_div ..

/-- An unknown with a bound, and the stride of its loop if that is known. -/
def rangeOf (path : Path) (x : Term) : Option Range := do
  let limit ← boundOf path x
  let (step,first) := (path.findSome? fun
    | .bin .eq (.bin .rem32 y m) (.bin .rem32 i m') =>
      if y == x && m == m' && word x then some (m,i) else none
    | _ => none).getD (.num 1,.num 0)
  let r : Range := ⟨limit,step,first⟩
  guard r.closed
  return r

/-- All values that the unknowns can take in one invocation. -/
def choices (u : Input) : List (Term × Range) → List Env
  | [] => [[]]
  | (x,r) :: xs => (choices u xs).flatMap fun e => (r.values u).map fun n => (x,n) :: e

theorem range_closed {r : Range} (h : r.closed) (v : Input) {n} (holds : r.holds v n) :
    r.holds v.real n := by
  simp only [Range.closed,Bool.and_eq_true] at h
  obtain ⟨⟨a,b⟩,c⟩ := h
  simpa only [Range.holds,closed_val a v,closed_val b v,closed_val c v] using holds

theorem choices_complete {u : Input} (v : Input) (real : v.real = u) (xs : List (Term × Range))
    (h : ∀ x ∈ xs, x.2.closed ∧ x.2.holds v (x.1.val v)) :
    ∃ e ∈ choices u xs, e.holds v ∧ e.map Prod.fst = xs.map Prod.fst := by
  induction xs with
  | nil => exact ⟨[],by simp [choices],by simp [Env.holds],rfl⟩
  | cons x xs ih =>
    obtain ⟨e,mem,holds,eq⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨c,holds'⟩ := h x (by simp)
    have within := range_closed c v holds'
    rw [real] at within
    refine ⟨(x.1,x.1.val v) :: e,?_,?_,by simp [eq]⟩
    · simp only [choices,List.mem_flatMap,List.mem_map]
      exact ⟨e,mem,_,Range.complete within,rfl⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · exact holds y hy

/-- Unknowns with their ranges, the offset, and the facts of the path that
    can be decided once the unknowns have values. -/
structure Plan where
  vars : List (Term × Range)
  offset : Term
  facts : List Term
  width : Nat
  kind : Core.AccessKind

def erase (vars : List (Term × Range)) : Env := vars.map fun x => (x.1,0)

def Site.plan (s : Site) : Option Plan := do
  let vars ← (unknowns s.offset).eraseDups.mapM fun x => (rangeOf s.path x).map fun r => (x,r)
  return ⟨vars,s.offset,s.path.filter fun f => (plug (erase vars) f).closed,s.width,s.kind⟩

def Plan.run (p : Plan) (u : Input) : Option (List Extent) :=
  (choices u p.vars).foldr (fun e rest => do
    let rest ← rest
    if p.facts.all fun f => (plug e f).val u != 0 || !(plug e f).closed then
      let x := plug e p.offset
      guard x.closed
      return ⟨x.val u,x.val u + p.width,(u.cta,u.tid),p.kind⟩ :: rest
    else return rest) (some [])

/-- Bounds the work, never the claim: an oversized plan proves nothing. -/
def Plan.small (p : Plan) (u : Input) (quota : Nat) : Bool :=
  (p.vars.map fun x => x.2.count u).foldl (· * ·) 1 ≤ quota

def invocations (a : Launch) (lanes : Nat) : List Input :=
  (List.range a.blocks).flatMap fun c => (List.range lanes).map fun t => ⟨a,c,t,fun _ _ => 0,fun _ => 0⟩

/-- Every extent written through these sites, over a whole dispatch. -/
def extents (a : Launch) (lanes : Nat) (sites : List Site) : Option (List Extent) := do
  -- Bound both the caller-supplied grid and the product of loop choices
  -- before materializing them. The linear engine has no enumeration limit.
  let rows := a.blocks * lanes * sites.length
  guard (rows ≤ 2^22)
  let quota := min 4096 (2^22 / rows)
  let plans ← sites.mapM Site.plan
  let runs ← (invocations a lanes).mapM fun u => plans.mapM fun p =>
    if p.small u quota then p.run u else none
  return runs.flatten.flatten

theorem boundOf_sound {v path x b} (h : Holds v path) (ok : boundOf path x = some b) :
    b.closed ∧ x.val v < b.val v := by
  obtain ⟨t,ht,ok⟩ := List.exists_of_findSome?_eq_some ok
  split at ok <;> try contradiction
  · split at ok <;> try contradiction
    rename_i y b' hy
    simp only [Bool.and_eq_true,beq_iff_eq] at hy
    cases Option.some.inj ok
    exact ⟨hy.2,hy.1 ▸ test_true (h _ ht)⟩
  · split at ok <;> try contradiction
    rename_i y c b' hy
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hy
    cases Option.some.inj ok
    obtain ⟨⟨⟨⟨rfl,closed⟩,hw⟩,pos⟩,hc⟩ := hy
    have le : (y.val v + c) % 2^64 ≤ b.val v := test_true (h _ ht)
    have := word_sound v hw
    exact ⟨closed,by omega⟩

theorem rangeOf_sound {v path x r} (h : Holds v path) (ok : rangeOf path x = some r) :
    r.closed ∧ r.holds v (x.val v) := by
  simp only [rangeOf,guard,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨limit,hb,_,hc,ok⟩ := ok
  split at hc <;> try contradiction
  rename_i closed
  cases Option.some.inj ok
  refine ⟨closed,(boundOf_sound h hb).2,?_⟩
  cases e : List.findSome? _ path with
  | none => simp [Term.val,Term.eval,Nat.mod_one]
  | some found =>
    obtain ⟨t,ht,ok⟩ := List.exists_of_findSome?_eq_some e
    split at ok <;> try contradiction
    rename_i y m i m'
    split at ok <;> try contradiction
    rename_i same
    simp only [Bool.and_eq_true,beq_iff_eq] at same
    cases Option.some.inj ok
    obtain ⟨⟨rfl,rfl⟩,hw⟩ := same
    have eq := test_true (h _ ht)
    have small := word_sound v hw
    simp only [Term.val,Term.eval,Bin.eval,Option.getD_some] at eq small ⊢
    rw [Nat.mod_eq_of_lt small] at eq
    exact eq

theorem run_mem {p : Plan} {u : Input} {out e} (ok : p.run u = some out) (mem : e ∈ choices u p.vars)
    (facts : ∀ f ∈ p.facts, (plug e f).closed → (plug e f).val u ≠ 0) :
    (plug e p.offset).closed ∧
      ⟨(plug e p.offset).val u,(plug e p.offset).val u + p.width,(u.cta,u.tid),p.kind⟩ ∈ out := by
  unfold Plan.run at ok
  generalize choices u p.vars = es at ok mem
  induction es generalizing out with
  | nil => contradiction
  | cons x es ih =>
    simp only [List.foldr_cons,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨rest,hr,ok⟩ := ok
    rcases List.mem_cons.mp mem with rfl | mem
    · have : (p.facts.all fun f => (plug e f).val u != 0 || !(plug e f).closed) = true := by
        rw [List.all_eq_true]
        intro f hf
        have := facts f hf
        cases h : (plug e f).closed <;> simp_all
      rw [ite_eq_left this] at ok
      simp only [guard,Option.bind_eq_some_iff] at ok
      obtain ⟨_,hc,ok⟩ := ok
      split at hc <;> try contradiction
      rename_i closed
      cases Option.some.inj ok
      exact ⟨closed,by simp⟩
    · obtain ⟨closed,mem⟩ := ih hr mem
      refine ⟨closed,?_⟩
      split at ok
      · simp only [guard,Option.bind_eq_some_iff] at ok
        obtain ⟨_,_,ok⟩ := ok
        cases Option.some.inj ok
        exact List.mem_cons_of_mem _ mem
      · cases Option.some.inj ok
        exact mem

theorem mapM_get {f : α → Option β} {xs : List α} {ys : List β} (h : xs.mapM f = some ys)
    {x} (hx : x ∈ xs) : ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at h
    obtain ⟨b,hb,bs,hbs,h⟩ := h
    cases Option.some.inj h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b,by simp,hb⟩
    · obtain ⟨y,hy,e⟩ := ih hbs hx
      exact ⟨y,List.mem_cons_of_mem _ hy,e⟩

theorem mapM_fst {f : Term → Option Range} {xs : List Term} {ys}
    (h : xs.mapM (fun x => (f x).map fun b => (x,b)) = some ys) :
    ∀ y ∈ ys, f y.1 = some y.2 := by
  induction xs generalizing ys with
  | nil => cases Option.some.inj h; simp
  | cons a xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
    obtain ⟨_,⟨b,hb,rfl⟩,bs,hbs,h⟩ := h
    cases Option.some.inj h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hb
    · exact ih hbs y hy

theorem extents_sound {a lanes sites out} (ok : extents a lanes sites = some out) {s} (hs : s ∈ sites)
    {v : Input} (launch : v.launch = a) (cta : v.cta < a.blocks) (tid : v.tid < lanes)
    (h : Holds v s.path) :
    ⟨s.offset.val v,s.offset.val v + s.width,(v.cta,v.tid),s.kind⟩ ∈ out := by
  simp only [extents,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,plans,hp,runs,hr,ok⟩ := ok
  cases Option.some.inj ok
  obtain ⟨p,mp,plan⟩ := mapM_get hp hs
  have real : v.real = ⟨a,v.cta,v.tid,fun _ _ => 0,fun _ => 0⟩ := by rw [← launch]; rfl
  have inv : (⟨a,v.cta,v.tid,fun _ _ => 0,fun _ => 0⟩ : Input) ∈ invocations a lanes := by
    simp only [invocations,List.mem_flatMap,List.mem_map,List.mem_range]
    exact ⟨_,cta,_,tid,rfl⟩
  obtain ⟨row,mr,hrow⟩ := mapM_get hr inv
  obtain ⟨cell,mc,hc⟩ := mapM_get hrow mp
  split at hc <;> try contradiction
  simp only [Site.plan,bind,Option.bind_eq_some_iff] at plan
  obtain ⟨vars,hv,plan⟩ := plan
  cases Option.some.inj plan
  obtain ⟨e,me,holds,_⟩ := choices_complete v real vars fun x hx =>
    rangeOf_sound h (mapM_fst hv x hx)
  obtain ⟨closed,mem⟩ := run_mem hc me fun f hf hclosed => by
    rw [← real,closed_val hclosed,plug_val holds]
    exact h f (List.mem_filter.mp hf).1
  rw [← real,closed_val closed,plug_val holds] at mem
  exact List.mem_flatten.mpr ⟨cell,List.mem_flatten.mpr ⟨row,mr,mc⟩,mem⟩

end MallowCert.Ptx
