import MallowCert.Domain

/-! Difference bounds over symbolic 64-bit values, shared by every ISA.

    A certifier names each machine value once with a `ValId`. The graph holds facts about
    those names, so a fact stays true after registers are overwritten. All facts are exact
    statements about natural numbers. A machine operation only yields one after the checker
    has ruled out 64-bit wraparound.

    `step*` functions describe a value that the graph does not mention yet. Name it with
    `Holds.define` and then add its facts. Queries follow at most two edges. `pruneDead`
    shortcuts the values it removes, so chains of dead temporaries do not exhaust them. -/
namespace MallowCert.Core

/-- `lhs + offset ≤ rhs`. The same type as the edges in the x86-64 and ARM64 certifiers. -/
abbrev DiffFact := DiffEdge

/-- `a + b = sum` without wraparound. -/
structure SumFact where
  a : ValId
  b : ValId
  sum : ValId
  deriving DecidableEq, Repr

structure DiffGraph where
  diffs : List DiffFact := []
  sums : List SumFact := []
  ranges : List (ValId × Interval) := []
  /-- Values defined as another value plus a constant. This is only a cost hint: `s[i + 1]`
      and `s[i + 2]` each inherit the bounds on `i`, but not bounds on each other. -/
  offsets : List ValId := []
  deriving Repr

abbrev Env := ValId → BitVec 64

def SumFact.holds (env : Env) (s : SumFact) : Prop :=
  (env s.a).toNat + (env s.b).toNat = (env s.sum).toNat

structure DiffGraph.Holds (g : DiffGraph) (env : Env) : Prop where
  diffs : ∀ e ∈ g.diffs, e.holds env
  sums : ∀ s ∈ g.sums, s.holds env
  ranges : ∀ p ∈ g.ranges, p.2.contains (env p.1)

theorem DiffGraph.empty_holds (env : Env) : DiffGraph.Holds {} env :=
  ⟨by simp, by simp, by simp⟩

namespace DiffGraph

/-! ## Intervals -/

theorem contains_nat {iv : Interval} {x : BitVec 64} :
    iv.contains x ↔ iv.lo.toNat ≤ x.toNat ∧ x.toNat ≤ iv.hi.toNat := by
  simp [Interval.contains, BitVec.le_def]

/-- The interval [lo, hi], widened to the word size. -/
def range (lo hi : Nat) : Interval :=
  ⟨if lo < 2^64 then BitVec.ofNat 64 lo else 0#64, if hi < 2^64 then BitVec.ofNat 64 hi else BitVec.allOnes 64⟩

theorem range_contains {lo hi : Nat} {x : BitVec 64} (hl : lo ≤ x.toNat) (hh : x.toNat ≤ hi) :
    (range lo hi).contains x := by
  have := x.isLt
  rw [contains_nat]
  constructor
  · unfold range; dsimp only; split
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by assumption)]; exact hl
    · simp
  · unfold range; dsimp only; split
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by assumption)]; exact hh
    · rw [BitVec.toNat_allOnes]; omega

/-- The newest interval. Refinements are prepended and never weaker than what they replace. -/
def interval (g : DiffGraph) (v : ValId) : Interval :=
  match g.ranges.find? (·.1 == v) with
  | some p => p.2
  | none => ⟨0#64, BitVec.allOnes 64⟩

def lo (g : DiffGraph) (v : ValId) : Nat := (g.interval v).lo.toNat
def hi (g : DiffGraph) (v : ValId) : Nat := (g.interval v).hi.toNat

theorem Holds.bounds {g : DiffGraph} {env : Env} (h : g.Holds env) (v : ValId) :
    g.lo v ≤ (env v).toNat ∧ (env v).toNat ≤ g.hi v := by
  unfold lo hi interval
  cases hf : g.ranges.find? (·.1 == v) with
  | none => have := (env v).isLt; simp; omega
  | some p =>
    have hp := h.ranges p (List.mem_of_find?_eq_some hf)
    have hv : p.1 = v := by simpa using List.find?_some hf
    rw [hv] at hp
    exact contains_nat.mp hp

/-! ## Edge lists -/

/-- Add an edge unless a stronger one is present, and drop the ones it makes redundant. -/
def keepBest (kept : List DiffFact) (e : DiffFact) : List DiffFact :=
  if kept.any (fun k => k.lhs == e.lhs && k.rhs == e.rhs && e.offset ≤ k.offset) then kept
  else e :: kept.filter fun k => !(k.lhs == e.lhs && k.rhs == e.rhs)

/-- Keep the strongest edge between each pair of values. -/
def tighten (es : List DiffFact) : List DiffFact := es.foldl keepBest []

theorem mem_tighten {es : List DiffFact} {e : DiffFact} (h : e ∈ tighten es) : e ∈ es := by
  suffices ∀ (es kept : List DiffFact), e ∈ es.foldl keepBest kept → e ∈ kept ∨ e ∈ es by
    simpa using this es [] h
  intro es
  induction es with
  | nil => intro kept h; exact .inl h
  | cons x xs ih =>
    intro kept h
    rcases ih _ h with h | h
    · unfold keepBest at h
      split at h
      · exact .inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr List.mem_cons_self
        · exact .inl (List.mem_filter.mp h).1
    · exact .inr (List.mem_cons_of_mem _ h)

/-! ## Queries -/

/-- One step up from `a`: pairs (r, o) with `a + o ≤ r`. In `a + b = sum` the other
    summand's lower bound is slack below the sum. -/
def uppers (g : DiffGraph) (a : ValId) : List (ValId × Nat) :=
  g.diffs.filterMap (fun e => if e.lhs == a then some (e.rhs, e.offset) else none) ++
  g.sums.flatMap fun s =>
    (if s.a == a then [(s.sum, g.lo s.b)] else []) ++ (if s.b == a then [(s.sum, g.lo s.a)] else [])

theorem uppers_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {a : ValId} :
    ∀ p ∈ g.uppers a, (env a).toNat + p.2 ≤ (env p.1).toNat := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨e, he, heq⟩ := List.mem_filterMap.mp hp
    split at heq <;> cases heq
    have hd := h.diffs e he
    simp_all [DiffEdge.holds]
  · obtain ⟨s, hs, hm⟩ := List.mem_flatMap.mp hp
    have sum := h.sums s hs
    have := h.bounds s.a
    have := h.bounds s.b
    unfold SumFact.holds at sum
    rcases List.mem_append.mp hm with hm | hm <;> split at hm <;> simp_all <;> omega

/-- `a` itself, then everything one or two steps above it. -/
def reach (g : DiffGraph) (a : ValId) : List (ValId × Nat) :=
  let first := g.uppers a
  (a, 0) :: first ++ first.flatMap fun p => (g.uppers p.1).map fun q => (q.1, p.2 + q.2)

theorem reach_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {a : ValId} :
    ∀ p ∈ g.reach a, (env a).toNat + p.2 ≤ (env p.1).toNat := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · exact uppers_sound h p hp
  · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    have := uppers_sound h q hq
    have := uppers_sound h r hr
    dsimp only
    omega

/-- The best lower bound on `v`, also looking one edge down. -/
def lowerBound (g : DiffGraph) (v : ValId) : Nat :=
  g.diffs.foldl (fun best e => if e.rhs == v then max best (g.lo e.lhs + e.offset) else best) (g.lo v)

theorem lowerBound_sound {g : DiffGraph} {env : Env} (h : g.Holds env) (v : ValId) :
    g.lowerBound v ≤ (env v).toNat := by
  unfold lowerBound
  suffices ∀ es : List DiffFact, (∀ e ∈ es, e.holds env) → ∀ best, best ≤ (env v).toNat →
      es.foldl (fun best e => if e.rhs == v then max best (g.lo e.lhs + e.offset) else best) best
        ≤ (env v).toNat from this _ h.diffs _ (h.bounds v).1
  intro es
  induction es with
  | nil => intro _ best hb; exact hb
  | cons e es ih =>
    intro hes best hb
    refine ih (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) _ ?_
    have hd := hes e List.mem_cons_self
    have := h.bounds e.lhs
    unfold DiffEdge.holds at hd
    dsimp only
    split <;> simp_all <;> omega

/-- Provable slack below `b`, given a pair (r, o) with `a + o ≤ r`. A bound through another
    value still counts when every possible `r` is at most every possible `b`. -/
def gap (g : DiffGraph) (b : ValId) (floor : Nat) (p : ValId × Nat) : Option Nat :=
  if p.1 == b then some p.2 else if g.hi p.1 ≤ floor then some (p.2 + (floor - g.hi p.1)) else none

theorem gap_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {b : ValId} {p : ValId × Nat} {x k : Nat}
    (hp : x + p.2 ≤ (env p.1).toNat) (hk : g.gap b (g.lowerBound b) p = some k) : x + k ≤ (env b).toNat := by
  have floor := lowerBound_sound h b
  have := h.bounds p.1
  unfold gap at hk
  split at hk
  · simp_all
  · split at hk <;> cases hk
    omega

/-- Provable values of `k` in `a + k ≤ b`. -/
def slacks (g : DiffGraph) (a b : ValId) : List Nat :=
  let floor := g.lowerBound b
  (g.reach a).filterMap (g.gap b floor)

/-- The largest provable `k`, or `none` if not even `a ≤ b` is known. -/
def slack (g : DiffGraph) (a b : ValId) : Option Nat := (g.slacks a b).max?

/-- `a + k ≤ b` in exact arithmetic. Two-step paths are tried only when no single step works. -/
def proveDiffLe (g : DiffGraph) (a b : ValId) (k : Nat) : Bool :=
  let floor := g.lowerBound b
  let first := g.uppers a
  let enough := fun p => (g.gap b floor p).any (k ≤ ·)
  enough (a, 0) || first.any enough ||
    first.any fun p => (g.uppers p.1).any fun q => enough (q.1, p.2 + q.2)

theorem slacks_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {a b : ValId} :
    ∀ k ∈ g.slacks a b, (env a).toNat + k ≤ (env b).toNat := by
  intro k hk
  obtain ⟨p, hp, heq⟩ := List.mem_filterMap.mp hk
  exact gap_sound h (reach_sound h p hp) heq

theorem proveDiffLe_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {a b : ValId} {k : Nat}
    (ok : g.proveDiffLe a b k = true) : (env a).toNat + k ≤ (env b).toNat := by
  have enough : ∀ p ∈ g.reach a, (g.gap b (g.lowerBound b) p).any (k ≤ ·) = true →
      (env a).toNat + k ≤ (env b).toNat := by
    intro p hp ok
    obtain ⟨s, hs, hk⟩ := Option.any_eq_true _ _ |>.mp ok
    have := gap_sound h (reach_sound h p hp) hs
    simp only [decide_eq_true_eq] at hk
    omega
  simp only [proveDiffLe, Bool.or_eq_true, List.any_eq_true (l := g.uppers _)] at ok
  rcases ok with (ok | ⟨p, hp, ok⟩) | ⟨p, hp, q, hq, ok⟩
  · exact enough _ (List.mem_append_left _ List.mem_cons_self) ok
  · exact enough _ (List.mem_append_left _ (List.mem_cons_of_mem _ hp)) ok
  · exact enough _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩)) ok

theorem slack_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {a b : ValId} {k : Nat}
    (ok : g.slack a b = some k) : (env a).toNat + k ≤ (env b).toNat :=
  slacks_sound h k (List.max?_mem ok)

/-! ## Adding facts -/

def addOrder (g : DiffGraph) (a b : ValId) (k : Nat) : DiffGraph :=
  { g with diffs := ⟨a, b, k⟩ :: g.diffs }

theorem addOrder_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {a b : ValId} {k : Nat}
    (hk : (env a).toNat + k ≤ (env b).toNat) : (g.addOrder a b k).Holds env :=
  { h with diffs := List.forall_mem_cons.mpr ⟨hk, h.diffs⟩ }

def addSum (g : DiffGraph) (a b sum : ValId) : DiffGraph :=
  { g with sums := ⟨a, b, sum⟩ :: g.sums }

theorem addSum_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {a b sum : ValId}
    (hs : (env a).toNat + (env b).toNat = (env sum).toNat) : (g.addSum a b sum).Holds env :=
  { h with sums := List.forall_mem_cons.mpr ⟨hs, h.sums⟩ }

def addEdges (g : DiffGraph) (es : List DiffFact) : DiffGraph := { g with diffs := es ++ g.diffs }

theorem addEdges_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {es : List DiffFact}
    (hes : ∀ e ∈ es, e.holds env) : (g.addEdges es).Holds env :=
  { h with diffs := fun e he => (List.mem_append.mp he).elim (hes e) (h.diffs e) }

/-- Intersect the known interval of `v` with [lo, hi]. -/
def addRange (g : DiffGraph) (v : ValId) (lo hi : Nat) : DiffGraph :=
  { g with ranges := (v, range (max lo (g.lo v)) (min hi (g.hi v))) :: g.ranges }

theorem hi_addRange (g : DiffGraph) (v : ValId) (l h : Nat) : (g.addRange v l h).hi v ≤ h := by
  have : (range (max l (g.lo v)) (min h (g.hi v))).hi.toNat ≤ min h (g.hi v) := by
    have := (g.interval v).hi.isLt
    unfold range hi
    dsimp only
    split
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by assumption)]; exact Nat.le_refl _
    · omega
  simp only [hi, interval, addRange, List.find?_cons, beq_self_eq_true]
  unfold hi interval at this
  omega

theorem addRange_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {v : ValId} {lo hi : Nat}
    (hl : lo ≤ (env v).toNat) (hh : (env v).toNat ≤ hi) : (g.addRange v lo hi).Holds env := by
  have := h.bounds v
  have new : (range (max lo (g.lo v)) (min hi (g.hi v))).contains (env v) :=
    range_contains (by omega) (by omega)
  exact { h with ranges := List.forall_mem_cons.mpr ⟨new, h.ranges⟩ }

/-- A constant is a value with a one-point interval. -/
def addConst (g : DiffGraph) (v : ValId) (c : Nat) : DiffGraph := g.addRange v c c

theorem addConst_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {v : ValId} {c : Nat}
    (hc : (env v).toNat = c) : (g.addConst v c).Holds env :=
  addRange_sound h (by omega) (by omega)

/-- No fact mentions `v`. -/
def fresh (g : DiffGraph) (v : ValId) : Bool :=
  g.diffs.all (fun e => e.lhs != v && e.rhs != v) &&
  g.sums.all (fun s => s.a != v && s.b != v && s.sum != v) &&
  g.ranges.all (fun p => p.1 != v)

/-- Naming a new machine value disturbs nothing known about the old ones. -/
theorem Holds.define {g : DiffGraph} {env : Env} (h : g.Holds env) {v : ValId} (hv : g.fresh v = true)
    (x : BitVec 64) : g.Holds (fun i => if i = v then x else env i) := by
  simp only [fresh, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hv
  obtain ⟨⟨hd, hs⟩, hr⟩ := hv
  refine ⟨fun e he => ?_, fun s hm => ?_, fun p hp => ?_⟩
  · have := h.diffs e he
    simpa [DiffEdge.holds, hd e he] using this
  · have := h.sums s hm
    simpa [SumFact.holds, hs s hm] using this
  · simpa [hr p hp] using h.ranges p hp

/-! ## Branches -/

/-- Unsigned comparisons. -/
inductive Cmp where
  | lt | le | gt | ge | eq | ne
  deriving DecidableEq, Repr

def Cmp.neg : Cmp → Cmp
  | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt | .eq => .ne | .ne => .eq

def Cmp.eval (c : Cmp) (x y : Nat) : Bool :=
  match c with
  | .lt => x < y | .le => x ≤ y | .gt => y < x | .ge => y ≤ x | .eq => x == y | .ne => x != y

theorem Cmp.eval_neg (c : Cmp) (x y : Nat) : c.neg.eval x y = !c.eval x y := by
  cases c <;> simp [Cmp.neg, Cmp.eval, bne, ← Nat.not_lt]

/-- `a + k ≤ b`, and what it says about each interval. -/
def assumeLe (g : DiffGraph) (a b : ValId) (k : Nat) : DiffGraph :=
  ((g.addOrder a b k).addRange a 0 (g.hi b - k)).addRange b (g.lo a + k) (g.hi b)

theorem assumeLe_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {a b : ValId} {k : Nat}
    (hk : (env a).toNat + k ≤ (env b).toNat) : (g.assumeLe a b k).Holds env := by
  have := h.bounds a
  have := h.bounds b
  exact addRange_sound (addRange_sound (addOrder_sound h hk) (by omega) (by omega)) (by omega) (by omega)

def assumeNonZero (g : DiffGraph) (v : ValId) : DiffGraph := g.addRange v 1 (g.hi v)

def assume (g : DiffGraph) (c : Cmp) (a b : ValId) : DiffGraph :=
  match c with
  | .lt => g.assumeLe a b 1
  | .le => g.assumeLe a b 0
  | .gt => g.assumeLe b a 1
  | .ge => g.assumeLe b a 0
  | .eq => (g.assumeLe a b 0).assumeLe b a 0
  | .ne => if g.hi b = 0 then g.assumeNonZero a else if g.hi a = 0 then g.assumeNonZero b else g

theorem assume_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {c : Cmp} {a b : ValId}
    (hc : c.eval (env a).toNat (env b).toNat = true) : (g.assume c a b).Holds env := by
  have ha := h.bounds a
  have hb := h.bounds b
  cases c <;> simp only [Cmp.eval, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc <;>
    simp only [assume]
  case lt | le | gt | ge => exact assumeLe_sound h (by omega)
  case eq => exact assumeLe_sound (assumeLe_sound h (by omega)) (by omega)
  case ne =>
    split
    · exact addRange_sound h (by omega) ha.2
    · split
      · exact addRange_sound h (by omega) hb.2
      · exact h

/-- Facts learned on one side of `if a c b`, comparing the low `bits` bits. The side that
    falls through learns the negation, so `if i >= len { return }` leaves `i + 1 ≤ len`. -/
def refineCmp (g : DiffGraph) (c : Cmp) (a b : ValId) (taken : Bool) (bits : Nat := 64) : DiffGraph :=
  if g.hi a < 2^bits && g.hi b < 2^bits then g.assume (if taken then c else c.neg) a b else g

theorem refineCmp_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {c : Cmp} {a b : ValId}
    {taken : Bool} {bits : Nat}
    (hc : c.eval ((env a).toNat % 2^bits) ((env b).toNat % 2^bits) = taken) :
    (g.refineCmp c a b taken bits).Holds env := by
  unfold refineCmp
  split
  · rename_i fits
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fits
    have ha := h.bounds a
    have hb := h.bounds b
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
    apply assume_sound h
    cases taken
    · simpa [Cmp.eval_neg] using hc
    · simpa using hc
  · exact h

/-! ## Arithmetic -/

/-- `d = a + k`. Every known bound on `a` with enough slack carries over to `d`, which also
    proves that the addition did not wrap. -/
def stepAddConst (g : DiffGraph) (d a : ValId) (k : Nat) : DiffGraph :=
  let kept := (g.reach a).filter (k ≤ ·.2)
  if g.hi a + k < 2^64 || !kept.isEmpty then
    let carried := kept.filterMap fun p =>
      if g.offsets.contains p.1 then none else some ⟨d, p.1, p.2 - k⟩
    { (g.addEdges (⟨a, d, k⟩ :: tighten carried)).addRange d (g.lo a + k) (g.hi a + k) with
      offsets := d :: g.offsets }
  else g

theorem stepAddConst_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {d a : ValId} {k : Nat}
    (hd : env d = env a + BitVec.ofNat 64 k) : (g.stepAddConst d a k).Holds env := by
  unfold stepAddConst
  dsimp only
  split
  · rename_i ok
    have ha := h.bounds a
    have small : (env a).toNat + k < 2^64 := by
      rcases Bool.or_eq_true _ _ |>.mp ok with ok | ok
      · simp only [decide_eq_true_eq] at ok; omega
      · obtain ⟨p, hp⟩ := List.isEmpty_eq_false_iff_exists_mem.mp (Bool.not_eq_true' _ |>.mp ok)
        obtain ⟨hp, hk⟩ := List.mem_filter.mp hp
        have := reach_sound h p hp
        have := (env p.1).isLt
        simp only [decide_eq_true_eq] at hk
        omega
    have exact : (env d).toNat = (env a).toNat + k := by
      rw [hd, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega),
        Nat.mod_eq_of_lt small]
    suffices ((g.addEdges _).addRange d (g.lo a + k) (g.hi a + k)).Holds env from { this with }
    refine addRange_sound (addEdges_sound h fun e he => ?_) (by omega) (by omega)
    rcases List.mem_cons.mp he with rfl | he
    · simp [DiffEdge.holds, exact]
    · obtain ⟨p, hp, heq⟩ := List.mem_filterMap.mp (mem_tighten he)
      split at heq <;> cases heq
      obtain ⟨hp, hk⟩ := List.mem_filter.mp hp
      have := reach_sound h p hp
      simp only [decide_eq_true_eq] at hk
      simp only [DiffEdge.holds]
      omega
  · exact h

/-- `d = a - k`, when `k ≤ a` is known. This is the step of a countdown loop. -/
def stepSubConst (g : DiffGraph) (d a : ValId) (k : Nat) : DiffGraph :=
  let floor := g.lowerBound a
  if k ≤ floor then (g.addOrder d a k).addRange d (floor - k) (g.hi a - k) else g

theorem stepSubConst_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {d a : ValId} {k : Nat}
    (hd : env d = env a - BitVec.ofNat 64 k) : (g.stepSubConst d a k).Holds env := by
  unfold stepSubConst
  dsimp only
  split
  · have floor := lowerBound_sound h a
    have ha := h.bounds a
    have := (env a).isLt
    have exact : (env d).toNat = (env a).toNat - k := by
      rw [hd, BitVec.toNat_sub_of_le] <;>
        simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2^64 by omega)] <;> omega
    exact addRange_sound (addOrder_sound h (by omega)) (by omega) (by omega)
  · exact h

/-- `d = a - b`, when `b ≤ a` is known. The recorded sum turns a later `d ≥ k` into
    `b + k ≤ a`, which is how `s.len - i >= 4` admits a four-byte load at `i`. -/
def stepSubVar (g : DiffGraph) (d a b : ValId) : DiffGraph :=
  match g.slack b a with
  | some k => (g.addSum d b a).addRange d (max k (g.lo a - g.hi b)) (g.hi a - g.lo b)
  | none => g

theorem stepSubVar_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {d a b : ValId}
    (hd : env d = env a - env b) : (g.stepSubVar d a b).Holds env := by
  unfold stepSubVar
  split
  · rename_i k hk
    have := slack_sound h hk
    have ha := h.bounds a
    have hb := h.bounds b
    have exact : (env d).toNat = (env a).toNat - (env b).toNat := by
      rw [hd, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
    exact addRange_sound (addSum_sound h (by omega)) (by omega) (by omega)
  · exact h

/-- Bounds (r, k) with `a + b + k ≤ r`, from a sum `x + a = r` with `b + k ≤ x`. -/
def sumCaps (g : DiffGraph) (a b : ValId) : List (ValId × Nat) :=
  g.sums.flatMap fun s =>
    (if s.b == a then ((g.slack b s.a).map (s.sum, ·)).toList else []) ++
    (if s.a == a then ((g.slack b s.b).map (s.sum, ·)).toList else [])

theorem sumCaps_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {a b : ValId} :
    ∀ p ∈ g.sumCaps a b, (env a).toNat + (env b).toNat + p.2 ≤ (env p.1).toNat := by
  intro p hp
  obtain ⟨s, hs, hm⟩ := List.mem_flatMap.mp hp
  have sum := h.sums s hs
  unfold SumFact.holds at sum
  rcases List.mem_append.mp hm with hm | hm <;> split at hm
  all_goals first | cases hm | skip
  all_goals
    rename_i heq
    simp only [Option.mem_toList, Option.map_eq_some_iff] at hm
    obtain ⟨k, hk, rfl⟩ := hm
    have := slack_sound h hk
    rw [beq_iff_eq] at heq
    subst heq
    dsimp only
    omega

/-- `d = a + b`. Without a bound on both operands, `off + j` is known not to wrap when
    `j < n` and `n ≤ len - off`. -/
def stepAddVar (g : DiffGraph) (d a b : ValId) : DiffGraph :=
  let caps := g.sumCaps a b ++ g.sumCaps b a
  if g.hi a + g.hi b < 2^64 || !caps.isEmpty then
    ((g.addEdges (tighten (caps.map fun p => ⟨d, p.1, p.2⟩))).addSum a b d).addRange d
      (g.lo a + g.lo b) (g.hi a + g.hi b)
  else g

theorem stepAddVar_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {d a b : ValId}
    (hd : env d = env a + env b) : (g.stepAddVar d a b).Holds env := by
  unfold stepAddVar
  dsimp only
  have caps : ∀ p ∈ g.sumCaps a b ++ g.sumCaps b a,
      (env a).toNat + (env b).toNat + p.2 ≤ (env p.1).toNat := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact sumCaps_sound h p hp
    · have := sumCaps_sound h p hp; omega
  split
  · rename_i ok
    have ha := h.bounds a
    have hb := h.bounds b
    have small : (env a).toNat + (env b).toNat < 2^64 := by
      rcases Bool.or_eq_true _ _ |>.mp ok with ok | ok
      · simp only [decide_eq_true_eq] at ok; omega
      · obtain ⟨p, hp⟩ := List.isEmpty_eq_false_iff_exists_mem.mp (Bool.not_eq_true' _ |>.mp ok)
        have := caps p hp
        have := (env p.1).isLt
        omega
    have exact : (env d).toNat = (env a).toNat + (env b).toNat := by
      rw [hd, BitVec.toNat_add, Nat.mod_eq_of_lt small]
    refine addRange_sound (addSum_sound (addEdges_sound h fun e he => ?_) exact.symm) (by omega) (by omega)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (mem_tighten he)
    have := caps p hp
    simp only [DiffEdge.holds]
    omega
  · exact h

/-- `d = min(a, b)`, unsigned. -/
def stepMin (g : DiffGraph) (d a b : ValId) : DiffGraph :=
  ((g.addOrder d a 0).addOrder d b 0).addRange d (min (g.lo a) (g.lo b)) (min (g.hi a) (g.hi b))

theorem stepMin_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {d a b : ValId}
    (hd : (env d).toNat = min (env a).toNat (env b).toNat) : (g.stepMin d a b).Holds env := by
  have ha := h.bounds a
  have hb := h.bounds b
  exact addRange_sound (addOrder_sound (addOrder_sound h (by omega)) (by omega)) (by omega) (by omega)

/-- `d = a & b`. With `b = len - 1` and `len > 0`, the edge to `b` gives `d < len`. -/
def stepAndMask (g : DiffGraph) (d a b : ValId) : DiffGraph :=
  ((g.addOrder d a 0).addOrder d b 0).addRange d 0 (min (g.hi a) (g.hi b))

theorem stepAndMask_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {d a b : ValId}
    (hd : env d = env a &&& env b) : (g.stepAndMask d a b).Holds env := by
  have ha := h.bounds a
  have hb := h.bounds b
  have la : (env d).toNat ≤ (env a).toNat := by rw [hd, BitVec.toNat_and]; exact Nat.and_le_left
  have lb : (env d).toNat ≤ (env b).toNat := by rw [hd, BitVec.toNat_and]; exact Nat.and_le_right
  exact addRange_sound (addOrder_sound (addOrder_sound h (by omega)) (by omega)) (by omega) (by omega)

/-- `d = a & mask` for an immediate mask. -/
def stepAndConst (g : DiffGraph) (d a : ValId) (mask : Nat) : DiffGraph :=
  (g.addOrder d a 0).addRange d 0 (min (g.hi a) mask)

theorem stepAndConst_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {d a : ValId} {mask : Nat}
    (hd : (env d).toNat = (env a).toNat &&& mask) : (g.stepAndConst d a mask).Holds env := by
  have ha := h.bounds a
  have la : (env d).toNat ≤ (env a).toNat := by rw [hd]; exact Nat.and_le_left
  have lm : (env d).toNat ≤ mask := by rw [hd]; exact Nat.and_le_right
  exact addRange_sound (addOrder_sound h (by omega)) (by omega) (by omega)

/-- `d = a % b`, unsigned, when `b` is known to be nonzero. -/
def stepRem (g : DiffGraph) (d a b : ValId) : DiffGraph :=
  if 0 < g.lowerBound b then ((g.addOrder d a 0).addOrder d b 1).addRange d 0 (min (g.hi a) (g.hi b - 1)) else g

theorem stepRem_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {d a b : ValId}
    (hd : (env d).toNat = (env a).toNat % (env b).toNat) : (g.stepRem d a b).Holds env := by
  unfold stepRem
  split
  · have hb := lowerBound_sound h b
    have lt := Nat.mod_lt (env a).toNat (show (env b).toNat > 0 by omega)
    have le := Nat.mod_le (env a).toNat (env b).toNat
    have := h.bounds a
    have := h.bounds b
    exact addRange_sound (addOrder_sound (addOrder_sound h (by omega)) (by omega)) (by omega) (by omega)
  · exact h

/-- The low `bits` bits of a divisor are nonzero. Covers constants, `b > 0` and `b != 0`,
    since each of them leaves an interval that starts above zero. -/
def divGuardOk (g : DiffGraph) (b : ValId) (bits : Nat := 64) : Bool :=
  0 < g.lowerBound b && g.hi b < 2^bits

theorem divGuardOk_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {b : ValId} {bits : Nat}
    (ok : g.divGuardOk b bits = true) : (env b).toNat % 2^bits ≠ 0 := by
  simp only [divGuardOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  have := lowerBound_sound h b
  have := h.bounds b
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## Pruning -/

/-- Remove `v`, joining each edge into it with each edge out of it. -/
def eliminate (es : List DiffFact) (v : ValId) : List DiffFact :=
  let into := es.filter fun e => e.rhs == v && e.lhs != v
  let from_ := es.filter fun e => e.lhs == v && e.rhs != v
  tighten (into.flatMap (fun i => from_.map fun o => ⟨i.lhs, o.rhs, i.offset + o.offset⟩) ++
    es.filter fun e => e.lhs != v && e.rhs != v)

/-- Every edge, including those implied by sums. -/
def allEdges (g : DiffGraph) : List DiffFact :=
  g.diffs ++ g.sums.flatMap fun s => [⟨s.a, s.sum, g.lo s.b⟩, ⟨s.b, s.sum, g.lo s.a⟩]

def deadIds (live : List ValId) (es : List DiffFact) : List ValId :=
  ((es.flatMap fun e => [e.lhs, e.rhs]).filter (!live.contains ·)).eraseDups

/-- Forget every value that is not live. -/
def pruneDead (g : DiffGraph) (live : List ValId) : DiffGraph where
  diffs := (deadIds live g.allEdges).foldl eliminate (tighten g.allEdges)
  sums := g.sums.filter fun s => live.contains s.a && live.contains s.b && live.contains s.sum
  ranges := live.filterMap fun v => (g.ranges.find? (·.1 == v))
  offsets := g.offsets.filter live.contains

/-- `es'` proves at least as much between the same two values. -/
def Covers (es' : List DiffFact) (e : DiffFact) : Prop :=
  ∃ e' ∈ es', e'.lhs = e.lhs ∧ e'.rhs = e.rhs ∧ e.offset ≤ e'.offset

theorem tighten_covers {es : List DiffFact} {e : DiffFact} (h : e ∈ es) : Covers (tighten es) e := by
  suffices ∀ (es kept : List DiffFact), Covers kept e ∨ e ∈ es → Covers (es.foldl keepBest kept) e from
    this es [] (.inr h)
  intro es
  induction es with
  | nil => intro kept h; exact h.resolve_right (by simp)
  | cons x xs ih =>
    intro kept h
    refine ih _ ?_
    by_cases hx : e ∈ xs
    · exact .inr hx
    left
    unfold keepBest
    split
    · rename_i old
      rcases h with h | h
      · exact h
      · cases (List.mem_cons.mp h).resolve_right hx
        obtain ⟨k, hk, ok⟩ := List.any_eq_true.mp old
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
        exact ⟨k, hk, ok.1.1, ok.1.2, ok.2⟩
    · rename_i new
      rcases h with ⟨k, hk, hl, hr, ho⟩ | h
      · by_cases same : k.lhs = x.lhs ∧ k.rhs = x.rhs
        · refine ⟨x, List.mem_cons_self, same.1 ▸ hl, same.2 ▸ hr, ?_⟩
          have lt : ¬x.offset ≤ k.offset := fun le => new
            (List.any_eq_true.mpr ⟨k, hk, by simpa [same.1, same.2] using le⟩)
          omega
        · exact ⟨k, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hk, by
            simpa only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] using
              Decidable.not_and_iff_or_not.mp same⟩), hl, hr, ho⟩
      · cases (List.mem_cons.mp h).resolve_right hx
        exact ⟨e, List.mem_cons_self, rfl, rfl, Nat.le_refl _⟩

theorem eliminate_sound {es : List DiffFact} {env : Env} (h : ∀ e ∈ es, e.holds env) (v : ValId) :
    ∀ e ∈ eliminate es v, e.holds env := by
  intro e he
  rcases List.mem_append.mp (mem_tighten he) with he | he
  · obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp he
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
    obtain ⟨hi, hiv⟩ := List.mem_filter.mp hi
    obtain ⟨ho, hov⟩ := List.mem_filter.mp ho
    simp only [Bool.and_eq_true, beq_iff_eq] at hiv hov
    have h1 := h i hi
    have h2 := h o ho
    simp only [DiffEdge.holds, hiv.1, hov.1] at h1 h2 ⊢
    omega
  · exact h e (List.mem_filter.mp he).1

theorem allEdges_sound {g : DiffGraph} {env : Env} (h : g.Holds env) : ∀ e ∈ g.allEdges, e.holds env := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h.diffs e he
  · obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp he
    have sum := h.sums s hs
    have := h.bounds s.a
    have := h.bounds s.b
    unfold SumFact.holds at sum
    rcases List.mem_cons.mp he with rfl | he
    · simp only [DiffEdge.holds]; omega
    · cases List.mem_singleton.mp he
      simp only [DiffEdge.holds]; omega

theorem pruneDead_sound {g : DiffGraph} {env : Env} (h : g.Holds env) (live : List ValId) :
    (g.pruneDead live).Holds env where
  diffs := by
    suffices ∀ (vs : List ValId) (es : List DiffFact), (∀ e ∈ es, e.holds env) →
        ∀ e ∈ vs.foldl eliminate es, e.holds env from
      this _ _ fun e he => allEdges_sound h e (mem_tighten he)
    intro vs
    induction vs with
    | nil => intro es h; exact h
    | cons v vs ih => intro es h; exact ih _ (eliminate_sound h v)
  sums := fun s hs => h.sums s (List.mem_filter.mp hs).1
  ranges := fun p hp => by
    obtain ⟨v, _, hf⟩ := List.mem_filterMap.mp hp
    exact h.ranges p (List.mem_of_find?_eq_some hf)

/-- Everything that edges imply about two values, through any number of steps. -/
inductive Path (es : List DiffFact) : ValId → ValId → Nat → Prop where
  | nil (a : ValId) : Path es a a 0
  | step {e : DiffFact} {b : ValId} {k : Nat} (he : e ∈ es) (rest : Path es e.rhs b k) :
      Path es e.lhs b (e.offset + k)

theorem Path.mono {es es' : List DiffFact} (h : ∀ e ∈ es, Covers es' e) {a b k} (p : Path es a b k) :
    ∃ k' ≥ k, Path es' a b k' := by
  induction p with
  | nil a => exact ⟨0, Nat.le_refl _, .nil a⟩
  | @step e b k he _ ih =>
    obtain ⟨k', hk, p⟩ := ih
    obtain ⟨e', he', hl, hr, ho⟩ := h e he
    rw [← hr] at p
    exact ⟨e'.offset + k', by omega, hl ▸ .step he' p⟩

/-- Removing `v` loses nothing about the remaining values. The facts must be satisfiable,
    which rules out a loop from `v` to itself with a positive offset. -/
theorem eliminate_complete {es : List DiffFact} {env : Env} (h : ∀ e ∈ es, e.holds env) {v a b : ValId}
    {k : Nat} (p : Path es a b k) (ha : a ≠ v) (hb : b ≠ v) :
    ∃ k' ≥ k, Path (eliminate es v) a b k' := by
  let raw := (es.filter fun e => e.rhs == v && e.lhs != v).flatMap
      (fun i => (es.filter fun e => e.lhs == v && e.rhs != v).map
        fun o => (⟨i.lhs, o.rhs, i.offset + o.offset⟩ : DiffFact)) ++
    es.filter fun e => e.lhs != v && e.rhs != v
  suffices main : (a ≠ v → ∃ k' ≥ k, Path raw a b k') ∧
      (a = v → ∃ o ∈ es, o.lhs = v ∧ o.rhs ≠ v ∧ ∃ k', k ≤ o.offset + k' ∧ Path raw o.rhs b k') by
    obtain ⟨k', hk, p⟩ := main.1 ha
    obtain ⟨k'', hk', p⟩ := p.mono (es' := eliminate es v) fun e he => tighten_covers he
    exact ⟨k'', by omega, p⟩
  clear ha
  induction p with
  | nil a => exact ⟨fun _ => ⟨0, Nat.le_refl _, .nil a⟩, fun ha => absurd ha hb⟩
  | @step e b k he _ ih =>
    obtain ⟨away, at_⟩ := ih hb
    by_cases hr : e.rhs = v
    · obtain ⟨o, ho, hol, hor, k', hk, p⟩ := at_ hr
      constructor
      · intro hl
        refine ⟨e.offset + o.offset + k', by omega, ?_⟩
        refine Path.step (e := ⟨e.lhs, o.rhs, e.offset + o.offset⟩) (List.mem_append_left _ ?_) p
        exact List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [hr, hl]⟩,
          List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨ho, by simp [hol, hor]⟩, rfl⟩⟩
      · intro hl
        have loop := h e he
        simp only [DiffEdge.holds, hl, hr] at loop
        exact ⟨o, ho, hol, hor, k', by omega, p⟩
    · obtain ⟨k', hk, p⟩ := away hr
      constructor
      · intro hl
        exact ⟨e.offset + k', by omega,
          .step (List.mem_append_right _ (List.mem_filter.mpr ⟨he, by simp [hl, hr]⟩)) p⟩
      · intro hl
        exact ⟨e, he, hl, hr, k', by omega, p⟩

/-- Pruning keeps every fact between live values, including facts that went through dead ones. -/
theorem pruneDead_complete {g : DiffGraph} {env : Env} (h : g.Holds env) {live : List ValId} {a b : ValId}
    {k : Nat} (ha : a ∈ live) (hb : b ∈ live) (p : Path g.allEdges a b k) :
    ∃ k' ≥ k, Path (g.pruneDead live).diffs a b k' := by
  obtain ⟨k₀, hk₀, p⟩ := p.mono (es' := tighten g.allEdges) fun e he => tighten_covers he
  refine Exists.imp (fun _ h => ⟨Nat.le_trans hk₀ h.1, h.2⟩) (?_ : ∃ k' ≥ k₀, _)
  suffices ∀ (vs : List ValId) (es : List DiffFact) (k : Nat), (∀ v ∈ vs, v ∉ live) →
      (∀ e ∈ es, e.holds env) → Path es a b k → ∃ k' ≥ k, Path (vs.foldl eliminate es) a b k' from
    this _ _ k₀ (fun v hv => by
      have := List.mem_filter.mp (List.mem_eraseDups.mp hv)
      simpa using this.2) (fun e he => allEdges_sound h e (mem_tighten he)) p
  intro vs
  induction vs with
  | nil => intro es k _ _ p; exact ⟨k, Nat.le_refl _, p⟩
  | cons v vs ih =>
    intro es k hv h p
    have dead := hv v List.mem_cons_self
    obtain ⟨k', hk, p⟩ := eliminate_complete h (v := v) p (fun e => dead (e ▸ ha)) (fun e => dead (e ▸ hb))
    obtain ⟨k'', hk', p⟩ := ih _ k' (fun w hw => hv w (List.mem_cons_of_mem _ hw)) (eliminate_sound h v) p
    exact ⟨k'', by omega, p⟩

/-- Pruning changes no interval of a live value. -/
theorem pruneDead_interval (g : DiffGraph) {live : List ValId} {v : ValId} (hv : v ∈ live) :
    (g.pruneDead live).interval v = g.interval v := by
  have key : (live.filterMap fun w => g.ranges.find? (·.1 == w)).find? (·.1 == v) =
      g.ranges.find? (·.1 == v) := by
    induction live with
    | nil => cases hv
    | cons w ws ih =>
      by_cases hw : w = v
      · subst hw
        cases hf : g.ranges.find? (·.1 == w) with
        | some p => simp [hf, show p.1 = w by simpa using List.find?_some hf]
        | none =>
          simp only [List.filterMap_cons, hf]
          rw [List.find?_eq_none]
          intro p hp
          obtain ⟨u, _, hu⟩ := List.mem_filterMap.mp hp
          exact List.find?_eq_none.mp hf p (List.mem_of_find?_eq_some hu)
      · have ih := ih ((List.mem_cons.mp hv).resolve_left (Ne.symm hw))
        cases hf : g.ranges.find? (·.1 == w) with
        | none => simpa [List.filterMap_cons, hf] using ih
        | some p =>
          have hp : p.1 = w := by simpa using List.find?_some hf
          simp only [List.filterMap_cons, hf, List.find?_cons, hp, beq_eq_false_iff_ne.mpr hw]
          exact ih
  simp only [interval, pruneDead, key]

end DiffGraph
end MallowCert.Core
