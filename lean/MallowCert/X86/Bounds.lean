import MallowCert.X86.State
import MallowCert.Core.Caps

/-! Subsumption, relational bounds, memory access and call argument checks. -/
namespace MallowCert

/-! ## Decidable Subsumption with ValId Renaming + Proof of Soundness -/

def applyRen (ren : List (ValId × ValId)) (v : ValId) : ValId :=
  match ren.find? (fun p => p.1 == v) with
  | some (_, v') => v'
  | none => v

/-- A join may forget region details, but only scalars can flow into scalars.
    This applies to saved stack slots as well as to registers. -/
def capSubsumed (srcCap tgtCap : RegCap) (ren : List (ValId × ValId)) : Bool :=
  match tgtCap with
  | .scalar => srcCap == .scalar
  | .rawPtr => true
  | .optPtr rid n w fields =>
      decide (srcCap = .optPtr rid n w fields ∨ srcCap = .ptrRegion rid n w fields)
  | .ptrRegion ridT minT wrT fsT =>
      match srcCap with
      | .ptrRegion ridS minS wrS fsS =>
          (ridS == ridT) && decide (minT ≤ minS) && (!wrT || wrS) && decide (fsS = fsT)
      | _ => false
  | .sliceRegion ridT lenT esT wrT guardT =>
      match srcCap with
      | .sliceRegion ridS lenS esS wrS guardS =>
          (ridS == ridT) && (applyRen ren lenT == lenS) && (esS == esT) && (!wrT || wrS) && (!guardT || guardS)
      | _ => false

def flagSubsumed (srcF tgtF : FlagFact) (ren : List (ValId × ValId)) : Bool :=
  match tgtF with
  | .none => true
  | .cmpVals wT aT bT =>
      match srcF with
      | .cmpVals wS aS bS => (wS == wT) && (applyRen ren aT == aS) && (applyRen ren bT == bS)
      | _ => false
  | .cmpImm wT aT immT =>
      match srcF with
      | .cmpImm wS aS immS => (wS == wT) && (applyRen ren aT == aS) && (immS == immT)
      | _ => false
  | .testSelf wT aT =>
      match srcF with
      | .testSelf wS aS => (wS == wT) && (applyRen ren aT == aS)
      | _ => false

def slotsSubsumed (ren : List (ValId × ValId)) (src tgt : List Slot) : Bool :=
  tgt.all fun t => src.any fun a =>
    a.off == t.off && applyRen ren t.vid == a.vid && capSubsumed a.cap t.cap ren

/-- Indexed joins restrict the direct lookup to a bucket. Paths still use
    all edges, and slice checks can also use the state's intervals. -/
private structure BoundFacts where
  edges : List DiffEdge
  candidates : List DiffEdge
  interval : ValId → Interval := fun _ => Interval.full

private structure BoundFacts.Holds (f : BoundFacts) (env : ValId → BitVec 64) : Prop where
  edges : ∀ e ∈ f.edges, e.holds env
  candidates : f.candidates ⊆ f.edges
  interval : ∀ v, (f.interval v).contains (env v)

/-- Each rule proves the same unsigned, non-wrapping bound. -/
private structure BoundRule where
  test : BoundFacts → ValId → ValId → Nat → Bool
  sound : ∀ {f env}, BoundFacts.Holds f env → ∀ {idx len needed}, test f idx len needed = true →
    (env idx).toNat + needed ≤ (env len).toNat

namespace BoundRule

private def direct : BoundRule where
  test f idx len needed := f.candidates.any fun e =>
    e.lhs == idx && e.rhs == len && decide (needed ≤ e.offset)
  sound := by
    intro f env h idx len needed ok
    obtain ⟨e, he, ok⟩ := List.any_eq_true.mp ok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    have hd := h.edges e (h.candidates he)
    unfold DiffEdge.holds at hd
    rw [ok.1.1, ok.1.2] at hd
    omega

private def shortPath : BoundRule where
  test f idx len needed := (maxDiffSlack idx len f.edges 2).any (fun k => decide (needed ≤ k))
  sound := by
    intro f env h idx len needed ok
    cases hs : maxDiffSlack idx len f.edges 2 with
    | none => simp [hs] at ok
    | some k =>
      simp only [hs, Option.any_some, decide_eq_true_eq] at ok
      have := maxDiffSlack_sound env idx len f.edges h.edges 2 hs
      omega

private def fullPath : BoundRule where
  test f idx len needed := proveDiffLe idx len needed f.edges
  sound := by
    intro f env h idx len needed ok
    exact proveDiffLe_sound env idx len needed f.edges h.edges ok

private def intervals : BoundRule where
  test f idx len needed := decide ((f.interval idx).hi.toNat + needed ≤ (f.interval len).lo.toNat)
  sound := by
    intro f env h idx len needed ok
    exact Nat.le_trans (Nat.add_le_add_right (BitVec.le_def.mp (h.interval idx).2) needed)
      (Nat.le_trans (of_decide_eq_true ok) (BitVec.le_def.mp (h.interval len).1))

/-- An edge supplies the slack, and its endpoint is at most the length. -/
private def fromIndex : BoundRule where
  test f idx len needed := f.edges.any fun e =>
    e.lhs == idx && decide (needed ≤ e.offset) && decide ((f.interval e.rhs).hi ≤ (f.interval len).lo)
  sound := by
    intro f env h idx len needed accepted
    obtain ⟨e, he, ok⟩ := List.any_eq_true.mp accepted
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    have hd := h.edges e he
    unfold DiffEdge.holds at hd
    rw [ok.1.1] at hd
    have := BitVec.le_def.mp (BitVec.le_trans (h.interval e.rhs).2
      (BitVec.le_trans ok.2 (h.interval len).1))
    omega

/-- The lower bound on an edge's start plus its offset bounds the length below. -/
private def toLength : BoundRule where
  test f idx len needed := f.edges.any fun e =>
    e.rhs == len && decide ((f.interval idx).hi.toNat + needed ≤ (f.interval e.lhs).lo.toNat + e.offset)
  sound := by
    intro f env h idx len needed accepted
    obtain ⟨e, he, ok⟩ := List.any_eq_true.mp accepted
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    have hd := h.edges e he
    unfold DiffEdge.holds at hd
    rw [ok.1] at hd
    have := BitVec.le_def.mp (h.interval e.lhs).1
    have := BitVec.le_def.mp (h.interval idx).2
    omega

end BoundRule

private def edgeRules : List BoundRule := [.direct, .shortPath, .fullPath]
private def slackRules : List BoundRule := .intervals :: edgeRules ++ [.fromIndex, .toLength]

private def checkBounds (rules : List BoundRule) (f : BoundFacts) (idx len needed : Nat) : Bool :=
  rules.any (·.test f idx len needed)

private theorem checkBounds_sound {rules f env idx len needed} (h : BoundFacts.Holds f env)
    (ok : checkBounds rules f idx len needed = true) :
    (env idx).toNat + needed ≤ (env len).toNat := by
  obtain ⟨rule, _, accepted⟩ := List.any_eq_true.mp ok
  exact rule.sound h accepted

private def edgeLeVia (lhs rhs : ValId) (needed : Nat) (edges candidates : List DiffEdge) : Bool :=
  checkBounds edgeRules { edges, candidates } lhs rhs needed

private theorem edgeLeVia_sound (env : ValId → BitVec 64) (lhs rhs : ValId) (needed : Nat)
    (edges : List DiffEdge) (hedges : ∀ e ∈ edges, e.holds env)
    (candidates : List DiffEdge) (hc : candidates ⊆ edges)
    (h : edgeLeVia lhs rhs needed edges candidates = true) :
    (env lhs).toNat + needed ≤ (env rhs).toNat :=
  checkBounds_sound ⟨hedges, hc, fun v => Interval.full_contains (env v)⟩ h

def edgeLe (lhs rhs : ValId) (needed : Nat) (edges : List DiffEdge) : Bool :=
  edgeLeVia lhs rhs needed edges edges

theorem edgeLe_sound (env : ValId → BitVec 64) (lhs rhs : ValId) (needed : Nat)
    (edges : List DiffEdge) (hedges : ∀ e ∈ edges, e.holds env)
    (h : edgeLe lhs rhs needed edges = true) :
    (env lhs).toNat + needed ≤ (env rhs).toNat :=
  edgeLeVia_sound env lhs rhs needed edges hedges edges (fun _ h => h) h

/-- Decidable list equality that stops at a shared tail. A successor state
    extends the fact lists of its predecessor, so only new facts are compared.
    `ptr` is `withPtrEq`, which the compiler only accepts at concrete types. -/
@[specialize] def sameList [DecidableEq α]
    (ptr : (a b : List α) → (k : Unit → Bool) → (a = b → k () = true) → Bool)
    (hw : ∀ a b k h, ptr a b k h = k ()) : (as bs : List α) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
  | a :: as, b :: bs =>
    if head : a = b then
      match withPtrEqDecEq ptr hw as bs (fun _ => sameList ptr hw as bs) with
      | isTrue tail => isTrue (by rw [head, tail])
      | isFalse ne => isFalse (by simp [ne])
    else isFalse (by simp [head])

local infix:50 " =ₗ " => fun x y =>
  @decide (x = y) (withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y
    fun _ => sameList withPtrEq (fun _ _ _ _ => rfl) x y)

/-- Two descriptions of the same abstract state. The register maps have a
    finite domain, so this decides equality, including of the functions. -/
def AbsState.same (a b : AbsState) : Bool :=
  decide (a.nextVal = b.nextVal ∧ a.spDelta = b.spDelta ∧ a.initBytes = b.initBytes ∧
    a.flags = b.flags ∧ a.rdxSignExt = b.rdxSignExt) &&
  -- Comparisons and stores share the register tables with their successor.
  withPtrEq a.regVals b.regVals (fun _ => Reg.all.all fun r => decide (a.regVals r = b.regVals r))
    (fun h => by simp [h]) &&
  withPtrEq a.regCaps b.regCaps (fun _ => Reg.all.all fun r => decide (a.regCaps r = b.regCaps r))
    (fun h => by simp [h]) &&
  (a.intervals =ₗ b.intervals) && (a.tnums =ₗ b.tnums) && (a.diffs =ₗ b.diffs) &&
  (a.sums =ₗ b.sums) && (a.scaledBy =ₗ b.scaledBy) && (a.maskPrefixes =ₗ b.maskPrefixes) &&
  (a.sext32 =ₗ b.sext32) && (a.liveRegs =ₗ b.liveRegs) && (a.slots =ₗ b.slots) &&
  (a.pending =ₗ b.pending)

theorem AbsState.same_iff {a b : AbsState} : a.same b = true ↔ a = b := by
  constructor
  · intro h
    simp only [AbsState.same, withPtrEq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nv, sp, ib, fl, rx⟩, vals⟩, caps⟩, iv⟩, tn⟩, df⟩, sm⟩, sc⟩, mp⟩, sx⟩, lr⟩, sl⟩, pd⟩ := h
    have rv : a.regVals = b.regVals := funext fun r => vals r (Reg.mem_all r)
    have rc : a.regCaps = b.regCaps := funext fun r => caps r (Reg.mem_all r)
    cases a; cases b
    simp_all
  · rintro rfl
    simp [AbsState.same, withPtrEq]

/-- Index the source once per join, never once per PC. The bucket count
    depends on the number of facts, not the largest untrusted value ID.
    Prepending in reverse preserves the newest fact even with duplicates. -/
private def buckets (key : α → Nat) (n : Nat) (xs : List α) : Array (List α) :=
  xs.foldr (fun x a =>
    let i := key x % n
    a.setIfInBounds i (x :: a[i]?.getD [])) (Array.replicate n [])

private theorem buckets_size (key : α → Nat) (n : Nat) (xs : List α) :
    (buckets key n xs).size = n := by
  induction xs with
  | nil => simp [buckets]
  | cons _ _ ih => simpa [buckets] using ih

private theorem bucket_eq (key : α → Nat) (n i : Nat) (hi : i < n) (xs : List α) :
    (buckets key n xs)[i]? = some (xs.filter (fun x => key x % n == i)) := by
  induction xs with
  | nil => simp [buckets, hi]
  | cons x xs ih =>
    have bound : i < (buckets key n xs).size := by rwa [buckets_size]
    simp only [buckets, List.foldr_cons] at *
    by_cases h : key x % n = i
    · rw [h, Array.getElem?_setIfInBounds_self_of_lt bound, ih]
      simp [h]
    · rw [Array.getElem?_setIfInBounds_ne h, ih]
      simp [h]

/-- Small joins are cheaper to scan. Larger joins reuse one index for
    every target fact. Keep the original equality test within each bucket. -/
private def indexFacts (key : α → Nat) (xs : List α) (queries : Nat) : Array (List α) :=
  if queries < 16 then #[] else buckets key (xs.length + 1) xs

@[inline] private def lookupFacts (a : Array (List α)) (xs : List α) (k : Nat) : List α :=
  if a.size == 0 then xs else a[k % a.size]?.getD []

private theorem indexed_find (key : α → Nat) (xs : List α) (q k : Nat) :
    (lookupFacts (indexFacts key xs q) xs k).find? (fun x => key x == k) = xs.find? (fun x => key x == k) := by
  unfold indexFacts
  split
  · rfl
  · simp only [lookupFacts, buckets_size, beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero _), Bool.false_eq_true, ↓reduceIte, bucket_eq _ _ _ (Nat.mod_lt k (Nat.succ_pos _)),
      Option.getD_some, List.find?_filter]
    congr 1
    funext x
    by_cases h : key x = k <;> simp [h]

@[inline] private def rangesCover (src tgt : List (ValId × α)) (ren : List (ValId × ValId))
    (defaultVal : α) (covers : α → α → Bool) : Bool :=
  let byId := indexFacts Prod.fst src tgt.length
  tgt.all fun p =>
    let k := applyRen ren p.1
    let found := (lookupFacts byId src k).find? (fun x => x.1 == k)
    covers (factValue found defaultVal) p.2

private def diffsCover (src tgt : List DiffEdge) (ren : List (ValId × ValId)) : Bool :=
  let byLhs := indexFacts DiffEdge.lhs src tgt.length
  tgt.all fun e =>
    let lhs := applyRen ren e.lhs
    let rhs := applyRen ren e.rhs
    edgeLeVia lhs rhs e.offset src (lookupFacts byLhs src lhs)

private theorem indexed_mem {key : α → Nat} {xs : List α} {q k : Nat} {x : α}
    (h : x ∈ lookupFacts (indexFacts key xs q) xs k) : x ∈ xs := by
  unfold indexFacts at h
  split at h
  · exact h
  · simp only [lookupFacts, buckets_size, beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero _), Bool.false_eq_true, ↓reduceIte, bucket_eq _ _ _ (Nat.mod_lt k (Nat.succ_pos _)),
      Option.getD_some] at h
    exact (List.mem_filter.mp h).1

def subsumesRen (src tgt : AbsState) (ren : List (ValId × ValId)) : Bool :=
  Reg.all.all (fun r =>
    (applyRen ren (tgt.regVals r) == src.regVals r) &&
    capSubsumed (src.regCaps r) (tgt.regCaps r) ren) &&
  rangesCover src.intervals tgt.intervals ren ⟨0, BitVec.allOnes 64⟩ Interval.subsumedBy &&
  rangesCover src.tnums tgt.tnums ren Tnum.unknown Tnum.subsumedBy &&
  diffsCover src.diffs tgt.diffs ren &&
  tgt.sums.all (fun se =>
    src.sums.any (fun s2 =>
      (s2.a == applyRen ren se.a) && (s2.b == applyRen ren se.b) && (s2.sum == applyRen ren se.sum))) &&
  tgt.scaledBy.all (fun p =>
    src.scaledBy.any (fun q => q.scaled == applyRen ren p.scaled &&
      q.idx == applyRen ren p.idx && q.stride == p.stride && decide (q.extra ≤ p.extra))) &&
  (tgt.sext32.all (fun v => src.sext32.contains (applyRen ren v)) &&
   tgt.maskPrefixes.all (fun p => decide (MaskPrefixFact.mk p.k (applyRen ren p.vid) (applyRen ren p.count) p.bits ∈ src.maskPrefixes))) &&
  (tgt.liveRegs.all (fun rid => src.liveRegs.contains rid) &&
   tgt.pending.all (fun rid => src.pending.contains rid)) &&
  flagSubsumed src.flags tgt.flags ren &&
  (match tgt.rdxSignExt with | none => true | some w => src.rdxSignExt == some w) &&
  (src.spDelta == tgt.spDelta && decide (tgt.initBytes ≤ src.initBytes)) &&
  (slotsSubsumed ren src.slots tgt.slots && Reg.all.all (fun r => applyRen ren r.toNat == r.toNat))

theorem capSubsumed_sound {maxRid m env val srcCap tgtCap ren}
    (hsub : capSubsumed srcCap tgtCap ren = true)
    (hsrc : CapValid maxRid m env val srcCap) :
    CapValid maxRid m (fun v => env (applyRen ren v)) val tgtCap := by
  cases tgtCap with
  | scalar | rawPtr => trivial
  | optPtr rid n w fields =>
      simp only [capSubsumed, decide_eq_true_eq] at hsub
      rcases hsub with rfl | rfl
      · exact hsrc
      · exact fun _ => hsrc
  | ptrRegion ridT minT wrT fsT =>
      cases srcCap with
      | ptrRegion ridS minS wrS fsS =>
          simp only [capSubsumed, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            Bool.or_eq_true, Bool.not_eq_true'] at hsub
          rcases hsub with ⟨⟨⟨hrid, hmin⟩, hwr⟩, rfl⟩
          subst hrid
          rcases hsrc with ⟨hlt, r, hreg, halive, hbase, hlen, hnw, hrwr, hfields⟩
          refine ⟨hlt, r, hreg, halive, hbase, by omega, hnw, fun ht => ?_, hfields⟩
          rcases hwr with hf | hws
          · simp [ht] at hf
          · exact hrwr hws
      | _ => simp [capSubsumed] at hsub
  | sliceRegion ridT lenT esT wrT guardT =>
      cases srcCap with
      | sliceRegion ridS lenS esS wrS guardS =>
          simp only [capSubsumed, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
            Bool.not_eq_true'] at hsub
          rcases hsub with ⟨⟨⟨⟨hrid, hlenV⟩, hes⟩, hwr⟩, hgd⟩
          subst hrid; subst hes
          rcases hsrc with ⟨hlt, hes1, heslt, r, hreg, halive, hbase, hlen, hnw, hrwr, hfields, hguard⟩
          refine ⟨hlt, hes1, heslt, r, hreg, halive, hbase, ?_, hnw, fun ht => ?_, hfields, fun hg => ?_⟩
          · dsimp only; rw [hlenV]; exact hlen
          · rcases hwr with hf | hws
            · simp [ht] at hf
            · exact hrwr hws
          · rcases hgd with hf | hgs
            · simp [hg] at hf
            · exact hguard hgs
      | _ => simp [capSubsumed] at hsub

theorem slotsSubsumed_sound {maxRid m env ren stk ps pt}
    (hsub : slotsSubsumed ren ps pt = true)
    (hs : SlotsValid maxRid m env stk ps) :
    SlotsValid maxRid m (fun v => env (applyRen ren v)) stk pt := by
  intro p hp
  obtain ⟨q, hq, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp hsub p hp)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  dsimp only
  rw [← h.1.1, h.1.2]
  exact ⟨(hs q hq).1, capSubsumed_sound h.2 (hs q hq).2⟩

theorem subsumesRen_sound {maxRid globals s src tgt ren env}
    (hsub : subsumesRen src tgt ren = true)
    (hs : Satisfies maxRid globals s src env) :
    Satisfies maxRid globals s tgt (fun v => env (applyRen ren v)) := by
  simp only [subsumesRen, rangesCover, diffsCover, indexed_find, Bool.and_eq_true] at hsub
  rcases hsub with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hregs, hivs⟩, htns⟩, hdiffs⟩, hsums⟩, hscaled⟩, ⟨hsx, hmasks⟩⟩, hlive, hpending⟩, hfl⟩, hrdx⟩, ⟨hsp, hinit⟩⟩, hpush⟩
  rw [List.all_eq_true] at hregs hivs htns hdiffs hsums hscaled hsx hmasks hlive hpending
  refine
    { memWf := hs.memWf
      regVals := fun r => by
        have hr := hregs r (Reg.mem_all r)
        simp only [Bool.and_eq_true, beq_iff_eq] at hr
        rw [hr.1]; exact hs.regVals r
      regCaps := fun r => by
        have hr := hregs r (Reg.mem_all r)
        simp only [Bool.and_eq_true] at hr
        exact capSubsumed_sound hr.2 (hs.regCaps r)
      intervals := fun p hp =>
        Interval.subsumedBy_sound (hivs p hp) (hs.getInterval_sound (applyRen ren p.1))
      tnums := fun p hp =>
        Tnum.subsumedBy_sound (htns p hp) (hs.getTnum_sound (applyRen ren p.1))
      diffs := fun e he => by
        unfold DiffEdge.holds
        exact edgeLeVia_sound env _ _ _ src.diffs hs.diffs _ (fun _ hd => indexed_mem hd) (hdiffs e he)
      sums := fun se hse => by
        have hany := hsums se hse
        rw [List.any_eq_true] at hany
        rcases hany with ⟨s2, hs2mem, hs2eq⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hs2eq
        rcases hs2eq with ⟨⟨ha, hb⟩, hsm⟩
        have h := hs.sums s2 hs2mem
        rwa [ha, hb, hsm] at h
      scaledBy := fun p hp => by
        obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp (hscaled p hp)
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at eq
        obtain ⟨k, hk, val⟩ := hs.scaledBy q hq
        rw [eq.1.1.1, eq.1.1.2, eq.1.2] at val
        exact ⟨k, Nat.le_trans hk eq.2, val⟩
      maskPrefixes := fun p hp => hs.maskPrefixes _ (of_decide_eq_true (hmasks p hp))
      sext32 := fun v hv => hs.sext32 _ (List.contains_iff_mem.mp (hsx v hv))
      pending := fun id h => hs.pending id (List.contains_iff_mem.mp (hpending id h))
      liveRegs := fun rid hrid => by
        have hc := hlive rid hrid
        simp only [List.contains_eq_mem, decide_eq_true_eq] at hc
        exact hs.liveRegs rid hc
      flags := by
        cases hfT : tgt.flags with
        | none => trivial
        | cmpVals wT aT bT =>
            cases hfS : src.flags with
            | cmpVals wS aS bS =>
                simp only [hfT, hfS, flagSubsumed, Bool.and_eq_true, beq_iff_eq] at hfl
                rcases hfl with ⟨⟨hw, ha⟩, hb⟩
                subst hw
                have h := hs.flags; simp only [hfS, FlagFact.holds] at h
                simp only [FlagFact.holds, ha, hb]; exact h
            | _ => simp [hfT, hfS, flagSubsumed] at hfl
        | cmpImm wT aT immT =>
            cases hfS : src.flags with
            | cmpImm wS aS immS =>
                simp only [hfT, hfS, flagSubsumed, Bool.and_eq_true, beq_iff_eq] at hfl
                rcases hfl with ⟨⟨hw, ha⟩, hi⟩
                subst hw; subst hi
                have h := hs.flags; simp only [hfS, FlagFact.holds] at h
                simp only [FlagFact.holds, ha]; exact h
            | _ => simp [hfT, hfS, flagSubsumed] at hfl
        | testSelf wT aT =>
            cases hfS : src.flags with
            | testSelf wS aS =>
                simp only [hfT, hfS, flagSubsumed, Bool.and_eq_true, beq_iff_eq] at hfl
                rcases hfl with ⟨hw, ha⟩
                subst hw
                have h := hs.flags; simp only [hfS, FlagFact.holds] at h
                simp only [FlagFact.holds, ha]; exact h
            | _ => simp [hfT, hfS, flagSubsumed] at hfl
      rdxSignExt := by
        cases hopt : tgt.rdxSignExt with
        | none => trivial
        | some w =>
            simp only [hopt, beq_iff_eq] at hrdx
            have h := hs.rdxSignExt
            rw [hrdx] at h; exact h
      spDelta := by
        simp only [beq_iff_eq] at hsp
        rw [← hsp]; exact hs.spDelta
      initialized := by
        simp only [beq_iff_eq, decide_eq_true_eq] at hsp hinit
        intro k lo hi
        exact hs.initialized k (by omega) (by omega)
      slots := slotsSubsumed_sound hpush.1 hs.slots
      saved := fun r hr => by
        rw [eq_of_beq (List.all_eq_true.mp hpush.2 r hr)]
        exact hs.saved r hr }

/-- A derived successor invariant is the postcondition itself, so it carries
    no join obligation. Any other successor needs the full subsumption check. -/
def subsumes (src tgt : AbsState) (ren : List (ValId × ValId)) : Bool :=
  withPtrEq src tgt (fun _ => src.same tgt || subsumesRen src tgt ren)
    (fun h => by simp [AbsState.same_iff, h])

theorem subsumes_refl (a : AbsState) (ren : List (ValId × ValId)) : subsumes a a ren = true := by
  simp [subsumes, withPtrEq, AbsState.same_iff.mpr]

theorem subsumes_sound {maxRid globals s src tgt ren env}
    (hsub : subsumes src tgt ren = true) (hs : Satisfies maxRid globals s src env) :
    ∃ env', Satisfies maxRid globals s tgt env' := by
  rcases Bool.or_eq_true_iff.mp hsub with same | join
  · exact ⟨env, AbsState.same_iff.mp same ▸ hs⟩
  · exact ⟨_, subsumesRen_sound join hs⟩

/-! ## Memory Access, Division, Call, and Transfer Checking -/

/-- A fixed-size layout or global can be indexed. Check the entire range
    of possible starts, including both endpoints of the index interval. -/
def checkFixedAccess (a : AbsState) (index : Option Reg) (scale disp n size : Nat)
    (fields : FieldSpans) (wr : Bool) : Bool :=
  match index with
  | none => decide (disp + n ≤ size) && (!wr || rawWriteOK fields disp (disp + n))
  | some ix =>
    let iv := a.getInterval (a.regVals ix)
    let stop := iv.hi.toNat * scale + disp + n
    decide (scale < 2^64) && decide (stop ≤ size) &&
      (!wr || rawWriteOK fields (iv.lo.toNat * scale + disp) stop)

theorem checkFixedAccess_sound {maxRid globals s a env index scale disp n size wr rid r}
    (hs : Satisfies maxRid globals s a env)
    (hr : s.mem.regions rid = some r) (ha : r.alive = true) (hnf : r.inFlight = false)
    (hw : wr = false ∨ r.writable = true) (hnw : r.base.toNat + r.span < 2^64) (hlen : size ≤ r.len)
    (h : checkFixedAccess a index scale disp n size r.fields wr = true) :
    let offset := match (generalizing := false) index with
      | some ix => s.regs.get ix * BitVec.ofNat 64 scale
      | none => 0#64
    s.mem.canAccess rid (r.base + offset + BitVec.ofInt 64 (Int.ofNat disp)) n wr = true := by
  have hsp : r.len ≤ r.span := r.len_le_span
  cases index <;> simp only [checkFixedAccess, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h ⊢
  case none =>
    exact ptrAccessNoIdx_sound s.mem rid r hr ha hnf hw hnw disp n (Nat.le_trans h.1 hlen) h.2
  case some ix =>
    rw [hs.regVals ix]
    have iv := hs.getInterval_sound (a.regVals ix)
    have hlo := Nat.mul_le_mul_right scale (BitVec.le_def.mp iv.1)
    have hhi := Nat.mul_le_mul_right scale (BitVec.le_def.mp iv.2)
    refine ptrAccess_sound s.mem rid r hr ha hnf hw hnw disp n _ scale (by omega) h.1.1 ?_
    exact h.2.imp_right fun ok => rawWriteOK_mono ok (by omega) (by omega)

def checkSlack (a : AbsState) (idx len needed : Nat) : Bool :=
  checkBounds slackRules ⟨a.diffs, a.diffs, a.getInterval⟩ idx len needed

theorem checkSlack_sound {maxRid globals s a env idx len needed}
    (hs : Satisfies maxRid globals s a env) (h : checkSlack a idx len needed = true) :
    (env idx).toNat + needed ≤ (env len).toNat :=
  checkBounds_sound ⟨hs.diffs, fun _ he => he, hs.getInterval_sound⟩ h

-- Exercise each rule in isolation as well as through the public checker:
-- a longer path search could otherwise mask a broken fast path.
private def slackCase (rule : BoundRule) (edges : List DiffEdge)
    (ivs : List (ValId × Interval) := []) : Bool :=
  let a : AbsState :=
    { regVals := Reg.toNat, regCaps := fun _ => .scalar, nextVal := 16
      intervals := ivs, tnums := [], diffs := edges, sums := [], scaledBy := []
      liveRegs := [], flags := .none, rdxSignExt := none, spDelta := 0, slots := [] }
  let test := rule.test ⟨edges, edges, a.getInterval⟩ 0 1
  test 2 && !test 3 && !test (2^64 + 2) &&
    checkSlack a 0 1 2 && !checkSlack a 0 1 3 && !checkSlack a 0 1 (2^64 + 2)

-- Reverse edge order forces one relaxation pass per hop.
#guard slackCase .direct [⟨0,1,2⟩]
#guard slackCase .shortPath [⟨2,1,1⟩, ⟨0,2,1⟩]
#guard slackCase .fullPath [⟨3,1,1⟩, ⟨2,3,0⟩, ⟨0,2,1⟩]

-- The exact upper endpoint fits. One more would wrap a 64-bit addition.
#guard slackCase .intervals [] [(0, ⟨0, 0xfffffffffffffffd⟩), (1, .singleton 0xffffffffffffffff)]
#guard slackCase .fromIndex [⟨0,2,2⟩] [(2, ⟨0, 8⟩), (1, ⟨8, 10⟩)]
#guard slackCase .toLength [⟨2,1,1⟩] [(0, ⟨0, 7⟩), (2, ⟨8, 10⟩)]

/-- The index can be a scaled value, or a byte cursor bounded by one.
    Credit slack in bytes before rounding the remainder to elements. -/
private def byteLimit (a : AbsState) (ix len es bytes : Nat) (guarded : Bool)
    (p : ScaledBy) (credit : Nat) : Bool :=
  let need := Core.elements (p.extra + bytes - credit) es
  p.stride == es && (if ix == p.scaled then credit == 0 else checkSlack a ix p.scaled credit) &&
    ((p.idx == len && need == 0) || checkSlack a p.idx len need ||
      (guarded && (decide ((a.getInterval p.idx).hi.toNat + need ≤ 2^32) ||
        decide (((a.getTnum p.idx).val ||| (a.getTnum p.idx).mask).toNat + need ≤ 2^32))))

private theorem byteLimit_sound {maxRid globals s a env ix len es bytes guarded p credit span}
    (hs : Satisfies maxRid globals s a env) (pos : 0 < es)
    (size : (env len).toNat * es ≤ span) (guardSize : guarded = true → 2^32 * es ≤ span)
    (mem : p ∈ a.scaledBy) (ok : byteLimit a ix len es bytes guarded p credit = true) :
    (env ix).toNat + bytes ≤ span := by
  let need := Core.elements (p.extra + bytes - credit) es
  simp only [byteLimit,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨stride,cursor⟩,bound⟩ := ok
  have le : (env ix).toNat + credit ≤ (env p.scaled).toNat := by
    split at cursor
    · rename_i eq
      simp [eq,eq_of_beq cursor]
    exact checkSlack_sound hs cursor
  have fit : ((env p.idx).toNat + need) * es ≤ span := by
    rcases bound with (⟨eq,hz⟩ | h) | ⟨gd,h⟩
    · simpa [need,eq,hz] using size
    · exact Nat.le_trans (Nat.mul_le_mul_right es (checkSlack_sound hs h)) size
    · apply Nat.le_trans _ (guardSize gd)
      apply Nat.mul_le_mul_right
      rcases h with h | h
      · exact Nat.le_trans (Nat.add_le_add_right (BitVec.le_def.mp (hs.getInterval_sound p.idx).2) _) h
      · exact Nat.le_trans (Nat.add_le_add_right (Tnum.le_val_or_mask (hs.getTnum_sound p.idx)) _) h
  obtain ⟨k,hk,hval⟩ := hs.scaledBy p mem
  rw [stride] at hval
  have mod := Nat.mod_le ((env p.idx).toNat * es + k) (2^64)
  have pad : p.extra + bytes - credit ≤ need * es := Core.elements_cover pos
  rw [Nat.add_mul] at fit
  omega

/-- Check if a `MemOp` access (`isWrite = false` load, `true` store) is provably safe. -/
def checkAccessBytes (maxRid : Nat) (globals : List GlobalSpec) (abs : AbsState)
    (memOp : MemOp) (isWrite : Bool) (accBytes : Nat) : Bool :=
  if memOp.disp < 0 then false
  else
    let dispNat := memOp.disp.toNat
    match memOp.global with
    | some gid =>
        match memOp.base with
        | some _ => false
        | none =>
            match globals.find? (fun g => g.rid == gid) with
            | none => false
            | some g =>
                decide (gid < maxRid) && abs.liveRegs.contains gid && (!isWrite || g.writable) &&
                checkFixedAccess abs memOp.index memOp.scale dispNat accBytes g.size g.fields isWrite
    | none =>
        match memOp.base with
        | none => false
        | some baseReg =>
            match abs.regCaps baseReg with
            | .scalar | .rawPtr | .optPtr _ _ _ _ => false
            | .ptrRegion rid minB wr fields =>
                decide (rid < maxRid) && abs.liveRegs.contains rid && (!isWrite || wr) &&
                checkFixedAccess abs memOp.index memOp.scale dispNat accBytes minB fields isWrite
            | .sliceRegion rid lenVal es wr guarded =>
                decide (rid < maxRid) && decide (es ≥ 1) && decide (es < 2^64) &&
                abs.liveRegs.contains rid && (!isWrite || wr) &&
                let needed := Core.elements (dispNat + accBytes) es
                match memOp.index with
                | none =>
                    decide (needed ≤ (abs.getInterval lenVal).lo.toNat) ||
                    (guarded && decide (needed ≤ 2^32))
                | some ix =>
                    let ixVal := abs.regVals ix
                    let iv := abs.getInterval ixVal
                    let tn := abs.getTnum ixVal
                    let u32Bound :=
                      decide (iv.hi.toNat + needed ≤ 2^32) ||
                      decide ((tn.val ||| tn.mask).toNat + needed ≤ 2^32)
                    (memOp.scale == es && (checkSlack abs ixVal lenVal needed || (guarded && u32Bound))) ||
                    (memOp.scale == 1 && abs.scaledBy.any (fun p =>
                      byteLimit abs ixVal lenVal es (dispNat + accBytes) guarded p 0 ||
                      byteLimit abs ixVal lenVal es (dispNat + accBytes) guarded p (dispNat + accBytes)))

def regionOf : RegCap → Option RegionId
  | .scalar | .rawPtr => none
  | .optPtr rid .. | .ptrRegion rid .. | .sliceRegion rid .. => some rid

def accessRegion (a : AbsState) (m : MemOp) : Option RegionId :=
  m.global.orElse fun _ => m.base.bind (regionOf ∘ a.regCaps)

/-- Retain the identity of the authorizing capability as well as the bounds.
    A valid access in some unrelated region would not establish confinement. -/
theorem checkAccessBytes_region {maxRid globals s abs env memOp isWrite accBytes}
    (hs : Satisfies maxRid globals s abs env)
    (hchk : checkAccessBytes maxRid globals abs memOp isWrite accBytes = true) :
    ∃ rid, accessRegion abs memOp = some rid ∧ rid < maxRid ∧
      s.mem.canAccess rid (evalMemAddr s.regs s.mem memOp) accBytes isWrite = true := by
  unfold checkAccessBytes at hchk
  split at hchk
  · simp at hchk
  · rename_i hdisp_not_neg
    have hdisp_eq : BitVec.ofInt 64 memOp.disp = BitVec.ofInt 64 (Int.ofNat memOp.disp.toNat) := by
      congr 1; rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg (Int.not_lt.mp hdisp_not_neg)]
    cases hglob : memOp.global with
    | some gid =>
        simp only [hglob] at hchk
        cases hbase : memOp.base with
        | some _ => simp [hbase] at hchk
        | none =>
            simp only [hbase] at hchk
            cases hgf : globals.find? (fun g => g.rid == gid) with
            | none => simp [hgf] at hchk
            | some g =>
                simp only [hgf, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem,
                  Bool.or_eq_true, Bool.not_eq_true'] at hchk
                rcases hchk with ⟨⟨⟨hlt, hlive⟩, hwr⟩, hidxChk⟩
                have hgmem := List.mem_of_find?_eq_some hgf
                have hgid : g.rid = gid := by simpa using List.find?_some hgf
                have ⟨_, r, hr_reg, hr_alive, hr_len, hr_nw, hr_wr, _, hf⟩ := hs.memWf.2 g hgmem
                rw [hgid] at hr_reg
                have ⟨_, r', hr'_reg, _, hr'_nf, _⟩ := hs.liveRegs gid hlive
                rw [hr_reg] at hr'_reg; cases hr'_reg
                have hwr_prop : isWrite = false ∨ r.writable = true := by
                  rcases hwr with h | h
                  · exact Or.inl h
                  · exact Or.inr (hr_wr h)
                refine ⟨gid, by simp [accessRegion, hglob], hlt, ?_⟩
                unfold evalMemAddr
                simp only [hglob, hr_reg, hdisp_eq]
                rw [← hf] at hidxChk
                have access := checkFixedAccess_sound hs hr_reg hr_alive hr'_nf hwr_prop hr_nw hr_len hidxChk
                exact access
    | none =>
        simp only [hglob] at hchk
        cases hbase : memOp.base with
        | none => simp [hbase] at hchk
        | some baseReg =>
            simp only [hbase] at hchk
            have hcap := hs.regCaps baseReg
            cases hrc : abs.regCaps baseReg with
            | scalar | rawPtr | optPtr _ _ _ _ => simp [hrc] at hchk
            | ptrRegion rid minB wr fields =>
                simp only [hrc, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem,
                  Bool.or_eq_true, Bool.not_eq_true'] at hchk
                rw [hrc] at hcap
                rcases hchk with ⟨⟨⟨hlt, hlive⟩, hwr⟩, hidxChk⟩
                rcases hcap with ⟨_, r, hr_reg, hr_alive, hr_base, hr_min, hr_nw, hr_wr, hf⟩
                have ⟨_, r', hr'_reg, _, hr'_nf, _⟩ := hs.liveRegs rid hlive
                rw [hr_reg] at hr'_reg; cases hr'_reg
                have hwr_prop : isWrite = false ∨ r.writable = true := by
                  rcases hwr with h | h
                  · exact Or.inl h
                  · exact Or.inr (hr_wr h)
                refine ⟨rid, by simp [accessRegion, hglob, hbase, hrc, regionOf], hlt, ?_⟩
                unfold evalMemAddr
                simp only [hglob, hbase, hr_base, hdisp_eq]
                rw [← hf] at hidxChk
                have access := checkFixedAccess_sound hs hr_reg hr_alive hr'_nf hwr_prop hr_nw hr_min hidxChk
                exact access
            | sliceRegion rid lenVal es wr guarded =>
                simp only [hrc, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem,
                  Bool.or_eq_true, Bool.not_eq_true'] at hchk
                rw [hrc] at hcap
                rcases hchk with ⟨⟨⟨⟨⟨hlt, hes1⟩, heslt⟩, hlive⟩, hwr⟩, hidxChk⟩
                rcases hcap with ⟨_, _, _, r, hr_reg, hr_alive, hr_base, hr_len, hr_nw, hr_wr, hf, hr_guard⟩
                have ⟨_, r', hr'_reg, _, hr'_nf, _⟩ := hs.liveRegs rid hlive
                rw [hr_reg] at hr'_reg; cases hr'_reg
                have hwr_prop : isWrite = false ∨ r.writable = true := by
                  rcases hwr with h | h
                  · exact Or.inl h
                  · exact Or.inr (hr_wr h)
                refine ⟨rid, by simp [accessRegion, hglob, hbase, hrc, regionOf], hlt, ?_⟩
                unfold evalMemAddr
                simp only [hglob, hbase, hr_base, hdisp_eq]
                cases hix : memOp.index with
                | none =>
                    simp only [hix, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hidxChk ⊢
                    rcases hidxChk with hlen_ok | ⟨hgd, hneed_ok⟩
                    · have hlen_iv := hs.getInterval_sound lenVal
                      have hlo : (abs.getInterval lenVal).lo.toNat ≤ (env lenVal).toNat := BitVec.le_def.mp hlen_iv.1
                      exact sliceAccessNoIdx_sound s.mem rid r hr_reg hr_alive hr'_nf hwr_prop hr_nw hf
                        es (env lenVal).toNat memOp.disp.toNat accBytes hes1 heslt hr_len (Nat.le_trans hlen_ok hlo)
                    · exact guardedSliceAccessNoIdx_sound s.mem rid r hr_reg hr_alive hr'_nf hwr_prop hr_nw hf
                        es memOp.disp.toNat accBytes hes1 heslt (hr_guard hgd).2 hneed_ok
                | some ix =>
                    simp only [hix, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hidxChk ⊢
                    rw [hs.regVals ix]
                    rcases hidxChk with ⟨hscale, slack | ⟨hgd, u32b⟩⟩ | ⟨hscale, scaled⟩
                    · rw [hscale]
                      exact sliceAccess_sound s.mem rid r hr_reg hr_alive hr'_nf hwr_prop hf hr_nw
                        es (env lenVal).toNat memOp.disp.toNat accBytes _ hes1 heslt hr_len
                        (checkSlack_sound hs slack)
                    · rw [hscale]
                      have hbound : (env (abs.regVals ix)).toNat + Core.elements (memOp.disp.toNat + accBytes) es ≤ 2^32 := by
                        rcases u32b with hiv | htn
                        · have hle : (env (abs.regVals ix)).toNat ≤ (abs.getInterval (abs.regVals ix)).hi.toNat :=
                            BitVec.le_def.mp (hs.getInterval_sound _).2
                          omega
                        · have hle := Tnum.le_val_or_mask (hs.getTnum_sound (abs.regVals ix))
                          omega
                      exact guardedSliceAccess_sound s.mem rid r hr_reg hr_alive hr'_nf hwr_prop hf hr_nw
                        es memOp.disp.toNat accBytes _ hes1 heslt (hr_guard hgd).2 hbound
                    · rw [hscale]
                      obtain ⟨p,hp,ok⟩ := List.any_eq_true.mp scaled
                      have sz : (env lenVal).toNat * es ≤ r.span := hr_len ▸ r.len_le_span
                      have gd : guarded = true → 2^32 * es ≤ r.span := by
                        intro h
                        have := (hr_guard h).2
                        have := r.guardLen_le_span
                        omega
                      refine ptrAccess_sound s.mem rid r hr_reg hr_alive hr'_nf hwr_prop hr_nw
                        memOp.disp.toNat accBytes _ 1 ?_ (by decide) (Or.inr (by simp [hf, rawWriteOK]))
                      rcases Bool.or_eq_true_iff.mp ok with ok | ok <;>
                        have := byteLimit_sound hs hes1 sz gd hp ok <;> omega

theorem checkAccessBytes_sound {maxRid globals s abs env memOp isWrite accBytes}
    (hs : Satisfies maxRid globals s abs env)
    (hchk : checkAccessBytes maxRid globals abs memOp isWrite accBytes = true) :
    (findValidRegion s.mem (evalMemAddr s.regs s.mem memOp) accBytes isWrite maxRid).isSome = true := by
  obtain ⟨_, _, lt, ok⟩ := checkAccessBytes_region hs hchk
  exact findValidRegion_isSome lt ok

def checkMemAccess (maxRid : Nat) (globals : List GlobalSpec) (abs : AbsState)
    (m : MemOp) (wr : Bool) : Bool :=
  checkAccessBytes maxRid globals abs m wr m.width.bytes

theorem checkMemAccess_sound {maxRid globals s abs env memOp isWrite}
    (hs : Satisfies maxRid globals s abs env)
    (hchk : checkMemAccess maxRid globals abs memOp isWrite = true) :
    (findValidRegion s.mem (evalMemAddr s.regs s.mem memOp) memOp.width.bytes isWrite maxRid).isSome = true :=
  checkAccessBytes_sound hs hchk

/-- Calls return their borrows. The linker checks retained globals separately. -/
def callLive (a : AbsState) (_io : Bool) (_args : List CallArgCheck) : List RegionId :=
  a.liveRegs

def callPending (a : AbsState) (_io : Bool) (_args : List CallArgCheck) : List RegionId :=
  a.pending

/-- Mutable pointers must retain the same field protections at a call.
    A mutable byte slice cannot reinterpret a protected record. -/
def checkCallArg (maxRid : Nat) (abs : AbsState) (chk : CallArgCheck) : Bool :=
  match chk with
  | .scalar => true
  | .ptrRegion r minB wr fs =>
      match abs.regCaps r with
      | .ptrRegion rid b w fields =>
          decide (rid < maxRid) && abs.liveRegs.contains rid && decide (minB ≤ b) &&
            (!wr || (w && decide (fields = fs)))
      | .sliceRegion rid _ _ w _ =>
          decide (rid < maxRid) && abs.liveRegs.contains rid && (minB == 0) &&
            (!wr || (w && decide ([] = fs)))
      | _ => false
  | .sliceRegion pr lr es wr =>
      match abs.regCaps pr with
      | .sliceRegion rid lenV es' w _ =>
          decide (rid < maxRid) && abs.liveRegs.contains rid && (es' == es) && (!wr || w) &&
          (lenV == abs.regVals lr || proveDiffLe (abs.regVals lr) lenV 0 abs.diffs)
      | .ptrRegion rid minB w fields =>
          decide (rid < maxRid) && abs.liveRegs.contains rid && (!wr || (w && decide (fields = []))) &&
          decide ((abs.getInterval (abs.regVals lr)).hi.toNat * es ≤ minB)
      | _ => false

theorem canBorrow_sound {maxRid globals s abs env rid reg addr n wr fs}
    (hs : Satisfies maxRid globals s abs env) (live : rid ∈ abs.liveRegs)
    (hr : s.mem.regions rid = some reg) (base : addr = reg.base) (fit : n ≤ reg.len)
    (perm : wr = false ∨ (reg.writable = true ∧ reg.fields = fs)) :
    s.mem.canBorrow maxRid addr n wr fs = true := by
  obtain ⟨hlt, r, hr', ha, hnf, hnw⟩ := hs.liveRegs rid live
  rw [hr] at hr'; cases hr'
  have hnw_len : reg.base.toNat + reg.len < 2^64 := by
    have := reg.len_le_span; omega
  refine List.any_eq_true.mpr ⟨rid, List.mem_range.mpr hlt, ?_⟩
  simp only [hr, ha, hnf, base, fit, hnw_len, Bool.not_false, beq_self_eq_true, decide_true,
    Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq]
  exact perm

theorem checkCallArg_sound {maxRid globals s abs env chk}
    (hs : Satisfies maxRid globals s abs env)
    (hchk : checkCallArg maxRid abs chk = true) :
    chk.holds s.mem maxRid s.regs = true := by
  cases chk with
  | scalar => rfl
  | ptrRegion r minB wr fs =>
      have hcap := hs.regCaps r
      cases hrc : abs.regCaps r <;> rw [hrc] at hcap <;>
        simp only [checkCallArg, hrc, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
          beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.false_eq_true] at hchk
      case ptrRegion =>
          obtain ⟨⟨⟨_, live⟩, hmin⟩, perm⟩ := hchk
          obtain ⟨_, reg, hr, _, hb, hl, _, hw, hf⟩ := hcap
          exact canBorrow_sound hs live hr hb (Nat.le_trans hmin hl)
            (perm.imp_right fun h => ⟨hw h.1, hf.trans h.2⟩)
      case sliceRegion =>
          obtain ⟨⟨⟨_, live⟩, rfl⟩, perm⟩ := hchk
          obtain ⟨_, _, _, reg, hr, _, hb, _, _, hw, hf, _⟩ := hcap
          exact canBorrow_sound hs live hr hb (Nat.zero_le _)
            (perm.imp_right fun h => ⟨hw h.1, hf.trans h.2⟩)
  | sliceRegion pr lr es wr =>
      have hcap := hs.regCaps pr
      cases hrc : abs.regCaps pr <;> rw [hrc] at hcap <;>
        simp only [checkCallArg, hrc, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
          beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.false_eq_true] at hchk
      case sliceRegion rid lenV es' w gd =>
          obtain ⟨⟨⟨⟨_, live⟩, rfl⟩, perm⟩, hlen⟩ := hchk
          obtain ⟨_, _, _, reg, hr, _, hb, hl, _, hw, hf, _⟩ := hcap
          refine canBorrow_sound hs live hr hb ?_ (perm.imp_right fun h => ⟨hw h, hf⟩)
          rw [hl, hs.regVals lr]
          apply Nat.mul_le_mul_right
          rcases hlen with heq | hd
          · rw [heq]; exact Nat.le_refl _
          · exact proveDiffLe_sound env _ _ _ _ hs.diffs hd
      case ptrRegion =>
          obtain ⟨⟨⟨_, live⟩, perm⟩, hfit⟩ := hchk
          obtain ⟨_, reg, hr, _, hb, hl, _, hw, hf⟩ := hcap
          refine canBorrow_sound hs live hr hb ?_ (perm.imp_right fun h => ⟨hw h.1, hf.trans h.2⟩)
          rw [hs.regVals lr]
          exact Nat.le_trans (Nat.mul_le_mul_right _ (BitVec.le_def.mp (hs.getInterval_sound _).2)) (Nat.le_trans hfit hl)

end MallowCert
