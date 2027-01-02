import Std

/-! Target-independent return contracts. Each CFG node is one operation with
explicit successors. A proposed table gives one invariant per node. We check
entry and every edge, so loops need neither unrolling nor a trusted solver.

This L0 model assumes the address partition, the result facts of `setRet`,
and the contracts of called procedures. All calls share the same explicit
write-only policy. No addresses are exempt by default. -/

namespace MallowCert.Core.BailPurity

abbrev Addr := Nat
abbrev Word := Nat
abbrev WriteOnly := Addr → Bool

def noExemptions : WriteOnly := fun _ => false

structure State where
  external : Addr → UInt8
  scratch : Addr → UInt8
  retVal : Word

inductive EffectContract where
  | unrestricted
  | readonly
  | onBail (sentinel : Word)
  deriving Inhabited

def Preserved (writeOnly : WriteOnly) (entry out : State) : Prop :=
  ∀ i, writeOnly i = false → out.external i = entry.external i

def Respects (writeOnly : WriteOnly) (c : EffectContract) (entry out : State) : Prop :=
  match c with
  | .unrestricted => True
  | .readonly => Preserved writeOnly entry out
  | .onBail w => out.retVal = w → Preserved writeOnly entry out

inductive RetVal where
  | unknown
  | exact (w : Word)
  | notVal (w : Word)
  deriving DecidableEq, Repr

def RetVal.allows (r : RetVal) (v : Word) : Bool :=
  match r with
  | .unknown => true
  | .exact w => v == w
  | .notVal w => v != w

/-- Keep a shared exclusion even when one predecessor knows an exact value. -/
def RetVal.join : RetVal → RetVal → RetVal
  | .exact x, .exact y => if x = y then .exact x else .unknown
  | .notVal x, .notVal y => if x = y then .notVal x else .unknown
  | .exact v, .notVal w | .notVal w, .exact v => if v = w then .unknown else .notVal w
  | _, _ => .unknown

theorem RetVal.join_sound {x y : RetVal} {v : Word}
    (h : x.allows v ∨ y.allows v) : (x.join y).allows v := by
  cases x <;> cases y <;> simp only [join] <;> first
    | rfl
    | split <;> simp_all [allows] <;> grind

structure PurityAbs where
  dirty : Bool := false
  retTrack : RetVal := .unknown
  deriving DecidableEq, Repr

def PurityAbs.join (a b : PurityAbs) : PurityAbs :=
  ⟨a.dirty || b.dirty, a.retTrack.join b.retTrack⟩

def Valid (wo : WriteOnly) (entry s : State) (a : PurityAbs) : Prop :=
  a.retTrack.allows s.retVal ∧ (a.dirty = false → Preserved wo entry s)

theorem join_sound {wo : WriteOnly} {entry s : State} {a b : PurityAbs}
    (h : Valid wo entry s a ∨ Valid wo entry s b) :
    Valid wo entry s (a.join b) := by
  rcases h with h | h
  · exact ⟨RetVal.join_sound (.inl h.1), fun clean => h.2 (Bool.or_eq_false_iff.mp clean).1⟩
  · exact ⟨RetVal.join_sound (.inr h.1), fun clean => h.2 (Bool.or_eq_false_iff.mp clean).2⟩

/-- For an onBail call, `next` is the equality edge and `nonBail` the
inequality edge. Omitting the latter sends both results to the same node.
Other calls always go to `next`. A plain branch is nondeterministic. -/
inductive Op where
  | readExternal (next : Nat)
  | writeScratch (next : Nat)
  | writeExternal (addr : Addr) (next : Nat)
  | call (callee : EffectContract) (next : Nat) (nonBail : Nat := next)
  | setRet (r : RetVal) (next : Nat)
  | branch (left right : Nat)
  | ret

abbrev CFG := List Op
abbrev Table := List PurityAbs

def store (m : Addr → UInt8) (addr : Addr) (byte : UInt8) : Addr → UInt8 :=
  fun i => if i = addr then byte else m i

def callTarget (c : EffectContract) (v : Word) (next other : Nat) : Nat :=
  match c with
  | .onBail w => if v = w then next else other
  | _ => next

/-- Concrete, independent of the proposed table. Reads have no visible effect.
A call may change the result and memory subject to its return contract. -/
inductive Step (wo : WriteOnly) : Op → State → Nat → State → Prop where
  | read : Step wo (.readExternal n) s n s
  | scratch (i : Addr) (v : UInt8) :
      Step wo (.writeScratch n) s n { s with scratch := store s.scratch i v }
  | write (v : UInt8) :
      Step wo (.writeExternal i n) s n { s with external := store s.external i v }
  | call (h : Respects wo c s t) :
      Step wo (.call c n m) s (callTarget c t.retVal n m) t
  | set {r : RetVal} (h : r.allows v = true) :
      Step wo (.setRet r n) s n { s with retVal := v }
  | left : Step wo (.branch n m) s n s
  | right : Step wo (.branch n m) s m s

/-- Finite returning executions, including arbitrarily many visits to a node. -/
inductive Trace (wo : WriteOnly) (g : CFG) : Nat → State → State → Prop where
  | done (h : g[pc]? = some .ret) : Trace wo g pc s s
  | step (h : g[pc]? = some op) (hs : Step wo op s n t) (tail : Trace wo g n t out) :
      Trace wo g pc s out

def successors (wo : WriteOnly) (a : PurityAbs) : Op → List (Nat × PurityAbs)
  | .readExternal n | .writeScratch n => [(n, a)]
  | .writeExternal i n => [(n, { a with dirty := a.dirty || !wo i })]
  | .call .readonly n _ => [(n, ⟨a.dirty, .unknown⟩)]
  | .call .unrestricted n _ => [(n, ⟨true, .unknown⟩)]
  | .call (.onBail w) n m => [(n, ⟨a.dirty, .exact w⟩), (m, ⟨true, .notVal w⟩)]
  | .setRet r n => [(n, { a with retTrack := r })]
  | .branch n m => [(n, a), (m, a)]
  | .ret => []

def returnOK (c : EffectContract) (a : PurityAbs) : Bool :=
  match c with
  | .unrestricted => true
  | .readonly => !a.dirty
  | .onBail w => !a.dirty || !a.retTrack.allows w

/-- Reject missing targets and invariants that lose incoming possibilities. -/
def checkEdge (table : Table) (pc : Nat) (incoming : PurityAbs) : Bool :=
  match table[pc]? with
  | none => false
  | some dst => decide (incoming.join dst = dst)

def checkNode (wo : WriteOnly) (c : EffectContract) (g : CFG) (table : Table)
    (pc : Nat) : Bool :=
  match g[pc]?, table[pc]? with
  | some op, some a =>
    (match op with | .ret => returnOK c a | _ => true) &&
      (successors wo a op).all fun (n, b) => checkEdge table n b
  | _, _ => false

/-- Check an inductive table for the whole graph, with entry at index zero.
An imprecise table can reject a safe program. Acceptance covers every return. -/
def checkBailPurity (c : EffectContract) (g : CFG) (table : Table)
    (writeOnly : WriteOnly := noExemptions) : Bool :=
  table.length == g.length && checkEdge table 0 {} &&
    (List.range g.length).all (checkNode writeOnly c g table)

/-! ## Local soundness -/

variable {wo : WriteOnly} {entry s t out : State} {a : PurityAbs}
  {c : EffectContract} {w : Word} {op : Op} {pc n : Nat} {g : CFG} {table : Table}

theorem Preserved.trans (h : Preserved wo entry s) (k : Preserved wo s t) :
    Preserved wo entry t :=
  fun i hi => (k i hi).trans (h i hi)

theorem call_readonly_compose (ha : Valid wo entry s a) (hc : Respects wo .readonly s t) :
    Valid wo entry t ⟨a.dirty, .unknown⟩ :=
  ⟨rfl, fun clean => (ha.2 clean).trans hc⟩

/-- Only a matching result can carry the prior clean bit through this call.
Even that edge cannot erase an earlier caller write. -/
theorem call_onBail_branch_compose (ha : Valid wo entry s a)
    (hc : Respects wo (.onBail w) s t) :
    (t.retVal = w → Valid wo entry t ⟨a.dirty, .exact w⟩) ∧
    (t.retVal ≠ w → Valid wo entry t ⟨true, .notVal w⟩) := by
  constructor
  · intro eq
    exact ⟨by simp [RetVal.allows, eq], fun clean => (ha.2 clean).trans (hc eq)⟩
  · intro ne
    exact ⟨by simp [RetVal.allows, ne], by simp⟩

theorem step_sound (ha : Valid wo entry s a) (hs : Step wo op s n t) :
    ∃ b, (n, b) ∈ successors wo a op ∧ Valid wo entry t b := by
  cases hs with
  | read | scratch | left | right => exact ⟨a, by simp [successors], ha⟩
  | @write addr _ _ _ =>
    refine ⟨_, List.mem_cons_self, ha.1, ?_⟩
    intro clean i hi
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at clean
    have ne : i ≠ addr := by rintro rfl; simp [hi] at clean
    simpa [store, ne] using ha.2 clean.1 i hi
  | set h => exact ⟨_, List.mem_cons_self, h, ha.2⟩
  | @call c s t n m hc =>
    cases c with
    | unrestricted => exact ⟨_, List.mem_cons_self, rfl, by simp⟩
    | readonly => exact ⟨_, List.mem_cons_self, call_readonly_compose ha hc⟩
    | onBail w =>
      have h := call_onBail_branch_compose ha hc
      by_cases eq : t.retVal = w
      · exact ⟨_, by simp [successors, callTarget, eq], h.1 eq⟩
      · exact ⟨_, by simp [successors, callTarget, eq], h.2 eq⟩

theorem return_sound (ha : Valid wo entry s a) (ok : returnOK c a) :
    Respects wo c entry s := by
  cases c with
  | unrestricted => trivial
  | readonly => exact ha.2 (by simpa [returnOK] using ok)
  | onBail w =>
    intro eq
    apply ha.2
    simpa [returnOK, ← eq, ha.1] using ok

theorem checkEdge_sound (h : checkEdge table pc a) (ha : Valid wo entry s a) :
    ∃ b, table[pc]? = some b ∧ Valid wo entry s b := by
  unfold checkEdge at h
  split at h
  · contradiction
  · rename_i b hb
    exact ⟨b, hb, of_decide_eq_true h ▸ join_sound (b := b) (.inl ha)⟩

/-! ## From checked invariants to all returning traces -/

theorem trace_sound (ok : checkBailPurity c g table wo)
    (run : Trace wo g pc s out) (atPC : table[pc]? = some a)
    (ha : Valid wo entry s a) : Respects wo c entry out := by
  have node {i : Nat} {o : Op} (fetch : g[i]? = some o) : checkNode wo c g table i := by
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp fetch
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_range.mpr lt)
  induction run generalizing a with
  | done fetch =>
    exact return_sound ha (by simpa [checkNode, fetch, atPC, successors] using node fetch)
  | @step pc op s n t out fetch hs _ ih =>
    obtain ⟨b, edge, hb⟩ := step_sound ha hs
    have h := node fetch
    simp only [checkNode, fetch, atPC, Bool.and_eq_true_iff] at h
    have checked : checkEdge table n b := List.all_eq_true.mp h.2 _ edge
    obtain ⟨d, hd, valid⟩ := checkEdge_sound checked hb
    exact ih hd valid

theorem checkBailPurity_sound (ok : checkBailPurity c g table wo)
    (run : Trace wo g 0 entry out) : Respects wo c entry out := by
  have initial : Valid wo entry entry {} := ⟨rfl, fun _ _ _ => rfl⟩
  have edge := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  obtain ⟨a, atPC, ha⟩ := checkEdge_sound edge initial
  exact trace_sound ok run atPC ha

/-- A checked callee trace discharges the call premise in a caller trace. -/
theorem checked_call {next other : Nat} (ok : checkBailPurity c g table wo)
    (run : Trace wo g 0 s t) :
    Step wo (.call c next other) s (callTarget c t.retVal next other) t :=
  .call (checkBailPurity_sound ok run)

theorem readonly_preserves_external (ok : checkBailPurity .readonly g table)
    (run : Trace noExemptions g 0 entry out) : out.external = entry.external :=
  funext fun i => checkBailPurity_sound ok run i rfl

theorem onBail_preserves_external_except (ok : checkBailPurity (.onBail w) g table wo)
    (run : Trace wo g 0 entry out) (bail : out.retVal = w) : Preserved wo entry out :=
  checkBailPurity_sound ok run bail

theorem onBail_preserves_external (ok : checkBailPurity (.onBail w) g table)
    (run : Trace noExemptions g 0 entry out) (bail : out.retVal = w) :
    out.external = entry.external :=
  funext fun i => onBail_preserves_external_except ok run bail i rfl

/-- A scratch store followed by a sentinel return has a clean certificate
and an actual returning execution for every address and byte. -/
theorem scratch_does_not_dirty (s : State) (i : Addr) (v : UInt8) (w : Word) :
    let g : CFG := [.writeScratch 1, .setRet (.exact w) 2, .ret]
    let table : Table := [{}, {}, { retTrack := .exact w }]
    let t := { s with scratch := store s.scratch i v, retVal := w }
    checkBailPurity (.onBail w) g table ∧ Trace noExemptions g 0 s t ∧
      t.external = s.external := by
  intro g table t
  have ok : checkBailPurity (.onBail w) g table := by
    simp [checkBailPurity, checkNode, checkEdge, successors, g, table, List.range_succ,
      PurityAbs.join, RetVal.join, returnOK]
  have run : Trace noExemptions g 0 s t :=
    .step rfl (.scratch i v) (.step rfl (.set (by simp [RetVal.allows])) (.done rfl))
  exact ⟨ok, run, onBail_preserves_external ok run rfl⟩

end MallowCert.Core.BailPurity
