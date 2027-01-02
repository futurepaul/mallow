import Std

/-! Pure differential replay. S includes all observable state, including any
backing slices. Initial snapshots and deterministic step functions are inputs.
Every replay starts from the same snapshots. Indices are zero-based. -/

namespace MallowCert.Core.DstTrace

inductive StepResult (S R : Type) where
  | ok (ret : R) (next : S)
  | trapped
  deriving DecidableEq

inductive FailKind where
  | initMismatch | fastTrap | refTrap | dirtyBail | retMismatch | stateMismatch
  | invariantViolated
  deriving DecidableEq

structure Failure (Op : Type) where
  stepIdx : Nat
  op : Option Op
  kind : FailKind
  deriving DecidableEq

inductive Outcome (S Op : Type) where
  | passed (final : S) (bails fastHits : Nat)
  | failed (f : Failure Op)
  deriving DecidableEq

structure Machine (S Op R : Type) where
  fastInit : S
  refInit : S
  fast : S → Op → StepResult S R
  ref : S → Op → StepResult S R
  bailSentinel : Option R := none
  invariant : S → Bool := fun _ => true

variable {S Op R : Type}

/-- Shift a suffix result by the successful prefix, including its failure index. -/
def Outcome.offset (b h : Nat) : Outcome S Op → Outcome S Op
  | .passed s b' h' => .passed s (b + b') (h + h')
  | .failed f => .failed { f with stepIdx := b + h + f.stepIdx }

theorem Outcome.offset_add (b h b' h' : Nat) (out : Outcome S Op) :
    (out.offset b' h').offset b h = out.offset (b + b') (h + h') := by
  cases out <;> simp [offset] <;> omega

section Replay

variable [DecidableEq S] [DecidableEq R] (m : Machine S Op R)

def init : Outcome S Op :=
  if m.fastInit ≠ m.refInit then .failed ⟨0, none, .initMismatch⟩
  else if m.invariant m.refInit then .passed m.refInit 0 0
  else .failed ⟨0, none, .invariantViolated⟩

/-- A dirty sentinel fails immediately. A clean sentinel delegates to the
reference on the original state, including the post-state invariant check. -/
def stepLockstep (s : S) (op : Op) : Outcome S Op :=
  let fail := fun k => Outcome.failed (S := S) ⟨0, some op, k⟩
  match m.fast s op with
  | .trapped => fail .fastTrap
  | .ok r t =>
    let bail := m.bailSentinel == some r
    if bail && t != s then fail .dirtyBail
    else match m.ref s op with
      | .trapped => fail .refTrap
      | .ok r' t' =>
        if !bail && r != r' then fail .retMismatch
        else if !bail && t != t' then fail .stateMismatch
        else if !m.invariant t' then fail .invariantViolated
        else if bail then .passed t' 1 0 else .passed t' 0 1

/-- Fold until the first failure. The two path counts also give the next index. -/
def resume : Outcome S Op → List Op → Outcome S Op
  | out, [] => out
  | .failed f, _ :: _ => .failed f
  | .passed s b h, op :: ops => resume ((stepLockstep m s op).offset b h) ops

def runTrace (trace : List Op) := resume m (init m) trace

def diff (op : Op) := runTrace m [op]

variable {xs : List Op} {f : Failure Op}

theorem runTrace_deterministic {x y : Outcome S Op}
    (a : runTrace m xs = x) (b : runTrace m xs = y) : x = y :=
  a.symm.trans b

theorem diff_eq_dst_one_step (op : Op) : diff m op = runTrace m [op] := rfl

theorem resume_append (out : Outcome S Op) (xs ys : List Op) :
    resume m out (xs ++ ys) = resume m (resume m out xs) ys := by
  induction xs generalizing out with
  | nil => rfl
  | cons op ops ih =>
    cases out with
    | failed => cases ys <;> rfl
    | passed => exact ih _

theorem resume_offset (out : Outcome S Op) (b h : Nat) (ys : List Op) :
    resume m (out.offset b h) ys = (resume m out ys).offset b h := by
  induction ys generalizing out with
  | nil => rfl
  | cons op ops ih =>
    cases out with
    | failed => rfl
    | passed => rw [Outcome.offset, resume, resume, ← Outcome.offset_add, ih]

theorem runTrace_prefix_failure (bad : runTrace m xs = .failed f) (ys : List Op) :
    runTrace m (xs ++ ys) = .failed f := by
  unfold runTrace at *
  rw [resume_append, bad]
  cases ys <;> rfl

/-- Continuing from the common state adds both counters on success and
shifts the failing index on failure. Initialization is never repeated here. -/
theorem runTrace_append_pass {s : S} {b h : Nat}
    (ok : runTrace m xs = .passed s b h) (ys : List Op) :
    runTrace m (xs ++ ys) = (resume m (.passed s 0 0) ys).offset b h := by
  unfold runTrace at *
  rw [resume_append, ok, ← resume_offset]
  simp [Outcome.offset]

theorem runTrace_append_counts {s t : S} {b h b' h' : Nat} {ys : List Op}
    (first : runTrace m xs = .passed s b h)
    (second : resume m (.passed s 0 0) ys = .passed t b' h') :
    runTrace m (xs ++ ys) = .passed t (b + b') (h + h') := by
  rw [runTrace_append_pass m first, second]
  rfl

end Replay

/-! ## Reset-and-replay chunk deletion -/

def SameFailure [DecidableEq Op] (f₁ f₂ : Failure Op) : Bool :=
  f₁.kind == f₂.kind && f₁.op == f₂.op

def deleteChunk (xs : List Op) (start len : Nat) : List Op :=
  xs.take start ++ xs.drop (start + len)

theorem deleteChunk_lt {xs : List Op} {start len : Nat}
    (inside : start < xs.length) (pos : 0 < len) :
    (deleteChunk xs start len).length < xs.length := by
  simp only [deleteChunk, List.length_append, List.length_take, List.length_drop]
  omega

/-- Try half the trace first, halving down to individual operations. -/
def chunkSizes : Nat → List Nat
  | 0 => []
  | n + 1 => (n + 1) :: chunkSizes ((n + 1) / 2)
termination_by n => n
decreasing_by omega

theorem chunkSizes_pos {n len : Nat} (mem : len ∈ chunkSizes n) : 0 < len := by
  induction n using chunkSizes.induct with
  | case1 => simp [chunkSizes] at mem
  | case2 n ih =>
    rw [chunkSizes, List.mem_cons] at mem
    exact mem.elim (fun eq => by omega) ih

/-- Enumerate positions instead of materializing every candidate trace.
Chunks extending beyond the end remove the remaining suffix. -/
def chunks (n : Nat) : List (Nat × Nat) :=
  (chunkSizes (max 1 (n / 2))).flatMap fun len =>
    (List.range n).map fun start => (start, len)

theorem single_mem_chunks {i n : Nat} (inside : i < n) : (i, 1) ∈ chunks n := by
  have one : ∀ k, 0 < k → 1 ∈ chunkSizes k := by
    intro k
    induction k using chunkSizes.induct with
    | case1 => omega
    | case2 k ih =>
      intro _
      rw [chunkSizes, List.mem_cons]
      by_cases h : k = 0
      · exact .inl (by omega)
      · exact .inr (ih (by omega))
  exact List.mem_flatMap.mpr ⟨1, one _ (by omega), List.mem_map.mpr
    ⟨i, List.mem_range.mpr inside, rfl⟩⟩

section Shrink

variable [DecidableEq S] [DecidableEq Op] [DecidableEq R]
  (m : Machine S Op R) (f : Failure Op)

def reproduces (xs : List Op) : Bool :=
  match runTrace m xs with
  | .failed g => SameFailure f g
  | .passed .. => false

def shrinkStep (xs : List Op) : Option (List Op) :=
  let cut := fun c : Nat × Nat => deleteChunk xs c.1 c.2
  ((chunks xs.length).find? fun c => reproduces m f (cut c)).map cut

/-- The budget bounds accepted deletions. Always target the original failure. -/
def shrinkLoop : Nat → List Op → List Op
  | 0, xs => xs
  | budget + 1, xs =>
    match shrinkStep m f xs with
    | none => xs
    | some ys => shrinkLoop budget ys

theorem shrinkStep_sound {xs ys : List Op} (step : shrinkStep m f xs = some ys) :
    ys.length < xs.length ∧ reproduces m f ys = true := by
  unfold shrinkStep at step
  obtain ⟨c, found, rfl⟩ := Option.map_eq_some_iff.mp step
  have same := List.find?_some found
  obtain ⟨len, size, mem⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
  obtain ⟨start, pos, rfl⟩ := List.mem_map.mp mem
  exact ⟨deleteChunk_lt (List.mem_range.mp pos) (chunkSizes_pos size), same⟩

theorem shrinkLoop_preserves (budget : Nat) (xs : List Op) (bad : reproduces m f xs) :
    (shrinkLoop m f budget xs).length ≤ xs.length ∧
      reproduces m f (shrinkLoop m f budget xs) = true := by
  induction budget generalizing xs with
  | zero => exact ⟨Nat.le_refl _, bad⟩
  | succ n ih =>
    rw [shrinkLoop]
    split
    · exact ⟨Nat.le_refl _, bad⟩
    · rename_i ys step
      obtain ⟨lt, same⟩ := shrinkStep_sound m f step
      obtain ⟨le, kept⟩ := ih ys same
      exact ⟨Nat.le_trans le (Nat.le_of_lt lt), kept⟩

theorem shrinkLoop_sound (budget : Nat) {xs : List Op} (bad : runTrace m xs = .failed f) :
    let ys := shrinkLoop m f budget xs
    ys.length ≤ xs.length ∧ ∃ g, runTrace m ys = .failed g ∧ SameFailure f g = true := by
  obtain ⟨le, kept⟩ := shrinkLoop_preserves m f budget xs (by simp [reproduces, bad, SameFailure])
  refine ⟨le, ?_⟩
  unfold reproduces at kept
  split at kept
  · exact ⟨_, by assumption, kept⟩
  · contradiction

theorem shrinkLoop_strict (budget : Nat) {xs : List Op} {c : Nat × Nat}
    (mem : c ∈ chunks xs.length) (bad : reproduces m f (deleteChunk xs c.1 c.2)) :
    (shrinkLoop m f (budget + 1) xs).length < xs.length := by
  rw [shrinkLoop]
  split
  · rename_i none
    simp only [shrinkStep, Option.map_eq_none_iff, List.find?_eq_none] at none
    exact False.elim (none c mem bad)
  · rename_i ys step
    obtain ⟨lt, same⟩ := shrinkStep_sound m f step
    exact Nat.lt_of_le_of_lt (shrinkLoop_preserves m f budget ys same).1 lt

theorem shrinkLoop_strict_single (budget : Nat) {xs : List Op} {i : Nat}
    (inside : i < xs.length) (bad : reproduces m f (deleteChunk xs i 1)) :
    (shrinkLoop m f (budget + 1) xs).length < xs.length :=
  shrinkLoop_strict m f budget (single_mem_chunks inside) bad

end Shrink

/-! ## Coverage over the supplied variant enumeration and observed counts -/

def coverageComplete (variants : List Op) (count : Op → Nat) (bailMode : Bool)
    (bails fastHits : Nat) : Bool :=
  variants.all (fun op => count op > 0) && (!bailMode || (bails > 0 && fastHits > 0))

theorem coverage_complete_iff (variants : List Op) (count : Op → Nat) (bailMode : Bool)
    (bails fastHits : Nat) :
    coverageComplete variants count bailMode bails fastHits = true ↔
      (∀ op ∈ variants, count op > 0) ∧ (bailMode = true → bails > 0 ∧ fastHits > 0) := by
  cases bailMode <;> simp [coverageComplete, List.all_eq_true]

end MallowCert.Core.DstTrace
