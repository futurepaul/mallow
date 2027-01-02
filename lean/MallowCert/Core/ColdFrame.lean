import Std

namespace MallowCert.Core.ColdFrame

/- Scalar register preservation is separate from the arithmetic oracle.
   Index j names the j-th protected register and its private qword, at
   frameBytes - 8*(j+1). The body may replace the entire bank, including
   on nested ordinary calls. Only the save and restore rows access the
   private area. The ISA projections reject overlapping writes. -/
inductive Action where
  | enter
  | save (j : Nat)
  | body
  | restore (j : Nat)
  | leave
  | ret
  | invalid
  deriving DecidableEq

structure Row where
  action : Action
  succ : List Nat

def before (n : Nat) : Action → Nat
  | .enter => 0
  | .save j => j
  | .body => n
  | .restore j => n+j
  | .leave | .ret => n+n
  | .invalid => n+n+1

def after (n : Nat) (a : Action) : Nat :=
  before n a + match a with | .save _ | .restore _ => 1 | _ => 0

def allowed (n : Nat) : Action → Bool
  | .save j | .restore j => decide (j < n)
  | .invalid => false
  | _ => true

def check (n lo hi : Nat) (row : Nat → Row) : Bool :=
  lo < hi && before n (row lo).action == 0 &&
  (List.range' lo (hi-lo)).all fun pc =>
    allowed n (row pc).action && (row pc).succ.all fun dst =>
      lo ≤ dst && dst < hi && after n (row pc).action == before n (row dst).action

abbrev Bank := Nat → BitVec 64

structure State where
  reg : Bank
  slot : Bank

def step (s : State) (arbitrary : Bank) : Action → State
  | .save j => {s with slot := fun i => if i = j then s.reg i else s.slot i}
  | .restore j => {s with reg := fun i => if i = j then s.slot i else s.reg i}
  | .body => {s with reg := arbitrary}
  | _ => s

def Holds (n phase : Nat) (entry : Bank) (s : State) : Prop :=
  ∀ i < n, if i < phase ∧ phase ≤ n+i then s.slot i = entry i else s.reg i = entry i

theorem transfer {n entry s a} (h : Holds n (before n a) entry s) (b : Bank)
    (ok : allowed n a = true) : Holds n (after n a) entry (step s b a) := by
  intro i hi
  specialize h i hi
  cases a <;> simp only [step,after,before,allowed,decide_eq_true_eq] at h ok ⊢
  all_goals grind

inductive Reach (row : Nat → Row) (lo : Nat) (entry : Bank) : Nat → State → Prop where
  | start (slots) : Reach row lo entry lo ⟨entry,slots⟩
  | next {pc s dst} (b : Bank) : Reach row lo entry pc s → dst ∈ (row pc).succ →
      Reach row lo entry dst (step s b (row pc).action)

/-- Every normal exit restores every protected low 64-bit lane, for
    arbitrary initial contents, loops, branches and body clobbers. -/
theorem restored {n lo hi row entry pc s} (ok : check n lo hi row = true)
    (run : Reach row lo entry pc s) (ret : (row pc).action = .ret) :
    ∀ i < n, s.reg i = entry i := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at ok
  have inv : lo ≤ pc ∧ pc < hi ∧ Holds n (before n (row pc).action) entry s := by
    clear ret
    induction run with
    | start =>
      refine ⟨Nat.le_refl _,ok.1.1,?_⟩
      rw [ok.1.2]
      simp [Holds]
    | @next pc s dst b _ edge ih =>
      have rowOk := ok.2 pc (List.mem_range'_1.mpr (by have := ih.1; have := ih.2.1; omega))
      obtain ⟨⟨l,u⟩,phase⟩ := rowOk.2 dst edge
      exact ⟨l,u,phase ▸ transfer ih.2.2 b rowOk.1⟩
  intro i hi
  have h := inv.2.2 i hi
  rw [ret] at h
  simpa [before,show ¬ (n+n ≤ n+i) by omega] using h


/-- A native path follows the checked local CFG. A call and its return
    form one edge, so its intermediate stack belongs to the callee. -/
inductive Path {M : Type} (row : Nat → Row) (next : Nat → M → Nat → M → Prop)
    (lo : Nat) (entry : M) : Nat → M → Prop where
  | start : Path row next lo entry lo entry
  | more {pc s dst t} : Path row next lo entry pc s → dst ∈ (row pc).succ →
      next pc s dst t → Path row next lo entry dst t

abbrev Slots := Nat → Option (BitVec 64)

/-- Only live qwords participate. In particular the prologue and epilogue
    are free to change SP, allocate storage and pop saved registers. -/
def Effect (n : Nat) (r r' : Bank) (m m' : Slots) : Action → Prop
  | .save j => (∀ i < n, r' i = r i) ∧ m' j = some (r j) ∧ ∀ i < j, m' i = m i
  | .restore j => (∀ x, m j = some x → ∀ i < n, i ≠ j → r' i = r i) ∧
      (∀ x, m j = some x → r' j = x) ∧ ∀ i < n, j < i → m' i = m i
  | .body => ∀ i < n, m' i = m i
  | _ => ∀ i < n, r' i = r i

def Projects (n phase : Nat) (s : State) (r : Bank) (m : Slots) : Prop :=
  (∀ i < n, s.reg i = r i) ∧
  ∀ i < n, i < phase → phase ≤ n+i → m i = some (s.slot i)

theorem project_step {n a s r m r' m'} (h : Projects n (before n a) s r m)
    (ok : allowed n a = true) (eff : Effect n r r' m m' a) :
    Projects n (after n a) (step s r' a) r' m' := by
  obtain ⟨regs,slots⟩ := h
  cases a <;> simp only [allowed,decide_eq_true_eq,Effect,before,Projects,after,step] at *
  all_goals grind

theorem refine_path {M : Type} {n lo hi row next entry pc t} (reg : M → Bank) (slot : M → Slots)
    (ok : check n lo hi row = true) (path : Path row next lo entry pc t)
    (transfer : ∀ pc s dst t, next pc s dst t → allowed n (row pc).action = true →
      Effect n (reg s) (reg t) (slot s) (slot t) (row pc).action) :
    lo ≤ pc ∧ pc < hi ∧ ∃ u, Reach row lo (reg entry) pc u ∧
      Projects n (before n (row pc).action) u (reg t) (slot t) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at ok
  induction path with
  | start =>
    refine ⟨Nat.le_refl _,ok.1.1,_,.start (fun _ => 0),?_⟩
    rw [ok.1.2]
    simp [Projects]
  | @more pc s dst t _ edge run ih =>
    obtain ⟨lb,ub,u,trace,h⟩ := ih
    have good := ok.2 pc (List.mem_range'_1.mpr (by omega))
    obtain ⟨⟨l,r⟩,phase⟩ := good.2 dst edge
    exact ⟨l,r,_,.next (reg t) trace edge,phase ▸ project_step h good.1 (transfer _ _ _ _ run good.1)⟩

theorem native_restored {M : Type} {n lo hi row next entry pc t} (reg : M → Bank) (slot : M → Slots)
    (ok : check n lo hi row = true) (path : Path row next lo entry pc t)
    (transfer : ∀ pc s dst t, next pc s dst t → allowed n (row pc).action = true →
      Effect n (reg s) (reg t) (slot s) (slot t) (row pc).action)
    (ret : (row pc).action = .ret) : ∀ i < n, reg t i = reg entry i := by
  obtain ⟨_,_,_,trace,h⟩ := refine_path reg slot ok path transfer
  exact fun i hi => (h.1 i hi).symm.trans (restored ok trace ret i hi)

/-- Native execution carries no frame actions, successor lists or abstract
    slot trace. The ISA lemmas recover the checked path. -/
inductive Exec {M : Type} (next : Nat → M → Nat → M → Prop)
    (lo : Nat) (entry : M) : Nat → M → Prop where
  | start : Exec next lo entry lo entry
  | more {pc s dst t} : Exec next lo entry pc s → next pc s dst t → Exec next lo entry dst t

theorem Exec.path {M : Type} {row : Nat → Row} {next : Nat → M → Nat → M → Prop} {lo entry pc t}
    (steps : Exec next lo entry pc t)
    (edge : ∀ {pc s dst t}, next pc s dst t → dst ∈ (row pc).succ) :
    Path row next lo entry pc t := by
  induction steps with
  | start => exact .start
  | more _ step ih => exact .more ih (edge step) step

end MallowCert.Core.ColdFrame
