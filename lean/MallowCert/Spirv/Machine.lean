import MallowCert.Spirv.Mach
import MallowCert.Core.Caps

/-! Memory-safety projection of a compute dispatch. As in PTX, a read can
    yield any word, independently per dynamic instruction. The same holds
    for carried data and floating results. No memory consistency, functional
    equivalence or absence of races is assumed by the bounds proof. -/
namespace MallowCert.Spirv

structure Launch where
  group : Nat
  lengths : Nat → Nat
  regions : Core.Regions
  base : Nat → BitVec 64

def region (shared : Bool) (binding : Nat) := 2*binding + (if shared then 1 else 0)

/-- Counts are descriptor ranges divided by ArrayStride (OpArrayLength).
    Each grant names the disjoint logical region bound by the host, or
    the workgroup's private array. -/
structure Conforms (p : Policy) (a : Launch) : Prop where
  group : a.group < 2^32
  buffers : ∀ k b, p.buffers[k]? = some b →
    a.lengths k < 2^32 ∧ a.lengths b.atLeast ≤ a.lengths k ∧
    Core.Grant a.regions (region false k) (a.base (region false k))
      (a.lengths k * b.stride) b.writable
  arrays : ∀ k n, p.shared[k]? = some n →
    Core.Grant a.regions (region true k) (a.base (region true k)) (n*4) true

structure Input where
  lane : Nat
  regs : Nat → Nat
  rounds : List Nat := []
  oracle : List Nat → Nat → Nat

/-- Only definitions dominating the header survive re-entry. Header and
    body IDs are allocated in increasing order by the decoder. -/
def Input.turn (u : Input) (d i : Nat) : Input :=
  { u with rounds := i :: u.rounds, regs := fun k =>
      if k < d then u.regs k else if k = d then i else u.oracle (i::u.rounds) k }

def Bin.eval (op : Bin) (x y : Nat) : Nat :=
  match op with
  | .add => (x+y) % 2^32
  | .sub => (x + 2^32 - y) % 2^32
  | .mul => (x*y) % 2^32
  | .band => x &&& y
  | .bor => (x ||| y) % 2^32
  | .xor => (x ^^^ y) % 2^32
  | .shl => (x <<< (y%32)) % 2^32
  | .shr => (x >>> (y%32)) % 2^32
  | .eq => if x = y then 1 else 0
  | .ne => if x ≠ y then 1 else 0
  | .lt => if x < y then 1 else 0
  | .le => if x ≤ y then 1 else 0
  | .gt => if y < x then 1 else 0
  | .ge => if y ≤ x then 1 else 0
  | _ => 0 -- floating results use fresh .unknown terms

def Term.eval (p : Policy) (a : Launch) (u : Input) : Term → Nat
  | .num n => n
  | .tid => u.lane
  | .gid => (a.group*p.threads + u.lane) % 2^32
  | .group => a.group
  | .len k => a.lengths k % 2^32
  | .unknown d => u.regs d % 2^32
  | .bin op x y => op.eval (x.eval p a u) (y.eval p a u)

inductive Update where
  | read
  | write (x : Nat)
  | atomic (op : Atomic) (x y : Nat)

def Update.apply (old : Nat) : Update → Nat
  | .read => old
  | .write x => x
  | .atomic op x y => match op with
    | .add => (old+x) % 2^32
    | .umin => min old x
    | .umax => max old x
    | .bor => old ||| x
    | .cas => if old = x then y else old

def Update.writes : Update → Bool | .read => false | _ => true

def Effect.eval (p : Policy) (a : Launch) (u : Input) : Effect → Update
  | .load => .read
  | .store x => .write (x.term.eval p a u)
  | .atomic op x y => .atomic op (x.term.eval p a u) (y.term.eval p a u)

theorem Effect.eval_writes (p a u e) : (Effect.eval p a u e).writes = e.writes := by
  cases e <;> rfl

inductive Event where
  | access (shared : Bool) (binding index offset : Nat) (update : Update)
  | sync (pc : Nat)

def Event.site : Event → Option Nat | .sync pc => some pc | _ => none

def Access.offset (p : Policy) (m : Access) : Nat :=
  if m.shared then 0 else
    (((p.buffers[m.binding]?.getD default).fields[m.field]?).getD default).offset

def Safe (p : Policy) (a : Launch) : Event → Prop
  | .sync _ => True
  | .access s k i off op =>
    let r := region s k
    let stride := if s then 4 else (p.buffers[k]?.getD default).stride
    (if s then ∃ n, p.shared[k]? = some n ∧ i < n
     else ∃ b, p.buffers[k]? = some b ∧ i < a.lengths k ∧ (op.writes → b.writable)) ∧
    off+4 ≤ stride ∧ Core.Grant a.regions r
      (a.base r + BitVec.ofNat 64 (i*stride+off)) 4 op.writes

/-- The canonical OpULessThan guard ensures the actual OpIAdd backedge
    advances by one, even when the descriptor count is 0xffffffff. -/
theorem loop_step {i bound : Nat} (lt : i < bound % 2^32) :
    Bin.eval .add i 1 = i+1 ∧ i+1 ≤ bound % 2^32 := by
  simp only [Bin.eval]
  omega

/-- Pure SSA definitions were substituted by the decoder. Loops enumerate
    exactly start ..< bound, with no backedge after 0xffffffff. -/
def trace (p : Policy) (a : Launch) (u : Input) : Code → List Event
  | .done | .calc .. => []
  | .seq x y => trace p a u x ++ trace p a u y
  | .access _ m => [.access m.shared m.binding (m.index.term.eval p a u) (m.offset p)
                            (m.effect.eval p a u)]
  | .sync pc => [.sync pc]
  | .branch _ c x y =>
    if c.term.eval p a u ≠ 0 then trace p a u x else trace p a u y
  | .loop d lo hi _ body =>
    let start := lo.term.eval p a u % 2^32
    let bound := hi.term.eval p a u % 2^32
    (List.range' start (bound-start)).flatMap fun i => trace p a (u.turn d i) body

abbrev Memory := Nat → Nat → Nat → Nat
structure Group (n : Nat) where
  pending : Fin n → List Event
  memory : Memory

def initial (p : Policy) (a : Launch) (code : Code) (inputs : Fin p.threads → Input)
    (mem : Memory) : Group p.threads :=
  ⟨fun i => trace p a (inputs i) code, mem⟩

/-- A lane commits one access, or the whole group crosses the same static
    barrier in one step. Atomic read-modify-write is a single transition. -/
inductive Step {n : Nat} (s : Group n) : Group n → Prop where
  | lane (i : Fin n) (sh : Bool) (k idx off : Nat) (op : Update) (rest : List Event)
      (head : s.pending i = .access sh k idx off op :: rest) :
      Step s ⟨fun j => if j = i then rest else s.pending j, fun r x y =>
        if r = region sh k ∧ x = idx ∧ y = off then op.apply (s.memory r x y)
        else s.memory r x y⟩
  | rendezvous (pc : Nat) (tails : Fin n → List Event)
      (all : ∀ i, s.pending i = .sync pc :: tails i) : Step s ⟨tails,s.memory⟩

inductive Reach {n} (s : Group n) : Group n → Prop where
  | initial : Reach s s
  | next {t w} : Reach s t → Step t w → Reach s w

def sites (xs : List Event) := xs.filterMap Event.site

def Invariant {n} (p : Policy) (a : Launch) (s : Group n) : Prop :=
  (∀ i, ∀ e ∈ s.pending i, Safe p a e) ∧
  ∀ i j, sites (s.pending i) = sites (s.pending j)

theorem preserved {n} {p a} {s t : Group n} (h : Invariant p a s) (st : Step s t) :
    Invariant p a t := by
  obtain ⟨safe,same⟩ := h
  cases st with
  | lane i sh k idx off op rest head =>
    have eq : sites rest = sites (s.pending i) := by simp [head,sites,List.filterMap_cons,Event.site]
    constructor
    · intro j e he
      simp only at he
      split at he
      · subst j; apply safe i; rw [head]; exact List.mem_cons_of_mem _ he
      · exact safe j e he
    · intro j k
      simp only
      split <;> split <;> (try rw [eq]) <;> apply same
  | rendezvous pc tails all =>
    constructor
    · intro i e he
      apply safe i; rw [all]; exact List.mem_cons_of_mem _ he
    · intro i j
      simpa [all,sites,Event.site] using same i j

/-- A step preserves the entire contents of each read-only binding.
    The region tags put shared arrays in a separate address space. -/
theorem readonly_step {n} {p a} {s t : Group n} {k b} (h : Invariant p a s)
    (bound : p.buffers[k]? = some b) (ro : b.writable = false) (st : Step s t) :
    t.memory (region false k) = s.memory (region false k) := by
  cases st with
  | rendezvous => rfl
  | lane i sh j idx off op tail head =>
    have safe := h.1 i _ (by rw [head]; exact List.mem_cons_self)
    funext x y
    simp only
    split
    · rename_i eq
      have same : sh = false ∧ j = k := by
        have tag := eq.1
        cases sh <;> simp [region] at tag ⊢ <;> omega
      obtain ⟨rfl,rfl⟩ := same
      have mem := safe.1
      simp [bound,ro] at mem
      cases op <;> simp_all [Update.writes,Update.apply]
    · rfl

theorem progress {n} {p a} {s : Group n} (h : Invariant p a s) :
    (∀ i, s.pending i = []) ∨ ∃ t, Step s t := by
  classical
  by_cases ready : ∃ i sh k idx off op tail, s.pending i = .access sh k idx off op :: tail
  · obtain ⟨i,sh,k,idx,off,op,tail,eq⟩ := ready
    exact .inr ⟨_,.lane i sh k idx off op tail eq⟩
  by_cases done : ∀ i, s.pending i = []
  · exact .inl done
  right
  obtain ⟨i,hi⟩ := Classical.not_forall.mp done
  have pending (j) (ne : s.pending j ≠ []) : ∃ pc tail, s.pending j = .sync pc :: tail := by
    cases eq : s.pending j with
    | nil => contradiction
    | cons e tail =>
      cases e with
      | access sh k idx off op => exact False.elim (ready ⟨_,_,_,_,_,_,_,eq⟩)
      | sync pc => exact ⟨_,_,rfl⟩
  obtain ⟨pc,tail,eq⟩ := pending i hi
  have meet (j) : ∃ rest, s.pending j = .sync pc :: rest := by
    have same := h.2 i j
    have ne : s.pending j ≠ [] := by intro e; simp [eq,e,sites,Event.site] at same
    obtain ⟨other,rest,hj⟩ := pending j ne
    simp [eq,hj,sites,Event.site] at same
    exact ⟨rest, by rw [hj,same.1]⟩
  obtain ⟨tails,all⟩ := Classical.axiomOfChoice meet
  exact ⟨_,.rendezvous pc tails all⟩

def work {n} (s : Group n) := ((List.finRange n).map fun i => (s.pending i).length).sum

theorem decreases {n} (hn : 0 < n) {s t : Group n} (st : Step s t) : work t < work s := by
  have dec : (∀ i, (t.pending i).length ≤ (s.pending i).length) ∧
      ∃ i, (t.pending i).length < (s.pending i).length := by
    cases st with
    | lane i sh k idx off op rest head =>
      constructor
      · intro j; simp only; split
        · subst j; simp [head]
        · exact Nat.le_refl _
      · exact ⟨i,by simp [head]⟩
    | rendezvous pc tails all => exact ⟨by simp [all],⟨⟨0,hn⟩,by simp [all]⟩⟩
  obtain ⟨le,i,lt⟩ := dec
  suffices ∀ js : List (Fin n),
      (js.map fun j => (t.pending j).length).sum + (if i ∈ js then 1 else 0) ≤
      (js.map fun j => (s.pending j).length).sum by
    simpa [work, Nat.add_one_le_iff] using this (List.finRange n)
  intro js
  induction js with
  | nil => simp
  | cons j js ih =>
    have := le j
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    by_cases h : i = j
    · subst j; simp only [true_or, ite_true, eq_self]; omega
    · simp [h]; omega

end MallowCert.Spirv
