import MallowCert.Spirv.Mach
import MallowCert.Core.Caps
import MallowCert.Core.RaceFree

/-! Memory-safety projection of a compute dispatch. As in PTX, a read can
    yield any word, independently per dynamic instruction. The same holds
    for carried data and floating results. No memory consistency, functional
    equivalence or absence of races is assumed by the bounds proof. -/
namespace MallowCert.Spirv

structure Launch where
  group : Nat
  lengths : Nat → Nat
  words : Core.GpuScalar.Words
  regions : Core.Regions
  base : Nat → BitVec 64

def region (shared : Bool) (binding : Nat) := 2*binding + (if shared then 1 else 0)

/-- Counts are descriptor ranges divided by ArrayStride (OpArrayLength).
    Each grant names the disjoint logical region bound by the host, or
    the workgroup's private array. -/
structure Conforms (p : Policy) (a : Launch) : Prop where
  group : a.group < 2^32
  scalars : Core.GpuScalar.Conforms p.scalars a.words a.lengths a.regions
    (region false p.buffers.length) (a.base (region false p.buffers.length))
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
  | .udiv => (x/y) % 2^32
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
  | .param i => (a.words i).toNat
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
  | .branch _ c x y _ =>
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
theorem readonly_region_step {n} {p a} {s t : Group n} {k} (h : Invariant p a s)
    (ro : ∀ b, p.buffers[k]? = some b → b.writable = false) (st : Step s t) :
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
      obtain ⟨b,hb,_,hw⟩ := safe.1
      rw [ro b hb] at hw
      cases op <;> simp_all [Update.writes,Update.apply]
    · rfl

theorem readonly_step {n} {p a} {s t : Group n} {k b} (h : Invariant p a s)
    (bound : p.buffers[k]? = some b) (ro : b.writable = false) (st : Step s t) :
    t.memory (region false k) = s.memory (region false k) :=
  readonly_region_step h (by simp [bound,ro]) st

/-- A storage write cannot target the uniform block, even after a barrier. -/
theorem scalar_readonly {n} {p a} {s t : Group n} (h : Invariant p a s) (st : Step s t) :
    t.memory (region false p.buffers.length) = s.memory (region false p.buffers.length) :=
  readonly_region_step h (by simp) st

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

/-! The epoch of a dynamic access is the number of preceding workgroup
    barriers. The last rendezvous labels it for static analysis. Equal epochs
    have equal labels by uniformity, including repeated visits to a loop. -/
def phase (k : Nat) (es : List Event) := (sites es).foldl (fun _ pc => pc+1) k

theorem phase_append (k : Nat) (xs ys : List Event) :
    phase k (xs ++ ys) = phase (phase k xs) ys := by simp [phase,sites]

theorem phase_eq {xs ys xs' ys' : List Event}
    (same : sites (xs ++ ys) = sites (xs' ++ ys')) (n : (sites xs).length = (sites xs').length) :
    phase 0 xs = phase 0 xs' := by
  have e := congrArg (List.take (sites xs).length) same
  simp only [sites,List.filterMap_append] at e
  unfold sites at n
  rw [List.take_left,n,List.take_left] at e
  unfold phase sites
  rw [e]

/-- A static block may return without crossing a barrier, or leave the
    workgroup at one of these last barrier PCs. -/
structure Ends where
  skips : Bool
  labels : List Nat

def Ends.fromLabels (e : Ends) (ins : List Nat) :=
  if e.skips then (ins ++ e.labels).eraseDups else e.labels

-- Evaluate both child summaries exactly once, including on long sequences.
@[noinline] def Ends.seq (x y : Ends) : Ends :=
  ⟨x.skips && y.skips,y.fromLabels x.labels⟩

@[noinline] def Ends.branch (x y : Ends) : Ends :=
  ⟨x.skips || y.skips,x.labels ++ y.labels⟩

def Code.ends : Code → Ends
  | .done | .calc .. | .access .. => ⟨true,[]⟩
  | .sync pc => ⟨false,[pc+1]⟩
  | .seq x y => Ends.seq x.ends y.ends
  | .branch _ _ x y _ => Ends.branch x.ends y.ends
  | .loop _ _ _ _ body => ⟨true,body.ends.labels⟩

theorem Ends.mem {n e ins} : n ∈ Ends.fromLabels e ins ↔
    (e.skips ∧ n ∈ ins) ∨ n ∈ e.labels := by
  cases h : e.skips <;> simp [fromLabels,h]

theorem phase_sound (p a u k) (code : Code) :
    (code.ends.skips ∧ phase k (trace p a u code) = k) ∨
    phase k (trace p a u code) ∈ code.ends.labels := by
  induction code generalizing u k with
  | done | «calc» | access => exact .inl ⟨rfl,rfl⟩
  | sync => exact .inr List.mem_cons_self
  | seq x y ih jh =>
    simp only [trace,phase_append,Code.ends,Ends.seq,Bool.and_eq_true,Ends.mem]
    have hy := jh u (phase k (trace p a u x))
    have hx := ih u k
    grind
  | branch d c x y phis ih jh =>
    simp only [trace,Code.ends,Ends.branch,Bool.or_eq_true,List.mem_append]
    split <;> have := ih u k <;> have := jh u k <;> grind
  | loop d lo hi acc body ih =>
    simp only [trace,Code.ends]
    generalize List.range' _ _ = xs
    induction xs generalizing k with
    | nil => exact .inl ⟨trivial,rfl⟩
    | cons i is step =>
      rw [List.flatMap_cons,phase_append]
      have := step (phase k (trace p a (u.turn d i) body))
      have := ih (u.turn d i) k
      grind

theorem phase_mem {p a u k c ins} (mem : k ∈ ins) :
    phase k (trace p a u c) ∈ c.ends.fromLabels ins := by
  rw [Ends.mem]
  rcases phase_sound p a u k c with ⟨skip,eq⟩ | last
  · exact .inl ⟨skip,by rw [eq]; exact mem⟩
  · exact .inr last

/-- Writes to distinct columns of rows of a common pitch. The row and
    column limits come from actual dominating unsigned comparisons. -/
structure Tile where
  y0 : Nat
  pitch : Nat
  x0 : Nat
  bottom : Nat
  right : Nat
  deriving DecidableEq, Repr

def Input.word (u : Input) (d : Nat) := u.regs d % 2^32

def Tile.row (t : Tile) (a : Launch) (u : Input) := (u.word t.y0 + a.group) % 2^32

def Tile.Owns (t : Tile) (a : Launch) (u : Input) (i : Nat) :=
  t.row a u < u.word t.bottom ∧ ∃ x, x < u.word t.right ∧
    x % 256 = (u.word t.x0 + u.lane) % 256 ∧ i = (t.row a u * u.word t.pitch + x) % 2^32

def Tile.Fits (t : Tile) (u : Input) :=
  u.word t.right ≤ u.word t.pitch ∧ u.word t.bottom * u.word t.pitch ≤ 2^32

def Tile.Agree (t : Tile) (u v : Input) :=
  u.word t.y0 = v.word t.y0 ∧ u.word t.x0 = v.word t.x0 ∧
  u.word t.pitch = v.word t.pitch ∧ t.Fits u ∧ t.Fits v

open Core.RaceFree (split_row)

theorem Tile.unique {t : Tile} {a b u v i} (x : t.Owns a u i) (y : t.Owns b v i)
    (ga : a.group < 2^32) (gb : b.group < 2^32) (hu : u.lane < 256) (hv : v.lane < 256)
    (agree : t.Agree u v) : (a.group,u.lane) = (b.group,v.lane) := by
  have within {u : Input} {r x : Nat} (fits : t.Fits u) (row : r < u.word t.bottom)
      (col : x < u.word t.right) : x < u.word t.pitch ∧ r * u.word t.pitch + x < 2^32 := by
    have := Nat.mul_le_mul_right (u.word t.pitch) row
    rw [Nat.succ_mul] at this
    unfold Fits at fits
    omega
  obtain ⟨r,x,c,ex,ix⟩ := x
  obtain ⟨s,y,d,ey,iy⟩ := y
  obtain ⟨y0,x0,pitch,fu,fv⟩ := agree
  obtain ⟨cx,fx⟩ := within fu r c
  obtain ⟨cy,fy⟩ := within fv s d
  rw [Nat.mod_eq_of_lt fx,pitch] at ix
  rw [Nat.mod_eq_of_lt fy] at iy
  rw [pitch] at cx
  obtain ⟨rows,rfl⟩ := split_row cx cy (ix.symm.trans iy)
  simp only [Tile.row,y0] at rows
  rw [x0] at ex
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

/-- Each recognized family recovers the invocation from the index, or
    fixes it by a dominating guard. Unknown families cannot authorize a
    conflicting pair, even when both sites use identical SSA expressions. -/
inductive Owner where
  | globalId | localId | groupLeader | single
  | partition (l : Core.RaceFree.Layout)
  | ticket (d : Nat)
  | tile (t : Tile)
  | unknown
  deriving DecidableEq, Repr

def Owner.Owns (p : Policy) (a : Launch) (u : Input) (i : Nat) : Owner → Prop
  | .globalId => i = (a.group*p.threads+u.lane) % 2^32
  | .localId => i = u.lane
  | .groupLeader => u.lane = 0 ∧ i = a.group
  | .single => (a.group*p.threads+u.lane) % 2^32 = 0
  | .partition l => Conforms p a → u.lane < p.threads → l.Owns a.group u.lane p.threads i
  | .ticket d => i = u.word d
  | .tile t => t.Owns a u i
  | .unknown => True

/-- The memory-safety projection deliberately permits arbitrary read and
    atomic results. Only ticket and tiled addressing need facts about those
    results. A fetch-add returns the initial counter plus the invocation's
    position in the atomic modification order, modulo the word size. With
    one increment per invocation, positions fit even if the counter wraps.
    These are explicit dispatch hypotheses. -/
def Owner.Agree (u v : Input) : Owner → Prop
  | .ticket d => ∃ start i j : Nat, i < 2^32 ∧ j < 2^32 ∧ i ≠ j ∧
      u.word d = (start + i) % 2^32 ∧ v.word d = (start + j) % 2^32
  | .tile t => t.Agree u v
  | _ => True

def Owner.supported (p : Policy) (sp : Core.AccessSpace) : Owner → Bool
  | .partition l => l.check true
  | .unknown => false
  | .localId => sp.localOnly
  | .tile _ => !sp.localOnly && p.threads == 256
  | .ticket _ => !sp.localOnly
  | _ => true

def FitsGrid (p : Policy) (a : Launch) (u : Input) :=
  u.lane < p.threads ∧ a.group * p.threads + u.lane < 2^32

theorem Owner.unique {o : Owner} {p a b u v i sp}
    (su : FitsGrid p a u) (sv : FitsGrid p b v) (ca : Conforms p a) (cb : Conforms p b)
    (ne : Core.AccessSpace.distinct sp (a.group,u.lane) (b.group,v.lane))
    (ok : o.supported p sp) (agree : o.Agree u v) (x : o.Owns p a u i) (y : o.Owns p b v i) :
    False := by
  have diff := Core.AccessSpace.ne ne
  have gid (e : (a.group*p.threads+u.lane) % 2^32 = (b.group*p.threads+v.lane) % 2^32) : False := by
    rw [Nat.mod_eq_of_lt su.2,Nat.mod_eq_of_lt sv.2] at e
    obtain ⟨group,lane⟩ := split_row su.1 sv.1 e
    exact diff (Prod.ext group lane)
  cases o with
  | partition l => exact diff (l.unique (x ca su.1) (y cb sv.1) (nw := true) (localOnly := false) ok (by simp) su.1 sv.1 (fun _ => ⟨su.2,sv.2⟩))
  | globalId => exact gid (Eq.trans (Eq.symm x) y)
  | single => exact gid (Eq.trans x (Eq.symm y))
  | groupLeader => exact diff (Prod.ext (x.2.symm.trans y.2) (x.1.trans y.1.symm))
  | localId =>
    have sh : sp.localOnly := ok
    simp [Core.AccessSpace.distinct,sh] at ne
    exact ne.2 (Eq.trans (Eq.symm x) y)
  | ticket d =>
    obtain ⟨_,_,_,_,_,_,_,_⟩ := agree
    have eq : u.word d = v.word d := Eq.trans (Eq.symm x) y
    omega
  | tile t =>
    have size := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
    exact diff (Tile.unique x y ca.group cb.group (size ▸ su.1) (size ▸ sv.1) agree)
  | unknown => contradiction

end MallowCert.Spirv
