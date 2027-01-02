import Std

/-! Race checks on byte intervals. The ISA supplies the address language and
    the proof that its access log covers every dynamic occurrence. A barrier
    only partitions *shared* storage, never the dispatch's global buffers. -/
namespace MallowCert.Core

inductive AccessKind where
  | read | write
  deriving DecidableEq, Repr

def AccessKind.ofWrite (w : Bool) : AccessKind := if w then .write else .read

def AccessKind.conflicts (a b : AccessKind) := a == .write || b == .write

theorem AccessKind.conflicts_iff {a b : AccessKind} :
    a.conflicts b ↔ a = .write ∨ b = .write := by simp [conflicts]

inductive AccessSpace where
  | global (buf : String)
  | shared (arr : String) (epoch : Nat)
  deriving DecidableEq, Repr

def AccessSpace.name : AccessSpace → String
  | .global n | .shared n _ => n

def AccessSpace.localOnly : AccessSpace → Bool
  | .global _ => false
  | .shared .. => true

def AccessSpace.distinct (s : AccessSpace) (u v : Nat × Nat) : Prop :=
  if s.localOnly then u.1 = v.1 ∧ u.2 ≠ v.2 else u ≠ v

theorem AccessSpace.ne {s : AccessSpace} {u v} (h : s.distinct u v) : u ≠ v := by
  unfold distinct at h
  split at h
  · exact fun eq => h.2 (congrArg Prod.snd eq)
  · exact h

namespace RaceFree

/-- XOR permutes the lanes of a power-of-two tile. -/
def xorLimit (a b : Nat) := 2 ^ ((max a b).log2 + 1)

theorem xorLimit_sound {x y a b : Nat} (hx : x ≤ a) (hy : y ≤ b) :
    x ^^^ y < xorLimit a b :=
  Nat.xor_lt_two_pow (Nat.lt_of_le_of_lt (Nat.le_trans hx (Nat.le_max_left a b)) Nat.lt_log2_self)
    (Nat.lt_of_le_of_lt (Nat.le_trans hy (Nat.le_max_right a b)) Nat.lt_log2_self)

theorem xor_injective {w : Nat} {x y c : BitVec w} (eq : x ^^^ c = y ^^^ c) : x = y :=
  (BitVec.xor_left_inj c).mp eq

theorem xor_masks_ne {w : Nat} (x : BitVec w) {a b : BitVec w} (ne : a ≠ b) :
    x ^^^ a ≠ x ^^^ b := fun eq => ne ((BitVec.xor_right_inj x).mp eq)

/-- Recover both digits of a non-wrapping linearization. -/
theorem split_row {i j x y pitch : Nat} (hx : x < pitch) (hy : y < pitch)
    (eq : i*pitch + x = j*pitch + y) : i = j ∧ x = y := by
  have inj {i j : Nat} (lt : i < j) : i*pitch + pitch ≤ j*pitch := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right pitch lt
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · have := inj h; omega
  · omega
  · have := inj h; omega

/-- A group selects a tile by quotient and remainder. The lane selects
    a row and a column within it. The last row may have padding. -/
def gridRank (m pitch height cols g t : Nat) :=
  (g / m * height + t / cols) * pitch + (g % m * cols + t % cols)

theorem grid_inner_lt {m pitch cols : Nat} (hm : 0 < m) (hc : 0 < cols)
    (room : m * cols ≤ pitch) (g t : Nat) : g % m * cols + t % cols < pitch := by
  have h := Nat.mul_le_mul_right cols (Nat.mod_lt g hm)
  rw [Nat.succ_mul] at h
  have := Nat.mod_lt t hc
  omega

theorem gridRank_unique {m pitch height cols g t g' t' : Nat}
    (hm : 0 < m) (hc : 0 < cols) (room : m * cols ≤ pitch)
    (ht : t / cols < height) (ht' : t' / cols < height)
    (eq : gridRank m pitch height cols g t = gridRank m pitch height cols g' t') :
    (g,t) = (g',t') := by
  obtain ⟨rows,inner⟩ := split_row (grid_inner_lt hm hc room g t) (grid_inner_lt hm hc room g' t') eq
  obtain ⟨q,i⟩ := split_row ht ht' rows
  obtain ⟨r,j⟩ := split_row (Nat.mod_lt t hc) (Nat.mod_lt t' hc) inner
  apply Prod.ext
  · exact (Nat.div_add_mod g m).symm.trans (by rw [q,r,Nat.div_add_mod])
  · exact (Nat.div_add_mod t cols).symm.trans (by rw [i,j,Nat.div_add_mod])

theorem partition_ne {i j x y k : Nat} (different : i ≠ j)
    (hx : x < 2^k) (hy : y < 2^k) (hi : (i <<< k) + x < 2^32)
    (hj : (j <<< k) + y < 2^32) :
    ((i <<< k) + x) % 2^32 ≠ ((j <<< k) + y) % 2^32 := by
  rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  exact fun eq => different (split_row hx hy eq).1

/-- Distinct tiles own disjoint pixels for any pitch, including padding. -/
theorem square_ne {tx ty ux uy dx dy ex ey side pitch : Nat}
    (different : (tx,ty) ≠ (ux,uy)) (hx : dx < side) (hy : dy < side)
    (kx : ex < side) (ky : ey < side) (right : tx*side + side ≤ pitch)
    (right' : ux*side + side ≤ pitch) :
    (ty*side + dy)*pitch + (tx*side + dx) ≠
    (uy*side + ey)*pitch + (ux*side + ex) := by
  intro eq
  obtain ⟨rows,cols⟩ := split_row (by omega) (by omega) eq
  exact different (Prod.ext (split_row hx kx cols).1 (split_row hy ky rows).1)

/- A bit can carry an invocation coordinate, be known zero or be arbitrary.
   The latter includes all data fetched from memory. Track only the low 32
   bits at every operation, so discarding an identifying bit fails closed. -/
inductive Axis where
  | group | lane | gid
  deriving DecidableEq, Repr

def coords (g l w : Nat) : Axis → Nat
  | .group => g
  | .lane => l
  | .gid => (g*w+l) % 2^32

inductive Bit where
  | zero | source (a : Axis) (i : Nat) | inverted (a : Axis) (i : Nat) | any
  deriving DecidableEq, Repr

def Bit.Holds (v : Axis → Nat) (b : Bool) : Bit → Prop
  | .zero => b = false
  | .source a i => b = (v a).testBit i
  | .inverted a i => b = !(v a).testBit i
  | .any => True

abbrev Bits := Nat → Bit

namespace Bits

def Valid (v : Axis → Nat) (x : Nat) (b : Bits) :=
  ∀ i < 32, (b i).Holds v (x.testBit i)

def unknown : Bits := fun _ => .any

/-- A checked upper bound can reserve the high bits just like a mask. -/
def bounded (limit : Nat) : Bits := fun i => if limit ≤ 2^i then .zero else .any
def source (a : Axis) (limit : Nat) : Bits :=
  fun i => if limit ≤ 2^i then .zero else .source a i
def mask (x : Bits) (m : Nat) : Bits := fun i => if m.testBit i then x i else .zero
def xorMask (x : Bits) (m : Nat) : Bits := fun i =>
  if m.testBit i then match x i with
    | .source a j => .inverted a j
    | .inverted a j => .source a j
    | _ => .any
  else x i
def left (x : Bits) (k : Nat) : Bits := fun i => if i < k then .zero else x (i-k)
def right (x : Bits) (k : Nat) : Bits := fun i => if k+i < 32 then x (k+i) else .zero
def scale (x : Bits) (n : Nat) : Bits :=
  if n = 2^n.log2 then left x n.log2 else unknown
def union (x y : Bits) : Bits := fun i =>
  if x i = .zero then y i else if y i = .zero then x i else .any
def plus (x y : Bits) : Bits :=
  if (List.range 32).all (fun i => x i == .zero || y i == .zero)
  then union x y else unknown

variable {v : Axis → Nat} {x y : Nat} {a b : Bits}

theorem opaque_valid : Valid v x unknown := fun _ _ => trivial

theorem bounded_valid {n} (h : x % 2^32 < n) : Valid v x (bounded n) := by
  intro i hi
  unfold bounded
  split
  · have eq := Nat.testBit_lt_two_pow (show x % 2^32 < 2^i by omega)
    rw [Nat.testBit_mod_two_pow] at eq
    simpa [hi,Bit.Holds] using eq
  · trivial

theorem source_valid {axis n} (h : v axis < n) : Valid v (v axis) (source axis n) := by
  intro i _
  unfold source
  split
  · exact Nat.testBit_lt_two_pow (by omega)
  · rfl

theorem Valid.low (h : Valid v x a) : Valid v (x % 2^32) a := by
  intro i hi
  rw [Nat.testBit_mod_two_pow]; simpa [hi] using h i hi

theorem Valid.mask (h : Valid v x a) (m) : Valid v (x &&& m) (mask a m) := by
  intro i hi
  cases e : m.testBit i <;> simp [Bits.mask,e]
  · rfl
  · exact h i hi

theorem Valid.xorMask (h : Valid v x a) (m) : Valid v (x ^^^ m) (xorMask a m) := by
  intro i hi
  have valid := h i hi
  rw [Nat.testBit_xor]
  cases e : m.testBit i
  · simpa [Bits.xorMask,e] using valid
  · cases ha : a i <;> simp [Bits.xorMask,e,ha,Bit.Holds] at valid ⊢ <;> simp [valid]

theorem Valid.left (h : Valid v x a) (k) : Valid v (x <<< k) (left a k) := by
  intro i hi
  by_cases lt : i < k
  · simp [Bits.left,lt,Nat.not_le_of_lt lt,Bit.Holds]
  · simp [Bits.left,lt,Nat.le_of_not_lt lt,h _ (show i-k < 32 by omega)]

theorem Valid.right (h : Valid v x a) (k) : Valid v ((x % 2^32) >>> k) (right a k) := by
  intro i _
  rw [Nat.testBit_shiftRight,Nat.testBit_mod_two_pow]
  by_cases lt : k+i < 32 <;> simp [Bits.right,lt]
  · exact h _ lt
  · rfl

theorem Valid.scale (h : Valid v x a) (n) : Valid v (x*n) (scale a n) := by
  unfold Bits.scale
  split
  · rename_i hn
    simpa only [Nat.shiftLeft_eq,← hn] using h.left n.log2
  · exact opaque_valid

theorem Valid.union (hx : Valid v x a) (hy : Valid v y b) :
    Valid v (x ||| y) (union a b) := by
  intro i hi
  have ha := hx i hi
  have hb := hy i hi
  rw [Nat.testBit_or]
  unfold Bits.union
  split
  · rename_i e; rw [e] at ha; rwa [show x.testBit i = false from ha,Bool.false_or]
  split
  · rename_i e; rw [e] at hb; rwa [show y.testBit i = false from hb,Bool.or_false]
  · trivial

private theorem no_carry {x y : Nat} (h : x &&& y = 0) : x+y = x ||| y := by
  induction y using Nat.div2Induction generalizing x with
  | ind y ih =>
    obtain rfl | pos := Nat.eq_zero_or_pos y
    · simp
    have low := congrArg (· % 2) h
    have high := congrArg (· / 2) h
    rw [show 2 = 2^1 from rfl,Nat.and_mod_two_pow] at low
    rw [Nat.and_div_two] at high
    have eq := ih pos high
    rw [← Nat.mod_add_div (x ||| y) 2,Nat.or_mod_two,Nat.or_div_two,← eq]
    rcases Nat.mod_two_eq_zero_or_one x with hx|hx <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy|hy <;> simp [hx,hy] at low ⊢ <;> omega

theorem Valid.plus (hx : Valid v x a) (hy : Valid v y b) :
    Valid v ((x+y) % 2^32) (plus a b) := by
  unfold Bits.plus
  split
  · rename_i ok
    have disjoint : (x % 2^32) &&& (y % 2^32) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
      by_cases hi : i < 32
      · have test := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
        simp only [Bool.or_eq_true,beq_iff_eq] at test
        rcases test with e|e
        · have hl := hx i hi; rw [e] at hl; simp [show x.testBit i = false from hl]
        · have hr := hy i hi; rw [e] at hr; simp [show y.testBit i = false from hr]
      · simp [hi]
    rw [Nat.add_mod,no_carry disjoint]
    exact (hx.low.union hy.low).low
  · exact opaque_valid

end Bits

/-- The address is sufficient if every possibly nonzero bit of the global
    ID, or of both group and lane, can be read back at a fixed position.
    Two sites must agree on this mapping, including the coordinate bounds. -/
structure Layout where
  fields : List (Nat × Bit)
  groups : Nat
  lanes : Nat
  gids : Nat
  deriving DecidableEq, Repr

def Bits.layout (b : Bits) (groups lanes gids : Nat) : Layout :=
  ⟨(List.range 32).map fun i => (i,b i),groups,lanes,gids⟩

def Layout.recovers (l : Layout) (axis : Axis) (n : Nat) :=
  n ≤ 2^32 && (List.range 32).all fun i =>
    n ≤ 2^i || l.fields.any fun f => f.2 == .source axis i || f.2 == .inverted axis i

def Layout.check (l : Layout) (noWrap : Bool) (localOnly : Bool := false) :=
  (noWrap && l.recovers .gid l.gids) ||
  ((localOnly || l.recovers .group l.groups) && l.recovers .lane l.lanes)

structure Layout.Owns (l : Layout) (g t w x : Nat) : Prop where
  group : g < l.groups
  lane : t < l.lanes
  gid : (g*w+t) % 2^32 < l.gids
  holds : ∀ f ∈ l.fields, f.2.Holds (coords g t w) (x.testBit f.1)

theorem Bits.owns {b g t w x groups lanes gids} (h : Valid (coords g t w) x b)
    (hg : g < groups) (ht : t < lanes) (hi : (g*w+t) % 2^32 < gids) :
    (layout b groups lanes gids).Owns g t w x := by
  refine ⟨hg,ht,hi,?_⟩
  intro f hf
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hf
  exact h i (List.mem_range.mp mem)

/-- Keep only coordinates encoded at the same position and polarity at
    every site. Offsets, padding bits and redundant swizzle bits may differ. -/
def Layout.common (l : Layout) (ls : List Layout) : Layout :=
  { l with fields := l.fields.filter fun f => ls.all fun r => r.fields.contains f }

def Layout.within (r l : Layout) : Bool :=
  r.groups ≤ l.groups && r.lanes ≤ l.lanes && r.gids ≤ l.gids

theorem Layout.Owns.common {l r : Layout} {ls g t w x}
    (owns : r.Owns g t w x) (mem : r ∈ ls) (ok : r.within l) :
    (l.common ls).Owns g t w x := by
  simp only [within,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨Nat.lt_of_lt_of_le owns.group ok.1.1,Nat.lt_of_lt_of_le owns.lane ok.1.2,
    Nat.lt_of_lt_of_le owns.gid ok.2,fun f hf =>
      owns.holds f (List.contains_iff_mem.mp (List.all_eq_true.mp (List.mem_filter.mp hf).2 r mem))⟩

theorem Layout.unique {l : Layout} {g t h u w x nw localOnly}
    (a : l.Owns g t w x) (b : l.Owns h u w x) (ok : l.check nw localOnly) (cta : localOnly → g = h)
    (ht : t < w) (hu : u < w)
    (fits : nw → g*w+t < 2^32 ∧ h*w+u < 2^32) : (g,t) = (h,u) := by
  have recover {axis n} (check : l.recovers axis n)
      (ha : coords g t w axis < n) (hb : coords h u w axis < n) :
      coords g t w axis = coords h u w axis := by
    simp only [recovers,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      Bool.or_eq_true,List.mem_range,List.any_eq_true,beq_iff_eq] at check
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases small : n ≤ 2^i
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha small),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb small)]
    have hi : i < 32 := Nat.lt_of_not_ge fun ge =>
      small (Nat.le_trans check.1 (Nat.pow_le_pow_right (by decide) ge))
    obtain ⟨f,hf,eq⟩ := (check.2 i hi).resolve_left small
    have va := a.holds f hf
    have vb := b.holds f hf
    rcases eq with eq | eq <;> rw [eq] at va vb
    · exact Eq.trans (Eq.symm va) vb
    · simp only [Bit.Holds] at va vb
      simpa using va.symm.trans vb
  simp only [check,Bool.or_eq_true,Bool.and_eq_true] at ok
  rcases ok with ⟨nw,ok⟩ | ⟨gc,lc⟩
  · have eq := recover ok a.gid b.gid
    simp only [coords,Nat.mod_eq_of_lt (fits nw).1,Nat.mod_eq_of_lt (fits nw).2] at eq
    exact Prod.ext (split_row ht hu eq).1 (split_row ht hu eq).2
  · exact Prod.ext (gc.elim cta (fun test => recover test a.group b.group)) (recover lc a.lane b.lane)

def Apart (x w y z : Nat) := x + w ≤ y ∨ y + z ≤ x

theorem cells_apart {i j stride a b w z : Nat} (ne : i ≠ j) (ha : a+w ≤ stride) (hb : b+z ≤ stride) :
    Apart (i*stride+a) w (j*stride+b) z := by
  unfold Apart
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · have := Nat.mul_le_mul_right stride h
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_right stride h
    rw [Nat.succ_mul] at this
    omega

theorem fields_apart {i j stride a b : Nat} (ne : i ≠ j) (ha : a+4 ≤ stride) (hb : b+4 ≤ stride) :
    Apart (i*stride+a) 4 (j*stride+b) 4 := cells_apart ne ha hb

theorem xor_apart {n : Nat} {i j c : BitVec n} {stride a b w z : Nat}
    (ne : i ≠ j) (ha : a+w ≤ stride) (hb : b+z ≤ stride) :
    Apart ((i ^^^ c).toNat*stride+a) w ((j ^^^ c).toNat*stride+b) z :=
  cells_apart (fun eq => ne (xor_injective (BitVec.eq_of_toNat_eq eq))) ha hb

/-- Retain self-pairs. One instruction runs in many different invocations. -/
def pairs (kind : α → AccessKind) (separate : α → α → Bool) (xs : List α) :=
  xs.all fun a => xs.all fun b => !(kind a).conflicts (kind b) || separate a b

theorem pairs_sound {kind : α → AccessKind} {separate xs a b}
    (ok : pairs kind separate xs) (ma : a ∈ xs) (mb : b ∈ xs)
    (conflict : (kind a).conflicts (kind b)) : separate a b := by
  simpa [conflict] using List.all_eq_true.mp (List.all_eq_true.mp ok a ma) b mb

/-- Group by allocation and epoch before invoking the target's interval
    engine. A read-only epoch never needs index normalization. -/
def groups (space : α → AccessSpace) (kind : α → AccessKind)
    (check : AccessSpace → List α → Bool) (xs : List α) :=
  (xs.map space).eraseDups.all fun s =>
    let g := xs.filter (fun x => space x == s)
    !(g.any (fun x => kind x == .write)) || check s g

theorem groups_sound {space : α → AccessSpace} {kind check xs a b}
    (ok : groups space kind check xs) (ma : a ∈ xs) (mb : b ∈ xs)
    (same : space a = space b) (conflict : (kind a).conflicts (kind b)) :
    check (space a) (xs.filter (fun x => space x == space a)) := by
  have ha := List.all_eq_true.mp ok (space a) (by simpa using ⟨a,ma,rfl⟩)
  have write : (xs.filter (fun x => space x == space a)).any (fun x => kind x == .write) := by
    apply List.any_eq_true.mpr
    rcases AccessKind.conflicts_iff.mp conflict with h | h
    · exact ⟨a,by simp [ma],by simp [h]⟩
    · exact ⟨b,by simp [mb,same],by simp [h]⟩
  simpa [write] using ha

/-- A run with a common symbolic origin. Only equal kinds may merge, so
    a read can never hide a write. Gaps may be covered conservatively. -/
structure Region (κ : Type) where
  key : κ
  kind : AccessKind
  lo : Nat
  span : Nat

def Region.covers (b a : Region κ) : Prop :=
  a.key = b.key ∧ a.kind = b.kind ∧ b.lo ≤ a.lo ∧ a.lo + a.span ≤ b.lo + b.span

theorem Region.covers_refl (a : Region κ) : a.covers a := ⟨rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩

def coalesce [DecidableEq κ] (rs : List (Region κ)) : List (Region κ) :=
  rs.foldr (fun a rest => match rest with
    | [] => [a]
    | b :: bs =>
      if a.key == b.key && a.kind == b.kind then
        let lo := min a.lo b.lo
        let hi := max (a.lo + a.span) (b.lo + b.span)
        ⟨a.key,a.kind,lo,hi - lo⟩ :: bs
      else a :: b :: bs) []

theorem coalesce_covers [DecidableEq κ] {g : List (Region κ)} {x} (mem : x ∈ g) :
    ∃ b ∈ coalesce g, b.covers x := by
  unfold coalesce
  induction g with
  | nil => contradiction
  | cons a as ih =>
    rw [List.foldr_cons]
    split
    · rename_i h
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_,List.mem_cons_self,Region.covers_refl _⟩
      · obtain ⟨_,m,_⟩ := ih mem; rw [h] at m; contradiction
    · rename_i b bs h
      rw [h] at ih
      split
      · rename_i same
        obtain ⟨key,kind⟩ := by simpa only [Bool.and_eq_true,beq_iff_eq] using same
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨_,List.mem_cons_self,rfl,rfl,by dsimp; omega,by dsimp; omega⟩
        · obtain ⟨c,m,hc⟩ := ih mem
          rcases List.mem_cons.mp m with rfl | m
          · obtain ⟨p,e,lo,hi⟩ := hc
            exact ⟨_,List.mem_cons_self,p.trans key.symm,e.trans kind.symm,by dsimp; omega,by dsimp; omega⟩
          · exact ⟨_,List.mem_cons_of_mem _ m,hc⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨_,List.mem_cons_self,Region.covers_refl _⟩
        · obtain ⟨c,m,hc⟩ := ih mem
          exact ⟨_,List.mem_cons_of_mem _ m,hc⟩

end RaceFree
end MallowCert.Core
