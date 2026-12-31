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

def Apart (x w y z : Nat) := x + w ≤ y ∨ y + z ≤ x

theorem fields_apart {i j stride a b : Nat} (ne : i ≠ j) (ha : a+4 ≤ stride) (hb : b+4 ≤ stride) :
    Apart (i*stride+a) 4 (j*stride+b) 4 := by
  unfold Apart
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · have := Nat.mul_le_mul_right stride h
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_right stride h
    rw [Nat.succ_mul] at this
    omega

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
