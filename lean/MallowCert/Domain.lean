/-
  MallowCert/Domain.lean
  Formally verified abstract domains (Width-aware `Interval`, Linux-eBPF `Tnum`,
  and Difference-Constraint Slack Graph `DiffEdge`) with ZERO `sorry`s!
  Every bitvector transfer function is proved sound against `Machine.lean`
  by Lean 4's kernel using arithmetic and bitwise lemmas.
-/
import MallowCert.Machine
import Std.Tactic.BVDecide

namespace MallowCert

/-! ## 1. Width-Aware Unsigned 64-Bit Interval Domain -/

structure Interval where
  lo : BitVec 64
  hi : BitVec 64
  deriving DecidableEq, Repr, BEq, Inhabited

def Interval.full : Interval := ⟨0#64, 0xFFFFFFFFFFFFFFFF#64⟩
def Interval.singleton (v : BitVec 64) : Interval := ⟨v, v⟩
def Interval.range (lo hi : BitVec 64) : Interval := ⟨lo, hi⟩
def Interval.u32Any : Interval := ⟨0#64, 0x00000000FFFFFFFF#64⟩
def Interval.u8Any  : Interval := ⟨0#64, 0x00000000000000FF#64⟩
def Interval.u16Any : Interval := ⟨0#64, 0x000000000000FFFF#64⟩

/-- An exact upper sum bounds both the mathematical addition and its machine result. -/
theorem add_below_sum {x y bound : BitVec 64}
    (h : x.toNat + y.toNat + 1 ≤ bound.toNat) :
    (x + y).toNat + 1 ≤ bound.toNat := by
  have := bound.isLt
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact h

/-- Self-test and comparison to zero agree on all four modeled flags. -/
theorem testSelf_eq_cmpZero (w : Width) (x : BitVec 64) :
    testFlags w x x = cmpFlags w x 0#64 := by
  simp [testFlags, cmpFlags, readBits, BitVec.and_assoc]

def Interval.contains (iv : Interval) (x : BitVec 64) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

def Interval.fitsInBits (iv : Interval) (w : Width) : Bool :=
  iv.hi ≤ w.mask64

def Interval.subsumedBy (a b : Interval) : Bool :=
  b.lo ≤ a.lo && a.hi ≤ b.hi

def Interval.join (a b : Interval) : Interval :=
  ⟨if a.lo ≤ b.lo then a.lo else b.lo,
   if a.hi ≤ b.hi then b.hi else a.hi⟩

def Interval.truncateBits (iv : Interval) (w : Width) : Interval :=
  match w with
  | .w64 => iv
  | .w32 =>
      if iv.hi ≤ 0x00000000FFFFFFFF#64 then iv
      else if iv.lo == iv.hi then Interval.singleton (iv.lo &&& 0x00000000FFFFFFFF#64)
      else Interval.u32Any
  | .w16 => Interval.full
  | .w8  => Interval.full

def Interval.andMaskBits (iv : Interval) (mask : BitVec 64) (w : Width) : Interval :=
  match w with
  | .w8 | .w16 => Interval.full
  | .w32 =>
      let m32 := mask &&& 0x00000000FFFFFFFF#64
      if iv.lo == iv.hi then
        Interval.singleton ((iv.lo &&& 0x00000000FFFFFFFF#64) &&& m32)
      else
        let srcHi := if iv.hi ≤ 0x00000000FFFFFFFF#64 then iv.hi else 0x00000000FFFFFFFF#64
        ⟨0#64, if srcHi ≤ m32 then srcHi else m32⟩
  | .w64 =>
      if iv.lo == iv.hi then
        Interval.singleton (iv.lo &&& mask)
      else
        ⟨0#64, if iv.hi ≤ mask then iv.hi else mask⟩

def Interval.shrConstBits (iv : Interval) (sh : BitVec 64) (w : Width) : Interval :=
  match w with
  | .w8 | .w16 => Interval.full
  | .w32 =>
      let s := sh &&& 31#64
      if iv.lo == iv.hi then
        Interval.singleton ((iv.lo &&& 0x00000000FFFFFFFF#64) >>> s)
      else if iv.hi ≤ 0x00000000FFFFFFFF#64 then
        ⟨iv.lo >>> s, iv.hi >>> s⟩
      else
        ⟨0#64, 0x00000000FFFFFFFF#64 >>> s⟩
  | .w64 =>
      let s := sh &&& 63#64
      ⟨iv.lo >>> s, iv.hi >>> s⟩

def Interval.shlConstBits (iv : Interval) (sh : BitVec 64) (w : Width) : Interval :=
  match w with
  | .w8 | .w16 => Interval.full
  | .w32 =>
      let s := sh &&& 31#64
      if iv.lo == iv.hi then
        Interval.singleton (((iv.lo &&& 0x00000000FFFFFFFF#64) <<< s) &&& 0x00000000FFFFFFFF#64)
      else if iv.hi ≤ 0x00000000FFFFFFFF#64 then
        let shiftedHi := (iv.hi <<< s) &&& 0x00000000FFFFFFFF#64
        if (shiftedHi >>> s) == iv.hi then
          ⟨(iv.lo <<< s) &&& 0x00000000FFFFFFFF#64, shiftedHi⟩
        else
          Interval.u32Any
      else
        Interval.u32Any
  | .w64 =>
      let s := sh &&& 63#64
      if iv.lo == iv.hi then
        Interval.singleton (iv.lo <<< s)
      else
        let shiftedHi := iv.hi <<< s
        if (shiftedHi >>> s) == iv.hi then
          ⟨iv.lo <<< s, shiftedHi⟩
        else
          Interval.full

def Interval.addConstBits (iv : Interval) (k : BitVec 64) (w : Width) : Interval :=
  match w with
  | .w8 | .w16 => Interval.full
  | .w32 =>
      let k32 := k &&& 0x00000000FFFFFFFF#64
      if iv.lo == iv.hi then
        Interval.singleton (((iv.lo &&& 0x00000000FFFFFFFF#64) + k32) &&& 0x00000000FFFFFFFF#64)
      else if iv.hi ≤ 0x00000000FFFFFFFF#64 && (iv.hi + k32 ≤ 0x00000000FFFFFFFF#64) && (iv.hi ≤ iv.hi + k32) then
        ⟨iv.lo + k32, iv.hi + k32⟩
      else
        Interval.u32Any
  | .w64 =>
      if iv.lo == iv.hi then
        Interval.singleton (iv.lo + k)
      else if iv.hi ≤ iv.hi + k then
        ⟨iv.lo + k, iv.hi + k⟩
      else
        Interval.full

def Interval.subConstBits (iv : Interval) (k : BitVec 64) (w : Width) : Interval :=
  match w with
  | .w8 | .w16 => Interval.full
  | .w32 =>
      let k32 := k &&& 0x00000000FFFFFFFF#64
      if iv.lo == iv.hi then
        Interval.singleton (((iv.lo &&& 0x00000000FFFFFFFF#64) - k32) &&& 0x00000000FFFFFFFF#64)
      else if iv.hi ≤ 0x00000000FFFFFFFF#64 && k32 ≤ iv.lo then
        ⟨iv.lo - k32, iv.hi - k32⟩
      else
        Interval.u32Any
  | .w64 =>
      if iv.lo == iv.hi then
        Interval.singleton (iv.lo - k)
      else if k ≤ iv.lo then
        ⟨iv.lo - k, iv.hi - k⟩
      else
        Interval.full

def Interval.addBits (a b : Interval) (w : Width) : Interval :=
  match w with
  | .w8 | .w16 => Interval.full
  | .w32 =>
      if a.hi ≤ 0x00000000FFFFFFFF#64 && b.hi ≤ 0x00000000FFFFFFFF#64 &&
         (a.hi + b.hi ≤ 0x00000000FFFFFFFF#64) then
        ⟨a.lo + b.lo, a.hi + b.hi⟩
      else
        Interval.u32Any
  | .w64 =>
      if a.hi ≤ a.hi + b.hi then
        ⟨a.lo + b.lo, a.hi + b.hi⟩
      else
        Interval.full

def Interval.mulConstBits (a : Interval) (k : BitVec 64) (w : Width) : Interval :=
  match w with
  | .w8 | .w16 => Interval.full
  | .w32 =>
      let k32 := k &&& 0x00000000FFFFFFFF#64
      if k32 == 0#64 then
        Interval.singleton 0#64
      else if a.hi ≤ 0x00000000FFFFFFFF#64 && decide (a.hi.toNat * k32.toNat ≤ 0xFFFFFFFF) then
        ⟨a.lo * k32, a.hi * k32⟩
      else
        Interval.u32Any
  | .w64 =>
      if k == 0#64 then
        Interval.singleton 0#64
      else if decide (a.hi.toNat * k.toNat < 2^64) then
        ⟨a.lo * k, a.hi * k⟩
      else
        Interval.full

def Interval.clampLt (iv : Interval) (bound : BitVec 64) : Interval :=
  if bound == 0#64 then iv
  else
    let newHi := if iv.hi ≤ bound - 1#64 then iv.hi else bound - 1#64
    ⟨if iv.lo ≤ newHi then iv.lo else newHi, newHi⟩

def Interval.clampLe (iv : Interval) (bound : BitVec 64) : Interval :=
  let newHi := if iv.hi ≤ bound then iv.hi else bound
  ⟨if iv.lo ≤ newHi then iv.lo else newHi, newHi⟩

def Interval.clampGe (iv : Interval) (bound : BitVec 64) : Interval :=
  let newLo := if bound ≤ iv.lo then iv.lo else bound
  ⟨newLo, if newLo ≤ iv.hi then iv.hi else newLo⟩

/-! ### Interval Soundness Theorems (0 `sorry`s!) -/

theorem Interval.full_contains (x : BitVec 64) : Interval.full.contains x := by
  simp [Interval.full, Interval.contains, BitVec.le_def]
  omega

theorem Interval.singleton_contains (v : BitVec 64) : (Interval.singleton v).contains v := by
  exact ⟨BitVec.le_refl _, BitVec.le_refl _⟩

theorem Interval.subsumedBy_sound {a b : Interval} {x : BitVec 64}
    (hsub : a.subsumedBy b = true) (hx : a.contains x) : b.contains x := by
  simp only [Interval.subsumedBy, Bool.and_eq_true, decide_eq_true_eq] at hsub
  exact ⟨BitVec.le_trans hsub.1 hx.1, BitVec.le_trans hx.2 hsub.2⟩

theorem Interval.join_sound_left {a b : Interval} {x : BitVec 64}
    (hx : a.contains x) : (a.join b).contains x := by
  simp only [Interval.join, Interval.contains] at *
  split <;> split <;> simp only [BitVec.le_def] at * <;> omega

theorem Interval.join_sound_right {a b : Interval} {x : BitVec 64}
    (hx : b.contains x) : (a.join b).contains x := by
  simp only [Interval.join, Interval.contains] at *
  split <;> split <;> simp only [BitVec.le_def] at * <;> omega

private theorem mask_top (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

private theorem and_le_left (x y : BitVec 64) : x &&& y ≤ x := by
  rw [BitVec.le_def, BitVec.toNat_and]
  exact Nat.and_le_left

private theorem and_le_right (x y : BitVec 64) : x &&& y ≤ y := by
  rw [BitVec.and_comm]
  exact and_le_left _ _

private theorem read_nat (w : Width) (x : BitVec 64) :
    (readBits w x).toNat = x.toNat % 2 ^ w.bits := by
  have hm : w.mask64.toNat = 2 ^ w.bits - 1 := by cases w <;> rfl
  rw [readBits, BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem mask32_eq {x : BitVec 64} (h : x ≤ 0xffffffff#64) :
    x &&& 0xffffffff#64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [show x &&& 0xffffffff#64 = readBits .w32 x from rfl, read_nat]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (BitVec.le_def.mp h))

private theorem masked32 (x : BitVec 64) : Interval.u32Any.contains (x &&& 0xffffffff#64) :=
  ⟨Nat.zero_le _, and_le_right _ _⟩

private theorem Interval.exact_of_singleton {iv : Interval} {x : BitVec 64}
    (hx : iv.contains x) (he : iv.lo = iv.hi) : x = iv.lo := by
  simp only [Interval.contains, BitVec.le_def, ← BitVec.toNat_inj] at *
  omega

theorem Interval.truncateBits_sound {iv : Interval} {old x : BitVec 64} (w : Width)
    (hx : iv.contains x) : (iv.truncateBits w).contains (writeBits w old x) := by
  cases w with
  | w8 | w16 => exact full_contains _
  | w64 => exact hx
  | w32 =>
    simp only [truncateBits, writeBits, beq_iff_eq]
    split
    · rename_i h
      rwa [mask32_eq (BitVec.le_trans hx.2 h)]
    · split
      · rename_i he
        rw [exact_of_singleton hx he]
        exact singleton_contains _
      · exact masked32 _

theorem Interval.andMaskBits_sound {iv : Interval} {x mask : BitVec 64} (w : Width)
    (hx : iv.contains x) : (iv.andMaskBits mask w).contains (evalAlu .and w x mask) := by
  cases w with
  | w8 | w16 => exact full_contains _
  | w32 =>
    simp only [andMaskBits, evalAlu, readBits, Width.mask64, writeBits, beq_iff_eq,
      BitVec.and_assoc, BitVec.and_self]
    split
    · rename_i he
      rw [exact_of_singleton hx he]
      exact singleton_contains _
    · rw [← BitVec.and_assoc]
      refine ⟨Nat.zero_le _, ?_⟩
      dsimp only
      split <;> split
      · exact BitVec.le_trans (and_le_left _ _) (BitVec.le_trans (and_le_left _ _) hx.2)
      · exact and_le_right _ _
      · exact BitVec.le_trans (and_le_left _ _) (and_le_right _ _)
      · exact and_le_right _ _
  | w64 =>
    simp only [andMaskBits, evalAlu, readBits, Width.mask64, writeBits, mask_top, beq_iff_eq]
    split
    · rename_i he
      rw [exact_of_singleton hx he]
      exact singleton_contains _
    · refine ⟨Nat.zero_le _, ?_⟩
      dsimp only
      split
      · exact BitVec.le_trans (and_le_left _ _) hx.2
      · exact and_le_right _ _

private theorem shr_mono {x y : BitVec 64} (h : x ≤ y) (s : BitVec 64) :
    x >>> s ≤ y >>> s := by
  simp only [BitVec.le_def, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_div_right (BitVec.le_def.mp h)

private theorem shr32 (x s : BitVec 64) :
    ((x &&& 0xffffffff#64) >>> s) &&& 0xffffffff#64 = (x &&& 0xffffffff#64) >>> s := by
  apply mask32_eq
  rw [BitVec.le_def, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.le_trans (Nat.div_le_self _ _) (BitVec.le_def.mp (and_le_right _ _))

private theorem shift_count32 (sh : BitVec 64) :
    sh &&& 0xffffffff#64 &&& 31#64 = sh &&& 31#64 := by
  rw [BitVec.and_assoc]
  rfl

theorem Interval.shrConstBits_sound {iv : Interval} {x : BitVec 64} (sh : BitVec 64) (w : Width)
    (hx : iv.contains x) : (iv.shrConstBits sh w).contains (evalAlu .shr w x sh) := by
  cases w with
  | w8 | w16 => exact full_contains _
  | w64 =>
    simp only [shrConstBits, evalAlu, readBits, Width.mask64, writeBits, mask_top]
    exact ⟨shr_mono hx.1 _, shr_mono hx.2 _⟩
  | w32 =>
    simp only [shrConstBits, evalAlu, readBits, Width.mask64, writeBits, beq_iff_eq,
      shift_count32, shr32]
    split
    · rename_i he
      rw [exact_of_singleton hx he]
      exact singleton_contains _
    · split
      · rename_i h
        rw [mask32_eq (BitVec.le_trans hx.2 h)]
        exact ⟨shr_mono hx.1 _, shr_mono hx.2 _⟩
      · exact ⟨Nat.zero_le _, shr_mono (and_le_right _ _) _⟩

-- Recovering the high endpoint by shifting back rules out any lost high
-- bits, so every product in the interval is exact.
private theorem shl_range {iv : Interval} {x : BitVec 64} (hx : iv.contains x)
    (s : BitVec 64) (w : Width) (h : readBits w (iv.hi <<< s) >>> s = iv.hi) :
    Interval.contains ⟨readBits w (iv.lo <<< s), readBits w (iv.hi <<< s)⟩
      (readBits w (x <<< s)) := by
  have hw : w.bits ≤ 64 := by cases w <;> decide
  have hd := Nat.pow_dvd_pow 2 hw
  have prod (v : BitVec 64) : (readBits w (v <<< s)).toNat =
      v.toNat * 2^s.toNat % 2^w.bits := by
    rw [read_nat, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_mod_of_dvd _ hd]
  have hh := congrArg BitVec.toNat h
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, prod] at hh
  have top : iv.hi.toNat * 2^s.toNat < 2^w.bits :=
    Nat.lt_of_le_of_lt (Nat.mul_le_of_le_div _ _ _ (Nat.le_of_eq hh.symm)) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have lo := Nat.mul_le_mul_right (2^s.toNat) (BitVec.le_def.mp hx.1)
  have hi := Nat.mul_le_mul_right (2^s.toNat) (BitVec.le_def.mp hx.2)
  simp only [Interval.contains, BitVec.le_def, prod, Nat.mod_eq_of_lt top,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi top),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt lo (Nat.lt_of_le_of_lt hi top))]
  exact ⟨lo, hi⟩

theorem Interval.shlConstBits_sound {iv : Interval} {x : BitVec 64} (sh : BitVec 64) (w : Width)
    (hx : iv.contains x) : (iv.shlConstBits sh w).contains (evalAlu .shl w x sh) := by
  cases w with
  | w8 | w16 => exact full_contains _
  | w32 =>
    simp only [shlConstBits, evalAlu, readBits, Width.mask64, writeBits, beq_iff_eq, shift_count32]
    split
    · rename_i he
      rw [exact_of_singleton hx he]
      exact singleton_contains _
    · split
      · rename_i h
        rw [mask32_eq (BitVec.le_trans hx.2 h)]
        split
        · exact shl_range hx (sh &&& 31#64) .w32 (by assumption)
        · exact masked32 _
      · exact masked32 _
  | w64 =>
    simp only [shlConstBits, evalAlu, readBits, Width.mask64, writeBits, mask_top, beq_iff_eq]
    split
    · rename_i he
      rw [exact_of_singleton hx he]
      exact singleton_contains _
    · split
      · rename_i h
        simpa only [readBits, Width.mask64, mask_top] using
          shl_range hx (sh &&& 63#64) .w64 (by simpa only [readBits, Width.mask64, mask_top] using h)
      · exact full_contains _

theorem Interval.addConstBits_sound {iv : Interval} {x k : BitVec 64} (w : Width)
    (hx : iv.contains x) : (iv.addConstBits k w).contains (evalAlu .add w x k) := by
  cases w with
  | w8 | w16 => exact full_contains _
  | w32 =>
    simp only [addConstBits, evalAlu, readBits, Width.mask64, writeBits, beq_iff_eq,
      Bool.and_eq_true, decide_eq_true_eq]
    split
    · rename_i he
      rw [exact_of_singleton hx he]
      exact singleton_contains _
    · split
      · rename_i h
        rw [mask32_eq (BitVec.le_trans hx.2 h.1.1)]
        simp only [contains, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat] at hx h ⊢
        rw [mask32_eq (x := x + (k &&& 0xffffffff#64)) (by simp only [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
        simp only [BitVec.toNat_add]
        omega
      · exact masked32 _
  | w64 =>
    simp only [addConstBits, evalAlu, readBits, Width.mask64, writeBits, mask_top, beq_iff_eq]
    split
    · rename_i he
      rw [exact_of_singleton hx he]
      exact singleton_contains _
    · split
      · simp only [contains, BitVec.le_def, BitVec.toNat_add] at *
        omega
      · exact full_contains _

theorem Interval.subConstBits_sound {iv : Interval} {x k : BitVec 64} (w : Width)
    (hx : iv.contains x) : (iv.subConstBits k w).contains (evalAlu .sub w x k) := by
  cases w with
  | w8 | w16 => exact full_contains _
  | w32 =>
    simp only [subConstBits, evalAlu, readBits, Width.mask64, writeBits, beq_iff_eq,
      Bool.and_eq_true, decide_eq_true_eq]
    split
    · rename_i he
      rw [exact_of_singleton hx he]
      exact singleton_contains _
    · split
      · rename_i h
        rw [mask32_eq (BitVec.le_trans hx.2 h.1)]
        have hk := BitVec.le_trans h.2 hx.1
        have hh := BitVec.le_trans hk hx.2
        have fit : x - (k &&& 0xffffffff#64) ≤ 0xffffffff#64 := by
          rw [BitVec.le_def, BitVec.toNat_sub_of_le hk]
          exact Nat.le_trans (Nat.sub_le _ _) (BitVec.le_def.mp (BitVec.le_trans hx.2 h.1))
        rw [mask32_eq fit]
        simp only [contains, BitVec.le_def, BitVec.toNat_sub_of_le h.2,
          BitVec.toNat_sub_of_le hk, BitVec.toNat_sub_of_le hh] at hx ⊢
        omega
      · exact masked32 _
  | w64 =>
    simp only [subConstBits, evalAlu, readBits, Width.mask64, writeBits, mask_top, beq_iff_eq]
    split
    · rename_i he
      rw [exact_of_singleton hx he]
      exact singleton_contains _
    · split
      · rename_i h
        have hk := BitVec.le_trans h hx.1
        have hh := BitVec.le_trans hk hx.2
        simp only [contains, BitVec.le_def, BitVec.toNat_sub_of_le h,
          BitVec.toNat_sub_of_le hk, BitVec.toNat_sub_of_le hh] at hx ⊢
        omega
      · exact full_contains _

theorem Interval.addBits_sound {a b : Interval} {x y : BitVec 64} (w : Width)
    (hx : a.contains x) (hy : b.contains y) :
    (a.addBits b w).contains (evalAlu .add w x y) := by
  cases w with
  | w8 | w16 => exact full_contains _
  | w32 =>
    simp only [addBits, evalAlu, readBits, Width.mask64, writeBits,
      Bool.and_eq_true, decide_eq_true_eq]
    split
    · rename_i h
      rw [mask32_eq (BitVec.le_trans hx.2 h.1.1), mask32_eq (BitVec.le_trans hy.2 h.1.2)]
      simp only [contains, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat] at hx hy h ⊢
      rw [mask32_eq (x := x + y) (by simp only [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      simp only [BitVec.toNat_add]
      omega
    · exact masked32 _
  | w64 =>
    simp only [addBits, evalAlu, readBits, Width.mask64, writeBits, mask_top]
    split
    · simp only [contains, BitVec.le_def, BitVec.toNat_add] at *
      omega
    · exact full_contains _

theorem Interval.mulConstBits_sound {a : Interval} {old x k : BitVec 64} (w : Width)
    (hx : a.contains x) :
    (a.mulConstBits k w).contains (writeBits w old (readBits w x * readBits w k)) := by
  cases w with
  | w8 | w16 =>
      exact Interval.full_contains _
  | w32 =>
      unfold Interval.mulConstBits
      dsimp only
      let k32 := k &&& 0x00000000FFFFFFFF#64
      change (if k32 == 0#64 then Interval.singleton 0#64
        else if a.hi ≤ 0x00000000FFFFFFFF#64 && decide (a.hi.toNat * k32.toNat ≤ 0xFFFFFFFF) then
          ⟨a.lo * k32, a.hi * k32⟩
        else Interval.u32Any).contains (writeBits .w32 old (readBits .w32 x * k32))
      have hlo_le : a.lo.toNat ≤ x.toNat := BitVec.le_def.mp hx.1
      have hx_le : x.toNat ≤ a.hi.toNat := BitVec.le_def.mp hx.2
      split
      · rename_i hk0
        have hk0' : k32 = 0#64 := eq_of_beq hk0
        rw [hk0']
        simp [writeBits, Interval.singleton, Interval.contains]
      · split
        · rename_i hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          have hhi32 : a.hi.toNat ≤ 0xFFFFFFFF := BitVec.le_def.mp hok.1
          have hprod : a.hi.toNat * k32.toNat ≤ 0xFFFFFFFF := hok.2
          have hrx : readBits .w32 x = x := by
            apply BitVec.eq_of_toNat_eq
            simp only [readBits, Width.mask64, BitVec.toNat_and]
            have : x.toNat < 2^32 := by omega
            have hm : (0x00000000FFFFFFFF#64 : BitVec 64).toNat = 2^32 - 1 := by decide
            rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt this]
          rw [hrx]
          have hmul_lo := Nat.mul_le_mul_right k32.toNat hlo_le
          have hmul_hi := Nat.mul_le_mul_right k32.toNat hx_le
          have hbound : (x * k32).toNat < 2^32 := by
            rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]; omega
          have hw32 : (writeBits .w32 old (x * k32)).toNat = x.toNat * k32.toNat := by
            unfold writeBits
            rw [BitVec.toNat_and]
            have hm : (0x00000000FFFFFFFF#64 : BitVec 64).toNat = 2^32 - 1 := by decide
            rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hbound,
                BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
          constructor <;> apply BitVec.le_def.mpr <;>
            rw [hw32, BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)] <;> omega
        · exact masked32 _
  | w64 =>
      unfold Interval.mulConstBits
      dsimp only
      have hlo_le : a.lo.toNat ≤ x.toNat := BitVec.le_def.mp hx.1
      have hx_le : x.toNat ≤ a.hi.toNat := BitVec.le_def.mp hx.2
      split
      · rename_i hk0
        have hk0' : k = 0#64 := eq_of_beq hk0
        subst hk0'
        simp [writeBits, readBits, Width.mask64, Interval.singleton, Interval.contains]
      · split
        · rename_i hprod
          simp only [decide_eq_true_eq] at hprod
          have hrx : readBits .w64 x = x := mask_top _
          have hrk : readBits .w64 k = k := mask_top _
          rw [hrx, hrk]
          have hmul_lo := Nat.mul_le_mul_right k.toNat hlo_le
          have hmul_hi := Nat.mul_le_mul_right k.toNat hx_le
          constructor <;> apply BitVec.le_def.mpr <;>
            simp only [writeBits, BitVec.toNat_mul] <;>
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] <;> omega
        · exact Interval.full_contains _

theorem Interval.clampLt_sound {iv : Interval} {x bound : BitVec 64}
    (hx : iv.contains x) (hlt : x.toNat < bound.toNat) : (iv.clampLt bound).contains x := by
  simp only [Interval.clampLt, Interval.contains, beq_iff_eq] at *
  repeat' split
  all_goals simp only [BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_ofNat] at * <;> omega

theorem Interval.clampLe_sound {iv : Interval} {x bound : BitVec 64}
    (hx : iv.contains x) (hle : x.toNat ≤ bound.toNat) : (iv.clampLe bound).contains x := by
  simp only [Interval.clampLe, Interval.contains] at *
  split <;> split <;> simp only [BitVec.le_def] at * <;> omega

theorem Interval.clampGe_sound {iv : Interval} {x bound : BitVec 64}
    (hx : iv.contains x) (hge : bound.toNat ≤ x.toNat) : (iv.clampGe bound).contains x := by
  simp only [Interval.clampGe, Interval.contains] at *
  split <;> split <;> simp only [BitVec.le_def] at * <;> omega

/-- Normalize all signed comparisons to x + gap ≤ y in signed order.
    A negative x and non-negative y are the only case that reverses the
    unsigned ordering. -/
def SignedBelow (w : Width) (x y : BitVec 64) (strict : Bool) : Prop :=
  (w.signBit ≤ x ∧ y < w.signBit) ∨
  ((x < w.signBit ↔ y < w.signBit) ∧ x.toNat + strict.toNat ≤ y.toNat)

private theorem sign_test (w : Width) (a : BitVec 64) :
    ((a &&& w.signBit) != 0#64) = decide (w.signBit ≤ readBits w a) := by
  have hs : w.signBit = BitVec.twoPow 64 (w.bits - 1) := by cases w <;> rfl
  simp only [hs, BitVec.and_twoPow, BitVec.le_def, read_nat]
  have hn : BitVec.twoPow 64 (w.bits - 1) ≠ 0#64 := by cases w <;> decide
  have ht : a.getLsbD (w.bits - 1) = decide (a.toNat / 2^(w.bits - 1) % 2 = 1) :=
    Nat.testBit_eq_decide_div_mod_eq
  rw [ht]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, ite_eq_right_iff, hn]
  cases w <;> simp [Width.bits, BitVec.toNat_twoPow] <;> omega

theorem cmpFlags_signed {w : Width} {a b : BitVec 64}
    (ha : readBits w a = a) (hb : readBits w b = b) :
    (evalCond .ltS (cmpFlags w a b) = true → SignedBelow w a b true) ∧
    (evalCond .leS (cmpFlags w a b) = true → SignedBelow w a b false) ∧
    (evalCond .gtS (cmpFlags w a b) = true → SignedBelow w b a true) ∧
    (evalCond .geS (cmpFlags w a b) = true → SignedBelow w b a false) := by
  have facts : ((cmpFlags w a b).zf = true ↔ a = b) ∧
      ((cmpFlags w a b).sf ≠ (cmpFlags w a b).of ↔
        (w.signBit ≤ a ∧ b < w.signBit) ∨
        ((a < w.signBit ↔ b < w.signBit) ∧ a < b)) := by
    have bound (v : BitVec 64) (hv : readBits w v = v) : v.toNat < 2^w.bits := by
      rw [← hv, read_nat]
      exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    have ha' := bound a ha
    have hb' := bound b hb
    have sign (v : BitVec 64) (hv : readBits w v = v) :
        ((v &&& w.signBit) != 0#64) = decide (w.signBit ≤ v) := by
      rw [sign_test, hv]
    have hd : readBits w (readBits w (a - b)) = readBits w (a - b) := by
      simp [readBits, BitVec.and_assoc]
    simp only [cmpFlags, ha, hb, ← show readBits w (a - b) = (a - b) &&& w.mask64 from rfl,
      sign a ha, sign b hb, sign _ hd, beq_iff_eq, ← BitVec.toNat_inj, BitVec.le_def,
      BitVec.lt_def, read_nat, BitVec.toNat_sub, BitVec.toNat_zero]
    have flags (sa sb sd : Bool) :
        (sd ≠ ((sa != sb) && (sd != sa))) ↔
          (sa = true ∧ sb = false) ∨ (sa = sb ∧ sd = true) := by
      cases sa <;> cases sb <;> cases sd <;> decide
    rw [flags]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide]
    cases w <;> simp [Width.bits, Width.signBit] at ha' hb' ⊢ <;> omega
  have ge := not_congr facts.2
  simp only [ne_eq, Decidable.not_not] at ge
  simp only [evalCond, bne_iff_ne, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, ge, facts.1, facts.2, SignedBelow,
    BitVec.lt_def, BitVec.le_def, ← BitVec.toNat_inj, Bool.toNat_true, Bool.toNat_false]
  omega

def Interval.clampGt (iv : Interval) (bound : BitVec 64) : Interval :=
  if bound == 0xFFFFFFFFFFFFFFFF#64 then iv else iv.clampGe (bound + 1#64)

theorem Interval.clampGt_sound {iv : Interval} {x bound : BitVec 64}
    (hx : iv.contains x) (hgt : bound.toNat < x.toNat) : (iv.clampGt bound).contains x := by
  unfold Interval.clampGt
  split
  · exact hx
  · apply Interval.clampGe_sound hx
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]
    exact hgt

/-- If the smaller value is non-negative or the larger one is negative,
    the comparison forces the same sign on both operands. -/
def Interval.sameSign (w : Width) (a b : Interval) : Bool :=
  a.hi < w.signBit || w.signBit ≤ b.lo

def Interval.signedPair (w : Width) (a b : Interval) (strict : Bool) : Interval × Interval :=
  if sameSign w a b then
    let left := if strict then a.clampLt b.hi else a.clampLe b.hi
    let right := if strict then b.clampGt a.lo else b.clampGe a.lo
    if a.hi < w.signBit then (left, right.clampLt w.signBit)
    else (left.clampGe w.signBit, right)
  else if strict && b.hi == 0#64 then (a.clampGe w.signBit, b)
  else if strict && a.lo == w.mask64 then (a, b.clampLt w.signBit)
  else (a, b)

theorem Interval.signedPair_sound {w : Width} {a b : Interval} {x y : BitVec 64} {strict : Bool}
    (hx : a.contains x) (hy : b.contains y) (hfit : y ≤ w.mask64)
    (h : SignedBelow w x y strict) :
    (signedPair w a b strict).1.contains x ∧ (signedPair w a b strict).2.contains y ∧
    (sameSign w a b = true → x.toNat + strict.toNat ≤ y.toNat) := by
  have ha := hx
  have hb := hy
  unfold SignedBelow at h
  simp only [contains, BitVec.le_def, BitVec.lt_def] at ha hb hfit h
  unfold signedPair
  split
  · rename_i same
    have hs := same
    simp only [sameSign, Bool.or_eq_true, decide_eq_true_eq, BitVec.lt_def, BitVec.le_def] at hs
    have ord : x.toNat + strict.toNat ≤ y.toNat := by omega
    refine ⟨?_, ?_, fun _ => ord⟩
    · have hl : (if strict then a.clampLt b.hi else a.clampLe b.hi).contains x := by
        cases strict <;> simp at ord
        · exact clampLe_sound hx (by omega)
        · exact clampLt_sound hx (by omega)
      by_cases hp : a.hi < w.signBit <;> simp only [hp, ↓reduceIte]
      · exact hl
      · have hn := hp
        rw [BitVec.lt_def] at hn
        exact clampGe_sound hl (by omega)
    · have hr : (if strict then b.clampGt a.lo else b.clampGe a.lo).contains y := by
        cases strict <;> simp at ord
        · exact clampGe_sound hy (by omega)
        · exact clampGt_sound hy (by omega)
      by_cases hp : a.hi < w.signBit <;> simp only [hp, ↓reduceIte]
      · rw [BitVec.lt_def] at hp
        exact clampLt_sound hr (by omega)
      · exact hr
  · rename_i diff
    refine ⟨?_, ?_, fun s => False.elim (diff s)⟩
    · split
      · rename_i hz
        simp only [Bool.and_eq_true, beq_iff_eq] at hz
        simp [hz.2] at hb
        simp [hz.1] at h
        exact clampGe_sound hx (by omega)
      · split <;> exact hx
    · split
      · exact hy
      · split
        · rename_i hm
          simp only [Bool.and_eq_true, beq_iff_eq] at hm
          rw [hm.2] at ha
          simp [hm.1] at h
          exact clampLt_sound hy (by omega)
        · exact hy

/-! ## 2. Linux eBPF-Style Tristate Number (`Tnum`) Domain -/

structure Tnum where
  val  : BitVec 64
  mask : BitVec 64
  deriving DecidableEq, Repr, BEq, Inhabited

def Tnum.unknown : Tnum := ⟨0#64, 0xFFFFFFFFFFFFFFFF#64⟩
def Tnum.const (v : BitVec 64) : Tnum := ⟨v, 0#64⟩
def Tnum.u32Any : Tnum := ⟨0#64, 0x00000000FFFFFFFF#64⟩
def Tnum.u8Any  : Tnum := ⟨0#64, 0x00000000000000FF#64⟩
def Tnum.u16Any : Tnum := ⟨0#64, 0x000000000000FFFF#64⟩

def Tnum.wf (t : Tnum) : Prop := (t.val &&& t.mask) = 0#64
def Tnum.contains (t : Tnum) (x : BitVec 64) : Prop := (x &&& ~~~t.mask) = t.val

def Tnum.subsumedBy (a b : Tnum) : Bool :=
  ((a.mask &&& ~~~b.mask) == 0#64) && ((a.val &&& ~~~b.mask) == b.val)

def Tnum.join (a b : Tnum) : Tnum :=
  let mu := a.mask ||| b.mask ||| (a.val ^^^ b.val)
  ⟨a.val &&& ~~~mu, mu⟩

def Tnum.truncateBits (t : Tnum) (w : Width) : Tnum :=
  match w with
  | .w64 => t
  | .w32 => ⟨t.val &&& 0x00000000FFFFFFFF#64, t.mask &&& 0x00000000FFFFFFFF#64⟩
  | .w16 | .w8 => Tnum.unknown

def Tnum.and (a b : Tnum) : Tnum :=
  let alpha := a.val ||| a.mask
  let beta  := b.val ||| b.mask
  let v := a.val &&& b.val
  ⟨v, (alpha &&& beta) &&& ~~~v⟩

def Tnum.or (a b : Tnum) : Tnum :=
  let v := a.val ||| b.val
  let mu := a.mask ||| b.mask
  ⟨v, mu &&& ~~~v⟩

def Tnum.xor (a b : Tnum) : Tnum :=
  let mu := a.mask ||| b.mask
  ⟨(a.val ^^^ b.val) &&& ~~~mu, mu⟩

def Tnum.add (a b : Tnum) : Tnum :=
  let sm := a.mask + b.mask
  let sv := a.val + b.val
  let sigma := sm + sv
  let chi := sigma ^^^ sv
  let eta := chi ||| a.mask ||| b.mask
  ⟨sv &&& ~~~eta, eta⟩

def Tnum.sub (a b : Tnum) : Tnum :=
  let dv := a.val - b.val
  let alpha := dv + a.mask
  let beta  := dv - b.mask
  let chi := alpha ^^^ beta
  let eta := chi ||| a.mask ||| b.mask
  ⟨dv &&& ~~~eta, eta⟩

def Tnum.andBits (a b : Tnum) (w : Width) : Tnum :=
  match w with
  | .w8 | .w16 => Tnum.unknown
  | .w32 | .w64 => (a.truncateBits w).and (b.truncateBits w)

def Tnum.orBits (a b : Tnum) (w : Width) : Tnum :=
  match w with
  | .w8 | .w16 => Tnum.unknown
  | .w32 | .w64 => (a.truncateBits w).or (b.truncateBits w)

def Tnum.xorBits (a b : Tnum) (w : Width) : Tnum :=
  match w with
  | .w8 | .w16 => Tnum.unknown
  | .w32 | .w64 => (a.truncateBits w).xor (b.truncateBits w)

def Tnum.addBits (a b : Tnum) (w : Width) : Tnum :=
  match w with
  | .w8 | .w16 => Tnum.unknown
  | .w32 | .w64 => ((a.truncateBits w).add (b.truncateBits w)).truncateBits w

def Tnum.subBits (a b : Tnum) (w : Width) : Tnum :=
  match w with
  | .w8 | .w16 => Tnum.unknown
  | .w32 | .w64 => ((a.truncateBits w).sub (b.truncateBits w)).truncateBits w

def Tnum.shlConstBits (t : Tnum) (sh : BitVec 64) (w : Width) : Tnum :=
  match w with
  | .w8 | .w16 => Tnum.unknown
  | .w32 =>
      let s := sh &&& 31#64
      let t32 := t.truncateBits .w32
      ⟨(t32.val <<< s) &&& 0x00000000FFFFFFFF#64, (t32.mask <<< s) &&& 0x00000000FFFFFFFF#64⟩
  | .w64 =>
      let s := sh &&& 63#64
      ⟨t.val <<< s, t.mask <<< s⟩

def Tnum.shrConstBits (t : Tnum) (sh : BitVec 64) (w : Width) : Tnum :=
  match w with
  | .w8 | .w16 => Tnum.unknown
  | .w32 =>
      let s := sh &&& 31#64
      let t32 := t.truncateBits .w32
      ⟨t32.val >>> s, t32.mask >>> s⟩
  | .w64 =>
      let s := sh &&& 63#64
      ⟨t.val >>> s, t.mask >>> s⟩

def Tnum.isNonZero (t : Tnum) : Bool := t.val != 0#64

def Tnum.isAligned (t : Tnum) (align : BitVec 64) : Bool :=
  ((t.val ||| t.mask) &&& (align - 1#64)) == 0#64

/-! ### Tnum Soundness Theorems -/

private theorem Tnum.bit {t : Tnum} {x : BitVec 64} (hx : t.contains x)
    (i : Nat) (hi : i < 64) :
    (x.getLsbD i && !t.mask.getLsbD i) = t.val.getLsbD i := by
  have h := congrArg (fun v : BitVec 64 => v.getLsbD i) hx
  simpa [hi] using h

theorem Tnum.unknown_contains (x : BitVec 64) : Tnum.unknown.contains x := by
  change x &&& ~~~(BitVec.allOnes 64) = 0#64
  simp

theorem Tnum.const_contains (v : BitVec 64) : (Tnum.const v).contains v := by
  simp [Tnum.const, Tnum.contains, mask_top]

theorem Tnum.le_val_or_mask {t : Tnum} {x : BitVec 64} (hx : t.contains x) :
    x.toNat ≤ (t.val ||| t.mask).toNat := by
  have h : x &&& (t.val ||| t.mask) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hb := bit hx i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    grind
  rw [← h, BitVec.toNat_and]
  exact Nat.and_le_right

theorem Tnum.subsumedBy_sound {a b : Tnum} {x : BitVec 64}
    (hsub : a.subsumedBy b = true) (hx : a.contains x) : b.contains x := by
  simp only [subsumedBy, Bool.and_eq_true, beq_iff_eq] at hsub
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm := congrArg (fun v : BitVec 64 => v.getLsbD i) hsub.1
  have hv := congrArg (fun v : BitVec 64 => v.getLsbD i) hsub.2
  have h := bit hx i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
    hi, decide_true, Bool.true_and] at hm hv ⊢
  grind

theorem Tnum.join_sound_left {a b : Tnum} {x : BitVec 64}
    (hx : a.contains x) : (a.join b).contains x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := bit hx i hi
  simp only [Tnum.join, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    hi, decide_true, Bool.true_and]
  grind

theorem Tnum.join_sound_right {a b : Tnum} {x : BitVec 64}
    (hx : b.contains x) : (a.join b).contains x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := bit hx i hi
  simp only [Tnum.join, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    hi, decide_true, Bool.true_and]
  grind

theorem Tnum.and_sound {a b : Tnum} {x y : BitVec 64}
    (hx : a.contains x) (hy : b.contains y) : (a.and b).contains (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := bit hx i hi
  have k := bit hy i hi
  simp only [Tnum.and, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
    hi, decide_true, Bool.true_and]
  grind

theorem Tnum.or_sound {a b : Tnum} {x y : BitVec 64}
    (hx : a.contains x) (hy : b.contains y) : (a.or b).contains (x ||| y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := bit hx i hi
  have k := bit hy i hi
  simp only [Tnum.or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
    hi, decide_true, Bool.true_and]
  grind

theorem Tnum.xor_sound {a b : Tnum} {x y : BitVec 64}
    (hx : a.contains x) (hy : b.contains y) : (a.xor b).contains (x ^^^ y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := bit hx i hi
  have k := bit hy i hi
  simp only [Tnum.xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    hi, decide_true, Bool.true_and]
  grind

-- A concrete input lies between its known ones and all its possible
-- ones in the bitwise order. Carry is monotone in this order.
private def BitSubset (x y : BitVec 64) : Prop :=
  ∀ i, i < 64 → x.getLsbD i = true → y.getLsbD i = true

private theorem Tnum.bounds {t : Tnum} {x : BitVec 64} (hx : t.contains x) :
    BitSubset t.val x ∧ BitSubset x (t.val ||| t.mask) := by
  constructor <;> intro i hi <;> have h := bit hx i hi
  · grind
  · rw [BitVec.getLsbD_or]
    grind

private theorem BitSubset.compl {x y : BitVec 64} (h : BitSubset x y) :
    BitSubset (~~~y) (~~~x) := by
  intro i hi
  have := h i hi
  simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  grind

private theorem carry_mono {a b x y : BitVec 64} (ha : BitSubset a x) (hb : BitSubset b y)
    (c : Bool) (i : Nat) (hi : i < 64) :
    BitVec.carry i a b c = true → BitVec.carry i x y c = true := by
  induction i with
  | zero => simp
  | succ i ih =>
    have lt : i < 64 := by omega
    specialize ih lt
    have h := ha i lt
    have k := hb i lt
    rw [BitVec.carry_succ, BitVec.carry_succ]
    unfold Bool.atLeastTwo
    grind

private theorem sub_bit (x y : BitVec 64) (i : Nat) (hi : i < 64) :
    (x - y).getLsbD i =
      (x.getLsbD i ^^ ((!y.getLsbD i) ^^ BitVec.carry i x (~~~y) true)) := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, ← BitVec.add_assoc]
  simpa [hi] using BitVec.getLsbD_add_add_bool hi x (~~~y) true

theorem Tnum.add_sound {a b : Tnum} {x y : BitVec 64}
    (ha : a.wf) (hb : b.wf) (hx : a.contains x) (hy : b.contains y) :
    (a.add b).contains (x + y) := by
  have upper : a.mask + b.mask + (a.val + b.val) =
      (a.val ||| a.mask) + (b.val ||| b.mask) := by
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ ha, ← BitVec.add_eq_or_of_and_eq_zero _ _ hb]
    ac_rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := bit hx i hi
  have k := bit hy i hi
  have low := carry_mono (bounds hx).1 (bounds hy).1 false i hi
  have high := carry_mono (bounds hx).2 (bounds hy).2 false i hi
  simp only [Tnum.add, upper, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
    BitVec.getLsbD_xor, BitVec.getLsbD_add hi, hi, decide_true, Bool.true_and]
  grind

theorem Tnum.sub_sound {a b : Tnum} {x y : BitVec 64}
    (ha : a.wf) (hb : b.wf) (hx : a.contains x) (hy : b.contains y) :
    (a.sub b).contains (x - y) := by
  have upper : a.val - b.val + a.mask = (a.val ||| a.mask) - b.val := by
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ ha, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
    ac_rfl
  have lower : a.val - b.val - b.mask = a.val - (b.val ||| b.mask) := by
    rw [BitVec.sub_sub, BitVec.add_eq_or_of_and_eq_zero _ _ hb]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := bit hx i hi
  have k := bit hy i hi
  have low := carry_mono (bounds hx).1 (bounds hy).2.compl true i hi
  have high := carry_mono (bounds hx).2 (bounds hy).1.compl true i hi
  have left := carry_mono (a := a.val) (x := a.val) (fun _ _ h => h)
    (show BitSubset b.val (b.val ||| b.mask) from by
      intro j _ hj; simp [hj]).compl true i hi
  have right := carry_mono (show BitSubset a.val (a.val ||| a.mask) from by
      intro j _ hj; simp [hj]) (b := ~~~b.val) (y := ~~~b.val) (fun _ _ h => h) true i hi
  simp only [Tnum.sub, upper, lower, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
    BitVec.getLsbD_xor, sub_bit _ _ i hi, hi, decide_true, Bool.true_and]
  grind

theorem Tnum.truncateBits_sound {t : Tnum} {old x : BitVec 64} (w : Width)
    (hx : t.contains x) :
    (t.truncateBits w).contains (writeBits w old x) := by
  cases w with
  | w8 | w16 => exact unknown_contains _
  | w64 => exact hx
  | w32 =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h := bit hx i hi
    simp only [truncateBits, writeBits, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hi, decide_true, Bool.true_and]
    grind

private theorem Tnum.low32 {t : Tnum} {x : BitVec 64} (hx : t.contains x) :
    (t.truncateBits .w32).contains (x &&& 0xffffffff#64) :=
  truncateBits_sound (old := 0) .w32 hx

private theorem Tnum.wf32 {t : Tnum} (h : t.wf) : (t.truncateBits .w32).wf := by
  unfold wf at *
  simp only [truncateBits]
  rw [show t.val &&& 0xffffffff#64 &&& (t.mask &&& 0xffffffff#64) =
    (t.val &&& t.mask) &&& (0xffffffff#64 &&& 0xffffffff#64) by ac_rfl, h, BitVec.zero_and]

theorem Tnum.andBits_sound {a b : Tnum} {x y : BitVec 64} (w : Width)
    (hx : a.contains x) (hy : b.contains y) :
    (a.andBits b w).contains (evalAlu .and w x y) := by
  cases w with
  | w8 | w16 => exact unknown_contains _
  | w64 =>
    simp only [evalAlu, writeBits, readBits, Width.mask64, mask_top]
    exact and_sound hx hy
  | w32 =>
    have masked (a b m : BitVec 64) :
        ((a &&& m) &&& (b &&& m)) &&& m = (a &&& m) &&& (b &&& m) := by
      ext i
      simp only [BitVec.getElem_and]
      grind
    simp only [evalAlu, writeBits, readBits, Width.mask64, masked]
    exact and_sound (low32 hx) (low32 hy)

theorem Tnum.orBits_sound {a b : Tnum} {x y : BitVec 64} (w : Width)
    (hx : a.contains x) (hy : b.contains y) :
    (a.orBits b w).contains (evalAlu .or w x y) := by
  cases w with
  | w8 | w16 => exact unknown_contains _
  | w64 =>
    simp only [evalAlu, writeBits, readBits, Width.mask64, mask_top]
    exact or_sound hx hy
  | w32 =>
    have masked (a b m : BitVec 64) :
        ((a &&& m) ||| (b &&& m)) &&& m = (a &&& m) ||| (b &&& m) := by
      ext i
      simp only [BitVec.getElem_and, BitVec.getElem_or]
      grind
    simp only [evalAlu, writeBits, readBits, Width.mask64, masked]
    exact or_sound (low32 hx) (low32 hy)

theorem Tnum.xorBits_sound {a b : Tnum} {x y : BitVec 64} (w : Width)
    (hx : a.contains x) (hy : b.contains y) :
    (a.xorBits b w).contains (evalAlu .xor w x y) := by
  cases w with
  | w8 | w16 => exact unknown_contains _
  | w64 =>
    simp only [evalAlu, writeBits, readBits, Width.mask64, mask_top]
    exact xor_sound hx hy
  | w32 =>
    have masked (a b m : BitVec 64) :
        ((a &&& m) ^^^ (b &&& m)) &&& m = (a &&& m) ^^^ (b &&& m) := by
      ext i
      simp only [BitVec.getElem_and, BitVec.getElem_xor]
      grind
    simp only [evalAlu, writeBits, readBits, Width.mask64, masked]
    exact xor_sound (low32 hx) (low32 hy)

theorem Tnum.addBits_sound {a b : Tnum} {x y : BitVec 64} (w : Width)
    (ha : a.wf) (hb : b.wf) (hx : a.contains x) (hy : b.contains y) :
    (a.addBits b w).contains (evalAlu .add w x y) := by
  cases w with
  | w8 | w16 => exact unknown_contains _
  | w64 =>
    simp only [evalAlu, writeBits, readBits, Width.mask64, mask_top]
    exact add_sound ha hb hx hy
  | w32 =>
    exact truncateBits_sound (old := x) .w32
      (add_sound (wf32 ha) (wf32 hb) (low32 hx) (low32 hy))

theorem Tnum.subBits_sound {a b : Tnum} {x y : BitVec 64} (w : Width)
    (ha : a.wf) (hb : b.wf) (hx : a.contains x) (hy : b.contains y) :
    (a.subBits b w).contains (evalAlu .sub w x y) := by
  cases w with
  | w8 | w16 => exact unknown_contains _
  | w64 =>
    simp only [evalAlu, writeBits, readBits, Width.mask64, mask_top]
    exact sub_sound ha hb hx hy
  | w32 =>
    exact truncateBits_sound (old := x) .w32
      (sub_sound (wf32 ha) (wf32 hb) (low32 hx) (low32 hy))

private theorem Tnum.shl_sound {t : Tnum} {x : BitVec 64} (hx : t.contains x)
    (s : BitVec 64) : Tnum.contains ⟨t.val <<< s, t.mask <<< s⟩ (x <<< s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := bit hx (i - s.toNat) (by omega)
  simp only [BitVec.shiftLeft_eq', BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  grind

theorem Tnum.shlConstBits_sound {t : Tnum} {x : BitVec 64} (sh : BitVec 64) (w : Width)
    (hx : t.contains x) :
    (t.shlConstBits sh w).contains (evalAlu .shl w x sh) := by
  cases w with
  | w8 | w16 => exact unknown_contains _
  | w64 =>
    simp only [evalAlu, writeBits, readBits, Width.mask64, mask_top]
    exact shl_sound hx _
  | w32 =>
    simp only [evalAlu, writeBits, readBits, Width.mask64, shift_count32]
    have h := low32 (shl_sound (low32 hx) (sh &&& 31#64))
    simpa only [shlConstBits, truncateBits] using h

private theorem Tnum.shr_sound {t : Tnum} {x : BitVec 64} (hx : t.contains x)
    (s : BitVec 64) : Tnum.contains ⟨t.val >>> s, t.mask >>> s⟩ (x >>> s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.ushiftRight_eq', BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases h : s.toNat + i < 64
  · exact bit hx _ h
  · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]

theorem Tnum.shrConstBits_sound {t : Tnum} {x : BitVec 64} (sh : BitVec 64) (w : Width)
    (hx : t.contains x) :
    (t.shrConstBits sh w).contains (evalAlu .shr w x sh) := by
  cases w with
  | w8 | w16 => exact unknown_contains _
  | w64 =>
    simp only [evalAlu, writeBits, readBits, Width.mask64, mask_top]
    exact shr_sound hx _
  | w32 =>
    simp only [evalAlu, writeBits, readBits, Width.mask64, shift_count32, shr32]
    exact shr_sound (low32 hx) _

/-- Exclude a particular low word by known bits, or by projecting an
    interval whose endpoints share all bits above the operand width. -/
def excludesWord (w : Width) (iv : Interval) (tn : Tnum) (k : BitVec 64) : Bool :=
  (k &&& ~~~tn.mask) != readBits w tn.val ||
    ((iv.lo &&& ~~~w.mask64) == (iv.hi &&& ~~~w.mask64) &&
      (k < readBits w iv.lo || readBits w iv.hi < k))

theorem excludesWord_sound {w : Width} {iv : Interval} {tn : Tnum} {k x : BitVec 64}
    (hi : iv.contains x) (ht : tn.contains x) (h : excludesWord w iv tn k = true) :
    readBits w x ≠ k := by
  rintro rfl
  simp only [excludesWord, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq] at h
  rcases h with h | ⟨he, h⟩
  · apply h
    unfold readBits
    rw [← show x &&& ~~~tn.mask = tn.val from ht]
    ac_rfl
  · have upper (v : BitVec 64) :
        (v &&& ~~~w.mask64).toNat = v.toNat - (readBits w v).toNat := by
      have eq : v - readBits w v = v &&& ~~~w.mask64 := by
        rw [BitVec.sub_eq_iff_eq_add, readBits, BitVec.add_eq_or_of_and_eq_zero]
        · ext i
          simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
          grind
        · ext i
          simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
          grind
      rw [← eq, BitVec.toNat_sub_of_le (show readBits w v ≤ v from and_le_left _ _)]
    have hu := congrArg BitVec.toNat he
    simp only [upper, Interval.contains, BitVec.le_def, BitVec.lt_def, read_nat] at hu hi h
    cases w <;> simp only [Width.bits] at hu h <;> omega

theorem Tnum.isNonZero_sound {t : Tnum} {x : BitVec 64}
    (hnz : t.isNonZero = true) (hx : t.contains x) : x ≠ 0#64 := by
  rintro rfl
  simp [isNonZero, ← show 0#64 &&& ~~~t.mask = t.val from hx] at hnz

theorem Tnum.isAligned_sound {t : Tnum} {x align : BitVec 64}
    (hal : t.isAligned align = true) (hx : t.contains x) : (x &&& (align - 1#64)) = 0#64 := by
  have he := eq_of_beq hal
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := congrArg (fun v : BitVec 64 => v.getLsbD i) he
  have k := (bounds hx).2 i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h k ⊢
  grind

/-! ## 3. Difference-Constraint Graph & Hardware Safety Lemmas -/

abbrev ValId := Nat

def PrefixBits (v count : BitVec 64) (bits : Nat) : Prop :=
  ∀ j < bits, v.getLsbD j = true ↔ j < count.toNat

private theorem mask8_eq {c : BitVec 64} (hc : c ≤ 255#64) : c &&& 255#64 = c := by
  apply BitVec.eq_of_toNat_eq
  change (readBits .w8 c).toNat = _
  rw [read_nat]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (BitVec.le_def.mp hc))

/-- Includes counts 0, 16, 32 and 64 without modular shift counts. -/
theorem bzhi_ones (c : BitVec 64) (h : c ≤ 255#64) :
    bzhiBits .w64 0xffffffffffffffff#64 c = (1#64 <<< c) - 1 ∧
    bzhiBits .w32 0xffffffff#64 c = readBits .w32 ((1#64 <<< c) - 1) ∧
    bzhiBits .w16 0xffff#64 c = readBits .w16 ((1#64 <<< c) - 1) := by
  have hm : 0xffffffffffffffff#64 = -1#64 := by decide
  have hs : ~~~(0xffffffffffffffff#64 <<< c) = (1#64 <<< c) - 1 := by
    rw [hm, BitVec.shiftLeft_eq', BitVec.shiftLeft_neg, BitVec.not_neg, BitVec.shiftLeft_eq']
    rfl
  simp only [bzhiBits, mask8_eq h, hs, readBits, Width.mask64, BitVec.and_self,
    BitVec.and_comm]
  rw [BitVec.and_comm, mask_top]
  simp

theorem readBits_low (w : Width) (x : BitVec 64) (j : Nat) (hj : j < w.bits) :
    (readBits w x).getLsbD j = x.getLsbD j := by
  change (readBits w x).toNat.testBit j = x.toNat.testBit j
  rw [read_nat, Nat.testBit_mod_two_pow]
  simp [hj]

theorem bzhi_prefix (w : Width) (x c : BitVec 64) (hx : readBits w x = w.mask64)
    (hc : c ≤ 255#64) : PrefixBits (bzhiBits w x c) c w.bits := by
  have h : c &&& 255#64 = c := mask8_eq hc
  have ho : readBits w (~~~0#64) = w.mask64 := by
    cases w <;> simp [readBits, Width.mask64]
  intro j hj
  have hj' : j < 64 := by cases w <;> simp [Width.bits] at hj <;> omega
  rw [bzhiBits, h, hx, ← ho, BitVec.getLsbD_and, readBits_low _ _ _ hj]
  have hd : j - c.toNat < 64 := by omega
  change ((~~~0#64).getLsbD j && (~~~((~~~0#64) <<< c)).getLsbD j) = true ↔ _
  simp only [BitVec.shiftLeft_eq', BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hj', hd, decide_true]
  simp

/-- A full-width product. Recording the machine result modulo 2^64 lets the
    bounds check come *after* the multiply, even if the index was overwritten. -/
structure ScaledBy where
  scaled : ValId
  idx : ValId
  stride : Nat
  extra : Nat -- upper bound on the intra-element byte offset
  deriving DecidableEq, Repr, BEq

def ScaledBy.holds (env : ValId → BitVec 64) (p : ScaledBy) : Prop :=
  ∃ k ≤ p.extra, (env p.scaled).toNat = ((env p.idx).toNat * p.stride + k) % 2^64

/-- Once the element and field are in range, multiplication was exact and
    the entire field lies within the slice. No assumption about signed IMUL
    overflow or the high bits of the index is needed. -/
theorem ScaledBy.inBounds {env p} {len disp bytes : Nat}
    (h : ScaledBy.holds env p) (hi : (env p.idx).toNat + 1 ≤ len)
    (hf : p.extra + disp + bytes ≤ p.stride) (hn : len * p.stride < 2^64) :
    (∃ k ≤ p.extra, (env p.scaled).toNat = (env p.idx).toNat * p.stride + k) ∧
    (env p.scaled).toNat + disp + bytes ≤ len * p.stride := by
  have hm := Nat.mul_le_mul_right p.stride hi
  rw [Nat.add_mul, Nat.one_mul] at hm
  obtain ⟨k, hk, h⟩ := h
  rw [Nat.mod_eq_of_lt (by omega)] at h
  exact ⟨⟨k, hk, h⟩, by omega⟩

/-- Layer-1 memory capability carried by a register or stack slot. -/
inductive RegCap where
  | scalar
  /-- May contain pointer bits, but carries no permission to dereference them. -/
  | rawPtr
  | optPtr      (rid : RegionId) (minBytes : Nat) (writable : Bool) (fields : FieldSpans)
  | ptrRegion   (rid : RegionId) (minBytes : Nat) (writable : Bool) (fields : FieldSpans)
  | sliceRegion (rid : RegionId) (lenVal : ValId) (elemSize : Nat) (writable : Bool) (guarded : Bool := false)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- A known aligned qword at a byte offset relative to entry RSP. -/
structure Slot where
  off : Int
  vid : ValId
  cap : RegCap
  deriving DecidableEq, Repr, BEq

/-- Unsigned no-wrap difference edge: `lhs + offset ≤ rhs` in natural numbers. -/
structure DiffEdge where
  lhs    : ValId
  rhs    : ValId
  offset : Nat
  deriving DecidableEq, Repr, BEq

def DiffEdge.holds (env : ValId → BitVec 64) (e : DiffEdge) : Prop :=
  (env e.lhs).toNat + e.offset ≤ (env e.rhs).toNat

/-- Single relaxation pass over difference edges updating a map `ValId → Option Nat`. -/
def relaxStep (edges : List DiffEdge) (best : List (ValId × Nat)) : List (ValId × Nat) :=
  edges.foldl (fun acc e =>
    match acc.find? (fun p => p.1 == e.lhs) with
    | none => acc
    | some (_, du) =>
        let cand := du + e.offset
        match acc.find? (fun p => p.1 == e.rhs) with
        | none => (e.rhs, cand) :: acc
        | some (_, prev) => if cand > prev then (e.rhs, cand) :: acc else acc
  ) best

def maxDiffSlack (lhs rhs : ValId) (edges : List DiffEdge) (fuel : Nat := 16) : Option Nat :=
  let rec go (n : Nat) (best : List (ValId × Nat)) : List (ValId × Nat) :=
    match n with
    | 0 => best
    | k + 1 => go k (relaxStep edges best)
  let finalBest := go fuel [(lhs, 0)]
  (finalBest.find? (fun p => p.1 == rhs)).map Prod.snd

def proveDiffLe (lhs rhs : ValId) (needed : Nat) (edges : List DiffEdge) : Bool :=
  match maxDiffSlack lhs rhs edges with
  | some s => s ≥ needed
  | none => false

theorem relaxStep_sound (env : ValId → BitVec 64) (lhs : ValId)
    (edges : List DiffEdge) (hedges : ∀ e ∈ edges, e.holds env)
    (best : List (ValId × Nat))
    (hbest : ∀ p ∈ best, (env lhs).toNat + p.2 ≤ (env p.1).toNat) :
    ∀ p ∈ relaxStep edges best, (env lhs).toNat + p.2 ≤ (env p.1).toNat := by
  unfold relaxStep
  induction edges generalizing best with
  | nil => exact hbest
  | cons e es ih =>
      simp only [List.foldl_cons]
      apply ih (fun e' he' => hedges e' (List.mem_cons_of_mem e he'))
      have he : e.holds env := hedges e List.mem_cons_self
      unfold DiffEdge.holds at he
      cases hfind : best.find? (fun p => p.1 == e.lhs) with
      | none => exact hbest
      | some pu =>
          have hpu_mem : pu ∈ best := List.mem_of_find?_eq_some hfind
          have hpu_eq : pu.1 = e.lhs := by
            have := List.find?_some hfind
            simpa using this
          have hpu_le : (env lhs).toNat + pu.2 ≤ (env e.lhs).toNat := by
            rw [← hpu_eq]; exact hbest pu hpu_mem
          dsimp only
          cases hfind2 : best.find? (fun p => p.1 == e.rhs) with
          | none =>
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hmem
              · dsimp only; omega
              · exact hbest p hmem
          | some pv =>
              dsimp only
              split
              · intro p hp
                rcases List.mem_cons.mp hp with rfl | hmem
                · dsimp only; omega
                · exact hbest p hmem
              · exact hbest

theorem maxDiffSlack_sound (env : ValId → BitVec 64) (lhs rhs : ValId)
    (edges : List DiffEdge) (hedges : ∀ e ∈ edges, e.holds env) (fuel : Nat)
    {s : Nat} (hs : maxDiffSlack lhs rhs edges fuel = some s) :
    (env lhs).toNat + s ≤ (env rhs).toNat := by
  unfold maxDiffSlack at hs
  have hgo : ∀ n best,
      (∀ p ∈ best, (env lhs).toNat + p.2 ≤ (env p.1).toNat) →
      ∀ p ∈ maxDiffSlack.go edges n best, (env lhs).toNat + p.2 ≤ (env p.1).toNat := by
    intro n
    induction n with
    | zero => intro best hb; exact hb
    | succ k ih =>
        intro best hb
        exact ih (relaxStep edges best) (relaxStep_sound env lhs edges hedges best hb)
  have hinit : ∀ p ∈ [(lhs, 0)], (env lhs).toNat + p.2 ≤ (env p.1).toNat := by
    intro p hp
    simp only [List.mem_singleton] at hp
    rw [hp]
    dsimp only
    omega
  have hfinal := hgo fuel [(lhs, 0)] hinit
  cases hf : (maxDiffSlack.go edges fuel [(lhs, 0)]).find? (fun p => p.1 == rhs) with
  | none => simp [hf] at hs
  | some p =>
      simp [hf] at hs
      have hpmem := List.mem_of_find?_eq_some hf
      have hpeq : p.1 = rhs := by simpa using List.find?_some hf
      have hle := hfinal p hpmem
      rw [hpeq, hs] at hle
      exact hle

theorem proveDiffLe_sound (env : ValId → BitVec 64) (lhs rhs : ValId) (needed : Nat)
    (edges : List DiffEdge) (hedges : ∀ e ∈ edges, e.holds env)
    (hp : proveDiffLe lhs rhs needed edges = true) :
    (env lhs).toNat + needed ≤ (env rhs).toNat := by
  unfold proveDiffLe at hp
  cases h : maxDiffSlack lhs rhs edges with
  | none => simp [h] at hp
  | some s =>
      simp [h] at hp
      have hle := maxDiffSlack_sound env lhs rhs edges hedges 16 h
      omega

/-- Soundness of slice indexed access with SWAR/unrolled slack:
    If `idx + ceil((disp + accessBytes) / elemSize) ≤ sliceLen`, `scale = elemSize`,
    and `r.len = sliceLen * elemSize` with no address-space wraparound (`base + r.len < 2^64`),
    then `m.canAccess rid (base + idx * elemSize + disp) accessBytes isWrite = true`! -/
theorem sliceAccess_sound (m : Mem) (rid : RegionId) (r : Region)
    (hreg : m.regions rid = some r) (halive : r.alive = true) (hnf : r.inFlight = false)
    (hwr : isWrite = false ∨ r.writable = true)
    (hfields : r.fields = [])
    (hnowrap : r.base.toNat + r.span < 2^64)
    (elemSize sliceLen disp accessBytes : Nat) (idx : BitVec 64)
    (hes : elemSize ≥ 1) (hes_lt : elemSize < 2^64) (hlen : r.len = sliceLen * elemSize)
    (hslack : idx.toNat + ((disp + accessBytes + elemSize - 1) / elemSize) ≤ sliceLen) :
    let addr := r.base + idx * BitVec.ofNat 64 elemSize + BitVec.ofInt 64 (Int.ofNat disp)
    m.canAccess rid addr accessBytes isWrite = true := by
  have hlen_sp : r.len ≤ r.span := r.len_le_span
  have hceil : disp + accessBytes ≤ ((disp + accessBytes + elemSize - 1) / elemSize) * elemSize := by
    have hdiv := Nat.div_add_mod (disp + accessBytes + elemSize - 1) elemSize
    have hmod : (disp + accessBytes + elemSize - 1) % elemSize < elemSize := Nat.mod_lt _ (by omega)
    rw [Nat.mul_comm] at hdiv
    omega
  have hidx_mul : idx.toNat * elemSize + (disp + accessBytes) ≤ r.len := by
    rw [hlen]
    have hmul : (idx.toNat + ((disp + accessBytes + elemSize - 1) / elemSize)) * elemSize ≤ sliceLen * elemSize :=
      Nat.mul_le_mul_right elemSize hslack
    rw [Nat.add_mul] at hmul
    omega
  have hidx_lt : idx.toNat * elemSize < 2^64 := by omega
  have hdisp_lt : disp < 2^64 := by omega
  have hmul_bv : (idx * BitVec.ofNat 64 elemSize).toNat = idx.toNat * elemSize := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hes_lt, Nat.mod_eq_of_lt hidx_lt]
  have hdisp_bv : (BitVec.ofInt 64 (Int.ofNat disp)).toNat = disp := by
    simp [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdisp_lt]
  have haddr_nat : (r.base + idx * BitVec.ofNat 64 elemSize + BitVec.ofInt 64 (Int.ofNat disp)).toNat
      = r.base.toNat + idx.toNat * elemSize + disp := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hmul_bv, hdisp_bv]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold Mem.canAccess
  have hwr_b : (!isWrite || r.writable) = true := by
    rcases hwr with h | h <;> simp [h]
  simp only [hreg, halive, hnf, hwr_b, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, ⟨by omega, hnowrap⟩, by simp [hfields, rawWriteOK]⟩

/-- Soundness of `guarded_u32` slice access backed by a `2^32 * elemSize` virtual guard zone:
    any index with `idx + ceil((disp + accessBytes) / elemSize) ≤ 2^32` stays strictly inside
    `[r.base, r.base + r.span)` without requiring `idx < sliceLen`. -/
theorem guardedSliceAccess_sound (m : Mem) (rid : RegionId) (r : Region)
    (hreg : m.regions rid = some r) (halive : r.alive = true) (hnf : r.inFlight = false)
    (hwr : isWrite = false ∨ r.writable = true)
    (hfields : r.fields = [])
    (hnowrap : r.base.toNat + r.span < 2^64)
    (elemSize disp accessBytes : Nat) (idx : BitVec 64)
    (hes : elemSize ≥ 1) (hes_lt : elemSize < 2^64)
    (hguard : 2^32 * elemSize ≤ r.guardLen)
    (hslack : idx.toNat + ((disp + accessBytes + elemSize - 1) / elemSize) ≤ 2^32) :
    let addr := r.base + idx * BitVec.ofNat 64 elemSize + BitVec.ofInt 64 (Int.ofNat disp)
    m.canAccess rid addr accessBytes isWrite = true := by
  have hguard_sp : r.guardLen ≤ r.span := r.guardLen_le_span
  have hceil : disp + accessBytes ≤ ((disp + accessBytes + elemSize - 1) / elemSize) * elemSize := by
    have hdiv := Nat.div_add_mod (disp + accessBytes + elemSize - 1) elemSize
    have hmod : (disp + accessBytes + elemSize - 1) % elemSize < elemSize := Nat.mod_lt _ (by omega)
    rw [Nat.mul_comm] at hdiv
    omega
  have hidx_mul : idx.toNat * elemSize + (disp + accessBytes) ≤ r.span := by
    have hmul : (idx.toNat + ((disp + accessBytes + elemSize - 1) / elemSize)) * elemSize ≤ 2^32 * elemSize :=
      Nat.mul_le_mul_right elemSize hslack
    rw [Nat.add_mul] at hmul
    omega
  have hidx_lt : idx.toNat * elemSize < 2^64 := by omega
  have hdisp_lt : disp < 2^64 := by omega
  have hmul_bv : (idx * BitVec.ofNat 64 elemSize).toNat = idx.toNat * elemSize := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hes_lt, Nat.mod_eq_of_lt hidx_lt]
  have hdisp_bv : (BitVec.ofInt 64 (Int.ofNat disp)).toNat = disp := by
    simp [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdisp_lt]
  have haddr_nat : (r.base + idx * BitVec.ofNat 64 elemSize + BitVec.ofInt 64 (Int.ofNat disp)).toNat
      = r.base.toNat + idx.toNat * elemSize + disp := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hmul_bv, hdisp_bv]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold Mem.canAccess
  have hwr_b : (!isWrite || r.writable) = true := by
    rcases hwr with h | h <;> simp [h]
  simp only [hreg, halive, hnf, hwr_b, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, ⟨by omega, hnowrap⟩, by simp [hfields, rawWriteOK]⟩

/-- Soundness of unsigned 64-bit `div` (`rdx < divisor`, e.g., `rdx == 0`, and `divisor ≠ 0`). -/
theorem divU64_no_fault (raxVal rdxVal divVal : BitVec 64)
    (hnz : divVal ≠ 0#64) (hnoov : rdxVal.toNat < divVal.toNat) :
    (execDivU .w64 raxVal rdxVal divVal).isSome = true := by
  unfold execDivU readBits Width.mask64 Width.bits
  have hmask : ∀ v : BitVec 64, v &&& 0xFFFFFFFFFFFFFFFF#64 = v := mask_top
  have hwne : (Width.w64 == Width.w8) = false := by decide
  simp only [hmask, hwne, Bool.false_eq_true, ↓reduceIte]
  have hd_pos : divVal.toNat > 0 := by
    have : divVal.toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq (by simpa using h))
    omega
  have hd_ne : (divVal.toNat == 0) = false := by simp; omega
  simp only [hd_ne, Bool.false_eq_true, ↓reduceIte]
  have hrax_lt : raxVal.toNat < 2^64 := raxVal.isLt
  have hq_lt : (rdxVal.toNat * 2^64 + raxVal.toNat) / divVal.toNat ≤ 2^64 - 1 := by
    have hmul : rdxVal.toNat * 2^64 + raxVal.toNat < divVal.toNat * 2^64 := by
      have h1 : (rdxVal.toNat + 1) * 2^64 ≤ divVal.toNat * 2^64 := Nat.mul_le_mul_right _ (by omega)
      omega
    have hlt := Nat.div_lt_of_lt_mul hmul
    omega
  have hnot_gt : ((rdxVal.toNat * 2^64 + raxVal.toNat) / divVal.toNat > 2^64 - 1) = false := by
    simp; omega
  simp [hnot_gt]

/-- Soundness of unsigned 32-bit `div` (`edx < divisor32`, e.g., `edx == 0`, and `divisor32 ≠ 0`). -/
theorem divU32_no_fault (raxVal rdxVal divVal : BitVec 64)
    (hnz : (readBits .w32 divVal) ≠ 0#64)
    (hnoov : (readBits .w32 rdxVal).toNat < (readBits .w32 divVal).toNat) :
    (execDivU .w32 raxVal rdxVal divVal).isSome = true := by
  unfold execDivU Width.bits
  have hwne : (Width.w32 == Width.w8) = false := by decide
  simp only [hwne, Bool.false_eq_true, ↓reduceIte]
  have hd_pos : (readBits .w32 divVal).toNat > 0 := by
    have : (readBits .w32 divVal).toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq (by simpa using h))
    omega
  have hd_ne : ((readBits .w32 divVal).toNat == 0) = false := by simp; omega
  simp only [hd_ne, Bool.false_eq_true, ↓reduceIte]
  have hrax_lt : (readBits .w32 raxVal).toNat < 2^32 := by
    unfold readBits Width.mask64
    have : (raxVal &&& 0x00000000FFFFFFFF#64) ≤ 0x00000000FFFFFFFF#64 := and_le_right _ _
    rw [BitVec.le_def] at this
    simpa using Nat.lt_succ_of_le this
  have hq_lt : ((readBits .w32 rdxVal).toNat * 2^32 + (readBits .w32 raxVal).toNat) / (readBits .w32 divVal).toNat ≤ 2^32 - 1 := by
    have hmul : (readBits .w32 rdxVal).toNat * 2^32 + (readBits .w32 raxVal).toNat < (readBits .w32 divVal).toNat * 2^32 := by
      have h1 : ((readBits .w32 rdxVal).toNat + 1) * 2^32 ≤ (readBits .w32 divVal).toNat * 2^32 := Nat.mul_le_mul_right _ (by omega)
      omega
    have hlt := Nat.div_lt_of_lt_mul hmul
    omega
  have hnot_gt : (((readBits .w32 rdxVal).toNat * 2^32 + (readBits .w32 raxVal).toNat) / (readBits .w32 divVal).toNat > 2^32 - 1) = false := by
    simp; omega
  simp [hnot_gt]

/-- Truncation towards zero cannot enlarge the dividend's magnitude. The
    asymmetric endpoint matters only when the divisor is -1. -/
private theorem tdiv_bounds {n d : Int} {half : Nat} (_hp : 0 < half)
    (hn : -(half : Int) ≤ n ∧ n < half) (hd : d ≠ 0)
    (hov : ¬(n = -(half : Int) ∧ d = -1)) :
    -(half : Int) ≤ n.tdiv d ∧ n.tdiv d ≤ (half : Int) - 1 := by
  by_cases one : d = 1
  · rw [one, Int.tdiv_one]; omega
  by_cases neg : d = -1
  · rw [neg, Int.tdiv_neg, Int.tdiv_one]; omega
  have big : 2 ≤ d.natAbs := by omega
  have small : (n.tdiv d).natAbs ≤ half / 2 := by
    rw [Int.natAbs_tdiv]
    exact Nat.le_trans (Nat.div_le_div_right (by omega : n.natAbs ≤ half))
      (Nat.div_le_div_left big (by decide))
  omega

private theorem divS_no_fault (w : Width) (a hi b : BitVec 64)
    (hw : w = .w32 ∨ w = .w64)
    (hs : toSignedInt w hi * Int.ofNat (2 ^ w.bits) + Int.ofNat (readBits w a).toNat =
      toSignedInt w a)
    (hnz : readBits w b ≠ 0#64)
    (hov : ¬(readBits w a = w.signBit ∧ readBits w b = w.mask64)) :
    (execDivS w a hi b).isSome = true := by
  have fit (x : BitVec 64) : (readBits w x).toNat < 2 ^ w.bits := by
    have h : readBits w x ≤ w.mask64 := and_le_right _ _
    rcases hw with rfl | rfl <;> simp [BitVec.le_def, Width.mask64, Width.bits] at h ⊢ <;> omega
  have ha := fit a
  have hb := fit b
  have h8 : (w == .w8) = false := by rcases hw with rfl | rfl <;> decide
  let half := 2 ^ (w.bits - 1)
  have hp : 0 < half := Nat.pow_pos (by decide)
  have hmod : 2 ^ w.bits = 2 * half := by rcases hw with rfl | rfl <;> rfl
  have hbit : w.signBit.toNat = half := by rcases hw with rfl | rfl <;> rfl
  have hmask : w.mask64.toNat = 2 * half - 1 := by rcases hw with rfl | rfl <;> rfl
  have hn : (readBits w b).toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h)
  simp only [← BitVec.toNat_inj, hbit, hmask] at hov
  have hd : toSignedInt w b ≠ 0 := by
    simp only [toSignedInt, Int.ofNat_eq_natCast]
    split <;> omega
  have bounds := tdiv_bounds (n := toSignedInt w a) hp (by
    simp only [toSignedInt, Int.ofNat_eq_natCast]; split <;> omega) hd (by
    simp only [toSignedInt, Int.ofNat_eq_natCast]; split <;> split <;> omega)
  unfold execDivS
  simp only [beq_false_of_ne hd, h8, Bool.false_eq_true, ↓reduceIte, hs]
  split
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast] at h
    omega
  · rfl

/-- The high word produced by CDQ or CQO reconstructs the signed low word. -/
private theorem signHigh_correct {w : Width} (hw : w = .w32 ∨ w = .w64) (a : BitVec 64) :
    let hi := if (a &&& w.signBit) != 0#64 then w.mask64 else 0#64
    toSignedInt w hi * Int.ofNat (2 ^ w.bits) + Int.ofNat (readBits w a).toNat =
      toSignedInt w a := by
  have hbit : ((a &&& w.signBit) != 0#64) = decide (w.signBit ≤ readBits w a) := by
    exact sign_test w a
  have hhalf : w.signBit.toNat = 2 ^ (w.bits - 1) := by rcases hw with rfl | rfl <;> rfl
  simp only [hbit, BitVec.le_def, hhalf]
  by_cases h : (readBits w a).toNat < 2 ^ (w.bits - 1)
  · simp only [Nat.not_le.mpr h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hz : toSignedInt w 0#64 = 0 := by rcases hw with rfl | rfl <;> decide
    rw [hz, Int.zero_mul, Int.zero_add]
    simp only [toSignedInt, h, ↓reduceIte]
  · simp only [Nat.le_of_not_lt h, decide_true, ↓reduceIte]
    have hm : toSignedInt w w.mask64 = -1 := by rcases hw with rfl | rfl <;> decide
    rw [hm]
    simp only [toSignedInt, h, ↓reduceIte]
    omega

theorem divS32_no_fault (a b : BitVec 64) (hnz : readBits .w32 b ≠ 0#64)
    (hov : ¬(readBits .w32 a = 0x80000000#64 ∧ readBits .w32 b = 0xFFFFFFFF#64)) :
    let hi := if (a &&& 0x80000000#64) != 0#64 then 0xFFFFFFFF#64 else 0#64
    (execDivS .w32 a hi b).isSome = true :=
  divS_no_fault .w32 a _ b (.inl rfl) (signHigh_correct (.inl rfl) a) hnz hov

theorem divS64_no_fault (a b : BitVec 64) (hnz : readBits .w64 b ≠ 0#64)
    (hov : ¬(readBits .w64 a = 0x8000000000000000#64 ∧ readBits .w64 b = 0xFFFFFFFFFFFFFFFF#64)) :
    let hi := if (a &&& 0x8000000000000000#64) != 0#64 then 0xFFFFFFFFFFFFFFFF#64 else 0#64
    (execDivS .w64 a hi b).isSome = true :=
  divS_no_fault .w64 a _ b (.inr rfl) (signHigh_correct (.inr rfl) a) hnz hov

/-! Scalar bounds shared by bit operations and vector extractions. -/

theorem countBits_le (op : CountOp) (w : Width) (x : BitVec 64) :
    countBits op w x ≤ op.bound w := by
  unfold countBits
  cases op <;> dsimp only
  · refine Nat.le_trans ((List.length_filter_le _ _)) (by simp)
  · refine Nat.le_trans ((List.takeWhile_prefix _).length_le) (by simp)
  · refine Nat.le_trans ((List.takeWhile_prefix _).length_le) (by simp)
  · refine Nat.le_trans ((List.takeWhile_prefix _).length_le) (by simp)
  · exact Nat.sub_le _ _

def countInterval (op : CountOp) (w : Width) : Interval :=
  ⟨0#64, BitVec.ofNat 64 (op.bound w)⟩

theorem countValue_le (op : CountOp) (w : Width) (x : BitVec 64) :
    (countInterval op w).contains (BitVec.ofNat 64 (countBits op w x)) ∧
    BitVec.ofNat 64 (countBits op w x) ≤ 0xff#64 := by
  have h := countBits_le op w x
  have hb : op.bound w ≤ 64 := by
    unfold CountOp.bound
    cases w <;> simp only [Width.bits] <;> split <;> omega
  simp only [Interval.contains, countInterval, BitVec.le_def, BitVec.toNat_ofNat]
  omega

theorem VecWidth.dvd_modulus (w : VecWidth) : w.bytes ∣ 2^64 := by
  cases w with
  | narrow w => cases w <;> decide
  | w128 | w256 | w512 => decide

theorem VecMem.stackAligned_of_entry (m : VecMem) (sp : Int)
    (h : m.size.bytes = 16 ∧ m.stackAligned 0 sp = true) (block : Nat) :
    m.stackAligned block sp = true := by
  simp only [VecMem.stackAligned, h.1, decide_eq_true_eq] at *
  omega

end MallowCert
