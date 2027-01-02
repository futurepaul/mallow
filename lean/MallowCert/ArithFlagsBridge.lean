import MallowCert.Machine
import MallowCert.Arm64Machine
import MallowCert.WasmMachine

/- Arithmetic identities used by the instruction sequences in the three
   translation validators. The x86 model reads masked operands, ARM C is
   inverted on subtraction, and Wasm observes flags through comparisons. -/
namespace MallowCert.ArithFlagsBridge
open Core.ArithFlags

private theorem narrow (w : Width) (x : BitVec 64) :
    (readBits w x).truncate w.bits = x.truncate w.bits := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, readBits, BitVec.toNat_and, BitVec.toNat_setWidth,
      show w.mask64.toNat = 2^w.bits - 1 by cases w <;> decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

theorem x86_add (w : Width) (x y : BitVec 64) (old : Flags) :
    let f := aluFlags .add w x y old
    let a := x.truncate w.bits
    let b := y.truncate w.bits
    (f.of, f.cf) = ((addOvfS a b).2, (addOvfU a b).2) := by
  simp [aluFlags, arithResult, narrow, addOvfS, addOvfU, addCarryU_fst]

theorem x86_sub (w : Width) (x y : BitVec 64) (old : Flags) :
    let f := aluFlags .sub w x y old
    let a := x.truncate w.bits
    let b := y.truncate w.bits
    (f.of, f.cf) = ((subOvfS a b).2, (subOvfU a b).2) := by
  simp [aluFlags, arithResult, narrow, subOvfS, subOvfU, subBorrowU_fst]
  cases (x.truncate w.bits).msb <;> cases (y.truncate w.bits).msb <;> simp

theorem x86_mul (w : Width) (x y : BitVec 64) (signed : Bool) :
    let a := x.truncate w.bits
    let b := y.truncate w.bits
    let f := productFlags signed w x y
    let ov := if signed then (mulOvfS a b).2 else (mulOvfU a b).2
    (f.of, f.cf) = (ov, ov) := by
  simp [productFlags, narrow]

theorem x86_adc_sbb (w : Width) (x y : BitVec 64) (c sub : Bool) :
    let a := x.truncate w.bits
    let b := y.truncate w.bits
    let t := if sub then subBorrowU a b c else addCarryU a b c
    let r := arithResult sub w x y c
    (r.1, r.2.cf) = (t.1.zeroExtend 64, t.2) := by
  simp [arithResult, narrow]

open Arm64

theorem arm_adds (w : Arm64Width) (x y : X) (c : Bool) :
    let a := x.truncate w.bits
    let b := y.truncate w.bits
    let f := (carryResult (if w == .w32 then .adds32 else .adds) x y c).2
    (f.holds .vs, f.holds .hs) = ((addOvfS a b).2, (addOvfU a b).2) := by
  cases w <;> exact Prod.ext (addOvfS_eq_arm64_v _ _) rfl

theorem arm_subs (w : Arm64Width) (x y : X) (c : Bool) :
    let a := x.truncate w.bits
    let b := y.truncate w.bits
    let f := (carryResult (if w == .w32 then .subs32 else .subs) x y c).2
    (f.holds .vs, f.holds .lo) = ((subOvfS a b).2, (subOvfU a b).2) := by
  have h := congrArg (fun z => !z.2) (subOvfU_arm64_subs (x.truncate w.bits) (y.truncate w.bits))
  simp only [Bool.not_not] at h
  cases w <;> exact Prod.ext (subOvfS_eq_arm64_v (by decide) _ _) h

theorem arm_adcs (w : Arm64Width) (x y : X) (cin : Bool) :
    let t := addCarryU (x.truncate w.bits) (y.truncate w.bits) cin
    let r := carryResult (if w == .w32 then .adcs32 else .adcs) x y cin
    (r.1, r.2.holds .hs) = (t.1.zeroExtend 64, t.2) := by
  cases w <;> rfl

theorem arm_sbcs (w : Arm64Width) (x y : X) (bin : Bool) :
    let t := subBorrowU (x.truncate w.bits) (y.truncate w.bits) bin
    let r := carryResult (if w == .w32 then .sbcs32 else .sbcs) x y (!bin)
    (r.1, r.2.holds .lo) = (t.1.zeroExtend 64, t.2) := by
  have h := congrArg (fun z => (z.1.zeroExtend 64, !z.2))
    (subBorrowU_arm64_polarity (x.truncate w.bits) (y.truncate w.bits) bin)
  simp only [Bool.not_not] at h
  cases w <;> exact h

theorem arm_smulh (x y : X) :
    (aluResult .w64 x y .smulh != (aluResult .w64 x y .mul).sshiftRight 63) =
    (mulOvfS x y).2 := (mulOvfS_eq_arm64_hi (by decide) x y).symm

theorem arm_umulh (x y : X) :
    (aluResult .w64 x y .umulh != 0) = (mulOvfU x y).2 := by
  have h : aluResult .w64 x y .umulh = mulHiU x y := by
    change BitVec.ofNat 64 (x.toNat * y.toNat / 2^64) = _
    rw [← mulHiU_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [h]; rfl

private theorem wasm_negative (w : Wasm.Word) (a : BitVec w.bits) :
    Wasm.comparison w .ltS a.toNat 0 = Wasm.truth a.msb := by
  have h := a.isLt
  apply congrArg Wasm.truth
  apply Bool.eq_iff_iff.mpr
  simp [Wasm.signed, msb_iff_toNat, Nat.two_pow_pos]
  split <;> norm_cast <;> omega

theorem wasm_signed_add (w : Wasm.Word) (a b : BitVec w.bits) :
    Wasm.comparison w .ltS (((a ^^^ (a+b)) &&& (b ^^^ (a+b))).toNat) 0 =
    Wasm.truth (addOvfS a b).2 := by rw [wasm_negative, addOvfS_eq_xor_and_msb]

theorem wasm_signed_sub (w : Wasm.Word) (a b : BitVec w.bits) :
    Wasm.comparison w .ltS (((a ^^^ (a-b)) &&& (a ^^^ b)).toNat) 0 =
    Wasm.truth (subOvfS a b).2 := by rw [wasm_negative, BitVec.and_comm, subOvfS_eq_xor_and_msb]

theorem wasm_carry (w : Wasm.Word) (a b : BitVec w.bits) (c : Bool) :
    let k := if c then 1 else 0
    let s := a + b
    let d := a - b
    (addCarryU a b c, subBorrowU a b c) =
      ((s+k, decide (s < a) || decide (s+k < s)), (d-k, decide (a < b) || decide (d < k))) := by
  have hw : w.bits > 0 := by cases w <;> decide
  exact Prod.ext (addCarryU_wasm_eq hw a b c) (subBorrowU_wasm_eq hw a b c)

/-- ARM SMULL and the Wasm signed widening check compare the full product
    against the sign extension of the low word. -/
theorem signed_wide (a b : BitVec 32) :
    (a.signExtend 64 * b.signExtend 64 != (a*b).signExtend 64) = (mulOvfS a b).2 := by
  rw [bne_comm]
  rfl

theorem unsigned_wide (a b : BitVec 32) :
    (a.zeroExtend 64 * b.zeroExtend 64 != (a*b).zeroExtend 64) = (mulOvfU a b).2 := by
  apply Bool.eq_iff_iff.mpr
  rw [mulOvfU_iff_nat, bne_iff_ne, Ne, ← BitVec.toNat_inj, mulOvfU_wide_toNat,
    BitVec.toNat_setWidth, BitVec.toNat_mul]
  omega

theorem arm_smull (a b : BitVec 32) :
    let wide := a.signExtend 64 * b.signExtend 64
    (wide != extend wide .sxtw) = (mulOvfS a b).2 := by
  have h : (a.signExtend 64 * b.signExtend 64).truncate 32 = a*b := mulOvfS_wide_truncate a b
  change (_ != ((a.signExtend 64 * b.signExtend 64).truncate 32).signExtend 64) = _
  rw [h, signed_wide]

theorem arm_umull (a b : BitVec 32) :
    ((a.zeroExtend 64 * b.zeroExtend 64) >>> 32 != 0) = (mulOvfU a b).2 := by
  apply Bool.eq_iff_iff.mpr
  rw [mulOvfU_iff_nat, bne_iff_ne, Ne, ← BitVec.toNat_inj,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, mulOvfU_wide_toNat]
  have : (0 : BitVec 64).toNat = 0 := rfl
  omega

/-- High word via four 32-bit products. The two intermediate sums are bounded
    separately, so the machine can use plain i64.add on both. -/
def halvesHigh (a b : BitVec 64) : Nat :=
  let k := 2^32
  let al := a.toNat % k
  let ah := a.toNat / k
  let bl := b.toNat % k
  let bh := b.toNat / k
  let t := ah*bl + al*bl/k
  ah*bh + t/k + (al*bh + t%k)/k

theorem mixed_bound (a b c : Nat) (ha : a < 2^32) (hb : b < 2^32) (hc : c < 2^32) :
    a*b+c < 2^64 := by
  have := Nat.mul_le_mul (show a ≤ 4294967295 by omega) (show b ≤ 4294967295 by omega)
  omega

theorem halvesHigh_eq (a b : BitVec 64) : halvesHigh a b = (mulHiU a b).toNat := by
  rw [mulHiU_toNat]
  let k := 2^32
  have hp : a.toNat*b.toNat = (a.toNat%k)*(b.toNat%k) + k*((a.toNat/k)*(b.toNat%k)) +
      k*((a.toNat%k)*(b.toNat/k)) + k*(k*((a.toNat/k)*(b.toNat/k))) := by
    calc
      _ = (a.toNat%k + k*(a.toNat/k)) * (b.toNat%k + k*(b.toNat/k)) := by
        rw [Nat.mod_add_div, Nat.mod_add_div]
      _ = _ := by simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm,
        Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  dsimp only [halvesHigh]
  unfold k at hp
  omega

private theorem sign_mask (a b : BitVec 64) :
    (a.sshiftRight 63 &&& b) = if a.msb then b else 0 := by
  have ha := a.isLt
  by_cases h : a.msb = true
  · have eq : a.sshiftRight 63 = BitVec.allOnes 64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sshiftRight, ite_eq_left h, Nat.shiftRight_eq_div_pow, BitVec.toNat_allOnes]
      rw [msb_iff_toNat] at h
      omega
    rw [eq, BitVec.allOnes_and, ite_eq_left h]
  · have eq : a.sshiftRight 63 = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sshiftRight, ite_eq_right h, Nat.shiftRight_eq_div_pow]
      change a.toNat / 2^63 = 0
      rw [msb_iff_toNat] at h
      omega
    simp [eq, h]

theorem wasm_mul_signed (a b : BitVec 64) :
    BitVec.ofNat 64 (halvesHigh a b) - (a.sshiftRight 63 &&& b) - (b.sshiftRight 63 &&& a) =
    mulHiS a b := by
  rw [halvesHigh_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq, sign_mask, sign_mask]
  apply BitVec.eq_of_toNat_eq
  let p := a.signExtend 128 * b.signExtend 128
  have hp : p.toInt = a.toInt * b.toInt := mulOvfS_wide_toInt (by decide) a b
  rw [BitVec.toInt_eq_toNat_cond p] at hp
  rw [BitVec.toNat_sub, BitVec.toNat_sub, mulHiU_toNat, mulHiS, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  change _ = (p.toNat / 2^64) % 2^64
  have hzero : (0 : BitVec 64).toNat = 0 := rfl
  cases ha : a.msb <;> cases hb : b.msb
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, hzero]
    first | rw [toInt_eq_of_msb_false (by decide) ha] at hp | rw [toInt_eq_of_msb_true (by decide) ha] at hp
    first | rw [toInt_eq_of_msb_false (by decide) hb] at hp | rw [toInt_eq_of_msb_true (by decide) hb] at hp
    try simp only [Int.sub_mul, Int.mul_sub] at hp
    have haBound := a.isLt
    have hbBound := b.isLt
    have := (mulHiU a b).isLt
    rw [mulHiU_toNat] at this
    split at hp <;> omega

theorem wasm_mul_signed_overflow (a b : BitVec 64) :
    let hi := BitVec.ofNat 64 (halvesHigh a b) - (a.sshiftRight 63 &&& b) - (b.sshiftRight 63 &&& a)
    (hi != (a*b).sshiftRight 63) = (mulOvfS a b).2 := by
  dsimp only
  rw [wasm_mul_signed]
  exact (mulOvfS_eq_arm64_hi (by decide) a b).symm

theorem wasm_mul_unsigned_overflow (a b : BitVec 64) :
    (BitVec.ofNat 64 (halvesHigh a b) != 0) = (mulOvfU a b).2 := by
  rw [halvesHigh_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

end MallowCert.ArithFlagsBridge
