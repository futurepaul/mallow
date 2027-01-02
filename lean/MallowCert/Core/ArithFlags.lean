import Std

/-! Architecture-independent L0 semantics and bit-exact algebraic theorems for
CPU hardware overflow, carry, and borrow flags across 8-, 16-, 32-, and 64-bit
widths (and arbitrary `n > 0`).

Covers signed overflow (`addOvfS`, `subOvfS`, `negOvfS`, `mulOvfS`), unsigned
carry/borrow (`addCarryU`, `addOvfU`, `subBorrowU`, `subOvfU`, `mulOvfU`),
ARM64 `AddWithCarry`/`SBCS` inverted-borrow polarity and `MUL+SMULH+ASR`
high-word overflow equivalence, and multi-limb `adc`/`sbb` chaining including
concrete 256-bit 4-limb exactness. -/

namespace MallowCert.Core.ArithFlags

/-! ## Widths & Signed/Unsigned Domains -/

/-- Supported architectural scalar integer widths. -/
inductive ArithWidth where
  | w8 | w16 | w32 | w64
  deriving DecidableEq, BEq, Repr

/-- Bit width of an `ArithWidth`. -/
def ArithWidth.bits : ArithWidth → Nat
  | .w8  => 8
  | .w16 => 16
  | .w32 => 32
  | .w64 => 64

/-- Machine word carrier for an `ArithWidth`. -/
abbrev ArithWidth.Word (w : ArithWidth) := BitVec w.bits

theorem ArithWidth.bits_pos (w : ArithWidth) : 0 < w.bits := by
  cases w <;> decide

/-- Minimum representable `n`-bit two's-complement signed integer `-(2^(n-1))`. -/
def smin (n : Nat) : Int := -(2 ^ (n - 1) : Int)

/-- Maximum representable `n`-bit two's-complement signed integer `2^(n-1) - 1`. -/
def smax (n : Nat) : Int := (2 ^ (n - 1) : Int) - 1

/-- Predicate stating `x` lies in the `n`-bit signed range `[-(2^(n-1)), 2^(n-1) - 1]`. -/
def inSignedRange (n : Nat) (x : Int) : Prop :=
  smin n ≤ x ∧ x ≤ smax n

instance (n : Nat) (x : Int) : Decidable (inSignedRange n x) := by
  unfold inSignedRange
  infer_instance

/-- Predicate stating `x` overflows the `n`-bit signed range. -/
def outOfSignedRange (n : Nat) (x : Int) : Prop :=
  x < -(2 ^ (n - 1) : Int) ∨ x ≥ (2 ^ (n - 1) : Int)

instance (n : Nat) (x : Int) : Decidable (outOfSignedRange n x) := by
  unfold outOfSignedRange
  infer_instance

/-- Minimum representable `n`-bit unsigned integer (`0`). -/
def umin : Nat := 0

/-- Maximum representable `n`-bit unsigned integer (`2^n - 1`). -/
def umax (n : Nat) : Nat := 2 ^ n - 1

/-- Predicate stating `x` lies in the `n`-bit unsigned range `[0, 2^n - 1]`. -/
def inUnsignedRange (n : Nat) (x : Nat) : Prop :=
  umin ≤ x ∧ x ≤ umax n

instance (n : Nat) (x : Nat) : Decidable (inUnsignedRange n x) := by
  unfold inUnsignedRange
  infer_instance

/-- Predicate stating `x` overflows the `n`-bit unsigned range (`x ≥ 2^n`). -/
def outOfUnsignedRange (n : Nat) (x : Nat) : Prop :=
  x ≥ 2 ^ n

instance (n : Nat) (x : Nat) : Decidable (outOfUnsignedRange n x) := by
  unfold outOfUnsignedRange
  infer_instance

theorem inSignedRange_iff (n : Nat) (x : Int) :
    inSignedRange n x ↔ -(2 ^ (n - 1) : Int) ≤ x ∧ x < (2 ^ (n - 1) : Int) := by
  unfold inSignedRange smin smax
  omega

theorem not_inSignedRange_iff (n : Nat) (x : Int) :
    ¬ inSignedRange n x ↔ outOfSignedRange n x := by
  unfold inSignedRange outOfSignedRange smin smax
  omega

theorem not_outOfSignedRange_iff (n : Nat) (x : Int) :
    ¬ outOfSignedRange n x ↔ inSignedRange n x := by
  unfold inSignedRange outOfSignedRange smin smax
  omega

theorem inUnsignedRange_iff (n : Nat) (x : Nat) :
    inUnsignedRange n x ↔ x < 2 ^ n := by
  unfold inUnsignedRange umin umax
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

theorem not_inUnsignedRange_iff (n : Nat) (x : Nat) :
    ¬ inUnsignedRange n x ↔ outOfUnsignedRange n x := by
  rw [inUnsignedRange_iff]
  unfold outOfUnsignedRange
  omega

/-! ### BitVec Arithmetic Bridge Lemmas -/

private theorem natCast_two_pow (k : Nat) : ((2 ^ k : Nat) : Int) = (2 ^ k : Int) := by
  simp

theorem two_pow_eq_two_mul_half {n : Nat} (hn : n > 0) :
    2 ^ n = 2 * 2 ^ (n - 1) := by
  have h : n = (n - 1) + 1 := by omega
  conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]

theorem two_pow_int_eq_two_mul_half {n : Nat} (hn : n > 0) :
    (2 ^ n : Int) = 2 * (2 ^ (n - 1) : Int) := by
  have h := congrArg (fun k : Nat => (k : Int)) (two_pow_eq_two_mul_half hn)
  simpa [Int.natCast_mul, natCast_two_pow] using h

theorem msb_iff_toNat {n : Nat} (x : BitVec n) :
    x.msb = true ↔ 2 ^ (n - 1) ≤ x.toNat := by
  rw [BitVec.msb_eq_decide]
  simp only [decide_eq_true_eq]

theorem msb_false_iff_toNat {n : Nat} (x : BitVec n) :
    x.msb = false ↔ x.toNat < 2 ^ (n - 1) := by
  have h := msb_iff_toNat x
  cases hm : x.msb <;> simp_all <;> omega

theorem toInt_eq_of_msb_false {n : Nat} (hn : n > 0) {x : BitVec n} (h : x.msb = false) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt := (msb_false_iff_toNat x).mp h
  have h2 := two_pow_eq_two_mul_half hn
  have hcond : 2 * x.toNat < 2 ^ n := by omega
  simp [hcond]

theorem toInt_eq_of_msb_true {n : Nat} (hn : n > 0) {x : BitVec n} (h : x.msb = true) :
    x.toInt = (x.toNat : Int) - (2 ^ n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hge := (msb_iff_toNat x).mp h
  have h2 := two_pow_eq_two_mul_half hn
  have hcond : ¬ (2 * x.toNat < 2 ^ n) := by omega
  simp [hcond]

theorem msb_iff_toInt_neg {n : Nat} (hn : n > 0) (x : BitVec n) :
    x.msb = true ↔ x.toInt < 0 := by
  have hlt : (x.toNat : Int) < (2 ^ n : Int) := by
    rw [← natCast_two_pow]
    exact Int.ofNat_lt.mpr x.isLt
  cases hm : x.msb
  · rw [toInt_eq_of_msb_false hn hm]
    simp
  · rw [toInt_eq_of_msb_true hn hm]
    simp
    omega

theorem toInt_inSignedRange {n : Nat} (hn : n > 0) (x : BitVec n) :
    inSignedRange n x.toInt := by
  rw [inSignedRange_iff]
  have h2i := two_pow_int_eq_two_mul_half hn
  have hlt : (x.toNat : Int) < (2 ^ n : Int) := by
    rw [← natCast_two_pow]
    exact Int.ofNat_lt.mpr x.isLt
  cases hm : x.msb
  · rw [toInt_eq_of_msb_false hn hm]
    have h : (x.toNat : Int) < (2 ^ (n - 1) : Int) := by
      rw [← natCast_two_pow]
      exact Int.ofNat_lt.mpr ((msb_false_iff_toNat x).mp hm)
    omega
  · rw [toInt_eq_of_msb_true hn hm]
    have h : (2 ^ (n - 1) : Int) ≤ (x.toNat : Int) := by
      rw [← natCast_two_pow]
      exact Int.ofNat_le.mpr ((msb_iff_toNat x).mp hm)
    omega

theorem toNat_inUnsignedRange {n : Nat} (x : BitVec n) :
    inUnsignedRange n x.toNat := by
  rw [inUnsignedRange_iff]
  exact x.isLt

private theorem int_bmod_two_pow_eq_self {m : Nat} (hm : m > 0) {z : Int}
    (hlo : -(2 ^ (m - 1) : Int) ≤ z) (hhi : z < (2 ^ (m - 1) : Int)) :
    z.bmod (2 ^ m) = z := by
  unfold Int.bmod
  dsimp only
  have h2i := two_pow_int_eq_two_mul_half hm
  have hcast : ((2 ^ m : Nat) : Int) = (2 ^ m : Int) := natCast_two_pow m
  rw [hcast]
  by_cases hz : 0 ≤ z
  · have hmod : z % (2 ^ m : Int) = z := Int.emod_eq_of_lt hz (by omega)
    rw [hmod]
    have hlt : z < ((2 ^ m : Int) + 1) / 2 := by omega
    simp only [hlt, ↓reduceIte]
  · have hmod : z % (2 ^ m : Int) = z + (2 ^ m : Int) := by
      rw [← Int.add_emod_right z (2 ^ m : Int)]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    have hge : ¬ (z + (2 ^ m : Int) < ((2 ^ m : Int) + 1) / 2) := by omega
    simp only [hge, ↓reduceIte]
    omega

/-! ## Signed Addition with Overflow (`addOvfS`) -/

/-- Hardware signed addition with overflow flag (`x86 ADD OF` / `ARM64 ADDS V`).
    Overflow occurs iff the operands have the same sign bit and the result has
    the opposite sign bit. -/
def addOvfS {n : Nat} (a b : BitVec n) : BitVec n × Bool :=
  let res := a + b
  (res, (a.msb == b.msb) && (res.msb != a.msb))

theorem addOvfS_fst {n : Nat} (a b : BitVec n) :
    (addOvfS a b).1 = a + b := rfl

theorem addOvfS_comm {n : Nat} (a b : BitVec n) :
    addOvfS a b = addOvfS b a := by
  unfold addOvfS
  rw [BitVec.add_comm]
  refine Prod.ext rfl ?_
  cases a.msb <;> cases b.msb <;> cases (b + a).msb <;> rfl

theorem addOvfS_iff_int {n : Nat} (hn : n > 0) (a b : BitVec n) :
    (addOvfS a b).2 = true ↔
      a.toInt + b.toInt < -(2 ^ (n - 1) : Int) ∨ a.toInt + b.toInt ≥ (2 ^ (n - 1) : Int) := by
  unfold addOvfS
  dsimp only
  have h2 := two_pow_eq_two_mul_half hn
  have h2i := two_pow_int_eq_two_mul_half hn
  have hch : ((2 ^ (n - 1) : Nat) : Int) = (2 ^ (n - 1) : Int) := natCast_two_pow (n - 1)
  have hcn : ((2 ^ n : Nat) : Int) = (2 ^ n : Int) := natCast_two_pow n
  have ha := a.isLt
  have hb := b.isLt
  have hres : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ n := BitVec.toNat_add a b
  cases hma : a.msb <;> cases hmb : b.msb
  · have ha' := (msb_false_iff_toNat a).mp hma
    have hb' := (msb_false_iff_toNat b).mp hmb
    rw [toInt_eq_of_msb_false hn hma, toInt_eq_of_msb_false hn hmb]
    have hlhs : ((false == false) && ((a + b).msb != false)) = (a + b).msb := by
      cases (a + b).msb <;> rfl
    rw [hlhs, msb_iff_toNat (a + b), hres]
    have hmod : (a.toNat + b.toNat) % 2 ^ n = a.toNat + b.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    omega
  · have ha' := (msb_false_iff_toNat a).mp hma
    have hb' := (msb_iff_toNat b).mp hmb
    rw [toInt_eq_of_msb_false hn hma, toInt_eq_of_msb_true hn hmb]
    simp
    omega
  · have ha' := (msb_iff_toNat a).mp hma
    have hb' := (msb_false_iff_toNat b).mp hmb
    rw [toInt_eq_of_msb_true hn hma, toInt_eq_of_msb_false hn hmb]
    simp
    omega
  · have ha' := (msb_iff_toNat a).mp hma
    have hb' := (msb_iff_toNat b).mp hmb
    rw [toInt_eq_of_msb_true hn hma, toInt_eq_of_msb_true hn hmb]
    have hlhs : (((true == true) && ((a + b).msb != true)) = true) ↔ (a + b).msb = false := by
      cases (a + b).msb <;> simp
    rw [hlhs, msb_false_iff_toNat (a + b), hres]
    have hmod : (a.toNat + b.toNat) % 2 ^ n = a.toNat + b.toNat - 2 ^ n := by
      have hge : 2 ^ n ≤ a.toNat + b.toNat := by omega
      have hlt : a.toNat + b.toNat - 2 ^ n < 2 ^ n := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    omega

theorem addOvfS_iff_outOfSignedRange {n : Nat} (hn : n > 0) (a b : BitVec n) :
    (addOvfS a b).2 = true ↔ outOfSignedRange n (a.toInt + b.toInt) :=
  addOvfS_iff_int hn a b

theorem addOvfS_false_iff_inSignedRange {n : Nat} (hn : n > 0) (a b : BitVec n) :
    (addOvfS a b).2 = false ↔ inSignedRange n (a.toInt + b.toInt) := by
  rw [← not_outOfSignedRange_iff, ← addOvfS_iff_outOfSignedRange hn]
  cases (addOvfS a b).2 <;> simp

theorem addOvfS_exact {n : Nat} (hn : n > 0) (a b : BitVec n)
    (h : (addOvfS a b).2 = false) :
    (addOvfS a b).1.toInt = a.toInt + b.toInt := by
  have hrange := (inSignedRange_iff n _).mp ((addOvfS_false_iff_inSignedRange hn a b).mp h)
  rw [addOvfS_fst, BitVec.toInt_add]
  exact int_bmod_two_pow_eq_self hn hrange.1 hrange.2

theorem addOvfS_zero_right {n : Nat} (a : BitVec n) :
    addOvfS a 0 = (a, false) := by
  unfold addOvfS
  simp

theorem addOvfS_zero_left {n : Nat} (a : BitVec n) :
    addOvfS 0 a = (a, false) := by
  rw [addOvfS_comm]
  exact addOvfS_zero_right a

/-- Branchless bitwise signed-add overflow equivalence (Wasm32 / flagless ISA lowering). -/
theorem addOvfS_eq_xor_and_msb {n : Nat} (a b : BitVec n) :
    (((a ^^^ (a + b)) &&& (b ^^^ (a + b))).msb) = (addOvfS a b).2 := by
  unfold addOvfS
  dsimp only
  rw [BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]
  cases a.msb <;> cases b.msb <;> cases (a + b).msb <;> rfl

/-! ## Signed Subtraction with Overflow (`subOvfS` & `negOvfS`) -/

/-- Hardware signed subtraction with overflow flag (`x86 SUB OF` / `ARM64 SUBS V`).
    Overflow occurs iff the operands have different sign bits and the result has
    a different sign bit from the minuend `a`. -/
def subOvfS {n : Nat} (a b : BitVec n) : BitVec n × Bool :=
  let res := a - b
  (res, (a.msb != b.msb) && (res.msb != a.msb))

theorem subOvfS_fst {n : Nat} (a b : BitVec n) :
    (subOvfS a b).1 = a - b := rfl

theorem subOvfS_iff_int {n : Nat} (hn : n > 0) (a b : BitVec n) :
    (subOvfS a b).2 = true ↔
      a.toInt - b.toInt < -(2 ^ (n - 1) : Int) ∨ a.toInt - b.toInt ≥ (2 ^ (n - 1) : Int) := by
  unfold subOvfS
  dsimp only
  have h2 := two_pow_eq_two_mul_half hn
  have h2i := two_pow_int_eq_two_mul_half hn
  have hch : ((2 ^ (n - 1) : Nat) : Int) = (2 ^ (n - 1) : Int) := natCast_two_pow (n - 1)
  have hcn : ((2 ^ n : Nat) : Int) = (2 ^ n : Int) := natCast_two_pow n
  have ha := a.isLt
  have hb := b.isLt
  have hres : (a - b).toNat = (2 ^ n - b.toNat + a.toNat) % 2 ^ n := BitVec.toNat_sub a b
  cases hma : a.msb <;> cases hmb : b.msb
  · have ha' := (msb_false_iff_toNat a).mp hma
    have hb' := (msb_false_iff_toNat b).mp hmb
    rw [toInt_eq_of_msb_false hn hma, toInt_eq_of_msb_false hn hmb]
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, false_iff]
    omega
  · have ha' := (msb_false_iff_toNat a).mp hma
    have hb' := (msb_iff_toNat b).mp hmb
    rw [toInt_eq_of_msb_false hn hma, toInt_eq_of_msb_true hn hmb]
    have hlhs : ((false != true) && ((a - b).msb != false)) = (a - b).msb := by
      cases (a - b).msb <;> rfl
    rw [hlhs, msb_iff_toNat (a - b), hres]
    have hmod : (2 ^ n - b.toNat + a.toNat) % 2 ^ n = 2 ^ n - b.toNat + a.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    omega
  · have ha' := (msb_iff_toNat a).mp hma
    have hb' := (msb_false_iff_toNat b).mp hmb
    rw [toInt_eq_of_msb_true hn hma, toInt_eq_of_msb_false hn hmb]
    have hlhs : (((true != false) && ((a - b).msb != true)) = true) ↔ (a - b).msb = false := by
      cases (a - b).msb <;> simp
    rw [hlhs, msb_false_iff_toNat (a - b), hres]
    have hmod : (2 ^ n - b.toNat + a.toNat) % 2 ^ n = a.toNat - b.toNat := by
      have hge : 2 ^ n ≤ 2 ^ n - b.toNat + a.toNat := by omega
      have hsub : 2 ^ n - b.toNat + a.toNat - 2 ^ n = a.toNat - b.toNat := by omega
      rw [Nat.mod_eq_sub_mod hge, hsub, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega
  · have ha' := (msb_iff_toNat a).mp hma
    have hb' := (msb_iff_toNat b).mp hmb
    rw [toInt_eq_of_msb_true hn hma, toInt_eq_of_msb_true hn hmb]
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, false_iff]
    omega

theorem subOvfS_iff_outOfSignedRange {n : Nat} (hn : n > 0) (a b : BitVec n) :
    (subOvfS a b).2 = true ↔ outOfSignedRange n (a.toInt - b.toInt) :=
  subOvfS_iff_int hn a b

theorem subOvfS_false_iff_inSignedRange {n : Nat} (hn : n > 0) (a b : BitVec n) :
    (subOvfS a b).2 = false ↔ inSignedRange n (a.toInt - b.toInt) := by
  rw [← not_outOfSignedRange_iff, ← subOvfS_iff_outOfSignedRange hn]
  cases (subOvfS a b).2 <;> simp

theorem subOvfS_exact {n : Nat} (hn : n > 0) (a b : BitVec n)
    (h : (subOvfS a b).2 = false) :
    (subOvfS a b).1.toInt = a.toInt - b.toInt := by
  have hrange := (inSignedRange_iff n _).mp ((subOvfS_false_iff_inSignedRange hn a b).mp h)
  rw [subOvfS_fst, BitVec.toInt_sub]
  exact int_bmod_two_pow_eq_self hn hrange.1 hrange.2

theorem subOvfS_self {n : Nat} (a : BitVec n) :
    subOvfS a a = (0, false) := by
  unfold subOvfS
  simp

theorem subOvfS_zero_right {n : Nat} (a : BitVec n) :
    subOvfS a 0 = (a, false) := by
  unfold subOvfS
  simp

/-- Branchless bitwise signed-sub overflow equivalence (Wasm32 / flagless ISA lowering). -/
theorem subOvfS_eq_xor_and_msb {n : Nat} (a b : BitVec n) :
    (((a ^^^ b) &&& (a ^^^ (a - b))).msb) = (subOvfS a b).2 := by
  unfold subOvfS
  dsimp only
  rw [BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]
  cases a.msb <;> cases b.msb <;> cases (a - b).msb <;> rfl

/-- Hardware signed less-than flag check (`SF != OF` on x86, `N != V` on ARM64)
    agrees with exact signed comparison `a.slt b` for every width `n > 0`. -/
theorem subOvfS_slt {n : Nat} (hn : n > 0) (a b : BitVec n) :
    ((subOvfS a b).1.msb != (subOvfS a b).2) = a.slt b := by
  unfold subOvfS
  dsimp only
  have truthTable (x y d : Bool) :
      (d != ((x != y) && (d != x))) = (if x != y then x else d) := by
    cases x <;> cases y <;> cases d <;> rfl
  rw [truthTable, BitVec.slt_eq_decide]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  have h2 := two_pow_eq_two_mul_half hn
  have h2i := two_pow_int_eq_two_mul_half hn
  have hch : ((2 ^ (n - 1) : Nat) : Int) = (2 ^ (n - 1) : Int) := natCast_two_pow (n - 1)
  have hcn : ((2 ^ n : Nat) : Int) = (2 ^ n : Int) := natCast_two_pow n
  have ha := a.isLt
  have hb := b.isLt
  have hres : (a - b).toNat = (2 ^ n - b.toNat + a.toNat) % 2 ^ n := BitVec.toNat_sub a b
  cases hma : a.msb <;> cases hmb : b.msb
  · have ha' := (msb_false_iff_toNat a).mp hma
    have hb' := (msb_false_iff_toNat b).mp hmb
    rw [toInt_eq_of_msb_false hn hma, toInt_eq_of_msb_false hn hmb]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [msb_iff_toNat (a - b), hres]
    by_cases hlt : a.toNat < b.toNat
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have h1 : 2 ^ n ≤ 2 ^ n - b.toNat + a.toNat := by omega
      have h2' : 2 ^ n - b.toNat + a.toNat - 2 ^ n = a.toNat - b.toNat := by omega
      rw [Nat.mod_eq_sub_mod h1, h2', Nat.mod_eq_of_lt (by omega)]; omega
  · have ha' := (msb_false_iff_toNat a).mp hma
    have hb' := (msb_iff_toNat b).mp hmb
    rw [toInt_eq_of_msb_false hn hma, toInt_eq_of_msb_true hn hmb]
    simp; omega
  · have ha' := (msb_iff_toNat a).mp hma
    have hb' := (msb_false_iff_toNat b).mp hmb
    rw [toInt_eq_of_msb_true hn hma, toInt_eq_of_msb_false hn hmb]
    simp; omega
  · have ha' := (msb_iff_toNat a).mp hma
    have hb' := (msb_iff_toNat b).mp hmb
    rw [toInt_eq_of_msb_true hn hma, toInt_eq_of_msb_true hn hmb]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [msb_iff_toNat (a - b), hres]
    by_cases hlt : a.toNat < b.toNat
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have h1 : 2 ^ n ≤ 2 ^ n - b.toNat + a.toNat := by omega
      have h2' : 2 ^ n - b.toNat + a.toNat - 2 ^ n = a.toNat - b.toNat := by omega
      rw [Nat.mod_eq_sub_mod h1, h2', Nat.mod_eq_of_lt (by omega)]; omega

/-- Hardware signed negation with overflow (`x86 NEG OF` / `ARM64 NEGS V`). -/
def negOvfS {n : Nat} (a : BitVec n) : BitVec n × Bool :=
  subOvfS 0 a

theorem negOvfS_fst {n : Nat} (a : BitVec n) :
    (negOvfS a).1 = -a := by
  unfold negOvfS subOvfS
  simp

theorem negOvfS_iff_intMin {n : Nat} (hn : n > 0) (a : BitVec n) :
    (negOvfS a).2 = true ↔ a = BitVec.intMin n := by
  unfold negOvfS
  rw [subOvfS_iff_int hn 0 a]
  have hzero : (0 : BitVec n).toInt = 0 := BitVec.toInt_zero
  rw [hzero]
  have hrange := (inSignedRange_iff n a.toInt).mp (toInt_inSignedRange hn a)
  have hmin : (BitVec.intMin n).toInt = -(2 ^ (n - 1) : Int) := by
    rw [BitVec.toInt_intMin]
    simp [hn]
  constructor
  · intro h
    have ha : a.toInt = -(2 ^ (n - 1) : Int) := by omega
    apply BitVec.eq_of_toInt_eq
    rw [ha, hmin]
  · intro h
    subst h
    rw [hmin]
    omega

theorem negOvfS_exact {n : Nat} (hn : n > 0) (a : BitVec n)
    (h : (negOvfS a).2 = false) :
    (negOvfS a).1.toInt = -a.toInt := by
  have he := subOvfS_exact hn 0 a h
  simpa [negOvfS, BitVec.toInt_zero] using he

/-! ## Signed Multiplication with Overflow (`mulOvfS`) -/

/-- High `n` bits of the signed `2n`-bit product (`x86 IMUL` `RDX` / `ARM64 SMULH`). -/
def mulHiS {n : Nat} (a b : BitVec n) : BitVec n :=
  (a.signExtend (2 * n) * b.signExtend (2 * n)).extractLsb' n n

/-- Hardware signed multiplication with overflow flag (`x86 IMUL OF/CF` and
    `ARM64 SMULL + cmp x_wide, w_res, sxtw` / `MUL + SMULH + CMP`). -/
def mulOvfS {n : Nat} (a b : BitVec n) : BitVec n × Bool :=
  let wide := a.signExtend (2 * n) * b.signExtend (2 * n)
  let res := a * b
  (res, res.signExtend (2 * n) != wide)

theorem mulOvfS_fst {n : Nat} (a b : BitVec n) :
    (mulOvfS a b).1 = a * b := rfl

theorem mulOvfS_comm {n : Nat} (a b : BitVec n) :
    mulOvfS a b = mulOvfS b a := by
  unfold mulOvfS
  dsimp only
  rw [BitVec.mul_comm a b, BitVec.mul_comm (a.signExtend (2 * n)) (b.signExtend (2 * n))]

private theorem toInt_signExtend_double {n : Nat} (hn : n > 0) (x : BitVec n) :
    (x.signExtend (2 * n)).toInt = x.toInt := by
  rw [BitVec.toInt_signExtend]
  have hmin : min (2 * n) n = n := Nat.min_eq_right (by omega)
  rw [hmin]
  have hrange := (inSignedRange_iff n x.toInt).mp (toInt_inSignedRange hn x)
  exact int_bmod_two_pow_eq_self hn hrange.1 hrange.2

/-- Exact signed `2n`-bit product never overflows `2n` bits for any `n > 0`. -/
theorem mulOvfS_wide_toInt {n : Nat} (hn : n > 0) (a b : BitVec n) :
    (a.signExtend (2 * n) * b.signExtend (2 * n)).toInt = a.toInt * b.toInt := by
  rw [BitVec.toInt_mul, toInt_signExtend_double hn a, toInt_signExtend_double hn b]
  have ha := (inSignedRange_iff n a.toInt).mp (toInt_inSignedRange hn a)
  have hb := (inSignedRange_iff n b.toInt).mp (toInt_inSignedRange hn b)
  have hch : ((2 ^ (n - 1) : Nat) : Int) = (2 ^ (n - 1) : Int) := natCast_two_pow (n - 1)
  have hc2 : ((2 ^ (2 * n - 1) : Nat) : Int) = (2 ^ (2 * n - 1) : Int) := natCast_two_pow (2 * n - 1)
  have hna : a.toInt.natAbs ≤ 2 ^ (n - 1) := by omega
  have hnb : b.toInt.natAbs ≤ 2 ^ (n - 1) := by omega
  have hprod : (a.toInt * b.toInt).natAbs ≤ 2 ^ (n - 1) * 2 ^ (n - 1) := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hna hnb
  have hexp : 2 ^ (2 * n - 1) = 2 * (2 ^ (n - 1) * 2 ^ (n - 1)) := by
    have he : 2 * n - 1 = (n - 1) + (n - 1) + 1 := by omega
    rw [he, Nat.pow_succ, Nat.pow_add, Nat.mul_comm]
  have hpos : 0 < 2 ^ (n - 1) * 2 ^ (n - 1) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hltAbs : (a.toInt * b.toInt).natAbs < 2 ^ (2 * n - 1) := by omega
  have hlo : -(2 ^ (2 * n - 1) : Int) ≤ a.toInt * b.toInt := by omega
  have hhi : a.toInt * b.toInt < (2 ^ (2 * n - 1) : Int) := by omega
  exact int_bmod_two_pow_eq_self (by omega) hlo hhi

/-- Truncating the signed `2n`-bit product recovers the `n`-bit product `a * b`. -/
theorem mulOvfS_wide_truncate {n : Nat} (a b : BitVec n) :
    (a.signExtend (2 * n) * b.signExtend (2 * n)).truncate n = a * b := by
  have htrunc (x : BitVec n) : (x.signExtend (2 * n)).truncate n = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hlt2 : i < 2 * n := by omega
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
    simp [hi, hlt2]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_mul]
  have hdvd : 2 ^ n ∣ 2 ^ (2 * n) := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  have ha : (a.signExtend (2 * n)).toNat % 2 ^ n = a.toNat := by
    have h := congrArg BitVec.toNat (htrunc a)
    simpa [BitVec.toNat_setWidth] using h
  have hb : (b.signExtend (2 * n)).toNat % 2 ^ n = b.toNat := by
    have h := congrArg BitVec.toNat (htrunc b)
    simpa [BitVec.toNat_setWidth] using h
  rw [Nat.mul_mod, ha, hb]

theorem mulOvfS_false_iff_inSignedRange {n : Nat} (hn : n > 0) (a b : BitVec n) :
    (mulOvfS a b).2 = false ↔ inSignedRange n (a.toInt * b.toInt) := by
  unfold mulOvfS
  dsimp only
  rw [bne_eq_false_iff_eq]
  constructor
  · intro heq
    have hti := congrArg BitVec.toInt heq
    rw [toInt_signExtend_double hn (a * b), mulOvfS_wide_toInt hn a b] at hti
    rw [← hti]
    exact toInt_inSignedRange hn (a * b)
  · intro hrange
    rw [inSignedRange_iff] at hrange
    apply BitVec.eq_of_toInt_eq
    rw [toInt_signExtend_double hn (a * b), mulOvfS_wide_toInt hn a b, BitVec.toInt_mul]
    exact int_bmod_two_pow_eq_self hn hrange.1 hrange.2

theorem mulOvfS_iff_int {n : Nat} (hn : n > 0) (a b : BitVec n) :
    (mulOvfS a b).2 = true ↔
      a.toInt * b.toInt < -(2 ^ (n - 1) : Int) ∨ a.toInt * b.toInt ≥ (2 ^ (n - 1) : Int) := by
  have hf := mulOvfS_false_iff_inSignedRange hn a b
  rw [← not_outOfSignedRange_iff] at hf
  unfold outOfSignedRange at hf
  cases h : (mulOvfS a b).2
  · rw [h] at hf
    simp only [Bool.false_eq_true, false_iff]
    exact hf.mp rfl
  · rw [h] at hf
    have hnot : ¬ ¬ (a.toInt * b.toInt < -(2 ^ (n - 1) : Int) ∨ a.toInt * b.toInt ≥ (2 ^ (n - 1) : Int)) := by
      intro hno
      have : true = false := hf.mpr hno
      cases this
    simp only [true_iff]
    omega

theorem mulOvfS_iff_outOfSignedRange {n : Nat} (hn : n > 0) (a b : BitVec n) :
    (mulOvfS a b).2 = true ↔ outOfSignedRange n (a.toInt * b.toInt) :=
  mulOvfS_iff_int hn a b

theorem mulOvfS_exact {n : Nat} (hn : n > 0) (a b : BitVec n)
    (h : (mulOvfS a b).2 = false) :
    (mulOvfS a b).1.toInt = a.toInt * b.toInt := by
  unfold mulOvfS at h ⊢
  dsimp only at h ⊢
  rw [bne_eq_false_iff_eq] at h
  have hti := congrArg BitVec.toInt h
  rw [toInt_signExtend_double hn (a * b), mulOvfS_wide_toInt hn a b] at hti
  exact hti

private theorem signExtend_double_extractHi_eq_sshiftRight {n : Nat} (hn : n > 0) (x : BitVec n) :
    (x.signExtend (2 * n)).extractLsb' n n = x.sshiftRight (n - 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlt2 : n + i < 2 * n := by omega
  have hnotlt : ¬ (n + i < n) := by omega
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight]
  have hge : ¬ (n ≤ i) := by omega
  simp only [hi, decide_true, Bool.true_and, hlt2, hnotlt, hge, decide_false, Bool.not_false,
    ↓reduceIte]
  by_cases h0 : n - 1 + i < n
  · have hi0 : i = 0 := by omega
    subst hi0
    simp [BitVec.msb_eq_getLsbD_last]
  · simp [h0]

/-- Exact equivalence to the ARM64 64-bit `MUL + SMULH + CMP (asr #63)` overflow
    check (and general `n`-bit `mulHiS a b != (a * b).sshiftRight (n - 1)`). -/
theorem mulOvfS_eq_arm64_hi {n : Nat} (hn : n > 0) (a b : BitVec n) :
    (mulOvfS a b).2 = (mulHiS a b != (a * b).sshiftRight (n - 1)) := by
  unfold mulOvfS mulHiS
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq]
  let wide := a.signExtend (2 * n) * b.signExtend (2 * n)
  let res := a * b
  have hiff : res.signExtend (2 * n) = wide ↔ wide.extractLsb' n n = res.sshiftRight (n - 1) := by
    constructor
    · intro heq
      rw [← heq]
      exact signExtend_double_extractHi_eq_sshiftRight hn res
    · intro hhi
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      by_cases hlo : j < n
      · have htr := congrArg (fun v => v.getLsbD j) (mulOvfS_wide_truncate a b)
        simp only [BitVec.getLsbD_setWidth, hlo, decide_true, Bool.true_and] at htr
        rw [BitVec.getLsbD_signExtend]
        simp only [hj, decide_true, Bool.true_and, hlo, ↓reduceIte]
        exact htr.symm
      · have hi : j - n < n := by omega
        have hjEq : n + (j - n) = j := by omega
        have hbit := congrArg (fun v => v.getLsbD (j - n)) hhi
        rw [← signExtend_double_extractHi_eq_sshiftRight hn res] at hbit
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, hjEq] at hbit
        exact hbit.symm
  exact ⟨fun hne heq => hne (hiff.mpr heq), fun hne heq => hne (hiff.mp heq)⟩

theorem mulOvfS_zero_right {n : Nat} (hn : n > 0) (a : BitVec n) :
    mulOvfS a 0 = (0, false) := by
  refine Prod.ext (by simp [mulOvfS]) ?_
  rw [mulOvfS_false_iff_inSignedRange hn, inSignedRange_iff]
  have hzero : (0 : BitVec n).toInt = 0 := BitVec.toInt_zero
  rw [hzero, Int.mul_zero]
  have hpos : (0 : Int) < (2 ^ (n - 1) : Int) := by
    rw [← natCast_two_pow]
    exact Int.natCast_pos.mpr (Nat.two_pow_pos (n - 1))
  omega

theorem mulOvfS_one_right {n : Nat} (hn : 1 < n) (a : BitVec n) :
    mulOvfS a 1 = (a, false) := by
  refine Prod.ext (by simp [mulOvfS]) ?_
  have hpos : n > 0 := by omega
  rw [mulOvfS_false_iff_inSignedRange hpos]
  have h1nat : (1 : BitVec n).toNat = 1 := BitVec.toNat_one hpos
  have hone : (1 : BitVec n).toInt = 1 := by
    have hmsb : (1 : BitVec n).msb = false := by
      rw [msb_false_iff_toNat, h1nat]
      have h1 : 1 ≤ n - 1 := by omega
      have hpow : 2 ≤ 2 ^ (n - 1) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) h1
      omega
    rw [toInt_eq_of_msb_false hpos hmsb, h1nat]
    rfl
  rw [hone, Int.mul_one]
  exact toInt_inSignedRange hpos a

theorem mulOvfS_intMin_negOne {n : Nat} (hn : n > 0) :
    (mulOvfS (BitVec.intMin n) (BitVec.allOnes n)).2 = true := by
  rw [mulOvfS_iff_int hn]
  have hmin : (BitVec.intMin n).toInt = -(2 ^ (n - 1) : Int) := by
    rw [BitVec.toInt_intMin]
    simp [hn]
  have hall : (BitVec.allOnes n).toInt = -1 := by
    have hmsb : (BitVec.allOnes n).msb = true := by
      rw [msb_iff_toNat, BitVec.toNat_allOnes]
      have h2 := two_pow_eq_two_mul_half hn
      have hpos := Nat.two_pow_pos (n - 1)
      omega
    rw [toInt_eq_of_msb_true hn hmsb, BitVec.toNat_allOnes]
    have hcn : ((2 ^ n : Nat) : Int) = (2 ^ n : Int) := natCast_two_pow n
    have hpos := Nat.two_pow_pos n
    omega
  rw [hmin, hall]
  right
  omega

/-! ## Unsigned Addition with Carry (`addCarryU`) & Multi-Limb Chaining -/

/-- Hardware unsigned addition with carry-in and carry-out
    (`x86 ADC CF` / `ARM64 ADCS C`). -/
def addCarryU {n : Nat} (a b : BitVec n) (cin : Bool) : BitVec n × Bool :=
  let wide := a.zeroExtend (n + 1) + b.zeroExtend (n + 1) + (if cin then 1 else 0)
  (wide.truncate n, wide.msb)

/-- Hardware unsigned addition with overflow/carry-out (`x86 ADD CF` / `ARM64 ADDS C`). -/
def addOvfU {n : Nat} (a b : BitVec n) : BitVec n × Bool :=
  addCarryU a b false

private theorem addCarryU_wide_toNat {n : Nat} (a b : BitVec n) (cin : Bool) :
    (a.zeroExtend (n + 1) + b.zeroExtend (n + 1) + (if cin then (1 : BitVec (n + 1)) else 0)).toNat =
      a.toNat + b.toNat + (if cin then 1 else 0) := by
  have ha := a.isLt
  have hb := b.isLt
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have haz : (a.zeroExtend (n + 1)).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have hbz : (b.zeroExtend (n + 1)).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have h1 : (1 : BitVec (n + 1)).toNat = 1 := BitVec.toNat_one (Nat.succ_pos n)
  cases cin
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [BitVec.toNat_add, BitVec.toNat_add, haz, hbz]
    have h0 : (0 : BitVec (n + 1)).toNat = 0 := BitVec.toNat_zero
    rw [h0, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [↓reduceIte]
    rw [BitVec.toNat_add, BitVec.toNat_add, haz, hbz, h1]
    have hlt1 : a.toNat + b.toNat < 2 ^ (n + 1) := by omega
    rw [Nat.mod_eq_of_lt hlt1]
    exact Nat.mod_eq_of_lt (by omega)

theorem addCarryU_fst {n : Nat} (a b : BitVec n) (cin : Bool) :
    (addCarryU a b cin).1 = a + b + (if cin then 1 else 0) := by
  unfold addCarryU
  dsimp only
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, addCarryU_wide_toNat]
  cases cin
  · simp [BitVec.toNat_add]
  · simp only [↓reduceIte, BitVec.toNat_add]
    have h1 : (1 : BitVec n).toNat = 1 % 2 ^ n := by
      change (BitVec.ofNat n 1).toNat = 1 % 2 ^ n
      exact BitVec.toNat_ofNat 1 n
    rw [h1, Nat.mod_add_mod, Nat.add_mod_mod]

theorem addCarryU_cout_iff {n : Nat} (a b : BitVec n) (cin : Bool) :
    (addCarryU a b cin).2 = true ↔ a.toNat + b.toNat + (if cin then 1 else 0) ≥ 2 ^ n := by
  unfold addCarryU
  dsimp only
  rw [msb_iff_toNat]
  have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [hsub, addCarryU_wide_toNat]

theorem addCarryU_exact {n : Nat} (a b : BitVec n) (cin : Bool) :
    (addCarryU a b cin).1.toNat + (if (addCarryU a b cin).2 then 2 ^ n else 0) =
      a.toNat + b.toNat + (if cin then 1 else 0) := by
  have ha := a.isLt
  have hb := b.isLt
  have hwide := addCarryU_wide_toNat a b cin
  have hcout := addCarryU_cout_iff a b cin
  have hfst : (addCarryU a b cin).1.toNat = (a.toNat + b.toNat + (if cin then 1 else 0)) % 2 ^ n := by
    unfold addCarryU
    dsimp only
    rw [BitVec.toNat_setWidth, hwide]
  rw [hfst]
  by_cases hge : a.toNat + b.toNat + (if cin then 1 else 0) ≥ 2 ^ n
  · have hc : (addCarryU a b cin).2 = true := hcout.mpr hge
    rw [hc]
    simp only [↓reduceIte]
    have hltSub : a.toNat + b.toNat + (if cin then 1 else 0) - 2 ^ n < 2 ^ n := by
      cases cin <;> simp <;> omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hltSub]
    omega
  · have hc : (addCarryU a b cin).2 = false := by
      cases h2 : (addCarryU a b cin).2
      · rfl
      · exact False.elim (hge (hcout.mp h2))
    rw [hc]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)

theorem addCarryU_comm {n : Nat} (a b : BitVec n) (cin : Bool) :
    addCarryU a b cin = addCarryU b a cin := by
  unfold addCarryU
  rw [BitVec.add_comm (a.zeroExtend (n + 1)) (b.zeroExtend (n + 1))]

theorem addOvfU_fst {n : Nat} (a b : BitVec n) :
    (addOvfU a b).1 = a + b := by
  unfold addOvfU
  simpa using addCarryU_fst a b false

theorem addOvfU_iff_nat {n : Nat} (a b : BitVec n) :
    (addOvfU a b).2 = true ↔ a.toNat + b.toNat ≥ 2 ^ n := by
  unfold addOvfU
  simpa using addCarryU_cout_iff a b false

theorem addOvfU_exact {n : Nat} (a b : BitVec n) (h : (addOvfU a b).2 = false) :
    (addOvfU a b).1.toNat = a.toNat + b.toNat := by
  have he := addCarryU_exact a b false
  unfold addOvfU at h ⊢
  simp [h] at he
  exact he

/-- Equivalence with the wrap-around carry test `a + b < a` (`x86 aluFlags .add`). -/
theorem addOvfU_cf_eq_lt {n : Nat} (a b : BitVec n) :
    (addOvfU a b).2 = decide (a + b < a) := by
  apply Bool.eq_iff_iff.mpr
  rw [addOvfU_iff_nat, decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_add]
  have ha := a.isLt
  have hb := b.isLt
  by_cases hge : a.toNat + b.toNat ≥ 2 ^ n
  · have hmod : (a.toNat + b.toNat) % 2 ^ n = a.toNat + b.toNat - 2 ^ n := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Flagless Wasm32 `adc` lowering equivalence: two unsigned adds plus wrap-around compares. -/
theorem addCarryU_wasm_eq {n : Nat} (hn : n > 0) (a b : BitVec n) (cin : Bool) :
    let s1 := a + b
    let c1 := decide (s1 < a)
    let s2 := s1 + (if cin then 1 else 0)
    let c2 := decide (s2 < s1)
    addCarryU a b cin = (s2, c1 || c2) := by
  dsimp only
  refine Prod.ext (addCarryU_fst a b cin) ?_
  apply Bool.eq_iff_iff.mpr
  rw [addCarryU_cout_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      BitVec.lt_def, BitVec.lt_def]
  have ha := a.isLt
  have hb := b.isLt
  cases cin
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hadd0 : a + b + 0 = a + b := by simp
    rw [hadd0, BitVec.toNat_add]
    by_cases hge : a.toNat + b.toNat ≥ 2 ^ n
    · have hmod : (a.toNat + b.toNat) % 2 ^ n = a.toNat + b.toNat - 2 ^ n := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [↓reduceIte]
    have h1 : (1 : BitVec n).toNat = 1 := BitVec.toNat_one hn
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, h1]
    by_cases hge : a.toNat + b.toNat ≥ 2 ^ n
    · have hmod : (a.toNat + b.toNat) % 2 ^ n = a.toNat + b.toNat - 2 ^ n := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
    · have hmod1 : (a.toNat + b.toNat) % 2 ^ n = a.toNat + b.toNat := Nat.mod_eq_of_lt (by omega)
      rw [hmod1]
      by_cases hmax : a.toNat + b.toNat + 1 = 2 ^ n
      · rw [hmax, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Little-endian unsigned value of a list of `n`-bit limbs. -/
def limbsToNat {n : Nat} : List (BitVec n) → Nat
  | []      => 0
  | x :: xs => x.toNat + 2 ^ n * limbsToNat xs

/-- Multi-limb `adc` / `adcs` carry chain over little-endian `n`-bit limbs. -/
def addCarryLimbs {n : Nat} : List (BitVec n) → List (BitVec n) → Bool → List (BitVec n) × Bool
  | a :: as, b :: bs, cin =>
    let (r, c1) := addCarryU a b cin
    let (rs, cout) := addCarryLimbs as bs c1
    (r :: rs, cout)
  | _, _, cin => ([], cin)

theorem addCarryLimbs_length {n : Nat} :
    ∀ (as bs : List (BitVec n)) (cin : Bool),
      as.length = bs.length → (addCarryLimbs as bs cin).1.length = as.length
  | [], [], _, _ => rfl
  | _ :: as, _ :: bs, cin, h => by
    simp only [addCarryLimbs, List.length_cons] at h ⊢
    exact congrArg Nat.succ (addCarryLimbs_length as bs _ (Nat.succ.inj h))

/-- Generic `k`-limb `adc` exactness: chaining `addCarryU` across `k` limbs of
    width `n` computes exact `(k * n)`-bit unsigned addition with carry-out. -/
theorem addCarryLimbs_exact {n : Nat} :
    ∀ (as bs : List (BitVec n)) (cin : Bool),
      as.length = bs.length →
      limbsToNat (addCarryLimbs as bs cin).1 +
        (if (addCarryLimbs as bs cin).2 then 2 ^ (as.length * n) else 0) =
      limbsToNat as + limbsToNat bs + (if cin then 1 else 0)
  | [], [], cin, _ => by
    cases cin <;> simp [addCarryLimbs, limbsToNat]
  | a :: as, b :: bs, cin, h => by
    have hlen : as.length = bs.length := Nat.succ.inj (by simpa using h)
    have hstep := addCarryU_exact a b cin
    have ih := addCarryLimbs_exact as bs (addCarryU a b cin).2 hlen
    simp only [addCarryLimbs, limbsToNat, List.length_cons]
    have hpow : 2 ^ ((as.length + 1) * n) = 2 ^ n * 2 ^ (as.length * n) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    have hmul := congrArg (fun x => 2 ^ n * x) ih
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hmul
    by_cases hc1 : (addCarryU a b cin).2 = true
    · simp only [hc1, ↓reduceIte, Nat.mul_one] at hstep hmul ⊢
      by_cases hc2 : (addCarryLimbs as bs true).2 = true
      · simp only [hc2, ↓reduceIte] at hmul ⊢
        omega
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_zero] at hmul ⊢
        omega
    · have hc1' : (addCarryU a b cin).2 = false := by
        cases h : (addCarryU a b cin).2
        · rfl
        · exact False.elim (hc1 h)
      simp only [hc1', Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_zero] at hstep hmul ⊢
      by_cases hc2 : (addCarryLimbs as bs false).2 = true
      · simp only [hc2, ↓reduceIte] at hmul ⊢
        omega
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_zero] at hmul ⊢
        omega

/-- Two-limb `adc` chaining exactness theorem. -/
theorem addCarryU_chain {n : Nat} (a0 a1 b0 b1 : BitVec n) (cin : Bool) :
    let (r0, c1) := addCarryU a0 b0 cin
    let (r1, c2) := addCarryU a1 b1 c1
    r0.toNat + r1.toNat * 2 ^ n + (if c2 then 2 ^ (2 * n) else 0) =
      (a0.toNat + a1.toNat * 2 ^ n) + (b0.toNat + b1.toNat * 2 ^ n) + (if cin then 1 else 0) := by
  have h := addCarryLimbs_exact [a0, a1] [b0, b1] cin rfl
  simp only [addCarryLimbs, limbsToNat, List.length_cons, List.length_nil,
    Nat.mul_zero, Nat.add_zero] at h
  have hm : ∀ x : Nat, 2 ^ n * x = x * 2 ^ n := fun x => Nat.mul_comm _ _
  simpa [hm, Nat.add_assoc] using h

/-- Value of a little-endian 4-limb 256-bit unsigned integer. -/
def u256OfLimbs (x0 x1 x2 x3 : BitVec 64) : Nat :=
  x0.toNat + x1.toNat * 2 ^ 64 + x2.toNat * 2 ^ 128 + x3.toNat * 2 ^ 192

/-- Concrete 256-bit 4-limb `adc`/`adcs` chain over 64-bit machine words. -/
def addCarry256 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (cin : Bool) :
    (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) × Bool :=
  let (r0, c1) := addCarryU a0 b0 cin
  let (r1, c2) := addCarryU a1 b1 c1
  let (r2, c3) := addCarryU a2 b2 c2
  let (r3, c4) := addCarryU a3 b3 c3
  ((r0, r1, r2, r3), c4)

private theorem limbsToNat_four (x0 x1 x2 x3 : BitVec 64) :
    limbsToNat [x0, x1, x2, x3] = u256OfLimbs x0 x1 x2 x3 := by
  simp only [limbsToNat, u256OfLimbs]
  have h128 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
  have h192 : 2 ^ 128 * 2 ^ 64 = 2 ^ 192 := by rw [← Nat.pow_add]
  rw [Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, h128, h192,
      Nat.mul_comm (2 ^ 64) x1.toNat, Nat.mul_comm (2 ^ 128) x2.toNat,
      Nat.mul_comm (2 ^ 192) x3.toNat, ← Nat.add_assoc, ← Nat.add_assoc]

/-- Concrete 256-bit 4-limb `adc` exactness theorem. -/
theorem addCarryU_256_exact (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (cin : Bool) :
    let ((r0, r1, r2, r3), cout) := addCarry256 a0 a1 a2 a3 b0 b1 b2 b3 cin
    u256OfLimbs r0 r1 r2 r3 + (if cout then 2 ^ 256 else 0) =
      u256OfLimbs a0 a1 a2 a3 + u256OfLimbs b0 b1 b2 b3 + (if cin then 1 else 0) := by
  have h := addCarryLimbs_exact [a0, a1, a2, a3] [b0, b1, b2, b3] cin rfl
  have hexp : ([a0, a1, a2, a3] : List (BitVec 64)).length * 64 = 256 := by
    simp only [List.length_cons, List.length_nil]
  rw [hexp] at h
  dsimp only [addCarry256, addCarryLimbs] at h ⊢
  rw [limbsToNat_four, limbsToNat_four, limbsToNat_four] at h
  exact h

/-! ## Unsigned Subtraction with Borrow (`subBorrowU`), ARM64 Polarity & Chaining -/

/-- Hardware unsigned subtraction with borrow-in and borrow-out (`x86 SBB CF`).
    `bin = true` subtracts an incoming borrow of `1`; `bout = true` signals an
    outgoing borrow (`a < b + bin`). -/
def subBorrowU {n : Nat} (a b : BitVec n) (bin : Bool) : BitVec n × Bool :=
  (a - b - (if bin then 1 else 0), decide (a.toNat < b.toNat + (if bin then 1 else 0)))

/-- Hardware unsigned subtraction with underflow/borrow (`x86 SUB CF`). -/
def subOvfU {n : Nat} (a b : BitVec n) : BitVec n × Bool :=
  subBorrowU a b false

/-- ARM64 `AddWithCarry(a, b, cin)` returning `(res, C, V)`. -/
def arm64AddWithCarry {n : Nat} (a b : BitVec n) (cin : Bool) : BitVec n × Bool × Bool :=
  let (res, c) := addCarryU a b cin
  let v := (a.msb == b.msb) && (res.msb != a.msb)
  (res, c, v)

/-- ARM64 `SBCS a, b` given ARM64 carry flag `cIn` (where `C = !borrow`). -/
def arm64SubCarryU {n : Nat} (a b : BitVec n) (cIn : Bool) : BitVec n × Bool :=
  addCarryU a (~~~b) cIn

theorem subBorrowU_fst {n : Nat} (a b : BitVec n) (bin : Bool) :
    (subBorrowU a b bin).1 = a - b - (if bin then 1 else 0) := rfl

theorem subBorrowU_bout_iff {n : Nat} (a b : BitVec n) (bin : Bool) :
    (subBorrowU a b bin).2 = true ↔ a.toNat < b.toNat + (if bin then 1 else 0) := by
  unfold subBorrowU
  simp

theorem subBorrowU_exact {n : Nat} (a b : BitVec n) (bin : Bool) :
    ((subBorrowU a b bin).1.toNat : Int) - (if (subBorrowU a b bin).2 then (2 ^ n : Int) else 0) =
      (a.toNat : Int) - (b.toNat : Int) - (if bin then 1 else 0) := by
  unfold subBorrowU
  dsimp only
  have ha := a.isLt
  have hb := b.isLt
  have hpos := Nat.two_pow_pos n
  have hcn : ((2 ^ n : Nat) : Int) = (2 ^ n : Int) := natCast_two_pow n
  cases bin
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Int.sub_zero]
    have hsub0 : a - b - 0 = a - b := by simp
    rw [hsub0, BitVec.toNat_sub]
    by_cases hlt : a.toNat < b.toNat
    · simp only [hlt, decide_true, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Int.sub_zero]
      have h1 : 2 ^ n ≤ 2 ^ n - b.toNat + a.toNat := by omega
      have h2 : 2 ^ n - b.toNat + a.toNat - 2 ^ n = a.toNat - b.toNat := by omega
      rw [Nat.mod_eq_sub_mod h1, h2, Nat.mod_eq_of_lt (by omega)]
      omega
  · simp only [↓reduceIte]
    by_cases hn0 : n = 0
    · subst hn0
      have ha0 : a.toNat = 0 := by omega
      have hb0 : b.toNat = 0 := by omega
      simp [ha0, hb0]
    · have h1nat : (1 : BitVec n).toNat = 1 := BitVec.toNat_one (by omega)
      have hres : (a - b - 1).toNat = (2 ^ n - 1 + (2 ^ n - b.toNat + a.toNat)) % 2 ^ n := by
        rw [BitVec.toNat_sub, BitVec.toNat_sub, h1nat, Nat.add_mod_mod]
      rw [hres]
      by_cases hlt : a.toNat < b.toNat + 1
      · simp only [hlt, decide_true, ↓reduceIte]
        by_cases hzero : a.toNat = 0 ∧ b.toNat = 2 ^ n - 1
        · rcases hzero with ⟨ha0, hbmax⟩
          rw [ha0, hbmax]
          have hsum : 2 ^ n - 1 + (2 ^ n - (2 ^ n - 1) + 0) = 2 ^ n := by omega
          rw [hsum, Nat.mod_self]
          omega
        · have h1 : 2 ^ n ≤ 2 ^ n - 1 + (2 ^ n - b.toNat + a.toNat) := by omega
          have h2 : 2 ^ n - 1 + (2 ^ n - b.toNat + a.toNat) - 2 ^ n =
              2 ^ n + a.toNat - b.toNat - 1 := by omega
          rw [Nat.mod_eq_sub_mod h1, h2, Nat.mod_eq_of_lt (by omega)]
          omega
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Int.sub_zero]
        have h1 : 2 ^ n ≤ 2 ^ n - 1 + (2 ^ n - b.toNat + a.toNat) := by omega
        have h2 : 2 ^ n - 1 + (2 ^ n - b.toNat + a.toNat) - 2 ^ n =
            2 ^ n + a.toNat - b.toNat - 1 := by omega
        have h3 : 2 ^ n ≤ 2 ^ n + a.toNat - b.toNat - 1 := by omega
        have h4 : 2 ^ n + a.toNat - b.toNat - 1 - 2 ^ n = a.toNat - b.toNat - 1 := by omega
        rw [Nat.mod_eq_sub_mod h1, h2, Nat.mod_eq_sub_mod h3, h4, Nat.mod_eq_of_lt (by omega)]
        omega

theorem subOvfU_fst {n : Nat} (a b : BitVec n) :
    (subOvfU a b).1 = a - b := by
  unfold subOvfU subBorrowU
  simp

theorem subOvfU_iff_nat {n : Nat} (a b : BitVec n) :
    (subOvfU a b).2 = true ↔ a.toNat < b.toNat := by
  unfold subOvfU
  simpa using subBorrowU_bout_iff a b false

theorem subOvfU_exact {n : Nat} (a b : BitVec n) (h : (subOvfU a b).2 = false) :
    (subOvfU a b).1.toNat = a.toNat - b.toNat := by
  have he := subBorrowU_exact a b false
  have hge : b.toNat ≤ a.toNat := by
    have hiff := subOvfU_iff_nat a b
    rw [h] at hiff
    have : ¬ (a.toNat < b.toNat) := by simpa using hiff
    omega
  unfold subOvfU at h ⊢
  simp [h] at he
  omega

/-- Exact bijection between x86 `SBB` borrow polarity (`CF = borrow`) and
    ARM64 `SBCS` carry polarity (`C = !borrow`, computed via `AddWithCarry(a, ~~~b, !bin)`). -/
theorem subBorrowU_arm64_polarity {n : Nat} (a b : BitVec n) (bin : Bool) :
    arm64SubCarryU a b (!bin) = ((subBorrowU a b bin).1, !(subBorrowU a b bin).2) := by
  unfold arm64SubCarryU
  have hadd := addCarryU_exact a (~~~b) (!bin)
  have hsub := subBorrowU_exact a b bin
  have hnot : (~~~b).toNat = 2 ^ n - 1 - b.toNat := BitVec.toNat_not
  have ha := a.isLt
  have hb := b.isLt
  have hpos := Nat.two_pow_pos n
  have hcn : ((2 ^ n : Nat) : Int) = (2 ^ n : Int) := natCast_two_pow n
  have hcout : (addCarryU a (~~~b) (!bin)).2 = !(subBorrowU a b bin).2 := by
    apply Bool.eq_iff_iff.mpr
    rw [addCarryU_cout_iff, hnot]
    have hbout := subBorrowU_bout_iff a b bin
    cases hb' : (subBorrowU a b bin).2 <;> cases bin <;> simp_all <;> omega
  refine Prod.ext ?_ hcout
  apply BitVec.eq_of_toNat_eq
  dsimp only
  rw [hnot, hcout] at hadd
  cases hb' : (subBorrowU a b bin).2 <;> cases bin <;>
    simp only [hb', Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero, Int.sub_zero] at hadd hsub ⊢ <;> omega

theorem arm64SubCarryU_eq_subBorrowU {n : Nat} (a b : BitVec n) (cIn : Bool) :
    arm64SubCarryU a b cIn = ((subBorrowU a b (!cIn)).1, !(subBorrowU a b (!cIn)).2) := by
  simpa using subBorrowU_arm64_polarity a b (!cIn)

theorem subOvfU_arm64_subs {n : Nat} (a b : BitVec n) :
    arm64SubCarryU a b true = ((subOvfU a b).1, !(subOvfU a b).2) :=
  subBorrowU_arm64_polarity a b false

/-- Flagless Wasm32 `sbb` lowering equivalence: two unsigned subtractions plus borrow compares. -/
theorem subBorrowU_wasm_eq {n : Nat} (hn : n > 0) (a b : BitVec n) (bin : Bool) :
    let d1 := a - b
    let b1 := decide (a < b)
    let d2 := d1 - (if bin then 1 else 0)
    let b2 := decide (d1 < (if bin then 1 else 0))
    subBorrowU a b bin = (d2, b1 || b2) := by
  dsimp only
  refine Prod.ext (subBorrowU_fst a b bin) ?_
  apply Bool.eq_iff_iff.mpr
  rw [subBorrowU_bout_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      BitVec.lt_def, BitVec.lt_def]
  have ha := a.isLt
  have hb := b.isLt
  cases bin
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have h0 : (0 : BitVec n).toNat = 0 := BitVec.toNat_zero
    rw [h0]
    omega
  · simp only [↓reduceIte]
    have h1 : (1 : BitVec n).toNat = 1 := BitVec.toNat_one hn
    rw [h1, BitVec.toNat_sub]
    by_cases hlt : a.toNat < b.toNat
    · omega
    · have hge : 2 ^ n ≤ 2 ^ n - b.toNat + a.toNat := by omega
      have hsub : 2 ^ n - b.toNat + a.toNat - 2 ^ n = a.toNat - b.toNat := by omega
      rw [Nat.mod_eq_sub_mod hge, hsub, Nat.mod_eq_of_lt (by omega)]
      omega

theorem addOvfS_eq_arm64_v {n : Nat} (a b : BitVec n) :
    (arm64AddWithCarry a b false).2.2 = (addOvfS a b).2 := by
  unfold arm64AddWithCarry addOvfS
  dsimp only
  have hf : (addCarryU a b false).1 = a + b := by simpa using addCarryU_fst a b false
  rw [hf]

theorem subOvfS_eq_arm64_v {n : Nat} (hn : n > 0) (a b : BitVec n) :
    (arm64AddWithCarry a (~~~b) true).2.2 = (subOvfS a b).2 := by
  unfold arm64AddWithCarry subOvfS
  dsimp only
  have hpol := congrArg Prod.fst (subOvfU_arm64_subs a b)
  unfold arm64SubCarryU at hpol
  rw [subOvfU_fst] at hpol
  rw [hpol]
  have hnotMsb : (~~~b).msb = !b.msb := by
    rw [BitVec.msb_not]
    simp [hn]
  rw [hnotMsb]
  cases a.msb <;> cases b.msb <;> cases (a - b).msb <;> rfl

/-- Multi-limb `sbb` borrow chain over little-endian `n`-bit limbs (`CF = borrow`). -/
def subBorrowLimbs {n : Nat} : List (BitVec n) → List (BitVec n) → Bool → List (BitVec n) × Bool
  | a :: as, b :: bs, bin =>
    let (r, br1) := subBorrowU a b bin
    let (rs, bout) := subBorrowLimbs as bs br1
    (r :: rs, bout)
  | _, _, bin => ([], bin)

/-- Multi-limb ARM64 `sbcs` carry chain over little-endian `n`-bit limbs (`C = !borrow`). -/
def arm64SubCarryLimbs {n : Nat} : List (BitVec n) → List (BitVec n) → Bool → List (BitVec n) × Bool
  | a :: as, b :: bs, cIn =>
    let (r, c1) := arm64SubCarryU a b cIn
    let (rs, cOut) := arm64SubCarryLimbs as bs c1
    (r :: rs, cOut)
  | _, _, cIn => ([], cIn)

theorem subBorrowLimbs_length {n : Nat} :
    ∀ (as bs : List (BitVec n)) (bin : Bool),
      as.length = bs.length → (subBorrowLimbs as bs bin).1.length = as.length
  | [], [], _, _ => rfl
  | _ :: as, _ :: bs, bin, h => by
    simp only [subBorrowLimbs, List.length_cons] at h ⊢
    exact congrArg Nat.succ (subBorrowLimbs_length as bs _ (Nat.succ.inj h))

/-- Generic `k`-limb `sbb` exactness: chaining `subBorrowU` across `k` limbs of
    width `n` computes exact `(k * n)`-bit unsigned subtraction with borrow-out. -/
theorem subBorrowLimbs_exact {n : Nat} :
    ∀ (as bs : List (BitVec n)) (bin : Bool),
      as.length = bs.length →
      (limbsToNat (subBorrowLimbs as bs bin).1 : Int) -
        (if (subBorrowLimbs as bs bin).2 then (2 ^ (as.length * n) : Int) else 0) =
      (limbsToNat as : Int) - (limbsToNat bs : Int) - (if bin then 1 else 0)
  | [], [], bin, _ => by
    cases bin <;> simp [subBorrowLimbs, limbsToNat]
  | a :: as, b :: bs, bin, h => by
    have hlen : as.length = bs.length := Nat.succ.inj (by simpa using h)
    have hstep := subBorrowU_exact a b bin
    have ih := subBorrowLimbs_exact as bs (subBorrowU a b bin).2 hlen
    simp only [subBorrowLimbs, limbsToNat, List.length_cons, Int.natCast_add, Int.natCast_mul,
      natCast_two_pow] at ih ⊢
    have hpow : (2 ^ ((as.length + 1) * n) : Int) = (2 ^ n : Int) * (2 ^ (as.length * n) : Int) := by
      have hn : 2 ^ ((as.length + 1) * n) = 2 ^ n * 2 ^ (as.length * n) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
      have hcast := congrArg (fun k : Nat => (k : Int)) hn
      simpa [Int.natCast_mul, natCast_two_pow] using hcast
    rw [hpow]
    have hmul := congrArg (fun x : Int => (2 ^ n : Int) * x) ih
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub] at hmul
    by_cases hb1 : (subBorrowU a b bin).2 = true
    · simp only [hb1, ↓reduceIte, Int.mul_one] at hstep hmul ⊢
      by_cases hb2 : (subBorrowLimbs as bs true).2 = true
      · simp only [hb2, ↓reduceIte] at hmul ⊢
        omega
      · simp only [hb2, Bool.false_eq_true, ↓reduceIte, Int.sub_zero, Int.mul_zero] at hmul ⊢
        omega
    · have hb1' : (subBorrowU a b bin).2 = false := by
        cases h : (subBorrowU a b bin).2
        · rfl
        · exact False.elim (hb1 h)
      simp only [hb1', Bool.false_eq_true, ↓reduceIte, Int.sub_zero, Int.mul_zero] at hstep hmul ⊢
      by_cases hb2 : (subBorrowLimbs as bs false).2 = true
      · simp only [hb2, ↓reduceIte] at hmul ⊢
        omega
      · simp only [hb2, Bool.false_eq_true, ↓reduceIte, Int.sub_zero, Int.mul_zero] at hmul ⊢
        omega

/-- Multi-limb ARM64 `SBCS` carry chain equals x86 `SBB` borrow chain with
    inverted carry/borrow polarity at every step. -/
theorem arm64SubCarryLimbs_polarity {n : Nat} :
    ∀ (as bs : List (BitVec n)) (bin : Bool),
      as.length = bs.length →
      arm64SubCarryLimbs as bs (!bin) =
        ((subBorrowLimbs as bs bin).1, !(subBorrowLimbs as bs bin).2)
  | [], [], _, _ => rfl
  | a :: as, b :: bs, bin, h => by
    have hlen : as.length = bs.length := Nat.succ.inj (by simpa using h)
    simp only [arm64SubCarryLimbs, subBorrowLimbs]
    rw [subBorrowU_arm64_polarity a b bin]
    have ih := arm64SubCarryLimbs_polarity as bs (subBorrowU a b bin).2 hlen
    rw [ih]

/-- Two-limb `sbb` chaining exactness theorem. -/
theorem subBorrowU_chain {n : Nat} (a0 a1 b0 b1 : BitVec n) (bin : Bool) :
    let (r0, br1) := subBorrowU a0 b0 bin
    let (r1, br2) := subBorrowU a1 b1 br1
    (r0.toNat + r1.toNat * 2 ^ n : Int) - (if br2 then (2 ^ (2 * n) : Int) else 0) =
      (a0.toNat + a1.toNat * 2 ^ n : Int) - (b0.toNat + b1.toNat * 2 ^ n : Int) -
      (if bin then 1 else 0) := by
  have h := subBorrowLimbs_exact [a0, a1] [b0, b1] bin rfl
  simp only [subBorrowLimbs, limbsToNat, List.length_cons, List.length_nil,
    Nat.mul_zero, Nat.add_zero, Int.natCast_add, Int.natCast_mul, natCast_two_pow] at h
  have hm : ∀ x : Int, (2 ^ n : Int) * x = x * (2 ^ n : Int) := fun x => Int.mul_comm _ _
  simpa [hm] using h

/-- Concrete 256-bit 4-limb `sbb` chain over 64-bit machine words. -/
def subBorrow256 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (bin : Bool) :
    (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) × Bool :=
  let (r0, br1) := subBorrowU a0 b0 bin
  let (r1, br2) := subBorrowU a1 b1 br1
  let (r2, br3) := subBorrowU a2 b2 br2
  let (r3, br4) := subBorrowU a3 b3 br3
  ((r0, r1, r2, r3), br4)

/-- Concrete 256-bit 4-limb `sbb` exactness theorem. -/
theorem subBorrowU_256_exact (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (bin : Bool) :
    let ((r0, r1, r2, r3), bout) := subBorrow256 a0 a1 a2 a3 b0 b1 b2 b3 bin
    (u256OfLimbs r0 r1 r2 r3 : Int) - (if bout then (2 ^ 256 : Int) else 0) =
      (u256OfLimbs a0 a1 a2 a3 : Int) - (u256OfLimbs b0 b1 b2 b3 : Int) -
      (if bin then 1 else 0) := by
  have h := subBorrowLimbs_exact [a0, a1, a2, a3] [b0, b1, b2, b3] bin rfl
  have hexp : ([a0, a1, a2, a3] : List (BitVec 64)).length * 64 = 256 := by
    simp only [List.length_cons, List.length_nil]
  rw [hexp] at h
  dsimp only [subBorrow256, subBorrowLimbs] at h ⊢
  rw [limbsToNat_four, limbsToNat_four, limbsToNat_four] at h
  exact h

/-! ## Unsigned Multiplication with Overflow (`mulOvfU`) -/

/-- High `n` bits of the unsigned `2n`-bit product (`x86 MUL` `RDX` / `ARM64 UMULH`). -/
def mulHiU {n : Nat} (a b : BitVec n) : BitVec n :=
  (a.zeroExtend (2 * n) * b.zeroExtend (2 * n)).extractLsb' n n

/-- Hardware unsigned multiplication with overflow flag (`x86 MUL OF/CF` and
    `ARM64 UMULH != 0` / `UMULL >> 32 != 0`). -/
def mulOvfU {n : Nat} (a b : BitVec n) : BitVec n × Bool :=
  (a * b, mulHiU a b != 0)

theorem mulOvfU_fst {n : Nat} (a b : BitVec n) :
    (mulOvfU a b).1 = a * b := rfl

theorem mulOvfU_comm {n : Nat} (a b : BitVec n) :
    mulOvfU a b = mulOvfU b a := by
  unfold mulOvfU mulHiU
  rw [BitVec.mul_comm a b, BitVec.mul_comm (a.zeroExtend (2 * n)) (b.zeroExtend (2 * n))]

theorem mulOvfU_wide_toNat {n : Nat} (a b : BitVec n) :
    (a.zeroExtend (2 * n) * b.zeroExtend (2 * n)).toNat = a.toNat * b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hpow : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [Nat.two_mul, Nat.pow_add]
  have hle : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
  have haz : (a.zeroExtend (2 * n)).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ha hle)
  have hbz : (b.zeroExtend (2 * n)).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hb hle)
  rw [BitVec.toNat_mul, haz, hbz]
  have hlt : a.toNat * b.toNat < 2 ^ (2 * n) := by
    rw [hpow]
    exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  exact Nat.mod_eq_of_lt hlt

theorem mulHiU_toNat {n : Nat} (a b : BitVec n) :
    (mulHiU a b).toNat = (a.toNat * b.toNat) / 2 ^ n := by
  unfold mulHiU
  rw [BitVec.extractLsb'_toNat, mulOvfU_wide_toNat, Nat.shiftRight_eq_div_pow]
  have ha := a.isLt
  have hb := b.isLt
  have hlt : (a.toNat * b.toNat) / 2 ^ n < 2 ^ n := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]
    exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  exact Nat.mod_eq_of_lt hlt

theorem mulOvfU_exact_split {n : Nat} (a b : BitVec n) :
    (a * b).toNat + (mulHiU a b).toNat * 2 ^ n = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, mulHiU_toNat, Nat.mul_comm _ (2 ^ n), Nat.add_comm]
  exact Nat.div_add_mod (a.toNat * b.toNat) (2 ^ n)

theorem mulOvfU_iff_nat {n : Nat} (a b : BitVec n) :
    (mulOvfU a b).2 = true ↔ a.toNat * b.toNat ≥ 2 ^ n := by
  unfold mulOvfU
  dsimp only
  simp only [bne_iff_ne, ne_eq]
  rw [← BitVec.toNat_inj, mulHiU_toNat]
  have h0 : (0 : BitVec n).toNat = 0 := BitVec.toNat_zero
  rw [h0]
  have hpos := Nat.two_pow_pos n
  constructor
  · intro hne
    by_cases hlt : a.toNat * b.toNat < 2 ^ n
    · exact False.elim (hne (Nat.div_eq_of_lt hlt))
    · omega
  · intro hge hdiv
    have hlt := (Nat.div_eq_zero_iff_lt hpos).mp hdiv
    omega

theorem mulOvfU_iff_outOfUnsignedRange {n : Nat} (a b : BitVec n) :
    (mulOvfU a b).2 = true ↔ outOfUnsignedRange n (a.toNat * b.toNat) :=
  mulOvfU_iff_nat a b

theorem mulOvfU_exact {n : Nat} (a b : BitVec n) (h : (mulOvfU a b).2 = false) :
    (mulOvfU a b).1.toNat = a.toNat * b.toNat := by
  have hiff := mulOvfU_iff_nat a b
  rw [h] at hiff
  have hlt : a.toNat * b.toNat < 2 ^ n := by
    have : ¬ (a.toNat * b.toNat ≥ 2 ^ n) := by simpa using hiff
    omega
  rw [mulOvfU_fst, BitVec.toNat_mul]
  exact Nat.mod_eq_of_lt hlt

/-- Equivalence with the `2n`-bit zero-extension check (`ARM64 UMULL + cmp x_wide, w_res, uxtw`). -/
theorem mulOvfU_eq_wide_ne_zext {n : Nat} (a b : BitVec n) :
    (mulOvfU a b).2 =
      ((a * b).zeroExtend (2 * n) != a.zeroExtend (2 * n) * b.zeroExtend (2 * n)) := by
  apply Bool.eq_iff_iff.mpr
  rw [mulOvfU_iff_nat, bne_iff_ne, ne_eq, ← BitVec.toNat_inj, mulOvfU_wide_toNat]
  have hle : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hz : ((a * b).zeroExtend (2 * n)).toNat = (a.toNat * b.toNat) % 2 ^ n := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_mul]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos n)) hle)
  rw [hz]
  constructor
  · intro hge heq
    have hlt := Nat.mod_lt (a.toNat * b.toNat) (Nat.two_pow_pos n)
    omega
  · intro hne
    by_cases hlt : a.toNat * b.toNat < 2 ^ n
    · exact False.elim (hne (Nat.mod_eq_of_lt hlt))
    · omega

/-! ## Concrete `ArithWidth` (`8, 16, 32, 64`) Specializations -/

theorem smin_w8  : smin ArithWidth.w8.bits  = -128 := rfl
theorem smax_w8  : smax ArithWidth.w8.bits  = 127 := rfl
theorem umax_w8  : umax ArithWidth.w8.bits  = 255 := rfl

theorem smin_w16 : smin ArithWidth.w16.bits = -32768 := rfl
theorem smax_w16 : smax ArithWidth.w16.bits = 32767 := rfl
theorem umax_w16 : umax ArithWidth.w16.bits = 65535 := rfl

theorem smin_w32 : smin ArithWidth.w32.bits = -2147483648 := rfl
theorem smax_w32 : smax ArithWidth.w32.bits = 2147483647 := rfl
theorem umax_w32 : umax ArithWidth.w32.bits = 4294967295 := rfl

theorem smin_w64 : smin ArithWidth.w64.bits = -9223372036854775808 := rfl
theorem smax_w64 : smax ArithWidth.w64.bits = 9223372036854775807 := rfl
theorem umax_w64 : umax ArithWidth.w64.bits = 18446744073709551615 := rfl

namespace ArithWidth

theorem addOvfS_iff_int (w : ArithWidth) (a b : w.Word) :
    (addOvfS a b).2 = true ↔ outOfSignedRange w.bits (a.toInt + b.toInt) :=
  ArithFlags.addOvfS_iff_int w.bits_pos a b

theorem addOvfS_exact (w : ArithWidth) (a b : w.Word) (h : (addOvfS a b).2 = false) :
    (addOvfS a b).1.toInt = a.toInt + b.toInt :=
  ArithFlags.addOvfS_exact w.bits_pos a b h

theorem subOvfS_iff_int (w : ArithWidth) (a b : w.Word) :
    (subOvfS a b).2 = true ↔ outOfSignedRange w.bits (a.toInt - b.toInt) :=
  ArithFlags.subOvfS_iff_int w.bits_pos a b

theorem subOvfS_exact (w : ArithWidth) (a b : w.Word) (h : (subOvfS a b).2 = false) :
    (subOvfS a b).1.toInt = a.toInt - b.toInt :=
  ArithFlags.subOvfS_exact w.bits_pos a b h

theorem subOvfS_slt (w : ArithWidth) (a b : w.Word) :
    ((subOvfS a b).1.msb != (subOvfS a b).2) = a.slt b :=
  ArithFlags.subOvfS_slt w.bits_pos a b

theorem subOvfS_eq_arm64_v (w : ArithWidth) (a b : w.Word) :
    (arm64AddWithCarry a (~~~b) true).2.2 = (subOvfS a b).2 :=
  ArithFlags.subOvfS_eq_arm64_v w.bits_pos a b

theorem mulOvfS_iff_int (w : ArithWidth) (a b : w.Word) :
    (mulOvfS a b).2 = true ↔ outOfSignedRange w.bits (a.toInt * b.toInt) :=
  ArithFlags.mulOvfS_iff_int w.bits_pos a b

theorem mulOvfS_exact (w : ArithWidth) (a b : w.Word) (h : (mulOvfS a b).2 = false) :
    (mulOvfS a b).1.toInt = a.toInt * b.toInt :=
  ArithFlags.mulOvfS_exact w.bits_pos a b h

theorem mulOvfS_eq_arm64_hi (w : ArithWidth) (a b : w.Word) :
    (mulOvfS a b).2 = (mulHiS a b != (a * b).sshiftRight (w.bits - 1)) :=
  ArithFlags.mulOvfS_eq_arm64_hi w.bits_pos a b

theorem negOvfS_iff_intMin (w : ArithWidth) (a : w.Word) :
    (negOvfS a).2 = true ↔ a = BitVec.intMin w.bits :=
  ArithFlags.negOvfS_iff_intMin w.bits_pos a

theorem addCarryU_exact (w : ArithWidth) (a b : w.Word) (cin : Bool) :
    (addCarryU a b cin).1.toNat + (if (addCarryU a b cin).2 then 2 ^ w.bits else 0) =
      a.toNat + b.toNat + (if cin then 1 else 0) :=
  ArithFlags.addCarryU_exact a b cin

theorem addCarryU_wasm_eq (w : ArithWidth) (a b : w.Word) (cin : Bool) :
    let s1 := a + b
    let c1 := decide (s1 < a)
    let s2 := s1 + (if cin then 1 else 0)
    let c2 := decide (s2 < s1)
    addCarryU a b cin = (s2, c1 || c2) :=
  ArithFlags.addCarryU_wasm_eq w.bits_pos a b cin

theorem subBorrowU_exact (w : ArithWidth) (a b : w.Word) (bin : Bool) :
    ((subBorrowU a b bin).1.toNat : Int) -
      (if (subBorrowU a b bin).2 then (2 ^ w.bits : Int) else 0) =
      (a.toNat : Int) - (b.toNat : Int) - (if bin then 1 else 0) :=
  ArithFlags.subBorrowU_exact a b bin

theorem subBorrowU_arm64_polarity (w : ArithWidth) (a b : w.Word) (bin : Bool) :
    arm64SubCarryU a b (!bin) = ((subBorrowU a b bin).1, !(subBorrowU a b bin).2) :=
  ArithFlags.subBorrowU_arm64_polarity a b bin

theorem subBorrowU_wasm_eq (w : ArithWidth) (a b : w.Word) (bin : Bool) :
    let d1 := a - b
    let b1 := decide (a < b)
    let d2 := d1 - (if bin then 1 else 0)
    let b2 := decide (d1 < (if bin then 1 else 0))
    subBorrowU a b bin = (d2, b1 || b2) :=
  ArithFlags.subBorrowU_wasm_eq w.bits_pos a b bin

theorem mulOvfU_iff_nat (w : ArithWidth) (a b : w.Word) :
    (mulOvfU a b).2 = true ↔ a.toNat * b.toNat ≥ 2 ^ w.bits :=
  ArithFlags.mulOvfU_iff_nat a b

theorem mulOvfU_exact (w : ArithWidth) (a b : w.Word) (h : (mulOvfU a b).2 = false) :
    (mulOvfU a b).1.toNat = a.toNat * b.toNat :=
  ArithFlags.mulOvfU_exact a b h

end ArithWidth

end MallowCert.Core.ArithFlags
