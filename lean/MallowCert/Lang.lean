import Std.Tactic.BVDecide

/-! Scalar language semantics. ExportLangBlood lowers these definitions directly.
    A word carries the raw two's-complement bits, including on signed operations. -/
namespace MallowCert.Lang

inductive ScalarTy where
  | u8 | i8 | u16 | i16 | u32 | i32 | u64 | i64 | bool | f16 | f32 | f64
  deriving DecidableEq, Repr, Inhabited

inductive ComputeWidth where
  | w32 | w64
  deriving DecidableEq, Repr

inductive Signedness where
  | unsigned | signed
  deriving DecidableEq, Repr

inductive TargetKind where
  | x86_64 | arm64 | wasm32 | ptx
  deriving DecidableEq, Repr

inductive ScalarBinOp where
  | add | sub | mul | div | rem | bitAnd | bitOr | bitXor | shl | shr
  | eq | ne | lt | le | gt | ge | and | or
  deriving DecidableEq, Repr

inductive ConstBinOp where
  | add | sub | mul | div | rem | bitAnd | bitOr | bitXor | shl | shr | sar | min | max
  | eq | ne | lt | le | gt | ge | and | or
  deriving DecidableEq, Repr, Inhabited

inductive PromoteDecision where
  | keepBoth
  | convertBoth (ty : ScalarTy)
  | convertLeft (ty : ScalarTy)
  | convertRight (ty : ScalarTy)
  | errMixedSign
  deriving DecidableEq, Repr

def storageBits (ty : ScalarTy) : Nat :=
  match ty with
  | .u8 | .i8 | .bool => 8
  | .u16 | .i16 | .f16 => 16
  | .u32 | .i32 | .f32 => 32
  | .u64 | .i64 | .f64 => 64

def isNarrowStorage (ty : ScalarTy) : Bool := storageBits ty < 32

def isFloat (ty : ScalarTy) : Bool := ty == .f16 || ty == .f32 || ty == .f64

def isInt (ty : ScalarTy) : Bool := !isFloat ty && ty != .bool

def signedness (ty : ScalarTy) : Signedness :=
  if isFloat ty || ty == .i8 || ty == .i16 || ty == .i32 || ty == .i64 then .signed
  else .unsigned

def isSignedInt (ty : ScalarTy) : Bool := isInt ty && signedness ty == .signed

def computeWidth (ty : ScalarTy) (target : TargetKind) : ComputeWidth :=
  if storageBits ty == 32 || (isNarrowStorage ty && (target == .wasm32 || target == .ptx))
  then .w32 else .w64

def ComputeWidth.bits (width : ComputeWidth) : Nat :=
  match width with
  | .w32 => 32
  | .w64 => 64

def canonicalComputeTy (ty : ScalarTy) (target : TargetKind) : ScalarTy :=
  if isInt ty && isNarrowStorage ty then
    if computeWidth ty target == .w32 then (if isSignedInt ty then .i32 else .u32)
    else if isSignedInt ty then .i64 else .u64
  else ty

/-- Portable ALU width before any target-specific register widening. -/
def computeBits (ty : ScalarTy) : Nat :=
  if isNarrowStorage ty then 32 else storageBits ty

def narrowsCopy (dst src : ScalarTy) : Bool :=
  if isFloat dst || isFloat src then false
  else if dst == .bool then src != .bool else storageBits dst < storageBits src

def floatBinaryAllowed (lt rt : ScalarTy) (op : ScalarBinOp) : Bool :=
  lt == rt && (lt == .f32 || lt == .f64) &&
    (op == .add || op == .sub || op == .mul || op == .div || op == .eq ||
     op == .ne || op == .lt || op == .le || op == .gt || op == .ge)

def floatCastEndpoint (ty : ScalarTy) : Bool := !isNarrowStorage ty

def floatCastAllowed (src dst : ScalarTy) : Bool := floatCastEndpoint src && floatCastEndpoint dst

def scalarMask (bits : Nat) : UInt64 :=
  if bits == 0 then 0 else if bits >= 64 then 0xffffffffffffffff
  else 0xffffffffffffffff >>> (64 - bits).toUInt64

def literalFits (n : UInt64) (ty : ScalarTy) (negative : Bool) : Bool :=
  let mask := scalarMask (storageBits ty)
  if isSignedInt ty then n <= (mask >>> 1) + (if negative then 1 else 0)
  else !negative && n <= mask

def signExtendWord (x : UInt64) (bits : Nat) : UInt64 :=
  if bits == 0 then 0 else if bits >= 64 then x else
  let shift := (64 - bits).toUInt64
  ((x <<< shift).toInt64 >>> shift.toInt64).toUInt64

def truthWord (b : Bool) : UInt64 := if b then 1 else 0

def canonicalWord (x : UInt64) (ty : ScalarTy) : UInt64 :=
  if ty == .bool then truthWord (x != 0)
  else if isSignedInt ty then signExtendWord x (storageBits ty)
  else x &&& scalarMask (storageBits ty)

def evalCast (x : UInt64) (src dst : ScalarTy) : UInt64 :=
  canonicalWord (canonicalWord x src) dst

def maskShiftCount (count : UInt64) (bits : Nat) (isPtx : Bool) : UInt64 :=
  if isPtx then min count bits.toUInt64 else count &&& (bits - 1).toUInt64

/-- PTX consumes a 32-bit count even on a 64-bit shift. Saturate a
    wider dynamic count while its upper bits are still available. -/
def needsShiftClamp (target : TargetKind) (op : ScalarBinOp) (rhs : ScalarTy) : Bool :=
  target == .ptx && (op == .shl || op == .shr) && isInt rhs && storageBits rhs > 32

def validWidth (bits : Nat) : Bool :=
  bits == 8 || bits == 16 || bits == 32 || bits == 64

def resolveOp (op : ScalarBinOp) (signed : Bool) : ConstBinOp :=
  match op with
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .rem => .rem
  | .bitAnd => .bitAnd
  | .bitOr => .bitOr
  | .bitXor => .bitXor
  | .shl => .shl
  | .shr => if signed then .sar else .shr
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .le => .le
  | .gt => .gt
  | .ge => .ge
  | .and => .and
  | .or => .or

/-- Only called after checking for zero. Do not issue an overflowing host division. -/
def quotientOrRem (x y : UInt64) (bits : Nat) (signed quotient : Bool) : UInt64 :=
  let sx := (signExtendWord x bits).toInt64
  let sy := (signExtendWord y bits).toInt64
  if !signed then (if quotient then x / y else x % y)
  else if sx == Int64.minValue && sy == -1 then (if quotient then x else 0)
  else if quotient then (sx / sy).toUInt64 else (sx % sy).toUInt64

def shiftWord (op : ConstBinOp) (x count : UInt64) (bits : Nat) (isPtx : Bool) : UInt64 :=
  let n := maskShiftCount count bits isPtx
  let sx := (signExtendWord x bits).toInt64
  if n == bits.toUInt64 then
    if op == .sar && sx < 0 then scalarMask bits else 0
  else if op == .sar then (sx >>> n.toInt64).toUInt64
  else if op == .shr then x >>> n else x <<< n

def lessWord (x y : UInt64) (bits : Nat) (signed : Bool) : Bool :=
  if signed then (signExtendWord x bits).toInt64 < (signExtendWord y bits).toInt64 else x < y

def evalConstBinOp (op : ConstBinOp) (lhs rhs : UInt64) (bits : Nat)
    (sign : Signedness) (isPtx : Bool) : Option UInt64 :=
  let mask := scalarMask bits
  let x := lhs &&& mask
  let y := rhs &&& mask
  if !validWidth bits || ((op == .div || op == .rem) && y == 0) then none else
  let signed := sign == .signed
  let less := lessWord x y bits signed
  let r := match op with
    | .add => x + y
    | .sub => x - y
    | .mul => x * y
    | .div => quotientOrRem x y bits signed true
    | .rem => quotientOrRem x y bits signed false
    | .bitAnd => x &&& y
    | .bitOr => x ||| y
    | .bitXor => x ^^^ y
    | .shl | .shr | .sar => shiftWord op x rhs bits isPtx
    | .min => if less then x else y
    | .max => if less then y else x
    | .eq => truthWord (x == y)
    | .ne => truthWord (x != y)
    | .lt => truthWord less
    | .le => truthWord (less || x == y)
    | .gt => truthWord (!less && x != y)
    | .ge => truthWord (!less)
    | .and => truthWord (x != 0 && y != 0)
    | .or => truthWord (x != 0 || y != 0)
  some (r &&& mask)

def promoteArith (lt rt : ScalarTy) (rhsFitsL lhsFitsR : Bool) : PromoteDecision :=
  if lt == rt then .keepBoth
  else if rhsFitsL then .convertBoth lt
  else if lhsFitsR then .convertBoth rt
  else if isSignedInt lt != isSignedInt rt then .errMixedSign
  else if storageBits lt >= storageBits rt then .convertBoth lt else .convertBoth rt

/-- A right immediate mask is kept visible to the machine verifier. A leading
    unsigned literal combined with a signed word retains its original width. -/
def promoteBitwise (lt rt : ScalarTy) (rhsFitsL rhsFitsMask : Bool) : PromoteDecision :=
  if rhsFitsL || rhsFitsMask then .keepBoth
  else if isSignedInt lt != isSignedInt rt then
    if storageBits lt == storageBits rt then .keepBoth
    else if storageBits lt > storageBits rt then .convertRight lt else .convertLeft rt
  else promoteArith lt rt false false

def bitwise (op : ScalarBinOp) : Bool := op == .bitAnd || op == .bitOr || op == .bitXor

def arithmetic (op : ScalarBinOp) : Bool :=
  op == .add || op == .sub || op == .mul || op == .div || op == .rem

def promoteBinary (op : ScalarBinOp) (lt rt : ScalarTy)
    (rhsFitsL lhsFitsR rhsFitsMask : Bool) : PromoteDecision :=
  if bitwise op then
    if lhsFitsR && !(rhsFitsL || rhsFitsMask) && isSignedInt lt == isSignedInt rt then
      promoteArith lt rt false true
    else promoteBitwise lt rt rhsFitsL rhsFitsMask
  else if arithmetic op then promoteArith lt rt rhsFitsL lhsFitsR
  else .keepBoth

/-- Compound addition and subtraction have a fixed destination representation. -/
def compoundUsesDest (op : ScalarBinOp) (lt rt : ScalarTy) : Bool :=
  (op == .add || op == .sub) && isInt lt && isInt rt && storageBits lt == storageBits rt

def comparisonNeedsCast (lt rt : ScalarTy) : Bool :=
  isInt lt && isInt rt && (storageBits lt < 64 || storageBits rt < 64) &&
    isSignedInt lt != isSignedInt rt

/-- FNV-1a over the executable schema above, independent of proofs and paths. -/
def langSchemaFingerprint : UInt64 :=
  let source := include_str "Lang.lean"
  ((source.splitOn "/-- FNV-1a").headD "").toUTF8.data.foldl
    (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037

theorem computeWidth_ge_32 (ty : ScalarTy) (target : TargetKind) :
    (computeWidth ty target).bits = 32 ∨ (computeWidth ty target).bits = 64 := by
  cases computeWidth ty target <;> decide

theorem canonicalComputeTy_not_narrow (ty : ScalarTy) (target : TargetKind) (h : isInt ty) :
    isNarrowStorage (canonicalComputeTy ty target) = false := by
  simp only [canonicalComputeTy, h, Bool.true_and]
  split
  · repeat' split <;> try decide
  · simp_all

/-- Track both operands, so a conversion of the wrong side cannot pass the law. -/
def operandWidths (lt rt : ScalarTy) : PromoteDecision → Option (Nat × Nat)
  | .keepBoth => some (storageBits lt, storageBits rt)
  | .convertBoth t => some (storageBits t, storageBits t)
  | .convertLeft t => some (storageBits t, storageBits rt)
  | .convertRight t => some (storageBits lt, storageBits t)
  | .errMixedSign => none

private theorem promotedWidths (op : ScalarBinOp) (l r : ScalarTy)
    (h : arithmetic op || bitwise op) :
    operandWidths l r (promoteBinary op l r false false false) =
      if !bitwise op && isSignedInt l != isSignedInt r then none
      else some (max (storageBits l) (storageBits r), max (storageBits l) (storageBits r)) := by
  cases hb : bitwise op <;> cases hs : isSignedInt l == isSignedInt r <;>
    simp [promoteBinary, hb, promoteBitwise, promoteArith, bne, hs] at h ⊢
  all_goals
    try simp [h]
    repeat' split
    all_goals simp_all [operandWidths] <;> omega

theorem promoteBinary_preserves_max_width (op : ScalarBinOp) (l r : ScalarTy)
    (h : arithmetic op || bitwise op)
    (ok : promoteBinary op l r false false false ≠ .errMixedSign) :
    ∃ a b, operandWidths l r (promoteBinary op l r false false false) = some (a,b) ∧
      max (storageBits l) (storageBits r) ≤ a ∧ max (storageBits l) (storageBits r) ≤ b := by
  have hw := promotedWidths op l r h
  split at hw
  · cases he : promoteBinary op l r false false false <;> simp_all [operandWidths]
  · exact ⟨_, _, hw, Nat.le_refl _, Nat.le_refl _⟩

theorem promoteBinary_symmetric_width (op : ScalarBinOp) (l r : ScalarTy)
    (h : arithmetic op || bitwise op) :
    operandWidths l r (promoteBinary op l r false false false) =
    operandWidths r l (promoteBinary op r l false false false) := by
  rw [promotedWidths op l r h, promotedWidths op r l h, Nat.max_comm, bne_comm]

theorem promoteArith_rejects_mixed_sign (l r : ScalarTy) (h : isSignedInt l ≠ isSignedInt r) :
    promoteArith l r false false = .errMixedSign := by
  have ne : l ≠ r := fun e => h (congrArg isSignedInt e)
  simp [promoteArith, ne, h]

theorem promoteBitwise_widens_narrower_mixed_sign (op : ScalarBinOp) (l r : ScalarTy)
    (hop : bitwise op) (hs : isSignedInt l ≠ isSignedInt r) (hw : storageBits l ≠ storageBits r) :
    promoteBinary op l r false false false =
      if storageBits l > storageBits r then .convertRight l else .convertLeft r := by
  simp [promoteBinary, hop, promoteBitwise, hs, hw]

theorem promoteBinary_shift_preserves_lhs (op : ScalarBinOp) (l r : ScalarTy) (a b c : Bool)
    (h : op = .shl ∨ op = .shr) : promoteBinary op l r a b c = .keepBoth := by
  rcases h with rfl | rfl <;> rfl

private theorem canonical_idem (x : UInt64) (ty : ScalarTy) :
    canonicalWord (canonicalWord x ty) ty = canonicalWord x ty := by
  cases ty <;> simp +decide [canonicalWord, storageBits,
    scalarMask, signExtendWord, truthWord, Nat.toUInt64_eq] <;> bv_decide

theorem evalCast_idempotent (x : UInt64) (src dst : ScalarTy) :
    evalCast (evalCast x src dst) dst dst = evalCast x src dst := by
  simp only [evalCast, canonical_idem]

set_option maxHeartbeats 2000000 in
theorem evalCast_roundtrip_widen_narrow (x : UInt64) (a b : ScalarTy)
    (ha : isInt a) (hb : isInt b) (hs : signedness a = signedness b)
    (hw : storageBits a < storageBits b) :
    evalCast (evalCast x a b) b a = canonicalWord x a := by
  simp only [evalCast, canonical_idem]
  cases a <;> cases b <;> first
    | contradiction
    | (simp_all +decide [canonicalWord, storageBits,
        scalarMask, signExtendWord, Nat.toUInt64_eq] <;> bv_decide)

theorem evalConstBinOp_masked (op : ConstBinOp) (a b : UInt64) (w : Nat)
    (s : Signedness) (p : Bool) (r : UInt64) (h : evalConstBinOp op a b w s p = some r) :
    r &&& scalarMask w = r := by
  unfold evalConstBinOp at h
  dsimp only at h
  split at h
  · contradiction
  · rw [← Option.some.inj h, UInt64.and_assoc, UInt64.and_self]

theorem evalConstBinOp_div_zero_none (a b : UInt64) (w : Nat) (s : Signedness) (p : Bool)
    (h : b &&& scalarMask w = 0) : evalConstBinOp .div a b w s p = none := by
  simp [evalConstBinOp, h]

theorem evalConstBinOp_rem_zero_none (a b : UInt64) (w : Nat) (s : Signedness) (p : Bool)
    (h : b &&& scalarMask w = 0) : evalConstBinOp .rem a b w s p = none := by
  simp [evalConstBinOp, h]

theorem evalConstBinOp_bitAnd_bounds (a b : UInt64) (w : Nat) (s : Signedness) (p : Bool)
    (r : UInt64) (h : evalConstBinOp .bitAnd a b w s p = some r) :
    r ≤ a &&& scalarMask w ∧ r ≤ b &&& scalarMask w := by
  simp [evalConstBinOp] at h
  rw [← h.2]
  exact ⟨UInt64.le_trans UInt64.and_le_left UInt64.and_le_left,
    UInt64.le_trans UInt64.and_le_left UInt64.and_le_right⟩

theorem evalConstBinOp_rem_lt (a b : UInt64) (w : Nat) (p : Bool) (r : UInt64)
    (h : evalConstBinOp .rem a b w .unsigned p = some r) : r < b &&& scalarMask w := by
  simp [evalConstBinOp, quotientOrRem] at h
  rw [← h.2]
  exact UInt64.lt_of_le_of_lt UInt64.and_le_left (UInt64.mod_lt _ (UInt64.lt_of_le_of_ne UInt64.zero_le (Ne.symm h.1.2)))

theorem maskShiftCount_cpu_lt (count : UInt64) (bits : Nat) (h : 0 < bits) :
    (maskShiftCount count bits false).toNat < bits := by
  simp only [maskShiftCount, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_and,
    Nat.toUInt64_eq, UInt64.toNat_ofNat']
  exact Nat.lt_of_le_of_lt Nat.and_le_right (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega))

theorem maskShiftCount_ptx_le (count : UInt64) (bits : Nat) :
    (maskShiftCount count bits true).toNat ≤ bits := by
  have h : min count bits.toUInt64 ≤ bits.toUInt64 := by bv_decide
  simp only [UInt64.le_iff_toNat_le] at h
  apply Nat.le_trans h
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  exact Nat.mod_le _ _

/-- Once clamped, moving a count into PTX's 32-bit shift operand is lossless. -/
theorem ptx_shift_count_fits (count : UInt64) (width : ComputeWidth) :
    (maskShiftCount count width.bits true).toUInt32.toUInt64 =
    maskShiftCount count width.bits true := by
  cases width <;> simp [maskShiftCount, ComputeWidth.bits, Nat.toUInt64_eq] <;> bv_decide

def CommutativeOp (op : ConstBinOp) : Prop :=
  ∀ (a b : UInt64) (w : Nat) (s : Signedness) (p : Bool),
    evalConstBinOp op a b w s p = evalConstBinOp op b a w s p

theorem add_comm : CommutativeOp .add := by
  intro a b w s p
  simp [evalConstBinOp, UInt64.add_comm]

theorem mul_comm : CommutativeOp .mul := by
  intro a b w s p
  simp [evalConstBinOp, UInt64.mul_comm]

theorem bitAnd_comm : CommutativeOp .bitAnd := by
  intro a b w s p
  simp [evalConstBinOp, UInt64.and_comm]

theorem bitOr_comm : CommutativeOp .bitOr := by
  intro a b w s p
  simp [evalConstBinOp, UInt64.or_comm]

theorem bitXor_comm : CommutativeOp .bitXor := by
  intro a b w s p
  simp [evalConstBinOp, UInt64.xor_comm]

theorem eq_comm : CommutativeOp .eq := by
  intro a b w s p
  simp [evalConstBinOp, Bool.beq_comm]

theorem ne_comm : CommutativeOp .ne := by
  intro a b w s p
  simp [evalConstBinOp, bne_comm]

theorem and_comm : CommutativeOp .and := by
  intro a b w s p
  simp [evalConstBinOp, Bool.and_comm]

theorem or_comm : CommutativeOp .or := by
  intro a b w s p
  simp [evalConstBinOp, Bool.or_comm]

private theorem extrema_comm (a b : UInt64) (w : Nat) (s : Signedness) (p : Bool) :
    evalConstBinOp .min a b w s p = evalConstBinOp .min b a w s p ∧
    evalConstBinOp .max a b w s p = evalConstBinOp .max b a w s p := by
  by_cases h : validWidth w
  · simp [validWidth] at h
    rcases h with ((rfl | rfl) | rfl) | rfl <;> cases s <;>
      simp +decide [evalConstBinOp, scalarMask, lessWord, signExtendWord, Nat.toUInt64_eq] <;>
      bv_decide
  · simp [evalConstBinOp, h]

theorem min_comm : CommutativeOp .min := fun a b w s p => (extrema_comm a b w s p).1
theorem max_comm : CommutativeOp .max := fun a b w s p => (extrema_comm a b w s p).2

end MallowCert.Lang
