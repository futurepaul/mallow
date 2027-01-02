import Std.Tactic.BVDecide

/-! Scalar language semantics and data layout. ExportLangBlood lowers these
    definitions directly. A word carries the raw two's-complement bits, including
    on signed operations. Sizes and offsets are natural numbers here and checked
    u64 arithmetic in Blood, so a layout that does not fit traps. -/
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

-- Float-to-integer casts convert first, then normalize to the destination width.
def floatCastAllowed (src dst : ScalarTy) : Bool :=
  floatCastEndpoint src && (floatCastEndpoint dst || (isFloat src && isInt dst))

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

/-- Every primitive which can be stored, including the SIMD vectors. -/
inductive LayoutPrim where
  | u8 | i8 | u16 | i16 | u32 | i32 | u64 | i64 | f16 | f32 | f64
  | f32x4 | u32x4 | v128 | v256 | v512 | bool | void
  deriving DecidableEq, Repr, Inhabited

/-- A thin pointer, or the two words (base, length) of a slice, pool or buffer. -/
inductive HandleShape where
  | pointer | descriptor
  deriving DecidableEq, Repr

def primSize (ty : LayoutPrim) : Nat :=
  match ty with
  | .void => 0
  | .u8 | .i8 | .bool => 1
  | .u16 | .i16 | .f16 => 2
  | .u32 | .i32 | .f32 => 4
  | .u64 | .i64 | .f64 => 8
  | .f32x4 | .u32x4 | .v128 => 16
  | .v256 => 32
  | .v512 => 64

/-- Primitives are naturally aligned. A void occupies nothing, at any address. -/
def primAlign (ty : LayoutPrim) : Nat := if primSize ty == 0 then 1 else primSize ty

def handleSize (shape : HandleShape) : Nat :=
  match shape with
  | .pointer => 8
  | .descriptor => 16

def handleAlign (shape : HandleShape) : Nat := min (handleSize shape) 8

/-- The least multiple of align at or above offset. An alignment of zero is
    treated like one. -/
def alignUp (offset align : Nat) : Nat :=
  if align <= 1 then offset else
    let rem := offset % align
    if rem == 0 then offset else offset + (align - rem)

/-- No object may exceed 2 GiB. Freezing reports a larger array separately. -/
def arraySize (elemSize count : Nat) : Nat := min (elemSize * count) 2147483647

/-- A packed layout ignores the alignment of its fields. -/
def fieldAlign (align : Nat) (isPacked : Bool) : Nat :=
  if isPacked || align == 0 then 1 else align

def nextFieldOffset (offset align : Nat) (isPacked : Bool) : Nat :=
  alignUp offset (fieldAlign align isPacked)

def fieldEnd (offset size : Nat) : Nat := offset + size

/-- Folded over the fields, starting from the explicit align(N) or one. This
    is also the final alignment. Packing does not remove an explicit align(N). -/
def finishLayoutAlign (layoutAlign align : Nat) (isPacked : Bool) : Nat :=
  max (max layoutAlign 1) (fieldAlign align isPacked)

/-- Only a layout that is not packed gets tail padding. -/
def finishLayoutSize (offset layoutAlign : Nat) (isPacked : Bool) : Nat :=
  if isPacked then offset else alignUp offset layoutAlign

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

private theorem mask_bit (w i : Nat) (hw : validWidth w) :
    (scalarMask w).toBitVec.getLsbD i = decide (i < w) := by
  simp [validWidth] at hw
  have shift : (scalarMask w).toBitVec = BitVec.allOnes 64 >>> (64 - w) := by
    rcases hw with ((rfl | rfl) | rfl) | rfl <;> decide +kernel
  rw [shift, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  simp only [show 64 - w + i < 64 ↔ i < w by omega]

private theorem signExtendWord_bit (x : UInt64) (w i : Nat) (hw : validWidth w) (hi : i < 64) :
    (signExtendWord x w).toBitVec.getLsbD i =
      if i < w then x.toBitVec.getLsbD i else x.toBitVec.getLsbD (w - 1) := by
  simp [validWidth] at hw
  have shift : (signExtendWord x w).toBitVec = (x.toBitVec <<< (64 - w)).sshiftRight (64 - w) := by
    rcases hw with ((rfl | rfl) | rfl) | rfl <;> first | rfl | simp [signExtendWord]
  rw [shift, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  simp only [BitVec.getLsbD_shiftLeft, show 64 - w + i < 64 ↔ i < w by omega]
  split <;> simp [*, show ¬ 64 ≤ i by omega, show ¬ 64 - w + i < 64 - w by omega,
    show 63 - (64 - w) = w - 1 by omega, show ¬ 63 < 64 - w by omega]

private theorem canonical_bit (x : UInt64) (ty : ScalarTy) (ht : ty ≠ .bool)
    (i : Nat) (hi : i < 64) :
    (canonicalWord x ty).toBitVec.getLsbD i =
      if i < storageBits ty then x.toBitVec.getLsbD i
      else isSignedInt ty && x.toBitVec.getLsbD (storageBits ty - 1) := by
  have hw : validWidth (storageBits ty) := by cases ty <;> decide
  cases hs : isSignedInt ty <;> by_cases h : i < storageBits ty <;>
    simp [canonicalWord, ht, hs, signExtendWord_bit _ _ _ hw hi, mask_bit _ _ hw, h]

-- A non-boolean cast preserves every bit read by a narrower cast.
private theorem canonical_narrow (x : UInt64) (a b : ScalarTy) (ha : a ≠ .bool) (hb : b ≠ .bool)
    (hw : storageBits a ≤ storageBits b) :
    canonicalWord (canonicalWord x b) a = canonicalWord x a := by
  have bounds : 0 < storageBits a ∧ storageBits a ≤ 64 := by cases a <;> decide
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [canonical_bit _ _ ha i hi, canonical_bit x _ ha i hi]
  split
  · rw [canonical_bit x _ hb i hi, ite_eq_left (by omega)]
  · rw [canonical_bit x _ hb _ (by omega), ite_eq_left (by omega)]

private theorem canonical_idem (x : UInt64) (ty : ScalarTy) :
    canonicalWord (canonicalWord x ty) ty = canonicalWord x ty := by
  by_cases ht : ty = .bool
  · subst ty
    by_cases hx : x = 0 <;> simp +decide [canonicalWord, truthWord, hx]
  · exact canonical_narrow x ty ty ht ht (Nat.le_refl _)

theorem evalCast_idempotent (x : UInt64) (src dst : ScalarTy) :
    evalCast (evalCast x src dst) dst dst = evalCast x src dst := by
  simp only [evalCast, canonical_idem]

theorem evalCast_roundtrip_widen_narrow (x : UInt64) (a b : ScalarTy)
    (ha : isInt a) (hb : isInt b) (hs : signedness a = signedness b)
    (hw : storageBits a < storageBits b) :
    evalCast (evalCast x a b) b a = canonicalWord x a := by
  have na : a ≠ .bool := by intro e; subst a; contradiction
  have nb : b ≠ .bool := by intro e; subst b; contradiction
  simp only [evalCast, canonical_idem, canonical_narrow _ a b na nb (Nat.le_of_lt hw)]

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
  have h : min count bits.toUInt64 ≤ bits.toUInt64 := Std.min_le_right
  simp only [UInt64.le_iff_toNat_le] at h
  apply Nat.le_trans h
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  exact Nat.mod_le _ _

/-- Once clamped, moving a count into PTX's 32-bit shift operand is lossless. -/
theorem ptx_shift_count_fits (count : UInt64) (width : ComputeWidth) :
    (maskShiftCount count width.bits true).toUInt32.toUInt64 =
    maskShiftCount count width.bits true := by
  have h := maskShiftCount_ptx_le count width.bits
  have bound : width.bits ≤ 64 := by cases width <;> decide
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)]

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
  · have recover (x : UInt64) :
        (signExtendWord (x &&& scalarMask w) w).toInt64.toUInt64 &&& scalarMask w =
        x &&& scalarMask w := by
      rw [UInt64.toUInt64_toInt64]
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases lt : i < w <;>
        simp [mask_bit _ _ h, signExtendWord_bit _ _ _ h hi, lt]
    cases s <;> simp +decide [evalConstBinOp, h, lessWord] <;> grind
  · simp [evalConstBinOp, h]

theorem min_comm : CommutativeOp .min := fun a b w s p => (extrema_comm a b w s p).1
theorem max_comm : CommutativeOp .max := fun a b w s p => (extrema_comm a b w s p).2

/-! ## Data layout -/

/-- The scalar table and the storage table agree wherever both are defined. -/
def LayoutPrim.ofScalar : ScalarTy → LayoutPrim
  | .u8 => .u8 | .i8 => .i8 | .u16 => .u16 | .i16 => .i16 | .u32 => .u32 | .i32 => .i32
  | .u64 => .u64 | .i64 => .i64 | .bool => .bool | .f16 => .f16 | .f32 => .f32 | .f64 => .f64

theorem primSize_ofScalar (ty : ScalarTy) : primSize (.ofScalar ty) * 8 = storageBits ty := by
  cases ty <;> rfl

theorem primSize_pos (ty : LayoutPrim) (h : ty ≠ .void) : 0 < primSize ty := by
  cases ty <;> first | contradiction | decide

theorem primAlign_pow2 (ty : LayoutPrim) : ∃ k, primAlign ty = 2 ^ k := by
  cases ty <;> first
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩

theorem primAlign_dvd_size (ty : LayoutPrim) : primAlign ty ∣ primSize ty := by
  cases ty <;> decide

theorem handleAlign_pow2 (shape : HandleShape) : ∃ k, handleAlign shape = 2 ^ k := by
  cases shape <;> exact ⟨3, rfl⟩

theorem handleAlign_dvd_size (shape : HandleShape) : handleAlign shape ∣ handleSize shape := by
  cases shape <;> decide

theorem alignUp_ge (offset align : Nat) : offset ≤ alignUp offset align := by
  unfold alignUp
  split
  · exact Nat.le_refl _
  · dsimp only
    split
    · exact Nat.le_refl _
    · exact Nat.le_add_right _ _

theorem alignUp_dvd (offset align : Nat) (h : align ≠ 0) : align ∣ alignUp offset align := by
  unfold alignUp
  split
  · have : align = 1 := by omega
    exact this ▸ Nat.one_dvd _
  · dsimp only
    split
    · next hr => exact Nat.dvd_of_mod_eq_zero (by simpa using hr)
    · refine ⟨offset / align + 1, ?_⟩
      have hd := Nat.div_add_mod offset align
      have hl := Nat.mod_lt offset (Nat.pos_of_ne_zero h)
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- Padding is always shorter than the alignment. -/
theorem alignUp_lt (offset align : Nat) (h : align ≠ 0) : alignUp offset align < offset + align := by
  unfold alignUp
  split
  · omega
  · dsimp only
    split
    · omega
    · next hr =>
      have : offset % align ≠ 0 := by simpa using hr
      omega

/-- An aligned bound above offset is also above the result, so no smaller
    placement exists. -/
theorem alignUp_least (offset align bound : Nat) (hb : offset ≤ bound) (hd : align ∣ bound) :
    alignUp offset align ≤ bound := by
  by_cases h : align = 0
  · subst h
    simpa [alignUp] using hb
  · obtain ⟨a, ha⟩ := alignUp_dvd offset align h
    obtain ⟨b, hb'⟩ := hd
    have hlt := alignUp_lt offset align h
    rw [ha] at hlt ⊢
    rw [hb'] at hb ⊢
    apply Nat.mul_le_mul_left
    have : align * a < align * (b + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have := Nat.lt_of_mul_lt_mul_left this
    omega

theorem alignUp_packed (offset : Nat) : alignUp offset 1 = offset := by
  simp [alignUp]

theorem alignUp_of_dvd (offset align : Nat) (h : align ∣ offset) : alignUp offset align = offset :=
  Nat.le_antisymm (alignUp_least _ _ _ (Nat.le_refl _) h) (alignUp_ge _ _)

theorem alignUp_idempotent (offset align : Nat) :
    alignUp (alignUp offset align) align = alignUp offset align := by
  by_cases h : align = 0
  · simp [h, alignUp]
  · exact alignUp_of_dvd _ _ (alignUp_dvd _ _ h)

theorem alignUp_mono (a b align : Nat) (h : a ≤ b) : alignUp a align ≤ alignUp b align := by
  by_cases hz : align = 0
  · simpa [hz, alignUp] using h
  · exact alignUp_least _ _ _ (Nat.le_trans h (alignUp_ge _ _)) (alignUp_dvd _ _ hz)

/-- The usual closed form, for any positive alignment and so for each 2^k. -/
theorem alignUp_eq_div (offset align : Nat) (h : align ≠ 0) :
    alignUp offset align = align * ((offset + align - 1) / align) := by
  apply Nat.le_antisymm
  · apply alignUp_least _ _ _ _ (Nat.dvd_mul_right _ _)
    have hd := Nat.div_add_mod (offset + align - 1) align
    have hl := Nat.mod_lt (offset + align - 1) (Nat.pos_of_ne_zero h)
    omega
  · obtain ⟨a, ha⟩ := alignUp_dvd offset align h
    have hg := alignUp_ge offset align
    rw [ha] at hg ⊢
    apply Nat.mul_le_mul_left
    have : (offset + align - 1) / align < a + 1 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero h), Nat.add_mul, Nat.one_mul, Nat.mul_comm a]
      omega
    omega

theorem alignUp_pow2 (offset k : Nat) :
    alignUp offset (2 ^ k) = (offset + 2 ^ k - 1) / 2 ^ k * 2 ^ k := by
  rw [alignUp_eq_div _ _ (Nat.ne_of_gt (Nat.two_pow_pos k)), Nat.mul_comm]

/-- Blood stores sizes as u32 and computes them as u64. Neither the sum nor
    the product can wrap on any such inputs. -/
theorem alignUp_fits (offset align : Nat) (ho : offset < 2 ^ 32) (ha : align < 2 ^ 32) :
    alignUp offset align < 2 ^ 64 := by
  by_cases h : align = 0
  · rw [h]; simp [alignUp]; omega
  · have := alignUp_lt offset align h
    omega

theorem arraySize_fits (elemSize count : Nat) (he : elemSize < 2 ^ 32) (hc : count < 2 ^ 32) :
    elemSize * count < 2 ^ 64 ∧ arraySize elemSize count < 2 ^ 31 := by
  have := Nat.mul_lt_mul'' he hc
  unfold arraySize
  omega

theorem arraySize_exact (elemSize count : Nat) (h : elemSize * count < 2 ^ 31) :
    arraySize elemSize count = elemSize * count := by
  unfold arraySize; omega

theorem fieldAlign_ne_zero (align : Nat) (p : Bool) : fieldAlign align p ≠ 0 := by
  unfold fieldAlign
  split <;> simp_all

theorem fieldAlign_unpacked (align : Nat) (h : align ≠ 0) : fieldAlign align false = align := by
  simp [fieldAlign, h]

theorem nextFieldOffset_ge (offset align : Nat) (p : Bool) :
    offset ≤ nextFieldOffset offset align p := alignUp_ge _ _

theorem nextFieldOffset_dvd (offset align : Nat) (p : Bool) :
    fieldAlign align p ∣ nextFieldOffset offset align p :=
  alignUp_dvd _ _ (fieldAlign_ne_zero _ _)

theorem nextFieldOffset_packed (offset align : Nat) :
    nextFieldOffset offset align true = offset := by
  simp [nextFieldOffset, fieldAlign, alignUp]

theorem finishLayoutSize_ge (offset layoutAlign : Nat) (p : Bool) :
    offset ≤ finishLayoutSize offset layoutAlign p := by
  unfold finishLayoutSize
  split
  · exact Nat.le_refl _
  · exact alignUp_ge _ _

theorem finishLayoutSize_dvd (offset layoutAlign : Nat) (h : layoutAlign ≠ 0) :
    layoutAlign ∣ finishLayoutSize offset layoutAlign false := by
  simpa [finishLayoutSize] using alignUp_dvd offset layoutAlign h

theorem finishLayoutSize_packed (offset layoutAlign : Nat) :
    finishLayoutSize offset layoutAlign true = offset := rfl

/-- A whole layout, by folding exactly the functions that Blood calls. -/
structure LayoutField where
  size : Nat
  align : Nat

structure PlacedField where
  offset : Nat
  size : Nat
  align : Nat

def placeFields (p : Bool) : Nat → List LayoutField → List PlacedField
  | _, [] => []
  | offset, f :: fs =>
    let start := nextFieldOffset offset f.align p
    ⟨start, f.size, fieldAlign f.align p⟩ :: placeFields p (fieldEnd start f.size) fs

def fieldsEnd (p : Bool) : Nat → List LayoutField → Nat
  | offset, [] => offset
  | offset, f :: fs => fieldsEnd p (fieldEnd (nextFieldOffset offset f.align p) f.size) fs

def layoutAlign (p : Bool) (explicit : Nat) (fs : List LayoutField) : Nat :=
  fs.foldl (fun a f => finishLayoutAlign a f.align p) (max explicit 1)

def layoutSize (p : Bool) (explicit : Nat) (fs : List LayoutField) : Nat :=
  finishLayoutSize (fieldsEnd p 0 fs) (layoutAlign p explicit fs) p

theorem placeFields_length (p : Bool) (offset : Nat) (fs : List LayoutField) :
    (placeFields p offset fs).length = fs.length := by
  induction fs generalizing offset with
  | nil => rfl
  | cons f fs ih => simp [placeFields, ih]

theorem fieldsEnd_ge (p : Bool) (offset : Nat) (fs : List LayoutField) :
    offset ≤ fieldsEnd p offset fs := by
  induction fs generalizing offset with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    exact Nat.le_trans (Nat.le_trans (nextFieldOffset_ge _ _ _) (Nat.le_add_right _ _)) (ih _)

theorem placeFields_ge (p : Bool) (offset : Nat) (fs : List LayoutField) :
    ∀ q ∈ placeFields p offset fs, offset ≤ q.offset := by
  induction fs generalizing offset with
  | nil => simp [placeFields]
  | cons f fs ih =>
    intro q hq
    have hge := nextFieldOffset_ge offset f.align p
    simp only [placeFields, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hge
    · exact Nat.le_trans (Nat.le_trans hge (Nat.le_add_right _ _)) (ih _ q hq)

/-- Every offset is aligned. A packed field has alignment one. -/
theorem placeFields_aligned (p : Bool) (offset : Nat) (fs : List LayoutField) :
    ∀ q ∈ placeFields p offset fs, q.align ∣ q.offset := by
  induction fs generalizing offset with
  | nil => simp [placeFields]
  | cons f fs ih =>
    intro q hq
    simp only [placeFields, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact nextFieldOffset_dvd _ _ _
    · exact ih _ q hq

/-- Without packing the placed alignment is the declared one. -/
theorem placeFields_unpacked_align (offset : Nat) (fs : List LayoutField)
    (h : ∀ f ∈ fs, f.align ≠ 0) :
    (placeFields false offset fs).map (·.align) = fs.map (·.align) := by
  induction fs generalizing offset with
  | nil => rfl
  | cons f fs ih =>
    simp only [placeFields, List.map_cons, fieldAlign_unpacked _ (h f List.mem_cons_self)]
    rw [ih _ fun g hg => h g (List.mem_cons_of_mem _ hg)]

/-- Each field ends at or before every later one, so none overlap. -/
theorem placeFields_disjoint (p : Bool) (offset : Nat) (fs : List LayoutField) :
    (placeFields p offset fs).Pairwise (fun a b => a.offset + a.size ≤ b.offset) := by
  induction fs generalizing offset with
  | nil => exact .nil
  | cons f fs ih => exact .cons (placeFields_ge p _ fs) (ih _)

theorem placeFields_end (p : Bool) (offset : Nat) (fs : List LayoutField) :
    ∀ q ∈ placeFields p offset fs, q.offset + q.size ≤ fieldsEnd p offset fs := by
  induction fs generalizing offset with
  | nil => simp [placeFields]
  | cons f fs ih =>
    intro q hq
    simp only [placeFields, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact fieldsEnd_ge p _ fs
    · exact ih _ q hq

/-- The final size covers every field, packed or not. -/
theorem layoutSize_covers (p : Bool) (explicit : Nat) (fs : List LayoutField) :
    ∀ q ∈ placeFields p 0 fs, q.offset + q.size ≤ layoutSize p explicit fs :=
  fun q hq => Nat.le_trans (placeFields_end p 0 fs q hq) (finishLayoutSize_ge _ _ _)

private theorem foldAlign_ge (p : Bool) (fs : List LayoutField) (a : Nat) :
    a ≤ fs.foldl (fun a f => finishLayoutAlign a f.align p) a ∧
    ∀ f ∈ fs, fieldAlign f.align p ≤ fs.foldl (fun a f => finishLayoutAlign a f.align p) a := by
  induction fs generalizing a with
  | nil => simp
  | cons f fs ih =>
    have h := ih (finishLayoutAlign a f.align p)
    have hs : a ≤ finishLayoutAlign a f.align p ∧ fieldAlign f.align p ≤ finishLayoutAlign a f.align p := by
      unfold finishLayoutAlign; omega
    refine ⟨Nat.le_trans hs.1 h.1, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Nat.le_trans hs.2 h.1
    · exact h.2 g hg

theorem layoutAlign_ge_explicit (p : Bool) (explicit : Nat) (fs : List LayoutField) :
    explicit ≤ layoutAlign p explicit fs :=
  Nat.le_trans (Nat.le_max_left _ _) (foldAlign_ge p fs _).1

theorem layoutAlign_ne_zero (p : Bool) (explicit : Nat) (fs : List LayoutField) :
    layoutAlign p explicit fs ≠ 0 := by
  have : max explicit 1 ≤ layoutAlign p explicit fs := (foldAlign_ge p fs _).1
  omega

theorem layoutAlign_ge_field (p : Bool) (explicit : Nat) (fs : List LayoutField) :
    ∀ f ∈ fs, fieldAlign f.align p ≤ layoutAlign p explicit fs := (foldAlign_ge p fs _).2

/-- Array elements of an unpacked layout therefore all start aligned. -/
theorem layoutSize_dvd (explicit : Nat) (fs : List LayoutField) :
    layoutAlign false explicit fs ∣ layoutSize false explicit fs :=
  finishLayoutSize_dvd _ _ (layoutAlign_ne_zero _ _ _)

private theorem pow2_max (a b : Nat) (ha : ∃ k, a = 2 ^ k) (hb : ∃ k, b = 2 ^ k) :
    ∃ k, max a b = 2 ^ k := by
  rcases Nat.le_total a b with h | h
  · rwa [Nat.max_eq_right h]
  · rwa [Nat.max_eq_left h]

private theorem pow2_dvd (a b : Nat) (ha : ∃ k, a = 2 ^ k) (hb : ∃ k, b = 2 ^ k) (h : a ≤ b) :
    a ∣ b := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp h)

private theorem fieldAlign_pow2 (align : Nat) (p : Bool) (h : ∃ k, align = 2 ^ k) :
    ∃ k, fieldAlign align p = 2 ^ k := by
  unfold fieldAlign
  split
  · exact ⟨0, rfl⟩
  · exact h

theorem layoutAlign_pow2 (p : Bool) (explicit : Nat) (fs : List LayoutField)
    (he : ∃ k, explicit = 2 ^ k) (hf : ∀ f ∈ fs, ∃ k, f.align = 2 ^ k) :
    ∃ k, layoutAlign p explicit fs = 2 ^ k := by
  unfold layoutAlign
  have h0 := pow2_max explicit 1 he ⟨0, rfl⟩
  revert h0
  generalize max explicit 1 = a
  intro h0
  induction fs generalizing a with
  | nil => exact h0
  | cons f fs ih =>
    exact ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)) _
      (pow2_max _ _ (pow2_max _ _ h0 ⟨0, rfl⟩) (fieldAlign_pow2 _ _ (hf f List.mem_cons_self)))

/-- With power-of-two alignments, a base aligned for the layout aligns every
    field, so all field addresses are aligned and not only their offsets. -/
theorem layout_field_address_aligned (p : Bool) (explicit base : Nat) (fs : List LayoutField)
    (he : ∃ k, explicit = 2 ^ k) (hf : ∀ f ∈ fs, ∃ k, f.align = 2 ^ k)
    (hb : layoutAlign p explicit fs ∣ base) :
    ∀ q ∈ placeFields p 0 fs, q.align ∣ base + q.offset := by
  intro q hq
  refine Nat.dvd_add (Nat.dvd_trans ?_ hb) (placeFields_aligned p 0 fs q hq)
  have hmem : ∀ (o : Nat) (gs : List LayoutField), q ∈ placeFields p o gs →
      ∃ f ∈ gs, q.align = fieldAlign f.align p := by
    intro o gs
    induction gs generalizing o with
    | nil => simp [placeFields]
    | cons g gs ih =>
      intro h
      simp only [placeFields, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨g, List.mem_cons_self, rfl⟩
      · obtain ⟨f, hm, ha⟩ := ih _ h
        exact ⟨f, List.mem_cons_of_mem _ hm, ha⟩
  obtain ⟨f, hm, ha⟩ := hmem _ _ hq
  rw [ha]
  exact pow2_dvd _ _ (fieldAlign_pow2 _ _ (hf f hm)) (layoutAlign_pow2 p explicit fs he hf)
    (layoutAlign_ge_field p explicit fs f hm)

/-- A packed layout is exactly the sum of its fields, even with align(N). -/
theorem layoutSize_packed (explicit : Nat) (fs : List LayoutField) :
    layoutSize true explicit fs = (fs.map (·.size)).sum := by
  have h : ∀ (o : Nat) (gs : List LayoutField), fieldsEnd true o gs = o + (gs.map (·.size)).sum := by
    intro o gs
    induction gs generalizing o with
    | nil => simp [fieldsEnd]
    | cons g gs ih => simp [fieldsEnd, fieldEnd, nextFieldOffset_packed, ih, Nat.add_assoc]
  simp [layoutSize, finishLayoutSize_packed, h]

end MallowCert.Lang
