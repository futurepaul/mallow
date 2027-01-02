import Std

/-! Executable binary interchange semantics. The only precision limits are the
destination format and the explicitly selected rounding operation. Profiles
describe instruction choices in tests/ieee754_golden, including implementation
choices where the ISA permits several NaN results. -/

namespace MallowCert.Core.Ieee754

inductive FpFormat where
  | binary32 | binary64
  deriving BEq, DecidableEq, Repr

open FpFormat

inductive RoundMode where
  | rne | rtz | rdn | rup
  deriving BEq, Repr

inductive NanRule where
  | firstQuiet | arm | canonical | ptx
  deriving BEq

inductive MinMaxRule where
  | x86Second | arm64Fmin | arm64FminNum | wasmMinMax | ptx
  deriving BEq

inductive IntRule where
  | indefinite | saturate | ptx
  deriving BEq

structure FpProfile where
  nanRule : NanRule
  minMaxRule : MinMaxRule
  intRule : IntRule
  ftz : Bool := false
  daz : Bool := false
  tininessBefore : Bool := false

-- Arithmetic NaNs / min-max / truncations / subnormal control.
def x86SseProfile : FpProfile :=
  { nanRule := .firstQuiet, minMaxRule := .x86Second, intRule := .indefinite }

def arm64DefaultProfile : FpProfile :=
  { nanRule := .arm, minMaxRule := .arm64Fmin, intRule := .saturate, tininessBefore := true }

def arm64MinNumProfile := { arm64DefaultProfile with minMaxRule := .arm64FminNum }
def arm64DnProfile := { arm64DefaultProfile with nanRule := .canonical }

-- Node Liftoff on x86. WebAssembly has no scalar FMA. See README for the scope.
def wasm32Profile : FpProfile :=
  { nanRule := .firstQuiet, minMaxRule := .wasmMinMax, intRule := .saturate }

def ptxRnProfile : FpProfile :=
  { nanRule := .ptx, minMaxRule := .ptx, intRule := .ptx }

def ptxFtzProfile := { ptxRnProfile with ftz := true, daz := true }

structure Fields where
  sign : Bool
  exponent : Nat
  significand : Nat
  deriving Repr

/-- Exact value (-1)^sign * mantissa * 2^exp. Zero retains its sign. -/
structure Scaled where
  sign : Bool
  mantissa : Nat
  exp : Int
  deriving Repr

namespace FpFormat
variable (f : FpFormat)

abbrev expBits := match f with | binary32 => 8 | binary64 => 11
abbrev sigBits := match f with | binary32 => 23 | binary64 => 52
def bias : Nat := 2^(f.expBits - 1) - 1
abbrev width := f.expBits + f.sigBits + 1
abbrev Bits := BitVec f.width
def base : Nat := 2^f.sigBits
def top : Nat := 2^f.expBits - 1
def signBit := (f.top + 1) * f.base

def sign (x : f.Bits) : Bool := decide (f.signBit ≤ x.toNat)
def magnitude (x : f.Bits) := x.toNat % f.signBit
def exponent (x : f.Bits) := f.magnitude x / f.base
def significand (x : f.Bits) := f.magnitude x % f.base
def unpack (x : f.Bits) : Fields := ⟨f.sign x, f.exponent x, f.significand x⟩

def signed (s : Bool) (mag : Nat) : f.Bits :=
  BitVec.ofNat f.width ((if s then f.signBit else 0) + mag)

def pack (v : Fields) := f.signed v.sign (v.exponent * f.base + v.significand)
def zero (s : Bool) := f.signed s 0
def inf (s : Bool) := f.signed s (f.top * f.base)
def isZero (x : f.Bits) := f.magnitude x == 0
def isSubnormal (x : f.Bits) := f.exponent x == 0 && !f.isZero x
def isNormal (x : f.Bits) := f.exponent x != 0 && f.exponent x != f.top
def isFinite (x : f.Bits) := f.exponent x != f.top
def isInf (x : f.Bits) := f.magnitude x == f.top * f.base
def isNaN (x : f.Bits) := decide (f.top * f.base < f.magnitude x)
def isQNaN (x : f.Bits) := f.isNaN x && decide (f.base / 2 ≤ f.significand x)
def isSNaN (x : f.Bits) := f.isNaN x && !f.isQNaN x

def quiet (s : Bool) (payload : Nat) :=
  f.signed s (f.top * f.base + f.base / 2 + payload % (f.base / 2))

def topPayload := f.base - 1
def canonicalNaN := f.quiet false 0

def neg (x : f.Bits) := x ^^^ BitVec.ofNat f.width f.signBit
def abs (x : f.Bits) := x &&& ~~~(BitVec.ofNat f.width f.signBit)

theorem neg_involutive (x : f.Bits) : f.neg (f.neg x) = x := by
  simp [neg, BitVec.xor_assoc]

theorem abs_idempotent (x : f.Bits) : f.abs (f.abs x) = f.abs x := by
  simp [abs, BitVec.and_assoc]

theorem abs_neg (x : f.Bits) : f.abs (f.neg x) = f.abs x := by
  ext i
  simp [abs, neg]
  cases (BitVec.ofNat f.width f.signBit)[i] <;> simp

theorem pack_unpack (x : f.Bits) : f.pack (f.unpack x) = x := by
  apply BitVec.eq_of_toNat_eq
  have h := x.isLt
  unfold pack unpack signed sign exponent significand magnitude
  rw [BitVec.toNat_ofNat]
  generalize x.toNat = n at h ⊢
  simp only [Nat.div_add_mod', decide_eq_true_eq]
  split <;> cases f <;>
    simp [signBit, width, base, top, expBits, sigBits] at * <;> omega

theorem quiet_isNaN (s : Bool) (n : Nat) : f.isNaN (f.quiet s n) = true := by
  cases f <;> cases s <;>
    simp [quiet, signed, isNaN, magnitude, signBit, width, base, top, expBits, sigBits] <;> omega

private def scaled (x : f.Bits) : Scaled :=
  let v := f.unpack x
  ⟨v.sign, v.significand + (if v.exponent == 0 then 0 else f.base),
   (Nat.max 1 v.exponent : Nat) - (f.bias : Int) - f.sigBits⟩

def decode (x : f.Bits) : Option Scaled :=
  if f.isFinite x then some (f.scaled x) else none

private def flush (enabled : Bool) (x : f.Bits) :=
  if enabled && f.isSubnormal x then f.zero (f.sign x) else x

private def input (p : FpProfile) := f.flush (p.daz && (p.nanRule != .ptx || f == binary32))
private def output (p : FpProfile) := f.flush (p.ftz && (p.nanRule != .ptx || f == binary32))

/-- PTX floating neg/abs can quiet NaNs. Use neg/abs for bitwise sign edits. -/
private def unary (p : FpProfile) (op : f.Bits → f.Bits) (x : f.Bits) :=
  let a := f.input p x
  if p.nanRule == .ptx && f.isNaN a then
    if f == binary32 then f.quiet false f.topPayload else f.quiet (f.sign a) (f.significand a)
  else f.output p (op a)

def negOp (p : FpProfile) := f.unary p f.neg
def absOp (p : FpProfile) := f.unary p f.abs

structure Rounded where
  bits : f.Bits
  inexact : Bool
  overflow : Bool
  underflow : Bool
  underflowBefore : Bool

private def exactResult (x : f.Bits) : f.Rounded := ⟨x, false, false, false, false⟩

-- PTX also flushes tiny, inexact values that encode as the smallest
-- normal after rounding at the subnormal quantum.
private def writeResult (p : FpProfile) (r : f.Rounded) :=
  if p.ftz && p.nanRule == .ptx && f == binary32 && r.underflow then
    f.zero (f.sign r.bits)
  else f.output p r.bits

private def away (m : RoundMode) (s : Bool) :=
  (m == .rup && !s) || (m == .rdn && s)

/-- Shift to the target quantum. sticky records a nonzero tail below bit 0.
Division and square root supply at least two extra bits when it is set. -/
private def quantize (m : RoundMode) (v : Scaled) (q : Int) (sticky : Bool) :=
  let d := 2^(q - v.exp).toNat
  let n := v.mantissa <<< (v.exp - q).toNat
  let k := n / d
  let r := n % d
  let lost := sticky || r != 0
  let up := if m == .rne then
      2*r > d || (2*r == d && (sticky || k % 2 == 1))
    else lost && away m v.sign
  (k + up.toNat, lost)

/-- Tininess after rounding uses precision rounding with unbounded exponent,
then the final encoding rounds the original value once with a minimum quantum. -/
private def roundTail (m : RoundMode) (v : Scaled) (sticky : Bool) : f.Rounded :=
  if v.mantissa == 0 then f.exactResult (f.zero v.sign) else
  let e := v.exp + v.mantissa.log2
  let emin := 1 - (f.bias : Int)
  let normal := max emin e
  let (k, lost) := quantize m v (normal - f.sigBits) sticky
  let mag := (normal - emin).toNat * f.base + k
  let limit := f.top * f.base
  if mag ≥ limit then
    ⟨f.signed v.sign (if m == .rne || away m v.sign then limit else limit-1), true, true, false, false⟩
  else
    let tiny := e < emin && (e+1 < emin || (quantize m v (e - f.sigBits) sticky).1 < 2*f.base)
    ⟨f.signed v.sign mag, lost, false, lost && tiny, lost && e < emin⟩

def round (m : RoundMode) (v : Scaled) := f.roundTail m v false

private def sum (m : RoundMode) (a b : Scaled) : Scaled :=
  let e := min a.exp b.exp
  let align := fun (v : Scaled) =>
    let n : Int := Int.ofNat (v.mantissa <<< (v.exp - e).toNat)
    if v.sign then -n else n
  let n := align a + align b
  let s := if n == 0 then (if a.sign == b.sign then a.sign else m == .rdn) else decide (n < 0)
  ⟨s, n.natAbs, e⟩

private def product (a b : Scaled) : Scaled :=
  ⟨a.sign != b.sign, a.mantissa * b.mantissa, a.exp + b.exp⟩

private def quotient (m : RoundMode) (a b : Scaled) :=
  let shift := 2*f.sigBits + 4
  let n := a.mantissa <<< shift
  f.roundTail m ⟨a.sign != b.sign, n / b.mantissa, a.exp - b.exp - shift⟩ (n % b.mantissa != 0)

private def root (m : RoundMode) (a : Scaled) :=
  let shift := f.sigBits + 3
  let n := a.mantissa <<< (2*shift + (a.exp % 2).toNat)
  let k := Nat.sqrt n
  f.roundTail m ⟨false, k, a.exp / 2 - shift⟩ (k*k != n)

inductive Op where
  | add | sub | mul | div | sqrt | fma
  deriving BEq

private def badProduct (a b : f.Bits) :=
  (f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)

/-- none means invalid operation or NaN operand. The sign of an input NaN
must be read before subtraction flips the second operand. -/
private def arithmetic (op : Op) (m : RoundMode) (x y z : f.Bits) : Option f.Rounded :=
  if f.isNaN x || (op != .sqrt && f.isNaN y) || (op == Op.fma && f.isNaN z) then none else
  let a := f.scaled x
  let b := f.scaled y
  let c := f.scaled z
  let s := a.sign != b.sign
  match op with
  | .add | .sub =>
    let t := b.sign != (op == .sub)
    if f.isInf x && f.isInf y && a.sign != t then none
    else if f.isInf x then some (f.exactResult x)
    else if f.isInf y then some (f.exactResult (f.inf t))
    else some (f.round m (sum m a { b with sign := t }))
  | .mul =>
    if f.badProduct x y then none
    else if f.isInf x || f.isInf y then some (f.exactResult (f.inf s))
    else some (f.round m (product a b))
  | .div =>
    if (f.isZero x && f.isZero y) || (f.isInf x && f.isInf y) then none
    else if f.isInf x || f.isZero y then some (f.exactResult (f.inf s))
    else if f.isZero x || f.isInf y then some (f.exactResult (f.zero s))
    else some (f.quotient m a b)
  | .sqrt =>
    if f.isZero x then some (f.exactResult x)
    else if a.sign then none
    else if f.isInf x then some (f.exactResult x)
    else some (f.root m a)
  | .fma =>
    if f.badProduct x y then none
    else if f.isInf x || f.isInf y then
      if f.isInf z && s != c.sign then none else some (f.exactResult (f.inf s))
    else if f.isInf z then some (f.exactResult z)
    else some (f.round m (sum m (product a b) c))

/-- IEEE underflow status for multiplication with gradual underflow. -/
def mulUnderflow (p : FpProfile) (m : RoundMode) (x y : f.Bits) :=
  match f.arithmetic .mul m (f.input p x) (f.input p y) 0 with
  | some r => if p.tininessBefore then r.underflowBefore else r.underflow
  | none => false

private def propagate (xs : List f.Bits) (negative : Bool) :=
  match xs.find? f.isNaN with
  | some x => f.quiet (f.sign x) (f.significand x)
  | none => f.quiet negative 0

private def nanResult (rule : NanRule) (op : Op) (x y z : f.Bits) :=
  let args := if op == .sqrt then [x] else if op == Op.fma then [x,y,z] else [x,y]
  match rule with
  | .firstQuiet => f.propagate args true
  | .canonical => f.canonicalNaN
  | .arm =>
    let order := if op == Op.fma then [z,x,y] else args
    match order.find? f.isSNaN with
    | some a => f.quiet (f.sign a) (f.significand a)
    | none =>
      if op == Op.fma && f.badProduct x y then f.canonicalNaN
      else f.propagate order false
  | .ptx =>
    if f == binary32 then f.quiet false f.topPayload
    else f.propagate (match op with
      | .sqrt => [x]
      | .div => [x,y]
      | .fma => [y,z,x]
      | _ => [y,x]) true

private def finish (p : FpProfile) (op : Op) (x y z : f.Bits) (v : Option f.Rounded) :=
  match v with
  | some r => f.writeResult p r
  | none => f.nanResult p.nanRule op x y z

def eval (p : FpProfile) (op : Op) (m : RoundMode) (a b c : f.Bits) :=
  let x := f.input p a
  let y := f.input p b
  let z := f.input p c
  f.finish p op x y z (f.arithmetic op m x y z)

def add (p : FpProfile) (m : RoundMode) (x y : f.Bits) := f.eval p .add m x y 0
def sub (p : FpProfile) (m : RoundMode) (x y : f.Bits) := f.eval p .sub m x y 0
def mul (p : FpProfile) (m : RoundMode) (x y : f.Bits) := f.eval p .mul m x y 0
def div (p : FpProfile) (m : RoundMode) (x y : f.Bits) := f.eval p .div m x y 0
def sqrt (p : FpProfile) (m : RoundMode) (x : f.Bits) := f.eval p .sqrt m x 0 0
def fma (p : FpProfile) (m : RoundMode) (x y z : f.Bits) := f.eval p .fma m x y z

/-- Equality of all four modeled outputs, including sign and payload bits. -/
def Agree (g : FpProfile → f.Bits) : Prop :=
  g x86SseProfile = g arm64DefaultProfile ∧ g x86SseProfile = g wasm32Profile ∧
  g x86SseProfile = g ptxRnProfile

private theorem propagate_nan (xs : List f.Bits) (s : Bool) :
    f.isNaN (f.propagate xs s) = true := by
  unfold propagate
  split <;> apply quiet_isNaN

theorem eval_agree (op : Op) (m : RoundMode) (x y z : f.Bits)
    (h : f.isNaN (f.eval x86SseProfile op m x y z) = false) :
    f.Agree (fun p => f.eval p op m x y z) := by
  change f.isNaN (f.finish x86SseProfile op x y z (f.arithmetic op m x y z)) = false at h
  simp only [Agree, eval, input, x86SseProfile, arm64DefaultProfile, wasm32Profile,
    ptxRnProfile, Bool.false_and, flush, Bool.false_eq_true, ↓reduceIte]
  cases hv : f.arithmetic op m x y z with
  | some => exact ⟨rfl, rfl, rfl⟩
  | none =>
    rw [hv] at h
    simp [finish, x86SseProfile, nanResult, propagate_nan] at h

theorem add_agree (m : RoundMode) (x y : f.Bits)
    (h : f.isNaN (f.add x86SseProfile m x y) = false) :
    f.Agree (fun p => f.add p m x y) :=
  f.eval_agree .add m x y 0 h

theorem sub_agree (m : RoundMode) (x y : f.Bits)
    (h : f.isNaN (f.sub x86SseProfile m x y) = false) :
    f.Agree (fun p => f.sub p m x y) :=
  f.eval_agree .sub m x y 0 h

theorem mul_agree (m : RoundMode) (x y : f.Bits)
    (h : f.isNaN (f.mul x86SseProfile m x y) = false) :
    f.Agree (fun p => f.mul p m x y) :=
  f.eval_agree .mul m x y 0 h

theorem div_agree (m : RoundMode) (x y : f.Bits)
    (h : f.isNaN (f.div x86SseProfile m x y) = false) :
    f.Agree (fun p => f.div p m x y) :=
  f.eval_agree .div m x y 0 h

theorem sqrt_agree (m : RoundMode) (x : f.Bits)
    (h : f.isNaN (f.sqrt x86SseProfile m x) = false) :
    f.Agree (fun p => f.sqrt p m x) :=
  f.eval_agree .sqrt m x 0 0 h

theorem fma_agree (m : RoundMode) (x y z : f.Bits)
    (h : f.isNaN (f.fma x86SseProfile m x y z) = false) :
    f.Agree (fun p => f.fma p m x y z) :=
  f.eval_agree .fma m x y z h

private def less (x y : f.Bits) :=
  if f.isZero x && f.isZero y then false
  else if f.sign x != f.sign y then f.sign x
  else if f.sign x then decide (y.toNat < x.toNat) else decide (x.toNat < y.toNat)

def cmpUnordered (_p : FpProfile) (x y : f.Bits) := f.isNaN x || f.isNaN y

def cmpEq (p : FpProfile) (a b : f.Bits) :=
  let x := f.input p a
  let y := f.input p b
  !f.cmpUnordered p x y && (x == y || (f.isZero x && f.isZero y))

def cmpLt (p : FpProfile) (x y : f.Bits) :=
  !f.cmpUnordered p x y && f.less (f.input p x) (f.input p y)

def cmpLe (p : FpProfile) (x y : f.Bits) := f.cmpEq p x y || f.cmpLt p x y

private def unorderedExtremum (p : FpProfile) (x y : f.Bits) :=
  match p.minMaxRule with
  | .x86Second => y
  | .wasmMinMax => f.quiet true 0
  | .arm64Fmin => f.nanResult p.nanRule .add x y 0
  | .arm64FminNum | .ptx =>
    if (f.isNaN x && f.isNaN y) ||
        (p.minMaxRule == MinMaxRule.arm64FminNum && (f.isSNaN x || f.isSNaN y)) then
      f.nanResult p.nanRule .add x y 0
    else if f.isNaN x then y else x

def extremum (p : FpProfile) (hi : Bool) (a b : f.Bits) :=
  let x := f.input p a
  let y := f.input p b
  if f.isNaN x || f.isNaN y then f.unorderedExtremum p x y
  else if f.isZero x && f.isZero y then
    if p.minMaxRule == .x86Second then y else if f.sign x != hi then x else y
  else if f.less x y != hi then x else y

def min (p : FpProfile) := f.extremum p false
def max (p : FpProfile) := f.extremum p true

/-- With ordered operands, disagreement occurs exactly when the zero tie
would choose the first operand and the two encodings differ. -/
theorem extremum_agree_iff (hi : Bool) (x y : f.Bits)
    (hx : f.isNaN x = false) (hy : f.isNaN y = false) :
    f.Agree (fun p => f.extremum p hi x y) ↔
      ((f.isZero x && f.isZero y) = true → f.sign x ≠ hi → y = x) := by
  simp +decide [Agree, extremum, input, flush, x86SseProfile, arm64DefaultProfile,
    wasm32Profile, ptxRnProfile, hx, hy]
  split <;> simp_all

theorem min_max_agree_iff (x y : f.Bits) (hx : f.isNaN x = false) (hy : f.isNaN y = false) :
    (f.Agree (fun p => f.min p x y) ∧ f.Agree (fun p => f.max p x y)) ↔
      ((f.isZero x && f.isZero y) = true → x = y) := by
  unfold min max
  rw [extremum_agree_iff f false x y hx hy, extremum_agree_iff f true x y hx hy]
  cases f.sign x <;> simp [@eq_comm _ y x]

theorem min_agree (x y : f.Bits) (hx : f.isNaN x = false) (hy : f.isNaN y = false)
    (hz : ¬ (f.isZero x = true ∧ f.isZero y = true)) :
    f.Agree (fun p => f.min p x y) :=
  (f.extremum_agree_iff false x y hx hy).mpr (by simp [hz])

theorem max_agree (x y : f.Bits) (hx : f.isNaN x = false) (hy : f.isNaN y = false)
    (hz : ¬ (f.isZero x = true ∧ f.isZero y = true)) :
    f.Agree (fun p => f.max p x y) :=
  (f.extremum_agree_iff true x y hx hy).mpr (by simp [hz])

def convert (g : FpFormat) (p : FpProfile) (m : RoundMode) (a : f.Bits) : g.Bits :=
  let x := f.input p a
  if f.isNaN x then
    if p.nanRule == .canonical then g.canonicalNaN
    else if p.nanRule == .ptx && p.daz && f == binary32 then
      g.quiet false (f.topPayload <<< (g.sigBits-f.sigBits))
    else g.quiet (f.sign x) ((f.significand x <<< (g.sigBits-f.sigBits)) >>> (f.sigBits-g.sigBits))
  else if f.isInf x then g.inf (f.sign x)
  else g.writeResult p (g.round m (f.scaled x))

def fromInt (m : RoundMode) (n : Int) :=
  (f.round m ⟨decide (n < 0), n.natAbs, 0⟩).bits

/-- Mallow's SSE2 lowering uses signed CVTT for both unsigned destinations.
For u32 the final BitVec keeps the low word of the i64 result. For u64 an
ordered x ≥ 2^63 selects CVTT(x - 2^63) with its high bit flipped. The
subtraction is exact below 2^64, and above that range CVTT is indefinite.
Adding 2^63 flips the bit in both cases (nonnegative result or signed min). -/
private def x86Trunc (w : Nat) (isSigned : Bool) (x : f.Bits) (n : Int) : Int :=
  let bound : Int := if isSigned then 2^(w-1) else 2^63
  let cvtt := fun (m : Int) =>
    if !f.isFinite x || m < -bound || m ≥ bound then -bound else m
  if !isSigned && w == 64 && !f.isNaN x && !f.sign x && (f.isInf x || n ≥ bound) then
    cvtt (n - bound) + bound
  else cvtt n

/-- Truncate toward zero. ARM and Wasm trunc_sat clamp, NaN → 0.
PTX clamps but has width-dependent NaN sentinels. -/
def trunc (p : FpProfile) (w : Nat) (isSigned : Bool) (a : f.Bits) : BitVec w :=
  let x := f.input p a
  let v := f.scaled x
  let mag := (v.mantissa <<< v.exp.toNat) >>> (-v.exp).toNat
  let n := if v.sign then -(mag : Int) else (mag : Int)
  let bound : Int := 2^(w - isSigned.toNat)
  let lo := if isSigned then -bound else 0
  let hi := bound - 1
  let val := match p.intRule with
    | .indefinite => f.x86Trunc w isSigned x n
    | .saturate | .ptx =>
      if f.isNaN x then
        if p.intRule == .saturate || (w == 32 && f == binary32) then 0 else 2^(w-1)
      else if f.isInf x || n < lo || n > hi then
        if v.sign then lo else hi
      else n
  BitVec.ofInt w val

end FpFormat

def f32ToF64 (p : FpProfile) := binary32.convert binary64 p .rne
def f64ToF32 (p : FpProfile) (m : RoundMode) := binary64.convert binary32 p m
def i32ToF32 (m : RoundMode) (x : BitVec 32) := binary32.fromInt m x.toInt
def f32ToI32 (p : FpProfile) := binary32.trunc p 32 true
def u32ToF32 (m : RoundMode) (x : BitVec 32) := binary32.fromInt m x.toNat
def f32ToU32 (p : FpProfile) := binary32.trunc p 32 false
def i64ToF32 (m : RoundMode) (x : BitVec 64) := binary32.fromInt m x.toInt
def f32ToI64 (p : FpProfile) := binary32.trunc p 64 true
def u64ToF32 (m : RoundMode) (x : BitVec 64) := binary32.fromInt m x.toNat
def f32ToU64 (p : FpProfile) := binary32.trunc p 64 false
def i32ToF64 (m : RoundMode) (x : BitVec 32) := binary64.fromInt m x.toInt
def f64ToI32 (p : FpProfile) := binary64.trunc p 32 true
def u32ToF64 (m : RoundMode) (x : BitVec 32) := binary64.fromInt m x.toNat
def f64ToU32 (p : FpProfile) := binary64.trunc p 32 false
def i64ToF64 (m : RoundMode) (x : BitVec 64) := binary64.fromInt m x.toInt
def f64ToI64 (p : FpProfile) := binary64.trunc p 64 true
def u64ToF64 (m : RoundMode) (x : BitVec 64) := binary64.fromInt m x.toNat
def f64ToU64 (p : FpProfile) := binary64.trunc p 64 false

/-- First Horner step in pkg/cinema/cinema_base.mlw, for x = f32(23/255).
The two binary32 encodings differ by one unit in the last place. -/
theorem cinema_fma_one_ulp :
    let a : BitVec 32 := 0xbd9362d4
    let x := binary32.div x86SseProfile .rne (binary32.fromInt .rne 23) (binary32.fromInt .rne 255)
    let b := binary32.sqrt x86SseProfile .rne (binary32.sqrt x86SseProfile .rne x)
    let c : BitVec 32 := 0x3ec0aef6
    let fused := binary32.fma x86SseProfile .rne a b c
    let separate := binary32.add x86SseProfile .rne (binary32.mul x86SseProfile .rne a b) c
    fused = 0x3eac7da5 ∧ separate = 0x3eac7da4 ∧ fused ≠ separate := by
  decide +kernel

theorem min_signed_zero_diverges :
    binary32.min x86SseProfile 0x80000000 0 ≠ binary32.min arm64DefaultProfile 0x80000000 0 := by
  decide +kernel

theorem max_signed_zero_diverges :
    binary32.max x86SseProfile 0 0x80000000 ≠ binary32.max arm64DefaultProfile 0 0x80000000 := by
  decide +kernel

theorem nan_payload_diverges :
    binary64.add x86SseProfile .rne 0x7ff8000000000001 0x7ff0000000000002 ≠
    binary64.add arm64DefaultProfile .rne 0x7ff8000000000001 0x7ff0000000000002 := by
  decide +kernel

theorem invalid_diverges :
    binary32.div x86SseProfile .rne 0 0 ≠ binary32.div arm64DefaultProfile .rne 0 0 := by
  decide +kernel

theorem ptx_subnormal_diverges :
    binary32.mul ptxRnProfile .rne 0x00800000 0x3f000000 ≠
    binary32.mul ptxFtzProfile .rne 0x00800000 0x3f000000 := by
  decide +kernel

end MallowCert.Core.Ieee754
