import MallowCert.Core.Ieee754

/-! Scalar WebAssembly instructions. Floating values are interchange bits, including
signed zeros and NaN payloads. Arithmetic follows the project's wasm32 profile. -/
namespace MallowCert.Wasm.Import
open Core.Ieee754 Core.Ieee754.FpFormat

inductive Ty where
  | i32 | i64 | f32 | f64
  deriving BEq, Repr, DecidableEq

inductive Val where
  | i32 (bits : BitVec 32)
  | i64 (bits : BitVec 64)
  | f32 (bits : BitVec 32)
  | f64 (bits : BitVec 64)
  deriving BEq, Repr, DecidableEq

def Val.ty : Val → Ty
  | .i32 _ => .i32 | .i64 _ => .i64 | .f32 _ => .f32 | .f64 _ => .f64

def Val.nat : Val → Nat
  | .i32 x | .f32 x => x.toNat
  | .i64 x | .f64 x => x.toNat

def Ty.val (t : Ty) (n : Nat) : Val :=
  match t with
  | .i32 => .i32 (BitVec.ofNat 32 n) | .i64 => .i64 (BitVec.ofNat 64 n)
  | .f32 => .f32 (BitVec.ofNat 32 n) | .f64 => .f64 (BitVec.ofNat 64 n)

def truth (b : Bool) := Val.i32 (if b then 1 else 0)

private def intCmp (op : Nat) (x y : BitVec w) : Bool :=
  match op with
  | 0 => x == y | 1 => x != y
  | 2 => x.slt y | 3 => x.ult y | 4 => y.slt x | 5 => y.ult x
  | 6 => x.sle y | 7 => x.ule y | 8 => y.sle x | _ => y.ule x

private def count (op : Nat) (x : BitVec w) :=
  match op with
  | 0 => x.clzFast | 1 => x.ctz | _ => x.cpop

private def intBin (op : Nat) (x y : BitVec w) : Option (BitVec w) :=
  match op with
  | 0 => some (x + y) | 1 => some (x - y) | 2 => some (x * y)
  | 3 => if y == 0 || x.sdivOverflow y then none else some (x.sdiv y)
  | 4 => if y == 0 then none else some (x / y)
  | 5 => if y == 0 then none else some (x.srem y)
  | 6 => if y == 0 then none else some (x % y)
  | 7 => some (x &&& y) | 8 => some (x ||| y) | 9 => some (x ^^^ y)
  | 10 => some (x <<< (y.toNat % w)) | 11 => some (x.sshiftRight (y.toNat % w))
  | 12 => some (x >>> (y.toNat % w)) | 13 => some (x.rotateLeft y.toNat)
  | _ => some (x.rotateRight y.toNat)

private def floatCmp (f : FpFormat) (op : Nat) (x y : f.Bits) :=
  let p := wasm32Profile
  match op with
  | 0 => f.cmpEq p x y | 1 => !f.cmpEq p x y
  | 2 => f.cmpLt p x y | 3 => f.cmpLt p y x
  | 4 => f.cmpLe p x y | _ => f.cmpLe p y x

private def floatBin (f : FpFormat) (op : Nat) (x y : f.Bits) :=
  let p := wasm32Profile
  match op with
  | 0 => f.add p .rne x y | 1 => f.sub p .rne x y
  | 2 => f.mul p .rne x y | 3 => f.div p .rne x y
  | 4 => f.min p x y | 5 => f.max p x y
  | _ => f.signed (f.sign y) (f.magnitude x)

-- Round to a multiple of one, retaining the input sign for zero.
private def integral (f : FpFormat) (op : Nat) (x : f.Bits) : f.Bits :=
  match f.decode x with
  | none => if f.isNaN x then f.add wasm32Profile .rne x 0 else x
  | some v =>
    if v.exp ≥ 0 then x else
    let d := 2^(-v.exp).toNat
    let k := v.mantissa / d
    let r := v.mantissa % d
    let up := match op with
      | 2 => !v.sign && r != 0
      | 3 => v.sign && r != 0
      | 4 => false
      | _ => 2*r > d || (2*r == d && k % 2 == 1)
    (f.round .rne ⟨v.sign, k + up.toNat, 0⟩).bits

private def floatUn (f : FpFormat) (op : Nat) (x : f.Bits) :=
  match op with
  | 0 => f.abs x | 1 => f.neg x | 6 => f.sqrt wasm32Profile .rne x
  | _ => integral f op x

-- MVP truncations trap where the profile's saturating conversions would clamp.
private def truncInt (f : FpFormat) (w : Nat) (s : Bool) (x : f.Bits) : Option (BitVec w) := do
  let v ← f.decode x
  let mag := (v.mantissa <<< v.exp.toNat) >>> (-v.exp).toNat
  let bound := 2^(w - s.toNat)
  guard (if v.sign then (if s then mag ≤ bound else mag = 0) else mag < bound)
  return f.trunc wasm32Profile w s x

def unary (op : Nat) (v : Val) : Option Val :=
  match op, v with
  | 0x45, .i32 x => some (truth (x == 0))
  | 0x50, .i64 x => some (truth (x == 0))
  | 0xa7, .i64 x => some (.i32 (x.setWidth 32))
  | 0xa8, .f32 x | 0xa9, .f32 x => Val.i32 <$> truncInt binary32 32 (op == 0xa8) x
  | 0xaa, .f64 x | 0xab, .f64 x => Val.i32 <$> truncInt binary64 32 (op == 0xaa) x
  | 0xac, .i32 x => some (.i64 (x.signExtend 64))
  | 0xad, .i32 x => some (.i64 (x.zeroExtend 64))
  | 0xae, .f32 x | 0xaf, .f32 x => Val.i64 <$> truncInt binary32 64 (op == 0xae) x
  | 0xb0, .f64 x | 0xb1, .f64 x => Val.i64 <$> truncInt binary64 64 (op == 0xb0) x
  | 0xb2, .i32 x => some (.f32 (i32ToF32 .rne x))
  | 0xb3, .i32 x => some (.f32 (u32ToF32 .rne x))
  | 0xb4, .i64 x => some (.f32 (i64ToF32 .rne x))
  | 0xb5, .i64 x => some (.f32 (u64ToF32 .rne x))
  | 0xb6, .f64 x => some (.f32 (f64ToF32 wasm32Profile .rne x))
  | 0xb7, .i32 x => some (.f64 (i32ToF64 .rne x))
  | 0xb8, .i32 x => some (.f64 (u32ToF64 .rne x))
  | 0xb9, .i64 x => some (.f64 (i64ToF64 .rne x))
  | 0xba, .i64 x => some (.f64 (u64ToF64 .rne x))
  | 0xbb, .f32 x => some (.f64 (f32ToF64 wasm32Profile x))
  | 0xbc, .f32 x => some (.i32 x) | 0xbd, .f64 x => some (.i64 x)
  | 0xbe, .i32 x => some (.f32 x) | 0xbf, .i64 x => some (.f64 x)
  | 0xc0, .i32 x => some (.i32 ((x.setWidth 8).signExtend 32))
  | 0xc1, .i32 x => some (.i32 ((x.setWidth 16).signExtend 32))
  | 0xc2, .i64 x => some (.i64 ((x.setWidth 8).signExtend 64))
  | 0xc3, .i64 x => some (.i64 ((x.setWidth 16).signExtend 64))
  | 0xc4, .i64 x => some (.i64 ((x.setWidth 32).signExtend 64))
  | _, .i32 x => if 0x67 ≤ op ∧ op ≤ 0x69 then some (.i32 (count (op-0x67) x)) else none
  | _, .i64 x => if 0x79 ≤ op ∧ op ≤ 0x7b then some (.i64 (count (op-0x79) x)) else none
  | _, .f32 x => if 0x8b ≤ op ∧ op ≤ 0x91 then some (.f32 (floatUn binary32 (op-0x8b) x)) else none
  | _, .f64 x => if 0x99 ≤ op ∧ op ≤ 0x9f then some (.f64 (floatUn binary64 (op-0x99) x)) else none

def binary (op : Nat) (a b : Val) : Option Val :=
  match a, b with
  | .i32 x, .i32 y =>
    if 0x46 ≤ op ∧ op ≤ 0x4f then some (truth (intCmp (op-0x46) x y))
    else if 0x6a ≤ op ∧ op ≤ 0x78 then Val.i32 <$> intBin (op-0x6a) x y else none
  | .i64 x, .i64 y =>
    if 0x51 ≤ op ∧ op ≤ 0x5a then some (truth (intCmp (op-0x51) x y))
    else if 0x7c ≤ op ∧ op ≤ 0x8a then Val.i64 <$> intBin (op-0x7c) x y else none
  | .f32 x, .f32 y =>
    if 0x5b ≤ op ∧ op ≤ 0x60 then some (truth (floatCmp binary32 (op-0x5b) x y))
    else if 0x92 ≤ op ∧ op ≤ 0x98 then some (.f32 (floatBin binary32 (op-0x92) x y)) else none
  | .f64 x, .f64 y =>
    if 0x61 ≤ op ∧ op ≤ 0x66 then some (truth (floatCmp binary64 (op-0x61) x y))
    else if 0xa0 ≤ op ∧ op ≤ 0xa6 then some (.f64 (floatBin binary64 (op-0xa0) x y)) else none
  | _, _ => none

end MallowCert.Wasm.Import
