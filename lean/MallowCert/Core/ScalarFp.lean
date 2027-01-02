import MallowCert.Core.Ieee754
import MallowCert.Core.Simd

namespace MallowCert.Core.ScalarFp
open Ieee754

/-- One scalar instruction. Register numbers refer to the physical FP
bank. The three inputs of an FMA are multiplicand, multiplier, addend. -/
inductive Op where
  | add | sub | mul | div | min | max | sqrt | neg | abs | fma | convert
  deriving DecidableEq, Repr, BEq

def Op.parse : String → Option Op
  | "add" => some .add | "sub" => some .sub | "mul" => some .mul | "div" => some .div
  | "min" => some .min | "max" => some .max | "sqrt" => some .sqrt
  | "neg" => some .neg | "abs" => some .abs | "fma" => some .fma
  | "convert" => some .convert
  | _ => none

def format (dbl : Bool) := if dbl then FpFormat.binary64 else .binary32

def Op.eval (op : Op) (p : FpProfile) (f : FpFormat) (x y z : BitVec 64) : f.Bits :=
  let a := x.truncate f.width
  let b := y.truncate f.width
  match op with
  | .add => f.add p .rne a b
  | .sub => f.sub p .rne a b
  | .mul => f.mul p .rne a b
  | .div => f.div p .rne a b
  | .min => f.min p a b
  | .max => f.max p a b
  | .sqrt => f.sqrt p .rne a
  | .neg => f.negOp p a
  | .abs => f.absOp p a
  | .fma => f.fma p .rne a b (z.truncate f.width)
  | .convert =>
    let src := if f == .binary32 then FpFormat.binary64 else .binary32
    src.convert f p .rne (x.truncate src.width)

structure Row where
  op : Op
  dbl : Bool
  dst : Nat
  x : Nat
  y : Nat := 0
  z : Nat := 0
  deriving DecidableEq, Repr

abbrev Bank := Nat → BitVec 64
abbrev Rows := List (Nat × Row)

def Row.eval (r : Row) (p : FpProfile) (bank : Bank) : BitVec 64 :=
  (r.op.eval p (format r.dbl) (bank r.x) (bank r.y) (bank r.z)).zeroExtend 64

def check {I : Type} (view : I → Option Row) (code : Array I) (lo hi : Nat) (rows : Rows) :=
  Simd.checkRows view (fun i => (view i).isSome) code lo hi rows

theorem checked {I : Type} {view : I → Option Row} {code lo hi rows}
    (ok : check view code lo hi rows = true) {pc row} (h : (pc,row) ∈ rows) :
    ∃ i, code[pc]? = some i ∧ view i = some row :=
  Simd.checkRows_at ok h
end MallowCert.Core.ScalarFp
