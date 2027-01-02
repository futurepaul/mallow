/- Export contracts are conjunctions over integer ABI words. A slice length
   is its own unsigned word. Literals inherit the other operand's sign.
   Mixed comparisons first require the signed operand to be nonnegative. -/
namespace MallowCert.Core

inductive ReqOp where
  | eq | ne | ltU | leU | gtU | geU | ltS | leS | gtS | geS
  deriving Repr, DecidableEq, BEq

inductive ReqKind where
  | word | u32 | i32 | u16 | i16 | u8 | i8 | bool
  deriving Repr, DecidableEq, BEq

inductive ReqAtom where
  | lit (bits : BitVec 64)
  /-- Native register number or flattened Wasm local. Stack offsets in bytes. -/
  | arg (stack : Bool) (index : Nat) (kind : ReqKind)
  deriving Repr, DecidableEq, BEq

structure RequiresPred where
  op : ReqOp
  lhs : ReqAtom
  rhs : ReqAtom
  deriving Repr, DecidableEq, BEq

def reqSigned (n : Nat) : Int :=
  if n < 2^63 then n else (n : Int) - 2^64

def ReqOp.test (op : ReqOp) (x y : Nat) : Bool :=
  match op with
  | .eq => x == y | .ne => x != y
  | .ltU => x < y | .leU => x ≤ y | .gtU => x > y | .geU => x ≥ y
  | .ltS => reqSigned x < reqSigned y | .leS => reqSigned x ≤ reqSigned y
  | .gtS => reqSigned x > reqSigned y | .geS => reqSigned x ≥ reqSigned y

def evalRequires (read : ReqAtom → Nat) (ps : List RequiresPred) : Bool :=
  ps.all fun p => p.op.test (read p.lhs) (read p.rhs)

theorem requires_cons (read : ReqAtom → Nat) (p : RequiresPred) (ps : List RequiresPred) :
    evalRequires read (p :: ps) = (p.op.test (read p.lhs) (read p.rhs) && evalRequires read ps) := rfl

/-- Both native ISAs compute signed less-than as the sign of the difference
    corrected by signed overflow. The limb subtraction wraps at 64 bits. -/
theorem requires_signed_lt (x y : BitVec 64) :
    ((x-y).msb != ((x.msb != y.msb) && ((x-y).msb != x.msb))) =
      decide (reqSigned x.toNat < reqSigned y.toNat) := by
  have truthTable (a b d : Bool) :
      (d != ((a != b) && (d != a))) = (if a != b then a else d) := by
    cases a <;> cases b <;> cases d <;> rfl
  rw [truthTable]
  simp only [BitVec.msb_eq_decide, BitVec.toNat_sub, reqSigned]
  have := x.isLt
  have := y.isLt
  by_cases hx : x.toNat < 2^63 <;> by_cases hy : y.toNat < 2^63 <;>
    simp [hx, hy, show 2^63 ≤ x.toNat ↔ ¬ x.toNat < 2^63 by omega,
      show 2^63 ≤ y.toNat ↔ ¬ y.toNat < 2^63 by omega] <;> omega

def ReqOp.fromFlags (op : ReqOp) (eq lt slt : Bool) : Bool :=
  match op with
  | .eq => eq | .ne => !eq
  | .ltU => lt | .leU => lt || eq | .gtU => !lt && !eq | .geU => !lt
  | .ltS => slt | .leS => eq || slt | .gtS => !eq && !slt | .geS => !slt

theorem requires_flags (op : ReqOp) (x y : BitVec 64) :
    op.fromFlags (x-y == 0) (decide (x.toNat < y.toNat))
      ((x-y).msb != ((x.msb != y.msb) && ((x-y).msb != x.msb))) =
      op.test x.toNat y.toNat := by
  rw [requires_signed_lt]
  have eq : (x-y == 0) = (x.toNat == y.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_sub, show (0 : BitVec 64).toNat = 0 from rfl]
    have := x.isLt
    have := y.isLt
    omega
  rw [eq]
  have := x.isLt
  have := y.isLt
  cases op <;> apply Bool.eq_iff_iff.mpr <;>
    simp [ReqOp.fromFlags, ReqOp.test, reqSigned] <;> (repeat' split) <;> omega

end MallowCert.Core
