import MallowCert.Core.Caps

/-! Portable compute launch ABI. One immutable block follows the storage
    bindings (and Metal's length arguments). Only 32-bit scalar members:
    natural alignment, WGSL uniform layout and std140 agree on every offset.
    There is no binding for an empty block. -/
namespace MallowCert.Core.GpuScalar

inductive Kind where
  | u32 | f32
  deriving DecidableEq, BEq, Repr

structure Layout where
  fields : List Kind
  /-- Source requirements: unsigned field i is at most buffer k's element count. -/
  bounds : List (Nat × Nat)

def binding (buffers : Nat) (lengthArgs : Bool) :=
  if lengthArgs then 2 * buffers else buffers

def offset (i : Nat) := 4 * i

/-- Immutable raw words, shared by every invocation and loop iteration. -/
abbrev Words := Nat → UInt32

structure Conforms (l : Layout) (words : Words) (lengths : Nat → Nat)
    (regions : Regions) (rid : Nat) (base : BitVec 64) : Prop where
  block : l.fields ≠ [] → Grant regions rid base (offset l.fields.length) false
  bounds : ∀ i k, (i,k) ∈ l.bounds → (words i).toNat ≤ lengths k

theorem field_grant {l words lengths regions rid base i t}
    (h : Conforms l words lengths regions rid base) (field : l.fields[i]? = some t) :
    Grant regions rid (base + BitVec.ofNat 64 (offset i)) 4 false := by
  have lt := List.getElem?_eq_some_iff.mp field |>.choose
  apply (h.block (by intro e; simp [e] at field)).part _ id
  rw [BitVec.toNat_ofNat]
  unfold offset
  omega

end MallowCert.Core.GpuScalar
