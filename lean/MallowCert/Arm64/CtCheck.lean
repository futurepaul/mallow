import MallowCert.Arm64.CtStep

namespace MallowCert.Arm64
open Core
namespace Ct

abbrev Node := Nat × Flow

def successors (p : Arm64Policy) (pc : Nat) (a : Flow) (i : Arm64Insn) : Option (List Node) := do
  let jump := fun (d : Int) => do
    guard (0 ≤ (pc : Int) + d)
    return (((pc : Int)+d).toNat,a)
  match i with
  | .ret => guard (zeroizeSpills a); return []
  | .brk _ => return []
  | .b k => return [← jump k.toInt]
  | .bCond _ k | .cbz _ _ k | .cbnz _ _ k => return [← jump k.toInt,(pc+1,a)]
  | .tb _ _ _ k | .tbnz63 _ k => return [← jump k.toInt,(pc+1,a)]
  | _ => return [(pc+1,← update p a i)]

def inspect (p : Arm64Policy) (code : Array Arm64Insn) (n : Node) : Option (List Node) := do
  let i ← code[n.1]?
  guard (p.start ≤ n.1 ∧ (p.stop = 0 ∨ n.1 < p.stop) ∧ i.valid = true ∧ observed n.2 i = .pub)
  successors p n.1 n.2 i

/-- Inference proposes a finite invariant. Exhausting the work budget cannot
    authorize an incomplete graph. Distinct flows at joins stay separate. -/
def inferGraph (p : Arm64Policy) (code : Array Arm64Insn) : List Node := Id.run do
  let mut work := [(p.start,initial p)]
  let mut seen := []
  for _ in [:8 * code.size + 1] do
    let n :: todo := work | break
    work := todo
    if n ∈ seen then continue
    seen := n :: seen
    let some ns := inspect p code n | break
    work := ns ++ work
  return seen

def closed (p : Arm64Policy) (code : Array Arm64Insn) (g : List Node) : Bool :=
  decide ((p.start,initial p) ∈ g) && g.all fun n =>
    match inspect p code n with
    | none => false
    | some ns => ns.all fun next => decide (next ∈ g)

theorem inspect_closed {p code g pc a} (ok : closed p code g = true) (hn : (pc,a) ∈ g) :
    ∃ i ns, code[pc]? = some i ∧ i.valid = true ∧ observed a i = .pub ∧
      successors p pc a i = some ns ∧ ∀ n ∈ ns, n ∈ g := by
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ hn
  cases h : inspect p code (pc,a) with
  | none => simp [h] at check
  | some ns =>
    simp [h] at check
    simp [inspect,guard,Option.bind_eq_some_iff] at h
    obtain ⟨i,hi,⟨_,_,hv,obs⟩,hs⟩ := h
    exact ⟨i,ns,hi,hv,obs,hs,fun n => check n.1 n.2⟩

end Ct

/-- The constant-time check supplements the usual safety certificate.
    An explicit call also checks an all-public policy. -/
def checkArm64ConstTime (p : Arm64Policy) (code : Array Arm64Insn) : Bool :=
  Ct.closed p code (Ct.inferGraph p code)

def Arm64Policy.requiresCT (p : Arm64Policy) : Bool := p.constTime || p.privMask != 0

end MallowCert.Arm64
