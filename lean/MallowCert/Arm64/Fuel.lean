import MallowCert.Arm64.State

namespace MallowCert.Arm64

/-- Where an instruction can continue, ignoring its operands. -/
def exits (code : Array Arm64Insn) (pc : Nat) (ins : Arm64Insn) : List Nat :=
  let to := fun (d : Int) => ((pc : Int)+d).toNat
  match ins with
  | .b k => [to k.toInt]
  | .bCond _ k | .cbz _ _ k | .cbnz _ _ k => [to k.toInt,pc+1]
  | .tb _ _ _ k | .tbnz63 _ k => [to k.toInt,pc+1]
  | .br n => match tableSize code pc n with
    | some N => List.range' (pc + 1) N
    | none => []
  | .ret | .brk _ => []
  | _ => [pc+1]

namespace Fuel

/-- X15 is caller-saved. Bounded procedures are leaves, so no save slot or
    exception to the write restriction is needed, even in the epilogue. -/
def regular : Arm64Insn → Bool
  | .carry _ d .. | .alu _ _ d .. | .shiftImm _ _ d .. | .addShift _ d ..
  | .mvn _ d .. | .bitOne _ d .. | .addImm _ _ d .. | .madd _ _ d ..
  | .mov _ d .. | .movz _ d .. | .movk _ d .. | .cset _ d .. | .csel _ d ..
  | .extend _ d .. | .adrp d .. | .addLo12 d .. | .adr d .. | .fromF _ d ..
  | .fcvtz _ _ _ d .. | .bitop _ _ d .. => decide (.x15 ≠ d)
  | .mem op d .. => op.shape.2.1 || decide (.x15 ≠ d)
  | .ldp a b => decide (.x15 ≠ a ∧ .x15 ≠ b)
  | .bl _ | .brk _ => false
  | _ => true

def debit : Arm64Insn → Bool
  | .addImm true .w64 .x15 .x15 k => k == 1
  | _ => false

def init (r : R) : Arm64Insn → Bool
  | .mov .w64 .x15 n => decide (n = r)
  | _ => false

/-- Only the normal SP adjustments and register restores can follow the
    zero result. The ordinary safety checker proves restoration at RET. -/
def restore (code : Array Arm64Insn) (pc : Nat) : Nat → Bool
  | 0 => false
  | k+1 => match code[pc]? with
    | some .ret => true
    | some (.addImm false .w64 .sp .sp _) | some (.adjustSP false .x16)
    | some (.movz .w64 .x16 ..) | some (.movk .w64 .x16 ..) => restore code (pc+1) k
    | some (.ldp a b) => a != .x0 && b != .x0 && restore code (pc+1) k
    | _ => false

def guarded (code : Array Arm64Insn) (pc : Nat) : Arm64Insn → Bool
  | .cbz .w64 .x15 k =>
    let dst := pc + k.toInt.toNat
    decide (1 < k.toInt) && (match code[dst]? with
      | some (.movz .w64 .x0 0 0) => restore code (dst+1) 12
      | _ => false)
  | _ => false

def limit (p : Arm64Policy) (code : Array Arm64Insn) :=
  if p.stop == 0 then code.size else min code.size p.stop

/-- Topological numbering after cutting the outgoing edges of debits.
    The proposal need not be trusted. Every edge is checked separately.
    Indices into the arrays are relative to this symbol, even in a module. -/
def ranks (p : Arm64Policy) (code : Array Arm64Insn) : Array Nat := Id.run do
  let n := limit p code - p.start
  let mut degree := Array.replicate n 0
  let mut ready := #[]
  let mut order := Array.replicate n code.size
  for pc in [p.start:p.start+n] do
    let some ins := code[pc]? | continue
    if !debit ins then
      for dst in exits code pc ins do
        if p.start ≤ dst then degree := degree.modify (dst-p.start) (· + 1)
  for d in degree, i in [:n] do
    if d == 0 then ready := ready.push i
  for k in [:n] do
    let some i := ready[k]? | break
    order := order.set! i k
    let pc := p.start+i
    let some ins := code[pc]? | break
    if !debit ins then
      for dst in exits code pc ins do
        if p.start ≤ dst then
          let j := dst-p.start
          if h : j < degree.size then
            if degree[j] == 1 then ready := ready.push j
            degree := degree.set j (degree[j] - 1)
  return order

/-- No jump may re-enter the initialization or skip a CBZ. A cycle,
    including a self-branch, must spend at least one unit of fuel. -/
def checkAt (p : Arm64Policy) (code : Array Arm64Insn) (r : R)
    (rank : Nat → Nat) (pc : Nat) (i : Arm64Insn) : Bool :=
  decide (rank pc < code.size) &&
  (if pc = p.start then init r i else debit i || regular i) &&
  (exits code pc i).all fun dst =>
    decide (p.start < dst ∧ dst < limit p code) &&
    (debit i || decide (rank pc < rank dst)) &&
    (!(code[dst]?.any debit) || (decide (dst = pc+1) && guarded code pc i))

def check (p : Arm64Policy) (code : Array Arm64Insn) (r : R) : Bool :=
  let order := ranks p code
  let rank := fun pc => order.getD (pc-p.start) code.size
  r.code.toNat < 8 && decide (p.start < limit p code) &&
    (List.range' p.start (limit p code - p.start)).all fun pc =>
      code[pc]?.any (checkAt p code r rank pc)

end Fuel

def checkArm64Fuel (p : Arm64Policy) (code : Array Arm64Insn) : Bool :=
  match p.fuelReg with
  | some r => Fuel.check p code r
  | none => true

end MallowCert.Arm64
