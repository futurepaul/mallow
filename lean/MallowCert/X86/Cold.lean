import MallowCert.X86.State
import MallowCert.Core.ColdFrame
import MallowCert.Mach

namespace MallowCert.X86.Cold
open Core.ColdFrame

def count := 15

def lane (frame : Nat) (save : Bool) (v : Mach.VecOperand) (m : Mach.VecMem) : Action :=
  let r := v.number.toNat
  if m.addr.base == some .rsp && m.addr.index.isNone && m.addr.globalRid.isNone &&
      m.bytes == 8 && v.w == .w128 && 1 ≤ r && r ≤ count &&
      m.addr.disp.toInt + 8 * (r : Int) == frame then
    if save then .save (r-1) else .restore (r-1)
  else .invalid

def action (frame : Nat) (i : MachInsn) : Action :=
  let endAt := fun (off : Int) (size : Nat) =>
    if off + size + 8*count ≤ (frame : Int) then Action.body else .invalid
  match i with
  | .stackStore _ _ true | .movReg .w64 .rbp _ => .enter
  | .stackLoad _ _ true => .leave
  | .adjRsp d => if d.toInt == frame then .leave else if d.toInt == -(frame : Int) then .enter else .invalid
  | .vecStore .movsd false r m =>
    if m.addr.base != some .rsp then .body else lane frame true r m
  | .vecLoad .movsd false r m =>
    if m.addr.base != some .rsp then .body else lane frame false r m
  | .vecStore _ _ _ m =>
    if m.addr.base != some .rsp then .body else endAt m.addr.disp.toInt m.bytes.toNat
  | .stackStore _ d false => endAt d.toInt 8
  | .stackZero n => endAt 0 n.toNat
  | .tailCallTable .. | .callSafe _ _ _ true => .invalid
  | .ret => .ret
  | _ => .body

def row (code : Array MachInsn) (frame start pc : Nat) : Row :=
  match code[pc]? with
  | none => ⟨.invalid,[]⟩
  | some i =>
    let next := match i with
      | .ret | .trap => []
      | .jmp d => [d.toNat]
      | .jcc _ d => [d.toNat,pc+1]
      | .jmpTable _ _ _ d ts => d.toNat :: ts.toList.map UInt32.toNat
      | _ => [pc+1]
    let act := match i with
      | .movReg .w64 .rbp _ => if pc < start then Action.enter else .body
      | _ => action frame i
    ⟨act,next⟩

def layout (code : Array MachInsn) : Option (Nat × Nat × Nat) := Id.run do
  let mut pushes := 0
  for pc in [:code.size] do
    match code[pc]? with
    | some (.stackStore _ _ true) => pushes := pushes+1
    | some (.movReg .w64 .rbp _) => continue
    | some (.adjRsp d) => return some (pc,(-d.toInt).toNat,pushes)
    | _ => break
  return none

def valid (code : Array MachInsn) (arrays : List StackArray) : Bool :=
  match layout code with
  | none => false
  | some (pc,frame,pushes) =>
    frame ≥ count*8 && arrays.all (fun a => a.base + a.len + 8*(pushes+count) ≤ (0 : Int)) &&
      check count 0 code.size (row code frame pc)

theorem restores_xmm {code arrays pc frame pushes entry exit s}
    (ok : valid code arrays = true) (shape : layout code = some (pc,frame,pushes))
    (run : Reach (row code frame pc) 0 entry exit s)
    (ret : (row code frame pc exit).action = .ret) :
    ∀ i < count, s.reg i = entry i := by
  simp only [valid,shape,Bool.and_eq_true] at ok
  exact restored ok.2 run ret

/-- Concrete payload semantics for the scalar frame projection. -/
private theorem andLow (x : BitVec 64) : x &&& 18446744073709551615#64 = x := by
  change x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

theorem callVectors_cold {s : MachineState} {bound : RetBound} {i : Fin 32}
    (cold : bound.cold = true) (lo : 0 < i.val) (hi : i.val ≤ 15) :
    ((s.callVectors bound) i).truncate 64 = (s.vregs i).truncate 64 := by
  simp [MachineState.callVectors,cold,lo,hi,BitVec.truncate,BitVec.setWidth_or,BitVec.setWidth_and,andLow]

theorem store_payload {s t : MachineState} {code : Array MachInsn} {rid} {v : Mach.VecOperand} {m : Mach.VecMem}
    (atPc : code[s.pc]? = some (.vecStore .movsd false v m)) (stack : m.toMem.stack = true)
    (width : m.bytes = 8) (run : stepScalar code s rid = .next t) :
    t.slots (s.mem.spDelta + m.toMem.addr.disp) = some ((s.vregs v.index).truncate 64) := by
  have size : m.toMem.size.bytes = 8 := by simp [Mach.VecMem.toMem,width,VecWidth.bytes,Width.bytes]
  simp only [stepScalar,stepConcrete,scalarOracle,Array.getElem?_map,atPc,Option.map_some,
    MachInsn.toInsn,Insn.stackSafe,Bool.not_true,Bool.false_eq_true,stack,↓reduceIte] at run
  split at run <;> try contradiction
  cases run
  have ni : (MachInsn.vecStore .movsd false v m).integerResult s rid = none := by rfl
  have res : (MachInsn.vecStore .movsd false v m).scalarResult s rid = some {bank := s.vregs, data := s.vregs v.index} := by rfl
  simp [MachineState.vecStoreSlot,VecMem.disjoint,size,ni,res]
  omega

theorem load_payload {s t : MachineState} {code : Array MachInsn} {rid} {v : Mach.VecOperand} {m : Mach.VecMem}
    (atPc : code[s.pc]? = some (.vecLoad .movsd false v m)) (stack : m.toMem.stack = true)
    (width : m.bytes = 8) {x} (slot : s.slots (s.mem.spDelta + m.toMem.addr.disp) = some x)
    (run : stepScalar code s rid = .next t) : (t.vregs v.index).truncate 64 = x := by
  simp only [stepScalar,stepConcrete,scalarOracle,Array.getElem?_map,atPc,Option.map_some,
    MachInsn.toInsn,Insn.stackSafe,Bool.not_true,Bool.false_eq_true,↓reduceIte] at run
  split at run <;> try contradiction
  cases run
  have ni : (MachInsn.vecLoad .movsd false v m).integerResult s rid = none := by
    unfold MachInsn.integerResult
    simp only [MachInsn.simdRow,Option.bind_some,Mach.SimdRow.resolve]
    cases s.vectorRead m.toMem rid <;> rfl
  simp only [MachineState.vecStep,Option.bind_some,ni,beq_self_eq_true,MachInsn.scalarResult,
    Mach.fpRow,stack,slot,width,↓reduceIte]
  change (if v.index == v.index then ((s.vregs v.index &&& ~~~(0xffffffffffffffffffffffffffffffff#512)) &&& ~~~(0xffffffffffffffff#512)) |||
    (x.toNat.toUInt64.toBitVec.zeroExtend 512 &&& 0xffffffffffffffff#512) else s.vregs v.index).truncate 64 = x
  simp [BitVec.truncate,BitVec.setWidth_or,BitVec.setWidth_and,BitVec.zeroExtend,andLow]

end MallowCert.X86.Cold
