import MallowCert.X86.CtState

namespace MallowCert.X86.Ct
open Core

def Flow.addr (a : Flow) (m : MemOp) := flowJoin (a.opt m.base) (a.opt m.index)

def access (z : Aux) : Insn → Option MemOp
  | .loadMem _ _ m | .movsxMem _ _ m | .movzxMem _ _ m | .cmpMem _ m _
  | .storeReg _ m _ | .storeImm _ m _ | .aluMem _ _ m | .arrLoad _ _ m | .arrStore m ..
  | .crc32 _ (.mem m) | .count _ _ (.mem m) => some m
  | .vecLoad _ v | .vecStore _ v | .vecPtest _ (some v) | .maskedMove _ _ _ _ _ v => some v.addr
  | _ => z.prefetch

def branch : Insn → Option Cond
  | .jcc c _ => some c
  | _ => none

def divisor : Insn → Option Reg
  | .divU _ r | .divS _ r => some r
  | _ => none

def tableIdx : Insn → Option Reg
  | .jmpTable idx _ _ _ _ | .tailCallTable idx _ _ _ _ _ _ => some idx
  | _ => none

def countReg : Insn → Option Reg
  | .shlx _ _ _ r | .shrx _ _ _ r | .sarx _ _ _ r | .bzhi _ _ _ r => some r
  | .rotateCL .. => some .rcx
  | .aluReg op _ _ r => if Mach.isShift op then some r else none
  | _ => none

def observed (a : Flow) (z : Aux) (i : Insn) : FlowLevel :=
  flowJoin (((access z i).map a.addr).getD .pub)
    (flowJoin (if (branch i).isSome then a.flags else .pub)
      (flowJoin (a.opt (countReg i)) (match divisor i with
        | none => a.opt (tableIdx i)
        | some r => flowJoin (a.x .rax) (flowJoin (a.x .rdx) (a.x r)))))

def Flow.source (a : Flow) : ScalarSrc → FlowLevel
  | .reg _ r => a.x r
  | .mem _ => a.heap

/-- Unmodelled calls, masks and variable timing float ops fail closed.
    Reject private indexed stack writes (no statically known wipe range).
    Aligned scalar spills can be overwritten by any public qword. -/
def allowed (a : Flow) (z : Aux) : Insn → Bool
  | .callSafe .. | .tailCallTable .. | .ioSubmit .. | .ioReclaim .. | .unsafeOp | .maskedMove ..
  | .kmovToGpr .. | .maskAlu .. | .vecToMask .. => false
  | .arrStore _ src _ => a.opt src == .pub
  | .vecStore _ m => !m.stack || a.inputs z == .pub
  | .ret => a.dirty.isEmpty
  | .aluMem op .. => !Mach.isShift op
  | _ => true

def Flow.alu (a : Flow) (op : AluOp) (d : Reg) (l : FlowLevel) : Flow :=
  let v := flowJoin (a.x d) l
  (a.setF (if Mach.isShift op then flowJoin v a.flags else v)).put d v

def update (a : Flow) (z : Aux) : Insn → Flow
  | .movReg w d r | .movzxReg w _ d r | .movsxReg w _ d r => a.write d w (a.x r)
  | .movImm w d _ => a.write d w .pub
  | .cmovReg _ w d r => a.write d w (flowJoin a.flags (flowJoin (a.x d) (a.x r)))
  | .lea w d m => a.write d w (a.addr m)
  | .aluReg op w d r =>
    if op = .xor ∧ d = r ∧ (w = .w64 ∨ w = .w32) then
      (a.setF (a.x d)).put d .pub
    else a.alu op d (a.x r)
  | .aluImm op _ d _ => a.alu op d .pub
  | .aluMem op d _ => a.alu op d a.heap
  | .cmpReg _ l r | .testReg _ l r => a.setF (flowJoin (a.x l) (a.x r))
  | .cmpImm _ l _ => a.setF (a.x l)
  | .cmpMem r .. => a.setF (flowJoin (a.x r) a.heap)
  | .setcc d _ => a.put d a.flags
  | .adcReg _ _ d r =>
    let l := flowJoin a.flags (flowJoin (a.x d) (a.x r))
    (a.setF l).put d l
  | .neg _ d => a.setF (a.x d)
  | .incDec _ _ d | .unary64 d _ => a.setF (flowJoin a.flags (a.x d))
  | .rotateCL _ _ d => a.setF (flowJoin a.flags (a.x d))
  | .imulReg w d r =>
    let l := flowJoin (a.x d) (a.x r)
    (a.setF l).write d w l
  | .imulImm w d r _ => (a.setF (a.x r)).write d w (a.x r)
  | .mul w r =>
    let l := flowJoin (a.x .rax) (a.x r)
    if w == .w8 then (a.setF l).write .rax .w16 l else ((a.setF l).write .rax w l).write .rdx w l
  | .xchg w l r => (a.write l w (a.x r)).write r w (a.x l)
  | .cqo _ => a.put .rdx (a.x .rax)
  | .divU .. | .divS .. => ((a.setF .pub).put .rax .pub).put .rdx .pub
  | .shrx _ d r c | .shlx _ d r c | .sarx _ d r c => a.put d (flowJoin (a.x r) (a.x c))
  | .bzhi _ d r c =>
    let l := flowJoin (a.x r) (a.x c)
    (a.setF l).put d l
  | .count _ d src => (a.setF (a.source src)).write d src.width (a.source src)
  | .crc32 d src => a.write d .w32 (flowJoin (a.x d) (a.source src))
  | .movzxMem w d _ | .movsxMem w d _ | .loadMem w d _ => a.write d w a.heap
  | .storeImm .. | .storeReg .. | .vecStore .. => {a with heap := .priv}
  | .stackStore r disp push =>
    let sp := if push then a.sp-8 else a.sp
    (a.resize sp).spill (sp+disp) r
  | .stackLoad d disp pop =>
    (a.resize (if pop then a.sp+8 else a.sp)).put d (a.slot (a.sp+disp))
  | .callerStackLoad w d off => a.write d w (a.slot (8 + off.toNat))
  | .adjRsp delta => (a.resize (a.sp+delta)).setF (flowJoin (a.x .rsp) a.flags)
  | .stackZero n => (a.clear n).put .r11 .pub
  | .arrLoad w d _ => a.write d w .priv
  | .vecLoad .. | .vecPure | .gprToVec .. => a.vector z
  | .vecToGpr d w _ => a.write d w (a.inputs z)
  | .vecPtest .. => a.setF (a.inputs z)
  | .ucomis _ l r => a.setF (flowJoin (a.v l) (a.v r))
  | .jmpTable .. => a.setF .pub
  | .nop | .assertFact .. | .jcc .. | .jmp .. | .ret | .trap | .bswap .. | .arrStore ..
  | .kmovFromGpr .. | .kmovToGpr .. | .maskAlu .. | .vecToMask .. | .maskedMove .. | .callSafe .. | .tailCallTable .. | .ioSubmit .. | .ioReclaim .. | .unsafeOp => a

abbrev Node := Nat × Flow
abbrev Hints := Nat → Aux

def hints (b : WireMachProc) : Hints := fun pc => ((b.insns[pc]?).map aux).getD {}

def edges (pc : Nat) : Insn → List Nat
  | .ret | .trap | .tailCallTable .. => []
  | .jmp j => [j]
  | .jcc _ j => [j,pc+1]
  | .jmpTable _ _ _ d ts => d :: ts.toList
  | _ => [pc+1]

def inspect (p : Array Insn) (info : Hints) (n : Node) : Option (List Node) := do
  let i ← p[n.1]?
  let z := info n.1
  guard (z.allowed = true ∧ allowed n.2 z i = true ∧ observed n.2 z i = .pub)
  return (edges n.1 i).map fun j => (j,update n.2 z i)

/-- Worklist inference is untrusted. An incomplete graph cannot pass closed.
    Distinct flows at a join are checked independently. -/
def inferGraph (p : Array Insn) (info : Hints) (mask : Nat) : List Node := Id.run do
  let mut work := [(0,initial mask)]
  let mut seen := []
  for _ in [:8*p.size+1] do
    let n :: rest := work | break
    work := rest
    if n ∈ seen then continue
    seen := n :: seen
    let some ns := inspect p info n | break
    work := ns ++ work
  return seen

def closed (p : Array Insn) (info : Hints) (mask : Nat) (g : List Node) :=
  decide ((0,initial mask) ∈ g) && g.all fun n =>
    match inspect p info n with
    | none => false
    | some ns => ns.all fun next => decide (next ∈ g)

theorem inspect_closed {p info mask g pc a} (ok : closed p info mask g = true)
    (hn : (pc,a) ∈ g) :
    ∃ i, p[pc]? = some i ∧ allowed a (info pc) i = true ∧ observed a (info pc) i = .pub ∧
      ∀ j ∈ edges pc i, (j,update a (info pc) i) ∈ g := by
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ hn
  cases h : inspect p info (pc,a) with
  | none => simp [h] at check
  | some ns =>
    simp [h] at check
    simp [inspect,guard,Option.bind_eq_some_iff] at h
    obtain ⟨i,hi,⟨_,accept,obs⟩,rfl⟩ := h
    exact ⟨i,hi,accept,obs,fun j hj => check _ _ (List.mem_map.mpr ⟨j,hj,rfl⟩)⟩

end MallowCert.X86.Ct

namespace MallowCert
open X86.Ct

def checkX86ConstTime (p : Array Insn) (info : Hints) (mask : Nat) :=
  closed p info mask (inferGraph p info mask)
end MallowCert
