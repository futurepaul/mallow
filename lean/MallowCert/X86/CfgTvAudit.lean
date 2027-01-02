import Lean
import MallowCert.X86.CfgTvFfi

#print axioms MallowCert.X86.Cfg.Agrees.afterCold

namespace MallowCert.X86.Cfg.Audit
open Core.CfgTv

-- The carried word and the limit are both live at the comparison and
-- across the call. Positive controls go through the same kernel evaluator.
def loopIR : Proc := ⟨[0,1], #[
  ⟨[],[],.br ⟨1,[(2,0),(3,1)]⟩⟩,
  ⟨[2,3],[.binop 4 (.flagsOf .ltU) 2 3],.condBr 4 ⟨2,[]⟩ ⟨3,[]⟩⟩,
  ⟨[],[.call none "tick" [],.const 5 1,.binop 6 (.alu .add .w64) 2 5],.br ⟨1,[(2,6),(3,3)]⟩⟩,
  ⟨[],[],.ret (some 2)⟩]⟩

def homes (x y : Reg) : Cert :=
  let both : Bindings Reg := [(2,.reg x),(3,.reg y)]
  ⟨0,11,#[⟨0,[(0,.reg .rdi),(1,.reg .rsi)]⟩,⟨2,both⟩,⟨4,both⟩,⟨9,[(2,.reg x)]⟩],#[]⟩

def loop (x : Reg) (y := Reg.r13) (op := AluOp.add) (cc := Cond.geU) (drop := false) :=
  checkX86CfgTv loopIR #[
    .movReg .w64 x .rdi, .movReg .w64 y .rsi, .cmpReg .w64 x y, .jcc cc 9,
    .callSafe "tick" false [] false, .movReg .w64 .r10 x, .aluImm op .w64 .r10 1,
    if drop then .nop else .movReg .w64 x .r10, .jmp 2, .movReg .w64 .rax x, .ret] (homes x y)

set_option maxRecDepth 8192
theorem accepts_loop : loop .r12 = true := by decide +kernel
theorem rejects_rax : loop .rax = false := by decide +kernel
theorem rejects_rcx : loop .rcx = false := by decide +kernel
theorem rejects_r8 : loop .r8 = false := by decide +kernel
theorem rejects_alias : loop .r12 .r12 = false := by decide +kernel
theorem rejects_alu : loop .r12 .r13 .sub = false := by decide +kernel
theorem rejects_jcc : loop .r12 .r13 .add .ltU = false := by decide +kernel
theorem rejects_missing_move : loop .r12 .r13 .add .geU true = false := by decide +kernel

def guarded (cc : Cond) (failure : Insn) :=
  let ir : Proc := ⟨[0],#[⟨[],[.const 1 0,.binop 2 (.flagsOf .gtU) 0 1,.guard 2],.ret (some 0)⟩]⟩
  checkX86CfgTv ir #[.cmpImm .w64 .rdi 0,.jcc cc 3,failure,.movReg .w64 .rax .rdi,.ret]
    ⟨0,5,#[⟨0,[(0,.reg .rdi)]⟩],#[]⟩

theorem accepts_guard : guarded .gtU .trap = true := by decide +kernel
theorem rejects_guard_nop : guarded .gtU .nop = false := by decide +kernel
theorem rejects_guard_ret : guarded .gtU .ret = false := by decide +kernel
theorem rejects_inverted_guard : guarded .leU .trap = false := by decide +kernel

def spill (off : Int) :=
  checkX86CfgTv ⟨[0,1],#[⟨[],[],.br ⟨1,[]⟩⟩,⟨[],[],.ret (some 0)⟩]⟩
    #[.adjRsp (-16),.stackStore .rdi 0 false,.stackStore .rsi off false,
      .stackLoad .rax 0 false,.adjRsp 16,.ret]
    ⟨0,6,#[⟨0,[(0,.reg .rdi),(1,.reg .rsi)]⟩,⟨2,[(0,.frameSlot 0),(1,.reg .rsi)]⟩],#[some (.frameSlot 0)]⟩

theorem accepts_disjoint : spill 8 = true := by decide +kernel
theorem rejects_overlap : spill 0 = false := by decide +kernel
theorem rejects_partial_overlap : spill 1 = false := by decide +kernel

def vectorTransfer (src dst : Reg) (w := Width.w32) :=
  let ir : Proc := ⟨[0,1],#[⟨[],[.call none inputTag [0],
    .call (some 2) (outputTag w.bytes) []],.ret (some 2)⟩]⟩
  checkX86CfgTv ir #[.gprToVec src,.vecPure,.vecToGpr dst w w,.ret]
    ⟨0,4,#[⟨0,[(0,.reg .rdi),(1,.reg .rsi)]⟩],#[]⟩

theorem vector_reply : vectorTransfer .rdi .rax = true := by decide +kernel
theorem float_i64_transfer : vectorTransfer .rdi .rax .w64 = true := by decide +kernel
theorem rejects_vector_input : vectorTransfer .rsi .rax = false := by decide +kernel
theorem rejects_vector_output : vectorTransfer .rdi .rcx = false := by decide +kernel

def vectorSpill (off : Int) :=
  let mem : VecMem := ⟨{base := some .rsp, disp := off},.w128⟩
  checkX86CfgTv ⟨[0],#[⟨[],[],.ret (some 0)⟩]⟩
    #[.adjRsp (-32),.stackStore .rdi 8 false,.vecStore false mem,
      .stackLoad .rax 8 false,.adjRsp 32,.ret]
    ⟨0,6,#[⟨0,[(0,.reg .rdi)]⟩],#[]⟩

theorem vector_spill_adjacent : vectorSpill 16 = true := by decide +kernel
theorem vector_spill_overlap : vectorSpill 0 = false := by decide +kernel
theorem vector_spill_partial : vectorSpill 15 = false := by decide +kernel

-- A scalar FP update and an integer return share the same index.
def floatMemory (idx : Reg) (w : Width) (op : AluOp) (width := Width.w64) :=
  let ir : Proc := ⟨[0,1],#[⟨[],[.const 2 8,.const 3 0,
    .call none (vecTag false width.bytes 0 0) [0,1,2,3],.call none (vecTag true width.bytes 0 0) [0,1,2,3],
    .binop 4 (.alu .add .w64) 1 2],.ret (some 4)⟩]⟩
  let mem : VecMem := ⟨{base := some .rdi,index := some .rsi,scale := 8},.narrow width⟩
  let dst := {mem with addr := {mem.addr with index := some idx},size := .narrow w}
  checkX86CfgTv ir #[.vecLoad false mem,.vecPure,.vecStore false dst,
    .movReg .w64 .rax .rsi,.aluImm op .w64 .rax 8,.ret]
    ⟨0,6,#[⟨0,[(0,.reg .rdi),(1,.reg .rsi)]⟩],#[]⟩

theorem float_update : floatMemory .rsi .w64 .add = true := by decide +kernel
theorem float_update32 : floatMemory .rsi .w32 .add .w32 = true := by decide +kernel
theorem rejects_float_index : floatMemory .rdi .w64 .add = false := by decide +kernel
theorem rejects_float_size : floatMemory .rsi .w32 .add = false := by decide +kernel
theorem rejects_float_alu : floatMemory .rsi .w64 .sub = false := by decide +kernel

def floatGuard (dbl : Bool) (cc : Cond) :=
  let ir : Proc := ⟨[],#[⟨[],[.call (some 0) (compareTag true) [],.const 1 1,.const 2 0,
    .unop 3 (.fpCond .gtU) 0,.select 4 (.choose .w32) 3 1 2],.ret (some 4)⟩]⟩
  checkX86CfgTv ir #[.ucomis dbl 0 1,.movImm .w32 .rax 0,.movImm .w32 .r10 1,
    .cmovReg cc .w32 .rax .r10,.ret] ⟨0,5,#[⟨0,[]⟩],#[]⟩

theorem float_guard : floatGuard true .gtU = true := by decide +kernel
theorem rejects_float_precision : floatGuard false .gtU = false := by decide +kernel
theorem rejects_float_condition : floatGuard true .geU = false := by decide +kernel

-- As in the audio clamp, two paths can have the same scalar imports
-- even though one of them executes an XMM copy before the join.
def floatArm (cc : Cond) :=
  let ir : Proc := ⟨[],#[
    ⟨[],[.call (some 0) (compareTag false) [],.const 1 1,.const 2 0,
      .unop 3 (.fpCond .gtU) 0,.select 4 (.choose .w32) 3 1 2],.condBr 4 ⟨1,[]⟩ ⟨2,[]⟩⟩,
    ⟨[],[],.br ⟨2,[]⟩⟩,⟨[],[],.ret none⟩]⟩
  checkX86CfgTv ir #[.ucomis false 0 1,.movImm .w32 .rax 0,.movImm .w32 .r10 1,
    .cmovReg cc .w32 .rax .r10,.testReg .w64 .rax .rax,.jcc .ne 7,.vecPure,.ret]
    ⟨0,8,#[⟨0,[]⟩,⟨7,[]⟩,⟨7,[]⟩],#[]⟩

theorem accepts_float_arm : floatArm .gtU = true := by decide +kernel
theorem rejects_float_arm_guard : floatArm .geU = false := by decide +kernel

-- Both false paths must enter the same reload stub after the last Jcc.
def shortCircuit (pc : Nat) :=
  let ir : Proc := ⟨[0,1],#[
    ⟨[],[.call (some 2) (outputTag 8) [],.binop 3 .andThen 0 1],.condBr 3 ⟨1,[]⟩ ⟨2,[]⟩⟩,
    ⟨[],[],.ret none⟩,⟨[],[.call none inputTag [2]],.br ⟨1,[]⟩⟩]⟩
  checkX86CfgTv ir #[.vecToGpr .rax .w64 .w64,.stackStore .rax 0 false,
    .cmpImm .w64 .rdi 0,.jcc .eq 6,.cmpImm .w64 .rsi 0,.jcc .ne 8,
    .stackLoad .rax 0 false,.gprToVec .rax,.ret]
    ⟨0,9,#[⟨0,[(0,.reg .rdi),(1,.reg .rsi)]⟩,⟨8,[]⟩,⟨pc,[(2,.frameSlot 0)]⟩],#[]⟩

theorem accepts_float_join : shortCircuit 6 = true := by decide +kernel
theorem rejects_early_cut : shortCircuit 4 = false := by decide +kernel

-- A spilled return word and a cycle-breaking scratch word are distinct
-- replies. Each must re-enter the XMM bank in the requested order.
def shuffle (first second : Reg) :=
  let ir : Proc := ⟨[],#[⟨[],[.call none "f" [],.call (some 0) (outputTag 8) [],
    .call (some 1) (outputTag 8) [],.call none inputTag [0],.call none inputTag [1]],.ret none⟩]⟩
  checkX86CfgTv ir #[.callSafe "f" false [] false,.vecToGpr .rax .w64 .w64,
    .stackStore .rax 0 false,.vecToGpr .r10 .w64 .w64,.vecPure,.stackLoad .rax 0 false,
    .gprToVec first,.gprToVec second,.ret] ⟨0,9,#[⟨0,[]⟩],#[]⟩

theorem accepts_shuffle : shuffle .rax .r10 = true := by decide +kernel
theorem rejects_swapped_replies : shuffle .r10 .rax = false := by decide +kernel
theorem rejects_lost_scratch : shuffle .rax .rax = false := by decide +kernel

def layoutLoad (disp : Int) :=
  let ops := [.const 1 13,.const 2 0] ++ foldedLayoutLoad 2 0 1 8 8 16
  let mem : VecMem := ⟨{base := some .rdi,disp},.narrow .w64⟩
  checkX86CfgTv ⟨[0],#[⟨[],ops,.ret none⟩]⟩ #[.vecLoad false mem,.ret]
    ⟨0,2,#[⟨0,[(0,.reg .rdi)]⟩],#[]⟩

theorem accepts_layout_load : layoutLoad 120 = true := by decide +kernel
theorem rejects_lost_offset : layoutLoad 104 = false := by decide +kernel

-- Only one byte is accessible. Inactive lanes must neither fault nor
-- leak the previous contents of the destination into the comparison.
private def byteTail : Bool := Id.run do
  let buf : Region := ⟨0,1,true,false,true,fun _ => 0xff,[],0⟩
  let initial : MachineState := {
    pc := 0, regs := ⟨fun _ => 0⟩, flags := {}
    mem := ⟨fun _ => some buf,0⟩, kregs := fun _ => 1
    vregs := fun i => if i == 0 then .allOnes 512 else 0x81 }
  let mem : Mach.VecMem := ⟨⟨some .rdi,none,1,0,none⟩,64⟩
  let d : Mach.VecOperand := ⟨.v0,.w512⟩
  let code : Array MachInsn := #[
    .vecLoadMasked .vmovdqu8 d .k1 true mem,
    .vecPure (.rrr .vpaddb d d ⟨.v1,.w512⟩),
    .vecStoreMasked .vmovdqu8 d .k1 mem,
    .vecToGpr .vpmovmskb .rax ⟨.v0,.w256⟩ .w32 .w32]
  let .next a := stepScalar code initial 1 | return false
  let .next b := stepScalar code a 1 | return false
  let .next c := stepScalar code b 1 | return false
  let .next e := stepScalar code c 1 | return false
  return a.vregs 0 == 0xff && b.vregs 0 == 0x80 &&
    (c.mem.regions 0).any (fun r => r.bytes 0 == 0x80) && e.regs.get .rax == 1

#guard byteTail

def maskTransfer (k : MaskReg) (w := MaskWidth.w64) (dst := Reg.rax) :=
  let ir : Proc := ⟨[0],#[⟨[],[.call none (maskTag 1 64) [0],
    .call (some 1) (maskOutTag 1 64) []],.ret (some 1)⟩]⟩
  checkX86CfgTv ir #[.kmovFromGpr .w64 .k1 .rdi,.maskAlu .kand .w64 .k1 .k1 .k1,.kmovToGpr w dst k,.ret]
    ⟨0,4,#[⟨0,[(0,.reg .rdi)]⟩],#[]⟩

theorem mask_transfer_ok : maskTransfer .k1 = true := by decide +kernel
theorem rejects_wrong_mask_reg : maskTransfer .k2 = false := by decide +kernel
theorem rejects_wrong_mask_width : maskTransfer .k1 .w32 = false := by decide +kernel
theorem rejects_wrong_mask_dst : maskTransfer .k1 .w64 .rcx = false := by decide +kernel

def switchTable (targets : Array Nat) :=
  let ir : Proc := ⟨[0], #[
    ⟨[], [], .switch 0 ⟨5, []⟩ [⟨1, []⟩, ⟨2, []⟩, ⟨3, []⟩, ⟨4, []⟩]⟩,
    ⟨[], [.const 1 10], .ret (some 1)⟩,
    ⟨[], [.const 1 20], .ret (some 1)⟩,
    ⟨[], [.const 1 30], .ret (some 1)⟩,
    ⟨[], [.const 1 40], .ret (some 1)⟩,
    ⟨[], [.const 1 99], .ret (some 1)⟩]⟩
  let code : Array Insn := #[
    .jmpTable .rdi .r10 .r11 9 targets,
    .movImm .w64 .rax 10, .ret,
    .movImm .w64 .rax 20, .ret,
    .movImm .w64 .rax 30, .ret,
    .movImm .w64 .rax 40, .ret,
    .movImm .w64 .rax 99, .ret]
  let cuts : Array (Cut Reg) := #[
    ⟨0, [(0, .reg .rdi)]⟩,
    ⟨1, []⟩, ⟨3, []⟩, ⟨5, []⟩, ⟨7, []⟩, ⟨9, []⟩]
  checkX86CfgTv ir code ⟨0, 11, cuts, #[]⟩

theorem accepts_jmp_table : switchTable #[1, 3, 5, 7] = true := by decide +kernel
theorem rejects_swapped_jmp_table : switchTable #[1, 5, 3, 7] = false := by decide +kernel

def tailTable (targets : Array String) (defName := "op_halt") :=
  let ir : Proc := ⟨[0, 1], #[
    ⟨[], [], .tailCallTable 0 "op_halt" ["op_add", "op_sub", "op_mul", "op_halt"] [0, 1]⟩]⟩
  let code : Array Insn := #[
    .movReg .w64 .rax .rdi,
    .tailCallTable .rax .r10 .r11 defName targets false [.scalar, .scalar]]
  let cuts : Array (Cut Reg) := #[⟨0, [(0, .reg .rdi), (1, .reg .rsi)]⟩]
  checkX86CfgTv ir code ⟨0, 2, cuts, #[]⟩

theorem accepts_tail_table : tailTable #["op_add", "op_sub", "op_mul", "op_halt"] = true := by decide +kernel
theorem rejects_swapped_tail_table : tailTable #["op_add", "op_mul", "op_sub", "op_halt"] = false := by decide +kernel
theorem rejects_wrong_default_tail_table : tailTable #["op_add", "op_sub", "op_mul", "op_halt"] "op_add" = false := by decide +kernel

-- End-to-end concrete execution through stepScalar covering VBMI, VBMI2,
-- opmask comparisons, vpmovb2m, opmask bitwise ALU, and kmovToGpr.
private def vbmiPipeline : Bool := Id.run do
  let z0 : Mach.VecOperand := ⟨.v0,.w512⟩
  let z1 : Mach.VecOperand := ⟨.v1,.w512⟩
  let z2 : Mach.VecOperand := ⟨.v2,.w512⟩
  let z3 : Mach.VecOperand := ⟨.v3,.w512⟩
  let initial : MachineState := {
    pc := 0, regs := ⟨fun _ => 0⟩, flags := {}, mem := ⟨fun _ => none,0⟩
    vregs := fun i =>
      if i == 0 then 0x44332211
      else if i == 1 then 0x00010203
      else if i == 2 then 0x80008080
      else 0xaabbccdd }
  let code : Array MachInsn := #[
    .vecPure (.rrr .vpermb z3 z1 z0),
    .vecToMask .k1 z2,
    .vecCmpMask false .k2 z3 z0,
    .maskAlu .kor .w64 .k3 .k1 .k2,
    .maskAlu .knot .w64 .k4 .k1 .k1,
    .vecPure (.maskRR .vpcompressb z1 z0 .k1 true),
    .vecPure (.maskRR .vpexpandb z2 z1 .k1 true),
    .vecPure (.rrr .vpermi2b z1 z0 z3),
    .kmovToGpr .w64 .rax .k1,
    .kmovToGpr .w16 .rcx .k4]
  let mut s := initial
  for _ in [:code.size] do
    let .next s' := stepScalar code s 0 | return false
    s := s'
  return (s.vregs 3).truncate 32 == 0x11223344 &&
    Core.Simd.lane .b8 (s.vregs 3) 4 == 0x11 &&
    s.kregs 1 == 0b1011 &&
    s.kregs 2 == 0 &&
    s.kregs 3 == 0b1011 &&
    -- vpermi2b z1, z0, z3: z1 held 0x00442211 (idx0=0x11->z0[17]=0, idx1=0x22->z0[34]=0, idx2=0x44->z3[4]=0x11)
    Core.Simd.lane .b8 (s.vregs 1) 2 == 0x11 &&
    s.vregs 2 == 0x44002211 &&
    s.regs.get .rax == 0b1011 &&
    s.regs.get .rcx == (0xffff &&& ~~~0b1011)

#guard vbmiPipeline

end MallowCert.X86.Cfg.Audit

#print axioms MallowCert.x86_checkObject_cfg_tv_sound
#print axioms MallowCert.X86.Cfg.checked_oracle
#print axioms MallowCert.X86.Cfg.checked_binary_lane
#print axioms MallowCert.X86.Cfg.status_lanes_sound
open Lean in
run_cmd do
  let env ← getEnv
  let modules := [`MallowCert.X86.CfgTv,`MallowCert.X86.CfgTvFfi,`MallowCert.X86.CfgTvAudit]
  let mut seen : List Name := []
  let mut total := 0
  let mut used : List Name := []
  for (name,ci) in env.constants do
    let mod := if let some i := env.getModuleIdxFor? name then
        env.header.moduleNames[i.toNat]! else env.header.mainModule
    unless modules.contains mod do continue
    if ci matches .axiomInfo _ then throwError "Unexpected x86 CFG-TV axiom {name}"
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete x86 CFG-TV declaration {name}"
    if ci.isTheorem then
      unless seen.contains mod do seen := mod :: seen
      total := total + 1
      for ax in ← collectAxioms name do
        unless [``propext,``Classical.choice,``Quot.sound].contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
        unless used.contains ax do used := ax :: used
  for mod in modules do
    unless seen.contains mod do throwError "{mod} missing from x86 CFG-TV audit"
  logInfo m!"Audited {total} x86 CFG-TV theorems, 0 native bv_decide checks, 0 forbidden axioms, 0 unexpected axioms, 0 sorry. Axioms used: {used}"
#print axioms MallowCert.X86.Cfg.checked_fp
#print axioms MallowCert.X86.Cfg.checked_fp_result
