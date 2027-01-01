import Lean
import MallowCert.X86.CfgTvFfi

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
set_option maxHeartbeats 2000000
theorem accepts_loop : loop .r12 = true := by decide +kernel
theorem rejects_rax : loop .rax = false := by decide +kernel
theorem rejects_rcx : loop .rcx = false := by decide +kernel
theorem rejects_r8 : loop .r8 = false := by decide +kernel
theorem rejects_alias : loop .r12 .r12 = false := by decide +kernel
theorem rejects_alu : loop .r12 .r13 .sub = false := by decide +kernel
theorem rejects_jcc : loop .r12 .r13 .add .ltU = false := by decide +kernel
theorem rejects_missing_move : loop .r12 .r13 .add .geU true = false := by decide +kernel

def spill (off : Int) :=
  checkX86CfgTv ⟨[0,1],#[⟨[],[],.br ⟨1,[]⟩⟩,⟨[],[],.ret (some 0)⟩]⟩
    #[.adjRsp (-16),.stackStore .rdi 0 false,.stackStore .rsi off false,
      .stackLoad .rax 0 false,.adjRsp 16,.ret]
    ⟨0,6,#[⟨0,[(0,.reg .rdi),(1,.reg .rsi)]⟩,⟨2,[(0,.frameSlot 0),(1,.reg .rsi)]⟩],#[some (.frameSlot 0)]⟩

theorem accepts_disjoint : spill 8 = true := by decide +kernel
theorem rejects_overlap : spill 0 = false := by decide +kernel
theorem rejects_partial_overlap : spill 1 = false := by decide +kernel

def vectorTransfer (src dst : Reg) :=
  let ir : Proc := ⟨[0,1],#[⟨[],[.call none inputTag [0],
    .call (some 2) (outputTag 4) []],.ret (some 2)⟩]⟩
  checkX86CfgTv ir #[.gprToVec src,.vecPure,.vecToGpr dst .w32 .w32,.ret]
    ⟨0,4,#[⟨0,[(0,.reg .rdi),(1,.reg .rsi)]⟩],#[]⟩

theorem vector_reply : vectorTransfer .rdi .rax = true := by decide +kernel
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

end MallowCert.X86.Cfg.Audit

#print axioms MallowCert.x86_checkObject_cfg_tv_sound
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
