import Lean
import MallowCert.Ptx.CfgTvFfi

namespace MallowCert.Ptx.Cfg.Audit
open Core.CfgTv

def exampleTv (op : Op) (space : Space) (k : Nat) (sync : Bool) :=
  let insns : Array PtxInsn := #[
    .alu .mov .u64 (.r 0) [.imm 16],
    .alu op .u32 (.r 1) [.imm k,.imm 2],
    .mem true space .u32 (.r 0) [.r 1],
    if sync then .barrier else .label "skip",
    .ret]
  let m : PtxModule := ⟨"probe",[],[],32,[],[],insns⟩
  let ir : Proc := ⟨[],#[⟨[],[.const 0 16,.const 1 1,.const 2 2,.binop 3 (.bin .add32) 1 2,
    .call none "st.shared.u32" [0,3],.call none "bar.sync" []],.ret none⟩]⟩
  checkPtxCfgTv m ir ⟨0,5,#[⟨0,[]⟩],#[]⟩

set_option maxRecDepth 8192
theorem accepts : exampleTv .addOp .shared 1 true = true := by decide +kernel
theorem rejects_op : exampleTv .subOp .shared 1 true = false := by decide +kernel
theorem rejects_space : exampleTv .addOp .global 1 true = false := by decide +kernel
theorem rejects_const : exampleTv .addOp .shared 2 true = false := by decide +kernel
theorem rejects_sync : exampleTv .addOp .shared 1 false = false := by decide +kernel

end MallowCert.Ptx.Cfg.Audit

#print axioms MallowCert.Ptx.ptx_check_cfg_tv_sound
#print axioms MallowCert.Ptx.Cfg.status_sound
#print axioms MallowCert.Ptx.ptx_checkObject_cfg_tv_sound
open Lean in
run_cmd do
  let env ← getEnv
  let modules := [`MallowCert.Ptx.CfgTv,`MallowCert.Ptx.CfgTvFfi,`MallowCert.Ptx.CfgTvAudit]
  let mut seen : List Name := []
  let mut total := 0
  let mut used : List Name := []
  for (name,ci) in env.constants do
    let mod := if let some i := env.getModuleIdxFor? name then
        env.header.moduleNames[i.toNat]! else env.header.mainModule
    unless modules.contains mod do continue
    if ci matches .axiomInfo _ then throwError "Unexpected PTX CFG-TV axiom {name}"
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete PTX CFG-TV declaration {name}"
    if ci.isTheorem then
      unless seen.contains mod do seen := mod :: seen
      total := total + 1
      for ax in ← collectAxioms name do
        unless [``propext,``Classical.choice,``Quot.sound].contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
        unless used.contains ax do used := ax :: used
  for mod in modules do
    unless seen.contains mod do throwError "{mod} missing from PTX CFG-TV audit"
  logInfo m!"Audited {total} PTX CFG-TV theorems, 0 native bv_decide checks, 0 forbidden axioms, 0 unexpected axioms, 0 sorry. Axioms used: {used}"
#print axioms MallowCert.Ptx.Cfg.transitions_of_advance
