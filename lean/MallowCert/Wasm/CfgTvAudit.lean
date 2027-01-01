import Lean
import MallowCert.Wasm.CfgTvFfi

namespace MallowCert.Wasm.Cfg.Audit
open Core.CfgTv

def scalar (op : Bin) (localId : Nat) :=
  let f : Func := ⟨⟨[.i32,.i32],some .i32⟩,[],[.get 0,.get localId,.bin .w32 op,.ret,.end]⟩
  let ir : Proc := ⟨[0,1],#[⟨[],[.binop 2 (.bin .w32 .add) 0 1],.ret (some 2)⟩]⟩
  checkWasmCfgTv ⟨1,[f],[],[]⟩ f ir ⟨0,5,#[⟨0,abi ir.params⟩],#[]⟩

def memory (store : Nat) :=
  let f : Func := ⟨⟨[.i32,.i32],none⟩,[],
    [.get 0,.get store,.mem .store32 0 none,.ret,.end]⟩
  let ir : Proc := ⟨[0,1],#[⟨[],[.const 2 0,.store 4 0 2 0 0 1],.ret none⟩]⟩
  checkWasmCfgTv ⟨1,[f],[],[]⟩ f ir ⟨0,5,#[⟨0,abi ir.params⟩],#[]⟩

-- A float load and calculation flow through a tee to a store. The same
-- procedure returns an independent integer expression.
def doubles (off : Nat) (op : Bin) :=
  let f : Func := ⟨⟨[.i32,.i32],some .i32⟩,[.f64],
    [.get 0,.get 0,.mem .loadD 0 none,.dconst 0,.float .w64 .add,.tee 2,
     .mem .storeD off none,.get 0,.get 1,.bin .w32 op,.ret,.end]⟩
  let ir : Proc := ⟨[0,1],#[⟨[],[.const 2 0,.load 3 8 false 0 2 0 0,
    .call (some 4) (floatTag .w64 .add) [3,2],.store 8 0 2 0 0 4,
    .binop 5 (.bin .w32 .add) 0 1],.ret (some 5)⟩]⟩
  checkWasmCfgTv ⟨1,[f],[],[]⟩ f ir ⟨0,f.code.length,#[⟨0,abi ir.params⟩],#[]⟩

def floatBranch (cmp : FBin) :=
  let f : Func := ⟨⟨[.f32,.i32,.i32],some .i32⟩,[],
    [.get 0,.fconst 0,.float .w32 cmp,.ifThen,.get 1,.ret,.otherwise,.get 2,.ret,.end,.end]⟩
  let ir : Proc := ⟨[0,1,2],#[
    ⟨[],[.const 3 0,.call (some 4) (floatTag .w32 .lt) [0,3]],.condBr 4 ⟨1,[]⟩ ⟨2,[]⟩⟩,
    ⟨[],[],.ret (some 1)⟩,⟨[],[],.ret (some 2)⟩]⟩
  checkWasmCfgTv ⟨1,[f],[],[]⟩ f ir
    ⟨0,f.code.length,#[⟨0,abi ir.params⟩,⟨4,[(1,.reg 1)]⟩,⟨7,[(2,.reg 2)]⟩],#[]⟩

def castPair (signed : Bool) :=
  let f : Func := ⟨⟨[.i64],some .i64⟩,[],
    [.get 0,.unary (.convert .w64 .w64 true),.unary (.sat .w64 .w64 signed),.ret,.end]⟩
  let ir : Proc := ⟨[0],#[⟨[],[.call (some 1) (unaryTag (.convert .w64 .w64 true)) [0],
    .call (some 2) (unaryTag (.sat .w64 .w64 true)) [1]],.ret (some 2)⟩]⟩
  checkWasmCfgTv ⟨1,[f],[],[]⟩ f ir ⟨0,f.code.length,#[⟨0,abi ir.params⟩],#[]⟩

set_option maxRecDepth 8192
theorem accepts_add : scalar .add 1 = true := by decide +kernel
theorem rejects_sub : scalar .sub 1 = false := by decide +kernel
theorem rejects_local : scalar .add 0 = false := by decide +kernel
theorem accepts_store : memory 1 = true := by decide +kernel
theorem rejects_store : memory 0 = false := by decide +kernel

theorem accepts_doubles : doubles 0 .add = true := by decide +kernel
theorem rejects_double_offset : doubles 8 .add = false := by decide +kernel
theorem rejects_double_integer_op : doubles 0 .sub = false := by decide +kernel
theorem accepts_float_branch : floatBranch .lt = true := by decide +kernel
theorem rejects_float_branch : floatBranch .ge = false := by decide +kernel
theorem accepts_cast_pair : castPair true = true := by decide +kernel
theorem rejects_cast_sign : castPair false = false := by decide +kernel

end MallowCert.Wasm.Cfg.Audit

#print axioms MallowCert.Wasm.checkWasmCfgTv_sound
#print axioms MallowCert.Wasm.Cfg.status_sound
#print axioms MallowCert.Wasm.wasm_checkObject_cfg_tv_sound
open Lean in
run_cmd do
  let env ← getEnv
  let modules := [`MallowCert.Wasm.CfgTv,`MallowCert.Wasm.CfgTvFfi,`MallowCert.Wasm.CfgTvAudit]
  let mut seen : List Name := []
  let mut total := 0
  let mut used : List Name := []
  for (name,ci) in env.constants do
    let mod := if let some i := env.getModuleIdxFor? name then
        env.header.moduleNames[i.toNat]! else env.header.mainModule
    unless modules.contains mod do continue
    if ci matches .axiomInfo _ then throwError "Unexpected wasm32 CFG-TV axiom {name}"
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete wasm32 CFG-TV declaration {name}"
    if ci.isTheorem then
      unless seen.contains mod do seen := mod :: seen
      total := total + 1
      for ax in ← collectAxioms name do
        unless [``propext,``Classical.choice,``Quot.sound].contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
        unless used.contains ax do used := ax :: used
  for mod in modules do
    unless seen.contains mod do throwError "{mod} missing from wasm32 CFG-TV audit"
  logInfo m!"Audited {total} wasm32 CFG-TV theorems, 0 native bv_decide checks, 0 forbidden axioms, 0 unexpected axioms, 0 sorry. Axioms used: {used}"
