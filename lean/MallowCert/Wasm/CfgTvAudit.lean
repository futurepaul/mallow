import Lean
import MallowCert.Wasm.CfgTvFfi

namespace MallowCert.Wasm.Cfg.Audit
open Core.CfgTv

def scalar (op : Bin) (localId : Nat) :=
  let f : Func := ⟨⟨[.i32,.i32],some .i32⟩,[],[.get 0,.get localId,.bin .w32 op,.ret,.end]⟩
  let ir : Proc := ⟨[0,1],#[⟨[],[.binop 2 (.bin .w32 .add) 0 1],.ret (some 2)⟩]⟩
  checkWasmCfgTv ⟨1,[f],[],[],[]⟩ f ir ⟨0,5,#[⟨0,abi ir.params⟩],#[]⟩

def guarded (cmp : Cmp) (failure : List WasmInsn) :=
  let f : Func := ⟨⟨[.i32],none⟩,[],
    [.get 0,.iconst .w32 0,.cmp .w32 cmp,.unary (.eqz .w32),.ifThen] ++ failure ++ [.end,.ret,.end]⟩
  let ir : Proc := ⟨[0],#[⟨[],[.const 1 0,.binop 2 (.cmp .w32 .ne) 0 1,.guard 2],.ret none⟩]⟩
  checkWasmCfgTv ⟨1,[f],[],[],[]⟩ f ir ⟨0,f.code.length,#[⟨0,abi ir.params⟩],#[]⟩

def memory (store : Nat) :=
  let f : Func := ⟨⟨[.i32,.i32],none⟩,[],
    [.get 0,.get store,.mem .store32 0 none,.ret,.end]⟩
  let ir : Proc := ⟨[0,1],#[⟨[],[.const 2 0,.store 4 0 2 0 0 1],.ret none⟩]⟩
  checkWasmCfgTv ⟨1,[f],[],[],[]⟩ f ir ⟨0,5,#[⟨0,abi ir.params⟩],#[]⟩

-- A float load and calculation flow through a tee to a store. The same
-- procedure returns an independent integer expression.
def doubles (off : Nat) (op : Bin) :=
  let f : Func := ⟨⟨[.i32,.i32],some .i32⟩,[.f64],
    [.get 0,.get 0,.mem .loadD 0 none,.dconst 0,.float .w64 .add,.tee 2,
     .mem .storeD off none,.get 0,.get 1,.bin .w32 op,.ret,.end]⟩
  let ir : Proc := ⟨[0,1],#[⟨[],[.const 2 0,.load 3 8 false 0 2 0 0,
    .binop 4 (.fp .w64 .add) 3 2,.store 8 0 2 0 0 4,
    .binop 5 (.bin .w32 .add) 0 1],.ret (some 5)⟩]⟩
  checkWasmCfgTv ⟨1,[f],[],[],[]⟩ f ir ⟨0,f.code.length,#[⟨0,abi ir.params⟩],#[]⟩

def floatBranch (cmp : FBin) :=
  let f : Func := ⟨⟨[.f32,.i32,.i32],some .i32⟩,[],
    [.get 0,.fconst 0,.float .w32 cmp,.ifThen,.get 1,.ret,.otherwise,.get 2,.ret,.end,.end]⟩
  let ir : Proc := ⟨[0,1,2],#[
    ⟨[],[.const 3 0,.binop 4 (.fp .w32 .lt) 0 3],.condBr 4 ⟨1,[]⟩ ⟨2,[]⟩⟩,
    ⟨[],[],.ret (some 1)⟩,⟨[],[],.ret (some 2)⟩]⟩
  checkWasmCfgTv ⟨1,[f],[],[],[]⟩ f ir
    ⟨0,f.code.length,#[⟨0,abi ir.params⟩,⟨4,[(1,.reg 1)]⟩,⟨7,[(2,.reg 2)]⟩],#[]⟩

def castPair (signed : Bool) :=
  let f : Func := ⟨⟨[.i64],some .i64⟩,[],
    [.get 0,.unary (.convert .w64 .w64 true),.unary (.sat .w64 .w64 signed),.ret,.end]⟩
  let ir : Proc := ⟨[0],#[⟨[],[.unop 1 (.un (.convert .w64 .w64 true)) 0,
    .unop 2 (.un (.sat .w64 .w64 true)) 1],.ret (some 2)⟩]⟩
  checkWasmCfgTv ⟨1,[f],[],[],[]⟩ f ir ⟨0,f.code.length,#[⟨0,abi ir.params⟩],#[]⟩

def jumpTable (swap : Bool) :=
  let d2 := if swap then 3 else 2
  let d3 := if swap then 2 else 3
  -- 0..4: 5 nested blocks (def=4, c3=3, c2=2, c1=1, c0=0)
  -- 5..12: clamp i64 arg 0 to i32 in [0..4] and br_table [0,1,d2,d3] 4
  -- 13..15: end; i32.const 10; ret  (cut 1 at pc 14)
  -- 16..18: end; i32.const 20; ret  (cut 2 at pc 17)
  -- 19..21: end; i32.const 30; ret  (cut 3 at pc 20)
  -- 22..24: end; i32.const 40; ret  (cut 4 at pc 23)
  -- 25..27: end; i32.const 99; ret  (cut 5 at pc 26)
  -- 28: end (func)
  let f : Func := ⟨⟨[.i64],some .i32⟩,[],[
    .block,.block,.block,.block,.block,
    .get 0,.unary .wrap,.iconst .w32 4,.get 0,.iconst .w64 4,.cmp .w64 .ltU,.select,
    .brTable [0,1,d2,d3] 4,
    .end,.iconst .w32 10,.ret,
    .end,.iconst .w32 20,.ret,
    .end,.iconst .w32 30,.ret,
    .end,.iconst .w32 40,.ret,
    .end,.iconst .w32 99,.ret,
    .end]⟩
  let ir : Proc := ⟨[0],#[
    ⟨[],[],.switch 0 ⟨5,[]⟩ [⟨1,[]⟩,⟨2,[]⟩,⟨3,[]⟩,⟨4,[]⟩]⟩,
    ⟨[],[.const 1 10],.ret (some 1)⟩,
    ⟨[],[.const 2 20],.ret (some 2)⟩,
    ⟨[],[.const 3 30],.ret (some 3)⟩,
    ⟨[],[.const 4 40],.ret (some 4)⟩,
    ⟨[],[.const 5 99],.ret (some 5)⟩]⟩
  checkWasmCfgTv ⟨1,[f],[],[],[]⟩ f ir
    ⟨0,f.code.length,#[⟨0,abi ir.params⟩,⟨14,[]⟩,⟨17,[]⟩,⟨20,[]⟩,⟨23,[]⟩,⟨26,[]⟩],#[]⟩

def tailTable (swap : Bool) :=
  let sig : Signature := ⟨[.i64, .i64], some .i64⟩
  let stub : Func := ⟨sig, [], [.get 1, .ret, .end]⟩
  let f : Func := ⟨sig, [], [
    .get 0, .get 1,
    .get 0, .unary .wrap, .iconst .w32 3, .get 0, .iconst .w64 3, .cmp .w64 .ltU, .select,
    .returnCallIndirect 0, .end]⟩
  let ir : Proc := ⟨[0, 1], #[
    ⟨[], [], .tailCallTable 0 "3" ["1", "2", "3"] [0, 1]⟩]⟩
  let tbl := if swap then [1, 3, 2, 3] else [1, 2, 3, 3]
  checkWasmCfgTv ⟨1, [f, stub, stub, stub], [], [], tbl⟩ f ir
    ⟨0, f.code.length, #[⟨0, abi ir.params⟩], #[]⟩

set_option maxRecDepth 8192
theorem accepts_add : scalar .add 1 = true := by decide +kernel
theorem rejects_sub : scalar .sub 1 = false := by decide +kernel
theorem rejects_local : scalar .add 0 = false := by decide +kernel
theorem accepts_guard : guarded .ne [.unreachable] = true := by decide +kernel
theorem rejects_missing_guard_trap : guarded .ne [] = false := by decide +kernel
theorem rejects_guard_ret : guarded .ne [.ret] = false := by decide +kernel
theorem rejects_inverted_guard : guarded .eq [.unreachable] = false := by decide +kernel

theorem accepts_store : memory 1 = true := by decide +kernel
theorem rejects_store : memory 0 = false := by decide +kernel

theorem accepts_doubles : doubles 0 .add = true := by decide +kernel
theorem rejects_double_offset : doubles 8 .add = false := by decide +kernel
theorem rejects_double_integer_op : doubles 0 .sub = false := by decide +kernel
theorem accepts_float_branch : floatBranch .lt = true := by decide +kernel
theorem rejects_float_branch : floatBranch .ge = false := by decide +kernel
theorem accepts_cast_pair : castPair true = true := by decide +kernel
theorem rejects_cast_sign : castPair false = false := by decide +kernel
theorem accepts_jump_table : jumpTable false = true := by decide +kernel
theorem rejects_swapped_jump_table : jumpTable true = false := by decide +kernel
theorem accepts_tail_table : tailTable false = true := by decide +kernel
theorem rejects_swapped_tail_table : tailTable true = false := by decide +kernel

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
