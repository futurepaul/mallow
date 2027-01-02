import X86Step
import Arm64Step
import WasmStep
import PtxStep

namespace DeterministicSim
open MallowCert MallowCert.Spec MallowCert.Core.Ieee754
open FpFormat
set_option maxRecDepth 8192

def xCode : Option (Array MachInsn) := do
  let m ← decodeWireMachModule Impl.artifact.cert
  return (← m.procs.find? (·.name == Impl.step_proc.name)).insns

def armCode := (Arm64.decodeArm64Cert Arm64Impl.artifact.cert).map (·.1.code)

def sse (op : Mach.SseOp) (a b : Mach.VecReg) : MachInsn :=
  .vecPure (.sse op ⟨a,.w128⟩ ⟨b,.w128⟩)

def xBody := #[sse .mulss .v2 .v3, sse .addss .v1 .v2,
  sse .mulss .v1 .v3, sse .addss .v0 .v1, MachInsn.ret]

def armBody : Array Arm64.Arm64Insn := #[
  .fp .w32 .v19 (.binary .fmul .v2 .v3), .fp .w32 .v19 (.binary .fadd .v1 .v19),
  .fp .w32 .v19 (.binary .fmul .v19 .v3), .fp .w32 .v0 (.binary .fadd .v0 .v19), .ret]

def xShape : List MachInsn → Bool
  | [.vecPure (.sse .mulss ⟨.v2,.w128⟩ ⟨.v3,.w128⟩),
     .vecPure (.sse .addss ⟨.v1,.w128⟩ ⟨.v2,.w128⟩),
     .vecPure (.sse .mulss ⟨.v1,.w128⟩ ⟨.v3,.w128⟩),
     .vecPure (.sse .addss ⟨.v0,.w128⟩ ⟨.v1,.w128⟩), .ret] => true
  | _ => false

def armShape : List Arm64.Arm64Insn → Bool
  | [.fp .w32 .v19 (.binary .fmul .v2 .v3), .fp .w32 .v19 (.binary .fadd .v1 .v19),
     .fp .w32 .v19 (.binary .fmul .v19 .v3), .fp .w32 .v0 (.binary .fadd .v0 .v19), .ret] => true
  | _ => false

def xOK := xCode.any (xShape ·.toList)
def armOK := armCode.any (armShape ·.toList)
#guard xOK
#guard armOK
theorem x_code {body : Option (Array MachInsn)}
    (ok : body.any (xShape ·.toList)) : body = some xBody := by
  cases body <;> simp only [Option.any, Bool.false_eq_true] at ok
  rename_i code
  unfold xShape at ok
  split at ok <;> try contradiction
  rename_i eq
  apply congrArg some
  have e := congrArg List.toArray eq
  rw [Array.toArray_toList] at e
  exact e
theorem arm_code {body : Option (Array Arm64.Arm64Insn)}
    (ok : body.any (armShape ·.toList)) : body = some armBody := by
  cases body <;> simp only [Option.any, Bool.false_eq_true] at ok
  rename_i code
  unfold armShape at ok
  split at ok <;> try contradiction
  rename_i eq
  apply congrArg some
  have e := congrArg List.toArray eq
  rw [Array.toArray_toList] at e
  exact e

abbrev F := BitVec 32
abbrev add (p : FpProfile) := binary32.add p .rne
abbrev mul (p : FpProfile) := binary32.mul p .rne

def step (p : FpProfile) (pos vel acc dt : F) :=
  add p pos (mul p (add p vel (mul p acc dt)) dt)

def Safe (pos vel acc dt : F) : Prop :=
  let dv := mul x86SseProfile acc dt
  let v := add x86SseProfile vel dv
  let dx := mul x86SseProfile v dt
  binary32.isNaN dv = false ∧ binary32.isNaN v = false ∧
  binary32.isNaN dx = false ∧ binary32.isNaN (add x86SseProfile pos dx) = false

theorem agree (pos vel acc dt : F) (safe : Safe pos vel acc dt) :
    binary32.Agree (fun p => step p pos vel acc dt) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := safe
  have a := binary32.eval_agree .mul .rne acc dt 0 h₁
  have b := binary32.eval_agree .add .rne vel (mul x86SseProfile acc dt) 0 h₂
  have c := binary32.eval_agree .mul .rne (add x86SseProfile vel (mul x86SseProfile acc dt)) dt 0 h₃
  have d := binary32.eval_agree .add .rne pos (mul x86SseProfile
    (add x86SseProfile vel (mul x86SseProfile acc dt)) dt) 0 h₄
  simp only [FpFormat.Agree,step,add,mul,FpFormat.mul,FpFormat.add] at a b c d ⊢
  exact ⟨by rw [← a.1,← b.1,← c.1,d.1],
    by rw [← a.2.1,← b.2.1,← c.2.1,d.2.1],
    by rw [← a.2.2,← b.2.2,← c.2.2,d.2.2]⟩

def word (v : F) : Word64 := v.zeroExtend 64
def args (x v a t : F) := [word x, word v, word a, word t]

private theorem low (x : F) : (word x).truncate 32 = x := by simp [word]

theorem wasm (x v a t : F) :
    WasmImpl.step_spec 1 (args x v a t) (fun _ _ => 0) =
      .ret (some (word (step wasm32Profile x v a t))) := by
  let op := fun o x y => Wasm.Cfg.eval (.fp .w32 o) x y 0
  have plus (x y : F) : op .add (word x) (word y) = word (add wasm32Profile x y) := by
    change BitVec.ofNat 64 (add wasm32Profile ((word x).truncate 32) ((word y).truncate 32)).toNat = _
    rw [low,low,BitVec.ofNat_toNat]; rfl
  have times (x y : F) : op .mul (word x) (word y) = word (mul wasm32Profile x y) := by
    change BitVec.ofNat 64 (mul wasm32Profile ((word x).truncate 32) ((word y).truncate 32)).toNat = _
    rw [low,low,BitVec.ofNat_toNat]; rfl
  change Trace.ret (some (op .add (word x) (op .mul (op .add (word v)
    (op .mul (word a) (word t))) (word t)))) = _
  rw [times,plus,times,plus]
  rfl

def replies (addr : Word64) (x v a t : F) : Replies := fun b i => if b != 0 then 0 else
  [addr, 1, word x, word v, word a, word t][i]?.getD 0

def store (addr : Word64) (x v a t result : F) : Trace :=
  .effect (.call "param.u64.param_dst_ptr") [] addr <|
  .effect (.call "param.u64.param_dst_len") [] 1 <|
  .effect (.call "param.f32.param_pos") [] (word x) <|
  .effect (.call "param.f32.param_vel") [] (word v) <|
  .effect (.call "param.f32.param_acc") [] (word a) <|
  .effect (.call "param.f32.param_dt") [] (word t) <|
  .effect (.call "st.global.f32") [addr,word result] 0 (.ret none)

theorem ptx (addr : Word64) (x v a t : F) :
    PtxImpl.step_spec 3 [] (replies addr x v a t) =
      store addr x v a t (step ptxRnProfile x v a t) := by
  let op := fun o x y => Ptx.Cfg.eval (.fp o false) x y 0
  let mov := fun x => Ptx.Cfg.eval .low x 0 0
  have plus (x y : F) : op .add (word x) (word y) = word (add ptxRnProfile x y) := by
    change word (add ptxRnProfile ((word x).truncate 32) ((word y).truncate 32)) = _
    rw [low,low]
  have times (x y : F) : op .mul (word x) (word y) = word (mul ptxRnProfile x y) := by
    change word (mul ptxRnProfile ((word x).truncate 32) ((word y).truncate 32)) = _
    rw [low,low]
  have copy (x : F) : mov (word x) = word x := by
    change BitVec.ofNat 64 (((word x).truncate 32).toNat) = _
    rw [low,BitVec.ofNat_toNat]; rfl
  let ptr := Ptx.Cfg.eval (.bin .add64) addr (Ptx.Cfg.eval (.bin .mul64) 0 4 0) 0
  have ptrEq : ptr = addr := by
    change BitVec.ofNat 64 ((addr.toNat + 0) % 2^64) = _
    rw [Nat.add_zero,Nat.mod_eq_of_lt addr.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  unfold store
  change Trace.effect _ _ _ (.effect _ _ _ (.effect _ _ _ (.effect _ _ _ (.effect _ _ _
    (.effect _ _ _ (.effect _ [ptr,op .add (word x)
      (mov (op .mul (mov (op .add (word v) (mov (op .mul (word a) (word t))))) (word t)))] 0
      (.ret none))))))) = _
  rw [ptrEq,times,copy,plus,copy,times,copy,plus]
  rfl

/-- Execute through RET and read the ABI result lane, not the integer
return slot of the safety projection. -/
def xRun (code : Array MachInsn) : Nat → MachineState → Option F
  | 0, _ => none
  | n+1, s =>
    match stepScalar code s 0 with
    | .next t => xRun code n t
    | .halted => some ((s.vregs 0).truncate 32)
    | _ => none

def xInput (x v a t : F) : MachineState :=
  { pc := 0, flags := {}, regs := ⟨fun _ => 0⟩, mem := { regions := fun _ => none }
    vregs := fun i => ([x,v,a,t][i.val]?.getD 0).zeroExtend 512 }

def xResult (x v a t : F) := xCode.bind fun code => xRun code 5 (xInput x v a t)

def armRun (im : Arm64.Image) : List Arm64.Arm64Insn → Arm64.State → Option F
  | [], _ => none
  | i :: is, s => do
    let u ← Arm64.step im s i
    if i matches .ret then return (u.v .v0).truncate 32
    armRun im is u

def armInput (x v a t : F) : Arm64.State :=
  { sp := 0, v := fun i => ([x,v,a,t][i.code.toNat]?.getD 0).zeroExtend 128 }

def armResult (x v a t : F) := armCode.bind fun code =>
  armRun {Arm64.Cfg.emptyImage with code} code.toList (armInput x v a t)

def armOp (o : Core.ScalarFp.Op) (x y : Arm64.Q) : Arm64.Q :=
  (o.eval arm64DefaultProfile .binary32 (x.truncate 64) (y.truncate 64) 0).zeroExtend 128

theorem arm (ok : armOK) (x v a t : F) : armResult x v a t =
    some (step arm64DefaultProfile x v a t) := by
  unfold armResult
  rw [arm_code ok]
  have narrow (u : F) : (u.zeroExtend 128 |>.truncate 64 |>.truncate binary32.width) = u := by
    change ((u.zeroExtend 128).truncate 64).truncate 32 = _
    simp
  let q := fun (u : F) => u.zeroExtend 128
  have times (x y : F) : armOp .mul (q x) (q y) = q (mul arm64DefaultProfile x y) := by
    simp only [armOp,Core.ScalarFp.Op.eval,q,mul,narrow]
  have plus (x y : F) : armOp .add (q x) (q y) = q (add arm64DefaultProfile x y) := by
    simp only [armOp,Core.ScalarFp.Op.eval,q,add,narrow]
  change some ((armOp .add (q x) (armOp .mul (armOp .add (q v)
    (armOp .mul (q a) (q t))) (q t))).truncate 32) = _
  rw [times,plus,times,plus]
  simp [q,step]

def sseOp (o : Core.ScalarFp.Op) (x y : BitVec 512) : BitVec 512 :=
  let z := o.eval x86SseProfile .binary32 (x.truncate 64) (y.truncate 64) 0
  (x &&& ~~~0xffffffff) ||| ((z.zeroExtend 64).zeroExtend 512 &&& 0xffffffff)

theorem sseLow (o : Core.ScalarFp.Op) (x y : BitVec 512) :
    (sseOp o x y).truncate 32 =
      o.eval x86SseProfile .binary32 (x.truncate 64) (y.truncate 64) 0 := by
  unfold sseOp
  generalize Core.ScalarFp.Op.eval .. = z
  change (x &&& ~~~0xffffffff ||| ((z.zeroExtend 64).zeroExtend 512 &&& 0xffffffff)).truncate 32 = z
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask : 4294967295#32 = BitVec.allOnes 32 := rfl
  simp [hi,mask,show i < binary32.width from hi]
  intro _
  exact BitVec.getElem_allOnes i hi

theorem x86 (ok : xOK) (x v a t : F) : xResult x v a t =
    some (step x86SseProfile x v a t) := by
  unfold xResult
  rw [x_code ok]
  have proj : xBody.map (·.toInsn) = #[.vecPure,.vecPure,.vecPure,.vecPure,.ret] := by
    apply Array.toList_inj.mp
    rw [Array.toList_map]
    rfl
  simp only [Option.bind_some, xRun, stepScalar, proj]
  let q := fun (u : F) => u.zeroExtend 512
  change some ((sseOp .add (q x) (sseOp .mul (sseOp .add (q v)
    (sseOp .mul (q a) (q t))) (q t))).truncate 32) = _
  have times (a b : BitVec 512) :
      (sseOp .mul a b).truncate 32 = mul x86SseProfile (a.truncate 32) (b.truncate 32) := by
    rw [sseLow]
    change mul x86SseProfile ((a.truncate 64).truncate 32) ((b.truncate 64).truncate 32) = _
    simp
  have plus (a b : BitVec 512) :
      (sseOp .add a b).truncate 32 = add x86SseProfile (a.truncate 32) (b.truncate 32) := by
    rw [sseLow]
    change add x86SseProfile ((a.truncate 64).truncate 32) ((b.truncate 64).truncate 32) = _
    simp
  rw [plus,times,plus,times]
  simp [q,step]

/-- The four acceptance checks and the two native instruction lists are
evaluated by #guard. The theorem quantifies over all data, including
subnormal inputs, either sign of zero and non-NaN infinite results.
PTX runs one lane with a one-element output buffer at addr. -/
theorem step_bit_exact_all_four
    (hx : Impl.step_proc.accepted) (ha : Arm64Impl.step_proc.accepted)
    (hw : WasmImpl.step_proc.accepted) (hp : PtxImpl.step_proc.accepted)
    (sx : xOK) (sa : armOK) (addr : Word64) (x v a t : F) (h : Safe x v a t) :
    let out := step x86SseProfile x v a t
    xResult x v a t = some out ∧ armResult x v a t = some out ∧
    WasmImpl.step_spec 1 (args x v a t) (fun _ _ => 0) = .ret (some (word out)) ∧
    PtxImpl.step_spec 3 [] (replies addr x v a t) = store addr x v a t out ∧
    Matches Impl.step_proc [] (Impl.step_spec 1 [] (fun _ _ => 0)) ∧
    Arm64Proc.Matches Arm64Impl.step_proc [] (Arm64Impl.step_spec 1 [] (fun _ _ => 0)) ∧
    WasmProc.Matches WasmImpl.step_proc (args x v a t) (.ret (some (word out))) ∧
    PtxProc.Matches PtxImpl.step_proc [] (store addr x v a t out) := by
  obtain ⟨ea,ew,ep⟩ := agree x v a t h
  have w := (wasm x v a t).trans (congrArg (fun z => Trace.ret (some (word z))) ew.symm)
  have p := (ptx addr x v a t).trans (congrArg (store addr x v a t) ep.symm)
  exact ⟨x86 sx x v a t, (arm sa x v a t).trans (congrArg some ea.symm), w, p,
    Proc.sound hx 1 [] (fun _ _ => 0), Arm64Proc.sound ha 1 [] (fun _ _ => 0),
    w ▸ WasmProc.sound hw 1 (args x v a t) (fun _ _ => 0),
    p ▸ PtxProc.sound hp 3 [] (replies addr x v a t)⟩

#print axioms agree
#print axioms x86
#print axioms arm
#print axioms wasm
#print axioms ptx
#print axioms step_bit_exact_all_four
end DeterministicSim

#guard !({PtxImpl.step_proc with name := "missing"} : MallowCert.Spec.PtxProc).accepted
#guard !({PtxImpl.step_proc with graph := {PtxImpl.step_graph with cuts := #[]}} :
  MallowCert.Spec.PtxProc).accepted
open Lean in
run_cmd do
  let env ← getEnv
  let modules := [`X86Step, `Arm64Step, `WasmStep, `PtxStep, env.header.mainModule]
  let mut seen : NameSet := {}
  let mut count := 0
  for (name, ci) in env.constants do
    let mod := if let some i := env.getModuleIdxFor? name then
        env.header.moduleNames[i.toNat]! else env.header.mainModule
    unless modules.contains mod do continue
    if ci matches .axiomInfo _ then throwError "Unexpected axiom {name}"
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete declaration {name}"
    if ci.isTheorem then
      seen := seen.insert mod
      count := count + 1
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
  for mod in modules do
    unless seen.contains mod do throwError "{mod} missing from specification audit"
  logInfo m!"Audited {count} deterministic simulation theorems, 0 forbidden axioms, 0 sorry"
