/- Fail the build for any unchecked dependency of a project theorem, including
   private declarations and generated helper theorems. -/
import Lean
import MallowCert.ArithFlagsBridge
import MallowCert.Module
import MallowCert.Spatial
import MallowCert.Policy
import MallowCert.Wire
import MallowCert.Object
import MallowCert.X86.ColdSound
import MallowCert.X86.EncodeSound
import MallowCert.X86.Infer
import MallowCert.Ffi

#print axioms MallowCert.X86.Cold.concrete_xmm
#print axioms MallowCert.X86.Cold.run_xmm
#print axioms MallowCert.x86_requires_violated_traps

namespace MallowCert.FuelAudit

/-- In a helper no edge may be cut, even after a subtraction from RBP. -/
def uncharged (mode : Option Reg) (p : Array Insn) (pc next : Nat) : Prop :=
  ∃ i, p[pc]? = some i ∧ next ∈ fuelSucc pc i ∧ (mode.isSome = true → i ≠ fuelSub)

/-- Negative cases apply to the actual resolved code, at any depth and
    independently of the submitted invariants and the ELF contents. -/
inductive Violation (m : ProgramModule) : Option Reg → ProcBundle → Prop where
  | imported {mode} {b : ProcBundle} {pc : Nat} {name io args tailCall result} :
      b.prog[pc]? = some (.callSafe name io args tailCall result) →
      m.procs.find? (·.name == name) = none → Violation m mode b
  | callee {mode} {b c : ProcBundle} {pc : Nat} {name io args tailCall result} :
      b.prog[pc]? = some (.callSafe name io args tailCall result) →
      m.procs.find? (·.name == name) = some c → Violation m none c → Violation m mode b
  | trap {b : ProcBundle} {pc : Nat} : b.prog[pc]? = some .trap → Violation m none b
  | cycle {mode} {b : ProcBundle} {pc} : Relation.TransGen (uncharged mode b.prog) pc pc → Violation m mode b
  | increment {r} {b : ProcBundle} {pc : Nat} :
      b.prog[pc]? = some (.aluImm .add .w64 .rbp 1) → Violation m (some r) b

private theorem atBounded {r p invs} {pc : Nat} {i} (ok : checkFuelProgram r p invs true = true)
    (hi : p[pc]? = some i) : ∃ a, checkFuelAt r p (fuelRanks p) pc i a true = true := by
  have chk := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _
    (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hi).choose)
  cases ha : invs[pc]? with
  | none => simp [hi, ha] at chk
  | some a => exact ⟨a, by simpa [hi, ha] using chk⟩

private theorem noCycle {mode p invs pc} (ok : checkFuelBody mode p invs = true)
    (loop : Relation.TransGen (uncharged mode p) pc pc) : False := by
  let rank := fun j => (fuelRanks p mode.isSome).getD j p.size
  have edge : ∀ {i j}, uncharged mode p i j → rank i < rank j := by
    rintro i j ⟨op, hi, next, regular⟩
    cases mode with
    | some r =>
      obtain ⟨a, chk⟩ := atBounded ok hi
      have ord := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp chk).2 j next)
      exact ord.2.1.resolve_left (regular rfl)
    | none =>
      have chk := List.all_eq_true.mp ok _ (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hi).choose)
      simp only [hi, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
      exact chk.2 j next
  have path : ∀ {i j}, Relation.TransGen (uncharged mode p) i j → rank i < rank j := by
    intro i j h
    induction h with
    | single e => exact edge e
    | tail _ e ih => exact Nat.lt_trans ih (edge e)
  exact Nat.lt_irrefl _ (path loop)

/-- Covers opaque calls, circular helpers, trapping helpers, and missing
    or increasing loop debits even when a call lies on that loop. -/
theorem reject {pb wb elf : ByteArray} {p : ModulePolicy} {wm : WireMachModule}
    (policy : (decodeX86Policy pb).map X86Policy.base = some p)
    (wire : decodeWireMachModule wb = some wm)
    {name r} (fuel : ProcPolicy.mk name (some r) ∈ p.procs)
    (bad : ∀ b ∈ wm.procs, b.name = name →
      Violation wm.toProgramModule (some r) (b.toBundle wm)) :
    checkObjectWithPolicy pb wb elf ≠ 0 := by
  apply checkObjectWithPolicy_rejects_bad_fuel policy wire fuel
  intro b hb eq
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨valid, root, rules⟩ := checkFuelModule_closed accepted
  suffices ∀ {mode c}, Violation wm.toProgramModule mode c → valid mode c → False from
    this (bad b hb eq) root
  intro mode c violation
  induction violation with
  | imported hi absent =>
    intro h
    obtain ⟨_, find, _⟩ := (rules _ _ h).2 _ _ _ _ _ _ hi
    simp [absent] at find
  | callee hi target _ ih =>
    intro h
    obtain ⟨_, find, checked⟩ := (rules _ _ h).2 _ _ _ _ _ _ hi
    rw [target] at find
    cases find
    exact ih checked
  | trap hi =>
    intro h
    have chk := List.all_eq_true.mp (rules _ _ h).1 _
      (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hi).choose)
    simp [hi, acyclicInsn] at chk
  | cycle loop => exact fun h => noCycle (rules _ _ h).1 loop
  | increment hi =>
    intro h
    obtain ⟨a, chk⟩ := atBounded (rules _ _ h).1 hi
    simp [checkFuelAt, fuelSub, fuelRegular, fuelCall] at chk

end MallowCert.FuelAudit

open Lean in
run_cmd do
  let env ← getEnv
  -- Type inference checks field types. Check binder names too, so swapping
  -- two registers cannot silently reverse the generated encoding.
  for t in MallowCert.machSchema do
    let localName := Name.str `MallowCert.Mach t.name
    let owner := if t.kind == .word then ``MallowCert.MachInsn
      else if env.contains localName then localName else Name.str `MallowCert t.name
    for row in t.cases do
      let ctor := Name.str owner row.name
      let some (.ctorInfo ci) := env.find? ctor | throwError "Missing wire constructor {ctor}"
      let mut ty := ci.type
      for (field, _) in row.fields do
        unless ty.isForall && ty.bindingName!.toString == field do
          throwError "Wire field {ctor}.{field} disagrees with the Lean constructor"
        ty := ty.bindingBody!
  for name in [``MallowCert.X86.encode_eq_imp_step_eq, ``MallowCert.X86.encodeProc_sound,
      ``MallowCert.ProcCorrespondence.checked] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on forbidden axiom {ax}"
  let mut theorems : Nat := 0
  for (name, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if [`MallowCert.X86.EncodeSound, `MallowCert.X86.Infer].contains env.header.moduleNames[idx.toNat]! then
        if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
          throwError "Incomplete x86 declaration {name}"
        if let .axiomInfo .. := ci then throwError "Unexpected x86 axiom {name}"
        if ci.isTheorem then
          for ax in ← collectAxioms name do
            unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError "{name} depends on forbidden axiom {ax}"
    unless (`MallowCert).isPrefixOf (privateToUserName name) do continue
    if ci.isAxiom then throwError "Unexpected project axiom {name}"
    unless ci.isTheorem do continue
    theorems := theorems + 1
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on forbidden axiom {ax}"
  logInfo m!"Audited {theorems} MallowCert theorems, 0 native bv_decide checks, 0 forbidden axioms"

-- Exercise each inverse operand template, including high registers, SIB,
-- signed and compressed displacements and symbolic RIP-relative references.
open Lean MallowCert MallowCert.X86 MallowCert.X86.Inverse in
run_cmd do
  let mut tested : Nat := 0
  for f in [sample,
      {sample with r := 10, m := 9, v := 15, k := .k5, z := true, address := ⟨some .r12,some .r15,8,-64,none⟩},
      {sample with r := 31, m := 18, v := 22, k := .k7, address := ⟨some .r13,none,1,64,none⟩,
                   bytes := ⟨#[0,0,1,0,0,0,0,1]⟩},
      {sample with r := 5, m := 6, v := 0, k := .k2, address := ⟨none,none,1,-1,some 42⟩,
                   bytes := ⟨#[0,0,1,0,0,0,0,255]⟩}] do
    for pattern in patterns do
      let i := pattern f
      if !i.wellFormed then continue
      if (checkedEncode 0 i).isNone then throwError "Inverse rejected {repr i}"
      tested := tested + 1
  logInfo m!"Checked {tested} x86 inverse operand samples"
  -- Force an opcode collision in the forward map, including its use in
  -- building the table. Only the independent deterministic winner survives.
  let broken : Emitter := fun sp i => encodeMachInsnBytes sp (if i == .ret then .nop else i)
  let table := buildIndex broken
  unless (checked broken table 0 .ret).isSome != (checked broken table 0 .nop).isSome do
    throwError "x86 inverse missed a simulated RET/NOP collision"

open Lean MallowCert MallowCert.X86 in
run_cmd do
  let addr : Mach.Address := ⟨some .rdi, none, 1, 0, none⟩
  let spellings : List (Int64 → MachInsn) := [
    .movImm .w32 .rax, .cmpImm .w32 .rax, .imulImm .w32 .rax .rbx,
    .aluImm .add .w32 .rax, .aluImm .sub .w32 .rax, .aluImm .xor .w32 .rax,
    .aluImm .and .w32 .rax, .aluImm .or .w32 .rax, .storeImm .w32 ⟨addr,.w32⟩]
  let pairs : List (MachInsn × MachInsn) := [
    (.storeImm .w8 ⟨addr,.w8⟩ (-1), .storeImm .w8 ⟨addr,.w8⟩ 255),
    (.storeImm .w16 ⟨addr,.w16⟩ (-1), .storeImm .w16 ⟨addr,.w16⟩ 65535),
    (.lea .w64 .rax ⟨addr,.w8⟩, .lea .w64 .rax ⟨addr,.w64⟩)]
  for (a,b) in pairs ++ spellings.map (fun f => (f (-1), f 4294967295)) do
    unless a.wellFormed && b.wellFormed && aliases a b && (checkedEncode 0 a).isSome &&
        decide (checkedEncode 0 a = checkedEncode 0 b) do
      throwError "Unrecognized x86 semantic alias {repr a} / {repr b}"
  -- Equal byte strings with a distinct relocation, branch or annotation.
  let globalLoad := fun id disp => MachInsn.loadMem .w64 .rax ⟨⟨none,none,1,disp,some id⟩,.w64⟩
  let erased : List (MachInsn × Int × MachInsn × Int) := [
    (.jmp 1, 0, .jmp 2, 0), (.jcc .eq 1, 0, .jcc .eq 2, 0),
    (.jmp 1, 0, .callSafe 1 false #[] true, 0),
    (.callSafe 1 false #[] false, 0, .callSafe 2 false #[] false, 0),
    (.callSafe 1 false #[] false, 0, .callSafe 1 true #[] false, 0),
    (.callSafe 1 false #[] false, 0, .callSafe 1 false #[.scalar] false, 0),
    (globalLoad 1 0, 0, globalLoad 2 0, 0), (globalLoad 1 0, 0, globalLoad 1 8, 0),
    (.ioSubmit .rax, 0, .ioReclaim .rax, 0), (.ioSubmit .rax, 0, .assertOrder .rax .rbx true, 0),
    (.ioReclaim .rax, 0, .assertOrder .rax .rbx false, 0),
    (.callerStackLoad .w64 .rax 0, 0, .stackLoad .rax 8 false, 0),
    (.callerStackLoad .w32 .rax 0, 0, .loadMem .w32 .rax ⟨⟨some .rsp,none,1,8,none⟩,.w32⟩, 0),
    (.callerStackLoad .w64 .rax 0, -8, .callerStackLoad .w64 .rax 8, 0)]
  for (a,sp,b,sp') in erased do
    let some e := checkedEncode sp a | throwError "Rejected {repr a}"
    let some f := checkedEncode sp' b | throwError "Rejected {repr b}"
    unless e.bytes == f.bytes && decide (e ≠ f ∨ annotation sp a ≠ annotation sp' b) do
      throwError "Lost x86 frame metadata {repr a} / {repr b}"
  -- The raw encoder can express ADD/SUB RSP. The Mach checker reserves
  -- those encodings for adjRsp, whose semantics also update the stack model.
  for (op,n) in [(AluOp.add,(8 : Int64)), (.sub,-8)] do
    let ins := MachInsn.aluImm op .w64 .rsp 8
    let some e := checkedEncode 0 (.adjRsp n) | throwError "Rejected adjRsp"
    unless decide (encodeMachInsnBytes 0 ins = some e) && !ins.wellFormed && (checkedEncode 0 ins).isNone do
      throwError "Invalid ALU write of RSP"
  let some mov := checkedEncode 0 (.movImm .w32 .r11 1) | throwError "Rejected MOV"
  let some zero := checkedEncode 0 (.stackZero 8) | throwError "Rejected stack clear"
  unless mov.bytes.size < zero.bytes.size && mov.bytes == zero.bytes.extract 0 mov.bytes.size do
    throwError "Expected MOV prefix of stack clear"

-- Exercise the object checker independently of the emitter's register
-- numbering, including REX.R/B and the optional prefix on 32-bit cmov.
open Lean MallowCert in
run_cmd do
  let regs : Array Reg := #[.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
                            .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
  let ops : List (Cond × UInt8) := [(.eq, 0x44), (.ne, 0x45), (.ltU, 0x42), (.geU, 0x43),
    (.gtU, 0x47), (.leU, 0x46), (.ltS, 0x4c), (.geS, 0x4d), (.gtS, 0x4f), (.leS, 0x4e),
    (.sign, 0x48), (.notSign, 0x49)]
  for (cond, op) in ops do
    for w in [Width.w32, .w64] do
      for hd : d in [:regs.size] do
        for hs : s in [:regs.size] do
          let rex := (if w == .w64 then 0x48 else 0x40) + 4 * (d / 8) + s / 8
          let modrm := 0xc0 + 8 * (d % 8) + s % 8
          let pre : Array UInt8 := if rex == 0x40 then #[] else #[rex.toUInt8]
          let want := pre ++ #[0x0f, op, modrm.toUInt8]
          let ins := MachInsn.cmovReg cond w regs[d] regs[s]
          unless (X86.encodeMachInsnBytes 0 ins).map (·.bytes.data) == some want do
            throwError "Invalid cmov encoding for {repr cond} {repr w} destination {d} source {s}"

-- GNU as defaults for video rows, {vex3} for older forms. The emitter is checked against the
-- same assembler separately, so neither encoder can drift alone.
open Lean MallowCert in
run_cmd do
  let d : Mach.VecOperand := ⟨.v9, .w256⟩
  let l : Mach.VecOperand := ⟨.v10, .w256⟩
  let y3 : Mach.VecOperand := ⟨.v3, .w256⟩
  let y11 : Mach.VecOperand := ⟨.v11, .w256⟩
  let x11 : Mach.VecOperand := ⟨.v11, .w128⟩
  let x1 : Mach.VecOperand := ⟨.v1, .w128⟩
  let x9 : Mach.VecOperand := ⟨.v9, .w128⟩
  let x10 : Mach.VecOperand := ⟨.v10, .w128⟩
  let golden : List (MachInsn × Array UInt8) := [
    (.setcc .rax .overflow, #[0x0f,0x90,0xc0,0x0f,0xb6,0xc0]),
    (.setcc .r9 .ltU, #[0x41,0x0f,0x92,0xc1,0x45,0x0f,0xb6,0xc9]),
    (.setcc .rsi .noOverflow, #[0x40,0x0f,0x91,0xc6,0x40,0x0f,0xb6,0xf6]),
    (.setcc .rbx .geU, #[0x0f,0x93,0xc3,0x0f,0xb6,0xdb]),
    (.adcReg false .w32 .rdi .rsi, #[0x11,0xf7]),
    (.adcReg false .w64 .r8 .r10, #[0x4d,0x11,0xd0]),
    (.adcReg true .w32 .r8 .r10, #[0x45,0x19,0xd0]),
    (.adcReg true .w64 .rdi .rsi, #[0x48,0x19,0xf7]),
    (.vecPure (.rrr .vaesenc x9 x10 x11), #[0xc4, 0x42, 0x29, 0xdc, 0xcb]),
    (.vecPure (.rrr .vaesenclast x1 x10 x11), #[0xc4, 0xc2, 0x29, 0xdd, 0xcb]),
    (.vecPure (.rri .vaeskeygenassist x9 x11 0x36), #[0xc4, 0x43, 0x79, 0xdf, 0xcb, 0x36]),
    (.vecPure (.rrri .vpclmulqdq x9 x10 x11 0x11), #[0xc4, 0x43, 0x29, 0x44, 0xcb, 0x11]),
    (.vecPure (.sha .sha256rnds2 x9 x11), #[0x45, 0x0f, 0x38, 0xcb, 0xcb]),
    (.vecPure (.sha .sha256msg1 x1 ⟨.v2, .w128⟩), #[0x0f, 0x38, 0xcc, 0xca]),
    (.vecPure (.sha .sha256msg2 x1 x11), #[0x41, 0x0f, 0x38, 0xcd, 0xcb]),
    (.vecPure (.rrr .vpunpcklwd d l y3), #[0xc5, 0x2d, 0x61, 0xcb]),
    (.vecPure (.rrr .vpunpckhwd d l y11), #[0xc4, 0x41, 0x2d, 0x69, 0xcb]),
    (.vecPure (.rrr .vpunpckldq d l y3), #[0xc5, 0x2d, 0x62, 0xcb]),
    (.vecPure (.rrr .vpunpckhdq d l y11), #[0xc4, 0x41, 0x2d, 0x6a, 0xcb]),
    (.vecPure (.rrr .vpunpcklqdq d l y3), #[0xc5, 0x2d, 0x6c, 0xcb]),
    (.vecPure (.rrr .vpunpckhqdq d l y11), #[0xc4, 0x41, 0x2d, 0x6d, 0xcb]),
    (.vecPure (.rrr .vpackusdw d l y3), #[0xc4, 0x62, 0x2d, 0x2b, 0xcb]),
    (.vecPure (.rrr .vpmulhrsw d l y11), #[0xc4, 0x42, 0x2d, 0x0b, 0xcb]),
    (.vecPure (.rrr .vpmulhuw d l y3), #[0xc5, 0x2d, 0xe4, 0xcb]),
    (.vecPure (.rrr .vpmulhw d l y11), #[0xc4, 0x41, 0x2d, 0xe5, 0xcb]),
    (.vecPure (.rrr .vpmuludq d l y3), #[0xc5, 0x2d, 0xf4, 0xcb]),
    (.vecPure (.rrr .vpavgb d l y11), #[0xc4, 0x41, 0x2d, 0xe0, 0xcb]),
    (.vecPure (.rrr .vpaddsw d l y3), #[0xc5, 0x2d, 0xed, 0xcb]),
    (.vecPure (.rrr .vpaddusb d l y11), #[0xc4, 0x41, 0x2d, 0xdc, 0xcb]),
    (.vecPure (.rrr .vpsubsw d l y3), #[0xc5, 0x2d, 0xe9, 0xcb]),
    (.vecPure (.rrr .vpsubusb d l y11), #[0xc4, 0x41, 0x2d, 0xd8, 0xcb]),
    (.vecPure (.rrr .vpmaxsb d l y3), #[0xc4, 0x62, 0x2d, 0x3c, 0xcb]),
    (.vecPure (.rrr .vpminsb d l y11), #[0xc4, 0x42, 0x2d, 0x38, 0xcb]),
    (.vecPure (.rrr .vpminuw d l y3), #[0xc4, 0x62, 0x2d, 0x3a, 0xcb]),
    (.vecPure (.rrr .vphaddd d l y11), #[0xc4, 0x42, 0x2d, 0x02, 0xcb]),
    (.vecPure (.rrr .vpsignw d l y3), #[0xc4, 0x62, 0x2d, 0x09, 0xcb]),
    (.vecPure (.rrr .vpsllvd d l y11), #[0xc4, 0x42, 0x2d, 0x47, 0xcb]),
    (.vecPure (.rrr .vpsravd d l y3), #[0xc4, 0x62, 0x2d, 0x46, 0xcb]),
    (.vecPure (.rrr .vpsrlvd d l y11), #[0xc4, 0x42, 0x2d, 0x45, 0xcb]),
    (.vecPure (.rrr .vpsraw d l x11), #[0xc4, 0x41, 0x2d, 0xe1, 0xcb]),
    (.vecPure (.rr .vpmovsxwd d x11), #[0xc4, 0x42, 0x7d, 0x23, 0xcb]),
    (.vecPure (.rr .vpmovzxwd d x11), #[0xc4, 0x42, 0x7d, 0x33, 0xcb]),
    (.vecPure (.rri .vpermq d y11 0xd8), #[0xc4, 0x43, 0xfd, 0x00, 0xcb, 0xd8]),
    (.vecPure (.rri .vpshuflw d y3 0xd8), #[0xc5, 0x7f, 0x70, 0xcb, 0xd8]),
    (.vecPure (.rri .vpslldq d y11 0xd8), #[0xc4, 0xc1, 0x35, 0x73, 0xfb, 0xd8]),
    (.vecPure (.rri .vpsrldq d y3 0xd8), #[0xc5, 0xb5, 0x73, 0xdb, 0xd8]),
    (.vecPure (.rri .vpsrlq d y11 0xd8), #[0xc4, 0xc1, 0x35, 0x73, 0xd3, 0xd8]),
    (.vecPure (.rrri .vpalignr d l y11 0xa5), #[0xc4, 0x43, 0x2d, 0x0f, 0xcb, 0xa5]),
    (.vecPure (.rrri .vpblendd d l y11 0xa5), #[0xc4, 0x43, 0x2d, 0x02, 0xcb, 0xa5]),
    (.vecPure (.rrri .vpblendw d l y11 0xa5), #[0xc4, 0x43, 0x2d, 0x0e, 0xcb, 0xa5]),
    (.vecPure (.rrri .vperm2i128 d l y11 0xa5), #[0xc4, 0x43, 0x2d, 0x46, 0xcb, 0xa5]),
    (.vecPure (.rrri .vinserti128 d l x11 0xa5), #[0xc4, 0x43, 0x2d, 0x38, 0xcb, 0xa5]),
    (.vecPure (.vpblendvb d l y11 ⟨.v15, .w256⟩), #[0xc4, 0x43, 0x2d, 0x4c, 0xcb, 0xf0]),
    (.vecLoad .vbroadcasti128 false d ⟨⟨some .r8, some .r15, 4, 64, none⟩, 16⟩, #[0xc4, 0x02, 0x7d, 0x5a, 0x4c, 0xb8, 0x40]),
    (.vecPure (.rrr .vpsrlw ⟨.v1, .w128⟩ ⟨.v2, .w128⟩ ⟨.v11, .w128⟩),
      #[0xc4, 0xc1, 0x69, 0xd1, 0xcb]),
    (.vecPure (.rrr .vpsllw ⟨.v9, .w256⟩ ⟨.v2, .w256⟩ ⟨.v11, .w128⟩),
      #[0xc4, 0x41, 0x6d, 0xf1, 0xcb]),
    (.vecPure (.rrr .vpsrld ⟨.v9, .w256⟩ ⟨.v10, .w256⟩ ⟨.v3, .w128⟩),
      #[0xc4, 0x61, 0x2d, 0xd2, 0xcb]),
    (.vecPure (.rrr .vpslld ⟨.v9, .w128⟩ ⟨.v10, .w128⟩ ⟨.v3, .w128⟩),
      #[0xc4, 0x61, 0x29, 0xf2, 0xcb]),
    (.vecPure (.rrr .vpsrad ⟨.v1, .w256⟩ ⟨.v2, .w256⟩ ⟨.v15, .w128⟩),
      #[0xc4, 0xc1, 0x6d, 0xe2, 0xcf]),
    (.vecPure (.rrr .vpsrlw ⟨.v17, .w256⟩ ⟨.v18, .w256⟩ ⟨.v19, .w128⟩),
      #[0x62, 0xa1, 0x6d, 0x20, 0xd1, 0xcb]),
    (.vecPure (.rrr .vpsllw ⟨.v17, .w128⟩ ⟨.v2, .w128⟩ ⟨.v3, .w128⟩),
      #[0x62, 0xe1, 0x6d, 0x08, 0xf1, 0xcb]),
    (.vecPure (.rrr .vpsrld ⟨.v31, .w512⟩ ⟨.v16, .w512⟩ ⟨.v8, .w128⟩),
      #[0x62, 0x41, 0x7d, 0x40, 0xd2, 0xf8]),
    (.vecPure (.rrr .vpslld ⟨.v1, .w256⟩ ⟨.v2, .w256⟩ ⟨.v30, .w128⟩),
      #[0x62, 0x91, 0x6d, 0x28, 0xf2, 0xce]),
    (.vecPure (.rrr .vpsrad ⟨.v1, .w512⟩ ⟨.v2, .w512⟩ ⟨.v3, .w128⟩),
      #[0x62, 0xf1, 0x6d, 0x48, 0xe2, 0xcb]),
    (.vecPure (.rrr .vpermd ⟨.v17, .w512⟩ ⟨.v30, .w512⟩ ⟨.v9, .w512⟩),
      #[0x62, 0xc2, 0x0d, 0x40, 0x36, 0xc9]),
    (.vecPure (.rrr .vpackssdw ⟨.v31, .w512⟩ ⟨.v2, .w512⟩ ⟨.v19, .w512⟩),
      #[0x62, 0x21, 0x6d, 0x48, 0x6b, 0xfb]),
    (.vecPure (.rrr .vpmullw ⟨.v9, .w256⟩ ⟨.v10, .w256⟩ ⟨.v11, .w256⟩),
      #[0xc4, 0x41, 0x2d, 0xd5, 0xcb]),
    (.vecPure (.rrr .vpackuswb ⟨.v9, .w128⟩ ⟨.v10, .w128⟩ ⟨.v11, .w128⟩),
      #[0xc4, 0x41, 0x29, 0x67, 0xcb]),
    (.vecPure (.rrr .vpcmpgtb ⟨.v1, .w256⟩ ⟨.v2, .w256⟩ ⟨.v11, .w256⟩),
      #[0xc4, 0xc1, 0x6d, 0x64, 0xcb]),
    (.vecPure (.rrr .vpcmpgtd ⟨.v1, .w128⟩ ⟨.v2, .w128⟩ ⟨.v11, .w128⟩),
      #[0xc4, 0xc1, 0x69, 0x66, 0xcb]),
    (.vecPure (.rrr .vaddpd ⟨.v1, .w256⟩ ⟨.v2, .w256⟩ ⟨.v11, .w256⟩),
      #[0xc4, 0xc1, 0x6d, 0x58, 0xcb]),
    (.vecAluMem .vpmullw ⟨.v1, .w128⟩ ⟨.v2, .w128⟩ ⟨⟨some .r8, some .r15, 4, 64, none⟩, 16⟩,
      #[0xc4, 0x81, 0x69, 0xd5, 0x4c, 0xb8, 0x40]),
    (.vecAluMem .vpackuswb ⟨.v1, .w256⟩ ⟨.v2, .w256⟩ ⟨⟨some .r8, some .r15, 4, 64, none⟩, 32⟩,
      #[0xc4, 0x81, 0x6d, 0x67, 0x4c, 0xb8, 0x40]),
    (.vecAluMem .vpcmpgtb ⟨.v1, .w128⟩ ⟨.v2, .w128⟩ ⟨⟨some .r8, some .r15, 4, 64, none⟩, 16⟩,
      #[0xc4, 0x81, 0x69, 0x64, 0x4c, 0xb8, 0x40]),
    (.vecAluMem .vpcmpgtd ⟨.v1, .w256⟩ ⟨.v2, .w256⟩ ⟨⟨some .r8, some .r15, 4, 64, none⟩, 32⟩,
      #[0xc4, 0x81, 0x6d, 0x66, 0x4c, 0xb8, 0x40]),
    (.vecAluMem .vaddpd ⟨.v1, .w256⟩ ⟨.v2, .w256⟩ ⟨⟨some .r8, some .r15, 4, 64, none⟩, 32⟩,
      #[0xc4, 0x81, 0x6d, 0x58, 0x4c, 0xb8, 0x40]),
    (.vecAluMem .vpdpbusd ⟨.v17, .w512⟩ ⟨.v30, .w512⟩ ⟨⟨some .r8, some .r15, 4, 64, none⟩, 4⟩,
      #[0x62, 0x82, 0x0d, 0x50, 0x50, 0x4c, 0xb8, 0x10]),
    (.prefetcht0 ⟨some .rdi, none, 1, 0, none⟩,
      #[0x0f, 0x18, 0x0f]),
    (.prefetcht0 ⟨some .r8, some .r15, 4, 64, none⟩,
      #[0x43, 0x0f, 0x18, 0x4c, 0xb8, 0x40]),
    (.prefetcht0 ⟨some .r13, none, 1, 0, none⟩,
      #[0x41, 0x0f, 0x18, 0x4d, 0x00]),
    (.prefetcht0 ⟨some .r12, none, 1, (-129), none⟩,
      #[0x41, 0x0f, 0x18, 0x8c, 0x24, 0x7f, 0xff, 0xff, 0xff]),
    (.kmovToGpr .w16 .rax .k3, #[0xc5, 0xf8, 0x93, 0xc3]),
    (.kmovToGpr .w16 .r9 .k5, #[0xc5, 0x78, 0x93, 0xcd]),
    (.kmovToGpr .w32 .rax .k3, #[0xc5, 0xfb, 0x93, 0xc3]),
    (.kmovToGpr .w32 .r11 .k7, #[0xc5, 0x7b, 0x93, 0xdf]),
    (.kmovToGpr .w64 .rax .k3, #[0xc4, 0xe1, 0xfb, 0x93, 0xc3]),
    (.kmovToGpr .w64 .r12 .k7, #[0xc4, 0x61, 0xfb, 0x93, 0xe7]),
    (.maskAlu .kand .w16 .k1 .k2 .k3, #[0xc5, 0xec, 0x41, 0xcb]),
    (.maskAlu .kand .w32 .k4 .k5 .k6, #[0xc4, 0xe1, 0xd5, 0x41, 0xe6]),
    (.maskAlu .kand .w64 .k1 .k6 .k7, #[0xc4, 0xe1, 0xcc, 0x41, 0xcf]),
    (.maskAlu .kor .w16 .k2 .k3 .k4, #[0xc5, 0xe4, 0x45, 0xd4]),
    (.maskAlu .kor .w32 .k5 .k6 .k7, #[0xc4, 0xe1, 0xcd, 0x45, 0xef]),
    (.maskAlu .kor .w64 .k3 .k1 .k2, #[0xc4, 0xe1, 0xf4, 0x45, 0xda]),
    (.maskAlu .kxor .w16 .k7 .k1 .k2, #[0xc5, 0xf4, 0x47, 0xfa]),
    (.maskAlu .kxor .w32 .k3 .k4 .k5, #[0xc4, 0xe1, 0xdd, 0x47, 0xdd]),
    (.maskAlu .kxor .w64 .k6 .k2 .k3, #[0xc4, 0xe1, 0xec, 0x47, 0xf3]),
    (.maskAlu .knot .w16 .k1 .k2 .k2, #[0xc5, 0xf8, 0x44, 0xca]),
    (.maskAlu .knot .w32 .k3 .k4 .k4, #[0xc4, 0xe1, 0xf9, 0x44, 0xdc]),
    (.maskAlu .knot .w64 .k5 .k6 .k6, #[0xc4, 0xe1, 0xf8, 0x44, 0xee]),
    (.vecToMask .k1 ⟨.v2, .w128⟩, #[0x62, 0xf2, 0x7e, 0x08, 0x29, 0xca]),
    (.vecToMask .k5 ⟨.v19, .w256⟩, #[0x62, 0xb2, 0x7e, 0x28, 0x29, 0xeb]),
    (.vecToMask .k7 ⟨.v30, .w512⟩, #[0x62, 0x92, 0x7e, 0x48, 0x29, 0xfe]),
    (.vecCmpMask false .k1 ⟨.v2, .w128⟩ ⟨.v3, .w128⟩, #[0x62, 0xf1, 0x6d, 0x08, 0x74, 0xcb]),
    (.vecCmpMask false .k4 ⟨.v17, .w256⟩ ⟨.v22, .w256⟩, #[0x62, 0xb1, 0x75, 0x20, 0x74, 0xe6]),
    (.vecCmpMask false .k7 ⟨.v1, .w512⟩ ⟨.v31, .w512⟩, #[0x62, 0x91, 0x75, 0x48, 0x74, 0xff]),
    (.vecCmpMask true .k2 ⟨.v9, .w128⟩ ⟨.v10, .w128⟩, #[0x62, 0xd1, 0x35, 0x08, 0x64, 0xd2]),
    (.vecCmpMask true .k5 ⟨.v3, .w256⟩ ⟨.v18, .w256⟩, #[0x62, 0xb1, 0x65, 0x28, 0x64, 0xea]),
    (.vecCmpMask true .k6 ⟨.v29, .w512⟩ ⟨.v16, .w512⟩, #[0x62, 0xb1, 0x15, 0x40, 0x64, 0xf0]),
    (.vecPure (.rrr .vpermb ⟨.v1, .w128⟩ ⟨.v2, .w128⟩ ⟨.v3, .w128⟩),
      #[0x62, 0xf2, 0x6d, 0x08, 0x8d, 0xcb]),
    (.vecPure (.rrr .vpermb ⟨.v17, .w256⟩ ⟨.v18, .w256⟩ ⟨.v19, .w256⟩),
      #[0x62, 0xa2, 0x6d, 0x20, 0x8d, 0xcb]),
    (.vecPure (.rrr .vpermb ⟨.v31, .w512⟩ ⟨.v16, .w512⟩ ⟨.v8, .w512⟩),
      #[0x62, 0x42, 0x7d, 0x40, 0x8d, 0xf8]),
    (.vecPure (.rrr .vpermi2b ⟨.v9, .w128⟩ ⟨.v10, .w128⟩ ⟨.v11, .w128⟩),
      #[0x62, 0x52, 0x2d, 0x08, 0x75, 0xcb]),
    (.vecPure (.rrr .vpermi2b ⟨.v2, .w256⟩ ⟨.v20, .w256⟩ ⟨.v25, .w256⟩),
      #[0x62, 0x92, 0x5d, 0x20, 0x75, 0xd1]),
    (.vecPure (.rrr .vpermi2b ⟨.v30, .w512⟩ ⟨.v17, .w512⟩ ⟨.v7, .w512⟩),
      #[0x62, 0x62, 0x75, 0x40, 0x75, 0xf7]),
    (.vecPure (.maskRR .vpcompressb ⟨.v1, .w128⟩ ⟨.v2, .w128⟩ .k1 false),
      #[0x62, 0xf2, 0x7d, 0x09, 0x63, 0xd1]),
    (.vecPure (.maskRR .vpcompressb ⟨.v17, .w128⟩ ⟨.v18, .w128⟩ .k3 true),
      #[0x62, 0xa2, 0x7d, 0x8b, 0x63, 0xd1]),
    (.vecPure (.maskRR .vpcompressb ⟨.v9, .w256⟩ ⟨.v22, .w256⟩ .k5 false),
      #[0x62, 0xc2, 0x7d, 0x2d, 0x63, 0xf1]),
    (.vecPure (.maskRR .vpcompressb ⟨.v31, .w512⟩ ⟨.v16, .w512⟩ .k7 true),
      #[0x62, 0x82, 0x7d, 0xcf, 0x63, 0xc7]),
    (.vecPure (.maskRR .vpexpandb ⟨.v1, .w128⟩ ⟨.v2, .w128⟩ .k1 false),
      #[0x62, 0xf2, 0x7d, 0x09, 0x62, 0xca]),
    (.vecPure (.maskRR .vpexpandb ⟨.v17, .w128⟩ ⟨.v18, .w128⟩ .k3 true),
      #[0x62, 0xa2, 0x7d, 0x8b, 0x62, 0xca]),
    (.vecPure (.maskRR .vpexpandb ⟨.v9, .w256⟩ ⟨.v22, .w256⟩ .k5 false),
      #[0x62, 0x32, 0x7d, 0x2d, 0x62, 0xce]),
    (.vecPure (.maskRR .vpexpandb ⟨.v31, .w512⟩ ⟨.v16, .w512⟩ .k7 true),
      #[0x62, 0x22, 0x7d, 0xcf, 0x62, 0xf8])]
  for (ins, want) in golden do
    unless ins.wellFormed do throwError "Rejected instruction {repr ins}"
    unless (X86.checkedEncode 0 ins).map (·.bytes.data) == some want do
      throwError "Encoding differs from GNU as for {repr ins}"
  let x : Mach.VecOperand := ⟨.v1, .w128⟩
  let y : Mach.VecOperand := ⟨.v2, .w256⟩
  let z : Mach.VecOperand := ⟨.v3, .w512⟩
  let hi : Mach.VecOperand := ⟨.v16, .w128⟩
  let a : Mach.Address := ⟨some .rdi, none, 1, 0, none⟩
  let bad : List MachInsn := [
    .vecPure (.rrr .vaesenc y y y), .vecPure (.rrr .vaesenclast x hi x),
    .vecPure (.rri .vaeskeygenassist z z 0), .vecPure (.rrri .vpclmulqdq y y y 0),
    .vecPure (.sha .sha256rnds2 x y), .vecPure (.sha .sha256msg1 hi x), .vecPure (.sha .sha256msg2 z z),
    .vecPure (.rr .vpmovsxwd d y), .vecPure (.rr .vpmovzxwd y hi),
    .vecPure (.rri .vpermq x x 1), .vecPure (.rri .vpslldq z z 2),
    .vecPure (.rrri .vinserti128 d l y 1), .vecPure (.rrri .vperm2i128 x x x 0),
    .vecPure (.vpblendvb x x x hi), .vecPure (.vpblendvb y y y x),
    .vecLoad .vbroadcasti128 false y ⟨a, 15⟩, .vecLoad .vbroadcasti128 false x ⟨a, 16⟩,
    .vecLoad .vbroadcasti128 true y ⟨a, 16⟩,
    -- The count is never as wide as the data.
    .vecPure (.rrr .vpsrlw y y y), .vecPure (.rrr .vpslld z z z), .vecPure (.rrr .vpsllw y x x),
    .vecPure (.rrr .vpermd x x x), .vecPure (.rrr .vpackssdw z z y),
    -- These have no certified EVEX form.
    .vecPure (.rrr .vpmullw z z z), .vecPure (.rrr .vpcmpgtb hi x x), .vecPure (.rrr .vaddpd x x hi),
    .vecAluMem .vpackuswb hi hi ⟨a, 16⟩, .vecAluMem .vpcmpgtd z z ⟨a, 64⟩,
    .vecAluMem .vaddpd y y ⟨a, 16⟩, .vecAluMem .vpdpbusd z z ⟨a, 8⟩, .vecAluMem .vpdpbusd y y ⟨a, 4⟩,
    .prefetcht0 { a with base := some .rsp }, .prefetcht0 { a with scale := 3 },
    .prefetcht0 { a with disp := 2147483648 },
    .kmovToGpr .w64 .rsp .k1, .kmovToGpr .w32 .rsp .k7,
    .maskAlu .knot .w64 .k1 .k2 .k3, .maskAlu .knot .w16 .k1 .k1 .k2,
    .vecCmpMask true .k1 x y, .vecCmpMask false .k2 y z,
    .vecPure (.rrr .vpermb x y x), .vecPure (.rrr .vpermi2b z z y),
    .vecPure (.maskRR .vpcompressb x x .k0 true), .vecPure (.maskRR .vpexpandb x y .k1 false),
    .vecPure (.maskRR .vpexpandb z z .k0 false)]
  for ins in bad do
    if ins.wellFormed then throwError "Accepted invalid instruction {repr ins}"
  logInfo m!"Checked {golden.length} encodings against GNU as and {bad.length} invalid forms"

-- The import allowlist fixes the name and I/O bit. Exercise the additional
-- machine-side checks with the same region in two distinct ABI registers.
namespace MallowCert.ExternAudit

private def state : AbsState :=
  ⟨Reg.toNat, fun r => if r == .rdi || r == .rsi then .ptrRegion 0 8 true [] else .scalar,
    [], [], [], [], [], [], [], [0], .none, none, 0, 0, [], 16, []⟩

private def accepts (a : AbsState) (io : Bool) (args : List CallArgCheck)
    (globals : List GlobalSpec := []) : Bool :=
  args.all (checkCallArg 1 a) && externReady ⟨[("host", io)], globals, [], 0⟩ a io args

private def write : CallArgCheck := .ptrRegion .rdi 8 true []
private def read : CallArgCheck := .ptrRegion .rdi 8 false []
private def second : CallArgCheck := .ptrRegion .rsi 8 false []

#guard accepts state false [write]
#guard accepts state false [read, second]
#guard !accepts state false [write, second]
#guard !accepts state false [second]
#guard !accepts state false [write] [⟨0, 8, true, 8, [], true⟩]
#guard !accepts state true [write]
#guard !accepts { state with liveRegs := [], pending := [0] } false [read]
#guard !accepts state false [.ptrRegion .rdi 9 false []]

end MallowCert.ExternAudit

-- Force indexed joins with sparse, colliding IDs and duplicate facts.
-- A stale fact must not mask the first (current) binding. A transitive
-- bound needs the full graph even though direct edges use an index.
namespace MallowCert.JoinAudit

private def key (i : Nat) := 2^31 + i * 18

private def facts : AbsState :=
  let ids := List.range 16
  { regVals := Reg.toNat, regCaps := fun _ => .scalar, nextVal := key 17
    intervals := ids.map fun i => (key i, Interval.singleton (BitVec.ofNat 64 i))
    tnums := ids.map fun i => (key i, Tnum.const (BitVec.ofNat 64 i))
    diffs := ids.map fun i => ⟨key i, key (i+1), 1⟩
    sums := [], scaledBy := [], liveRegs := [], flags := .none, rdxSignExt := none
    spDelta := 0, slots := [] }

#guard subsumesRen { facts with intervals := facts.intervals ++ [(key 0, Interval.full)] } facts []
#guard !subsumesRen { facts with intervals := (key 0, Interval.full) :: facts.intervals } facts []
#guard !subsumesRen { facts with tnums := (key 0, Tnum.unknown) :: facts.tnums } facts []
#guard subsumesRen facts { facts with diffs := ⟨key 0, key 3, 3⟩ :: facts.diffs } []
#guard !subsumesRen facts { facts with diffs := ⟨key 0, key 3, 4⟩ :: facts.diffs } []

end MallowCert.JoinAudit

namespace MallowCert.X86Audit

private def ct (code : Array Insn) (mask : Nat := 32) :=
  checkX86ConstTime code (fun _ => {}) mask

private def compareXY : Insn := .cmpReg .w64 .rdi .rsi
private def lut : MemOp := {global := some 0,index := some .rdi,width := .w8}

#guard ct #[compareXY,.cmovReg .ltU .w64 .rax .rdi,.ret]
#guard ct #[compareXY,.jcc .ltU 3,.nop,.ret] 0
#guard !ct #[compareXY,.jcc .ltU 3,.nop,.ret]
#guard ct #[.jmpTable .rdi .r10 .r11 2 #[1,2,1,2],.movImm .w64 .rax 1,.ret] 0
#guard !ct #[.jmpTable .rdi .r10 .r11 2 #[1,2,1,2],.movImm .w64 .rax 1,.ret]
#guard (Reg.all.filter (· != .rsp)).all fun base =>
  let idx := if base == .rdi then .rsi else .rdi
  let scratch := if base == .r10 then .r11 else .r10
  let ins := MachInsn.jmpTable idx scratch base 2 #[1, 2, 1, 2]
  match X86.checkedEncode 0 ins with
  | some e => match e.table with
    | some tf => e.bytes.size == tf.tblOffset + 16 &&
        X86.decodeMachInsn .ordinary e == some ins
    | none => false
  | none => false
#guard !ct #[.aluImm .and .w64 .rdi 255,.movzxMem .w64 .rax lut,.ret]
#guard !ct #[.divU .w64 .rdi,.ret]
#guard !ct #[.movReg .w64 .rax .rdi,.cqo .w64,.divS .w64 .rsi,.ret]
#guard !ct #[.shrx .w64 .rax .rsi .rdi,.ret]
#guard !ct #[.stackStore .rdi 0 true,.stackLoad .rax 0 true,.ret]
#guard ct #[.stackStore .rdi 0 true,.movImm .w64 .rdi 0,.stackStore .rdi 0 false,.adjRsp 8,.ret]

private def crypto : Array MachInsn :=
  let a : Mach.VecOperand := ⟨.v1,.w128⟩
  let b : Mach.VecOperand := ⟨.v2,.w128⟩
  #[.vecPure (.rrr .vaesenc a a b),.vecPure (.rrr .vaesenclast a a b),
    .vecPure (.sha .sha256msg1 a b),.vecPure (.rrri .vpclmulqdq a a b 0x11),.ret]

#guard checkX86ConstTime (crypto.map (·.toInsn)) (fun i => (crypto[i]?.map X86.Ct.aux).getD {}) (2^33)

/-- Two actual module steps read a single byte from a read-only slice.
    Replacing the second observation must not change the first register,
    unshared bytes, permissions or bounds. -/
private def twoReads (shared : Bool) : Bool := Id.run do
  let read : MemOp := {base := some .rdi,width := .w8}
  let b : ProcBundle :=
    {name := "f",io := false,exported := true,transfers := false,retained := [],
     prog := #[.movzxMem .w64 .rax read,.movzxMem .w64 .rcx read,.ret],
     cert := {maxRid := 2,globals := [],invs := #[],fallRens := #[],branchRens := #[]},
     localStackBound := 0,totalStackBound := 0,rank := 0}
  let m : ProgramModule := ⟨[],[],[b],0⟩
  let region : Region := ⟨0,1,false,false,true,fun _ => 7,[],0⟩
  let mem : Mem := {regions := fun i => if i < 2 then some {region with base := BitVec.ofNat 64 (16*i)} else none}
  let s : MachineState := {pc := 0,regs := ⟨fun _ => 0⟩,flags := {},mem}
  let grants := sharedRegion [⟨0,shared⟩,{rid := 1}] mem
  let .next q := stepConcurrent m {cur := b,active := s} grants (fun _ _ => 42) (fun _ => 0)
    | return false
  let .next r := stepConcurrent m q grants (fun _ _ => 99) (fun _ => 0) | return false
  let u := r.active
  return u.regs.get .rax == (if shared then 42 else 7) &&
    u.regs.get .rcx == (if shared then 99 else 7) &&
    (u.mem.regions 1).any (fun region => region.bytes 0 == 7) &&
    u.mem.canAccess 0 0 1 false && !u.mem.canAccess 0 0 1 true && !u.mem.canAccess 0 0 2 false

#guard twoReads true
#guard twoReads false

/-! ## `guarded_u32` MMU guard-page slice contract (positive & negative audits) -/
private def guardedEntry (es : Nat) (wr : Bool) (gd : Bool) : AbsState :=
  { regVals := Reg.toNat
    regCaps := fun r => if r == .rdi then .sliceRegion 0 Reg.rsi.toNat es wr gd else .scalar
    intervals := []
    tnums := []
    diffs := []
    sums := []
    scaledBy := []
    liveRegs := [0]
    flags := .none
    rdxSignExt := none
    spDelta := 0
    slots := []
    nextVal := 16 }

private def checkGuardedX86 (es : Nat) (wr : Bool) (gd : Bool) (code : Array Insn) : Bool :=
  (inferProcCert 1 [] (guardedEntry es wr gd) [] [] code).isSome

-- Zero bounds checks (no cmp, no jcc!): u32 zero-extension suffices for load and store.
#guard checkGuardedX86 8 false true #[
  .movReg .w32 .rax .rdx,
  .loadMem .w64 .rax { base := some .rdi, index := some .rax, scale := 8, disp := 0, width := .w64 },
  .ret]
#guard checkGuardedX86 8 true true #[
  .movReg .w32 .rax .rdx,
  .storeReg .w64 { base := some .rdi, index := some .rax, scale := 8, disp := 0, width := .w64 } .rcx,
  .ret]
-- Bitmask `< 2^32` (tnum / interval bound) also suffices with 0 bounds checks.
#guard checkGuardedX86 4 false true #[
  .aluImm .and .w64 .rdx 0xFFFF,
  .loadMem .w32 .rax { base := some .rdi, index := some .rdx, scale := 4, disp := 0, width := .w32 },
  .ret]
-- Negative security checks: ALL MUST BE REJECTED!
-- 1. Unbounded 64-bit u64 index (not proved < 2^32).
#guard !checkGuardedX86 8 false true #[
  .loadMem .w64 .rax { base := some .rdi, index := some .rdx, scale := 8, disp := 0, width := .w64 },
  .ret]
-- 2. Non-guarded slice with u32 index still requires bounds check against slice.len.
#guard !checkGuardedX86 8 false false #[
  .movReg .w32 .rax .rdx,
  .loadMem .w64 .rax { base := some .rdi, index := some .rax, scale := 8, disp := 0, width := .w64 },
  .ret]
-- 3. Negative displacement could underflow below base.
#guard !checkGuardedX86 8 false true #[
  .movReg .w32 .rax .rdx,
  .loadMem .w64 .rax { base := some .rdi, index := some .rax, scale := 8, disp := -8, width := .w64 },
  .ret]
-- 4. Write to read-only guarded_u32 slice.
#guard !checkGuardedX86 8 false true #[
  .movReg .w32 .rax .rdx,
  .storeReg .w64 { base := some .rdi, index := some .rax, scale := 8, disp := 0, width := .w64 } .rcx,
  .ret]
-- 5. Over-stride access past 2^32 * es (disp=8 on u64 at full u32, or u64 load on slice<u8> at full u32).
#guard !checkGuardedX86 8 false true #[
  .movReg .w32 .rax .rdx,
  .loadMem .w64 .rax { base := some .rdi, index := some .rax, scale := 8, disp := 8, width := .w64 },
  .ret]
#guard !checkGuardedX86 1 false true #[
  .movReg .w32 .rax .rdx,
  .loadMem .w64 .rax { base := some .rdi, index := some .rax, scale := 1, disp := 0, width := .w64 },
  .ret]
-- 6. Unguarded caller slice cannot satisfy a guarded_u32 callee parameter.
#guard !mapsCap (guardedEntry 8 true false)
  { name := "g", io := false, exported := false, transfers := false, retained := [],
    prog := #[.ret], cert := { maxRid := 1, globals := [], invs := #[guardedEntry 8 true true], fallRens := #[], branchRens := #[] },
    localStackBound := 0, totalStackBound := 0, rank := 0 }
  ⟨[0], fun i => if i == 0 then some 0 else none⟩
  (.sliceRegion 0 1 8 true false) (.sliceRegion 0 1 8 true true)
-- 7. Hermetic policy rejects guarded_u32 exports.
#guard hasGuardedExport { name := "f", io := false, rdi := .sliceRegion 0 1 8 false true }
#guard !hasGuardedExport { name := "f", io := false, rdi := .sliceRegion 0 1 8 false false }

end MallowCert.X86Audit
