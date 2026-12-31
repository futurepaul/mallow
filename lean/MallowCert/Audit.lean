/- Fail the build for any unchecked dependency of a project theorem, including
   private declarations and generated helper theorems. Lean 4.37 bv_decide
   uses a native evaluation of the closed LRAT verifier for each proof. -/
import Lean
import MallowCert.Module
import MallowCert.Spatial
import MallowCert.Policy
import MallowCert.Wire
import MallowCert.Object
import MallowCert.Ffi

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
  let mut theorems := 0
  let mut native : NameSet := {}
  for (name, ci) in env.constants do
    let userName := privateToUserName name
    unless (`MallowCert).isPrefixOf userName do continue
    if let .axiomInfo ai := ci then
      unless !ai.isUnsafe && userName.getPrefix.getString! == "bv_decide" &&
          userName.getPrefix.getPrefix.getString! == "_native" &&
          userName.getString!.startsWith "ax_" &&
          ai.type.isAppOfArity ``Eq 3 && ai.type.getAppArgs[0]! == mkConst ``Bool &&
          ai.type.getAppArgs[1]!.isAppOfArity ``Std.Tactic.BVDecide.Reflect.verifyBVExpr 2 &&
          ai.type.appArg! == mkConst ``Bool.true do
        throwError "Unexpected project axiom {name}"
      native := native.insert name
    if ci.isTheorem then theorems := theorems + 1
  for (name, ci) in env.constants do
    unless ci.isTheorem && (`MallowCert).isPrefixOf (privateToUserName name) do continue
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax || native.contains ax do
        throwError "{name} depends on forbidden axiom {ax}"
  logInfo m!"Audited {theorems} MallowCert theorems, {native.toList.length} native bv_decide checks, 0 forbidden axioms"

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
