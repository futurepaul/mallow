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

-- Bytes copied from GNU as (VEX rows with the {vex3} prefix). The emitter is checked against the
-- same assembler separately, so neither encoder can drift alone.
open Lean MallowCert in
run_cmd do
  let golden : List (MachInsn × Array UInt8) := [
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
      #[0x41, 0x0f, 0x18, 0x8c, 0x24, 0x7f, 0xff, 0xff, 0xff])]
  for (ins, want) in golden do
    unless ins.wellFormed do throwError "Rejected instruction {repr ins}"
    unless (X86.encodeMachInsnBytes 0 ins).map (·.bytes.data) == some want do
      throwError "Encoding differs from GNU as for {repr ins}"
  let x : Mach.VecOperand := ⟨.v1, .w128⟩
  let y : Mach.VecOperand := ⟨.v2, .w256⟩
  let z : Mach.VecOperand := ⟨.v3, .w512⟩
  let hi : Mach.VecOperand := ⟨.v16, .w128⟩
  let a : Mach.Address := ⟨some .rdi, none, 1, 0, none⟩
  let bad : List MachInsn := [
    -- The count is never as wide as the data.
    .vecPure (.rrr .vpsrlw y y y), .vecPure (.rrr .vpslld z z z), .vecPure (.rrr .vpsllw y x x),
    .vecPure (.rrr .vpermd x x x), .vecPure (.rrr .vpackssdw z z y),
    -- These have no certified EVEX form.
    .vecPure (.rrr .vpmullw z z z), .vecPure (.rrr .vpcmpgtb hi x x), .vecPure (.rrr .vaddpd x x hi),
    .vecAluMem .vpackuswb hi hi ⟨a, 16⟩, .vecAluMem .vpcmpgtd z z ⟨a, 64⟩,
    .vecAluMem .vaddpd y y ⟨a, 16⟩, .vecAluMem .vpdpbusd z z ⟨a, 8⟩, .vecAluMem .vpdpbusd y y ⟨a, 4⟩,
    .prefetcht0 { a with base := some .rsp }, .prefetcht0 { a with scale := 3 },
    .prefetcht0 { a with disp := 2147483648 }]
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
