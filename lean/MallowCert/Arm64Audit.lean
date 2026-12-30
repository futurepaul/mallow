import Lean
import MallowCert.Arm64Object

namespace MallowCert.Arm64

/-- Also emitted independently by arm_fixture in arm64_obj_tests.blood. -/
def fixture : ObjectSpec where
  code := #[.stp .x29 .x30, .mov .w64 .x29 .sp, .adrp .x9 "bias", .addLo12 .x9 .x9 "bias",
    .mem (.ldr .w64) .x0 .x9 (.scaled 0), .bl "inc", .ldp .x29 .x30, .ret]
  ro := ⟨#[42,0,0,0,0,0,0,0]⟩
  bss := 16
  roAlign := 8
  bssAlign := 16
  symbols := [⟨"bias",false,2,0,8⟩, ⟨"scratch",false,3,0,16⟩,
              ⟨"answer",true,1,0,32⟩, ⟨"inc",true,0,0,0⟩]

/-- The Clang differential matrix includes boundary immediates, all
    conditions, both register widths and every supported NEON operation. -/
def matrix : ObjectSpec := Id.run do
  let mut code : Array Arm64Insn := #[
    .stp .x29 .x30, .mov .w64 .x29 .sp, .addImm true .w64 .sp .sp 4080,
    .adjustSP false .x16, .addShift .w64 .x16 .x2 .x5 3, .movz .w64 .x0 65535 3,
    .movk .w32 .x12 9 1, .cmpImm .w64 .x2 4095, .tst .w64 .x6 .x7, .tstByte .x17,
    .bitOne false .x5 .x6, .bitOne true .x5 .x6, .madd false .w64 .x9 .x1 .x2 .x3,
    .madd true .w32 .x9 .x1 .x2 .x3, .alu .sub .w32 .x1 .xzr .x2, .mvn .w64 .x1 .x2,
    .extend .sxtb .x4 .x3, .extend .sxth .x0 .x8, .extend .sxtw .x5 .x11,
    .extend .uxtb .x4 .x9, .extend .uxth .x10 .x3,
    .mem (.ldr .w64) .x1 .sp (.scaled 4095), .mem (.str .w32) .x2 .x3 (.scaled 1),
    .mem (.ldr .w64) .x4 .x3 (.unscaled (-256)), .mem (.str .w32) .x3 .x1 (.unscaled 255),
    .mem .ldrb .x8 .x5 (.index .x9 false), .mem .strb .x0 .x2 (.scaled 4095),
    .mem .ldrh .x9 .x0 (.index .x3 true), .mem .strh .x6 .x7 (.scaled 4),
    .mem .ldrsb .x9 .x0 (.scaled 0), .mem .ldrsh .x8 .x7 (.scaled 0),
    .mem .ldrsw .x9 .x17 (.scaled 0), .ldrQ .v31 .x19 (.scaled 1), .strQ .v17 .x20 (.index .x2 true),
    .memS false .v0 .sp (.index .x16 false), .memS true .v31 .sp (.scaled 3),
    .toS .v16 .xzr, .fromS .x2 .v9, .fmov .v3 .v2, .fcmp .v5 none, .fcmp .v1 (some .v3),
    .fmadd .v1 .v2 .v3 .v4, .fneg .v19 .v18, .fsqrt .v0 .v1, .cvtf false .v9 .x10,
    .cvtf true .v10 .x0, .fcvtz false .x2 .v4, .fcvtz true .x3 .v9,
    .neon .add16b .v31 .v17 .v0, .cbz .w64 .x0 81, .cbnz .w32 .x1 (-50),
    .tbnz63 .x9 79, .b (-52), .brk 1]
  for op in [Alu.add,.sub,.and,.orr,.eor,.mul,.sdiv,.udiv,.lsl,.lsr,.asr] do
    code := (code.push (.alu op .w64 .x30 .x0 .x17)).push (.alu op .w32 .x19 .x29 .x4)
  for c in [Arm64Cond.eq,.ne,.hs,.lo,.mi,.pl,.vs,.vc,.hi,.ls,.ge,.lt,.gt,.le] do
    code := code.push (.bCond c (-(BitVec.ofNat 19 code.size)))
    code := (code.push (.cset .w32 .x3 c)).push (.csel .w64 .x8 .x19 .x20 c)
  for op in [ScalarFP.fadd,.fsub,.fmul,.fdiv,.fmin,.fmax] do
    code := code.push (.scalar op .v17 .v0 .v31)
  for op in [Neon.add4s,.fadd4s,.fmin4s,.fmax4s,.fmul4s,.fmla4s] do
    code := code.push (.neon op .v31 .v17 .v8)
  code := (code.push (.ldp .x29 .x30)).push .ret
  return { code, symbols := [⟨"probe",true,1,0,4*code.size⟩] }

def mutationsRejected (f : Format) (b : ByteArray) : Bool := Id.run do
  unless verifyObject f fixture b do return false
  for h : j in [:b.size] do
    if verifyObject f fixture (b.set j (b[j] ^^^ 1)) ||
       verifyObject f fixture (b.extract 0 j) then return false
  return !verifyObject f fixture (b.push 0)

open Lean in
run_cmd do
  for f in [Format.elf, .macho] do
    let some b := canonical f fixture | throwError "invalid {repr f} plan"
    unless mutationsRejected f b do throwError "failed {repr f} mutation check"
    logInfo m!"{repr f}: {b.size} byte mutations and {b.size} truncations rejected"
  let s : State := { sp := 0x1000 }
  let r : Region := ⟨0x2000, 8, false, false, true, fun _ => 0, []⟩
  let im : Image := { code := #[], stackLo := 0x800, stackHi := 0x1000, regions := [r,r] }
  let accepts := fun (code : Array Arm64Insn) => (certify {im with code} 16 s).isSome
  unless accepts #[.stp .x19 .x30, .movz .w64 .x19 5 0, .ldp .x19 .x30, .ret] do
    throwError "valid frame or immutable alias rejected"
  let call : Image := { im with
    resolve := fun _ => some 16
    code := #[.stp .x29 .x30, .bl "leaf", .ldp .x29 .x30, .ret, .movz .w64 .x0 42 0, .ret] }
  unless ((certify call 6 s).map (·.x .x0)) == some 42 do throwError "call/return failed"
  if (certify {call with regions := [r,{r with writable := true}]} 6 s).isSome then
    throwError "writable alias accepted"
  for bad in [Arm64Insn.alu .udiv .w64 .x1 .x2 .x0, .alu .sdiv .w32 .x1 .x2 .x0,
      .mem .ldrb .x0 .x1 (.scaled 0), .mem (.str .w64) .x1 .sp (.unscaled 511),
      .movz .w64 .x19 1 0, .movz .w64 .x18 1 0, .addImm true .w64 .sp .sp 8,
      .stp .x19 .x20, .ldp .x19 .x20, .brk 1, .b 0] do
    if accepts #[bad, .ret] then throwError "unsafe execution accepted: {repr bad}"
  unless neonResult .add16b 0 0xff 1 == 0 && neonResult .add4s 0 0xffffffff 1 == 0 &&
    neonResult .fmla4s 0x3f800000 0x40000000 0x40400000 == 0x40e00000 do
    throwError "bad NEON lanes"

end MallowCert.Arm64

-- Test entry point. Pass the actual Blood objects to the Lean verifier.
open MallowCert.Arm64 in
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected object test directory")
  for (f, name, words) in [(Format.elf, "arm.o", "words.o"), (.macho, "mac.o", "words-mac.o")] do
    unless mutationsRejected f (← IO.FS.readBinFile s!"{dir}/{name}") do
      throw (IO.userError s!"object verification failed for {name}")
    unless verifyObject f matrix (← IO.FS.readBinFile s!"{dir}/{words}") do
      throw (IO.userError s!"instruction verification failed for {words}")

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, ci) in env.constants do
    unless (`MallowCert.Arm64).isPrefixOf (privateToUserName name) do continue
    if let .axiomInfo _ := ci then throwError "unexpected ARM64 axiom {name}"
    if ci.isTheorem then
      count := count + 1
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
  logInfo m!"Audited {count} ARM64 theorems, 0 forbidden axioms"
