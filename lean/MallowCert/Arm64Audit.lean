import Lean
import MallowCert.Arm64Ffi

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
    .memF .w32 false .v0 .sp (.index .x16 false), .memF .w32 true .v31 .sp (.scaled 3),
    .fp .w32 .v16 (.bits .xzr), .fromF .w32 .x2 .v9, .fp .w32 .v3 (.unary .mov .v2),
    .fcmp .w32 .v5 none, .fcmp .w32 .v1 (some .v3),
    .fp .w32 .v1 (.fma .v2 .v3 .v4), .fp .w32 .v19 (.unary .neg .v18),
    .fp .w32 .v0 (.unary .sqrt .v1), .fp .w32 .v9 (.int false .w64 .x10),
    .fp .w32 .v10 (.int true .w64 .x0), .fcvtz .w32 .w64 false .x2 .v4, .fcvtz .w32 .w64 true .x3 .v9,
    .neon .add16b .v31 .v17 .v0, .cbz .w64 .x0 81, .cbnz .w32 .x1 (-50),
    .tbnz63 .x9 79, .b (-52), .brk 1]
  for op in [Alu.add,.sub,.and,.orr,.eor,.mul,.sdiv,.udiv,.lsl,.lsr,.asr] do
    code := (code.push (.alu op .w64 .x30 .x0 .x17)).push (.alu op .w32 .x19 .x29 .x4)
  for c in [Arm64Cond.eq,.ne,.hs,.lo,.mi,.pl,.vs,.vc,.hi,.ls,.ge,.lt,.gt,.le] do
    code := code.push (.bCond c (-(BitVec.ofNat 19 code.size)))
    code := (code.push (.cset .w32 .x3 c)).push (.csel .w64 .x8 .x19 .x20 c)
  for op in [ScalarFP.fadd,.fsub,.fmul,.fdiv,.fmin,.fmax] do
    code := code.push (.fp .w32 .v17 (.binary op .v0 .v31))
  for op in [Neon.add4s,.fadd4s,.fmin4s,.fmax4s,.fmul4s,.fmla4s] do
    code := code.push (.neon op .v31 .v17 .v8)
  for op in [ScalarFP.fadd,.fsub,.fmul,.fdiv,.fmin,.fmax] do
    code := code.push (.fp .w64 .v17 (.binary op .v0 .v31))
  for w in [Arm64Width.w32,.w64] do
    for op in [FPUnary.floor,.ceil,.trunc,.mov,.sqrt,.neg] do
      code := code.push (.fp w .v31 (.unary op .v16))
    code := code ++ #[.fp w .v6 (.select .v18 .v0 .mi),.fp w .v6 (.fma .v18 .v0 .v31),
      .fp w .v16 (.bits .x9),.fromF w .x17 .v31,
      .memF w false .v16 .sp (.scaled 0),.memF w true .v31 .x0 (.scaled 0),
      .fcmp w .v17 none,.fcmp w .v17 (some .v31)]
    for iw in [Arm64Width.w32,.w64] do
      for u in [false,true] do
        code := code.push (.fp w .v2 (.int u iw .x3))
        code := code.push (.fcvtz w iw u .x3 .v2)
  code := code ++ #[.fp .w64 .v5 (.unary .convert .v3),.fp .w32 .v4 (.unary .convert .v6),
    .mem (.str .w64) .xzr .sp (.scaled 1)]
  for w in [Arm64Width.w32,.w64] do
    for op in [BitOp.rbit,.rev16,.rev,.clz] do code := code.push (.bitop op w .x30 .x9)
  code := code ++ #[.vec8 .cnt .v16 .v31,.vec8 .addv .v31 .v16]
  code := (code.push (.ldp .x29 .x30)).push .ret
  return { code, symbols := [⟨"probe",true,1,0,4*code.size⟩] }

-- The decoder accepts every matrix word except the unscaled and indexed
-- address forms, which it refuses by design.
run_cmd do
  for i in matrix.code do
    let word := encodeArm64 i
    let refused := match i with
      | .mem _ _ _ off | .ldrQ _ _ off | .strQ _ _ off | .memF _ _ _ _ off => !(off matches .scaled _)
      | _ => false
    unless (decodeArm64Word word).isSome == !refused do throwError "unexpected decoding of {repr i}"
  unless decodeArm64Word 0xd4200020 matches some (.brk 1) do throwError "BRK #1 encoding differs from Clang"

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

open Lean in
run_cmd do
  let p : Arm64Policy := {stackBytes := 32}
  let check := arm64_certify p []
  -- A safe nonterminating loop has an inductive invariant. Clobbering
  -- a register before entering it must still be rejected.
  unless check #[.b 0] && !check #[.movz .w64 .x19 0 0,.b 0] do
    throwError "loop closure or intermediate register check failed"
  let slice : Arm64Policy := {p with slices := [⟨.reg .x0,.reg .x1,1,false⟩]}
  -- The nonzero edge must dominate subtraction. CSEL and MSUB must
  -- reference the exact operands of the earlier comparison and division.
  let access : Array Arm64Insn := #[.alu .add .w64 .x5 .x0 .x4,.mem .ldrb .x0 .x5 (.scaled 0),.ret]
  let nonempty : Array Arm64Insn := #[.cmpImm .w64 .x1 0,.bCond .hi 2,.ret]
  let last : Array Arm64Insn := #[.movz .w64 .x3 1 0,.alu .sub .w64 .x3 .x1 .x3]
  let select := fun (r : R) => #[Arm64Insn.cmp .w64 .x2 .x3,.csel .w64 .x4 .x2 r .lo]
  let mask : Array Arm64Insn := #[.alu .and .w64 .x4 .x2 .x3]
  let rem := fun (r : R) => #[Arm64Insn.alu .udiv .w64 .x3 .x2 .x1,.madd true .w64 .x4 .x3 .x1 r]
  let guarded := fun ops => arm64_certify slice [] (nonempty ++ ops ++ access)
  unless guarded (last ++ select .x3) && guarded (last ++ mask) && guarded (rem .x2) &&
      !guarded (last ++ select .x6) && !guarded (rem .x6) &&
      !arm64_certify slice [] (last ++ mask ++ access) &&
      !arm64_certify slice [] (rem .x2 ++ access) do
    throwError "ARM64 min, mask or modulo lost its guard or operand identity"
  if arm64_certify slice [] #[.movz .w64 .x3 4 0,.alu .add .w64 .x4 .x2 .x3,
      .cmp .w64 .x4 .x1,.bCond .ls 2,.ret,.alu .add .w64 .x5 .x0 .x2,
      .mem (.ldr .w32) .x0 .x5 (.scaled 0),.ret] then
    throwError "accepted a wrapping index plus four without a prior bound"
  unless check #[.stp .x19 .x20, .movz .w64 .x19 42 0, .ldp .x19 .x20, .ret] do
    throwError "universal frame rejected"
  for bad in [Arm64Insn.movz .w64 .x19 5 0, .movz .w64 .x18 0 0, .movz .w64 .x30 0 0,
      .neon .add4s .v8 .v1 .v0, .stp .x19 .x20, .b (-1), .b 2,
      .alu .udiv .w64 .x0 .x0 .x1, .alu .sdiv .w32 .x0 .x0 .x1] do
    if check #[bad,.ret] then throwError "universal checker accepted {repr bad}"
  -- BRK ends a path without a RET, an epilogue or a successor. The state
  -- it exposes must still satisfy the frame rules.
  for good in [#[Arm64Insn.brk 1], #[.brk 0,.ret], #[.stp .x19 .x20,.movz .w64 .x19 7 0,.brk 65535],
      #[.cmpImm .w64 .x0 0,.bCond .hi 2,.brk 1,.ret]] do
    unless check good do throwError "universal checker rejected trap {repr good}"
  for bad in [#[Arm64Insn.movz .w64 .x19 5 0,.brk 1], #[.movz .w64 .x18 0 0,.brk 1],
      #[.mem .ldrb .x0 .x1 (.scaled 0),.brk 1], #[.addImm true .w64 .sp .sp 48,.brk 1],
      #[.cmpImm .w64 .x0 0,.bCond .hi 2,.brk 1], #[.brk proofTrap], #[.cmp .w64 .x0 .x1,.bCond .ls 2,.brk proofTrap,.ret]] do
    if check bad then throwError "universal checker accepted unsafe trap path {repr bad}"
  -- A slice-length precondition carries bounds from one slice to the other,
  -- but only below the branch that establishes it.
  let two : Arm64Policy := {p with slices := [⟨.reg .x0,.reg .x1,1,false⟩,⟨.reg .x2,.reg .x3,1,false⟩]}
  let paired := fun (c : Arm64Cond) => arm64_certify two [] #[.cmp .w64 .x1 .x3,.bCond c 2,.brk 1,
    .cmp .w64 .x4 .x1,.bCond .lo 2,.ret,.alu .add .w64 .x5 .x2 .x4,.mem .ldrb .x0 .x5 (.scaled 0),.ret]
  unless paired .eq && paired .ls && !paired .hs && !paired .ne do
    throwError "slice-length precondition refinement is wrong"
  if check #[.stp .x19 .x20, .mem (.str .w64) .x1 .sp (.scaled 0), .ldp .x19 .x20, .ret] then
    throwError "accepted saved-register corruption"
  if check #[.cmp .w64 .x0 .x1, .bCond .eq 2, .ret, .mem .ldrb .x0 .x1 (.scaled 0), .ret] then
    throwError "accepted unsafe alternate branch"
  for w in [Arm64Width.w32,.w64] do
    let div : Array Arm64Insn := #[.alu .sdiv w .x0 .x0 .x1,.ret]
    let bounded := fun (iv : Interval) (tn : Tnum) =>
      arm64_certify {p with bounds := fun i => if i == 1 then (iv,tn) else (.full,.unknown)} [] div
    unless bounded (.range 1 127) .unknown && bounded .full ⟨1,0xfffffffc⟩ do
      throwError "scalar division bounds rejected"
    if bounded (.singleton (width w).mask64) .unknown ||
        bounded (.singleton (if w == .w32 then 0x100000000 else 0)) .unknown then
      throwError "accepted possible signed division fault"
  logInfo "Universal branch, frame, division and register checks passed"

-- Bit operations on zero, one, the sign bits and asymmetric byte patterns.
run_cmd do
  for (w,x,rev,rev16,rbit,clz) in ([
      (.w32,0,0,0,0,32),(.w32,1,0x01000000,0x100,0x80000000,31),(.w32,0x80000000,0x80,0x00800000,1,0),
      (.w32,0x01020304,0x04030201,0x02010403,0x20c04080,7),(.w32,0xffffffff01020304,0x04030201,0x02010403,0x20c04080,7),
      (.w64,0,0,0,0,64),(.w64,1,0x0100000000000000,0x100,0x8000000000000000,63),(.w64,0x80000000,0x8000000000,0x00800000,0x100000000,32),
      (.w64,0x0102030405060708,0x0807060504030201,0x0201040306050807,0x10e060a020c04080,7),
      (.w64,0xffffffffffffffff,0xffffffffffffffff,0xffffffffffffffff,0xffffffffffffffff,0)] :
      List (Arm64Width × X × X × X × X × X)) do
    unless bitResult .rev w x == rev && bitResult .rev16 w x == rev16 && bitResult .rbit w x == rbit &&
        bitResult .clz w x == clz do throwError "bit operation semantics differ at {x}"
  for (x,n) in ([(0,0),(1,1),(0x80000000,1),(0x0102030405060708,13),(0xffffffffffffffff,64)] : List (X × Nat)) do
    unless vec8Result .addv (vec8Result .cnt (x.zeroExtend 128)) == BitVec.ofNat 128 n do
      throwError "population count semantics differ at {x}"

-- A slice whose base and count arrive on the caller stack, in x9 and x10.
open Lean in
run_cmd do
  let p : Arm64Policy := {stackBytes := 32, args := [(0,8),(8,8)], slices := [⟨.stack 0,.stack 8,4,false⟩]}
  let rw : Arm64Policy := {p with slices := [⟨.stack 0,.stack 8,4,true⟩]}
  let load := fun (r : Arm64Reg) (k : BitVec 12) => Arm64Insn.mem (.ldr .w64) r .sp (.scaled k)
  let use := fun (c : Arm64Cond) (op : Access) => #[Arm64Insn.cmp .w64 .x2 .x10,.bCond c 2,.b 3,
    .addShift .w64 .x16 .x9 .x2 2,.mem op .x0 .x16 (.scaled 0)]
  let direct := fun (q : Arm64Policy) (c : Arm64Cond) (op : Access) =>
    arm64_certify q [] (#[load .x9 0,load .x10 1] ++ use c op ++ #[.ret])
  unless direct p .lo (.ldr .w32) && direct rw .lo (.str .w32) do throwError "stack slice rejected"
  if direct p .ls (.ldr .w32) || direct rw .hi (.ldr .w32) then throwError "accepted an out-of-bounds stack slice"
  if direct p .lo (.str .w32) then throwError "accepted a write through a read-only stack slice"
  if direct p .lo (.ldr .w64) then throwError "accepted an access past the last stack slice element"
  if arm64_certify p [] (#[load .x9 0,load .x10 0] ++ use .lo (.ldr .w32) ++ #[.ret]) then
    throwError "accepted a stack slice pointer as its count"
  if arm64_certify {p with args := [(0,8)]} [] (#[load .x9 0,load .x10 1] ++ use .lo (.ldr .w32) ++ #[.ret]) then
    throwError "accepted a load past the caller arguments"
  -- Spill both words, clobber the registers, damage the frame and reload.
  let spilled := fun (q : Arm64Policy) (op : Access) (damage : Array Arm64Insn) (from_ : BitVec 12) =>
    let down : Arm64Insn := .addImm true .w64 .sp .sp 32
    let up : Arm64Insn := .addImm false .w64 .sp .sp 32
    arm64_certify q [] (#[down,load .x9 4,load .x10 5,.mem (.str .w64) .x9 .sp (.scaled 0),.mem (.str .w64) .x10 .sp (.scaled 1),
      .movz .w64 .x9 0 0,.movz .w64 .x10 0 0] ++ damage ++ #[load .x9 from_,load .x10 1] ++ use .lo op ++ #[up,.ret])
  unless spilled p (.ldr .w32) #[] 0 && spilled rw (.str .w32) #[] 0 &&
      spilled p (.ldr .w32) #[.mem .strb .x3 .sp (.scaled 16)] 0 do throwError "spilled stack slice rejected"
  if spilled p (.str .w32) #[] 0 then throwError "accepted a write through a spilled read-only slice"
  for damage in [Arm64Insn.mem (.str .w64) .x3 .sp (.scaled 0),.mem .strb .x3 .sp (.scaled 7),
      .mem (.str .w32) .x3 .sp (.scaled 3),.mem .strh .xzr .sp (.scaled 4)] do
    if spilled p (.ldr .w32) #[damage] 0 then throwError "accepted a damaged spill slot: {repr damage}"
  if spilled p (.ldr .w32) #[] 2 then throwError "accepted an uninitialized spill slot"
  -- Apple packs two u32 arguments into one word. AAPCS64 slots do not overlap it.
  let packed : Arm64Policy := {stackBytes := 0, args := [(0,4),(4,4),(8,1),(9,1),(10,2)]}
  for (good,i) in ([(true,.mem (.ldr .w32) .x0 .sp (.scaled 1)),(true,.mem .ldrsw .x0 .sp (.scaled 1)),
      (true,.mem .ldrb .x0 .sp (.scaled 9)),(true,.mem .ldrsb .x0 .sp (.scaled 9)),(true,.mem .ldrh .x0 .sp (.scaled 5)),
      (false,.mem (.ldr .w32) .x0 .sp (.scaled 2)),(false,.mem (.ldr .w64) .x0 .sp (.scaled 0)),
      (false,.mem .ldrh .x0 .sp (.scaled 4)),(false,.mem .ldrb .x0 .sp (.scaled 12)),
      (false,.mem (.str .w32) .x0 .sp (.scaled 1))] : List (Bool × Arm64Insn)) do
    unless arm64_certify packed [] #[i,.ret] == good do throwError "packed caller argument: {repr i}"
  logInfo "Caller stack slices, spill slots and packed arguments passed"

private def checkWires (dir : String) : IO Unit := do
  for name in ["find_byte","paeth","sum_window","read_word","neon_loop","unbounded","readonly","imbalance"] do
    let cert ← IO.FS.readBinFile s!"{dir}/{name}.cert"
    let some (o,_) := decodeArm64Cert cert | throw (IO.userError s!"invalid certificate for {name}")
    for ext in ["elf","macho"] do
      let policy ← IO.FS.readBinFile s!"{dir}/{name}.{ext}.policy"
      let file ← IO.FS.readBinFile s!"{dir}/{name}.{ext}"
      let some (f,p) := decodeArm64Policy policy | throw (IO.userError s!"invalid policy for {name}")
      unless entrySymbol p o && verifyObject f o file do
        throw (IO.userError s!"object mismatch for {name}.{ext}")
      let expected : UInt32 := if ["unbounded","readonly","imbalance"].contains name then 1 else 0
      let status := checkArm64ObjectStatus policy cert file
      unless status == expected do
        IO.eprintln (explainArm64Object policy cert file)
        throw (IO.userError s!"{name}.{ext}: expected {expected}, got {status}")
      if expected == 0 then
        let some parsed := parse f file | throw (IO.userError "invalid format")
        for offset in [0,parsed.text,file.size-1] do
          unless checkArm64ObjectStatus policy cert (file.set! offset (file[offset]! ^^^ 1)) == 1 do
            throw (IO.userError s!"accepted mutation at {offset}")
        unless checkArm64ObjectStatus (policy.push 0) cert file == 2 &&
            checkArm64ObjectStatus policy (cert.push 0) file == 2 &&
            checkArm64ObjectStatus policy (cert.extract 0 (cert.size-1)) file == 2 &&
            checkArm64ObjectStatus policy (cert.set! 8 (cert[8]! ^^^ 1)) file == 2 &&
            checkArm64ObjectStatus (policy.extract 0 (policy.size-1)) cert file == 2 do
          throw (IO.userError "accepted malformed wire")
    IO.println s!"{name}: ELF64 + Mach-O checks passed"

end MallowCert.Arm64

-- Test entry point. Pass the actual Blood objects to the Lean verifier.
open MallowCert.Arm64 in
def main (args : List String) : IO Unit := do
  if let ["--cert",dir] := args then return ← checkWires dir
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
