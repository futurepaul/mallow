import MallowCert.Wire
import MallowCert.Object
import MallowCert.X86.CpuFeatures

namespace MallowCert

@[export mw_lean_certify_wire]
def certifyWireStatus (bytes : ByteArray) : UInt32 := certifyWire bytes

@[export mw_lean_certify_wire_with_policy]
def certifyWireWithPolicyStatus (policy cert : ByteArray) : UInt32 :=
  certifyX86WireWithPolicy policy cert

@[export mw_lean_certify_object_with_policy]
def certifyObjectWithPolicyStatus (policy wire elf : ByteArray) : UInt32 :=
  checkObjectWithPolicy policy wire elf

private def encodeCpuFeatures (m : WireMachModule) : ByteArray := Id.run do
  -- MWC1 symbols are unique. Calls index this array, not the procedure list.
  let mut procs := []
  let mut exports := #[]
  for b in m.procs do
    let some id := m.names.idxOf? b.name | return .empty
    if b.exported then exports := exports.push (b.name, id.toUInt32)
    procs := (⟨id.toUInt32, b.insns.toList⟩ : X86.CpuFeatures.Proc) :: procs
  let table := X86.CpuFeatures.moduleTable procs
  let mut out := ByteArray.empty.push 1
  for (name, id) in exports do
    for word in [name.utf8ByteSize.toUInt32, X86.CpuFeatures.lookup table id] do
      for i in [:4] do out := out.push (word >>> (8*i).toUInt32).toUInt8
    out := out ++ name.toUTF8
  return out

/-- A successful reply starts with 1, then (UTF-8 byte length, mask, name)
    for each export. Both words are u32 LE. An empty reply means rejection. -/
@[export mw_lean_x86_cpu_features]
def x86CpuFeatures (policy wire elf : ByteArray) : ByteArray :=
  match decodeX86Policy policy, decodeWireMachModule wire with
  | some p, some m =>
    if validateElfAgainstModule p.base.toPublicPolicy m elf && checkX86Module p m then
      encodeCpuFeatures m
    else .empty
  | _, _ => .empty

theorem x86CpuFeatures_accepted {policy wire elf : ByteArray}
    (ok : x86CpuFeatures policy wire elf ≠ .empty) :
    checkObjectWithPolicy policy wire elf = 0 := by
  unfold x86CpuFeatures at ok
  unfold checkObjectWithPolicy
  cases hp : decodeX86Policy policy <;> cases hm : decodeWireMachModule wire <;>
    simp [hp, hm, validateElfAgainstModule] at ok ⊢
  split <;> simp_all

@[export mw_lean_schema_fingerprint]
def schemaFingerprint (_ : UInt8) : UInt64 := machSchemaFingerprint

/-- Low word is the existing ABI status. High word is the decoded count
    on success. This probe does not check control flow or invariants. -/
@[export mw_lean_decode_mach_stream]
def decodeMachStreamStatus (bytes : ByteArray) : UInt64 :=
  match decodeMachInsnStream bytes with
  | none => 2
  | some insns =>
    if insns.all MachInsn.wellFormed then insns.size.toUInt64 <<< 32 else 1

/- Diagnostic replay only. The status functions above remain the sole authority
   for acceptance. PCs index the instruction array, including synthetic ops. -/
private def location (w : WireMachModule) (b : ProcBundle) (pc : Nat) : String :=
  -- Use the original opcode, since the safety projection collapses (e.g.)
  -- fused arithmetic and ordinary vector loads into the same instruction.
  let op : Option String := do
    let proc ← w.procs.find? (·.name == b.name)
    let ins ← proc.insns[pc]?
    let tag := Mach.machInsnWire.tagOf ins
    let row ← Mach.machInsnWire.ctors.find? (·.spec.tag == tag)
    return row.spec.name
  s!"proc '{b.name}', PC {pc} ({op.getD "<missing>"})"

private def accessReason (b : ProcBundle) (a : AbsState) (m : MemOp) (wr : Bool) (bytes : Nat) :
    String := Id.run do
  if m.disp < 0 then return s!"negative memory displacement {m.disp}"
  let some (rid,writable) := (do
    if let some gid := m.global then
      let g ← b.cert.globals.find? (·.rid == gid)
      return (gid,g.writable)
    let r ← m.base
    match a.regCaps r with
    | .ptrRegion id _ w _ | .sliceRegion id _ _ w _ => return (id,w)
    | _ => none : Option (Nat × Bool)) | return "memory base has no dereferenceable region"
  if rid ≥ b.cert.maxRid || !a.liveRegs.contains rid then return s!"memory region {rid} is not live"
  if wr && !writable then return s!"write to read-only region {rid}"
  if wr && checkAccessBytes b.cert.maxRid b.cert.globals a m false bytes then
    return s!"write overlaps protected fields in region {rid}"
  if let some ix := m.index then
    let reg := (reprStr ix).replace "MallowCert.Reg." ""
    return s!"unproven index bound for {bytes}B access at {reg}*{m.scale}+{m.disp} in region {rid}"
  return s!"{bytes}B access at offset {m.disp} exceeds proven bounds of region {rid}"

private def instructionReason (b : ProcBundle) (a : AbsState) (i : Insn) : String := Id.run do
  if !a.wf then return "malformed abstract state (value IDs or register facts)"
  if !i.validWidths then return "invalid operand widths"
  if !i.stackSafe then return "illegal stack pointer use"
  let next := "instruction postcondition does not imply the successor invariant"
  let mem := fun m wr => checkMemAccess b.cert.maxRid b.cert.globals a m wr
  let vec := fun (m : VecMem) wr aligned =>
    if checkVecAccess b.cert.maxRid b.cert.globals a wr aligned m then next
    else if m.stack then "vector stack access exceeds frame or lacks alignment"
    else if aligned && !checkVecAlign b.cert.globals a m then s!"{m.size.bytes}B vector alignment not proven"
    else accessReason b a m.addr wr m.size.bytes
  match i with
  | .loadMem _ _ m | .movzxMem _ _ m | .movsxMem _ _ m | .cmpMem _ m _ | .aluMem _ _ m =>
    if !mem m false then return accessReason b a m false m.width.bytes
  | .storeReg _ m r =>
    if !mem m true then return accessReason b a m true m.width.bytes
    if a.regCaps r != .scalar then return "cannot store a pointer as scalar data"
  | .storeImm _ m _ => if !mem m true then return accessReason b a m true m.width.bytes
  | .crc32 _ src | .count _ _ src =>
    if let .mem m := src then
      if !mem m false then return accessReason b a m false m.width.bytes
    if let .count op .. := i then
      if op.isScan && !scanNonZero a src then return "bit scan input not proven nonzero"
  | .arrLoad _ _ m | .arrStore m .. =>
    if !checkArray b.cert.arrays a m then return "stack array access has an unproven index bound"
    if let .arrLoad .. := i then
      if !checkArray (initializedArrays b.cert.arrays a) a m then return "uninitialized stack array range"
  | .stackZero .. => return "invalid stack zeroing range or postcondition"
  | .vecLoad aligned m | .vecPtest aligned (some m) =>
    return vec m false aligned
  | .vecStore aligned m =>
    return vec m true aligned
  | .maskedMove wr lane _ k _ m =>
    if !checkMasked a wr lane k m then return "masked access lacks a valid in-bounds mask prefix"
  | .gprToVec r => if a.regCaps r != .scalar then return "vector input requires a scalar register"
  | .divS w r => if !a.divSignedSafe w r then return "signed division guard missing (zero or overflow)"
  | .divU w r =>
    let v := a.regVals r
    let d := a.getInterval v
    let hi := a.getInterval (a.regVals .rdx)
    if w == .w32 && !(d.fitsInBits w && hi.fitsInBits w) then return "division operands may exceed 32 bits"
    if d.lo == 0 && !(a.getTnum v).isNonZero then return "unsigned division guard missing: divisor may be zero"
    if !(hi.hi < d.lo || hi.hi == 0 || proveDiffLe (a.regVals .rdx) v 1 a.diffs) then
      return "unsigned division guard missing: quotient may overflow"
  | .callSafe name _ args _ _ =>
    if !args.all (checkCallArg b.cert.maxRid a) then return s!"call '{name}' argument contract mismatch"
    return s!"call '{name}' postcondition does not imply the successor invariant"
  | .jmp target | .jcc _ target => return s!"branch to PC {target} has an invalid target or successor invariant"
  | .jmpTable _ _ _ d _ => return s!"jump table (default PC {d}) has an invalid target or successor invariant"
  | .tailCallTable _ _ _ d _ _ args =>
    if a.spDelta != 0 then return s!"unbalanced stack at table tailcall (RSP delta {a.spDelta})"
    if let some r := Reg.saved.find? (fun r => a.regVals r != r.toNat) then
      return s!"callee-saved register {(reprStr r).replace "MallowCert.Reg." ""} not restored before table tailcall"
    if !args.all (checkCallArg b.cert.maxRid a) then return s!"table tailcall (default '{d}') argument contract mismatch"
    return s!"table tailcall (default '{d}') has invalid registers, table size or index capability"
  | .assertFact f => if !checkAssertFact a f then return "assertion not implied by register facts"
  | .stackLoad .. | .callerStackLoad .. => return "invalid or uninitialized stack slot or load postcondition"
  | .stackStore .. => return "invalid spill offset or spill postcondition"
  | .ioSubmit .. | .ioReclaim .. => return "I/O ownership transfer or region liveness mismatch"
  | .ret =>
    if a.spDelta != 0 then return s!"unbalanced stack at return (RSP delta {a.spDelta})"
    if let some r := Reg.saved.find? (fun r => a.regVals r != r.toNat) then
      return s!"callee-saved register {(reprStr r).replace "MallowCert.Reg." ""} not restored"
  | .unsafeOp => return "unsafe operation"
  | _ => pure ()
  return next

private def moduleReason (p : PublicPolicy) (w : WireMachModule) : String := Id.run do
  let m := w.toProgramModule
  if !policyMatches p m then
    if m.publicGlobals != p.publicGlobals then return "global table differs from source policy"
    for (name,io) in m.imports do
      if ImportPolicy.mk name io ∉ p.imports then return s!"import '{name}' absent from policy or I/O mismatch"
    for b in m.procs do
      if !b.cert.globals.all (fun g => decide (g ∈ p.publicGlobals)) then
        return s!"{location w b 0}: global region outside policy"
      if b.exported && !p.exports.any (fun x => matchesExport p x b) then
        return s!"{location w b 0}: exported ABI, capabilities or I/O contract differs from policy"
    for x in p.exports do
      if !m.procs.any (matchesExport p x) then return s!"missing policy export '{x.name}'"
    return "duplicate export or global region in policy"
  if m.procs.isEmpty then return "no procedures"
  let mut seen : Std.HashSet String := {}
  for b in m.procs do
    if seen.contains b.name then return s!"duplicate procedure '{b.name}'"
    seen := seen.insert b.name
    if b.localStackBound > b.totalStackBound || b.totalStackBound > m.stackBound then
      return s!"{location w b 0}: inconsistent local/total/module stack bounds"
    for pc in [:b.prog.size] do
      let some i := b.prog[pc]? | return s!"{location w b pc}: missing instruction"
      let some a := b.cert.invs[pc]? | return s!"{location w b pc}: missing invariant"
      if a.spDelta < -4096 then return s!"{location w b pc}: frame size {-a.spDelta}B exceeds 4096B"
      if a.spDelta > 0 || a.spDelta % 8 != 0 then
        return s!"{location w b pc}: invalid stack pointer delta {a.spDelta}"
      if !checkStackAt m b pc then return s!"{location w b pc}: frame exceeds declared bound or call rank invalid"
      if !checkInsn b.prog b.cert pc i then return s!"{location w b pc}: {instructionReason b a i}"
      if !checkLink m b pc then
        if let .callSafe name _ _ tailCall _ := i then
          if !validCallFrame b pc a.spDelta tailCall then return s!"{location w b pc}: invalid call frame for '{name}'"
          return s!"{location w b pc}: call target '{name}' missing or callee contract mismatch"
        if let .tailCallTable _ _ _ d _ _ _ := i then
          return s!"{location w b pc}: table tailcall (default '{d}') target missing or callee contract mismatch"
        if !checkReturn a b.result then return s!"{location w b pc}: unproven return bound"
        return s!"{location w b pc}: return does not restore live regions"
      if !validInstructions {b with prog := #[i], cert := {b.cert with invs := #[a]}} then
        return s!"{location w b pc}: invalid stack operand, global reference or I/O effect"
    if !arrayLayout b then
      for i in b.prog, a in b.cert.invs, pc in [:b.prog.size] do
        if !arrayLayout {b with prog := #[i], cert := {b.cert with invs := #[a]}} then
          return s!"{location w b pc}: invalid stack array layout or overlapping spill"
    if !checkEntry b then return s!"{location w b 0}: invalid ABI entry, global or ownership contract"
  return "invalid procedure or invariant count"

open X86.Ct in
private def ctReason (w : WireMachModule) (row : X86Attributes) : String := Id.run do
  let some proc := w.procs.find? (·.name == row.name) | return s!"missing export '{row.name}'"
  let some mask := row.mask | return "missing mask"
  let b := proc.toBundle w
  let info := hints proc
  for (pc,a) in inferGraph b.prog info mask do
    let some i := b.prog[pc]? | return s!"{location w b pc}: missing instruction"
    let z := info pc
    if (inspect b.prog info (pc,a)).isSome then continue
    let why :=
      if i == .ret then "uncleared confidential spill"
      else if !z.allowed || !allowed a z i then "unsupported operation or private stack write"
      else if (branch i).isSome then "branch depends on confidential flags"
      else if (divisor i).isSome then "confidential division operand"
      else if (countReg i).isSome then "confidential shift count"
      else "confidential memory address"
    return s!"{location w b pc}: {why}"
  return s!"proc '{row.name}': flow graph did not close"

private def explainWithPolicy (policy wire : ByteArray) (elf : Option ByteArray) : String := Id.run do
  let some ext := decodeX86Policy policy | return "x86_64 policy decode: malformed MWP1"
  let some w := decodeWireMachModule wire | return "x86_64 wire decode: malformed MWC1 or schema mismatch"
  for proc in w.procs do
    if let some (pc, why) := proc.inferenceFailure then
      return s!"x86_64 invariant inference: {location w (proc.toBundle w) pc}: {why}"
  let p := ext.base.toPublicPolicy
  if let some bytes := elf then
    if !validateElfAgainstModule p w bytes then return "ELF correspondence: " ++ Elf.explain p w bytes
  if !checkX86Requires ext w then
    for row in ext.attributes do
      if !checkX86Requires {ext with attributes := [row]} w then
        return s!"x86_64 proc '{row.name}': invalid requires guard"
  if !checkCT ext w then
    for row in ext.attributes do
      if !checkCT {ext with attributes := [row]} w then
        return "x86_64 constant-time: " ++ ctReason w row
  return "x86_64 module certification: " ++ moduleReason p w

@[export mw_lean_explain_wire_with_policy]
def explainWireWithPolicy (policy wire : ByteArray) : String := explainWithPolicy policy wire none

@[export mw_lean_explain_object_with_policy]
def explainObjectWithPolicy (policy wire elf : ByteArray) : String := explainWithPolicy policy wire (some elf)

end MallowCert
