import Lean
import MallowCert.X86.Guard

open MallowCert.Core.Guard MallowCert.Core.SeccompBpf MallowCert.X86.Guard

-- Scan both proof modules, including generated and private declarations.
-- Native decision procedures would add axioms outside this list.
open Lean in
run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut stated := 0
  let mut used : List Name := []
  let modules := [`MallowCert.Core.Guard, `MallowCert.X86.Guard]
  let mut seen : List Name := []
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless modules.contains mod do continue
    if ci matches .axiomInfo _ then throwError "Unexpected Guard axiom {name}"
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete Guard declaration {name}"
    if ci.isTheorem then
      unless seen.contains mod do seen := mod :: seen
      total := total + 1
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
        unless used.contains ax do used := ax :: used
      if (← Elab.Command.liftCoreM (findDeclarationRanges? name)).isSome then stated := stated + 1
  for mod in modules do
    unless seen.contains mod do throwError "{mod} missing from Guard audit"
  logInfo m!"Audited {total} Guard theorems, 0 native bv_decide checks, 0 forbidden axioms, 0 unexpected axioms, 0 sorry ({stated} stated in source, the rest generated). Axioms used: {used}"

example := @filter_safe
example := @locked_exec_eperm
example := @syscall_failure
example := @lock_before_read
example := @guard_trace_safe
example := @early_error
example := @decoded_export
example := @issued_effect
example := @issued_read_locked
example := @issued_mapping_nonexec
example := @pwrite_source
example := @trace_refines
example := @x86_guard_module_trace_safe
example := @pageStartGuard_checked
example := @pageStartGuard_trace_safe
example := @slotPublishGuard_checked
example := @slotPublishGuard_trace_safe
example := @successful_code_write
example := @no_second_write
example := @reject_unguarded_read
example := @reject_skipped_nnp
example := @reject_advance_on_error
example := @reject_openat
example := @reject_second_syscall
example := @reject_unsealed_publish
example := @reject_missing_write_seal
example := @reject_bad_lock_spec
example := @reject_bad_publish_spec

-- Exercise actual byte execution with hostile caller registers, arbitrary
-- clobbers, invalid exports, failed kernel calls, short writes and retries.
private def call (index : Nat) (r : UInt64 := 0) : Invocation :=
  ⟨index, fun _ => 0xdeadbeef, r, 0xaaaa, 0xbbbb⟩

private def page (xs : List Invocation) := runX86 pageStartSpec pageStartGuard 17 xs
private def broker (xs : List Invocation) := runX86 slotPublishSpec slotPublishGuard 17 xs

#guard (page [call 4]).issued.isNone && (page [call 4]).regs .rax == eperm
#guard (page [call 0, call 1, call 3, call 4]).bss.tag == 2
#guard (page [call 0, call 1, call 2 eperm, call 3, call 4]).world.phase == .starting
private def locked := [call 4, call 0, call 0, call 1, call 2, call 3 eperm, call 3, call 600]
#guard (page locked).world.noNewPrivs && (page locked).world.phase == .locked
#guard !(page (locked ++ [call 4 eperm])).world.hasReadExternal
#guard (page (locked ++ [call 4 3])).world.hasReadExternal
#guard (page (locked ++ [call 4 3])).regs .rax == 3
#guard (page (locked ++ [call 4 3])).regs .rcx == 0xaaaa
#guard (page (locked ++ [call 4 3])).regs .r11 == 0xbbbb
#guard [9, 10].all fun nr =>
  (syscallEffect browserPagePolicy (page locked).world nr ⟨0,4096,5,0,0,0⟩ 0 0).rax == eperm

private def filled := [call 0 37, call 1 64, call 1 4096]
private def written := filled ++ [call 2 1, call 2 1, call 3 eperm]
private def sealedSlot := broker (written ++ [call 3, call 0 45, call 1 4096, call 2 1])
#guard (broker [call 0 eperm]).bss.tag == 0
#guard (broker [call 0 37, call 1 64, call 2 1]).bss.tag == 1
#guard (broker filled).bss.fd == 37 && ((broker filled).world.objects 37).trapFilled
#guard (broker (filled ++ [call 2 0])).bss.tag == 2
#guard (broker written).bss.tag == 3 && ((broker written).world.objects 37).staged
#guard !(broker (written ++ [call 2 1])).issued.isSome
#guard sealedSlot.bss.tag == 4 && decide (sealedSlot.world.objects 37 = published)
#guard decide (sealedSlot.world.objects 45 = absent)


-- Exercise the other instruction forms through the same byte decoder.
private def memorySpec : GuardSpec where
  policy := browserPagePolicy
  states := [.boot, .mapped, .readOnly]
  init := 0
  ops := [⟨"map", 0, .mapPage, 1⟩, ⟨"protect", 1, .protectPage, 2⟩,
          ⟨"free", 2, .unmapPage, 0⟩, ⟨"query", 0, .query .boot, 0⟩]

private def memoryGuard : List GuardProc :=
  memorySpec.ops.zipIdx.map fun (op, i) =>
    ⟨op.name, ⟨((encodeGuard i (pattern op)).getD []).toArray⟩⟩

private def memory (xs : List Invocation) := runX86 memorySpec memoryGuard 17 xs
#guard checkX86GuardModule memorySpec memoryGuard
#guard (memory [call 3]).issued.isNone && (memory [call 3]).regs .rax == 0
#guard (memory [call 0 0x800000]).bss.fd == 0x800000
#guard ((memory [call 0 0x800000]).world.objects (mapping 0x800000)).rights.write
#guard !((memory [call 0 0x800000, call 1]).world.objects (mapping 0x800000)).rights.write
#guard (memory [call 0 0x800000, call 1, call 2]).bss.tag == 0
#guard !(checkX86GuardModule memorySpec
  (memoryGuard.modify 0 fun p => { p with text := p.text.set! 34 7 }))
