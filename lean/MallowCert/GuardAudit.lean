import Lean
import MallowCert.X86.Guard
import MallowCert.Core.GpuLaunchGuard
import MallowCert.Core.IoRingGuard
import MallowCert.X86.IoRingGuard
import MallowCert.Spirv.Ffi

open MallowCert.Core.Guard MallowCert.Core.SeccompBpf MallowCert.X86.Guard

namespace MallowCert.Core.Guard.Gpu.Example

open MallowCert.Spirv

private def wire (ws : List Nat) : ByteArray := ⟨(ws.flatMap pack).toArray⟩

-- One writable output at least as long as the read-only input. The
-- workgroup writes its global index behind an array-length check.
def kernel : KernelPolicy :=
  let p := wire [0x31505053,1,107,64,2,1,1,4,0,1,0,0,0,1,4,0,1,0,0,0]
  let c := wire [0x31435053,2,0,0,3,1,0,4,2,10,0,1,7,2,5,1,0,0,0,0,0,0,0]
  ⟨p,c,assemble p c,[0,1],16,4096⟩

def spec : GpuLaunchGuard :=
  ⟨4096,8192,[⟨4096,2048⟩,⟨6144,2048⟩],[kernel,{kernel with slots := [1,0]}]⟩

def opened : State := run spec [.done,.openPage 7 0,.openPage 7 1,.upload 7 1 128]

#guard checkGuard spec
#guard !checkGuard {spec with passes := [{kernel with object := .empty}]}
#guard !checkGuard {spec with passes := [{kernel with slots := [0,0]}]}
#guard !checkGuard {spec with pool := [⟨4096,1024⟩,⟨6144,2048⟩]}
#guard !checkGuard {spec with pool := [⟨4100,1024⟩,⟨6144,1024⟩]}
#guard !checkGuard {spec with pool := [⟨4096,2048⟩,⟨5120,2048⟩]}

-- Both passes use exactly the same certified object with different
-- bindings. Install neither pass if the loader rejects those bytes.
def installed : GpuLaunchGuard :=
  if checkGuard spec then spec else {spec with passes := []}

#guard installed.passes.length == 2

theorem gpu_spec_checked : checkGuard installed = true := by
  unfold installed
  split
  · assumption
  · decide +kernel

theorem reject_wrong_page : (issue spec opened (.launch 0 8 0 1 1)).isNone := by decide +kernel
theorem reject_excess_work : (issue spec opened (.launch 0 7 0 2 33)).isNone := by decide +kernel
theorem reject_wrapped_id : (issue spec opened (.launch 0 7 (2^26) 1 1)).isNone := by decide +kernel
theorem reject_dirty_reuse :
    (issue spec (run spec [.done,.openPage 7 0,.closePage 7,.openPage 8 0])
      (.launch 0 8 0 1 1)).isNone := by decide +kernel

#guard (issue spec opened (.launch 0 7 1 2 32)).any (!·.barrier)
#guard (issue spec (step spec opened (.launch 0 7 1 2 32)) (.launch 1 7 0 1 1)).any (·.barrier)
#guard (issue spec (run spec [.done,.openPage 7 0]) (.launch 0 7 0 1 1)).isSome
#guard (issue spec (run spec [.openPage 7 0]) (.launch 0 7 0 1 1)).isNone

end MallowCert.Core.Guard.Gpu.Example

example := @Gpu.gpu_launch_guard_trace_safe
example := Gpu.gpu_launch_guard_trace_safe _ Gpu.Example.gpu_spec_checked

-- Scan the proof modules, including generated and private declarations.
-- Native decision procedures would add axioms outside this list.
open Lean in
run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut stated := 0
  let mut used : List Name := []
  let modules := [`MallowCert.Core.Guard, `MallowCert.Core.GpuLaunchGuard, `MallowCert.X86.Guard,
    `MallowCert.Core.IoRingGuard, `MallowCert.X86.IoRingGuard]
  let mut seen : List Name := []
  for (name, ci) in env.constants do
    let mod := if let some idx := env.getModuleIdxFor? name then
        env.header.moduleNames[idx.toNat]! else env.header.mainModule
    unless modules.contains mod || (`MallowCert.Core.Guard.Gpu.Example).isPrefixOf name do continue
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

-- Audit `Core.IoRingGuard` and `X86.IoRingGuard` theorems & axiom footprints.
example := @MallowCert.Core.IoRingGuard.pool_slots_disjoint
example := @MallowCert.Core.IoRingGuard.softlink_rejected_at_boundary
example := @MallowCert.Core.IoRingGuard.cpu_access_rejected_until_reclaimed
example := @MallowCert.Core.IoRingGuard.submit_chain_requires_owned_and_closed
example := @MallowCert.Core.IoRingGuard.enter_never_submits_in_flight
example := @MallowCert.Core.IoRingGuard.ioRingGuard_trace_safe
example := @MallowCert.X86.IoRingGuard.x86_iouring_issued_enter_exact
example := @MallowCert.X86.IoRingGuard.x86_iouring_cpu_gate_safe
example := @MallowCert.X86.IoRingGuard.x86_iouring_softlink_rejected
example := @MallowCert.X86.IoRingGuard.x86_iouring_guard_module_trace_safe
example := @MallowCert.X86.IoRingGuard.defaultIoRingGuard_checked
example := @MallowCert.X86.IoRingGuard.defaultIoRingGuard_trace_safe

#print axioms MallowCert.Core.IoRingGuard.ioRingGuard_trace_safe
#print axioms MallowCert.X86.IoRingGuard.x86_iouring_guard_module_trace_safe
#print axioms MallowCert.X86.IoRingGuard.defaultIoRingGuard_checked
#print axioms MallowCert.X86.IoRingGuard.defaultIoRingGuard_trace_safe

-- Exercise concrete x86-64 `io_uring` guard machine-byte execution over `0x0F 0x05` (`426`)
-- with hostile caller registers, arbitrary clobbers, failed syscalls, short reads,
-- `-ECONNRESET`, `-ENOENT`, `IOSQE_IO_LINK` rejections, premature reclaim attempts,
-- and concurrent 2-slot out-of-order DMA completion.
section IoRingGuardExecution
open MallowCert.Core.IoRing MallowCert.Core.IoRingGuard MallowCert.X86.IoRingGuard

private def ioCall (index : Nat) (rdi : UInt64 := 0xdeadbeef) (ret : UInt64 := 3) : X86TraceEvent :=
  .call ⟨index, fun r => if r = .rdi then rdi else 0xdeadbeef, ret, 0xaaaa, 0xbbbb⟩

private def runDefault (xs : List X86TraceEvent) :=
  runX86IoRing defaultIoRingSpec defaultIoRingGuard xs

private def runDual (xs : List X86TraceEvent) :=
  runX86IoRing dualSlotIoRingSpec dualSlotIoRingGuard xs

private def b0 : Fin defaultIoRingSpec.cfg.numBufs := ⟨0, by decide⟩
private def f0 : Fin defaultIoRingSpec.cfg.numFds := ⟨0, by decide⟩
private def db0 : Fin dualSlotIoRingSpec.cfg.numBufs := ⟨0, by decide⟩
private def db1 : Fin dualSlotIoRingSpec.cfg.numBufs := ⟨1, by decide⟩
private def df0 : Fin dualSlotIoRingSpec.cfg.numFds := ⟨0, by decide⟩
private def df1 : Fin dualSlotIoRingSpec.cfg.numFds := ⟨1, by decide⟩

-- 1. `IOSQE_IO_LINK` (`0x04`) rejected at `iouring_guard_submit_chain`; `cpuGate` allowed while `owned`.
#guard (runDefault [ioCall 0 IOSQE_IO_LINK.toUInt64]).regs .rax == eperm
#guard (runDefault [ioCall 0 IOSQE_IO_LINK.toUInt64]).world.ring.buf b0 == .owned
#guard (runDefault [ioCall 3]).regs .rax == 0

-- 2. Stage with `IOSQE_IO_HARDLINK` (`0x08`), reject `cpuGate` while `sqQueued`,
--    reject failed `0F 05` returning `-EBUSY` (`-16`), then succeed with `ret = 3`.
private def staged := [ioCall 0 IOSQE_IO_HARDLINK.toUInt64]
private def failedEnter := staged ++ [ioCall 1 0 (UInt64.ofNat (2 ^ 64 - ERRNO_EBUSY))]
private def inFlight := failedEnter ++ [ioCall 1 0 3]

#guard (runDefault staged).regs .rax == 0 && (runDefault staged).world.ring.buf b0 == .sqQueued
#guard (runDefault (staged ++ [ioCall 3])).regs .rax == eperm
#guard (runDefault failedEnter).regs .rax == eperm && (runDefault failedEnter).world.ring.buf b0 == .sqQueued
#guard (runDefault inFlight).regs .rax == 3 &&
       (runDefault inFlight).regs .rcx == 0xaaaa &&
       (runDefault inFlight).regs .r11 == 0xbbbb &&
       (runDefault inFlight).world.ring.buf b0 == .inFlight &&
       ((runDefault inFlight).issued.any fun ev =>
         ev.nr == SYS_IO_URING_ENTER.toUInt64 && ev.args.rdi == 7 && ev.args.rsi == 3)

-- 3. While `inFlight`: `cpuGate` rejects (`-1`), premature `reclaim` rejects (`-1`),
--    and double-submit rejects (`-1`).
#guard (runDefault (inFlight ++ [ioCall 3])).regs .rax == eperm
#guard (runDefault (inFlight ++ [ioCall 2])).regs .rax == eperm
#guard (runDefault (inFlight ++ [ioCall 0 IOSQE_IO_HARDLINK.toUInt64])).regs .rax == eperm

-- 4. 40-byte short read into 4096-byte buffer:
--    Still rejects `cpuGate` before `reclaim`, then `reclaim` cleanly closes direct fd
--    (because `IOSQE_IO_HARDLINK` kept `CLOSE_DIRECT` alive!) and `release` returns `owned`.
private def afterShortRead := inFlight ++ [.kernelCompleteChain 0 .ok (.shortRead 40)]
#guard (runDefault afterShortRead).world.ring.buf b0 == .completed &&
       (runDefault afterShortRead).world.ring.fd f0 == .closing &&
       (runDefault (afterShortRead ++ [ioCall 3])).regs .rax == eperm

private def afterShortReclaim := afterShortRead ++ [ioCall 2, ioCall 3, ioCall 4]
#guard (runDefault afterShortReclaim).regs .rax == 0 &&
       (runDefault afterShortReclaim).world.ring.buf b0 == .owned &&
       (runDefault afterShortReclaim).world.ring.fd f0 == .closed &&
       (runDefault afterShortReclaim).world.ring.cq.isEmpty

-- 5. Peer reset (`-ECONNRESET` = `-104`) on `readFixed` closes direct fd cleanly with zero leak.
private def afterReset := inFlight ++ [.kernelCompleteChain 0 .ok (.err ERRNO_ECONNRESET), ioCall 2, ioCall 4]
#guard (runDefault afterReset).world.ring.buf b0 == .owned &&
       (runDefault afterReset).world.ring.fd f0 == .closed

-- 6. `-ENOENT` (`-2`) on `openDirect` cancels chain cleanly with zero leaked slots.
private def afterEnoent := inFlight ++ [.kernelCompleteChain 0 (.err ERRNO_ENOENT) .ok, ioCall 2, ioCall 4]
#guard (runDefault afterEnoent).world.ring.buf b0 == .owned &&
       (runDefault afterEnoent).world.ring.fd f0 == .closed

-- 7. Concurrent dual-slot in-flight chains with out-of-order completion:
--    Slot 0 and slot 1 are BOTH `inFlight` simultaneously; slot 1 completes FIRST with a
--    short read (`17` B), slot 0 reclaim is rejected while slot 1 is at CQ head, slot 1
--    reclaims cleanly, then slot 0 completes with `-ECONNRESET` and reclaims cleanly!
private def dualBothInFlight := [
  ioCall 0 IOSQE_IO_HARDLINK.toUInt64, ioCall 1 0 3,
  ioCall 5 IOSQE_IO_HARDLINK.toUInt64, ioCall 6 0 3
]
#guard (runDual dualBothInFlight).world.ring.buf db0 == .inFlight &&
       (runDual dualBothInFlight).world.ring.buf db1 == .inFlight &&
       (runDual (dualBothInFlight ++ [ioCall 3])).regs .rax == eperm &&
       (runDual (dualBothInFlight ++ [ioCall 8])).regs .rax == eperm

private def dualOutOfOrder := dualBothInFlight ++ [
  .kernelCompleteChain 1 .ok (.shortRead 17),
  ioCall 2, -- rejected: slot 1 is at CQ head, not slot 0!
  ioCall 7, -- reclaims slot 1 cleanly
  ioCall 9, -- releases slot 1 back to owned
  .kernelCompleteChain 0 .ok (.err ERRNO_ECONNRESET),
  ioCall 2, -- reclaims slot 0 cleanly
  ioCall 4  -- releases slot 0 back to owned
]
#guard (runDual dualOutOfOrder).world.ring.buf db0 == .owned &&
       (runDual dualOutOfOrder).world.ring.buf db1 == .owned &&
       (runDual dualOutOfOrder).world.ring.fd df0 == .closed &&
       (runDual dualOutOfOrder).world.ring.fd df1 == .closed &&
       (runDual dualOutOfOrder).world.enterHistory.length == 2

-- 8. Abstract `Core.IoRingGuard` multi-call trace with standalone `recv` + `-ECONNRESET` + `softLink` rejection.
private def absTrace : List (GuardCall defaultIoRingSpec.cfg) := [
  .submitChain b0 f0 4096 .softLink, -- statically rejected at guard boundary!
  .openFd f0,
  .submitSingleIo .recv f0 b0 4096,
  .cpuAccess b0,                     -- rejected while `sqQueued`
  .enter 7 1 1 1 1,
  .cpuAccess b0,                     -- rejected while `inFlight`
  .kernelDmaComplete 0 (.err ERRNO_ECONNRESET),
  .cpuAccess b0,                     -- rejected while `completed` (unreclaimed)
  .reclaimCqe (some b0) (some f0) (-Int.ofNat ERRNO_ECONNRESET),
  .cpuAccess b0,                     -- allowed once `reclaimed`!
  .release b0,
  .submitClose f0,
  .enter 7 1 1 1 1,
  .kernelDmaComplete 0 .ok,
  .reclaimCqe none (some f0) 0
]
#guard
  let s := runIoRingGuard defaultIoRingSpec.cfg absTrace
  s.ring.buf b0 == .owned &&
  s.ring.fd f0 == .closed &&
  s.enterHistory.length == 2 &&
  s.cpuHistory.length == 1 &&
  s.ring.sq.isEmpty && s.ring.inFlight.isEmpty && s.ring.cq.isEmpty

end IoRingGuardExecution
