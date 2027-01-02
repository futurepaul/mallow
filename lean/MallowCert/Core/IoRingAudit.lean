import Lean
import MallowCert.Core.IoRing

open MallowCert.Core.IoRing

-- Audit every theorem in `MallowCert.Core.IoRing` (including generated and private
-- declarations): 0 sorry, 0 unexpected axioms, strictly standard Lean axioms.
open Lean in
run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut stated := 0
  let mut used : List Name := []
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `MallowCert.Core.IoRing do continue
    if ci matches .axiomInfo _ then throwError "Unexpected IoRing axiom {name}"
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete IoRing declaration {name}"
    if ci.isTheorem then
      total := total + 1
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
        unless used.contains ax do used := ax :: used
      if (← Elab.Command.liftCoreM (findDeclarationRanges? name)).isSome then stated := stated + 1
  if total == 0 then throwError "IoRing missing from audit"
  logInfo m!"Audited {total} IoRing theorems, 0 native bv_decide checks, 0 forbidden axioms, 0 unexpected axioms, 0 sorry ({stated} stated in source, the rest generated). Axioms used: {used}"

#print axioms sqeLayout_packed
#print axioms cqeLayout_packed
#print axioms ring_index_in_bounds
#print axioms ring_batch_in_bounds
#print axioms wf_init
#print axioms wf_step
#print axioms wf_trace
#print axioms no_cpu_access_while_kernel_owned
#print axioms buffer_conservation
#print axioms fd_conservation
#print axioms no_double_submit
#print axioms no_double_reclaim
#print axioms no_fd_slot_reuse_before_close
#print axioms reclaim_never_needs_sq_space
#print axioms hardlink_closes_on_short_read
#print axioms softlink_short_read_cancels_close
#print axioms open_enoent_cancels_chain_cleanly

-- Concrete `#guard` witnesses.
-- 1. ABI layout & flag sanity.
#guard layoutPacked SQE_SIZE sqeFields
#guard layoutPacked CQE_SIZE cqeFields
#guard SQE_SIZE == 64 && CQE_SIZE == 16 && PARAMS_SIZE == 120
#guard IOSQE_FIXED_FILE == 0x01 && IOSQE_IO_LINK == 0x04 && IOSQE_IO_HARDLINK == 0x08 && IOSQE_CQE_SKIP_SUCCESS == 0x40
#guard encodeDirectFileIndex 0 == 1 && encodeDirectFileIndex 31 == 32

-- 2. Concrete 40-byte short read of a 4096-byte buffer:
--    `IOSQE_IO_HARDLINK` closes direct fd 0 (`[0, 40, 0]`, `fd 0 = .closed`).
--    `IOSQE_IO_LINK` cancels close (`[0, 40, -125]`, `fd 0 = .open`, leaked!).
private def init4 : RingState 4 4 8 8 := initState 4 4 8 8
private def f0 : Fin 4 := ⟨0, by decide⟩
private def b0 : Fin 4 := ⟨0, by decide⟩

#guard match runTrace init4 (shortReadUntilCqes f0 b0 4096 40 .hardLink) with
  | some s => s.cq.map (·.res) == [0, 40, 0] && s.fd f0 == .closing && s.buf b0 == .completed
  | none => false

#guard match runTrace init4 (shortReadFullTrace f0 b0 4096 40 .hardLink) with
  | some s => s.fd f0 == .closed && s.buf b0 == .owned && s.sq.isEmpty && s.cq.isEmpty
  | none => false

#guard match runTrace init4 (shortReadUntilCqes f0 b0 4096 40 .softLink) with
  | some s => s.cq.map (·.res) == [0, 40, -125] && s.fd f0 == .open && s.buf b0 == .completed
  | none => false

#guard match runTrace init4 (shortReadFullTrace f0 b0 4096 40 .softLink) with
  | some s => s.fd f0 == .open && s.fd f0 != .closed && s.buf b0 == .owned
  | none => false

-- 3. `-ENOENT` on `OPENAT_DIRECT` cancels `READ_FIXED` and `CLOSE_DIRECT`, leaking zero slots.
#guard match runTrace init4 (openEnoentFullTrace f0 b0 4096) with
  | some s => s.fd f0 == .closed && s.buf b0 == .owned && s.sq.isEmpty && s.cq.isEmpty
  | none => false

-- 4. Peer reset (`-ECONNRESET` = -104) on `submitRecv` + CPU access rejected while in flight.
#guard match runTrace init4 [.openFd f0, .submitSingleIo .recv f0 b0 4096, .kernelPickupSq] with
  | some s =>
    s.buf b0 == .inFlight &&
    (step s (.cpuAccessBuf b0)).isNone &&
    match runTrace s [.kernelComplete 0 (.err ERRNO_ECONNRESET), .cpuReclaimCqe, .cpuAccessBuf b0, .cpuFinishReclaimed b0] with
    | some s' => s'.buf b0 == .owned && s'.lastCpuBuf == some b0
    | none => false
  | none => false

-- 5. 32-bit wrapping ring pointers at `0xffffffff -> 0x00000000`.
#guard
  let head : UInt32 := 0xfffffffd
  let tail : UInt32 := 0xffffffff
  let mask : UInt32 := 3
  (tail - head).toNat == 2 && (tail &&& mask).toNat < 4 && ((tail + 1) - head).toNat == 3

-- 6. Deadlock-free CQ drain when SQ is 100% full (`sqCap = 3`).
#guard
  let s0 : RingState 4 4 3 8 := initState 4 4 3 8
  let f1 : Fin 4 := ⟨1, by decide⟩
  let b1 : Fin 4 := ⟨1, by decide⟩
  match runTrace s0 [
      .openFd f0,
      .submitSingleIo .read f0 b0 64,
      .kernelPickupSq,
      .kernelComplete 0 .ok,
      .submitOpenReadCloseChain f1 b1 4096 .hardLink] with
  | some sFull =>
    sFull.sq.length == 3 && !sFull.cq.isEmpty && (step sFull .cpuReclaimCqe).isSome
  | none => false
