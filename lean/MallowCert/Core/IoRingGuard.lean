import MallowCert.Core.Guard
import MallowCert.Core.IoRing

/-! Multi-call `io_uring` buffer-slot and direct-descriptor guard.

    Connects `Core.IoRing`'s single-owner buffer lifecycle
    (`owned -> sqQueued -> inFlight -> completed -> reclaimed -> owned`) and
    direct-descriptor lifecycle (`closed -> opening -> open -> closing -> closed`)
    to `Core.Guard`'s multi-call trace induction (`Trace.guard_trace_safe`) and
    disjoint pool geometry (mirroring `Core.GpuLaunchGuard`).

    The loader owns a fixed pool of `N` non-aliasing buffer slots, `M` direct-fd
    slots, the trusted `io_uring` ring descriptor, and isolated private state
    words. Asynchronous kernel DMA completions (`ok`, short reads, `-ENOENT`,
    `-ECONNRESET`, ...) never mutate private guard tags; userspace must reclaim
    the corresponding CQE before CPU access or buffer/fd reuse is permitted. -/
namespace MallowCert.Core.IoRingGuard

open MallowCert.Core.IoRing
open MallowCert.Core.Guard (Trace.guard_trace_safe negative)

/-! ## 1. Fixed Guarded Pool Configuration -/

structure BufSlot where
  base : Nat
  length : Nat
  deriving DecidableEq, Inhabited, Repr

def BufSlot.apart (a b : BufSlot) : Prop :=
  a.base + a.length ≤ b.base ∨ b.base + b.length ≤ a.base

instance (a b : BufSlot) : Decidable (a.apart b) := by
  unfold BufSlot.apart; infer_instance

structure IoRingGuardConfig where
  poolStart : Nat
  poolEnd : Nat
  bufSlots : List BufSlot
  numFds : Nat
  ringFd : UInt64
  sqCap : Nat
  cqCap : Nat
  deriving DecidableEq, Repr

def IoRingGuardConfig.numBufs (cfg : IoRingGuardConfig) : Nat := cfg.bufSlots.length

def IoRingGuardConfig.slot (cfg : IoRingGuardConfig) (i : Nat) : BufSlot :=
  cfg.bufSlots[i]?.getD default

def PoolOK (cfg : IoRingGuardConfig) : Prop :=
  cfg.poolEnd < 2 ^ 64 ∧
  cfg.ringFd.toNat ≤ 0x7fffffff ∧
  3 ≤ cfg.sqCap ∧ cfg.sqCap < UInt32.size ∧
  3 ≤ cfg.cqCap ∧ cfg.cqCap < UInt32.size ∧
  ∀ i ∈ List.range cfg.bufSlots.length,
    cfg.poolStart ≤ (cfg.slot i).base ∧
    0 < (cfg.slot i).length ∧
    (cfg.slot i).base + (cfg.slot i).length ≤ cfg.poolEnd ∧
    ∀ j ∈ List.range cfg.bufSlots.length, i ≠ j → (cfg.slot i).apart (cfg.slot j)

instance (cfg : IoRingGuardConfig) : Decidable (PoolOK cfg) := by
  unfold PoolOK; infer_instance

def checkConfig (cfg : IoRingGuardConfig) : Bool := decide (PoolOK cfg)

theorem pool_slots_disjoint {cfg : IoRingGuardConfig} (ok : checkConfig cfg = true)
    {i j : Fin cfg.numBufs} (hne : i ≠ j) :
    (cfg.slot i.val).apart (cfg.slot j.val) := by
  have hp : PoolOK cfg := of_decide_eq_true ok
  have hi : i.val ∈ List.range cfg.bufSlots.length := List.mem_range.mpr i.isLt
  have hj : j.val ∈ List.range cfg.bufSlots.length := List.mem_range.mpr j.isLt
  exact (hp.2.2.2.2.2.2 i.val hi).2.2.2 j.val hj (fun h => hne (Fin.ext h))

/-! ## 2. Loader-Isolated Private State & Multi-Call Trace Events -/

structure PrivState (numBufs numFds : Nat) where
  ringFd : UInt64
  buf : Fin numBufs → BufState
  fd : Fin numFds → FdState
  linkTag : Fin numBufs → LinkKind

/-- Observable `SYS_IO_URING_ENTER (426)` event recorded by the guard. -/
structure EnterEvent where
  nr : UInt64
  ringFd : UInt64
  toSubmit : UInt32
  minComplete : UInt32
  flags : UInt32
  result : UInt64
  submittedBufs : List Nat
  deriving DecidableEq, Repr

/-- Observable CPU buffer-access grant recorded by the guard. -/
structure CpuAccessEvent where
  slot : Nat
  stateAtAccess : BufState
  deriving DecidableEq, Repr

structure GuardState (cfg : IoRingGuardConfig) where
  priv : PrivState cfg.numBufs cfg.numFds
  ring : RingState cfg.numBufs cfg.numFds cfg.sqCap cfg.cqCap
  enterHistory : List EnterEvent := []
  cpuHistory : List CpuAccessEvent := []

def initPriv (cfg : IoRingGuardConfig) : PrivState cfg.numBufs cfg.numFds where
  ringFd := cfg.ringFd
  buf := fun _ => .owned
  fd := fun _ => .closed
  linkTag := fun _ => .none

def initGuardState (cfg : IoRingGuardConfig) : GuardState cfg where
  priv := initPriv cfg
  ring := initState cfg.numBufs cfg.numFds cfg.sqCap cfg.cqCap
  enterHistory := []
  cpuHistory := []

/-! ## 3. Guarded Operations -/

/-- Stage a 3-SQE direct-file scan chain (`OPENAT_DIRECT -> READ_FIXED -> CLOSE_DIRECT`).
    Checks `buf[slot] == owned`, `fd[fdSlot] == closed`, AND `linkKind == hardLink`,
    statically rejecting `softLink` (`IOSQE_IO_LINK`) and `none` at the guard boundary. -/
def guardSubmitChain (cfg : IoRingGuardConfig) (s : GuardState cfg)
    (slot : Fin cfg.numBufs) (fdSlot : Fin cfg.numFds) (reqLen : Nat) (linkKind : LinkKind) :
    Option (GuardState cfg) :=
  if s.priv.buf slot = .owned ∧ s.priv.fd fdSlot = .closed ∧ linkKind = .hardLink then
    match submitOpenReadCloseChain s.ring fdSlot slot reqLen .hardLink with
    | none => none
    | some ring' =>
      some { s with
        priv := { s.priv with
          buf := updFun s.priv.buf slot .sqQueued
          fd := updFun s.priv.fd fdSlot .opening
          linkTag := updFun s.priv.linkTag slot .hardLink }
        ring := ring' }
  else none

/-- Open a persistent direct-fd slot for standalone single-SQE I/O (`read`/`recv`/`send`). -/
def guardOpenFd (cfg : IoRingGuardConfig) (s : GuardState cfg)
    (fdSlot : Fin cfg.numFds) : Option (GuardState cfg) :=
  if s.priv.fd fdSlot = .closed then
    match openFd s.ring fdSlot with
    | none => none
    | some ring' =>
      some { s with
        priv := { s.priv with fd := updFun s.priv.fd fdSlot .open }
        ring := ring' }
  else none

/-- Stage a standalone single-SQE I/O operation (`read`, `recv`, or `send`) on an open fd. -/
def guardSubmitSingleIo (cfg : IoRingGuardConfig) (s : GuardState cfg)
    (op : SingleIoOp) (fdSlot : Fin cfg.numFds) (slot : Fin cfg.numBufs) (reqLen : Nat) :
    Option (GuardState cfg) :=
  if s.priv.buf slot = .owned ∧ s.priv.fd fdSlot = .open then
    match submitSingleIo s.ring op fdSlot slot reqLen with
    | none => none
    | some ring' =>
      some { s with
        priv := { s.priv with
          buf := updFun s.priv.buf slot .sqQueued
          linkTag := updFun s.priv.linkTag slot .none }
        ring := ring' }
  else none

/-- Stage a standalone `CLOSE_DIRECT` SQE on an open fd slot. -/
def guardSubmitClose (cfg : IoRingGuardConfig) (s : GuardState cfg)
    (fdSlot : Fin cfg.numFds) : Option (GuardState cfg) :=
  if s.priv.fd fdSlot = .open then
    match submitClose s.ring fdSlot with
    | none => none
    | some ring' =>
      some { s with
        priv := { s.priv with fd := updFun s.priv.fd fdSlot .closing }
        ring := ring' }
  else none

/-- Pick up `k` queued SQEs from the SQ into kernel `inFlight`, transitioning every
    referenced buffer slot from `sqQueued` to `inFlight` in both private and ring state. -/
def pickupMany {numBufs numFds sqCap cqCap : Nat} :
    Nat → PrivState numBufs numFds → RingState numBufs numFds sqCap cqCap →
    Option (PrivState numBufs numFds × RingState numBufs numFds sqCap cqCap × List Nat)
  | 0, priv, ring => some (priv, ring, [])
  | k + 1, priv, ring =>
    match ring.sq with
    | [] => none
    | e :: _ =>
      match kernelPickupSq ring with
      | none => none
      | some ring' =>
        let (priv', bs) := match e.buf with
          | some b => ({ priv with buf := updFun priv.buf b .inFlight }, [b.val])
          | none => (priv, [])
        match pickupMany k priv' ring' with
        | none => none
        | some (priv'', ring'', rest) => some (priv'', ring'', bs ++ rest)

/-- Execute `0F 05` `SYS_IO_URING_ENTER (426)`.
    Requires the loader's valid `ringFd`, `0 < toSubmit ≤ sq.length`, and a non-negative
    kernel return `0 < kernelRet ≤ toSubmit`; on negative or impossible returns, neither
    private state nor ring state changes. -/
def guardEnter (cfg : IoRingGuardConfig) (s : GuardState cfg)
    (ringFd : UInt64) (toSubmit minComplete flags : UInt32) (kernelRet : UInt64) :
    Option (GuardState cfg) :=
  if ringFd = s.priv.ringFd ∧
     0 < toSubmit.toNat ∧
     toSubmit.toNat ≤ s.ring.sq.length ∧
     !negative kernelRet ∧
     0 < kernelRet.toNat ∧
     kernelRet.toNat ≤ toSubmit.toNat then
    match pickupMany kernelRet.toNat s.priv s.ring with
    | none => none
    | some (priv', ring', bufs) =>
      let ev : EnterEvent :=
        ⟨SYS_IO_URING_ENTER.toUInt64, ringFd, toSubmit, minComplete, flags, kernelRet, bufs⟩
      some { s with
        priv := priv'
        ring := ring'
        enterHistory := ev :: s.enterHistory }
  else none

/-- Asynchronous kernel DMA completion of an in-flight SQE (`ok`, `shortRead`, or `-errno`).
    Never modifies userspace private guard tags; userspace continues treating the buffer as
    `inFlight` until `guardReclaimCqe` drains the CQE. -/
def kernelDmaComplete (cfg : IoRingGuardConfig) (s : GuardState cfg)
    (idx : Nat) (outcome : KernelOutcome) : Option (GuardState cfg) :=
  match kernelComplete s.ring idx outcome with
  | none => none
  | some ring' => some { s with ring := ring' }

/-- Reclaim the head CQE from the CQ ring. Transitions any referenced buffer slot
    `inFlight/completed -> reclaimed` and transitions a finished `CLOSE_DIRECT` slot
    `closing -> closed`. -/
def guardReclaimHeadCqe (cfg : IoRingGuardConfig) (s : GuardState cfg) :
    Option (GuardState cfg) :=
  match s.ring.cq with
  | [] => none
  | cqe :: rest =>
    match cpuReclaimCqe s.ring with
    | none => none
    | some ring' =>
      let buf' := match cqe.buf with
        | some b => updFun s.priv.buf b .reclaimed
        | none => s.priv.buf
      let fd' := match cqe.op, cqe.fd with
        | .closeDirect, some f =>
          if s.ring.fd f = .closing ∧
             countFdSq s.ring.sq f = 0 ∧
             countFdSq s.ring.inFlight f = 0 ∧
             countFdCq rest f = 0 then
            updFun s.priv.fd f .closed
          else s.priv.fd
        | _, _ => s.priv.fd
      some { s with
        priv := { s.priv with buf := buf', fd := fd' }
        ring := ring' }

/-- Targeted CQE reclaim matching the head CQE's `(slot, fdSlot, res)` tuple. -/
def guardReclaimCqe (cfg : IoRingGuardConfig) (s : GuardState cfg)
    (slot : Option (Fin cfg.numBufs)) (fdSlot : Option (Fin cfg.numFds)) (res : Int) :
    Option (GuardState cfg) :=
  match s.ring.cq with
  | [] => none
  | cqe :: _ =>
    if cqe.buf = slot ∧ cqe.fd = fdSlot ∧ cqe.res = res then
      guardReclaimHeadCqe cfg s
    else none

/-- Guarded CPU buffer access: permitted ONLY when `priv.buf slot ∈ {owned, reclaimed}`. -/
def guardCpuAccess (cfg : IoRingGuardConfig) (s : GuardState cfg)
    (slot : Fin cfg.numBufs) : Option (GuardState cfg) :=
  if s.priv.buf slot = .owned ∨ s.priv.buf slot = .reclaimed then
    match cpuAccessBuf s.ring slot with
    | none => none
    | some ring' =>
      some { s with
        ring := ring'
        cpuHistory := ⟨slot.val, s.priv.buf slot⟩ :: s.cpuHistory }
  else none

/-- Release a reclaimed buffer slot back to `owned` for future submission. -/
def guardRelease (cfg : IoRingGuardConfig) (s : GuardState cfg)
    (slot : Fin cfg.numBufs) : Option (GuardState cfg) :=
  if s.priv.buf slot = .reclaimed then
    match cpuFinishReclaimed s.ring slot with
    | none => none
    | some ring' =>
      some { s with
        priv := { s.priv with
          buf := updFun s.priv.buf slot .owned
          linkTag := updFun s.priv.linkTag slot .none }
        ring := ring' }
  else none

/-! ## 4. Multi-Call Trace Semantics -/

inductive GuardCall (cfg : IoRingGuardConfig) where
  | submitChain (slot : Fin cfg.numBufs) (fdSlot : Fin cfg.numFds) (reqLen : Nat) (linkKind : LinkKind)
  | openFd (fdSlot : Fin cfg.numFds)
  | submitSingleIo (op : SingleIoOp) (fdSlot : Fin cfg.numFds) (slot : Fin cfg.numBufs) (reqLen : Nat)
  | submitClose (fdSlot : Fin cfg.numFds)
  | enter (ringFd : UInt64) (toSubmit minComplete flags : UInt32) (kernelRet : UInt64)
  | kernelDmaComplete (idx : Nat) (outcome : KernelOutcome)
  | reclaimCqe (slot : Option (Fin cfg.numBufs)) (fdSlot : Option (Fin cfg.numFds)) (res : Int)
  | reclaimHeadCqe
  | cpuAccess (slot : Fin cfg.numBufs)
  | release (slot : Fin cfg.numBufs)
  deriving DecidableEq, Repr

def tryStep (cfg : IoRingGuardConfig) (s : GuardState cfg) :
    GuardCall cfg → Option (GuardState cfg)
  | .submitChain slot fdSlot reqLen lk => guardSubmitChain cfg s slot fdSlot reqLen lk
  | .openFd fdSlot => guardOpenFd cfg s fdSlot
  | .submitSingleIo op fdSlot slot reqLen => guardSubmitSingleIo cfg s op fdSlot slot reqLen
  | .submitClose fdSlot => guardSubmitClose cfg s fdSlot
  | .enter ringFd toSubmit minComplete flags ret =>
      guardEnter cfg s ringFd toSubmit minComplete flags ret
  | .kernelDmaComplete idx outcome => kernelDmaComplete cfg s idx outcome
  | .reclaimCqe slot fdSlot res => guardReclaimCqe cfg s slot fdSlot res
  | .reclaimHeadCqe => guardReclaimHeadCqe cfg s
  | .cpuAccess slot => guardCpuAccess cfg s slot
  | .release slot => guardRelease cfg s slot

/-- Total step function: rejected or out-of-order calls leave state unchanged. -/
def guardStep (cfg : IoRingGuardConfig) (s : GuardState cfg) (c : GuardCall cfg) :
    GuardState cfg :=
  (tryStep cfg s c).getD s

def runIoRingGuard (cfg : IoRingGuardConfig) (trace : List (GuardCall cfg)) : GuardState cfg :=
  trace.foldl (guardStep cfg) (initGuardState cfg)

/-! ## 5. Inductive Coupling Invariant & Monotonic Progress -/

/-- Exact relation between userspace private buffer tags and kernel ring buffer state.
    Crucially, `priv = inFlight` covers both kernel `inFlight` and `completed` (unreclaimed),
    preventing CPU access or resubmission until the CQE is drained. -/
def BufMatches (priv ring : BufState) : Prop :=
  match priv with
  | .owned     => ring = .owned
  | .sqQueued  => ring = .sqQueued
  | .inFlight  => ring = .inFlight ∨ ring = .completed
  | .completed => False
  | .reclaimed => ring = .reclaimed

/-- Exact relation between userspace private direct-fd tags and kernel ring fd state.
    While a 3-SQE chain owns a slot (`priv = opening`), the kernel moves `ring.fd`
    through `opening -> open -> closing` and never returns it to `closed` until CQE reclaim. -/
def FdMatches (priv ring : FdState) : Prop :=
  match priv with
  | .closed  => ring = .closed
  | .opening => ring = .opening ∨ ring = .open ∨ ring = .closing
  | .open    => ring = .open
  | .closing => ring = .closing

structure GuardInv (cfg : IoRingGuardConfig) (s : GuardState cfg) : Prop where
  pool_ok : PoolOK cfg
  ring_wf : Wf s.ring
  ring_fd_eq : s.priv.ringFd = cfg.ringFd
  buf_match : ∀ b, BufMatches (s.priv.buf b) (s.ring.buf b)
  fd_match : ∀ f, FdMatches (s.priv.fd f) (s.ring.fd f)
  open_sqe_fd : ∀ e ∈ s.ring.sq ++ s.ring.inFlight,
    e.op = .openDirect → ∀ f, e.fd = some f → s.priv.fd f = .opening
  close_sqe_fd : ∀ e ∈ s.ring.sq ++ s.ring.inFlight,
    e.op = .closeDirect → ∀ f, e.fd = some f → s.priv.fd f = .opening ∨ s.priv.fd f = .closing
  hardlink_only : ∀ e ∈ s.ring.sq ++ s.ring.inFlight,
    e.op = .readFixed → e.link = .hardLink
  enter_history_valid : ∀ ev ∈ s.enterHistory,
    ev.nr = SYS_IO_URING_ENTER.toUInt64 ∧
    ev.ringFd = cfg.ringFd ∧
    0 < ev.result.toNat ∧
    ev.result.toNat ≤ ev.toSubmit.toNat
  cpu_history_safe : ∀ ev ∈ s.cpuHistory,
    ev.stateAtAccess = .owned ∨ ev.stateAtAccess = .reclaimed

def GuardProgress {cfg : IoRingGuardConfig} (a b : GuardState cfg) : Prop :=
  a.enterHistory <:+ b.enterHistory ∧
  a.cpuHistory <:+ b.cpuHistory ∧
  a.ring.nextChainId ≤ b.ring.nextChainId

theorem GuardProgress.refl {cfg : IoRingGuardConfig} (s : GuardState cfg) :
    GuardProgress s s :=
  ⟨List.suffix_refl _, List.suffix_refl _, Nat.le_refl _⟩

theorem GuardProgress.trans {cfg : IoRingGuardConfig} {a b c : GuardState cfg}
    (h1 : GuardProgress a b) (h2 : GuardProgress b c) : GuardProgress a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, Nat.le_trans h1.2.2 h2.2.2⟩

theorem bufMatches_ring_owned {p r : BufState} (h : BufMatches p r) (hr : r = .owned) :
    p = .owned := by
  cases p <;> simp [BufMatches, hr] at h ⊢

theorem bufMatches_ring_inFlight {p r : BufState} (h : BufMatches p r) (hr : r = .inFlight) :
    p = .inFlight := by
  cases p <;> simp [BufMatches, hr] at h ⊢

theorem bufMatches_ring_sqQueued {p r : BufState} (h : BufMatches p r) (hr : r = .sqQueued) :
    p = .sqQueued := by
  cases p <;> simp [BufMatches, hr] at h ⊢

theorem bufMatches_ring_completed {p r : BufState} (h : BufMatches p r) (hr : r = .completed) :
    p = .inFlight := by
  cases p <;> simp [BufMatches, hr] at h ⊢

theorem bufMatches_ring_reclaimed {p r : BufState} (h : BufMatches p r) (hr : r = .reclaimed) :
    p = .reclaimed := by
  cases p <;> simp [BufMatches, hr] at h ⊢

theorem fdMatches_ring_closed {p r : FdState} (h : FdMatches p r) (hr : r = .closed) :
    p = .closed := by
  cases p <;> simp [FdMatches, hr] at h ⊢

theorem init_guard_inv {cfg : IoRingGuardConfig} (ok : checkConfig cfg = true) :
    GuardInv cfg (initGuardState cfg) := by
  have hp : PoolOK cfg := of_decide_eq_true ok
  refine ⟨hp, wf_init hp.2.2.2.1 hp.2.2.2.2.2.1, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b; rfl
  · intro f; rfl
  · intro e he; simp [initGuardState, initState] at he
  · intro e he; simp [initGuardState, initState] at he
  · intro e he; simp [initGuardState, initState] at he
  · intro ev hev; simp [initGuardState] at hev
  · intro ev hev; simp [initGuardState] at hev

private theorem countFdSq_zero_not_mem {numBufs numFds : Nat}
    {xs : List (SqEntry numBufs numFds)} {f : Fin numFds}
    (h0 : countFdSq xs f = 0) {e : SqEntry numBufs numFds} (he : e ∈ xs) :
    e.fd ≠ some f := by
  intro hfd
  have hpos : 0 < countFdSq xs f := by
    unfold countFdSq
    exact List.countP_pos_iff.mpr ⟨e, he, by simp [hfd]⟩
  omega

private theorem pickupMany_preserves {cfg : IoRingGuardConfig}
    (k : Nat) (priv : PrivState cfg.numBufs cfg.numFds)
    (ring : RingState cfg.numBufs cfg.numFds cfg.sqCap cfg.cqCap)
    (hw : Wf ring)
    (hfd_eq : priv.ringFd = cfg.ringFd)
    (hbuf : ∀ b, BufMatches (priv.buf b) (ring.buf b))
    (hfd : ∀ f, FdMatches (priv.fd f) (ring.fd f))
    (hopen : ∀ e ∈ ring.sq ++ ring.inFlight, e.op = .openDirect → ∀ f, e.fd = some f → priv.fd f = .opening)
    (hclose : ∀ e ∈ ring.sq ++ ring.inFlight, e.op = .closeDirect → ∀ f, e.fd = some f → priv.fd f = .opening ∨ priv.fd f = .closing)
    (hlink : ∀ e ∈ ring.sq ++ ring.inFlight, e.op = .readFixed → e.link = .hardLink)
    {priv' ring' bufs}
    (hrun : pickupMany k priv ring = some (priv', ring', bufs)) :
    Wf ring' ∧
    priv'.ringFd = cfg.ringFd ∧
    ring'.nextChainId = ring.nextChainId ∧
    (∀ b, BufMatches (priv'.buf b) (ring'.buf b)) ∧
    (∀ f, FdMatches (priv'.fd f) (ring'.fd f)) ∧
    (∀ e ∈ ring'.sq ++ ring'.inFlight, e.op = .openDirect → ∀ f, e.fd = some f → priv'.fd f = .opening) ∧
    (∀ e ∈ ring'.sq ++ ring'.inFlight, e.op = .closeDirect → ∀ f, e.fd = some f → priv'.fd f = .opening ∨ priv'.fd f = .closing) ∧
    (∀ e ∈ ring'.sq ++ ring'.inFlight, e.op = .readFixed → e.link = .hardLink) := by
  induction k generalizing priv ring bufs with
  | zero =>
    simp only [pickupMany, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl⟩
    exact ⟨hw, hfd_eq, rfl, hbuf, hfd, hopen, hclose, hlink⟩
  | succ k ih =>
    simp only [pickupMany] at hrun
    cases hsq : ring.sq with
    | nil => simp [hsq] at hrun
    | cons e rest =>
      simp only [hsq] at hrun
      cases hp : kernelPickupSq ring with
      | none => simp [hp] at hrun
      | some ring1 =>
        simp only [hp] at hrun
        have hw1 : Wf ring1 := wf_step hw (a := .kernelPickupSq) hp
        simp only [kernelPickupSq, hsq, Option.some.injEq] at hp
        subst ring1
        let priv1 : PrivState cfg.numBufs cfg.numFds :=
          match e.buf with
          | some b => { priv with buf := updFun priv.buf b .inFlight }
          | none => priv
        have hpriv1_rfd : priv1.ringFd = cfg.ringFd := by
          cases heb : e.buf <;> simp [priv1, heb, hfd_eq]
        have hpriv1_fd : priv1.fd = priv.fd := by
          cases heb : e.buf <;> simp [priv1, heb]
        have hmem_sub : ∀ x ∈ rest ++ (ring.inFlight ++ [e]), x ∈ ring.sq ++ ring.inFlight := by
          intro x hx
          rw [hsq]
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
          rcases hx with hx | hx | rfl
          · exact Or.inl (Or.inr hx)
          · exact Or.inr hx
          · exact Or.inl (Or.inl rfl)
        have hbuf1 : ∀ b, BufMatches (priv1.buf b)
            ((match e.buf with | some b => updFun ring.buf b .inFlight | none => ring.buf) b) := by
          intro b
          cases heb : e.buf with
          | none => simpa [priv1, heb] using hbuf b
          | some b0 =>
            simp only [priv1, heb]
            by_cases hbe : b = b0
            · subst hbe; simp [BufMatches]
            · simpa [updFun_other _ _ hbe] using hbuf b
        have hfd1 : ∀ f, FdMatches (priv1.fd f) (ring.fd f) := by
          intro f
          rw [hpriv1_fd]
          exact hfd f
        have hopen1 : ∀ x ∈ rest ++ (ring.inFlight ++ [e]),
            x.op = .openDirect → ∀ f, x.fd = some f → priv1.fd f = .opening := by
          intro x hx hop f hfx
          rw [hpriv1_fd]
          exact hopen x (hmem_sub x hx) hop f hfx
        have hclose1 : ∀ x ∈ rest ++ (ring.inFlight ++ [e]),
            x.op = .closeDirect → ∀ f, x.fd = some f → priv1.fd f = .opening ∨ priv1.fd f = .closing := by
          intro x hx hop f hfx
          rw [hpriv1_fd]
          exact hclose x (hmem_sub x hx) hop f hfx
        have hlink1 : ∀ x ∈ rest ++ (ring.inFlight ++ [e]), x.op = .readFixed → x.link = .hardLink := by
          intro x hx hop
          exact hlink x (hmem_sub x hx) hop
        cases heb : e.buf with
        | none =>
          simp only [heb] at hrun hw1 hbuf1
          split at hrun
          · contradiction
          · rename_i priv2 ring2 rest2 hrec
            injection hrun with hrun
            rcases Prod.mk.inj hrun with ⟨hp2, hrun2⟩
            rcases Prod.mk.inj hrun2 with ⟨hr2, _⟩
            subst hp2 hr2
            have hres := ih priv _ hw1 hfd_eq
              (by simpa [priv1, heb] using hbuf1) hfd (by simpa [priv1, heb] using hopen1)
              (by simpa [priv1, heb] using hclose1) hlink1 hrec
            exact hres
        | some b0 =>
          simp only [heb] at hrun hw1 hbuf1
          split at hrun
          · contradiction
          · rename_i priv2 ring2 rest2 hrec
            injection hrun with hrun
            rcases Prod.mk.inj hrun with ⟨hp2, hrun2⟩
            rcases Prod.mk.inj hrun2 with ⟨hr2, _⟩
            subst hp2 hr2
            have hres := ih { priv with buf := updFun priv.buf b0 .inFlight } _ hw1 hfd_eq
              (by simpa [priv1, heb] using hbuf1) hfd (by simpa [priv1, heb] using hopen1)
              (by simpa [priv1, heb] using hclose1) hlink1 hrec
            exact hres

theorem guard_tryStep_preserves {cfg : IoRingGuardConfig} {s s' : GuardState cfg}
    (hi : GuardInv cfg s) {c : GuardCall cfg} (hstep : tryStep cfg s c = some s') :
    GuardInv cfg s' ∧ GuardProgress s s' := by
  cases c with
  | submitChain slot fdSlot reqLen lk =>
    simp only [tryStep, guardSubmitChain] at hstep
    split at hstep
    · rename_i hcond
      rcases hcond with ⟨hb, hf, rfl⟩
      cases hsub : submitOpenReadCloseChain s.ring fdSlot slot reqLen .hardLink with
      | none => simp [hsub] at hstep
      | some ring' =>
        simp only [hsub, Option.some.injEq] at hstep
        subst s'
        have hw' : Wf ring' := wf_step hi.ring_wf (a := .submitOpenReadCloseChain fdSlot slot reqLen .hardLink) hsub
        simp only [submitOpenReadCloseChain] at hsub
        split at hsub
        · injection hsub with hring'; subst ring'
          refine ⟨⟨hi.pool_ok, hw', hi.ring_fd_eq, ?_, ?_, ?_, ?_, ?_, hi.enter_history_valid, hi.cpu_history_safe⟩,
            ⟨List.suffix_refl _, List.suffix_refl _, Nat.le_succ _⟩⟩
          · intro b'
            by_cases hbe : b' = slot
            · subst hbe; simp [BufMatches]
            · simpa [updFun_other _ _ hbe] using hi.buf_match b'
          · intro f'
            by_cases hfe : f' = fdSlot
            · subst hfe; simp [FdMatches]
            · simpa [updFun_other _ _ hfe] using hi.fd_match f'
          · intro e he hop f' hfx
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with (he | rfl | rfl | rfl) | he
            · have hne : f' ≠ fdSlot := by
                intro heq; subst heq
                have hfc := hi.ring_wf.fd_closed_clean f' (by simpa [FdMatches, hf] using hi.fd_match f')
                exact countFdSq_zero_not_mem hfc.1 he hfx
              dsimp only
              rw [updFun_other _ _ hne]
              exact hi.open_sqe_fd e (List.mem_append_left _ he) hop f' hfx
            · injection hfx with hfe; subst hfe; simp
            · simp at hop
            · simp at hop
            · have hne : f' ≠ fdSlot := by
                intro heq; subst heq
                have hfc := hi.ring_wf.fd_closed_clean f' (by simpa [FdMatches, hf] using hi.fd_match f')
                exact countFdSq_zero_not_mem hfc.2.1 he hfx
              dsimp only
              rw [updFun_other _ _ hne]
              exact hi.open_sqe_fd e (List.mem_append_right _ he) hop f' hfx
          · intro e he hop f' hfx
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with (he | rfl | rfl | rfl) | he
            · have hne : f' ≠ fdSlot := by
                intro heq; subst heq
                have hfc := hi.ring_wf.fd_closed_clean f' (by simpa [FdMatches, hf] using hi.fd_match f')
                exact countFdSq_zero_not_mem hfc.1 he hfx
              dsimp only
              rw [updFun_other _ _ hne]
              exact hi.close_sqe_fd e (List.mem_append_left _ he) hop f' hfx
            · simp at hop
            · simp at hop
            · injection hfx with hfe; subst hfe; left; simp
            · have hne : f' ≠ fdSlot := by
                intro heq; subst heq
                have hfc := hi.ring_wf.fd_closed_clean f' (by simpa [FdMatches, hf] using hi.fd_match f')
                exact countFdSq_zero_not_mem hfc.2.1 he hfx
              dsimp only
              rw [updFun_other _ _ hne]
              exact hi.close_sqe_fd e (List.mem_append_right _ he) hop f' hfx
          · intro e he hop
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with (he | rfl | rfl | rfl) | he
            · exact hi.hardlink_only e (List.mem_append_left _ he) hop
            · simp at hop
            · rfl
            · simp at hop
            · exact hi.hardlink_only e (List.mem_append_right _ he) hop
        · contradiction
    · contradiction
  | openFd fdSlot =>
    simp only [tryStep, guardOpenFd] at hstep
    split at hstep
    · rename_i hf
      cases hop : openFd s.ring fdSlot with
      | none => simp [hop] at hstep
      | some ring' =>
        simp only [hop, Option.some.injEq] at hstep
        subst s'
        have hw' : Wf ring' := wf_step hi.ring_wf (a := .openFd fdSlot) hop
        simp only [openFd] at hop
        split at hop
        · injection hop with hring'; subst ring'
          refine ⟨⟨hi.pool_ok, hw', hi.ring_fd_eq, hi.buf_match, ?_, ?_, ?_, hi.hardlink_only,
            hi.enter_history_valid, hi.cpu_history_safe⟩, GuardProgress.refl _⟩
          · intro f'
            by_cases hfe : f' = fdSlot
            · subst hfe; simp [FdMatches]
            · simpa [updFun_other _ _ hfe] using hi.fd_match f'
          · intro e he ho f' hfx
            have hne : f' ≠ fdSlot := by
              intro heq; subst heq
              have hfc := hi.ring_wf.fd_closed_clean f' (by simpa [FdMatches, hf] using hi.fd_match f')
              rcases List.mem_append.mp he with he | he
              · exact countFdSq_zero_not_mem hfc.1 he hfx
              · exact countFdSq_zero_not_mem hfc.2.1 he hfx
            dsimp only
            rw [updFun_other _ _ hne]
            exact hi.open_sqe_fd e he ho f' hfx
          · intro e he ho f' hfx
            have hne : f' ≠ fdSlot := by
              intro heq; subst heq
              have hfc := hi.ring_wf.fd_closed_clean f' (by simpa [FdMatches, hf] using hi.fd_match f')
              rcases List.mem_append.mp he with he | he
              · exact countFdSq_zero_not_mem hfc.1 he hfx
              · exact countFdSq_zero_not_mem hfc.2.1 he hfx
            dsimp only
            rw [updFun_other _ _ hne]
            exact hi.close_sqe_fd e he ho f' hfx
        · contradiction
    · contradiction
  | submitSingleIo op fdSlot slot reqLen =>
    simp only [tryStep, guardSubmitSingleIo] at hstep
    split at hstep
    · rename_i hcond
      rcases hcond with ⟨hb, hf⟩
      cases hsub : submitSingleIo s.ring op fdSlot slot reqLen with
      | none => simp [hsub] at hstep
      | some ring' =>
        simp only [hsub, Option.some.injEq] at hstep
        subst s'
        have hw' : Wf ring' := wf_step hi.ring_wf (a := .submitSingleIo op fdSlot slot reqLen) hsub
        simp only [submitSingleIo] at hsub
        split at hsub
        · injection hsub with hring'; subst ring'
          refine ⟨⟨hi.pool_ok, hw', hi.ring_fd_eq, ?_, hi.fd_match, ?_, ?_, ?_,
            hi.enter_history_valid, hi.cpu_history_safe⟩,
            ⟨List.suffix_refl _, List.suffix_refl _, Nat.le_succ _⟩⟩
          · intro b'
            by_cases hbe : b' = slot
            · subst hbe; simp [BufMatches]
            · simpa [updFun_other _ _ hbe] using hi.buf_match b'
          · intro e he ho f' hfx
            simp only [List.mem_append, List.mem_singleton] at he
            rcases he with (he | rfl) | he
            · exact hi.open_sqe_fd e (List.mem_append_left _ he) ho f' hfx
            · cases op <;> simp [SingleIoOp.toRingOp] at ho
            · exact hi.open_sqe_fd e (List.mem_append_right _ he) ho f' hfx
          · intro e he ho f' hfx
            simp only [List.mem_append, List.mem_singleton] at he
            rcases he with (he | rfl) | he
            · exact hi.close_sqe_fd e (List.mem_append_left _ he) ho f' hfx
            · cases op <;> simp [SingleIoOp.toRingOp] at ho
            · exact hi.close_sqe_fd e (List.mem_append_right _ he) ho f' hfx
          · intro e he ho
            simp only [List.mem_append, List.mem_singleton] at he
            rcases he with (he | rfl) | he
            · exact hi.hardlink_only e (List.mem_append_left _ he) ho
            · cases op <;> simp [SingleIoOp.toRingOp] at ho
            · exact hi.hardlink_only e (List.mem_append_right _ he) ho
        · contradiction
    · contradiction
  | submitClose fdSlot =>
    simp only [tryStep, guardSubmitClose] at hstep
    split at hstep
    · rename_i hf
      cases hsub : submitClose s.ring fdSlot with
      | none => simp [hsub] at hstep
      | some ring' =>
        simp only [hsub, Option.some.injEq] at hstep
        subst s'
        have hw' : Wf ring' := wf_step hi.ring_wf (a := .submitClose fdSlot) hsub
        simp only [submitClose] at hsub
        split at hsub
        · injection hsub with hring'; subst ring'
          refine ⟨⟨hi.pool_ok, hw', hi.ring_fd_eq, hi.buf_match, ?_, ?_, ?_, ?_,
            hi.enter_history_valid, hi.cpu_history_safe⟩,
            ⟨List.suffix_refl _, List.suffix_refl _, Nat.le_succ _⟩⟩
          · intro f'
            by_cases hfe : f' = fdSlot
            · subst hfe; simp [FdMatches]
            · simpa [updFun_other _ _ hfe] using hi.fd_match f'
          · intro e he ho f' hfx
            simp only [List.mem_append, List.mem_singleton] at he
            rcases he with (he | rfl) | he
            · have hopen := hi.open_sqe_fd e (List.mem_append_left _ he) ho f' hfx
              have hne : f' ≠ fdSlot := by intro h; subst h; rw [hf] at hopen; contradiction
              dsimp only; rw [updFun_other _ _ hne]; exact hopen
            · simp at ho
            · have hopen := hi.open_sqe_fd e (List.mem_append_right _ he) ho f' hfx
              have hne : f' ≠ fdSlot := by intro h; subst h; rw [hf] at hopen; contradiction
              dsimp only; rw [updFun_other _ _ hne]; exact hopen
          · intro e he ho f' hfx
            simp only [List.mem_append, List.mem_singleton] at he
            rcases he with (he | rfl) | he
            · have hcl := hi.close_sqe_fd e (List.mem_append_left _ he) ho f' hfx
              have hne : f' ≠ fdSlot := by
                intro h; subst h; rw [hf] at hcl; rcases hcl with hcl | hcl <;> contradiction
              dsimp only; rw [updFun_other _ _ hne]; exact hcl
            · injection hfx with hfe; subst hfe; right; simp
            · have hcl := hi.close_sqe_fd e (List.mem_append_right _ he) ho f' hfx
              have hne : f' ≠ fdSlot := by
                intro h; subst h; rw [hf] at hcl; rcases hcl with hcl | hcl <;> contradiction
              dsimp only; rw [updFun_other _ _ hne]; exact hcl
          · intro e he ho
            simp only [List.mem_append, List.mem_singleton] at he
            rcases he with (he | rfl) | he
            · exact hi.hardlink_only e (List.mem_append_left _ he) ho
            · simp at ho
            · exact hi.hardlink_only e (List.mem_append_right _ he) ho
        · contradiction
    · contradiction
  | enter ringFd toSubmit minComplete flags ret =>
    simp only [tryStep, guardEnter] at hstep
    split at hstep
    · rename_i hcond
      rcases hcond with ⟨hrfd, hpos_sub, hle_sub, _, hpos_ret, hle_ret⟩
      cases hp : pickupMany ret.toNat s.priv s.ring with
      | none => simp [hp] at hstep
      | some t =>
        rcases t with ⟨priv', ring', bufs⟩
        simp only [hp, Option.some.injEq] at hstep
        subst s'
        have hres := pickupMany_preserves ret.toNat s.priv s.ring hi.ring_wf hi.ring_fd_eq
          hi.buf_match hi.fd_match hi.open_sqe_fd hi.close_sqe_fd hi.hardlink_only hp
        refine ⟨⟨hi.pool_ok, hres.1, hres.2.1, hres.2.2.2.1, hres.2.2.2.2.1,
          hres.2.2.2.2.2.1, hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2, ?_, hi.cpu_history_safe⟩,
          ⟨List.suffix_cons _ _, List.suffix_refl _, Nat.le_of_eq hres.2.2.1.symm⟩⟩
        intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | hev
        · exact ⟨rfl, hrfd.trans hi.ring_fd_eq, hpos_ret, hle_ret⟩
        · exact hi.enter_history_valid ev hev
    · contradiction
  | kernelDmaComplete idx outcome =>
    simp only [tryStep, kernelDmaComplete] at hstep
    cases hk : kernelComplete s.ring idx outcome with
    | none => simp [hk] at hstep
    | some ring' =>
      simp only [hk, Option.some.injEq] at hstep
      subst s'
      have hw' : Wf ring' := wf_step hi.ring_wf (a := .kernelComplete idx outcome) hk
      simp only [kernelComplete] at hk
      split at hk
      · cases hsp : splitAtIdx s.ring.inFlight idx with
        | none => simp [hsp] at hk
        | some t =>
          rcases t with ⟨pre, e, post⟩
          simp only [hsp] at hk
          split at hk
          · contradiction
          · split at hk
            · contradiction
            · have hif_eq : s.ring.inFlight = pre ++ e :: post := splitAtIdx_eq hsp
              have he_in : e ∈ s.ring.sq ++ s.ring.inFlight := by
                rw [hif_eq]; simp
              have hsub_mem : ∀ x ∈ s.ring.sq ++ (pre ++ post), x ∈ s.ring.sq ++ s.ring.inFlight := by
                intro x hx
                rw [hif_eq]
                simp only [List.mem_append, List.mem_cons] at hx ⊢
                rcases hx with hx | hx | hx
                · exact Or.inl hx
                · exact Or.inr (Or.inl hx)
                · exact Or.inr (Or.inr (Or.inr hx))
              have hbuf_comp : ∀ b b', e.buf = some b →
                  BufMatches (s.priv.buf b') (updFun s.ring.buf b .completed b') := by
                intro b b' heb
                by_cases hbe : b' = b
                · subst hbe
                  have hcnt : 1 ≤ countBufSq s.ring.inFlight b' := by
                    unfold countBufSq
                    exact List.countP_pos_iff.mpr ⟨e, by rw [hif_eq]; simp, by simp [heb]⟩
                  have hrb : s.ring.buf b' = .inFlight := by
                    have hbi := hi.ring_wf.buf_inv b'
                    cases hst : s.ring.buf b' <;> simp only [hst] at hbi <;>
                      first | rfl | (rcases hbi with ⟨_, h2, _⟩; omega)
                  have hpb : s.priv.buf b' = .inFlight :=
                    bufMatches_ring_inFlight (hi.buf_match b') hrb
                  simp [hpb, BufMatches]
                · simpa [updFun_other _ _ hbe] using hi.buf_match b'
              split at hk
              · injection hk with hring'; subst ring'
                refine ⟨⟨hi.pool_ok, hw', hi.ring_fd_eq, ?_, hi.fd_match,
                  fun x hx => hi.open_sqe_fd x (hsub_mem x hx),
                  fun x hx => hi.close_sqe_fd x (hsub_mem x hx),
                  fun x hx => hi.hardlink_only x (hsub_mem x hx),
                  hi.enter_history_valid, hi.cpu_history_safe⟩,
                  GuardProgress.refl _⟩
                intro b'; cases heb : e.buf with
                | none => exact hi.buf_match b'
                | some b => exact hbuf_comp b b' heb
              · injection hk with hring'; subst ring'
                refine ⟨⟨hi.pool_ok, hw', hi.ring_fd_eq, ?_, ?_,
                  fun x hx => hi.open_sqe_fd x (hsub_mem x hx),
                  fun x hx => hi.close_sqe_fd x (hsub_mem x hx),
                  fun x hx => hi.hardlink_only x (hsub_mem x hx),
                  hi.enter_history_valid, hi.cpu_history_safe⟩,
                  GuardProgress.refl _⟩
                · intro b'; cases heb : e.buf with
                  | none => exact hi.buf_match b'
                  | some b => exact hbuf_comp b b' heb
                intro f'
                cases hop : e.op <;> cases hfd : e.fd <;>
                  dsimp only <;> try exact hi.fd_match f'
                · rename_i f0
                  by_cases hfe : f' = f0
                  · subst hfe
                    have hpo := hi.open_sqe_fd e he_in hop f' hfd
                    simp only [updFun_same, hpo, FdMatches]
                    split <;> simp
                  · simpa [updFun_other _ _ hfe] using hi.fd_match f'
                · rename_i f0
                  by_cases hfe : f' = f0
                  · subst hfe
                    have hpc := hi.close_sqe_fd e he_in hop f' hfd
                    rcases hpc with hpc | hpc <;> simp [hpc, FdMatches]
                  · simpa [updFun_other _ _ hfe] using hi.fd_match f'
      · contradiction
  | reclaimCqe slot fdSlot res =>
    simp only [tryStep, guardReclaimCqe] at hstep
    cases hcq : s.ring.cq with
    | nil => simp [hcq] at hstep
    | cons cqe rest =>
      simp only [hcq] at hstep
      split at hstep
      · have hhead : guardReclaimHeadCqe cfg s = some s' := hstep
        simp only [guardReclaimHeadCqe, hcq] at hhead
        cases hrec : cpuReclaimCqe s.ring with
        | none => simp [hrec] at hhead
        | some ring' =>
          simp only [hrec, Option.some.injEq] at hhead
          subst s'
          have hw' : Wf ring' := wf_step hi.ring_wf (a := .cpuReclaimCqe) hrec
          simp only [cpuReclaimCqe, hcq, Option.some.injEq] at hrec
          subst ring'
          refine ⟨⟨hi.pool_ok, hw', hi.ring_fd_eq, ?_, ?_, ?_, ?_, hi.hardlink_only,
            hi.enter_history_valid, hi.cpu_history_safe⟩, GuardProgress.refl _⟩
          · intro b'
            cases hcb : cqe.buf with
            | none => exact hi.buf_match b'
            | some b =>
              by_cases hbe : b' = b
              · subst hbe; simp [BufMatches]
              · simpa [updFun_other _ _ hbe] using hi.buf_match b'
          · intro f'
            cases hop : cqe.op <;> cases hfd : cqe.fd <;>
              dsimp only <;> try exact hi.fd_match f'
            rename_i f0
            split
            · by_cases hfe : f' = f0
              · subst hfe; simp [FdMatches]
              · simpa [updFun_other _ _ hfe] using hi.fd_match f'
            · exact hi.fd_match f'
          · intro e he ho f' hfx
            cases hop : cqe.op <;> cases hfd : cqe.fd <;>
              dsimp only <;> try exact hi.open_sqe_fd e he ho f' hfx
            rename_i f0
            split
            · rename_i hcl
              have hne : f' ≠ f0 := by
                intro h; subst h
                rcases List.mem_append.mp he with he | he
                · exact countFdSq_zero_not_mem hcl.2.1 he hfx
                · exact countFdSq_zero_not_mem hcl.2.2.1 he hfx
              rw [updFun_other _ _ hne]
              exact hi.open_sqe_fd e he ho f' hfx
            · exact hi.open_sqe_fd e he ho f' hfx
          · intro e he ho f' hfx
            cases hop : cqe.op <;> cases hfd : cqe.fd <;>
              dsimp only <;> try exact hi.close_sqe_fd e he ho f' hfx
            rename_i f0
            split
            · rename_i hcl
              have hne : f' ≠ f0 := by
                intro h; subst h
                rcases List.mem_append.mp he with he | he
                · exact countFdSq_zero_not_mem hcl.2.1 he hfx
                · exact countFdSq_zero_not_mem hcl.2.2.1 he hfx
              rw [updFun_other _ _ hne]
              exact hi.close_sqe_fd e he ho f' hfx
            · exact hi.close_sqe_fd e he ho f' hfx
      · contradiction
  | reclaimHeadCqe =>
    simp only [tryStep, guardReclaimHeadCqe] at hstep
    cases hcq : s.ring.cq with
    | nil => simp [hcq] at hstep
    | cons cqe rest =>
      simp only [hcq] at hstep
      cases hrec : cpuReclaimCqe s.ring with
      | none => simp [hrec] at hstep
      | some ring' =>
        simp only [hrec, Option.some.injEq] at hstep
        subst s'
        have hw' : Wf ring' := wf_step hi.ring_wf (a := .cpuReclaimCqe) hrec
        simp only [cpuReclaimCqe, hcq, Option.some.injEq] at hrec
        subst ring'
        refine ⟨⟨hi.pool_ok, hw', hi.ring_fd_eq, ?_, ?_, ?_, ?_, hi.hardlink_only,
          hi.enter_history_valid, hi.cpu_history_safe⟩, GuardProgress.refl _⟩
        · intro b'
          cases hcb : cqe.buf with
          | none => exact hi.buf_match b'
          | some b =>
            by_cases hbe : b' = b
            · subst hbe; simp [BufMatches]
            · simpa [updFun_other _ _ hbe] using hi.buf_match b'
        · intro f'
          cases hop : cqe.op <;> cases hfd : cqe.fd <;>
            dsimp only <;> try exact hi.fd_match f'
          rename_i f0
          split
          · by_cases hfe : f' = f0
            · subst hfe; simp [FdMatches]
            · simpa [updFun_other _ _ hfe] using hi.fd_match f'
          · exact hi.fd_match f'
        · intro e he ho f' hfx
          cases hop : cqe.op <;> cases hfd : cqe.fd <;>
            dsimp only <;> try exact hi.open_sqe_fd e he ho f' hfx
          rename_i f0
          split
          · rename_i hcl
            have hne : f' ≠ f0 := by
              intro h; subst h
              rcases List.mem_append.mp he with he | he
              · exact countFdSq_zero_not_mem hcl.2.1 he hfx
              · exact countFdSq_zero_not_mem hcl.2.2.1 he hfx
            rw [updFun_other _ _ hne]
            exact hi.open_sqe_fd e he ho f' hfx
          · exact hi.open_sqe_fd e he ho f' hfx
        · intro e he ho f' hfx
          cases hop : cqe.op <;> cases hfd : cqe.fd <;>
            dsimp only <;> try exact hi.close_sqe_fd e he ho f' hfx
          rename_i f0
          split
          · rename_i hcl
            have hne : f' ≠ f0 := by
              intro h; subst h
              rcases List.mem_append.mp he with he | he
              · exact countFdSq_zero_not_mem hcl.2.1 he hfx
              · exact countFdSq_zero_not_mem hcl.2.2.1 he hfx
            rw [updFun_other _ _ hne]
            exact hi.close_sqe_fd e he ho f' hfx
          · exact hi.close_sqe_fd e he ho f' hfx
  | cpuAccess slot =>
    simp only [tryStep, guardCpuAccess] at hstep
    split at hstep
    · rename_i hok
      cases hacc : cpuAccessBuf s.ring slot with
      | none => simp [hacc] at hstep
      | some ring' =>
        simp only [hacc, Option.some.injEq] at hstep
        subst s'
        have hw' : Wf ring' := wf_step hi.ring_wf (a := .cpuAccessBuf slot) hacc
        simp only [cpuAccessBuf] at hacc
        split at hacc
        · injection hacc with hring'; subst ring'
          refine ⟨⟨hi.pool_ok, hw', hi.ring_fd_eq, hi.buf_match, hi.fd_match,
            hi.open_sqe_fd, hi.close_sqe_fd, hi.hardlink_only, hi.enter_history_valid, ?_⟩,
            ⟨List.suffix_refl _, List.suffix_cons _ _, Nat.le_refl _⟩⟩
          intro ev hev
          simp only [List.mem_cons] at hev
          rcases hev with rfl | hev
          · exact hok
          · exact hi.cpu_history_safe ev hev
        · contradiction
    · contradiction
  | release slot =>
    simp only [tryStep, guardRelease] at hstep
    split at hstep
    · rename_i hrec
      cases hfin : cpuFinishReclaimed s.ring slot with
      | none => simp [hfin] at hstep
      | some ring' =>
        simp only [hfin, Option.some.injEq] at hstep
        subst s'
        have hw' : Wf ring' := wf_step hi.ring_wf (a := .cpuFinishReclaimed slot) hfin
        simp only [cpuFinishReclaimed] at hfin
        split at hfin
        · injection hfin with hring'; subst ring'
          refine ⟨⟨hi.pool_ok, hw', hi.ring_fd_eq, ?_, hi.fd_match,
            hi.open_sqe_fd, hi.close_sqe_fd, hi.hardlink_only,
            hi.enter_history_valid, hi.cpu_history_safe⟩, GuardProgress.refl _⟩
          intro b'
          by_cases hbe : b' = slot
          · subst hbe; simp [BufMatches]
          · simpa [updFun_other _ _ hbe] using hi.buf_match b'
        · contradiction
    · contradiction

theorem guard_step_preserves (cfg : IoRingGuardConfig) (s : GuardState cfg)
    (hi : GuardInv cfg s) (c : GuardCall cfg) :
    GuardInv cfg (guardStep cfg s c) ∧ GuardProgress s (guardStep cfg s c) := by
  unfold guardStep
  cases h : tryStep cfg s c with
  | none => exact ⟨hi, GuardProgress.refl s⟩
  | some s' => exact guard_tryStep_preserves hi h

/-! ## 6. Boundary & Multi-Call Trace Safety Theorems -/

/-- `IOSQE_IO_LINK` (`softLink`) chains are statically rejected at the guard boundary
    in every state — regardless of buffer or fd availability. -/
theorem softlink_rejected_at_boundary (cfg : IoRingGuardConfig) (s : GuardState cfg)
    (slot : Fin cfg.numBufs) (fdSlot : Fin cfg.numFds) (reqLen : Nat) :
    guardSubmitChain cfg s slot fdSlot reqLen .softLink = none ∧
    guardStep cfg s (.submitChain slot fdSlot reqLen .softLink) = s := by
  simp [guardStep, tryStep, guardSubmitChain]

/-- CPU access is rejected whenever the buffer slot is kernel-owned (`sqQueued` or `inFlight`)
    OR `completed` but not yet reclaimed into userspace. -/
theorem cpu_access_rejected_until_reclaimed {cfg : IoRingGuardConfig} {s : GuardState cfg}
    (hi : GuardInv cfg s) (b : Fin cfg.numBufs)
    (hk : s.ring.buf b = .sqQueued ∨ s.ring.buf b = .inFlight ∨ s.ring.buf b = .completed) :
    guardCpuAccess cfg s b = none ∧ s.ring.lastCpuBuf ≠ some b := by
  have hpriv : s.priv.buf b = .sqQueued ∨ s.priv.buf b = .inFlight := by
    rcases hk with h | h | h
    · exact Or.inl (bufMatches_ring_sqQueued (hi.buf_match b) h)
    · exact Or.inr (bufMatches_ring_inFlight (hi.buf_match b) h)
    · exact Or.inr (bufMatches_ring_completed (hi.buf_match b) h)
  constructor
  · rcases hpriv with h | h <;> simp [guardCpuAccess, h]
  · intro hl
    have hsafe := hi.ring_wf.cpu_safe b hl
    rcases hk with h | h | h <;> rcases hsafe with h' | h' <;> rw [h] at h' <;> contradiction

/-- `guardSubmitChain` rejects any non-owned buffer slot or non-closed direct-fd slot. -/
theorem submit_chain_requires_owned_and_closed {cfg : IoRingGuardConfig} {s : GuardState cfg}
    (hi : GuardInv cfg s) (b : Fin cfg.numBufs) (f : Fin cfg.numFds)
    (reqLen : Nat) (lk : LinkKind)
    (hbad : s.ring.buf b ≠ .owned ∨ s.ring.fd f ≠ .closed) :
    guardSubmitChain cfg s b f reqLen lk = none := by
  rcases hbad with hb | hf
  · have hpb : s.priv.buf b ≠ .owned := by
      intro heq
      have hbm := hi.buf_match b
      rw [heq] at hbm
      exact hb hbm
    simp [guardSubmitChain, hpb]
  · have hpf : s.priv.fd f ≠ .closed := by
      intro heq
      have hfm := hi.fd_match f
      rw [heq] at hfm
      exact hf hfm
    simp [guardSubmitChain, hpf]

/-- Every SQE picked up by `guardEnter` references a buffer slot with zero in-flight
    and zero CQE aliases, and every `READ_FIXED` SQE uses `IOSQE_IO_HARDLINK`. -/
theorem enter_never_submits_in_flight {cfg : IoRingGuardConfig} {s : GuardState cfg}
    (hi : GuardInv cfg s) :
    (∀ e ∈ s.ring.sq, ∀ b, e.buf = some b →
      s.ring.buf b = .sqQueued ∧ s.priv.buf b = .sqQueued ∧
      countBufSq s.ring.inFlight b = 0 ∧ countBufCq s.ring.cq b = 0) ∧
    (∀ e ∈ s.ring.sq, e.op = .readFixed → e.link = .hardLink) := by
  constructor
  · intro e he b heb
    have hcnt : 1 ≤ countBufSq s.ring.sq b := by
      unfold countBufSq
      exact List.countP_pos_iff.mpr ⟨e, he, by simp [heb]⟩
    have hbi := hi.ring_wf.buf_inv b
    have hrb : s.ring.buf b = .sqQueued := by
      cases hst : s.ring.buf b <;> simp only [hst] at hbi <;>
        first | rfl | (rcases hbi with ⟨h1, _, _⟩; omega)
    rw [hrb] at hbi
    exact ⟨hrb, bufMatches_ring_sqQueued (hi.buf_match b) hrb, hbi.2.1, hbi.2.2⟩
  · intro e he hop
    exact hi.hardlink_only e (List.mem_append_left _ he) hop

/-- Main multi-call trace safety theorem for `Core.IoRingGuard`.
    Uses `Core.Guard.Trace.guard_trace_safe` over ANY arbitrary host call trace
    interleaving submissions, `io_uring_enter (426)`, async kernel DMA completions
    (full reads, short reads, `-ENOENT`, `-ECONNRESET`), CQE reclaims, CPU accesses,
    releases, and rejected bad calls. -/
theorem ioRingGuard_trace_safe (cfg : IoRingGuardConfig) (ok : checkConfig cfg = true)
    (trace : List (GuardCall cfg)) :
    let s := runIoRingGuard cfg trace
    GuardInv cfg s ∧
    -- (a) CPU NEVER accesses a kernel-owned (`sqQueued`/`inFlight`) or unreclaimed (`completed`) slot
    (∀ b : Fin cfg.numBufs,
      (s.ring.buf b = .sqQueued ∨ s.ring.buf b = .inFlight ∨ s.ring.buf b = .completed) →
      guardCpuAccess cfg s b = none ∧ s.ring.lastCpuBuf ≠ some b) ∧
    (∀ ev ∈ s.cpuHistory, ev.stateAtAccess = .owned ∨ ev.stateAtAccess = .reclaimed) ∧
    -- (b) `io_uring_enter` / `submitChain` NEVER submits an in-flight buffer or non-closed direct fd
    (∀ b : Fin cfg.numBufs,
      countBufSq s.ring.sq b + countBufSq s.ring.inFlight b + countBufCq s.ring.cq b ≤ 1) ∧
    (∀ b : Fin cfg.numBufs, ∀ f : Fin cfg.numFds, ∀ reqLen lk,
      (s.ring.buf b ≠ .owned ∨ s.ring.fd f ≠ .closed) →
      guardSubmitChain cfg s b f reqLen lk = none) ∧
    (∀ ev ∈ s.enterHistory, ev.nr = SYS_IO_URING_ENTER.toUInt64 ∧ ev.ringFd = cfg.ringFd) ∧
    -- (c) `softLink` (`IOSQE_IO_LINK`) chains are statically rejected at the guard boundary
    (∀ b : Fin cfg.numBufs, ∀ f : Fin cfg.numFds, ∀ reqLen,
      guardSubmitChain cfg s b f reqLen .softLink = none) ∧
    (∀ e ∈ s.ring.sq ++ s.ring.inFlight, e.op = .readFixed → e.link = .hardLink) ∧
    -- (d) Exact buffer and direct-fd conservation at every trace state
    (countBufState s.ring.buf .owned + countBufState s.ring.buf .sqQueued +
      countBufState s.ring.buf .inFlight + countBufState s.ring.buf .completed +
      countBufState s.ring.buf .reclaimed = cfg.numBufs) ∧
    (countFdState s.ring.fd .closed + countFdState s.ring.fd .opening +
      countFdState s.ring.fd .open + countFdState s.ring.fd .closing = cfg.numFds) ∧
    -- (e) Monotonic progress for every trace continuation
    (∀ tail, GuardProgress s (runIoRingGuard cfg (trace ++ tail))) := by
  have hsafe := Trace.guard_trace_safe (guardStep cfg) (GuardInv cfg) GuardProgress
    GuardProgress.refl GuardProgress.trans (guard_step_preserves cfg)
  have hi : GuardInv cfg (runIoRingGuard cfg trace) :=
    (hsafe (initGuardState cfg) (init_guard_inv ok) trace).1
  refine ⟨hi,
    fun b hk => cpu_access_rejected_until_reclaimed hi b hk,
    hi.cpu_history_safe,
    fun b => (no_double_submit hi.ring_wf b).1,
    fun b f reqLen lk hbad => submit_chain_requires_owned_and_closed hi b f reqLen lk hbad,
    fun ev hev => ⟨(hi.enter_history_valid ev hev).1, (hi.enter_history_valid ev hev).2.1⟩,
    fun b f reqLen => (softlink_rejected_at_boundary cfg _ b f reqLen).1,
    hi.hardlink_only,
    buffer_conservation _,
    fd_conservation _,
    fun tail => ?_⟩
  simp only [runIoRingGuard, List.foldl_append]
  exact (hsafe _ hi tail).2

end MallowCert.Core.IoRingGuard
