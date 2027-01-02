import Std

/-! Linux x86-64 `io_uring` ABI truth table and unbounded-N proactor state machine.

    Single source of truth for:
    1. Linux x86-64 syscall numbers, `io_uring_sqe` (64 B) / `io_uring_cqe` (16 B)
       and setup/register struct layouts, opcodes, SQE/setup/enter/register flags,
       and `mmap` offsets (verified against Linux 7.3 `/usr/include/linux/io_uring.h`).
    2. Single-owner buffer lifecycle (`owned -> sqQueued -> inFlight -> completed ->
       reclaimed -> owned`) and direct descriptor lifecycle (`closed -> opening ->
       open -> closing -> closed`) over arbitrary unbounded pool/ring sizes and traces.
    3. Proved safety, conservation, 32-bit wrapping ring-index bounds, deadlock-free
       CQ draining, and the exact `IOSQE_IO_HARDLINK` vs `IOSQE_IO_LINK` short-read
       semantics on 3-SQE `OPENAT_DIRECT -> READ_FIXED -> CLOSE_DIRECT` chains. -/
namespace MallowCert.Core.IoRing

/-! ## 1. Linux x86-64 `io_uring` ABI Constants -/

-- Linux x86-64 syscall numbers (asm/unistd_64.h).
def SYS_READ : UInt32 := 0
def SYS_CLOSE : UInt32 := 3
def SYS_MMAP : UInt32 := 9
def SYS_MUNMAP : UInt32 := 11
def SYS_GETDENTS64 : UInt32 := 217
def SYS_OPENAT : UInt32 := 257
def SYS_IO_URING_SETUP : UInt32 := 425
def SYS_IO_URING_ENTER : UInt32 := 426
def SYS_IO_URING_REGISTER : UInt32 := 427
def SYS_CLOSE_RANGE : UInt32 := 436

-- `struct io_uring_sqe`: 64 bytes; cache-line aligned (`align(64)`) in Mallow layouts.
def SQE_SIZE : Nat := 64
def SQE_ALIGN : Nat := 64
def SQE_OFF_OPCODE : Nat := 0
def SQE_OFF_FLAGS : Nat := 1
def SQE_OFF_IOPRIO : Nat := 2
def SQE_OFF_FD : Nat := 4
def SQE_OFF_OFF : Nat := 8
def SQE_OFF_ADDR : Nat := 16
def SQE_OFF_LEN : Nat := 24
def SQE_OFF_OP_FLAGS : Nat := 28
def SQE_OFF_USER_DATA : Nat := 32
def SQE_OFF_BUF_INDEX : Nat := 40
def SQE_OFF_PERSONALITY : Nat := 42
def SQE_OFF_FILE_INDEX : Nat := 44
def SQE_OFF_ADDR3 : Nat := 48

-- `struct io_uring_cqe`: 16 bytes, `align(16)` in Mallow layouts.
def CQE_SIZE : Nat := 16
def CQE_ALIGN : Nat := 16
def CQE_OFF_USER_DATA : Nat := 0
def CQE_OFF_RES : Nat := 8
def CQE_OFF_FLAGS : Nat := 12

-- `struct io_uring_params` (120 B) and embedded ring offset structs (40 B each).
def PARAMS_SIZE : Nat := 120
def PARAMS_OFF_SQ_ENTRIES : Nat := 0
def PARAMS_OFF_CQ_ENTRIES : Nat := 4
def PARAMS_OFF_FLAGS : Nat := 8
def PARAMS_OFF_SQ_THREAD_CPU : Nat := 12
def PARAMS_OFF_SQ_THREAD_IDLE : Nat := 16
def PARAMS_OFF_FEATURES : Nat := 20
def PARAMS_OFF_WQ_FD : Nat := 24
def PARAMS_OFF_SQ_OFF : Nat := 40
def PARAMS_OFF_CQ_OFF : Nat := 80

-- `struct io_sqring_offsets` (40 B).
def SQRING_OFF_HEAD : Nat := 0
def SQRING_OFF_TAIL : Nat := 4
def SQRING_OFF_RING_MASK : Nat := 8
def SQRING_OFF_RING_ENTRIES : Nat := 12
def SQRING_OFF_FLAGS : Nat := 16
def SQRING_OFF_DROPPED : Nat := 20
def SQRING_OFF_ARRAY : Nat := 24

-- `struct io_cqring_offsets` (40 B).
def CQRING_OFF_HEAD : Nat := 0
def CQRING_OFF_TAIL : Nat := 4
def CQRING_OFF_RING_MASK : Nat := 8
def CQRING_OFF_RING_ENTRIES : Nat := 12
def CQRING_OFF_OVERFLOW : Nat := 16
def CQRING_OFF_CQES : Nat := 20
def CQRING_OFF_FLAGS : Nat := 24

-- `struct io_uring_rsrc_register` (32 B), `io_uring_rsrc_update2` (32 B), `iovec` (16 B).
def RSRC_REGISTER_SIZE : Nat := 32
def RSRC_REGISTER_OFF_NR : Nat := 0
def RSRC_REGISTER_OFF_FLAGS : Nat := 4
def RSRC_REGISTER_OFF_DATA : Nat := 16
def RSRC_REGISTER_OFF_TAGS : Nat := 24

def RSRC_UPDATE2_SIZE : Nat := 32
def RSRC_UPDATE2_OFF_OFFSET : Nat := 0
def RSRC_UPDATE2_OFF_DATA : Nat := 8
def RSRC_UPDATE2_OFF_TAGS : Nat := 16
def RSRC_UPDATE2_OFF_NR : Nat := 24

def IOVEC_SIZE : Nat := 16
def IOVEC_OFF_BASE : Nat := 0
def IOVEC_OFF_LEN : Nat := 8

-- `enum io_uring_op` (linux/io_uring.h).
def IORING_OP_NOP : UInt8 := 0
def IORING_OP_READV : UInt8 := 1
def IORING_OP_READ_FIXED : UInt8 := 4
def IORING_OP_ACCEPT : UInt8 := 13
def IORING_OP_OPENAT : UInt8 := 18
def IORING_OP_CLOSE : UInt8 := 19
def IORING_OP_READ : UInt8 := 22
def IORING_OP_SEND : UInt8 := 26
def IORING_OP_RECV : UInt8 := 27

-- `sqe->flags` (`IOSQE_*`, linux/io_uring.h).
-- Bit positions: FIXED_FILE=0, IO_DRAIN=1, IO_LINK=2, IO_HARDLINK=3,
-- ASYNC=4, BUFFER_SELECT=5, CQE_SKIP_SUCCESS=6 (0x40).
def IOSQE_FIXED_FILE : UInt8 := 0x01
def IOSQE_IO_DRAIN : UInt8 := 0x02
def IOSQE_IO_LINK : UInt8 := 0x04
def IOSQE_IO_HARDLINK : UInt8 := 0x08
def IOSQE_ASYNC : UInt8 := 0x10
def IOSQE_BUFFER_SELECT : UInt8 := 0x20
def IOSQE_CQE_SKIP_SUCCESS : UInt8 := 0x40

-- `io_uring_setup` flags.
def IORING_SETUP_CQSIZE : UInt32 := 0x0008
def IORING_SETUP_COOP_TASKRUN : UInt32 := 0x0100
def IORING_SETUP_SINGLE_ISSUER : UInt32 := 0x1000
def IORING_SETUP_DEFER_TASKRUN : UInt32 := 0x2000

-- `io_uring_enter` flags.
def IORING_ENTER_GETEVENTS : UInt32 := 0x01

-- `io_uring_register` opcodes and resource flags.
def IORING_REGISTER_BUFFERS : UInt32 := 0
def IORING_UNREGISTER_BUFFERS : UInt32 := 1
def IORING_REGISTER_FILES : UInt32 := 2
def IORING_UNREGISTER_FILES : UInt32 := 3
def IORING_REGISTER_FILES2 : UInt32 := 13
def IORING_REGISTER_FILES_UPDATE2 : UInt32 := 14
def IORING_RSRC_REGISTER_SPARSE : UInt32 := 0x01

-- `mmap` magic offsets.
def IORING_OFF_SQ_RING : UInt64 := 0
def IORING_OFF_CQ_RING : UInt64 := 0x8000000
def IORING_OFF_SQES : UInt64 := 0x10000000

-- `io_uring_params->features`.
def IORING_FEAT_SINGLE_MMAP : UInt32 := 0x01
def IORING_FEAT_NODROP : UInt32 := 0x02
def IORING_FEAT_SUBMIT_STABLE : UInt32 := 0x04

-- Direct descriptor table sentinel (`~0U`).
def IORING_FILE_INDEX_ALLOC : UInt32 := 0xffffffff

-- Direct descriptor index encoding (`sqe->file_index = slot + 1`; 0 means non-direct).
def encodeDirectFileIndex (slot : UInt32) : UInt32 := slot + 1

-- Linux x86-64 errno magnitudes used in CQE results (`cqe->res = -errno`).
def ERRNO_ENOENT : Nat := 2
def ERRNO_EBADF : Nat := 9
def ERRNO_EBUSY : Nat := 16
def ERRNO_EINVAL : Nat := 22
def ERRNO_ECONNRESET : Nat := 104
def ERRNO_ECANCELED : Nat := 125

-- Slot-state byte encodings shared with `pkg/iouring/src/ring_ops.mlw`.
def BUF_STATE_OWNED : UInt8 := 0
def BUF_STATE_SQ_QUEUED : UInt8 := 1
def BUF_STATE_IN_FLIGHT : UInt8 := 2
def BUF_STATE_COMPLETED : UInt8 := 3
def BUF_STATE_RECLAIMED : UInt8 := 4

def FD_STATE_CLOSED : UInt8 := 0
def FD_STATE_OPENING : UInt8 := 1
def FD_STATE_OPEN : UInt8 := 2
def FD_STATE_CLOSING : UInt8 := 3

/-! ## 2. Verified Struct Layout Descriptors -/

structure FieldSpec where
  name : String
  offset : Nat
  width : Nat
  deriving DecidableEq, Repr

def sqeFields : List FieldSpec := [
  ⟨"opcode", SQE_OFF_OPCODE, 1⟩,
  ⟨"flags", SQE_OFF_FLAGS, 1⟩,
  ⟨"ioprio", SQE_OFF_IOPRIO, 2⟩,
  ⟨"fd", SQE_OFF_FD, 4⟩,
  ⟨"off", SQE_OFF_OFF, 8⟩,
  ⟨"addr", SQE_OFF_ADDR, 8⟩,
  ⟨"len", SQE_OFF_LEN, 4⟩,
  ⟨"op_flags", SQE_OFF_OP_FLAGS, 4⟩,
  ⟨"user_data", SQE_OFF_USER_DATA, 8⟩,
  ⟨"buf_index", SQE_OFF_BUF_INDEX, 2⟩,
  ⟨"personality", SQE_OFF_PERSONALITY, 2⟩,
  ⟨"file_index", SQE_OFF_FILE_INDEX, 4⟩,
  ⟨"addr3", SQE_OFF_ADDR3, 8⟩,
  ⟨"_pad2", 56, 8⟩
]

def cqeFields : List FieldSpec := [
  ⟨"user_data", CQE_OFF_USER_DATA, 8⟩,
  ⟨"res", CQE_OFF_RES, 4⟩,
  ⟨"flags", CQE_OFF_FLAGS, 4⟩
]

def layoutPacked (total : Nat) (fs : List FieldSpec) : Bool :=
  let rec go (cursor : Nat) : List FieldSpec → Bool
    | [] => cursor == total
    | f :: rest =>
      f.width > 0 && f.offset == cursor && cursor % f.width == 0 && go (cursor + f.width) rest
  go 0 fs

theorem sqeLayout_packed : layoutPacked SQE_SIZE sqeFields = true := by rfl
theorem cqeLayout_packed : layoutPacked CQE_SIZE cqeFields = true := by rfl

/-! ## 3. 32-Bit Wrapping Ring-Index Arithmetic -/

/-- For any power-of-two ring capacity `cap = 2^k` (`k < 32`) with `mask = cap - 1`,
    wrapping 32-bit `head` and `tail` counters stay strictly in bounds:
    masking `tail` yields an index `< cap`, and pushing `1` (or a batch of `n`
    entries when `used + n ≤ cap`) never overflows the 32-bit counter delta. -/
theorem ring_index_in_bounds (k : Nat) (hk : k < 32) (head tail : UInt32) :
    let cap : Nat := 2 ^ k
    let mask : UInt32 := UInt32.ofNat (cap - 1)
    ((tail &&& mask).toNat < cap) ∧
    ((tail - head).toNat < cap → ((tail + 1) - head).toNat ≤ cap) := by
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow_le : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
  have hhead : head.toNat < 2 ^ 32 := head.toNat_lt
  have htail : tail.toNat < 2 ^ 32 := tail.toNat_lt
  constructor
  · have hmask : (UInt32.ofNat (2 ^ k - 1)).toNat = 2 ^ k - 1 := by
      rw [UInt32.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    rw [UInt32.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ hpow_pos
  · intro hlt
    simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat] at hlt ⊢
    omega

theorem ring_batch_in_bounds (k n : Nat) (hk : k < 32) (head tail : UInt32)
    (hroom : (tail - head).toNat + n ≤ 2 ^ k) :
    ((tail + UInt32.ofNat n) - head).toNat = (tail - head).toNat + n ∧
    ((tail + UInt32.ofNat n) - head).toNat ≤ 2 ^ k := by
  have hpow_le : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
  have hhead : head.toNat < 2 ^ 32 := head.toNat_lt
  have htail : tail.toNat < 2 ^ 32 := tail.toNat_lt
  simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat'] at hroom ⊢
  omega

/-! ## 4. Proactor Buffer-Slot & Direct-Descriptor State Machine -/

inductive BufState where
  | owned
  | sqQueued
  | inFlight
  | completed
  | reclaimed
  deriving DecidableEq, Repr

instance : BEq BufState := ⟨fun a b => decide (a = b)⟩

@[simp] theorem BufState.beq_eq (a b : BufState) : (a == b) = decide (a = b) := rfl

inductive FdState where
  | closed
  | opening
  | open
  | closing
  deriving DecidableEq, Repr

instance : BEq FdState := ⟨fun a b => decide (a = b)⟩

@[simp] theorem FdState.beq_eq (a b : FdState) : (a == b) = decide (a = b) := rfl

inductive LinkKind where
  | none
  | softLink
  | hardLink
  deriving DecidableEq, Repr

instance : BEq LinkKind := ⟨fun a b => decide (a = b)⟩

@[simp] theorem LinkKind.beq_eq (a b : LinkKind) : (a == b) = decide (a = b) := rfl

inductive RingOp where
  | nop
  | read
  | recv
  | send
  | openDirect
  | readFixed
  | closeDirect
  deriving DecidableEq, Repr

instance : BEq RingOp := ⟨fun a b => decide (a = b)⟩

@[simp] theorem RingOp.beq_eq (a b : RingOp) : (a == b) = decide (a = b) := rfl

def BufState.code : BufState → UInt8
  | .owned => BUF_STATE_OWNED
  | .sqQueued => BUF_STATE_SQ_QUEUED
  | .inFlight => BUF_STATE_IN_FLIGHT
  | .completed => BUF_STATE_COMPLETED
  | .reclaimed => BUF_STATE_RECLAIMED

def FdState.code : FdState → UInt8
  | .closed => FD_STATE_CLOSED
  | .opening => FD_STATE_OPENING
  | .open => FD_STATE_OPEN
  | .closing => FD_STATE_CLOSING

def LinkKind.sqeFlag : LinkKind → UInt8
  | .none => 0
  | .softLink => IOSQE_IO_LINK
  | .hardLink => IOSQE_IO_HARDLINK

structure SqEntry (numBufs numFds : Nat) where
  op : RingOp
  buf : Option (Fin numBufs)
  fd : Option (Fin numFds)
  reqLen : Nat
  link : LinkKind
  chainId : Nat
  deriving DecidableEq, Repr

structure CqEntry (numBufs numFds : Nat) where
  op : RingOp
  buf : Option (Fin numBufs)
  fd : Option (Fin numFds)
  res : Int
  reqLen : Nat
  chainId : Nat
  deriving DecidableEq, Repr

structure RingState (numBufs numFds sqCap cqCap : Nat) where
  buf : Fin numBufs → BufState
  fd : Fin numFds → FdState
  sq : List (SqEntry numBufs numFds)
  inFlight : List (SqEntry numBufs numFds)
  cq : List (CqEntry numBufs numFds)
  sqHead : UInt32
  sqTail : UInt32
  cqHead : UInt32
  cqTail : UInt32
  chainFailed : Nat → Bool
  lastCpuBuf : Option (Fin numBufs)
  nextChainId : Nat

def initState (numBufs numFds sqCap cqCap : Nat) : RingState numBufs numFds sqCap cqCap where
  buf := fun _ => .owned
  fd := fun _ => .closed
  sq := []
  inFlight := []
  cq := []
  sqHead := 0
  sqTail := 0
  cqHead := 0
  cqTail := 0
  chainFailed := fun _ => false
  lastCpuBuf := none
  nextChainId := 0

def updFun {α : Type} [DecidableEq α] {β : Type} (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

@[simp] theorem updFun_same {α : Type} [DecidableEq α] {β : Type} (f : α → β) (k : α) (v : β) :
    updFun f k v k = v := by simp [updFun]

@[simp] theorem updFun_other {α : Type} [DecidableEq α] {β : Type} (f : α → β) {k x : α}
    (v : β) (h : x ≠ k) : updFun f k v x = f x := by simp [updFun, h]

def splitAtIdx {α : Type} : List α → Nat → Option (List α × α × List α)
  | [], _ => none
  | x :: xs, 0 => some ([], x, xs)
  | x :: xs, i + 1 =>
    match splitAtIdx xs i with
    | none => none
    | some (pre, y, post) => some (x :: pre, y, post)

theorem splitAtIdx_eq {α : Type} : ∀ {xs : List α} {i : Nat} {pre : List α} {e : α} {post : List α},
    splitAtIdx xs i = some (pre, e, post) → xs = pre ++ e :: post
  | [], _, _, _, _, h => by simp [splitAtIdx] at h
  | x :: xs, 0, pre, e, post, h => by
    simp [splitAtIdx] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  | x :: xs, i + 1, pre, e, post, h => by
    simp only [splitAtIdx] at h
    cases hs : splitAtIdx xs i with
    | none => simp [hs] at h
    | some t =>
      rcases t with ⟨pre', e', post'⟩
      simp [hs] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp [splitAtIdx_eq hs]

def countBufSq {numBufs numFds : Nat} (xs : List (SqEntry numBufs numFds)) (b : Fin numBufs) : Nat :=
  xs.countP (fun e => e.buf == some b)

def countBufCq {numBufs numFds : Nat} (xs : List (CqEntry numBufs numFds)) (b : Fin numBufs) : Nat :=
  xs.countP (fun e => e.buf == some b)

def countFdSq {numBufs numFds : Nat} (xs : List (SqEntry numBufs numFds)) (f : Fin numFds) : Nat :=
  xs.countP (fun e => e.fd == some f)

def countFdCq {numBufs numFds : Nat} (xs : List (CqEntry numBufs numFds)) (f : Fin numFds) : Nat :=
  xs.countP (fun e => e.fd == some f)

def countBufState {n : Nat} (f : Fin n → BufState) (st : BufState) : Nat :=
  (List.finRange n).countP (fun b => f b == st)

def countFdState {n : Nat} (f : Fin n → FdState) (st : FdState) : Nat :=
  (List.finRange n).countP (fun d => f d == st)

/-- Kernel completion outcome for an in-flight SQE:
    `ok` (full transfer / 0 for open/close), `shortRead n` (`n < reqLen`),
    or `err errno` (negative `-errno`, e.g., `-ENOENT`, `-ECONNRESET`). -/
inductive KernelOutcome where
  | ok
  | shortRead (bytes : Nat)
  | err (errno : Nat)
  deriving DecidableEq, Repr

/-- Standalone single-SQE I/O operations permitted on an open descriptor. -/
inductive SingleIoOp where
  | read
  | recv
  | send
  deriving DecidableEq, Repr

def SingleIoOp.toRingOp : SingleIoOp → RingOp
  | .read => .read
  | .recv => .recv
  | .send => .send

/-- Proactor transition actions. -/
inductive RingAction (numBufs numFds : Nat) where
  | openFd (f : Fin numFds)
  | submitSingleIo (op : SingleIoOp) (f : Fin numFds) (b : Fin numBufs) (reqLen : Nat)
  | submitOpenReadCloseChain (f : Fin numFds) (b : Fin numBufs) (reqLen : Nat)
      (readLink : LinkKind)
  | submitClose (f : Fin numFds)
  | kernelPickupSq
  | kernelComplete (idx : Nat) (outcome : KernelOutcome)
  | cpuReclaimCqe
  | cpuFinishReclaimed (b : Fin numBufs)
  | cpuAccessBuf (b : Fin numBufs)
  deriving DecidableEq, Repr

/-- Safe 3-SQE chain action: explicitly requires `IOSQE_IO_HARDLINK` on `READ -> CLOSE`. -/
def safeOpenReadCloseChain {numBufs numFds : Nat}
    (f : Fin numFds) (b : Fin numBufs) (reqLen : Nat) : RingAction numBufs numFds :=
  .submitOpenReadCloseChain f b reqLen .hardLink

def submitSingleIo {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap)
    (op : SingleIoOp) (f : Fin numFds) (b : Fin numBufs) (reqLen : Nat) :
    Option (RingState numBufs numFds sqCap cqCap) :=
  if s.buf b = .owned ∧ s.fd f = .open ∧ s.sq.length < sqCap then
    let e : SqEntry numBufs numFds :=
      ⟨op.toRingOp, some b, some f, reqLen, .none, s.nextChainId⟩
    some { s with
      buf := updFun s.buf b .sqQueued
      sq := s.sq ++ [e]
      sqTail := s.sqTail + 1
      lastCpuBuf := none
      nextChainId := s.nextChainId + 1 }
  else none

def submitRead {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap) (f : Fin numFds) (b : Fin numBufs) (reqLen : Nat) :=
  submitSingleIo s .read f b reqLen

def submitRecv {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap) (f : Fin numFds) (b : Fin numBufs) (reqLen : Nat) :=
  submitSingleIo s .recv f b reqLen

def submitSend {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap) (f : Fin numFds) (b : Fin numBufs) (reqLen : Nat) :=
  submitSingleIo s .send f b reqLen

/-- Submit the 3-SQE direct-file scan chain:
    `OPENAT_DIRECT(f, softLink) -> READ_FIXED(f, b, readLink) -> CLOSE_DIRECT(f, none)`.
    Production callers use `readLink = .hardLink` (see `hardlink_closes_on_short_read`). -/
def submitOpenReadCloseChain {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap)
    (f : Fin numFds) (b : Fin numBufs) (reqLen : Nat) (readLink : LinkKind) :
    Option (RingState numBufs numFds sqCap cqCap) :=
  if s.buf b = .owned ∧ s.fd f = .closed ∧ s.sq.length + 3 ≤ sqCap then
    let cid := s.nextChainId
    let eOpen  : SqEntry numBufs numFds := ⟨.openDirect, none, some f, 0, .softLink, cid⟩
    let eRead  : SqEntry numBufs numFds := ⟨.readFixed, some b, some f, reqLen, readLink, cid⟩
    let eClose : SqEntry numBufs numFds := ⟨.closeDirect, none, some f, 0, .none, cid⟩
    some { s with
      buf := updFun s.buf b .sqQueued
      fd := updFun s.fd f .opening
      sq := s.sq ++ [eOpen, eRead, eClose]
      sqTail := s.sqTail + 3
      lastCpuBuf := none
      nextChainId := cid + 1 }
  else none

def submitClose {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap) (f : Fin numFds) :
    Option (RingState numBufs numFds sqCap cqCap) :=
  if s.fd f = .open ∧ s.sq.length < sqCap then
    let e : SqEntry numBufs numFds := ⟨.closeDirect, none, some f, 0, .none, s.nextChainId⟩
    some { s with
      fd := updFun s.fd f .closing
      sq := s.sq ++ [e]
      sqTail := s.sqTail + 1
      lastCpuBuf := none
      nextChainId := s.nextChainId + 1 }
  else none

def openFd {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap) (f : Fin numFds) :
    Option (RingState numBufs numFds sqCap cqCap) :=
  if s.fd f = .closed then
    some { s with fd := updFun s.fd f .open, lastCpuBuf := none }
  else none

def kernelPickupSq {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap) :
    Option (RingState numBufs numFds sqCap cqCap) :=
  match s.sq with
  | [] => none
  | e :: rest =>
    let buf' := match e.buf with
      | some b => updFun s.buf b .inFlight
      | none => s.buf
    some { s with
      buf := buf'
      sq := rest
      inFlight := s.inFlight ++ [e]
      sqHead := s.sqHead + 1
      lastCpuBuf := none }

def outcomeResult (op : RingOp) (reqLen : Nat) : KernelOutcome → Int
  | .ok => match op with
    | .openDirect | .closeDirect | .nop => 0
    | .read | .recv | .send | .readFixed => Int.ofNat reqLen
  | .shortRead n => Int.ofNat n
  | .err e => -Int.ofNat (if e = 0 then 1 else e)

def outcomeValid (op : RingOp) (reqLen : Nat) : KernelOutcome → Bool
  | .ok => true
  | .shortRead n =>
    match op with
    | .read | .recv | .send | .readFixed => decide (n < reqLen)
    | _ => false
  | .err e => decide (e > 0)

/-- Execute or cancel an in-flight SQE at index `idx`.
    Entries within the same linked chain (`chainId`) must complete strictly in order;
    entries from distinct chains may complete in arbitrary asynchronous order. -/
def kernelComplete {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap) (idx : Nat) (outcome : KernelOutcome) :
    Option (RingState numBufs numFds sqCap cqCap) :=
  if s.cq.length < cqCap then
    match splitAtIdx s.inFlight idx with
    | none => none
    | some (pre, e, post) =>
      if pre.any (fun prior => prior.chainId == e.chainId) then none
      else if !outcomeValid e.op e.reqLen outcome then none
      else
        let buf' := match e.buf with
          | some b => updFun s.buf b .completed
          | none => s.buf
        if s.chainFailed e.chainId then
          -- Linked successor of a soft-link failure: canceled with `-ECANCELED`.
          -- Crucially, if `openDirect` succeeded (`fd = .open`), canceling `closeDirect`
          -- leaves the direct fd slot stuck `.open` (leaked)!
          let cqe : CqEntry numBufs numFds :=
            ⟨e.op, e.buf, e.fd, -Int.ofNat ERRNO_ECANCELED, e.reqLen, e.chainId⟩
          some { s with
            buf := buf'
            inFlight := pre ++ post
            cq := s.cq ++ [cqe]
            cqTail := s.cqTail + 1
            lastCpuBuf := none }
        else
          let res := outcomeResult e.op e.reqLen outcome
          let fd' := match e.op, e.fd with
            | .openDirect, some f =>
              updFun s.fd f (if res ≥ 0 then .open else .closing)
            | .closeDirect, some f =>
              updFun s.fd f .closing
            | _, _ => s.fd
          -- In Linux `io_uring`, an error (`res < 0`) OR a short read (`res < reqLen`)
          -- fails soft links (`IOSQE_IO_LINK`), whereas `IOSQE_IO_HARDLINK` continues!
          let opFailed : Bool :=
            match e.op with
            | .read | .recv | .send | .readFixed =>
              decide (res < 0) || decide (res < Int.ofNat e.reqLen)
            | _ => decide (res < 0)
          let cf' :=
            if opFailed && e.link == .softLink then
              updFun s.chainFailed e.chainId true
            else s.chainFailed
          let cqe : CqEntry numBufs numFds :=
            ⟨e.op, e.buf, e.fd, res, e.reqLen, e.chainId⟩
          some { s with
            buf := buf'
            fd := fd'
            inFlight := pre ++ post
            cq := s.cq ++ [cqe]
            cqTail := s.cqTail + 1
            chainFailed := cf'
            lastCpuBuf := none }
  else none

/-- CPU reclaims the head CQE. Never consults or requires SQ space! -/
def cpuReclaimCqe {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap) :
    Option (RingState numBufs numFds sqCap cqCap) :=
  match s.cq with
  | [] => none
  | cqe :: rest =>
    let buf' := match cqe.buf with
      | some b => updFun s.buf b .reclaimed
      | none => s.buf
    let fd' := match cqe.op, cqe.fd with
      | .closeDirect, some f =>
        if s.fd f = .closing ∧
           countFdSq s.sq f = 0 ∧
           countFdSq s.inFlight f = 0 ∧
           countFdCq rest f = 0 then
          updFun s.fd f .closed
        else s.fd
      | _, _ => s.fd
    some { s with
      buf := buf'
      fd := fd'
      cq := rest
      cqHead := s.cqHead + 1
      lastCpuBuf := cqe.buf }

def cpuFinishReclaimed {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap) (b : Fin numBufs) :
    Option (RingState numBufs numFds sqCap cqCap) :=
  if s.buf b = .reclaimed then
    some { s with buf := updFun s.buf b .owned, lastCpuBuf := some b }
  else none

def cpuAccessBuf {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap) (b : Fin numBufs) :
    Option (RingState numBufs numFds sqCap cqCap) :=
  if s.buf b = .owned ∨ s.buf b = .reclaimed then
    some { s with lastCpuBuf := some b }
  else none

def step {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap) :
    RingAction numBufs numFds → Option (RingState numBufs numFds sqCap cqCap)
  | .openFd f => openFd s f
  | .submitSingleIo op f b reqLen => submitSingleIo s op f b reqLen
  | .submitOpenReadCloseChain f b reqLen lk => submitOpenReadCloseChain s f b reqLen lk
  | .submitClose f => submitClose s f
  | .kernelPickupSq => kernelPickupSq s
  | .kernelComplete idx outcome => kernelComplete s idx outcome
  | .cpuReclaimCqe => cpuReclaimCqe s
  | .cpuFinishReclaimed b => cpuFinishReclaimed s b
  | .cpuAccessBuf b => cpuAccessBuf s b

abbrev RingTrace (numBufs numFds : Nat) := List (RingAction numBufs numFds)

def runTrace {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap) :
    RingTrace numBufs numFds → Option (RingState numBufs numFds sqCap cqCap)
  | [] => some s
  | a :: rest =>
    match step s a with
    | none => none
    | some s' => runTrace s' rest

/-! ## 5. Inductive Well-Formedness & Safety Proofs -/

structure Wf {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap) : Prop where
  sqCap_lt : sqCap < UInt32.size
  cqCap_lt : cqCap < UInt32.size
  sq_len_le : s.sq.length ≤ sqCap
  cq_len_le : s.cq.length ≤ cqCap
  sq_ptrs : (s.sqTail - s.sqHead).toNat = s.sq.length
  cq_ptrs : (s.cqTail - s.cqHead).toNat = s.cq.length
  buf_inv : ∀ b : Fin numBufs,
    match s.buf b with
    | .owned     => countBufSq s.sq b = 0 ∧ countBufSq s.inFlight b = 0 ∧ countBufCq s.cq b = 0
    | .sqQueued  => countBufSq s.sq b = 1 ∧ countBufSq s.inFlight b = 0 ∧ countBufCq s.cq b = 0
    | .inFlight  => countBufSq s.sq b = 0 ∧ countBufSq s.inFlight b = 1 ∧ countBufCq s.cq b = 0
    | .completed => countBufSq s.sq b = 0 ∧ countBufSq s.inFlight b = 0 ∧ countBufCq s.cq b = 1
    | .reclaimed => countBufSq s.sq b = 0 ∧ countBufSq s.inFlight b = 0 ∧ countBufCq s.cq b = 0
  fd_closed_clean : ∀ f : Fin numFds, s.fd f = .closed →
    countFdSq s.sq f = 0 ∧ countFdSq s.inFlight f = 0 ∧ countFdCq s.cq f = 0
  sq_chain_lt : ∀ e ∈ s.sq, e.chainId < s.nextChainId
  inFlight_chain_lt : ∀ e ∈ s.inFlight, e.chainId < s.nextChainId
  chain_fresh : ∀ c, s.nextChainId ≤ c → s.chainFailed c = false
  cpu_safe : ∀ b, s.lastCpuBuf = some b → s.buf b = .owned ∨ s.buf b = .reclaimed

private theorem updFun_if_other {α β : Type} [DecidableEq α] (cond : Bool)
    (f : α → β) (k x : α) (v : β) (hne : x ≠ k) :
    (if cond then updFun f k v else f) x = f x := by
  cases cond <;> simp [updFun, hne]

private theorem u32_sub_add_len {h t : UInt32} {len k cap : Nat}
    (hcap : cap < UInt32.size) (hptrs : (t - h).toNat = len) (hfit : len + k ≤ cap) :
    ((t + UInt32.ofNat k) - h).toNat = len + k := by
  have hh : h.toNat < 2 ^ 32 := h.toNat_lt
  have ht : t.toNat < 2 ^ 32 := t.toNat_lt
  change cap < 2 ^ 32 at hcap
  simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat'] at hptrs ⊢
  omega

private theorem u32_sub_inc_head {h t : UInt32} {len : Nat}
    (hlen : len + 1 < UInt32.size) (hptrs : (t - h).toNat = len + 1) :
    (t - (h + 1)).toNat = len := by
  have hh : h.toNat < 2 ^ 32 := h.toNat_lt
  have ht : t.toNat < 2 ^ 32 := t.toNat_lt
  change len + 1 < 2 ^ 32 at hlen
  simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat] at hptrs ⊢
  omega

private theorem buf_state_from_sq {numBufs numFds sqCap cqCap : Nat}
    {s : RingState numBufs numFds sqCap cqCap} (hw : Wf s)
    {b : Fin numBufs} (h : countBufSq s.sq b ≥ 1) : s.buf b = .sqQueued := by
  have hb := hw.buf_inv b
  cases hst : s.buf b <;> simp only [hst] at hb <;> first | rfl | (rcases hb with ⟨h1, _, _⟩; omega)

private theorem buf_state_from_inFlight {numBufs numFds sqCap cqCap : Nat}
    {s : RingState numBufs numFds sqCap cqCap} (hw : Wf s)
    {b : Fin numBufs} (h : countBufSq s.inFlight b ≥ 1) : s.buf b = .inFlight := by
  have hb := hw.buf_inv b
  cases hst : s.buf b <;> simp only [hst] at hb <;> first | rfl | (rcases hb with ⟨_, h2, _⟩; omega)

private theorem buf_state_from_cq {numBufs numFds sqCap cqCap : Nat}
    {s : RingState numBufs numFds sqCap cqCap} (hw : Wf s)
    {b : Fin numBufs} (h : countBufCq s.cq b ≥ 1) : s.buf b = .completed := by
  have hb := hw.buf_inv b
  cases hst : s.buf b <;> simp only [hst] at hb <;> first | rfl | (rcases hb with ⟨_, _, h3⟩; omega)

@[simp] private theorem countBufSq_nil {numBufs numFds : Nat} (b : Fin numBufs) :
    countBufSq ([] : List (SqEntry numBufs numFds)) b = 0 := rfl

@[simp] private theorem countBufSq_cons {numBufs numFds : Nat}
    (e : SqEntry numBufs numFds) (xs : List (SqEntry numBufs numFds)) (b : Fin numBufs) :
    countBufSq (e :: xs) b = countBufSq xs b + (if e.buf == some b then 1 else 0) := by
  simp only [countBufSq, List.countP_cons]

@[simp] private theorem countBufSq_append {numBufs numFds : Nat}
    (xs ys : List (SqEntry numBufs numFds)) (b : Fin numBufs) :
    countBufSq (xs ++ ys) b = countBufSq xs b + countBufSq ys b :=
  List.countP_append

@[simp] private theorem countBufCq_nil {numBufs numFds : Nat} (b : Fin numBufs) :
    countBufCq ([] : List (CqEntry numBufs numFds)) b = 0 := rfl

@[simp] private theorem countBufCq_cons {numBufs numFds : Nat}
    (e : CqEntry numBufs numFds) (xs : List (CqEntry numBufs numFds)) (b : Fin numBufs) :
    countBufCq (e :: xs) b = countBufCq xs b + (if e.buf == some b then 1 else 0) := by
  simp only [countBufCq, List.countP_cons]

@[simp] private theorem countBufCq_append {numBufs numFds : Nat}
    (xs ys : List (CqEntry numBufs numFds)) (b : Fin numBufs) :
    countBufCq (xs ++ ys) b = countBufCq xs b + countBufCq ys b :=
  List.countP_append

@[simp] private theorem countFdSq_nil {numBufs numFds : Nat} (f : Fin numFds) :
    countFdSq ([] : List (SqEntry numBufs numFds)) f = 0 := rfl

@[simp] private theorem countFdSq_cons {numBufs numFds : Nat}
    (e : SqEntry numBufs numFds) (xs : List (SqEntry numBufs numFds)) (f : Fin numFds) :
    countFdSq (e :: xs) f = countFdSq xs f + (if e.fd == some f then 1 else 0) := by
  simp only [countFdSq, List.countP_cons]

@[simp] private theorem countFdSq_append {numBufs numFds : Nat}
    (xs ys : List (SqEntry numBufs numFds)) (f : Fin numFds) :
    countFdSq (xs ++ ys) f = countFdSq xs f + countFdSq ys f :=
  List.countP_append

@[simp] private theorem countFdCq_nil {numBufs numFds : Nat} (f : Fin numFds) :
    countFdCq ([] : List (CqEntry numBufs numFds)) f = 0 := rfl

@[simp] private theorem countFdCq_cons {numBufs numFds : Nat}
    (e : CqEntry numBufs numFds) (xs : List (CqEntry numBufs numFds)) (f : Fin numFds) :
    countFdCq (e :: xs) f = countFdCq xs f + (if e.fd == some f then 1 else 0) := by
  simp only [countFdCq, List.countP_cons]

@[simp] private theorem countFdCq_append {numBufs numFds : Nat}
    (xs ys : List (CqEntry numBufs numFds)) (f : Fin numFds) :
    countFdCq (xs ++ ys) f = countFdCq xs f + countFdCq ys f :=
  List.countP_append

/-- Theorem 1a: The initial ring state is well-formed for any bounded ring capacities. -/
theorem wf_init {numBufs numFds sqCap cqCap : Nat}
    (hsq : sqCap < UInt32.size) (hcq : cqCap < UInt32.size) :
    Wf (initState numBufs numFds sqCap cqCap) where
  sqCap_lt := hsq
  cqCap_lt := hcq
  sq_len_le := by simp [initState]
  cq_len_le := by simp [initState]
  sq_ptrs := by simp [initState]
  cq_ptrs := by simp [initState]
  buf_inv := fun _ => by simp [initState]
  fd_closed_clean := fun _ _ => by simp [initState]
  sq_chain_lt := fun _ h => by simp [initState] at h
  inFlight_chain_lt := fun _ h => by simp [initState] at h
  chain_fresh := fun _ _ => rfl
  cpu_safe := fun _ h => by simp [initState] at h

/-- Theorem 1b: Every accepted proactor transition preserves `Wf`. -/
theorem wf_step {numBufs numFds sqCap cqCap : Nat}
    {s s' : RingState numBufs numFds sqCap cqCap} {a : RingAction numBufs numFds}
    (hw : Wf s) (hstep : step s a = some s') : Wf s' := by
  cases a with
  | openFd f =>
    simp only [step, openFd] at hstep
    split at hstep
    · injection hstep with hs'; subst hs'
      refine ⟨hw.sqCap_lt, hw.cqCap_lt, hw.sq_len_le, hw.cq_len_le, hw.sq_ptrs, hw.cq_ptrs,
        hw.buf_inv, ?_, hw.sq_chain_lt, hw.inFlight_chain_lt, hw.chain_fresh,
        fun _ h => by simp at h⟩
      intro f' hf'
      by_cases hfe : f' = f
      · subst hfe; simp at hf'
      · simp [updFun_other _ _ hfe] at hf'
        exact hw.fd_closed_clean f' hf'
    · contradiction
  | submitSingleIo op f b reqLen =>
    simp only [step, submitSingleIo] at hstep
    split at hstep
    · rename_i hcond
      rcases hcond with ⟨hb_own, hf_open, hsq_lt⟩
      injection hstep with hs'; subst hs'
      refine ⟨hw.sqCap_lt, hw.cqCap_lt, by simp; omega, hw.cq_len_le, ?_, hw.cq_ptrs,
        ?_, ?_, ?_, fun e he => Nat.lt_succ_of_lt (hw.inFlight_chain_lt e he),
        fun c hc => hw.chain_fresh c (by dsimp at hc; omega), fun _ h => by simp at h⟩
      · simpa [List.length_append] using
          u32_sub_add_len hw.sqCap_lt hw.sq_ptrs (k := 1) (by omega)
      · intro b'
        have hbi := hw.buf_inv b'
        by_cases hbe : b' = b
        · subst hbe
          simp only [hb_own] at hbi
          simp [hbi]
        · simpa [updFun_other _ _ hbe, Ne.symm hbe] using hbi
      · intro f' hf'
        have hfc := hw.fd_closed_clean f' hf'
        have hne : f' ≠ f := by intro h; subst h; rw [hf_open] at hf'; contradiction
        simp [Ne.symm hne, hfc]
      · intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact Nat.lt_succ_of_lt (hw.sq_chain_lt e he)
        · dsimp; omega
    · contradiction
  | submitOpenReadCloseChain f b reqLen lk =>
    simp only [step, submitOpenReadCloseChain] at hstep
    split at hstep
    · rename_i hcond
      rcases hcond with ⟨hb_own, hf_closed, hsq_fit⟩
      injection hstep with hs'; subst hs'
      refine ⟨hw.sqCap_lt, hw.cqCap_lt, by simp; omega, hw.cq_len_le, ?_, hw.cq_ptrs,
        ?_, ?_, ?_, fun e he => Nat.lt_succ_of_lt (hw.inFlight_chain_lt e he),
        fun c hc => hw.chain_fresh c (by dsimp at hc; omega), fun _ h => by simp at h⟩
      · simpa [List.length_append] using
          u32_sub_add_len hw.sqCap_lt hw.sq_ptrs (k := 3) (by omega)
      · intro b'
        have hbi := hw.buf_inv b'
        by_cases hbe : b' = b
        · subst hbe
          simp only [hb_own] at hbi
          simp [hbi]
        · simpa [updFun_other _ _ hbe, Ne.symm hbe] using hbi
      · intro f' hf'
        by_cases hfe : f' = f
        · subst hfe; simp at hf'
        · simp [updFun_other _ _ hfe] at hf'
          have hfc := hw.fd_closed_clean f' hf'
          simp [Ne.symm hfe, hfc]
      · intro e he
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with he | rfl | rfl | rfl
        · exact Nat.lt_succ_of_lt (hw.sq_chain_lt e he)
        · dsimp; omega
        · dsimp; omega
        · dsimp; omega
    · contradiction
  | submitClose f =>
    simp only [step, submitClose] at hstep
    split at hstep
    · rename_i hcond
      rcases hcond with ⟨hf_open, hsq_lt⟩
      injection hstep with hs'; subst hs'
      refine ⟨hw.sqCap_lt, hw.cqCap_lt, by simp; omega, hw.cq_len_le, ?_, hw.cq_ptrs,
        ?_, ?_, ?_, fun e he => Nat.lt_succ_of_lt (hw.inFlight_chain_lt e he),
        fun c hc => hw.chain_fresh c (by dsimp at hc; omega), fun _ h => by simp at h⟩
      · simpa [List.length_append] using
          u32_sub_add_len hw.sqCap_lt hw.sq_ptrs (k := 1) (by omega)
      · intro b'
        have hbi := hw.buf_inv b'
        simpa using hbi
      · intro f' hf'
        by_cases hfe : f' = f
        · subst hfe; simp at hf'
        · simp [updFun_other _ _ hfe] at hf'
          have hfc := hw.fd_closed_clean f' hf'
          simp [Ne.symm hfe, hfc]
      · intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact Nat.lt_succ_of_lt (hw.sq_chain_lt e he)
        · dsimp; omega
    · contradiction
  | kernelPickupSq =>
    simp only [step, kernelPickupSq] at hstep
    cases hsq : s.sq with
    | nil => simp [hsq] at hstep
    | cons e rest =>
      simp only [hsq] at hstep
      injection hstep with hs'; subst hs'
      have hlen_sq : s.sq.length = rest.length + 1 := by simp [hsq]
      have hsq_le := hw.sq_len_le
      have hsq_lt := hw.sqCap_lt
      have hptrs' : (s.sqTail - (s.sqHead + 1)).toNat = rest.length :=
        u32_sub_inc_head (by omega) (by rw [hw.sq_ptrs, hlen_sq])
      refine ⟨hw.sqCap_lt, hw.cqCap_lt, by dsimp; omega, hw.cq_len_le, hptrs', hw.cq_ptrs,
        ?_, ?_, ?_, ?_, hw.chain_fresh, fun _ h => by simp at h⟩
      · intro b'
        have hbi := hw.buf_inv b'
        cases heb : e.buf with
        | none =>
          have hsqc : countBufSq s.sq b' = countBufSq rest b' := by simp [hsq, heb]
          have hifc : countBufSq (s.inFlight ++ [e]) b' = countBufSq s.inFlight b' := by simp [heb]
          simpa [hsqc, hifc] using hbi
        | some b =>
          by_cases hbe : b' = b
          · subst hbe
            have hsqc : countBufSq s.sq b' = countBufSq rest b' + 1 := by simp [hsq, heb]
            have hst : s.buf b' = .sqQueued := buf_state_from_sq hw (by omega)
            simp only [hst] at hbi
            rcases hbi with ⟨h1, h2, h3⟩
            simp [heb, h2, h3]
            omega
          · have hsqc : countBufSq s.sq b' = countBufSq rest b' := by simp [hsq, heb, Ne.symm hbe]
            have hifc : countBufSq (s.inFlight ++ [e]) b' = countBufSq s.inFlight b' := by
              simp [heb, Ne.symm hbe]
            simpa [updFun_other _ _ hbe, hsqc, hifc] using hbi
      · intro f' hf'
        have hfc := hw.fd_closed_clean f' hf'
        have hsqc : countFdSq s.sq f' = countFdSq rest f' + (if e.fd == some f' then 1 else 0) := by
          simp [hsq]
        have hifc : countFdSq (s.inFlight ++ [e]) f' =
            countFdSq s.inFlight f' + (if e.fd == some f' then 1 else 0) := by simp
        dsimp
        omega
      · intro x hx
        exact hw.sq_chain_lt x (by simp [hsq, hx])
      · intro x hx
        dsimp at hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw.inFlight_chain_lt x hx
        · exact hw.sq_chain_lt x (by simp [hsq])
  | kernelComplete idx outcome =>
    simp only [step, kernelComplete] at hstep
    split at hstep
    · rename_i hcq_lt
      cases hsp : splitAtIdx s.inFlight idx with
      | none => simp [hsp] at hstep
      | some t =>
        rcases t with ⟨pre, e, post⟩
        simp only [hsp] at hstep
        split at hstep
        · contradiction
        · split at hstep
          · contradiction
          · have hif_eq : s.inFlight = pre ++ e :: post := splitAtIdx_eq hsp
            have he_lt : e.chainId < s.nextChainId :=
              hw.inFlight_chain_lt e (by rw [hif_eq]; simp)
            have hif_lt' : ∀ x ∈ pre ++ post, x.chainId < s.nextChainId := by
              intro x hx
              apply hw.inFlight_chain_lt x
              rw [hif_eq]
              simp only [List.mem_append, List.mem_cons] at hx ⊢
              rcases hx with hx | hx
              · exact Or.inl hx
              · exact Or.inr (Or.inr hx)
            have hcq_ptrs' : ((s.cqTail + 1) - s.cqHead).toNat = s.cq.length + 1 :=
              u32_sub_add_len hw.cqCap_lt hw.cq_ptrs (k := 1) (by omega)
            have hbuf_step : ∀ (res : Int) (b' : Fin numBufs),
                let buf' := match e.buf with | some b => updFun s.buf b .completed | none => s.buf
                let cq' := s.cq ++ [⟨e.op, e.buf, e.fd, res, e.reqLen, e.chainId⟩]
                match buf' b' with
                | .owned     => countBufSq s.sq b' = 0 ∧ countBufSq (pre ++ post) b' = 0 ∧ countBufCq cq' b' = 0
                | .sqQueued  => countBufSq s.sq b' = 1 ∧ countBufSq (pre ++ post) b' = 0 ∧ countBufCq cq' b' = 0
                | .inFlight  => countBufSq s.sq b' = 0 ∧ countBufSq (pre ++ post) b' = 1 ∧ countBufCq cq' b' = 0
                | .completed => countBufSq s.sq b' = 0 ∧ countBufSq (pre ++ post) b' = 0 ∧ countBufCq cq' b' = 1
                | .reclaimed => countBufSq s.sq b' = 0 ∧ countBufSq (pre ++ post) b' = 0 ∧ countBufCq cq' b' = 0 := by
              intro res b'
              have hbi := hw.buf_inv b'
              have hifc : countBufSq s.inFlight b' =
                  countBufSq (pre ++ post) b' + (if e.buf == some b' then 1 else 0) := by
                rw [hif_eq]; simp; omega
              cases heb : e.buf with
              | none =>
                have hcqc : countBufCq (s.cq ++ [⟨e.op, none, e.fd, res, e.reqLen, e.chainId⟩]) b' =
                    countBufCq s.cq b' := by simp
                simp [heb] at hifc
                simpa [hifc, hcqc] using hbi
              | some b =>
                by_cases hbe : b' = b
                · subst hbe
                  simp [heb] at hifc
                  have hst : s.buf b' = .inFlight := buf_state_from_inFlight hw (by omega)
                  simp only [hst] at hbi
                  rcases hbi with ⟨h1, h2, h3⟩
                  simp [h1, h3]
                  omega
                · simp [heb, Ne.symm hbe] at hifc
                  have hcqc : countBufCq (s.cq ++ [⟨e.op, some b, e.fd, res, e.reqLen, e.chainId⟩]) b' =
                      countBufCq s.cq b' := by simp [Ne.symm hbe]
                  simpa [updFun_other _ _ hbe, hifc, hcqc] using hbi
            have hfd_keep : ∀ (res : Int) (f' : Fin numFds), s.fd f' = .closed →
                countFdSq s.sq f' = 0 ∧ countFdSq (pre ++ post) f' = 0 ∧
                countFdCq (s.cq ++ [⟨e.op, e.buf, e.fd, res, e.reqLen, e.chainId⟩]) f' = 0 := by
              intro res f' hf'
              have hfc := hw.fd_closed_clean f' hf'
              have hifc : countFdSq s.inFlight f' =
                  countFdSq (pre ++ post) f' + (if e.fd == some f' then 1 else 0) := by
                rw [hif_eq]; simp; omega
              have hcqc : countFdCq (s.cq ++ [⟨e.op, e.buf, e.fd, res, e.reqLen, e.chainId⟩]) f' =
                  countFdCq s.cq f' + (if e.fd == some f' then 1 else 0) := by simp
              omega
            split at hstep
            · injection hstep with hs'; subst hs'
              refine ⟨hw.sqCap_lt, hw.cqCap_lt, hw.sq_len_le, by simp; omega, hw.sq_ptrs,
                by simpa [List.length_append] using hcq_ptrs',
                hbuf_step (-Int.ofNat ERRNO_ECANCELED), hfd_keep (-Int.ofNat ERRNO_ECANCELED),
                hw.sq_chain_lt, hif_lt', hw.chain_fresh, fun _ h => by simp at h⟩
            · injection hstep with hs'; subst hs'
              refine ⟨hw.sqCap_lt, hw.cqCap_lt, hw.sq_len_le, by simp; omega, hw.sq_ptrs,
                by simpa [List.length_append] using hcq_ptrs',
                hbuf_step _, ?_, hw.sq_chain_lt, hif_lt', ?_, fun _ h => by simp at h⟩
              · intro f' hf'
                apply hfd_keep _ f'
                cases hop : e.op <;> cases hfd : e.fd <;> simp [hop, hfd] at hf'
                all_goals try exact hf'
                · rename_i f0
                  by_cases hfe : f' = f0
                  · subst hfe
                    simp only [updFun_same] at hf'
                    split at hf' <;> contradiction
                  · simp [updFun_other _ _ hfe] at hf'; exact hf'
                · rename_i f0
                  by_cases hfe : f' = f0
                  · subst hfe; simp at hf'
                  · simp [updFun_other _ _ hfe] at hf'; exact hf'
              · intro c hc
                dsimp only at hc ⊢
                rw [updFun_if_other _ _ _ _ _ (by omega)]
                exact hw.chain_fresh c hc
    · contradiction
  | cpuReclaimCqe =>
    simp only [step, cpuReclaimCqe] at hstep
    cases hcq : s.cq with
    | nil => simp [hcq] at hstep
    | cons cqe rest =>
      simp only [hcq] at hstep
      injection hstep with hs'; subst hs'
      have hlen_cq : s.cq.length = rest.length + 1 := by simp [hcq]
      have hcq_le := hw.cq_len_le
      have hcq_lt := hw.cqCap_lt
      have hptrs' : (s.cqTail - (s.cqHead + 1)).toNat = rest.length :=
        u32_sub_inc_head (by omega) (by rw [hw.cq_ptrs, hlen_cq])
      refine ⟨hw.sqCap_lt, hw.cqCap_lt, hw.sq_len_le, by dsimp; omega, hw.sq_ptrs, hptrs',
        ?_, ?_, hw.sq_chain_lt, hw.inFlight_chain_lt, hw.chain_fresh, ?_⟩
      · intro b'
        have hbi := hw.buf_inv b'
        cases hcb : cqe.buf with
        | none =>
          have hcqc : countBufCq s.cq b' = countBufCq rest b' := by simp [hcq, hcb]
          simpa [hcqc] using hbi
        | some b =>
          by_cases hbe : b' = b
          · subst hbe
            have hcqc : countBufCq s.cq b' = countBufCq rest b' + 1 := by simp [hcq, hcb]
            have hst : s.buf b' = .completed := buf_state_from_cq hw (by omega)
            simp only [hst] at hbi
            rcases hbi with ⟨h1, h2, h3⟩
            simp [h1, h2]; omega
          · have hcqc : countBufCq s.cq b' = countBufCq rest b' := by simp [hcq, hcb, Ne.symm hbe]
            simpa [updFun_other _ _ hbe, hcqc] using hbi
      · intro f' hf'
        dsimp only at hf' ⊢
        have hsub : countFdCq rest f' ≤ countFdCq s.cq f' := by simp [hcq]
        cases hop : cqe.op with
        | closeDirect =>
          cases hfd : cqe.fd with
          | none =>
            simp only [hop, hfd] at hf'
            have hfc := hw.fd_closed_clean f' hf'
            exact ⟨hfc.1, hfc.2.1, by omega⟩
          | some f0 =>
            simp only [hop, hfd] at hf'
            split at hf'
            · rename_i hcl
              by_cases hfe : f' = f0
              · subst hfe; exact ⟨hcl.2.1, hcl.2.2.1, hcl.2.2.2⟩
              · simp [updFun_other _ _ hfe] at hf'
                have hfc := hw.fd_closed_clean f' hf'
                exact ⟨hfc.1, hfc.2.1, by omega⟩
            · have hfc := hw.fd_closed_clean f' hf'
              exact ⟨hfc.1, hfc.2.1, by omega⟩
        | nop | read | recv | send | openDirect | readFixed =>
          simp only [hop] at hf'
          have hfc := hw.fd_closed_clean f' hf'
          exact ⟨hfc.1, hfc.2.1, by omega⟩
      · intro b' hb'
        cases hcb : cqe.buf with
        | none => simp [hcb] at hb'
        | some b =>
          simp only [hcb, Option.some.injEq] at hb'
          subst hb'
          right; simp
  | cpuFinishReclaimed b =>
    simp only [step, cpuFinishReclaimed] at hstep
    split at hstep
    · rename_i hrec
      injection hstep with hs'; subst hs'
      refine ⟨hw.sqCap_lt, hw.cqCap_lt, hw.sq_len_le, hw.cq_len_le, hw.sq_ptrs, hw.cq_ptrs,
        ?_, hw.fd_closed_clean, hw.sq_chain_lt, hw.inFlight_chain_lt, hw.chain_fresh, ?_⟩
      · intro b'
        have hbi := hw.buf_inv b'
        by_cases hbe : b' = b
        · subst hbe; simp only [hrec] at hbi; simp [hbi]
        · simpa [updFun_other _ _ hbe] using hbi
      · intro b' hb'
        simp only [Option.some.injEq] at hb'
        subst hb'; left; simp
    · contradiction
  | cpuAccessBuf b =>
    simp only [step, cpuAccessBuf] at hstep
    split at hstep
    · rename_i hok
      injection hstep with hs'; subst hs'
      refine ⟨hw.sqCap_lt, hw.cqCap_lt, hw.sq_len_le, hw.cq_len_le, hw.sq_ptrs, hw.cq_ptrs,
        hw.buf_inv, hw.fd_closed_clean, hw.sq_chain_lt, hw.inFlight_chain_lt, hw.chain_fresh, ?_⟩
      intro b' hb'
      simp only [Option.some.injEq] at hb'
      subst hb'; exact hok
    · contradiction

/-- Theorem 1c: Inductive invariant preservation over arbitrary unbounded traces. -/
theorem wf_trace {numBufs numFds sqCap cqCap : Nat}
    {s s' : RingState numBufs numFds sqCap cqCap} (hw : Wf s) (tr : RingTrace numBufs numFds)
    (hrun : runTrace s tr = some s') : Wf s' := by
  induction tr generalizing s with
  | nil =>
    simp only [runTrace, Option.some.injEq] at hrun
    exact hrun ▸ hw
  | cons a rest ih =>
    simp only [runTrace] at hrun
    cases hs : step s a with
    | none => simp [hs] at hrun
    | some s1 =>
      simp only [hs] at hrun
      exact ih (wf_step hw hs) hrun

/-! ## 6. Core Safety, Conservation, and Link-Semantics Theorems -/

/-- Theorem 2: CPU access to slot `b` is impossible whenever the kernel owns `b`
    (`sqQueued` or `inFlight`), and `lastCpuBuf` never names a kernel-owned slot. -/
theorem no_cpu_access_while_kernel_owned {numBufs numFds sqCap cqCap : Nat}
    {s : RingState numBufs numFds sqCap cqCap} (hw : Wf s) (b : Fin numBufs)
    (hk : s.buf b = .sqQueued ∨ s.buf b = .inFlight) :
    step s (.cpuAccessBuf b) = none ∧ s.lastCpuBuf ≠ some b := by
  constructor
  · rcases hk with h | h <;> simp [step, cpuAccessBuf, h]
  · intro hl
    have hsafe := hw.cpu_safe b hl
    rcases hk with h | h <;> rcases hsafe with h' | h' <;> rw [h] at h' <;> contradiction

private theorem countBuf_partition_list {n : Nat} (f : Fin n → BufState) (xs : List (Fin n)) :
    xs.countP (fun b => f b == .owned) +
    xs.countP (fun b => f b == .sqQueued) +
    xs.countP (fun b => f b == .inFlight) +
    xs.countP (fun b => f b == .completed) +
    xs.countP (fun b => f b == .reclaimed) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons]
    cases f x <;> simp at ih ⊢ <;> omega

/-- Theorem 3a: Exact buffer conservation — the 5 disjoint ownership buckets partition
    all `numBufs` slots with zero leaks across any unbounded pool size. -/
theorem buffer_conservation {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap) :
    countBufState s.buf .owned +
    countBufState s.buf .sqQueued +
    countBufState s.buf .inFlight +
    countBufState s.buf .completed +
    countBufState s.buf .reclaimed = numBufs := by
  unfold countBufState
  simpa [List.length_finRange] using countBuf_partition_list s.buf (List.finRange numBufs)

private theorem countFd_partition_list {n : Nat} (f : Fin n → FdState) (xs : List (Fin n)) :
    xs.countP (fun d => f d == .closed) +
    xs.countP (fun d => f d == .opening) +
    xs.countP (fun d => f d == .open) +
    xs.countP (fun d => f d == .closing) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons]
    cases f x <;> simp at ih ⊢ <;> omega

/-- Theorem 3b: Exact direct-descriptor slot conservation across the 4 `FdState` buckets. -/
theorem fd_conservation {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap) :
    countFdState s.fd .closed +
    countFdState s.fd .opening +
    countFdState s.fd .open +
    countFdState s.fd .closing = numFds := by
  unfold countFdState
  simpa [List.length_finRange] using countFd_partition_list s.fd (List.finRange numFds)

/-- Theorem 4a: No double submit — any non-owned buffer is rejected by both single-SQE
    and chained submissions, and every buffer appears at most once across all rings. -/
theorem no_double_submit {numBufs numFds sqCap cqCap : Nat}
    {s : RingState numBufs numFds sqCap cqCap} (hw : Wf s) (b : Fin numBufs) :
    (countBufSq s.sq b + countBufSq s.inFlight b + countBufCq s.cq b ≤ 1) ∧
    (s.buf b ≠ .owned →
      (∀ op f reqLen, step s (.submitSingleIo op f b reqLen) = none) ∧
      (∀ f reqLen lk, step s (.submitOpenReadCloseChain f b reqLen lk) = none)) := by
  constructor
  · have hbi := hw.buf_inv b
    cases hst : s.buf b <;> simp only [hst] at hbi <;> rcases hbi with ⟨h1, h2, h3⟩ <;> omega
  · intro hne
    exact ⟨fun op f reqLen => by simp [step, submitSingleIo, hne],
           fun f reqLen lk => by simp [step, submitOpenReadCloseChain, hne]⟩

/-- Theorem 4b: No double reclaim — once a buffer is `reclaimed` or `owned`, zero CQEs
    in `s.cq` reference it, and `cpuFinishReclaimed` rejects any non-reclaimed slot. -/
theorem no_double_reclaim {numBufs numFds sqCap cqCap : Nat}
    {s : RingState numBufs numFds sqCap cqCap} (hw : Wf s) (b : Fin numBufs) :
    ((s.buf b = .reclaimed ∨ s.buf b = .owned) → countBufCq s.cq b = 0) ∧
    (s.buf b ≠ .reclaimed → step s (.cpuFinishReclaimed b) = none) := by
  constructor
  · intro h
    have hbi := hw.buf_inv b
    rcases h with h | h <;> simp only [h] at hbi <;> exact hbi.2.2
  · intro hne
    simp [step, cpuFinishReclaimed, hne]

/-- Theorem 4c: No direct descriptor slot reuse before close — any non-closed slot
    rejects both new 3-SQE chains and `openFd`. -/
theorem no_fd_slot_reuse_before_close {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap) (f : Fin numFds) (hne : s.fd f ≠ .closed) :
    (∀ b reqLen lk, step s (.submitOpenReadCloseChain f b reqLen lk) = none) ∧
    step s (.openFd f) = none :=
  ⟨fun b reqLen lk => by simp [step, submitOpenReadCloseChain, hne],
   by simp [step, openFd, hne]⟩

/-- Theorem 7: Deadlock-freedom — draining the CQ never requires SQ space, even when
    the SQ is completely full (`s.sq.length = sqCap`). -/
theorem reclaim_never_needs_sq_space {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap) (hne : s.cq ≠ []) :
    (step s .cpuReclaimCqe).isSome = true := by
  cases hcq : s.cq with
  | nil => exact absurd hcq hne
  | cons cqe rest => simp [step, cpuReclaimCqe, hcq]

/-! ## 7. `IOSQE_IO_HARDLINK` vs `IOSQE_IO_LINK` on Short Reads -/

/-- The 3-SQE `OPENAT_DIRECT -> READ_FIXED -> CLOSE_DIRECT` execution up to all 3 CQEs
    posted (before CPU reclaim), parameterized by `readLink` and `shortLen`. -/
def shortReadUntilCqes {numBufs numFds : Nat}
    (f : Fin numFds) (b : Fin numBufs) (reqLen shortLen : Nat) (readLink : LinkKind) :
    RingTrace numBufs numFds :=
  [ .submitOpenReadCloseChain f b reqLen readLink,
    .kernelPickupSq,
    .kernelPickupSq,
    .kernelPickupSq,
    .kernelComplete 0 .ok,
    .kernelComplete 0 (.shortRead shortLen),
    .kernelComplete 0 .ok ]

/-- Full trace: submit chain, kernel executes with short read, CPU reclaims all 3 CQEs
    and finishes the reclaimed buffer. -/
def shortReadFullTrace {numBufs numFds : Nat}
    (f : Fin numFds) (b : Fin numBufs) (reqLen shortLen : Nat) (readLink : LinkKind) :
    RingTrace numBufs numFds :=
  shortReadUntilCqes f b reqLen shortLen readLink ++
  [ .cpuReclaimCqe,
    .cpuReclaimCqe,
    .cpuReclaimCqe,
    .cpuFinishReclaimed b ]

/-- Trace where `OPENAT_DIRECT` fails with `-ENOENT`, exercising soft-link cancellation
    of `READ_FIXED` and `CLOSE_DIRECT` while keeping the slot clean. -/
def openEnoentFullTrace {numBufs numFds : Nat}
    (f : Fin numFds) (b : Fin numBufs) (reqLen : Nat) :
    RingTrace numBufs numFds :=
  [ .submitOpenReadCloseChain f b reqLen .hardLink,
    .kernelPickupSq,
    .kernelPickupSq,
    .kernelPickupSq,
    .kernelComplete 0 (.err ERRNO_ENOENT),
    .kernelComplete 0 .ok,
    .kernelComplete 0 .ok,
    .cpuReclaimCqe,
    .cpuReclaimCqe,
    .cpuReclaimCqe,
    .cpuFinishReclaimed b ]

private theorem runTrace_append {numBufs numFds sqCap cqCap : Nat}
    (s : RingState numBufs numFds sqCap cqCap) (xs ys : RingTrace numBufs numFds) :
    runTrace s (xs ++ ys) =
      match runTrace s xs with
      | none => none
      | some s' => runTrace s' ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, runTrace]
    cases step s a with
    | none => rfl
    | some s1 => exact ih s1

/-- Theorem 6a: With `IOSQE_IO_HARDLINK` on `READ_FIXED -> CLOSE_DIRECT`, a short read
    (`shortLen < reqLen`, e.g., 40 B into a 4096 B buffer) STILL executes `CLOSE_DIRECT`
    with `res = 0`, returning `fd f` cleanly to `.closed` and `buf b` to `.owned`. -/
theorem hardlink_closes_on_short_read {numBufs numFds sqCap cqCap : Nat}
    (hsq : 3 ≤ sqCap) (hcq : 3 ≤ cqCap)
    (f : Fin numFds) (b : Fin numBufs) {reqLen shortLen : Nat} (hshort : shortLen < reqLen) :
    ∃ sMid sFinal,
      runTrace (initState numBufs numFds sqCap cqCap)
        (shortReadUntilCqes f b reqLen shortLen .hardLink) = some sMid ∧
      sMid.cq.map (·.res) = [0, Int.ofNat shortLen, 0] ∧
      sMid.fd f = .closing ∧
      runTrace (initState numBufs numFds sqCap cqCap)
        (shortReadFullTrace f b reqLen shortLen .hardLink) = some sFinal ∧
      sFinal.fd f = .closed ∧
      sFinal.buf b = .owned ∧
      sFinal.sq = [] ∧ sFinal.inFlight = [] ∧ sFinal.cq = [] := by
  have h1 : 3 ≤ sqCap := hsq
  have h2 : 0 < cqCap := by omega
  have h3 : 1 < cqCap := by omega
  have h4 : 2 < cqCap := by omega
  have hMid : ∃ sMid,
      runTrace (initState numBufs numFds sqCap cqCap)
        (shortReadUntilCqes f b reqLen shortLen .hardLink) = some sMid ∧
      sMid.cq = [⟨.openDirect, none, some f, 0, 0, 0⟩,
                 ⟨.readFixed, some b, some f, Int.ofNat shortLen, reqLen, 0⟩,
                 ⟨.closeDirect, none, some f, 0, 0, 0⟩] ∧
      sMid.fd f = .closing ∧
      sMid.buf b = .completed ∧
      sMid.sq = [] ∧ sMid.inFlight = [] := by
    simp [shortReadUntilCqes, runTrace, step, initState,
      submitOpenReadCloseChain, kernelPickupSq, kernelComplete, splitAtIdx,
      outcomeValid, outcomeResult, h1, h2, h3, h4, hshort]
  rcases hMid with ⟨sMid, hMidEq, hMidCq, hMidFd, hMidBuf, hMidSq, hMidIf⟩
  have hFinal : ∃ sFinal,
      runTrace sMid [.cpuReclaimCqe, .cpuReclaimCqe, .cpuReclaimCqe, .cpuFinishReclaimed b] =
        some sFinal ∧
      sFinal.fd f = .closed ∧
      sFinal.buf b = .owned ∧
      sFinal.sq = [] ∧ sFinal.inFlight = [] ∧ sFinal.cq = [] := by
    simp [runTrace, step, cpuReclaimCqe, cpuFinishReclaimed,
      hMidCq, hMidFd, hMidSq, hMidIf]
  rcases hFinal with ⟨sFinal, hFinEq, hFinFd, hFinBuf, hFinSq, hFinIf, hFinCq⟩
  refine ⟨sMid, sFinal, hMidEq, by simp [hMidCq], hMidFd, ?_, hFinFd, hFinBuf, hFinSq, hFinIf, hFinCq⟩
  rw [shortReadFullTrace, runTrace_append, hMidEq]
  exact hFinEq

/-- Theorem 6b: With `IOSQE_IO_LINK` (soft link) on `READ_FIXED -> CLOSE_DIRECT`,
    a short read (`shortLen < reqLen`) CANCELS `CLOSE_DIRECT` with `-ECANCELED` (`-125`),
    leaving the direct descriptor slot `fd f` stuck `.open` (leaked, NOT `.closed`) even
    after all 3 CQEs are drained! -/
theorem softlink_short_read_cancels_close {numBufs numFds sqCap cqCap : Nat}
    (hsq : 3 ≤ sqCap) (hcq : 3 ≤ cqCap)
    (f : Fin numFds) (b : Fin numBufs) {reqLen shortLen : Nat} (hshort : shortLen < reqLen) :
    ∃ sMid sFinal,
      runTrace (initState numBufs numFds sqCap cqCap)
        (shortReadUntilCqes f b reqLen shortLen .softLink) = some sMid ∧
      sMid.cq.map (·.res) = [0, Int.ofNat shortLen, -Int.ofNat ERRNO_ECANCELED] ∧
      sMid.fd f = .open ∧
      runTrace (initState numBufs numFds sqCap cqCap)
        (shortReadFullTrace f b reqLen shortLen .softLink) = some sFinal ∧
      sFinal.fd f = .open ∧
      sFinal.fd f ≠ .closed ∧
      sFinal.buf b = .owned := by
  have h1 : 3 ≤ sqCap := hsq
  have h2 : 0 < cqCap := by omega
  have h3 : 1 < cqCap := by omega
  have h4 : 2 < cqCap := by omega
  have hMid : ∃ sMid,
      runTrace (initState numBufs numFds sqCap cqCap)
        (shortReadUntilCqes f b reqLen shortLen .softLink) = some sMid ∧
      sMid.cq = [⟨.openDirect, none, some f, 0, 0, 0⟩,
                 ⟨.readFixed, some b, some f, Int.ofNat shortLen, reqLen, 0⟩,
                 ⟨.closeDirect, none, some f, -Int.ofNat ERRNO_ECANCELED, 0, 0⟩] ∧
      sMid.fd f = .open ∧
      sMid.buf b = .completed ∧
      sMid.sq = [] ∧ sMid.inFlight = [] := by
    simp [shortReadUntilCqes, runTrace, step, initState,
      submitOpenReadCloseChain, kernelPickupSq, kernelComplete, splitAtIdx,
      outcomeValid, outcomeResult, h1, h2, h3, h4, hshort]
  rcases hMid with ⟨sMid, hMidEq, hMidCq, hMidFd, hMidBuf, hMidSq, hMidIf⟩
  have hFinal : ∃ sFinal,
      runTrace sMid [.cpuReclaimCqe, .cpuReclaimCqe, .cpuReclaimCqe, .cpuFinishReclaimed b] =
        some sFinal ∧
      sFinal.fd f = .open ∧
      sFinal.buf b = .owned := by
    simp [runTrace, step, cpuReclaimCqe, cpuFinishReclaimed,
      hMidCq, hMidFd, hMidSq, hMidIf]
  rcases hFinal with ⟨sFinal, hFinEq, hFinFd, hFinBuf⟩
  refine ⟨sMid, sFinal, hMidEq, by simp [hMidCq], hMidFd, ?_, hFinFd, by rw [hFinFd]; decide, hFinBuf⟩
  rw [shortReadFullTrace, runTrace_append, hMidEq]
  exact hFinEq

/-- Theorem 6c: When `OPENAT_DIRECT` fails with `-ENOENT` in a hard-linked chain
    (`OPENAT [softLink] -> READ_FIXED [hardLink] -> CLOSE_DIRECT`), both `READ_FIXED`
    and `CLOSE_DIRECT` are canceled with `-ECANCELED` and both `fd f` and `buf b` are
    cleanly returned to `.closed` and `.owned` with zero slot leak. -/
theorem open_enoent_cancels_chain_cleanly {numBufs numFds sqCap cqCap : Nat}
    (hsq : 3 ≤ sqCap) (hcq : 3 ≤ cqCap)
    (f : Fin numFds) (b : Fin numBufs) (reqLen : Nat) :
    ∃ sFinal,
      runTrace (initState numBufs numFds sqCap cqCap)
        (openEnoentFullTrace f b reqLen) = some sFinal ∧
      sFinal.fd f = .closed ∧
      sFinal.buf b = .owned ∧
      sFinal.sq = [] ∧ sFinal.inFlight = [] ∧ sFinal.cq = [] := by
  have h1 : 3 ≤ sqCap := hsq
  have h2 : 0 < cqCap := by omega
  have h3 : 1 < cqCap := by omega
  have h4 : 2 < cqCap := by omega
  have hPre : openEnoentFullTrace f b reqLen =
      [ .submitOpenReadCloseChain f b reqLen .hardLink,
        .kernelPickupSq, .kernelPickupSq, .kernelPickupSq,
        .kernelComplete 0 (.err ERRNO_ENOENT),
        .kernelComplete 0 .ok,
        .kernelComplete 0 .ok ] ++
      [ .cpuReclaimCqe, .cpuReclaimCqe, .cpuReclaimCqe, .cpuFinishReclaimed b ] := rfl
  have hMid : ∃ sMid,
      runTrace (initState numBufs numFds sqCap cqCap)
        [ .submitOpenReadCloseChain f b reqLen .hardLink,
          .kernelPickupSq, .kernelPickupSq, .kernelPickupSq,
          .kernelComplete 0 (.err ERRNO_ENOENT),
          .kernelComplete 0 .ok,
          .kernelComplete 0 .ok ] = some sMid ∧
      sMid.cq = [⟨.openDirect, none, some f, -Int.ofNat ERRNO_ENOENT, 0, 0⟩,
                 ⟨.readFixed, some b, some f, -Int.ofNat ERRNO_ECANCELED, reqLen, 0⟩,
                 ⟨.closeDirect, none, some f, -Int.ofNat ERRNO_ECANCELED, 0, 0⟩] ∧
      sMid.fd f = .closing ∧
      sMid.buf b = .completed ∧
      sMid.sq = [] ∧ sMid.inFlight = [] := by
    simp [runTrace, step, initState, submitOpenReadCloseChain, kernelPickupSq,
      kernelComplete, splitAtIdx, outcomeValid, outcomeResult, ERRNO_ENOENT, h1, h2, h3, h4]
  rcases hMid with ⟨sMid, hMidEq, hMidCq, hMidFd, hMidBuf, hMidSq, hMidIf⟩
  have hFinal : ∃ sFinal,
      runTrace sMid [.cpuReclaimCqe, .cpuReclaimCqe, .cpuReclaimCqe, .cpuFinishReclaimed b] =
        some sFinal ∧
      sFinal.fd f = .closed ∧
      sFinal.buf b = .owned ∧
      sFinal.sq = [] ∧ sFinal.inFlight = [] ∧ sFinal.cq = [] := by
    simp [runTrace, step, cpuReclaimCqe, cpuFinishReclaimed,
      hMidCq, hMidFd, hMidSq, hMidIf]
  rcases hFinal with ⟨sFinal, hFinEq, hFinFd, hFinBuf, hFinSq, hFinIf, hFinCq⟩
  refine ⟨sFinal, ?_, hFinFd, hFinBuf, hFinSq, hFinIf, hFinCq⟩
  rw [hPre, runTrace_append, hMidEq]
  exact hFinEq

end MallowCert.Core.IoRing
