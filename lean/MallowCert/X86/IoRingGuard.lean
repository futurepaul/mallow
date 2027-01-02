import MallowCert.Core.IoRingGuard
import MallowCert.X86.Guard

/-! Concrete x86-64 machine-byte `io_uring` guard verifier over `0x0F 0x05` (`syscall`).

    Reuses `X86.Guard`'s 128-byte procedure slot ABI (`0x400000 + index * 128`),
    loader-isolated private state page (`0x410000`), and `Object.encodeMachInsnBytes`
    with ZERO extension to `MachInsn`.

    Private BSS layout at `0x410000` (4096 bytes, loader-isolated):
      - `0x410000` (w64): `ringFd` — loader-owned `io_uring` fd
      - `0x410008` (w32): `sqArmed` — 0 when SQ is idle, 1 when a 3-SQE chain is staged
      - `0x410010 + 16*b` (w32): `bufState[b]` (`0=owned, 1=sqQueued, 2=inFlight, 4=reclaimed`)
      - `0x410014 + 16*b` (w32): `linkTag[b]` (`0=none, 0x08=IOSQE_IO_HARDLINK`)
      - `0x410018 + 16*b` (w32): `cqeReady[b]` (`0=not head CQE, 1+f=head 3 CQEs ready for (b, f)`)
      - `0x410410 + 4*f`  (w32): `fdState[f]` (`0=closed, 1=opening, 2=open, 3=closing`)

    Every procedure's raw `.text` bytes are disassembled and round-trip re-encoded
    against `encodeMachInsnBytes` + `0x0F 0x05`. Any single-byte mutation of an
    opcode, immediate, RIP-relative BSS offset, or branch target is rejected. -/
namespace MallowCert.X86.IoRingGuard

open MallowCert.Core.IoRing
open MallowCert.Core.IoRingGuard
open MallowCert.Core.Guard (Args eperm negative arg)
open MallowCert.X86.Guard (GuardProc entry Registers wr arguments)

/-! ## 1. Private BSS Offsets & Instruction Set (Zero Extension to `MachInsn`) -/

def BSS_BASE : Nat := 0x410000
def BSS_SIZE : Nat := 0x1000
def MAX_SLOTS : Nat := 64

def OFF_RING_FD : UInt32 := 0
def OFF_SQ_ARMED : UInt32 := 8
def offBufState (b : Nat) : UInt32 := (16 + 16 * b).toUInt32
def offLinkTag (b : Nat) : UInt32 := (20 + 16 * b).toUInt32
def offCqeReady (b : Nat) : UInt32 := (24 + 16 * b).toUInt32
def offFdState (f : Nat) : UInt32 := (1040 + 4 * f).toUInt32

inductive IoRingInsn where
  | loadBss32 (off : UInt32)
  | loadRingFd (off : UInt32)
  | storeBss32 (off : UInt32) (k : UInt32)
  | mov (reg : Reg) (k : Option UInt32)
  | cmpEax (k : UInt32)
  | cmpEdi (k : UInt32)
  | cmpResult (k : UInt32)
  | je (skip : Nat)
  | jne (skip : Nat)
  | js (skip : Nat)
  | nop | reject | ret | syscall
  deriving DecidableEq, Repr

private def bss (width : Width) (off : UInt32) : Mach.Mem :=
  ⟨⟨none, none, 1, off.toUInt64.toInt64, some 0⟩, width⟩

/-- Canonical x86-64 encoding reusing `Object.encodeMachInsnBytes` + `0F 05` `syscall`. -/
def IoRingInsn.encoding : IoRingInsn → Option Encoding
  | .syscall => some { bytes := ⟨#[0x0f, 0x05]⟩ }
  | .loadBss32 off => encodeMachInsnBytes 0 (.loadMem .w32 .rax (bss .w32 off))
  | .loadRingFd off => encodeMachInsnBytes 0 (.loadMem .w64 .rdi (bss .w64 off))
  | .storeBss32 off k => encodeMachInsnBytes 0 (.storeImm .w32 (bss .w32 off) k.toUInt64.toInt64)
  | .mov reg none => encodeMachInsnBytes 0 (.movReg .w64 reg reg)
  | .mov reg (some k) => encodeMachInsnBytes 0 (.movImm .w32 reg k.toUInt64.toInt64)
  | .cmpEax k => encodeMachInsnBytes 0 (.cmpImm .w32 .rax k.toUInt64.toInt64)
  | .cmpEdi k => encodeMachInsnBytes 0 (.cmpImm .w32 .rdi k.toUInt64.toInt64)
  | .cmpResult k => encodeMachInsnBytes 0 (.cmpImm .w64 .rax k.toUInt64.toInt64)
  | .je n => encodeMachInsnBytes 0 (.jcc .eq n.toUInt32)
  | .jne n => encodeMachInsnBytes 0 (.jcc .ne n.toUInt32)
  | .js n => encodeMachInsnBytes 0 (.jcc .sign n.toUInt32)
  | .reject => encodeMachInsnBytes 0 (.movImm .w64 .rax (-1))
  | .nop => encodeMachInsnBytes 0 .nop
  | .ret => encodeMachInsnBytes 0 .ret

private def patch (b : ByteArray) (pos n : Nat) : ByteArray :=
  le (b.extract 0 pos) 4 n.toUInt64 ++ b.extract (pos + 4) b.size

private def relocate (pc : Nat) (e : Encoding) (rest : List Encoding) : Option ByteArray := do
  let stop := pc + e.bytes.size
  if let some f := e.fixup then
    let .global 0 := f.target | failure
    let addr := (BSS_BASE : Int) + f.addend
    guard (stop ≤ addr && addr < 0x80000000 && f.offset + 4 ≤ e.bytes.size)
    return patch e.bytes f.offset (addr.toNat - stop)
  if let some n := e.branch then
    guard (n < rest.length)
    return patch e.bytes (e.bytes.size - 4) (((rest.take n).map (·.bytes.size)).sum)
  return e.bytes

private def flatten (pc : Nat) : List Encoding → Option (List UInt8)
  | [] => some []
  | e :: es => do
    let b ← relocate pc e es
    return b.data.toList ++ (← flatten (pc + b.size) es)

def encodeIoRingGuard (index : Nat) (insns : List IoRingInsn) : Option (List UInt8) := do
  flatten (entry index) (← insns.mapM IoRingInsn.encoding)

/-! ## 2. Exact Disassembler & Round-Trip Byte Validator -/

private inductive RawToken where
  | plain (ins : IoRingInsn)
  | brJe (disp : UInt32)
  | brJne (disp : UInt32)
  | brJs (disp : UInt32)

private def recoverBssOff (basePc endPos : Nat) (disp : UInt32) : Option UInt32 := do
  let addr := basePc + endPos + disp.toNat
  guard (BSS_BASE ≤ addr && addr < BSS_BASE + BSS_SIZE)
  return (addr - BSS_BASE).toUInt32

private def decodeOne (basePc : Nat) : WireDecode (Nat × Nat × RawToken) := do
  let startPos := (← get).pos
  let tok ← match ← WireReader.byte with
    | 0x8b =>
      guard ((← WireReader.byte) == 0x05)
      let disp ← WireReader.u32
      let endPos := (← get).pos
      let off ← recoverBssOff basePc endPos disp
      pure (RawToken.plain (.loadBss32 off))
    | 0xc7 =>
      guard ((← WireReader.byte) == 0x05)
      let disp ← WireReader.u32
      let imm ← WireReader.u32
      let endPos := (← get).pos
      let off ← recoverBssOff basePc endPos disp
      pure (RawToken.plain (.storeBss32 off imm))
    | 0x81 =>
      match ← WireReader.byte with
      | 0xf8 => pure (RawToken.plain (.cmpEax (← WireReader.u32)))
      | 0xff => pure (RawToken.plain (.cmpEdi (← WireReader.u32)))
      | _ => failure
    | 0xb8 => pure (RawToken.plain (.mov .rax (some (← WireReader.u32))))
    | 0xbf => pure (RawToken.plain (.mov .rdi (some (← WireReader.u32))))
    | 0xbe => pure (RawToken.plain (.mov .rsi (some (← WireReader.u32))))
    | 0xba => pure (RawToken.plain (.mov .rdx (some (← WireReader.u32))))
    | 0x41 =>
      match ← WireReader.byte with
      | 0xba => pure (RawToken.plain (.mov .r10 (some (← WireReader.u32))))
      | 0xb8 => pure (RawToken.plain (.mov .r8 (some (← WireReader.u32))))
      | 0xb9 => pure (RawToken.plain (.mov .r9 (some (← WireReader.u32))))
      | _ => failure
    | 0x4d =>
      guard ((← WireReader.byte) == 0x89)
      match ← WireReader.byte with
      | 0xd2 => pure (RawToken.plain (.mov .r10 none))
      | 0xc0 => pure (RawToken.plain (.mov .r8 none))
      | 0xc9 => pure (RawToken.plain (.mov .r9 none))
      | _ => failure
    | 0x48 =>
      match ← WireReader.byte with
      | 0x8b =>
        guard ((← WireReader.byte) == 0x3d)
        let disp ← WireReader.u32
        let endPos := (← get).pos
        let off ← recoverBssOff basePc endPos disp
        pure (RawToken.plain (.loadRingFd off))
      | 0x81 =>
        guard ((← WireReader.byte) == 0xf8)
        pure (RawToken.plain (.cmpResult (← WireReader.u32)))
      | 0xc7 =>
        guard ((← WireReader.byte) == 0xc0)
        guard ((← WireReader.u32) == 0xffffffff)
        pure (RawToken.plain .reject)
      | 0x89 =>
        match ← WireReader.byte with
        | 0xff => pure (RawToken.plain (.mov .rdi none))
        | 0xf6 => pure (RawToken.plain (.mov .rsi none))
        | 0xd2 => pure (RawToken.plain (.mov .rdx none))
        | _ => failure
      | _ => failure
    | 0x0f =>
      match ← WireReader.byte with
      | 0x05 => pure (RawToken.plain .syscall)
      | 0x84 => pure (RawToken.brJe (← WireReader.u32))
      | 0x85 => pure (RawToken.brJne (← WireReader.u32))
      | 0x88 => pure (RawToken.brJs (← WireReader.u32))
      | _ => failure
    | 0xc3 => pure (RawToken.plain .ret)
    | 0x90 => pure (RawToken.plain .nop)
    | _ => failure
  let endPos := (← get).pos
  return (startPos, endPos, tok)

private def parseTokens (basePc : Nat) : Nat → WireReader → Option (List (Nat × Nat × RawToken))
  | 0, r => if r.remaining == 0 then some [] else none
  | fuel + 1, r =>
    if r.remaining == 0 then some []
    else do
      let (tok, next) ← decodeOne basePc r
      let rest ← parseTokens basePc fuel next
      return tok :: rest

private def findTargetSkip (target : Nat) : Nat → List (Nat × Nat × RawToken) → Option Nat
  | _, [] => none
  | k, (startPos, _, _) :: rest =>
    if startPos == target then some k else findTargetSkip target (k + 1) rest

private def resolveTokens : List (Nat × Nat × RawToken) → Option (List IoRingInsn)
  | [] => some []
  | (_, endPos, tok) :: rest => do
    let ins ← match tok with
      | .plain i => some i
      | .brJe d => (findTargetSkip (endPos + d.toNat) 0 rest).map IoRingInsn.je
      | .brJne d => (findTargetSkip (endPos + d.toNat) 0 rest).map IoRingInsn.jne
      | .brJs d => (findTargetSkip (endPos + d.toNat) 0 rest).map IoRingInsn.js
    return ins :: (← resolveTokens rest)

/-- Disassemble raw x86-64 bytes in 128-byte slot `index` and validate EVERY byte
    by round-trip re-encoding through `encodeMachInsnBytes` + `0x0F 0x05`. -/
def decodeIoRingGuard (index : Nat) (text : ByteArray) : Option (List IoRingInsn) := do
  guard (index < 512 && text.size ≤ 128)
  let raw ← parseTokens (entry index) text.size ⟨text, 0⟩
  let code ← resolveTokens raw
  let bytes ← encodeIoRingGuard index code
  guard (bytes == text.data.toList)
  return code

/-! ## 3. Guard Specification, Machine-Code Patterns, and Module Validator -/

inductive IoRingGuardAction where
  | submitChain (bufSlot : Nat) (fdSlot : Nat) (reqLen : Nat)
  | enter (bufSlot : Nat)
  | reclaim (bufSlot : Nat) (fdSlot : Nat)
  | cpuGate (bufSlot : Nat)
  | release (bufSlot : Nat)
  deriving DecidableEq, Repr

structure X86IoRingOp where
  name : String
  action : IoRingGuardAction
  deriving DecidableEq, Repr

structure X86IoRingSpec where
  cfg : IoRingGuardConfig
  ops : List X86IoRingOp
  deriving DecidableEq, Repr

def checkX86IoRingOp (cfg : IoRingGuardConfig) (op : X86IoRingOp) : Bool :=
  match op.action with
  | .submitChain b f _ => b < cfg.numBufs && f < cfg.numFds
  | .enter b => b < cfg.numBufs
  | .reclaim b f => b < cfg.numBufs && f < cfg.numFds
  | .cpuGate b => b < cfg.numBufs
  | .release b => b < cfg.numBufs

def checkX86IoRingSpec (spec : X86IoRingSpec) : Bool :=
  checkConfig spec.cfg &&
  spec.cfg.numBufs ≤ MAX_SLOTS &&
  spec.cfg.numFds ≤ MAX_SLOTS &&
  spec.ops.length ≤ 512 &&
  decide (spec.ops.map X86IoRingOp.name).Nodup &&
  spec.ops.all (checkX86IoRingOp spec.cfg)

/-- Exact canonical x86-64 machine-code pattern for each `io_uring` guard procedure.
    - `submitChain`: verifies `bufState == owned`, `fdState == closed`, `sqArmed == 0`,
      and caller link arg `edi == IOSQE_IO_HARDLINK (0x08)`, then transitions private tags.
    - `enter`: verifies `bufState == sqQueued` and `linkTag == IOSQE_IO_HARDLINK (0x08)`,
      loads `rax = 426` (`SYS_IO_URING_ENTER`), `rdi = ringFd`, `rsi = 3`, `r8 = 0`, `r9 = 0`,
      executes `0x0F 0x05` `syscall`, checks non-negative return (`cmp rax, 0; js`), and
      transitions `bufState := inFlight`, `sqArmed := 0`.
    - `reclaim`: verifies `bufState == inFlight` and `cqeReady == 1 + fdSlot`, then marks
      `bufState := reclaimed`, `fdState := closed`, `cqeReady := 0`.
    - `cpuGate`: verifies `bufState == owned || bufState == reclaimed`, rejecting `-1` otherwise.
    - `release`: verifies `bufState == reclaimed`, transitions `bufState := owned`. -/
def pattern (op : X86IoRingOp) : List IoRingInsn :=
  match op.action with
  | .submitChain b f _ =>
    [ .loadBss32 (offBufState b), .cmpEax BUF_STATE_OWNED.toUInt32, .jne 14,
      .loadBss32 (offFdState f),  .cmpEax FD_STATE_CLOSED.toUInt32, .jne 11,
      .loadBss32 OFF_SQ_ARMED,    .cmpEax 0,                        .jne 8,
      .cmpEdi IOSQE_IO_HARDLINK.toUInt32,                           .jne 6,
      .storeBss32 (offBufState b) BUF_STATE_SQ_QUEUED.toUInt32,
      .storeBss32 (offFdState f)  FD_STATE_OPENING.toUInt32,
      .storeBss32 (offLinkTag b)  IOSQE_IO_HARDLINK.toUInt32,
      .storeBss32 OFF_SQ_ARMED    1,
      .mov .rax (some 0), .ret,
      .reject, .ret ]
  | .enter b =>
    [ .loadBss32 (offBufState b), .cmpEax BUF_STATE_SQ_QUEUED.toUInt32, .jne 16,
      .loadBss32 (offLinkTag b),  .cmpEax IOSQE_IO_HARDLINK.toUInt32,   .jne 13,
      .mov .rax (some SYS_IO_URING_ENTER),
      .loadRingFd OFF_RING_FD,
      .mov .rsi (some 3),
      .mov .rdx none,
      .mov .r10 none,
      .mov .r8 (some 0),
      .mov .r9 (some 0),
      .syscall,
      .cmpResult 0,
      .js 3,
      .storeBss32 (offBufState b) BUF_STATE_IN_FLIGHT.toUInt32,
      .storeBss32 OFF_SQ_ARMED    0,
      .ret,
      .reject, .ret ]
  | .reclaim b f =>
    [ .loadBss32 (offBufState b), .cmpEax BUF_STATE_IN_FLIGHT.toUInt32, .jne 8,
      .loadBss32 (offCqeReady b), .cmpEax (1 + f).toUInt32,             .jne 5,
      .storeBss32 (offBufState b) BUF_STATE_RECLAIMED.toUInt32,
      .storeBss32 (offFdState f)  FD_STATE_CLOSED.toUInt32,
      .storeBss32 (offCqeReady b) 0,
      .mov .rax (some 0), .ret,
      .reject, .ret ]
  | .cpuGate b =>
    [ .loadBss32 (offBufState b),
      .cmpEax BUF_STATE_OWNED.toUInt32,     .je 2,
      .cmpEax BUF_STATE_RECLAIMED.toUInt32, .jne 2,
      .mov .rax (some 0), .ret,
      .reject, .ret ]
  | .release b =>
    [ .loadBss32 (offBufState b), .cmpEax BUF_STATE_RECLAIMED.toUInt32, .jne 4,
      .storeBss32 (offBufState b) BUF_STATE_OWNED.toUInt32,
      .storeBss32 (offLinkTag b)  0,
      .mov .rax (some 0), .ret,
      .reject, .ret ]

def checkX86IoRingGuardModule (spec : X86IoRingSpec) (procs : List GuardProc) : Bool :=
  checkX86IoRingSpec spec && procs.length == spec.ops.length &&
    (List.range procs.length).all fun i =>
      match procs[i]?, spec.ops[i]? with
      | some proc, some op =>
        proc.name == op.name && decide (decodeIoRingGuard i proc.text = some (pattern op))
      | _, _ => false

/-! ## 4. Concrete x86-64 Machine Semantics -/

structure IoRingBss where
  ringFd : UInt64
  mem32 : UInt32 → UInt32

def initIoRingBss (cfg : IoRingGuardConfig) : IoRingBss where
  ringFd := cfg.ringFd
  mem32 := fun _ => 0

def IoRingBss.wr32 (b : IoRingBss) (off val : UInt32) : IoRingBss :=
  { b with mem32 := fun a => if a = off then val else b.mem32 a }

@[simp] theorem IoRingBss.wr32_same (b : IoRingBss) (off val : UInt32) :
    (b.wr32 off val).mem32 off = val := by simp [IoRingBss.wr32]

@[simp] theorem IoRingBss.wr32_other (b : IoRingBss) {off a : UInt32} (val : UInt32)
    (h : a ≠ off) : (b.wr32 off val).mem32 a = b.mem32 a := by simp [IoRingBss.wr32, h]

structure SyscallEvent where
  nr : UInt64
  args : Args
  result : UInt64

structure ActiveChain (cfg : IoRingGuardConfig) where
  buf : Fin cfg.numBufs
  fd : Fin cfg.numFds
  reqLen : Nat
  cid : Nat
  deriving DecidableEq

structure CompletedChain (cfg : IoRingGuardConfig) where
  buf : Fin cfg.numBufs
  fd : Fin cfg.numFds
  c1 : CqEntry cfg.numBufs cfg.numFds
  c2 : CqEntry cfg.numBufs cfg.numFds
  c3 : CqEntry cfg.numBufs cfg.numFds
  deriving DecidableEq

def CompletedChain.cqes {cfg : IoRingGuardConfig} (ch : CompletedChain cfg) :
    List (CqEntry cfg.numBufs cfg.numFds) :=
  [ch.c1, ch.c2, ch.c3]

def chainSqes {numBufs numFds : Nat} (b : Fin numBufs) (f : Fin numFds) (reqLen cid : Nat) :
    List (SqEntry numBufs numFds) :=
  [ ⟨.openDirect, none, some f, 0, .softLink, cid⟩,
    ⟨.readFixed, some b, some f, reqLen, .hardLink, cid⟩,
    ⟨.closeDirect, none, some f, 0, .none, cid⟩ ]

/-- Concrete x86-64 machine state. The `sqChain`, `inFlightChains`, and `completedChains`
    fields are pure ghost bookkeeping (never read by `stepInsn`). -/
structure IoRingMachineState (cfg : IoRingGuardConfig) where
  regs : Registers
  bss : IoRingBss
  world : GuardState cfg
  zf : Bool := false
  sf : Bool := false
  issued : Option SyscallEvent := none
  sqChain : Option (ActiveChain cfg) := none
  inFlightChains : List (ActiveChain cfg) := []
  completedChains : List (CompletedChain cfg) := []

def initMachineState (cfg : IoRingGuardConfig) : IoRingMachineState cfg where
  regs := fun _ => 0
  bss := initIoRingBss cfg
  world := initGuardState cfg

structure Invocation where
  index : Nat
  regs : Registers
  result : UInt64
  rcx : UInt64
  r11 : UInt64

/-- Host-visible x86-64 trace event: either invoke a guard entry point with hostile
    caller registers, or asynchronous kernel DMA completion of an in-flight chain. -/
inductive X86TraceEvent where
  | call (inv : Invocation)
  | kernelCompleteChain (chainIdx : Nat) (openOutcome readOutcome : KernelOutcome)

/-- Single decoded x86-64 instruction execution. -/
def stepInsn (cfg : IoRingGuardConfig) (c : Invocation) (m : IoRingMachineState cfg) :
    IoRingInsn → Nat × IoRingMachineState cfg
  | .loadBss32 off => (0, { m with regs := wr m.regs .rax (m.bss.mem32 off).toUInt64 })
  | .loadRingFd off =>
    let v := if off == OFF_RING_FD then m.bss.ringFd else (m.bss.mem32 off).toUInt64
    (0, { m with regs := wr m.regs .rdi v })
  | .storeBss32 off k => (0, { m with bss := m.bss.wr32 off k })
  | .mov r k => (0, { m with regs := wr m.regs r (arg k (m.regs r)) })
  | .cmpEax k => (0, { m with zf := (m.regs .rax).toUInt32 == k })
  | .cmpEdi k => (0, { m with zf := (m.regs .rdi).toUInt32 == k })
  | .cmpResult k => (0, { m with
      zf := m.regs .rax == k.toUInt64
      sf := negative (m.regs .rax - k.toUInt64) })
  | .je n => (if m.zf then n else 0, m)
  | .jne n => (if m.zf then 0 else n, m)
  | .js n => (if m.sf then n else 0, m)
  | .nop | .ret => (0, m)
  | .reject => (0, { m with regs := wr m.regs .rax eperm })
  | .syscall =>
    let nr := m.regs .rax
    let a := arguments m.regs
    let (outRax, world') :=
      if nr == SYS_IO_URING_ENTER.toUInt64 && a.r8 == 0 && a.r9 == 0 &&
         a.rsi == 3 && !negative c.result && c.result == 3 then
        match guardEnter cfg m.world a.rdi a.rsi.toUInt32 a.rdx.toUInt32 a.r10.toUInt32 c.result with
        | some w' => (c.result, w')
        | none => (eperm, m.world)
      else if negative c.result then (c.result, m.world)
      else (eperm, m.world)
    let regs := wr (wr (wr m.regs .rax outRax) .rcx c.rcx) .r11 c.r11
    (0, { m with regs, world := world', issued := some ⟨nr, a, outRax⟩ })

def execute (cfg : IoRingGuardConfig) (c : Invocation) :
    Nat → List IoRingInsn → IoRingMachineState cfg → IoRingMachineState cfg
  | 0, _, m | _, [], m | _ + 1, .ret :: _, m => m
  | fuel + 1, ins :: rest, m =>
    let (skip, m') := stepInsn cfg c m ins
    execute cfg c fuel (rest.drop skip) m'

/-- Sync the CQ-head readiness word in private BSS to the head of `completedChains`
    (modeling the kernel CQ-ring `cqHead` entry visible to userspace). -/
def syncCqeHeadBss {cfg : IoRingGuardConfig} (bss : IoRingBss)
    (cqChains : List (CompletedChain cfg)) : IoRingBss :=
  match cqChains with
  | [] => bss
  | ch :: _ => bss.wr32 (offCqeReady ch.buf.val) (1 + ch.fd.val).toUInt32

/-- Execute a host invocation of `procs[c.index]` directly over its raw x86-64 bytes,
    then commit the corresponding shared-memory ring effect when the guard returns success. -/
def invokeBytes (spec : X86IoRingSpec) (procs : List GuardProc)
    (m : IoRingMachineState spec.cfg) (c : Invocation) : IoRingMachineState spec.cfg :=
  let start : IoRingMachineState spec.cfg :=
    { m with regs := c.regs, zf := false, sf := false, issued := none }
  match procs[c.index]?.bind (fun proc => decodeIoRingGuard c.index proc.text), spec.ops[c.index]? with
  | some code, some op =>
    let m1 := execute spec.cfg c code.length code start
    if negative (m1.regs .rax) then m1
    else
      match op.action with
      | .submitChain b f reqLen =>
        if hb : b < spec.cfg.numBufs then
          if hf : f < spec.cfg.numFds then
            let bf : Fin spec.cfg.numBufs := ⟨b, hb⟩
            let ff : Fin spec.cfg.numFds := ⟨f, hf⟩
            match guardSubmitChain spec.cfg m1.world bf ff reqLen .hardLink with
            | some w' =>
              { m1 with
                world := w'
                sqChain := some ⟨bf, ff, reqLen, m1.world.ring.nextChainId⟩ }
            | none => m1
          else m1
        else m1
      | .enter _ =>
        -- `0x0F 0x05` inside `execute` already called `Core.IoRingGuard.guardEnter`!
        match m1.sqChain with
        | some ch => { m1 with sqChain := none, inFlightChains := m1.inFlightChains ++ [ch] }
        | none => m1
      | .reclaim _ _ =>
        match m1.completedChains with
        | _ :: rest =>
          let w1 := guardStep spec.cfg m1.world .reclaimHeadCqe
          let w2 := guardStep spec.cfg w1 .reclaimHeadCqe
          let w3 := guardStep spec.cfg w2 .reclaimHeadCqe
          { m1 with
            bss := syncCqeHeadBss m1.bss rest
            world := w3
            completedChains := rest }
        | [] => m1
      | .cpuGate b =>
        if hb : b < spec.cfg.numBufs then
          { m1 with world := guardStep spec.cfg m1.world (.cpuAccess ⟨b, hb⟩) }
        else m1
      | .release b =>
        if hb : b < spec.cfg.numBufs then
          { m1 with world := guardStep spec.cfg m1.world (.release ⟨b, hb⟩) }
        else m1
  | _, _ => { start with regs := wr c.regs .rax eperm }

/-- Asynchronous kernel DMA completion of in-flight 3-SQE chain `chainIdx` with arbitrary
    valid `(openOutcome, readOutcome)` (covering full ok, short reads, `-ENOENT`, `-ECONNRESET`). -/
def kernelCompleteChainStep (cfg : IoRingGuardConfig) (m : IoRingMachineState cfg)
    (chainIdx : Nat) (openOutcome readOutcome : KernelOutcome) : IoRingMachineState cfg :=
  if m.world.ring.cq.length + 3 ≤ cfg.cqCap then
    match splitAtIdx m.inFlightChains chainIdx with
    | none => m
    | some (preCh, ch, postCh) =>
      if outcomeValid .openDirect 0 openOutcome && outcomeValid .readFixed ch.reqLen readOutcome then
        let pos := (preCh.flatMap (fun x => chainSqes x.buf x.fd x.reqLen x.cid)).length
        match kernelDmaComplete cfg m.world pos openOutcome with
        | none => m
        | some w1 =>
          match kernelDmaComplete cfg w1 pos readOutcome with
          | none => m
          | some w2 =>
            match kernelDmaComplete cfg w2 pos .ok with
            | none => m
            | some w3 =>
              let openRes := outcomeResult .openDirect 0 openOutcome
              let openFailed : Bool := decide (openRes < 0)
              let readRes := if openFailed then -Int.ofNat ERRNO_ECANCELED
                             else outcomeResult .readFixed ch.reqLen readOutcome
              let closeRes := if openFailed then -Int.ofNat ERRNO_ECANCELED else 0
              let c1 : CqEntry cfg.numBufs cfg.numFds := ⟨.openDirect, none, some ch.fd, openRes, 0, ch.cid⟩
              let c2 : CqEntry cfg.numBufs cfg.numFds := ⟨.readFixed, some ch.buf, some ch.fd, readRes, ch.reqLen, ch.cid⟩
              let c3 : CqEntry cfg.numBufs cfg.numFds := ⟨.closeDirect, none, some ch.fd, closeRes, 0, ch.cid⟩
              let completed' := m.completedChains ++ [⟨ch.buf, ch.fd, c1, c2, c3⟩]
              let bss' := match m.completedChains with
                | [] => m.bss.wr32 (offCqeReady ch.buf.val) (1 + ch.fd.val).toUInt32
                | _ :: _ => m.bss
              { m with
                bss := bss'
                world := w3
                inFlightChains := preCh ++ postCh
                completedChains := completed' }
      else m
  else m

def stepX86 (spec : X86IoRingSpec) (procs : List GuardProc)
    (m : IoRingMachineState spec.cfg) : X86TraceEvent → IoRingMachineState spec.cfg
  | .call inv => invokeBytes spec procs m inv
  | .kernelCompleteChain idx oOut rOut => kernelCompleteChainStep spec.cfg m idx oOut rOut

def runX86IoRing (spec : X86IoRingSpec) (procs : List GuardProc)
    (trace : List X86TraceEvent) : IoRingMachineState spec.cfg :=
  trace.foldl (stepX86 spec procs) (initMachineState spec.cfg)

/-! ## 5. BSS Non-Aliasing & Helper Lemmas -/

private theorem offBufState_val {b : Nat} (hb : b < MAX_SLOTS) :
    (offBufState b).toNat = 16 + 16 * b := by
  unfold offBufState MAX_SLOTS at *
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

private theorem offLinkTag_val {b : Nat} (hb : b < MAX_SLOTS) :
    (offLinkTag b).toNat = 20 + 16 * b := by
  unfold offLinkTag MAX_SLOTS at *
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

private theorem offCqeReady_val {b : Nat} (hb : b < MAX_SLOTS) :
    (offCqeReady b).toNat = 24 + 16 * b := by
  unfold offCqeReady MAX_SLOTS at *
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

private theorem offFdState_val {f : Nat} (hf : f < MAX_SLOTS) :
    (offFdState f).toNat = 1040 + 4 * f := by
  unfold offFdState MAX_SLOTS at *
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

private theorem u32_ne_of_toNat_ne {a b : UInt32} (h : a.toNat ≠ b.toNat) : a ≠ b :=
  fun heq => h (congrArg UInt32.toNat heq)

private theorem offBuf_ne_buf {a b : Nat} (ha : a < MAX_SLOTS) (hb : b < MAX_SLOTS) (hne : a ≠ b) :
    offBufState a ≠ offBufState b :=
  u32_ne_of_toNat_ne (by rw [offBufState_val ha, offBufState_val hb]; omega)

private theorem offFd_ne_fd {a b : Nat} (ha : a < MAX_SLOTS) (hb : b < MAX_SLOTS) (hne : a ≠ b) :
    offFdState a ≠ offFdState b :=
  u32_ne_of_toNat_ne (by rw [offFdState_val ha, offFdState_val hb]; omega)

private theorem offLink_ne_link {a b : Nat} (ha : a < MAX_SLOTS) (hb : b < MAX_SLOTS) (hne : a ≠ b) :
    offLinkTag a ≠ offLinkTag b :=
  u32_ne_of_toNat_ne (by rw [offLinkTag_val ha, offLinkTag_val hb]; omega)

private theorem offCqe_ne_cqe {a b : Nat} (ha : a < MAX_SLOTS) (hb : b < MAX_SLOTS) (hne : a ≠ b) :
    offCqeReady a ≠ offCqeReady b :=
  u32_ne_of_toNat_ne (by rw [offCqeReady_val ha, offCqeReady_val hb]; omega)

private theorem offBuf_ne_fd {b f : Nat} (hb : b < MAX_SLOTS) (hf : f < MAX_SLOTS) :
    offBufState b ≠ offFdState f :=
  u32_ne_of_toNat_ne (by rw [offBufState_val hb, offFdState_val hf]; unfold MAX_SLOTS at *; omega)

private theorem offBuf_ne_link {a b : Nat} (ha : a < MAX_SLOTS) (hb : b < MAX_SLOTS) :
    offBufState a ≠ offLinkTag b :=
  u32_ne_of_toNat_ne (by rw [offBufState_val ha, offLinkTag_val hb]; omega)

private theorem offBuf_ne_cqe {a b : Nat} (ha : a < MAX_SLOTS) (hb : b < MAX_SLOTS) :
    offBufState a ≠ offCqeReady b :=
  u32_ne_of_toNat_ne (by rw [offBufState_val ha, offCqeReady_val hb]; omega)

private theorem offBuf_ne_sq {b : Nat} (hb : b < MAX_SLOTS) :
    offBufState b ≠ OFF_SQ_ARMED :=
  u32_ne_of_toNat_ne (by rw [offBufState_val hb]; change 16 + 16 * b ≠ 8; omega)

private theorem offFd_ne_link {f b : Nat} (hf : f < MAX_SLOTS) (hb : b < MAX_SLOTS) :
    offFdState f ≠ offLinkTag b :=
  u32_ne_of_toNat_ne (by rw [offFdState_val hf, offLinkTag_val hb]; unfold MAX_SLOTS at *; omega)

private theorem offFd_ne_cqe {f b : Nat} (hf : f < MAX_SLOTS) (hb : b < MAX_SLOTS) :
    offFdState f ≠ offCqeReady b :=
  u32_ne_of_toNat_ne (by rw [offFdState_val hf, offCqeReady_val hb]; unfold MAX_SLOTS at *; omega)

private theorem offFd_ne_sq {f : Nat} (hf : f < MAX_SLOTS) :
    offFdState f ≠ OFF_SQ_ARMED :=
  u32_ne_of_toNat_ne (by rw [offFdState_val hf]; change 1040 + 4 * f ≠ 8; omega)

private theorem offLink_ne_cqe {a b : Nat} (ha : a < MAX_SLOTS) (hb : b < MAX_SLOTS) :
    offLinkTag a ≠ offCqeReady b :=
  u32_ne_of_toNat_ne (by rw [offLinkTag_val ha, offCqeReady_val hb]; omega)

private theorem offLink_ne_sq {b : Nat} (hb : b < MAX_SLOTS) :
    offLinkTag b ≠ OFF_SQ_ARMED :=
  u32_ne_of_toNat_ne (by rw [offLinkTag_val hb]; change 20 + 16 * b ≠ 8; omega)

private theorem offCqe_ne_sq {b : Nat} (hb : b < MAX_SLOTS) :
    offCqeReady b ≠ OFF_SQ_ARMED :=
  u32_ne_of_toNat_ne (by rw [offCqeReady_val hb]; change 24 + 16 * b ≠ 8; omega)

private theorem bufState_code_inj {a b : BufState} (h : a.code.toUInt32 = b.code.toUInt32) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem fdState_code_inj {a b : FdState} (h : a.code.toUInt32 = b.code.toUInt32) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem linkKind_flag_inj {a b : LinkKind} (h : a.sqeFlag.toUInt32 = b.sqeFlag.toUInt32) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem u32_one_add_inj {a b : Nat} (ha : a < MAX_SLOTS) (hb : b < MAX_SLOTS)
    (h : (1 + a).toUInt32 = (1 + b).toUInt32) : a = b := by
  have h1 := congrArg UInt32.toNat h
  simp only [UInt32.toNat_ofNat'] at h1
  unfold MAX_SLOTS at *
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  omega

private theorem u32_one_add_ne_zero {f : Nat} (hf : f < MAX_SLOTS) :
    (1 + f).toUInt32 ≠ 0 := by
  intro h
  have h1 := congrArg UInt32.toNat h
  simp only [UInt32.toNat_ofNat'] at h1
  unfold MAX_SLOTS at *
  rw [Nat.mod_eq_of_lt (by omega)] at h1
  change 1 + f = 0 at h1
  omega

private theorem u32_toUInt64_toUInt32 (x : UInt32) : x.toUInt64.toUInt32 = x := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 32 := x.toNat_lt
  change x.toNat % 2 ^ 32 = x.toNat
  exact Nat.mod_eq_of_lt hx

/-! ## 6. Machine-to-Core Coupling Invariant & Soundness Proofs -/

def allActiveFds {cfg : IoRingGuardConfig} (m : IoRingMachineState cfg) : List (Fin cfg.numFds) :=
  m.sqChain.toList.map ActiveChain.fd ++
  m.inFlightChains.map ActiveChain.fd ++
  m.completedChains.map CompletedChain.fd

structure MachineInv (cfg : IoRingGuardConfig) (m : IoRingMachineState cfg) : Prop where
  numBufs_le : cfg.numBufs ≤ MAX_SLOTS
  numFds_le : cfg.numFds ≤ MAX_SLOTS
  guard_inv : GuardInv cfg m.world
  ring_fd_bss : m.bss.ringFd = cfg.ringFd
  buf_bss : ∀ b : Fin cfg.numBufs, m.bss.mem32 (offBufState b.val) = (m.world.priv.buf b).code.toUInt32
  fd_bss : ∀ f : Fin cfg.numFds, m.bss.mem32 (offFdState f.val) = (m.world.priv.fd f).code.toUInt32
  link_bss : ∀ b : Fin cfg.numBufs, m.bss.mem32 (offLinkTag b.val) = (m.world.priv.linkTag b).sqeFlag.toUInt32
  sq_armed_bss : m.bss.mem32 OFF_SQ_ARMED = if m.sqChain.isSome then 1 else 0
  sq_eq : m.world.ring.sq = match m.sqChain with
    | none => []
    | some ch => chainSqes ch.buf ch.fd ch.reqLen ch.cid
  sq_buf_queued : ∀ ch, m.sqChain = some ch →
    m.world.priv.buf ch.buf = .sqQueued ∧ m.world.priv.linkTag ch.buf = .hardLink ∧
    m.world.ring.chainFailed ch.cid = false ∧
    ∀ ch' ∈ m.inFlightChains, ch'.cid ≠ ch.cid
  sq_only_queued : ∀ b : Fin cfg.numBufs, m.world.priv.buf b = .sqQueued →
    ∃ ch, m.sqChain = some ch ∧ ch.buf = b
  inFlight_eq : m.world.ring.inFlight =
    m.inFlightChains.flatMap (fun ch => chainSqes ch.buf ch.fd ch.reqLen ch.cid)
  inFlight_cids_nodup : (m.inFlightChains.map ActiveChain.cid).Nodup
  inFlight_not_failed : ∀ ch ∈ m.inFlightChains, m.world.ring.chainFailed ch.cid = false
  cq_eq : m.world.ring.cq = m.completedChains.flatMap CompletedChain.cqes
  cq_shape : ∀ ch ∈ m.completedChains,
    ch.c1.op = .openDirect ∧ ch.c1.buf = none ∧ ch.c1.fd = some ch.fd ∧
    ch.c2.op = .readFixed ∧ ch.c2.buf = some ch.buf ∧ ch.c2.fd = some ch.fd ∧
    ch.c3.op = .closeDirect ∧ ch.c3.buf = none ∧ ch.c3.fd = some ch.fd ∧
    m.world.ring.fd ch.fd = .closing ∧ m.world.priv.buf ch.buf = .inFlight
  cq_head_ready : ∀ b : Fin cfg.numBufs, m.bss.mem32 (offCqeReady b.val) =
    match m.completedChains with
    | ch :: _ => if ch.buf = b then (1 + ch.fd.val).toUInt32 else 0
    | [] => 0
  fd_nodup : (allActiveFds m).Nodup
  fd_opening_iff : ∀ f : Fin cfg.numFds, m.world.priv.fd f = .opening ↔ f ∈ allActiveFds m

theorem init_machine_inv {spec : X86IoRingSpec} (ok : checkX86IoRingSpec spec = true) :
    MachineInv spec.cfg (initMachineState spec.cfg) := by
  simp only [checkX86IoRingSpec, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨ok.1.1.1.1.2, ok.1.1.1.2, init_guard_inv ok.1.1.1.1.1, rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl,
    fun _ h => by simp [initMachineState] at h,
    fun _ h => by simp [initMachineState, initGuardState, initPriv] at h,
    rfl, List.nodup_nil,
    fun _ h => by simp [initMachineState] at h,
    rfl,
    fun _ h => by simp [initMachineState] at h,
    fun _ => rfl,
    by simp [allActiveFds, initMachineState],
    fun _ => by simp [allActiveFds, initMachineState, initGuardState, initPriv]⟩

theorem module_spec {spec : X86IoRingSpec} {procs : List GuardProc}
    (ok : checkX86IoRingGuardModule spec procs = true) : checkX86IoRingSpec spec = true := by
  simp only [checkX86IoRingGuardModule, Bool.and_eq_true] at ok
  exact ok.1.1

theorem decoded_export {spec : X86IoRingSpec} {procs : List GuardProc}
    (ok : checkX86IoRingGuardModule spec procs = true) (i : Nat) :
    procs[i]?.bind (fun proc => decodeIoRingGuard i proc.text) = spec.ops[i]?.map pattern := by
  simp only [checkX86IoRingGuardModule, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at ok
  by_cases hi : i < procs.length
  · have h := ok.2 i hi
    cases hp : procs[i]? <;> cases ho : spec.ops[i]? <;> simp [hp, ho] at h
    exact h.2
  · have ho : spec.ops.length ≤ i := ok.1.2 ▸ Nat.le_of_not_lt hi
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hi), List.getElem?_eq_none ho]

private theorem spec_op_valid {spec : X86IoRingSpec} (ok : checkX86IoRingSpec spec = true)
    {op : X86IoRingOp} (hm : op ∈ spec.ops) : checkX86IoRingOp spec.cfg op = true := by
  simp only [checkX86IoRingSpec, Bool.and_eq_true, List.all_eq_true] at ok
  exact ok.2 op hm

/-! ### Helper lemmas for chain list arithmetic & `splitAtIdx` -/

private theorem splitAtIdx_append_mid {α : Type} (pre post : List α) (e : α) :
    splitAtIdx (pre ++ e :: post) pre.length = some (pre, e, post) := by
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, splitAtIdx, ih]

private theorem countFdSq_flatMap_chainSqes_zero {cfg : IoRingGuardConfig} {f : Fin cfg.numFds}
    {xs : List (ActiveChain cfg)}
    (h : ∀ ch ∈ xs, ch.fd ≠ f) :
    countFdSq (xs.flatMap (fun ch => chainSqes ch.buf ch.fd ch.reqLen ch.cid)) f = 0 := by
  induction xs with
  | nil => rfl
  | cons ch rest ih =>
    have hch : ch.fd ≠ f := h ch (List.mem_cons_self ..)
    have hrest : ∀ c ∈ rest, c.fd ≠ f := fun c hc => h c (List.mem_cons_of_mem _ hc)
    have h0 := ih hrest
    simp only [List.flatMap_cons, countFdSq, List.countP_append] at h0 ⊢
    rw [h0]
    simp [chainSqes, hch]

private theorem countFdCq_flatMap_completed_zero {cfg : IoRingGuardConfig} {f : Fin cfg.numFds}
    {xs : List (CompletedChain cfg)}
    (hshape : ∀ ch ∈ xs, ch.c1.fd = some ch.fd ∧ ch.c2.fd = some ch.fd ∧ ch.c3.fd = some ch.fd)
    (hne : ∀ ch ∈ xs, ch.fd ≠ f) :
    countFdCq (xs.flatMap CompletedChain.cqes) f = 0 := by
  induction xs with
  | nil => rfl
  | cons ch rest ih =>
    have hs := hshape ch (List.mem_cons_self ..)
    have hch : ch.fd ≠ f := hne ch (List.mem_cons_self ..)
    have h0 := ih (fun c hc => hshape c (List.mem_cons_of_mem _ hc))
                  (fun c hc => hne c (List.mem_cons_of_mem _ hc))
    simp only [List.flatMap_cons, countFdCq, List.countP_append, CompletedChain.cqes,
      List.countP_cons, List.countP_nil, hs.1, hs.2.1, hs.2.2, beq_iff_eq, Option.some.injEq,
      hch, ↓reduceIte]
    unfold countFdCq at h0
    omega

private theorem pre_any_cid_false {cfg : IoRingGuardConfig} {cid : Nat}
    {pre : List (ActiveChain cfg)} (h : ∀ ch ∈ pre, ch.cid ≠ cid) :
    (pre.flatMap (fun ch => chainSqes ch.buf ch.fd ch.reqLen ch.cid)).any
      (fun prior => prior.chainId == cid) = false := by
  rw [List.any_eq_false]
  intro x hx
  simp only [List.mem_flatMap, chainSqes, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨ch, hch, rfl | rfl | rfl⟩ <;> simp [h ch hch]

private theorem nodup_move_head_to_mid {α : Type} {a : α} {l1 l2 : List α}
    (h : (a :: (l1 ++ l2)).Nodup) : (l1 ++ [a] ++ l2).Nodup := by
  rw [List.nodup_cons] at h
  rcases h with ⟨ha, hl⟩
  rw [List.nodup_append] at hl ⊢
  rcases hl with ⟨hl1, hl2, hdisj⟩
  refine ⟨?_, hl2, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hl1, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    intro heq; subst heq
    exact ha (List.mem_append_left _ hx)
  · intro x hx y hy
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hdisj x hx y hy
    · intro heq; subst heq
      exact ha (List.mem_append_right _ hy)

private theorem nodup_move_mid_to_end {α : Type} {a : α} {pre post l1 l2 : List α}
    (h : (l1 ++ (pre ++ a :: post) ++ l2).Nodup) :
    (l1 ++ (pre ++ post) ++ (l2 ++ [a])).Nodup := by
  have h1 : List.Perm (l1 ++ pre ++ (a :: post) ++ l2) (l1 ++ pre ++ (post ++ [a]) ++ l2) :=
    (List.perm_append_singleton a post).symm.append_left _ |>.append_right _
  have h2 : List.Perm (l1 ++ (pre ++ post) ++ ([a] ++ l2)) (l1 ++ (pre ++ post) ++ (l2 ++ [a])) :=
    List.perm_append_comm.append_left _
  have hperm : List.Perm (l1 ++ (pre ++ a :: post) ++ l2) (l1 ++ (pre ++ post) ++ (l2 ++ [a])) := by
    have ha1 : l1 ++ (pre ++ a :: post) ++ l2 = l1 ++ pre ++ (a :: post) ++ l2 := by
      simp [List.append_assoc]
    have ha2 : l1 ++ pre ++ (post ++ [a]) ++ l2 = l1 ++ (pre ++ post) ++ ([a] ++ l2) := by
      simp [List.append_assoc]
    rw [ha1]
    exact h1.trans (ha2 ▸ h2)
  exact hperm.nodup_iff.mp h

/-! ### Exact Symbolic Execution of Each Guard Pattern -/

private theorem exec_submitChain (cfg : IoRingGuardConfig) (c : Invocation)
    (m : IoRingMachineState cfg) (b f reqLen : Nat) :
    let code := pattern ⟨"", .submitChain b f reqLen⟩
    let v := execute cfg c code.length code m
    if m.bss.mem32 (offBufState b) = BUF_STATE_OWNED.toUInt32 ∧
       m.bss.mem32 (offFdState f) = FD_STATE_CLOSED.toUInt32 ∧
       m.bss.mem32 OFF_SQ_ARMED = 0 ∧
       (m.regs .rdi).toUInt32 = IOSQE_IO_HARDLINK.toUInt32 then
      v.regs .rax = 0 ∧ v.issued = m.issued ∧ v.world = m.world ∧
      v.bss = ((((m.bss.wr32 (offBufState b) BUF_STATE_SQ_QUEUED.toUInt32).wr32
        (offFdState f) FD_STATE_OPENING.toUInt32).wr32
        (offLinkTag b) IOSQE_IO_HARDLINK.toUInt32).wr32 OFF_SQ_ARMED 1) ∧
      v.sqChain = m.sqChain ∧ v.inFlightChains = m.inFlightChains ∧ v.completedChains = m.completedChains
    else
      v.regs .rax = eperm ∧ v.issued = m.issued ∧ v.world = m.world ∧ v.bss = m.bss ∧
      v.sqChain = m.sqChain ∧ v.inFlightChains = m.inFlightChains ∧ v.completedChains = m.completedChains := by
  dsimp only
  by_cases h1 : m.bss.mem32 (offBufState b) = BUF_STATE_OWNED.toUInt32
  · by_cases h2 : m.bss.mem32 (offFdState f) = FD_STATE_CLOSED.toUInt32
    · by_cases h3 : m.bss.mem32 OFF_SQ_ARMED = 0
      · by_cases h4 : (m.regs .rdi).toUInt32 = IOSQE_IO_HARDLINK.toUInt32
        · simp [pattern, execute, stepInsn, wr, arg, h1, h2, h3, h4]
        · simp [pattern, execute, stepInsn, wr, h1, h2, h3, h4]
      · simp [pattern, execute, stepInsn, wr, h1, h2, h3]
    · simp [pattern, execute, stepInsn, wr, h1, h2]
  · simp [pattern, execute, stepInsn, wr, h1]

private theorem exec_cpuGate (cfg : IoRingGuardConfig) (c : Invocation)
    (m : IoRingMachineState cfg) (b : Nat) :
    let code := pattern ⟨"", .cpuGate b⟩
    let v := execute cfg c code.length code m
    if m.bss.mem32 (offBufState b) = BUF_STATE_OWNED.toUInt32 ∨
       m.bss.mem32 (offBufState b) = BUF_STATE_RECLAIMED.toUInt32 then
      v.regs .rax = 0 ∧ v.issued = m.issued ∧ v.world = m.world ∧ v.bss = m.bss ∧
      v.sqChain = m.sqChain ∧ v.inFlightChains = m.inFlightChains ∧ v.completedChains = m.completedChains
    else
      v.regs .rax = eperm ∧ v.issued = m.issued ∧ v.world = m.world ∧ v.bss = m.bss ∧
      v.sqChain = m.sqChain ∧ v.inFlightChains = m.inFlightChains ∧ v.completedChains = m.completedChains := by
  dsimp only
  by_cases h1 : m.bss.mem32 (offBufState b) = BUF_STATE_OWNED.toUInt32
  · simp [pattern, execute, stepInsn, wr, arg, h1, BUF_STATE_OWNED, BUF_STATE_RECLAIMED]
  · by_cases h2 : m.bss.mem32 (offBufState b) = BUF_STATE_RECLAIMED.toUInt32
    · simp [pattern, execute, stepInsn, wr, arg, h2, BUF_STATE_OWNED, BUF_STATE_RECLAIMED]
    · simp [pattern, execute, stepInsn, wr, h1, h2]

private theorem exec_release (cfg : IoRingGuardConfig) (c : Invocation)
    (m : IoRingMachineState cfg) (b : Nat) :
    let code := pattern ⟨"", .release b⟩
    let v := execute cfg c code.length code m
    if m.bss.mem32 (offBufState b) = BUF_STATE_RECLAIMED.toUInt32 then
      v.regs .rax = 0 ∧ v.issued = m.issued ∧ v.world = m.world ∧
      v.bss = ((m.bss.wr32 (offBufState b) BUF_STATE_OWNED.toUInt32).wr32 (offLinkTag b) 0) ∧
      v.sqChain = m.sqChain ∧ v.inFlightChains = m.inFlightChains ∧ v.completedChains = m.completedChains
    else
      v.regs .rax = eperm ∧ v.issued = m.issued ∧ v.world = m.world ∧ v.bss = m.bss ∧
      v.sqChain = m.sqChain ∧ v.inFlightChains = m.inFlightChains ∧ v.completedChains = m.completedChains := by
  dsimp only
  by_cases h1 : m.bss.mem32 (offBufState b) = BUF_STATE_RECLAIMED.toUInt32
  · simp [pattern, execute, stepInsn, wr, arg, h1]
  · simp [pattern, execute, stepInsn, wr, h1]

private theorem exec_reclaim (cfg : IoRingGuardConfig) (c : Invocation)
    (m : IoRingMachineState cfg) (b f : Nat) :
    let code := pattern ⟨"", .reclaim b f⟩
    let v := execute cfg c code.length code m
    if m.bss.mem32 (offBufState b) = BUF_STATE_IN_FLIGHT.toUInt32 ∧
       m.bss.mem32 (offCqeReady b) = (1 + f).toUInt32 then
      v.regs .rax = 0 ∧ v.issued = m.issued ∧ v.world = m.world ∧
      v.bss = (((m.bss.wr32 (offBufState b) BUF_STATE_RECLAIMED.toUInt32).wr32
        (offFdState f) FD_STATE_CLOSED.toUInt32).wr32 (offCqeReady b) 0) ∧
      v.sqChain = m.sqChain ∧ v.inFlightChains = m.inFlightChains ∧ v.completedChains = m.completedChains
    else
      v.regs .rax = eperm ∧ v.issued = m.issued ∧ v.world = m.world ∧ v.bss = m.bss ∧
      v.sqChain = m.sqChain ∧ v.inFlightChains = m.inFlightChains ∧ v.completedChains = m.completedChains := by
  dsimp only
  simp only [pattern]
  generalize (1 + f).toUInt32 = k
  by_cases h1 : m.bss.mem32 (offBufState b) = BUF_STATE_IN_FLIGHT.toUInt32
  · by_cases h2 : m.bss.mem32 (offCqeReady b) = k
    · simp [execute, stepInsn, wr, arg, h1, h2]
    · simp [execute, stepInsn, wr, h1, h2]
  · simp [execute, stepInsn, wr, h1]

private theorem exec_enter (cfg : IoRingGuardConfig) (c : Invocation)
    (m : IoRingMachineState cfg) (b : Nat) :
    let code := pattern ⟨"", .enter b⟩
    let v := execute cfg c code.length code m
    if m.bss.mem32 (offBufState b) = BUF_STATE_SQ_QUEUED.toUInt32 ∧
       m.bss.mem32 (offLinkTag b) = IOSQE_IO_HARDLINK.toUInt32 then
      let args : Args := ⟨m.bss.ringFd, 3, m.regs .rdx, m.regs .r10, 0, 0⟩
      match guardEnter cfg m.world m.bss.ringFd 3 (m.regs .rdx).toUInt32 (m.regs .r10).toUInt32 c.result with
      | some w' =>
        if !negative c.result ∧ c.result = 3 then
          v.regs .rax = 3 ∧
          v.issued = some ⟨SYS_IO_URING_ENTER.toUInt64, args, 3⟩ ∧
          v.world = w' ∧
          v.bss = ((m.bss.wr32 (offBufState b) BUF_STATE_IN_FLIGHT.toUInt32).wr32 OFF_SQ_ARMED 0) ∧
          v.sqChain = m.sqChain ∧ v.inFlightChains = m.inFlightChains ∧ v.completedChains = m.completedChains
        else
          v.regs .rax = eperm ∧
          v.issued = some ⟨SYS_IO_URING_ENTER.toUInt64, args, if negative c.result then c.result else eperm⟩ ∧
          v.world = m.world ∧ v.bss = m.bss ∧
          v.sqChain = m.sqChain ∧ v.inFlightChains = m.inFlightChains ∧ v.completedChains = m.completedChains
      | none =>
        v.regs .rax = eperm ∧
        v.issued = some ⟨SYS_IO_URING_ENTER.toUInt64, args, if negative c.result then c.result else eperm⟩ ∧
        v.world = m.world ∧ v.bss = m.bss ∧
        v.sqChain = m.sqChain ∧ v.inFlightChains = m.inFlightChains ∧ v.completedChains = m.completedChains
    else
      v.regs .rax = eperm ∧ v.issued = m.issued ∧ v.world = m.world ∧ v.bss = m.bss ∧
      v.sqChain = m.sqChain ∧ v.inFlightChains = m.inFlightChains ∧ v.completedChains = m.completedChains := by
  dsimp only
  have hneg3 : negative 3 = false := by decide
  have hnegep : negative eperm = true := by decide
  by_cases h1 : m.bss.mem32 (offBufState b) = BUF_STATE_SQ_QUEUED.toUInt32
  · by_cases h2 : m.bss.mem32 (offLinkTag b) = IOSQE_IO_HARDLINK.toUInt32
    · simp only [h1, h2, and_self, ↓reduceIte]
      cases hge : guardEnter cfg m.world m.bss.ringFd 3 (m.regs .rdx).toUInt32 (m.regs .r10).toUInt32 c.result with
      | none =>
        by_cases hc : negative c.result = true
        · simp [pattern, execute, stepInsn, wr, arg, arguments, OFF_RING_FD, SYS_IO_URING_ENTER,
            h1, h2, hc]
        · have hc' : negative c.result = false := Bool.eq_false_iff.mpr hc
          by_cases h3 : c.result = 3
          · rw [h3] at hge
            simp [pattern, execute, stepInsn, wr, arg, arguments, OFF_RING_FD, SYS_IO_URING_ENTER,
              h1, h2, hge, h3, hneg3, hnegep]
          · simp [pattern, execute, stepInsn, wr, arg, arguments, OFF_RING_FD, SYS_IO_URING_ENTER,
              h1, h2, hc', h3, hnegep]
      | some w' =>
        by_cases hc : negative c.result = true
        · simp [pattern, execute, stepInsn, wr, arg, arguments, OFF_RING_FD, SYS_IO_URING_ENTER,
            h1, h2, hc]
        · have hc' : negative c.result = false := Bool.eq_false_iff.mpr hc
          by_cases h3 : c.result = 3
          · rw [h3] at hge
            simp [pattern, execute, stepInsn, wr, arg, arguments, OFF_RING_FD, SYS_IO_URING_ENTER,
              h1, h2, hge, h3, hneg3]
          · simp [pattern, execute, stepInsn, wr, arg, arguments, OFF_RING_FD, SYS_IO_URING_ENTER,
              h1, h2, hc', h3, hnegep]
    · simp [pattern, execute, stepInsn, wr, h1, h2]
  · simp [pattern, execute, stepInsn, wr, h1]

/-! ### Preservation of `MachineInv` under `invokeBytes` and `kernelCompleteChainStep` -/

theorem invokeBytes_preserves {spec : X86IoRingSpec} {procs : List GuardProc}
    (ok : checkX86IoRingGuardModule spec procs = true)
    (m : IoRingMachineState spec.cfg) (hm : MachineInv spec.cfg m) (c : Invocation) :
    MachineInv spec.cfg (invokeBytes spec procs m c) ∧
    GuardProgress m.world (invokeBytes spec procs m c).world := by
  have hspec := module_spec ok
  unfold invokeBytes
  rw [decoded_export ok c.index]
  cases ho : spec.ops[c.index]? with
  | none =>
    simp only [Option.map_none]
    exact ⟨⟨hm.numBufs_le, hm.numFds_le, hm.guard_inv, hm.ring_fd_bss, hm.buf_bss, hm.fd_bss,
      hm.link_bss, hm.sq_armed_bss, hm.sq_eq, hm.sq_buf_queued, hm.sq_only_queued,
      hm.inFlight_eq, hm.inFlight_cids_nodup, hm.inFlight_not_failed, hm.cq_eq,
      hm.cq_shape, hm.cq_head_ready, hm.fd_nodup, hm.fd_opening_iff⟩, GuardProgress.refl _⟩
  | some op =>
    simp only [Option.map_some]
    have hop_ok := spec_op_valid hspec (List.mem_of_getElem? ho)
    have hnegep : negative eperm = true := by decide
    have hneg0 : negative 0 = false := by decide
    have hneg3 : negative 3 = false := by decide
    cases hact : op.action with
    | submitChain b f reqLen =>
      simp only [checkX86IoRingOp, hact, Bool.and_eq_true, decide_eq_true_eq] at hop_ok
      rcases hop_ok with ⟨hb_lt, hf_lt⟩
      have hex := exec_submitChain spec.cfg c { m with regs := c.regs, zf := false, sf := false, issued := none } b f reqLen
      have hpat : pattern op = pattern ⟨"", .submitChain b f reqLen⟩ := by simp [pattern, hact]
      rw [← hpat] at hex
      dsimp only at hex
      split at hex
      · rename_i hcond
        rcases hcond with ⟨hb_bss, hf_bss, hsq_bss, hdi⟩
        rcases hex with ⟨hrax, _, hw_eq, hbss_eq, hsqc_eq, hifc_eq, hcqc_eq⟩
        have bf_lt : b < MAX_SLOTS := Nat.lt_of_lt_of_le hb_lt hm.numBufs_le
        have ff_lt : f < MAX_SLOTS := Nat.lt_of_lt_of_le hf_lt hm.numFds_le
        let bf : Fin spec.cfg.numBufs := ⟨b, hb_lt⟩
        let ff : Fin spec.cfg.numFds := ⟨f, hf_lt⟩
        have hb_own : m.world.priv.buf bf = .owned :=
          bufState_code_inj ((hm.buf_bss bf).symm.trans hb_bss)
        have hf_cl : m.world.priv.fd ff = .closed :=
          fdState_code_inj ((hm.fd_bss ff).symm.trans hf_bss)
        have hsq_none : m.sqChain = none := by
          have hs := hm.sq_armed_bss
          rw [hsq_bss] at hs
          cases hsc : m.sqChain with
          | none => rfl
          | some _ => simp [hsc] at hs
        have hring_own : m.world.ring.buf bf = .owned := by
          have := hm.guard_inv.buf_match bf; rw [hb_own] at this; exact this
        have hring_cl : m.world.ring.fd ff = .closed := by
          have := hm.guard_inv.fd_match ff; rw [hf_cl] at this; exact this
        have hring_sq : m.world.ring.sq = [] := by rw [hm.sq_eq, hsq_none]
        have hcap3 : 3 ≤ spec.cfg.sqCap := hm.guard_inv.pool_ok.2.2.1
        have hsub : guardSubmitChain spec.cfg m.world bf ff reqLen .hardLink =
            some { m.world with
              priv := { m.world.priv with
                buf := updFun m.world.priv.buf bf .sqQueued
                fd := updFun m.world.priv.fd ff .opening
                linkTag := updFun m.world.priv.linkTag bf .hardLink }
              ring := { m.world.ring with
                buf := updFun m.world.ring.buf bf .sqQueued
                fd := updFun m.world.ring.fd ff .opening
                sq := chainSqes bf ff reqLen m.world.ring.nextChainId
                sqTail := m.world.ring.sqTail + 3
                lastCpuBuf := none
                nextChainId := m.world.ring.nextChainId + 1 } } := by
          simp [guardSubmitChain, submitOpenReadCloseChain, hb_own, hf_cl, hring_own,
            hring_cl, hring_sq, hcap3, chainSqes]
        have hpres := guard_tryStep_preserves hm.guard_inv (c := .submitChain bf ff reqLen .hardLink) hsub
        simp only [hrax, hneg0, Bool.false_eq_true, ↓reduceIte, hb_lt, hf_lt, ↓reduceDIte, hw_eq]
        change MachineInv spec.cfg
          (match guardSubmitChain spec.cfg m.world bf ff reqLen .hardLink with
            | some w' => { (execute spec.cfg c (pattern op).length (pattern op)
                { m with regs := c.regs, zf := false, sf := false, issued := none }) with
                world := w', sqChain := some ⟨bf, ff, reqLen, m.world.ring.nextChainId⟩ }
            | none => execute spec.cfg c (pattern op).length (pattern op)
                { m with regs := c.regs, zf := false, sf := false, issued := none }) ∧
          GuardProgress m.world
            (match guardSubmitChain spec.cfg m.world bf ff reqLen .hardLink with
              | some w' => { (execute spec.cfg c (pattern op).length (pattern op)
                  { m with regs := c.regs, zf := false, sf := false, issued := none }) with
                  world := w', sqChain := some ⟨bf, ff, reqLen, m.world.ring.nextChainId⟩ }
              | none => execute spec.cfg c (pattern op).length (pattern op)
                  { m with regs := c.regs, zf := false, sf := false, issued := none }).world
        rw [hsub]
        dsimp only
        refine ⟨⟨hm.numBufs_le, hm.numFds_le, hpres.1, by rw [hbss_eq]; exact hm.ring_fd_bss,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpres.2⟩
        · intro b'
          have hb'_lt : b'.val < MAX_SLOTS := Nat.lt_of_lt_of_le b'.isLt hm.numBufs_le
          rw [hbss_eq]
          simp only [IoRingBss.wr32_other _ _ (offBuf_ne_sq hb'_lt),
            IoRingBss.wr32_other _ _ (offBuf_ne_link hb'_lt bf_lt),
            IoRingBss.wr32_other _ _ (offBuf_ne_fd hb'_lt ff_lt)]
          by_cases he : b' = bf
          · subst he; simp [bf, BufState.code]
          · have hne : b'.val ≠ b := fun h => he (Fin.ext h)
            simp [IoRingBss.wr32_other _ _ (offBuf_ne_buf hb'_lt bf_lt hne),
              updFun_other _ _ he, hm.buf_bss b']
        · intro f'
          have hf'_lt : f'.val < MAX_SLOTS := Nat.lt_of_lt_of_le f'.isLt hm.numFds_le
          rw [hbss_eq]
          simp only [IoRingBss.wr32_other _ _ (offFd_ne_sq hf'_lt),
            IoRingBss.wr32_other _ _ (offFd_ne_link hf'_lt bf_lt)]
          by_cases he : f' = ff
          · subst he; simp [ff, FdState.code]
          · have hne : f'.val ≠ f := fun h => he (Fin.ext h)
            simp [IoRingBss.wr32_other _ _ (offFd_ne_fd hf'_lt ff_lt hne),
              IoRingBss.wr32_other _ _ (offBuf_ne_fd bf_lt hf'_lt).symm,
              updFun_other _ _ he, hm.fd_bss f']
        · intro b'
          have hb'_lt : b'.val < MAX_SLOTS := Nat.lt_of_lt_of_le b'.isLt hm.numBufs_le
          rw [hbss_eq]
          simp only [IoRingBss.wr32_other _ _ (offLink_ne_sq hb'_lt)]
          by_cases he : b' = bf
          · subst he; simp [bf, LinkKind.sqeFlag]
          · have hne : b'.val ≠ b := fun h => he (Fin.ext h)
            simp [IoRingBss.wr32_other _ _ (offLink_ne_link hb'_lt bf_lt hne),
              IoRingBss.wr32_other _ _ (offFd_ne_link ff_lt hb'_lt).symm,
              IoRingBss.wr32_other _ _ (offBuf_ne_link bf_lt hb'_lt).symm,
              updFun_other _ _ he, hm.link_bss b']
        · rw [hbss_eq]; simp
        · rfl
        · intro ch hch
          injection hch with hch; subst ch
          refine ⟨by simp, by simp, hm.guard_inv.ring_wf.chain_fresh _ (Nat.le_refl _), ?_⟩
          intro ch' hch'
          rw [hifc_eq] at hch'
          have hmem : ⟨.openDirect, none, some ch'.fd, 0, .softLink, ch'.cid⟩ ∈ m.world.ring.inFlight := by
            rw [hm.inFlight_eq]
            exact List.mem_flatMap.mpr ⟨ch', hch', by simp [chainSqes]⟩
          have hlt := hm.guard_inv.ring_wf.inFlight_chain_lt _ hmem
          exact Nat.ne_of_lt hlt
        · intro b' hb'
          by_cases he : b' = bf
          · subst he; exact ⟨_, rfl, rfl⟩
          · dsimp only at hb'
            rw [updFun_other _ _ he] at hb'
            obtain ⟨ch, hch, _⟩ := hm.sq_only_queued b' hb'
            rw [hsq_none] at hch; contradiction
        · rw [hifc_eq]; exact hm.inFlight_eq
        · rw [hifc_eq]; exact hm.inFlight_cids_nodup
        · intro ch hch; rw [hifc_eq] at hch; exact hm.inFlight_not_failed ch hch
        · rw [hcqc_eq]; exact hm.cq_eq
        · intro ch hch
          rw [hcqc_eq] at hch
          have hsh := hm.cq_shape ch hch
          have hne_b : ch.buf ≠ bf := by
            intro heq; rw [heq, hb_own] at hsh; exact absurd hsh.2.2.2.2.2.2.2.2.2.2 (by decide)
          have hne_f : ch.fd ≠ ff := by
            intro heq; rw [heq, hring_cl] at hsh; exact absurd hsh.2.2.2.2.2.2.2.2.2.1 (by decide)
          refine ⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2.1, hsh.2.2.2.2.2.1,
            hsh.2.2.2.2.2.2.1, hsh.2.2.2.2.2.2.2.1, hsh.2.2.2.2.2.2.2.2.1,
            by dsimp only; rw [updFun_other _ _ hne_f]; exact hsh.2.2.2.2.2.2.2.2.2.1,
            by dsimp only; rw [updFun_other _ _ hne_b]; exact hsh.2.2.2.2.2.2.2.2.2.2⟩
        · intro b'
          have hb'_lt : b'.val < MAX_SLOTS := Nat.lt_of_lt_of_le b'.isLt hm.numBufs_le
          rw [hbss_eq, hcqc_eq]
          simp only [IoRingBss.wr32_other _ _ (offCqe_ne_sq hb'_lt),
            IoRingBss.wr32_other _ _ (offLink_ne_cqe bf_lt hb'_lt).symm,
            IoRingBss.wr32_other _ _ (offFd_ne_cqe ff_lt hb'_lt).symm,
            IoRingBss.wr32_other _ _ (offBuf_ne_cqe bf_lt hb'_lt).symm]
          exact hm.cq_head_ready b'
        · have hnot : ff ∉ allActiveFds m := by
            intro hin
            have := (hm.fd_opening_iff ff).mpr hin
            rw [hf_cl] at this; contradiction
          have hnd := hm.fd_nodup
          simp only [allActiveFds, hsq_none, Option.toList_none, List.map_nil, List.nil_append] at hnot hnd
          simp only [allActiveFds, hifc_eq, hcqc_eq, Option.toList_some, List.map_cons,
            List.map_nil, List.cons_append, List.nil_append]
          exact List.nodup_cons.mpr ⟨hnot, hnd⟩
        · intro f'
          simp only [allActiveFds, hifc_eq, hcqc_eq, Option.toList_some, List.map_cons,
            List.map_nil, List.cons_append, List.nil_append, List.mem_cons]
          by_cases he : f' = ff
          · subst he; simp
          · rw [updFun_other _ _ he]
            have := hm.fd_opening_iff f'
            simp only [allActiveFds, hsq_none, Option.toList_none, List.map_nil, List.nil_append] at this
            simpa [he] using this
      · rcases hex with ⟨hrax, _, hw_eq, hbss_eq, hsqc_eq, hifc_eq, hcqc_eq⟩
        simp only [hrax, hnegep, ↓reduceIte]
        exact ⟨⟨hm.numBufs_le, hm.numFds_le, hw_eq.symm ▸ hm.guard_inv, hbss_eq.symm ▸ hm.ring_fd_bss,
          fun b' => by rw [hbss_eq, hw_eq]; exact hm.buf_bss b',
          fun f' => by rw [hbss_eq, hw_eq]; exact hm.fd_bss f',
          fun b' => by rw [hbss_eq, hw_eq]; exact hm.link_bss b',
          by rw [hbss_eq, hsqc_eq]; exact hm.sq_armed_bss,
          by rw [hw_eq, hsqc_eq]; exact hm.sq_eq,
          by rw [hw_eq, hsqc_eq, hifc_eq]; exact hm.sq_buf_queued,
          by rw [hw_eq, hsqc_eq]; exact hm.sq_only_queued,
          by rw [hw_eq, hifc_eq]; exact hm.inFlight_eq,
          by rw [hifc_eq]; exact hm.inFlight_cids_nodup,
          by rw [hw_eq, hifc_eq]; exact hm.inFlight_not_failed,
          by rw [hw_eq, hcqc_eq]; exact hm.cq_eq,
          by rw [hw_eq, hcqc_eq]; exact hm.cq_shape,
          fun b' => by rw [hbss_eq, hcqc_eq]; exact hm.cq_head_ready b',
          by simpa [allActiveFds, hsqc_eq, hifc_eq, hcqc_eq] using hm.fd_nodup,
          fun f' => by simpa [allActiveFds, hw_eq, hsqc_eq, hifc_eq, hcqc_eq] using hm.fd_opening_iff f'⟩,
          hw_eq.symm ▸ GuardProgress.refl _⟩
    | enter b =>
      simp only [checkX86IoRingOp, hact, decide_eq_true_eq] at hop_ok
      have hb_lt : b < spec.cfg.numBufs := hop_ok
      have bf_lt : b < MAX_SLOTS := Nat.lt_of_lt_of_le hb_lt hm.numBufs_le
      let bf : Fin spec.cfg.numBufs := ⟨b, hb_lt⟩
      have hex := exec_enter spec.cfg c { m with regs := c.regs, zf := false, sf := false, issued := none } b
      have hpat : pattern op = pattern ⟨"", .enter b⟩ := by simp [pattern, hact]
      rw [← hpat] at hex
      dsimp only at hex
      split at hex
      · rename_i hcond
        rcases hcond with ⟨hb_bss, hlk_bss⟩
        have hb_sq : m.world.priv.buf bf = .sqQueued :=
          bufState_code_inj ((hm.buf_bss bf).symm.trans hb_bss)
        obtain ⟨ch, hsqc, hch_buf⟩ := hm.sq_only_queued bf hb_sq
        have hsq_eq : m.world.ring.sq = chainSqes ch.buf ch.fd ch.reqLen ch.cid := by
          rw [hm.sq_eq, hsqc]
        have hch_props := hm.sq_buf_queued ch hsqc
        cases hge : guardEnter spec.cfg m.world m.bss.ringFd 3 (c.regs .rdx).toUInt32 (c.regs .r10).toUInt32 c.result with
        | none =>
          simp only [hge] at hex
          rcases hex with ⟨hrax, _, hw_eq, hbss_eq, hsqc_eq, hifc_eq, hcqc_eq⟩
          simp only [hrax, hnegep, ↓reduceIte]
          exact ⟨⟨hm.numBufs_le, hm.numFds_le, hw_eq.symm ▸ hm.guard_inv, hbss_eq.symm ▸ hm.ring_fd_bss,
            fun b' => by rw [hbss_eq, hw_eq]; exact hm.buf_bss b',
            fun f' => by rw [hbss_eq, hw_eq]; exact hm.fd_bss f',
            fun b' => by rw [hbss_eq, hw_eq]; exact hm.link_bss b',
            by rw [hbss_eq, hsqc_eq]; exact hm.sq_armed_bss,
            by rw [hw_eq, hsqc_eq]; exact hm.sq_eq,
            by rw [hw_eq, hsqc_eq, hifc_eq]; exact hm.sq_buf_queued,
            by rw [hw_eq, hsqc_eq]; exact hm.sq_only_queued,
            by rw [hw_eq, hifc_eq]; exact hm.inFlight_eq,
            by rw [hifc_eq]; exact hm.inFlight_cids_nodup,
            by rw [hw_eq, hifc_eq]; exact hm.inFlight_not_failed,
            by rw [hw_eq, hcqc_eq]; exact hm.cq_eq,
            by rw [hw_eq, hcqc_eq]; exact hm.cq_shape,
            fun b' => by rw [hbss_eq, hcqc_eq]; exact hm.cq_head_ready b',
            by simpa [allActiveFds, hsqc_eq, hifc_eq, hcqc_eq] using hm.fd_nodup,
            fun f' => by simpa [allActiveFds, hw_eq, hsqc_eq, hifc_eq, hcqc_eq] using hm.fd_opening_iff f'⟩,
            hw_eq.symm ▸ GuardProgress.refl _⟩
        | some w' =>
          simp only [hge] at hex
          split at hex
          · rename_i hret
            rcases hret with ⟨_, hret3⟩
            rcases hex with ⟨hrax, _, hw_eq, hbss_eq, hsqc_eq, hifc_eq, hcqc_eq⟩
            have hpres := guard_tryStep_preserves hm.guard_inv
              (c := .enter m.bss.ringFd 3 (c.regs .rdx).toUInt32 (c.regs .r10).toUInt32 c.result) hge
            have hw'_eq : w' = { m.world with
                priv := { m.world.priv with buf := updFun m.world.priv.buf ch.buf .inFlight }
                ring := { m.world.ring with
                  buf := updFun m.world.ring.buf ch.buf .inFlight
                  sq := []
                  inFlight := m.world.ring.inFlight ++ chainSqes ch.buf ch.fd ch.reqLen ch.cid
                  sqHead := m.world.ring.sqHead + 1 + 1 + 1
                  lastCpuBuf := none }
                enterHistory := ⟨SYS_IO_URING_ENTER.toUInt64, m.bss.ringFd, 3, (c.regs .rdx).toUInt32,
                  (c.regs .r10).toUInt32, 3, [ch.buf.val]⟩ :: m.world.enterHistory } := by
              have hge' := hge
              have h3u64 : (3 : UInt64).toNat = 3 := rfl
              simp only [guardEnter, hret3, hm.ring_fd_bss, hm.guard_inv.ring_fd_eq, hsq_eq,
                h3u64, chainSqes, pickupMany, kernelPickupSq, List.length_cons, List.length_nil] at hge'
              have hcond_ge : (spec.cfg.ringFd = spec.cfg.ringFd ∧ 0 < (3 : UInt32).toNat ∧
                  (3 : UInt32).toNat ≤ 3 ∧ (!negative 3) = true ∧ 0 < 3 ∧
                  3 ≤ (3 : UInt32).toNat) :=
                ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
              simp only [hcond_ge, List.append_assoc, List.cons_append, List.nil_append] at hge'
              injection hge' with hge'
              simpa [hm.ring_fd_bss, hm.guard_inv.ring_fd_eq, chainSqes, List.append_assoc] using hge'.symm
            simp only [hrax, hneg3, Bool.false_eq_true, ↓reduceIte, hsqc_eq, hbss_eq, hw_eq, hifc_eq, hcqc_eq]
            simp only [hsqc]
            refine ⟨⟨hm.numBufs_le, hm.numFds_le, hpres.1, hm.ring_fd_bss,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpres.2⟩
            · intro b'
              have hb'_lt : b'.val < MAX_SLOTS := Nat.lt_of_lt_of_le b'.isLt hm.numBufs_le
              rw [hw'_eq]
              simp only [IoRingBss.wr32_other _ _ (offBuf_ne_sq hb'_lt)]
              by_cases he : b' = ch.buf
              · subst he; rw [hch_buf]; simp [bf, BufState.code]
              · have hne : b'.val ≠ b := fun h => he (Fin.ext (h.trans (congrArg Fin.val hch_buf).symm))
                simp [IoRingBss.wr32_other _ _ (offBuf_ne_buf hb'_lt bf_lt hne),
                  updFun_other _ _ he, hm.buf_bss b']
            · intro f'
              have hf'_lt : f'.val < MAX_SLOTS := Nat.lt_of_lt_of_le f'.isLt hm.numFds_le
              rw [hw'_eq]
              simp only [IoRingBss.wr32_other _ _ (offFd_ne_sq hf'_lt),
                IoRingBss.wr32_other _ _ (offBuf_ne_fd bf_lt hf'_lt).symm]
              exact hm.fd_bss f'
            · intro b'
              have hb'_lt : b'.val < MAX_SLOTS := Nat.lt_of_lt_of_le b'.isLt hm.numBufs_le
              rw [hw'_eq]
              simp only [IoRingBss.wr32_other _ _ (offLink_ne_sq hb'_lt),
                IoRingBss.wr32_other _ _ (offBuf_ne_link bf_lt hb'_lt).symm]
              exact hm.link_bss b'
            · simp
            · rw [hw'_eq]
            · intro _ h; simp at h
            · intro b' hb'
              rw [hw'_eq] at hb'
              by_cases he : b' = ch.buf
              · subst he; simp at hb'
              · dsimp only at hb'
                rw [updFun_other _ _ he] at hb'
                obtain ⟨ch2, hsq2, hbuf2⟩ := hm.sq_only_queued b' hb'
                rw [hsqc] at hsq2; injection hsq2 with hch2; subst hch2
                exact absurd hbuf2.symm he
            · rw [hw'_eq, hm.inFlight_eq, List.flatMap_append, List.flatMap_cons,
                List.flatMap_nil, List.append_nil]
            · rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
              refine ⟨hm.inFlight_cids_nodup, by simp, ?_⟩
              intro x hx y hy
              simp only [List.mem_map, List.mem_singleton] at hx hy
              rcases hx with ⟨ch', hch', rfl⟩
              subst hy
              exact hch_props.2.2.2 ch' hch'
            · intro ch' hch'
              rw [hw'_eq]; rw [List.mem_append, List.mem_singleton] at hch'
              rcases hch' with hch' | rfl
              · exact hm.inFlight_not_failed ch' hch'
              · exact hch_props.2.2.1
            · rw [hw'_eq]; exact hm.cq_eq
            · intro ch' hch'
              have hsh := hm.cq_shape ch' hch'
              have hne_b : ch'.buf ≠ ch.buf := by
                intro heq; rw [heq, hch_props.1] at hsh
                exact absurd hsh.2.2.2.2.2.2.2.2.2.2 (by decide)
              rw [hw'_eq]
              refine ⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2.1, hsh.2.2.2.2.2.1,
                hsh.2.2.2.2.2.2.1, hsh.2.2.2.2.2.2.2.1, hsh.2.2.2.2.2.2.2.2.1,
                hsh.2.2.2.2.2.2.2.2.2.1, by dsimp only; rw [updFun_other _ _ hne_b]; exact hsh.2.2.2.2.2.2.2.2.2.2⟩
            · intro b'
              have hb'_lt : b'.val < MAX_SLOTS := Nat.lt_of_lt_of_le b'.isLt hm.numBufs_le
              simp only [IoRingBss.wr32_other _ _ (offCqe_ne_sq hb'_lt),
                IoRingBss.wr32_other _ _ (offBuf_ne_cqe bf_lt hb'_lt).symm]
              exact hm.cq_head_ready b'
            · have hnd := hm.fd_nodup
              simp only [allActiveFds, hsqc, Option.toList_some, List.map_cons, List.map_nil,
                List.cons_append, List.nil_append] at hnd
              simp only [allActiveFds, Option.toList_none, List.map_nil, List.nil_append,
                List.map_append, List.map_cons]
              exact nodup_move_head_to_mid hnd
            · intro f'
              rw [hw'_eq]
              have hiff := hm.fd_opening_iff f'
              simp only [allActiveFds, hsqc, Option.toList_some, List.map_cons, List.map_nil,
                List.cons_append, List.nil_append, List.mem_append, List.mem_cons] at hiff
              simp only [allActiveFds, Option.toList_none, List.map_nil, List.nil_append,
                List.map_append, List.map_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
              rw [hiff]
              constructor
              · rintro (rfl | (h1 | h2))
                · exact Or.inl (Or.inr rfl)
                · exact Or.inl (Or.inl h1)
                · exact Or.inr h2
              · rintro ((h1 | rfl) | h2)
                · exact Or.inr (Or.inl h1)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr h2)
          · rcases hex with ⟨hrax, _, hw_eq, hbss_eq, hsqc_eq, hifc_eq, hcqc_eq⟩
            simp only [hrax, hnegep, ↓reduceIte]
            exact ⟨⟨hm.numBufs_le, hm.numFds_le, hw_eq.symm ▸ hm.guard_inv, hbss_eq.symm ▸ hm.ring_fd_bss,
              fun b' => by rw [hbss_eq, hw_eq]; exact hm.buf_bss b',
              fun f' => by rw [hbss_eq, hw_eq]; exact hm.fd_bss f',
              fun b' => by rw [hbss_eq, hw_eq]; exact hm.link_bss b',
              by rw [hbss_eq, hsqc_eq]; exact hm.sq_armed_bss,
              by rw [hw_eq, hsqc_eq]; exact hm.sq_eq,
              by rw [hw_eq, hsqc_eq, hifc_eq]; exact hm.sq_buf_queued,
              by rw [hw_eq, hsqc_eq]; exact hm.sq_only_queued,
              by rw [hw_eq, hifc_eq]; exact hm.inFlight_eq,
              by rw [hifc_eq]; exact hm.inFlight_cids_nodup,
              by rw [hw_eq, hifc_eq]; exact hm.inFlight_not_failed,
              by rw [hw_eq, hcqc_eq]; exact hm.cq_eq,
              by rw [hw_eq, hcqc_eq]; exact hm.cq_shape,
              fun b' => by rw [hbss_eq, hcqc_eq]; exact hm.cq_head_ready b',
              by simpa [allActiveFds, hsqc_eq, hifc_eq, hcqc_eq] using hm.fd_nodup,
              fun f' => by simpa [allActiveFds, hw_eq, hsqc_eq, hifc_eq, hcqc_eq] using hm.fd_opening_iff f'⟩,
              hw_eq.symm ▸ GuardProgress.refl _⟩
      · rcases hex with ⟨hrax, _, hw_eq, hbss_eq, hsqc_eq, hifc_eq, hcqc_eq⟩
        simp only [hrax, hnegep, ↓reduceIte]
        exact ⟨⟨hm.numBufs_le, hm.numFds_le, hw_eq.symm ▸ hm.guard_inv, hbss_eq.symm ▸ hm.ring_fd_bss,
          fun b' => by rw [hbss_eq, hw_eq]; exact hm.buf_bss b',
          fun f' => by rw [hbss_eq, hw_eq]; exact hm.fd_bss f',
          fun b' => by rw [hbss_eq, hw_eq]; exact hm.link_bss b',
          by rw [hbss_eq, hsqc_eq]; exact hm.sq_armed_bss,
          by rw [hw_eq, hsqc_eq]; exact hm.sq_eq,
          by rw [hw_eq, hsqc_eq, hifc_eq]; exact hm.sq_buf_queued,
          by rw [hw_eq, hsqc_eq]; exact hm.sq_only_queued,
          by rw [hw_eq, hifc_eq]; exact hm.inFlight_eq,
          by rw [hifc_eq]; exact hm.inFlight_cids_nodup,
          by rw [hw_eq, hifc_eq]; exact hm.inFlight_not_failed,
          by rw [hw_eq, hcqc_eq]; exact hm.cq_eq,
          by rw [hw_eq, hcqc_eq]; exact hm.cq_shape,
          fun b' => by rw [hbss_eq, hcqc_eq]; exact hm.cq_head_ready b',
          by simpa [allActiveFds, hsqc_eq, hifc_eq, hcqc_eq] using hm.fd_nodup,
          fun f' => by simpa [allActiveFds, hw_eq, hsqc_eq, hifc_eq, hcqc_eq] using hm.fd_opening_iff f'⟩,
          hw_eq.symm ▸ GuardProgress.refl _⟩
    | reclaim b f =>
      simp only [checkX86IoRingOp, hact, Bool.and_eq_true, decide_eq_true_eq] at hop_ok
      rcases hop_ok with ⟨hb_lt, hf_lt⟩
      have bf_lt : b < MAX_SLOTS := Nat.lt_of_lt_of_le hb_lt hm.numBufs_le
      have ff_lt : f < MAX_SLOTS := Nat.lt_of_lt_of_le hf_lt hm.numFds_le
      let bf : Fin spec.cfg.numBufs := ⟨b, hb_lt⟩
      let ff : Fin spec.cfg.numFds := ⟨f, hf_lt⟩
      have hex := exec_reclaim spec.cfg c { m with regs := c.regs, zf := false, sf := false, issued := none } b f
      have hpat : pattern op = pattern ⟨"", .reclaim b f⟩ := by simp [pattern, hact]
      rw [← hpat] at hex
      dsimp only at hex
      split at hex
      · rename_i hcond
        rcases hcond with ⟨hb_bss, hcqe_bss⟩
        rcases hex with ⟨hrax, _, hw_eq, hbss_eq, hsqc_eq, hifc_eq, hcqc_eq⟩
        have hready := hm.cq_head_ready bf
        rw [hcqe_bss] at hready
        cases hcc : m.completedChains with
        | nil =>
          simp only [hcc] at hready
          exact absurd hready (u32_one_add_ne_zero ff_lt)
        | cons ch rest =>
          simp only [hcc] at hready
          split at hready
          · rename_i hbuf_eq
            have hfd_val : ch.fd.val = f :=
              u32_one_add_inj (Nat.lt_of_lt_of_le ch.fd.isLt hm.numFds_le) ff_lt hready.symm
            have hfd_eq : ch.fd = ff := Fin.ext hfd_val
            have hch_sh := hm.cq_shape ch (by rw [hcc]; exact List.mem_cons_self ..)
            have hnd := hm.fd_nodup
            simp only [allActiveFds, hcc, List.map_cons] at hnd
            have hfd_not_sq : ∀ c ∈ m.sqChain.toList, c.fd ≠ ch.fd := by
              intro c hc heq
              rw [List.nodup_append] at hnd
              exact hnd.2.2 c.fd (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
                ch.fd (List.mem_cons_self ..) heq
            have hfd_not_if : ∀ c ∈ m.inFlightChains, c.fd ≠ ch.fd := by
              intro c hc heq
              rw [List.nodup_append] at hnd
              exact hnd.2.2 c.fd (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
                ch.fd (List.mem_cons_self ..) heq
            have hfd_not_rest : ∀ c ∈ rest, c.fd ≠ ch.fd := by
              intro c hc heq
              rw [List.nodup_append] at hnd
              have hcons := List.nodup_cons.mp hnd.2.1
              exact hcons.1 (heq ▸ List.mem_map.mpr ⟨c, hc, rfl⟩)
            have hcnt_sq : countFdSq m.world.ring.sq ch.fd = 0 := by
              rw [hm.sq_eq]
              cases hsq : m.sqChain with
              | none => rfl
              | some sc =>
                have hne := hfd_not_sq sc (by simp [hsq])
                simp [chainSqes, countFdSq, hne]
            have hcnt_if : countFdSq m.world.ring.inFlight ch.fd = 0 := by
              rw [hm.inFlight_eq]
              exact countFdSq_flatMap_chainSqes_zero hfd_not_if
            have hcnt_rest : countFdCq (rest.flatMap CompletedChain.cqes) ch.fd = 0 :=
              countFdCq_flatMap_completed_zero
                (fun c hc => let s := hm.cq_shape c (by rw [hcc]; exact List.mem_cons_of_mem _ hc);
                  ⟨s.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1⟩)
                hfd_not_rest
            have hcq_eq : m.world.ring.cq = ch.c1 :: ch.c2 :: ch.c3 :: rest.flatMap CompletedChain.cqes := by
              rw [hm.cq_eq, hcc]; rfl
            let w1 := guardStep spec.cfg m.world .reclaimHeadCqe
            let w2 := guardStep spec.cfg w1 .reclaimHeadCqe
            let w3 := guardStep spec.cfg w2 .reclaimHeadCqe
            have hp1 := guard_step_preserves spec.cfg m.world hm.guard_inv .reclaimHeadCqe
            have hp2 := guard_step_preserves spec.cfg w1 hp1.1 .reclaimHeadCqe
            have hp3 := guard_step_preserves spec.cfg w2 hp2.1 .reclaimHeadCqe
            have hw3_eq : w3 = { m.world with
                priv := { m.world.priv with
                  buf := updFun m.world.priv.buf ch.buf .reclaimed
                  fd := updFun m.world.priv.fd ch.fd .closed }
                ring := { m.world.ring with
                  buf := updFun m.world.ring.buf ch.buf .reclaimed
                  fd := updFun m.world.ring.fd ch.fd .closed
                  cq := rest.flatMap CompletedChain.cqes
                  cqHead := m.world.ring.cqHead + 1 + 1 + 1
                  lastCpuBuf := none } } := by
              simp only [w3, w2, w1, guardStep, tryStep, guardReclaimHeadCqe, cpuReclaimCqe,
                hcq_eq, hch_sh.1, hch_sh.2.1, hch_sh.2.2.2.1, hch_sh.2.2.2.2.1,
                hch_sh.2.2.2.2.2.2.1, hch_sh.2.2.2.2.2.2.2.1, hch_sh.2.2.2.2.2.2.2.2.1,
                hch_sh.2.2.2.2.2.2.2.2.2.1, hcnt_sq, hcnt_if, hcnt_rest, and_self, ↓reduceIte,
                Option.getD_some]
            have hprog3 : GuardProgress m.world w3 := (hp1.2.trans hp2.2).trans hp3.2
            dsimp only [w3, w2, w1] at hw3_eq
            simp only [hcc] at hrax hw_eq hbss_eq hsqc_eq hifc_eq hcqc_eq
            simp only [hrax, hneg0, Bool.false_eq_true, ↓reduceIte, hcqc_eq, hw_eq, hbss_eq, hsqc_eq, hifc_eq]
            refine ⟨⟨hm.numBufs_le, hm.numFds_le, hp3.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hprog3⟩
            · cases rest with
              | nil => simp [syncCqeHeadBss, IoRingBss.wr32, hm.ring_fd_bss]
              | cons ch' _ => simp [syncCqeHeadBss, IoRingBss.wr32, hm.ring_fd_bss]
            · intro b'
              have hb'_lt : b'.val < MAX_SLOTS := Nat.lt_of_lt_of_le b'.isLt hm.numBufs_le
              have hsync : (syncCqeHeadBss
                  (((m.bss.wr32 (offBufState b) BUF_STATE_RECLAIMED.toUInt32).wr32
                    (offFdState f) FD_STATE_CLOSED.toUInt32).wr32 (offCqeReady b) 0) rest).mem32
                  (offBufState b'.val) =
                  (((m.bss.wr32 (offBufState b) BUF_STATE_RECLAIMED.toUInt32).wr32
                    (offFdState f) FD_STATE_CLOSED.toUInt32).wr32 (offCqeReady b) 0).mem32
                  (offBufState b'.val) := by
                cases rest with
                | nil => rfl
                | cons ch' _ =>
                  have hlt := Nat.lt_of_lt_of_le ch'.buf.isLt hm.numBufs_le
                  simp [syncCqeHeadBss, IoRingBss.wr32_other _ _ (offBuf_ne_cqe hb'_lt hlt)]
              dsimp only
              rw [hsync, hw3_eq]
              simp only [IoRingBss.wr32_other _ _ (offBuf_ne_cqe hb'_lt bf_lt),
                IoRingBss.wr32_other _ _ (offBuf_ne_fd hb'_lt ff_lt)]
              by_cases he : b' = ch.buf
              · subst he; rw [hbuf_eq]; simp [bf, BufState.code]
              · have hne : b'.val ≠ b := fun h => he (Fin.ext (h.trans (congrArg Fin.val hbuf_eq).symm))
                simp [IoRingBss.wr32_other _ _ (offBuf_ne_buf hb'_lt bf_lt hne),
                  updFun_other _ _ he, hm.buf_bss b']
            · intro f'
              have hf'_lt : f'.val < MAX_SLOTS := Nat.lt_of_lt_of_le f'.isLt hm.numFds_le
              have hsync : (syncCqeHeadBss
                  (((m.bss.wr32 (offBufState b) BUF_STATE_RECLAIMED.toUInt32).wr32
                    (offFdState f) FD_STATE_CLOSED.toUInt32).wr32 (offCqeReady b) 0) rest).mem32
                  (offFdState f'.val) =
                  (((m.bss.wr32 (offBufState b) BUF_STATE_RECLAIMED.toUInt32).wr32
                    (offFdState f) FD_STATE_CLOSED.toUInt32).wr32 (offCqeReady b) 0).mem32
                  (offFdState f'.val) := by
                cases rest with
                | nil => rfl
                | cons ch' _ =>
                  have hlt := Nat.lt_of_lt_of_le ch'.buf.isLt hm.numBufs_le
                  simp [syncCqeHeadBss, IoRingBss.wr32_other _ _ (offFd_ne_cqe hf'_lt hlt)]
              dsimp only
              rw [hsync, hw3_eq]
              simp only [IoRingBss.wr32_other _ _ (offFd_ne_cqe hf'_lt bf_lt)]
              by_cases he : f' = ch.fd
              · subst he; rw [hfd_eq]; simp [ff, FdState.code]
              · have hne : f'.val ≠ f := fun h => he (Fin.ext (h.trans (congrArg Fin.val hfd_eq).symm))
                simp [IoRingBss.wr32_other _ _ (offFd_ne_fd hf'_lt ff_lt hne),
                  IoRingBss.wr32_other _ _ (offBuf_ne_fd bf_lt hf'_lt).symm,
                  updFun_other _ _ he, hm.fd_bss f']
            · intro b'
              have hb'_lt : b'.val < MAX_SLOTS := Nat.lt_of_lt_of_le b'.isLt hm.numBufs_le
              have hsync : (syncCqeHeadBss
                  (((m.bss.wr32 (offBufState b) BUF_STATE_RECLAIMED.toUInt32).wr32
                    (offFdState f) FD_STATE_CLOSED.toUInt32).wr32 (offCqeReady b) 0) rest).mem32
                  (offLinkTag b'.val) =
                  (((m.bss.wr32 (offBufState b) BUF_STATE_RECLAIMED.toUInt32).wr32
                    (offFdState f) FD_STATE_CLOSED.toUInt32).wr32 (offCqeReady b) 0).mem32
                  (offLinkTag b'.val) := by
                cases rest with
                | nil => rfl
                | cons ch' _ =>
                  have hlt := Nat.lt_of_lt_of_le ch'.buf.isLt hm.numBufs_le
                  simp [syncCqeHeadBss, IoRingBss.wr32_other _ _ (offLink_ne_cqe hb'_lt hlt)]
              dsimp only
              rw [hsync, hw3_eq]
              simp only [IoRingBss.wr32_other _ _ (offLink_ne_cqe hb'_lt bf_lt),
                IoRingBss.wr32_other _ _ (offFd_ne_link ff_lt hb'_lt).symm,
                IoRingBss.wr32_other _ _ (offBuf_ne_link bf_lt hb'_lt).symm]
              exact hm.link_bss b'
            · have hsync : (syncCqeHeadBss
                  (((m.bss.wr32 (offBufState b) BUF_STATE_RECLAIMED.toUInt32).wr32
                    (offFdState f) FD_STATE_CLOSED.toUInt32).wr32 (offCqeReady b) 0) rest).mem32
                  OFF_SQ_ARMED =
                  (((m.bss.wr32 (offBufState b) BUF_STATE_RECLAIMED.toUInt32).wr32
                    (offFdState f) FD_STATE_CLOSED.toUInt32).wr32 (offCqeReady b) 0).mem32
                  OFF_SQ_ARMED := by
                cases rest with
                | nil => rfl
                | cons ch' _ =>
                  have hlt := Nat.lt_of_lt_of_le ch'.buf.isLt hm.numBufs_le
                  simp [syncCqeHeadBss, IoRingBss.wr32_other _ _ (offCqe_ne_sq hlt).symm]
              dsimp only
              rw [hsync]
              simp only [IoRingBss.wr32_other _ _ (offCqe_ne_sq bf_lt).symm,
                IoRingBss.wr32_other _ _ (offFd_ne_sq ff_lt).symm,
                IoRingBss.wr32_other _ _ (offBuf_ne_sq bf_lt).symm]
              exact hm.sq_armed_bss
            · dsimp only; rw [hw3_eq]; exact hm.sq_eq
            · intro sc hsc
              have hsp := hm.sq_buf_queued sc hsc
              have hne_b : sc.buf ≠ ch.buf := by
                intro heq; rw [← heq, hsp.1] at hch_sh
                exact absurd hch_sh.2.2.2.2.2.2.2.2.2.2 (by decide)
              dsimp only; rw [hw3_eq]
              exact ⟨by dsimp only; rw [updFun_other _ _ hne_b]; exact hsp.1, hsp.2⟩
            · intro b' hb'
              dsimp only at hb'; rw [hw3_eq] at hb'
              by_cases he : b' = ch.buf
              · subst he; simp at hb'
              · dsimp only at hb'; rw [updFun_other _ _ he] at hb'
                exact hm.sq_only_queued b' hb'
            · dsimp only; rw [hw3_eq]; exact hm.inFlight_eq
            · exact hm.inFlight_cids_nodup
            · intro sc hsc; dsimp only; rw [hw3_eq]; exact hm.inFlight_not_failed sc hsc
            · dsimp only; rw [hw3_eq]
            · intro ch' hch'
              have hsh := hm.cq_shape ch' (by rw [hcc]; exact List.mem_cons_of_mem _ hch')
              have hne_f : ch'.fd ≠ ch.fd := hfd_not_rest ch' hch'
              have hne_b : ch'.buf ≠ ch.buf := by
                intro heq
                have h2 : countBufCq m.world.ring.cq ch.buf ≥ 2 := by
                  rw [hcq_eq, countBufCq, List.countP_cons, List.countP_cons, List.countP_cons,
                    hch_sh.2.1, hch_sh.2.2.2.2.1, hch_sh.2.2.2.2.2.2.2.1]
                  have hpos : 0 < countBufCq (rest.flatMap CompletedChain.cqes) ch.buf := by
                    unfold countBufCq
                    exact List.countP_pos_iff.mpr ⟨ch'.c2,
                      List.mem_flatMap.mpr ⟨ch', hch', by simp [CompletedChain.cqes]⟩,
                      by simp [hsh.2.2.2.2.1, heq]⟩
                  unfold countBufCq at hpos
                  simp only [beq_self_eq_true, ↓reduceIte]; omega
                have h1 := (no_double_submit hm.guard_inv.ring_wf ch.buf).1
                omega
              dsimp only; rw [hw3_eq]
              refine ⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2.1, hsh.2.2.2.2.2.1,
                hsh.2.2.2.2.2.2.1, hsh.2.2.2.2.2.2.2.1, hsh.2.2.2.2.2.2.2.2.1,
                by dsimp only; rw [updFun_other _ _ hne_f]; exact hsh.2.2.2.2.2.2.2.2.2.1,
                by dsimp only; rw [updFun_other _ _ hne_b]; exact hsh.2.2.2.2.2.2.2.2.2.2⟩
            · intro b'
              have hb'_lt : b'.val < MAX_SLOTS := Nat.lt_of_lt_of_le b'.isLt hm.numBufs_le
              have hbase : (((m.bss.wr32 (offBufState b) BUF_STATE_RECLAIMED.toUInt32).wr32
                  (offFdState f) FD_STATE_CLOSED.toUInt32).wr32 (offCqeReady b) 0).mem32
                  (offCqeReady b'.val) = 0 := by
                by_cases he : b' = bf
                · subst he; simp [bf]
                · have hne : b'.val ≠ b := fun h => he (Fin.ext h)
                  simp only [IoRingBss.wr32_other _ _ (offCqe_ne_cqe hb'_lt bf_lt hne),
                    IoRingBss.wr32_other _ _ (offFd_ne_cqe ff_lt hb'_lt).symm,
                    IoRingBss.wr32_other _ _ (offBuf_ne_cqe bf_lt hb'_lt).symm]
                  have hr' := hm.cq_head_ready b'
                  simp only [hcc, hbuf_eq, Ne.symm he, ↓reduceIte] at hr'
                  exact hr'
              cases rest with
              | nil => exact hbase
              | cons ch' _ =>
                simp only [syncCqeHeadBss]
                have hlt := Nat.lt_of_lt_of_le ch'.buf.isLt hm.numBufs_le
                by_cases he : ch'.buf = b'
                · subst he; simp
                · have hne : b'.val ≠ ch'.buf.val := fun h => he (Fin.ext h.symm)
                  simp [IoRingBss.wr32_other _ _ (offCqe_ne_cqe hb'_lt hlt hne), he, hbase]
            · rw [List.nodup_append] at hnd
              have hnd' := List.nodup_cons.mp hnd.2.1
              simp only [allActiveFds]
              rw [List.nodup_append]
              exact ⟨hnd.1, hnd'.2, fun x hx y hy => hnd.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩
            · intro f'
              dsimp only; rw [hw3_eq]
              by_cases he : f' = ch.fd
              · subst he
                simp only [updFun_same, reduceCtorEq, false_iff, allActiveFds,
                  List.mem_append, List.mem_map, not_or, not_exists, not_and]
                exact ⟨⟨fun c hc hEq => hfd_not_sq c hc hEq, fun c hc hEq => hfd_not_if c hc hEq⟩,
                  fun c hc hEq => hfd_not_rest c hc hEq⟩
              · dsimp only; rw [updFun_other _ _ he]
                have hiff := hm.fd_opening_iff f'
                simp only [allActiveFds, hcc, List.map_cons,
                  List.mem_append, List.mem_cons] at hiff ⊢
                rw [hiff]
                constructor
                · rintro (h1 | (rfl | h2))
                  · exact Or.inl h1
                  · exact absurd rfl he
                  · exact Or.inr h2
                · rintro (h1 | h2)
                  · exact Or.inl h1
                  · exact Or.inr (Or.inr h2)
          · exact absurd hready (u32_one_add_ne_zero ff_lt)
      · rcases hex with ⟨hrax, _, hw_eq, hbss_eq, hsqc_eq, hifc_eq, hcqc_eq⟩
        simp only [hrax, hnegep, ↓reduceIte]
        exact ⟨⟨hm.numBufs_le, hm.numFds_le, hw_eq.symm ▸ hm.guard_inv, hbss_eq.symm ▸ hm.ring_fd_bss,
          fun b' => by rw [hbss_eq, hw_eq]; exact hm.buf_bss b',
          fun f' => by rw [hbss_eq, hw_eq]; exact hm.fd_bss f',
          fun b' => by rw [hbss_eq, hw_eq]; exact hm.link_bss b',
          by rw [hbss_eq, hsqc_eq]; exact hm.sq_armed_bss,
          by rw [hw_eq, hsqc_eq]; exact hm.sq_eq,
          by rw [hw_eq, hsqc_eq, hifc_eq]; exact hm.sq_buf_queued,
          by rw [hw_eq, hsqc_eq]; exact hm.sq_only_queued,
          by rw [hw_eq, hifc_eq]; exact hm.inFlight_eq,
          by rw [hifc_eq]; exact hm.inFlight_cids_nodup,
          by rw [hw_eq, hifc_eq]; exact hm.inFlight_not_failed,
          by rw [hw_eq, hcqc_eq]; exact hm.cq_eq,
          by rw [hw_eq, hcqc_eq]; exact hm.cq_shape,
          fun b' => by rw [hbss_eq, hcqc_eq]; exact hm.cq_head_ready b',
          by simpa [allActiveFds, hsqc_eq, hifc_eq, hcqc_eq] using hm.fd_nodup,
          fun f' => by simpa [allActiveFds, hw_eq, hsqc_eq, hifc_eq, hcqc_eq] using hm.fd_opening_iff f'⟩,
          hw_eq.symm ▸ GuardProgress.refl _⟩
    | cpuGate b =>
      simp only [checkX86IoRingOp, hact, decide_eq_true_eq] at hop_ok
      have hb_lt : b < spec.cfg.numBufs := hop_ok
      let bf : Fin spec.cfg.numBufs := ⟨b, hb_lt⟩
      have hex := exec_cpuGate spec.cfg c { m with regs := c.regs, zf := false, sf := false, issued := none } b
      have hpat : pattern op = pattern ⟨"", .cpuGate b⟩ := by simp [pattern, hact]
      rw [← hpat] at hex
      dsimp only at hex
      split at hex
      · rename_i hcond
        rcases hex with ⟨hrax, _, hw_eq, hbss_eq, hsqc_eq, hifc_eq, hcqc_eq⟩
        have hpriv_ok : m.world.priv.buf bf = .owned ∨ m.world.priv.buf bf = .reclaimed := by
          rcases hcond with h | h
          · exact Or.inl (bufState_code_inj ((hm.buf_bss bf).symm.trans h))
          · exact Or.inr (bufState_code_inj ((hm.buf_bss bf).symm.trans h))
        have hring_ok : m.world.ring.buf bf = .owned ∨ m.world.ring.buf bf = .reclaimed := by
          have hbm := hm.guard_inv.buf_match bf
          rcases hpriv_ok with h | h <;> rw [h] at hbm
          · exact Or.inl hbm
          · exact Or.inr hbm
        have hacc : guardStep spec.cfg m.world (.cpuAccess bf) =
            { m.world with
              ring := { m.world.ring with lastCpuBuf := some bf }
              cpuHistory := ⟨bf.val, m.world.priv.buf bf⟩ :: m.world.cpuHistory } := by
          simp [guardStep, tryStep, guardCpuAccess, cpuAccessBuf, hpriv_ok, hring_ok]
        have hpres := guard_step_preserves spec.cfg m.world hm.guard_inv (.cpuAccess bf)
        dsimp only [bf] at hacc
        simp only [hrax, hneg0, Bool.false_eq_true, ↓reduceIte, hb_lt, ↓reduceDIte, hw_eq]
        refine ⟨⟨hm.numBufs_le, hm.numFds_le, hpres.1, by rw [hbss_eq]; exact hm.ring_fd_bss,
          fun b' => by rw [hbss_eq, hacc]; exact hm.buf_bss b',
          fun f' => by rw [hbss_eq, hacc]; exact hm.fd_bss f',
          fun b' => by rw [hbss_eq, hacc]; exact hm.link_bss b',
          by rw [hbss_eq, hsqc_eq]; exact hm.sq_armed_bss,
          by rw [hacc, hsqc_eq]; exact hm.sq_eq,
          by rw [hacc, hsqc_eq, hifc_eq]; exact hm.sq_buf_queued,
          by rw [hacc, hsqc_eq]; exact hm.sq_only_queued,
          by rw [hacc, hifc_eq]; exact hm.inFlight_eq,
          by rw [hifc_eq]; exact hm.inFlight_cids_nodup,
          by rw [hacc, hifc_eq]; exact hm.inFlight_not_failed,
          by rw [hacc, hcqc_eq]; exact hm.cq_eq,
          by rw [hacc, hcqc_eq]; exact hm.cq_shape,
          fun b' => by rw [hbss_eq, hcqc_eq]; exact hm.cq_head_ready b',
          by simpa [allActiveFds, hsqc_eq, hifc_eq, hcqc_eq] using hm.fd_nodup,
          fun f' => by simpa [allActiveFds, hacc, hsqc_eq, hifc_eq, hcqc_eq] using hm.fd_opening_iff f'⟩,
          hpres.2⟩
      · rcases hex with ⟨hrax, _, hw_eq, hbss_eq, hsqc_eq, hifc_eq, hcqc_eq⟩
        simp only [hrax, hnegep, ↓reduceIte]
        exact ⟨⟨hm.numBufs_le, hm.numFds_le, hw_eq.symm ▸ hm.guard_inv, hbss_eq.symm ▸ hm.ring_fd_bss,
          fun b' => by rw [hbss_eq, hw_eq]; exact hm.buf_bss b',
          fun f' => by rw [hbss_eq, hw_eq]; exact hm.fd_bss f',
          fun b' => by rw [hbss_eq, hw_eq]; exact hm.link_bss b',
          by rw [hbss_eq, hsqc_eq]; exact hm.sq_armed_bss,
          by rw [hw_eq, hsqc_eq]; exact hm.sq_eq,
          by rw [hw_eq, hsqc_eq, hifc_eq]; exact hm.sq_buf_queued,
          by rw [hw_eq, hsqc_eq]; exact hm.sq_only_queued,
          by rw [hw_eq, hifc_eq]; exact hm.inFlight_eq,
          by rw [hifc_eq]; exact hm.inFlight_cids_nodup,
          by rw [hw_eq, hifc_eq]; exact hm.inFlight_not_failed,
          by rw [hw_eq, hcqc_eq]; exact hm.cq_eq,
          by rw [hw_eq, hcqc_eq]; exact hm.cq_shape,
          fun b' => by rw [hbss_eq, hcqc_eq]; exact hm.cq_head_ready b',
          by simpa [allActiveFds, hsqc_eq, hifc_eq, hcqc_eq] using hm.fd_nodup,
          fun f' => by simpa [allActiveFds, hw_eq, hsqc_eq, hifc_eq, hcqc_eq] using hm.fd_opening_iff f'⟩,
          hw_eq.symm ▸ GuardProgress.refl _⟩
    | release b =>
      simp only [checkX86IoRingOp, hact, decide_eq_true_eq] at hop_ok
      have hb_lt : b < spec.cfg.numBufs := hop_ok
      have bf_lt : b < MAX_SLOTS := Nat.lt_of_lt_of_le hb_lt hm.numBufs_le
      let bf : Fin spec.cfg.numBufs := ⟨b, hb_lt⟩
      have hex := exec_release spec.cfg c { m with regs := c.regs, zf := false, sf := false, issued := none } b
      have hpat : pattern op = pattern ⟨"", .release b⟩ := by simp [pattern, hact]
      rw [← hpat] at hex
      dsimp only at hex
      split at hex
      · rename_i hrec_bss
        rcases hex with ⟨hrax, _, hw_eq, hbss_eq, hsqc_eq, hifc_eq, hcqc_eq⟩
        have hb_rec : m.world.priv.buf bf = .reclaimed :=
          bufState_code_inj ((hm.buf_bss bf).symm.trans hrec_bss)
        have hring_rec : m.world.ring.buf bf = .reclaimed := by
          have := hm.guard_inv.buf_match bf; rw [hb_rec] at this; exact this
        have hrel : guardStep spec.cfg m.world (.release bf) =
            { m.world with
              priv := { m.world.priv with
                buf := updFun m.world.priv.buf bf .owned
                linkTag := updFun m.world.priv.linkTag bf .none }
              ring := { m.world.ring with
                buf := updFun m.world.ring.buf bf .owned
                lastCpuBuf := some bf } } := by
          simp [guardStep, tryStep, guardRelease, cpuFinishReclaimed, hb_rec, hring_rec]
        have hpres := guard_step_preserves spec.cfg m.world hm.guard_inv (.release bf)
        dsimp only [bf] at hrel
        simp only [hrax, hneg0, Bool.false_eq_true, ↓reduceIte, hb_lt, ↓reduceDIte, hw_eq]
        refine ⟨⟨hm.numBufs_le, hm.numFds_le, hpres.1, by rw [hbss_eq]; exact hm.ring_fd_bss,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpres.2⟩
        · intro b'
          have hb'_lt : b'.val < MAX_SLOTS := Nat.lt_of_lt_of_le b'.isLt hm.numBufs_le
          rw [hbss_eq, hrel]
          simp only [IoRingBss.wr32_other _ _ (offBuf_ne_link hb'_lt bf_lt)]
          by_cases he : b' = ⟨b, hb_lt⟩
          · subst he; simp [BufState.code]
          · have hne : b'.val ≠ b := fun h => he (Fin.ext h)
            simp [IoRingBss.wr32_other _ _ (offBuf_ne_buf hb'_lt bf_lt hne),
              updFun_other _ _ he, hm.buf_bss b']
        · intro f'
          have hf'_lt : f'.val < MAX_SLOTS := Nat.lt_of_lt_of_le f'.isLt hm.numFds_le
          rw [hbss_eq, hrel]
          simp [IoRingBss.wr32_other _ _ (offFd_ne_link hf'_lt bf_lt),
            IoRingBss.wr32_other _ _ (offBuf_ne_fd bf_lt hf'_lt).symm, hm.fd_bss f']
        · intro b'
          have hb'_lt : b'.val < MAX_SLOTS := Nat.lt_of_lt_of_le b'.isLt hm.numBufs_le
          rw [hbss_eq, hrel]
          by_cases he : b' = ⟨b, hb_lt⟩
          · subst he; simp [LinkKind.sqeFlag]
          · have hne : b'.val ≠ b := fun h => he (Fin.ext h)
            simp [IoRingBss.wr32_other _ _ (offLink_ne_link hb'_lt bf_lt hne),
              IoRingBss.wr32_other _ _ (offBuf_ne_link bf_lt hb'_lt).symm,
              updFun_other _ _ he, hm.link_bss b']
        · rw [hbss_eq, hsqc_eq]
          simp [IoRingBss.wr32_other _ _ (offLink_ne_sq bf_lt).symm,
            IoRingBss.wr32_other _ _ (offBuf_ne_sq bf_lt).symm, hm.sq_armed_bss]
        · rw [hrel, hsqc_eq]; exact hm.sq_eq
        · intro sc hsc
          rw [hsqc_eq] at hsc
          have hsp := hm.sq_buf_queued sc hsc
          have hne_b : sc.buf ≠ ⟨b, hb_lt⟩ := by
            intro heq; rw [heq] at hsp
            exact absurd (hb_rec.symm.trans hsp.1) (by decide)
          rw [hrel, hifc_eq]
          exact ⟨by dsimp only; rw [updFun_other _ _ hne_b]; exact hsp.1,
            by dsimp only; rw [updFun_other _ _ hne_b]; exact hsp.2.1, hsp.2.2⟩
        · intro b' hb'
          rw [hrel] at hb'
          by_cases he : b' = ⟨b, hb_lt⟩
          · subst he; simp at hb'
          · dsimp only at hb'; rw [updFun_other _ _ he] at hb'
            rw [hsqc_eq]; exact hm.sq_only_queued b' hb'
        · rw [hrel, hifc_eq]; exact hm.inFlight_eq
        · rw [hifc_eq]; exact hm.inFlight_cids_nodup
        · intro sc hsc; rw [hrel]; rw [hifc_eq] at hsc; exact hm.inFlight_not_failed sc hsc
        · rw [hrel, hcqc_eq]; exact hm.cq_eq
        · intro ch hch
          rw [hcqc_eq] at hch
          have hsh := hm.cq_shape ch hch
          have hne_b : ch.buf ≠ ⟨b, hb_lt⟩ := by
            intro heq; rw [heq] at hsh
            exact absurd (hb_rec.symm.trans hsh.2.2.2.2.2.2.2.2.2.2) (by decide)
          rw [hrel]
          refine ⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2.1, hsh.2.2.2.2.2.1,
            hsh.2.2.2.2.2.2.1, hsh.2.2.2.2.2.2.2.1, hsh.2.2.2.2.2.2.2.2.1,
            hsh.2.2.2.2.2.2.2.2.2.1, by dsimp only; rw [updFun_other _ _ hne_b]; exact hsh.2.2.2.2.2.2.2.2.2.2⟩
        · intro b'
          have hb'_lt : b'.val < MAX_SLOTS := Nat.lt_of_lt_of_le b'.isLt hm.numBufs_le
          rw [hbss_eq, hcqc_eq]
          simp [IoRingBss.wr32_other _ _ (offLink_ne_cqe bf_lt hb'_lt).symm,
            IoRingBss.wr32_other _ _ (offBuf_ne_cqe bf_lt hb'_lt).symm, hm.cq_head_ready b']
        · simpa [allActiveFds, hsqc_eq, hifc_eq, hcqc_eq] using hm.fd_nodup
        · intro f'; simpa [allActiveFds, hrel, hsqc_eq, hifc_eq, hcqc_eq] using hm.fd_opening_iff f'
      · rcases hex with ⟨hrax, _, hw_eq, hbss_eq, hsqc_eq, hifc_eq, hcqc_eq⟩
        simp only [hrax, hnegep, ↓reduceIte]
        exact ⟨⟨hm.numBufs_le, hm.numFds_le, hw_eq.symm ▸ hm.guard_inv, hbss_eq.symm ▸ hm.ring_fd_bss,
          fun b' => by rw [hbss_eq, hw_eq]; exact hm.buf_bss b',
          fun f' => by rw [hbss_eq, hw_eq]; exact hm.fd_bss f',
          fun b' => by rw [hbss_eq, hw_eq]; exact hm.link_bss b',
          by rw [hbss_eq, hsqc_eq]; exact hm.sq_armed_bss,
          by rw [hw_eq, hsqc_eq]; exact hm.sq_eq,
          by rw [hw_eq, hsqc_eq, hifc_eq]; exact hm.sq_buf_queued,
          by rw [hw_eq, hsqc_eq]; exact hm.sq_only_queued,
          by rw [hw_eq, hifc_eq]; exact hm.inFlight_eq,
          by rw [hifc_eq]; exact hm.inFlight_cids_nodup,
          by rw [hw_eq, hifc_eq]; exact hm.inFlight_not_failed,
          by rw [hw_eq, hcqc_eq]; exact hm.cq_eq,
          by rw [hw_eq, hcqc_eq]; exact hm.cq_shape,
          fun b' => by rw [hbss_eq, hcqc_eq]; exact hm.cq_head_ready b',
          by simpa [allActiveFds, hsqc_eq, hifc_eq, hcqc_eq] using hm.fd_nodup,
          fun f' => by simpa [allActiveFds, hw_eq, hsqc_eq, hifc_eq, hcqc_eq] using hm.fd_opening_iff f'⟩,
          hw_eq.symm ▸ GuardProgress.refl _⟩

theorem kernelCompleteChainStep_preserves (cfg : IoRingGuardConfig)
    (m : IoRingMachineState cfg) (hm : MachineInv cfg m)
    (chainIdx : Nat) (openOutcome readOutcome : KernelOutcome) :
    MachineInv cfg (kernelCompleteChainStep cfg m chainIdx openOutcome readOutcome) ∧
    GuardProgress m.world (kernelCompleteChainStep cfg m chainIdx openOutcome readOutcome).world := by
  unfold kernelCompleteChainStep
  split
  · rename_i hcq_room
    cases hsp : splitAtIdx m.inFlightChains chainIdx with
    | none => exact ⟨hm, GuardProgress.refl _⟩
    | some t =>
      rcases t with ⟨preCh, ch, postCh⟩
      simp only []
      split
      · rename_i hval
        simp only [Bool.and_eq_true] at hval
        rcases hval with ⟨hval_open, hval_read⟩
        have hif_split : m.inFlightChains = preCh ++ ch :: postCh := splitAtIdx_eq hsp
        let preSqes := preCh.flatMap (fun x => chainSqes x.buf x.fd x.reqLen x.cid)
        let postSqes := postCh.flatMap (fun x => chainSqes x.buf x.fd x.reqLen x.cid)
        have hif_eq : m.world.ring.inFlight =
            preSqes ++ ⟨.openDirect, none, some ch.fd, 0, .softLink, ch.cid⟩ ::
              ⟨.readFixed, some ch.buf, some ch.fd, ch.reqLen, .hardLink, ch.cid⟩ ::
              ⟨.closeDirect, none, some ch.fd, 0, .none, ch.cid⟩ :: postSqes := by
          rw [hm.inFlight_eq, hif_split, List.flatMap_append, List.flatMap_cons]
          simp [preSqes, postSqes, chainSqes]
        have hcid_nd := hm.inFlight_cids_nodup
        rw [hif_split, List.map_append, List.map_cons] at hcid_nd
        have hpre_ne : ∀ x ∈ preCh, x.cid ≠ ch.cid := by
          intro x hx heq
          rw [List.nodup_append] at hcid_nd
          exact hcid_nd.2.2 x.cid (List.mem_map.mpr ⟨x, hx, rfl⟩) ch.cid (List.mem_cons_self ..) heq
        have hpost_ne : ∀ x ∈ postCh, x.cid ≠ ch.cid := by
          intro x hx heq
          rw [List.nodup_append] at hcid_nd
          have hcons := List.nodup_cons.mp hcid_nd.2.1
          exact hcons.1 (heq ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        have hpre_any : preSqes.any (fun prior => prior.chainId == ch.cid) = false :=
          pre_any_cid_false hpre_ne
        have hcf0 : m.world.ring.chainFailed ch.cid = false :=
          hm.inFlight_not_failed ch (by rw [hif_split]; simp)
        have hcq0 : m.world.ring.cq.length < cfg.cqCap := by omega
        have hcq1 : m.world.ring.cq.length + 1 < cfg.cqCap := by omega
        have hcq2 : m.world.ring.cq.length + 2 < cfg.cqCap := by omega
        have hsp1 := splitAtIdx_append_mid preSqes
          (⟨.readFixed, some ch.buf, some ch.fd, ch.reqLen, .hardLink, ch.cid⟩ ::
           ⟨.closeDirect, none, some ch.fd, 0, .none, ch.cid⟩ :: postSqes)
          ⟨.openDirect, none, some ch.fd, 0, .softLink, ch.cid⟩
        have hsp2 := splitAtIdx_append_mid preSqes
          (⟨.closeDirect, none, some ch.fd, 0, .none, ch.cid⟩ :: postSqes)
          ⟨.readFixed, some ch.buf, some ch.fd, ch.reqLen, .hardLink, ch.cid⟩
        have hsp3 := splitAtIdx_append_mid preSqes postSqes
          ⟨.closeDirect, none, some ch.fd, 0, .none, ch.cid⟩
        let openRes := outcomeResult .openDirect 0 openOutcome
        let openFailed : Bool := decide (openRes < 0)
        let readRes := if openFailed then -Int.ofNat ERRNO_ECANCELED
                       else outcomeResult .readFixed ch.reqLen readOutcome
        let closeRes := if openFailed then -Int.ofNat ERRNO_ECANCELED else 0
        let c1 : CqEntry cfg.numBufs cfg.numFds := ⟨.openDirect, none, some ch.fd, openRes, 0, ch.cid⟩
        let c2 : CqEntry cfg.numBufs cfg.numFds := ⟨.readFixed, some ch.buf, some ch.fd, readRes, ch.reqLen, ch.cid⟩
        let c3 : CqEntry cfg.numBufs cfg.numFds := ⟨.closeDirect, none, some ch.fd, closeRes, 0, ch.cid⟩
        have hval_ok : outcomeValid .closeDirect 0 .ok = true := rfl
        let w1Val : GuardState cfg := { m.world with
          ring := { m.world.ring with
            fd := updFun m.world.ring.fd ch.fd (if openRes ≥ 0 then .open else .closing)
            inFlight := preSqes ++
              ⟨.readFixed, some ch.buf, some ch.fd, ch.reqLen, .hardLink, ch.cid⟩ ::
              ⟨.closeDirect, none, some ch.fd, 0, .none, ch.cid⟩ :: postSqes
            cq := m.world.ring.cq ++ [c1]
            cqTail := m.world.ring.cqTail + 1
            chainFailed := if openFailed then updFun m.world.ring.chainFailed ch.cid true
                           else m.world.ring.chainFailed
            lastCpuBuf := none } }
        let w2Val : GuardState cfg := { m.world with
          ring := { m.world.ring with
            buf := updFun m.world.ring.buf ch.buf .completed
            fd := updFun m.world.ring.fd ch.fd (if openRes ≥ 0 then .open else .closing)
            inFlight := preSqes ++
              ⟨.closeDirect, none, some ch.fd, 0, .none, ch.cid⟩ :: postSqes
            cq := m.world.ring.cq ++ [c1] ++ [c2]
            cqTail := m.world.ring.cqTail + 1 + 1
            chainFailed := if openFailed then updFun m.world.ring.chainFailed ch.cid true
                           else m.world.ring.chainFailed
            lastCpuBuf := none } }
        let w3Val : GuardState cfg := { m.world with
          ring := { m.world.ring with
            buf := updFun m.world.ring.buf ch.buf .completed
            fd := updFun m.world.ring.fd ch.fd .closing
            inFlight := preSqes ++ postSqes
            cq := m.world.ring.cq ++ [c1] ++ [c2] ++ [c3]
            cqTail := m.world.ring.cqTail + 1 + 1 + 1
            chainFailed := if openFailed then updFun m.world.ring.chainFailed ch.cid true
                           else m.world.ring.chainFailed
            lastCpuBuf := none } }
        have hw1_eq : kernelDmaComplete cfg m.world preSqes.length openOutcome = some w1Val := by
          simp only [kernelDmaComplete, kernelComplete, hcq0, ↓reduceIte, hif_eq, hsp1, hpre_any,
            Bool.false_eq_true, hval_open, Bool.not_true, hcf0, openRes, openFailed, c1, w1Val,
            LinkKind.beq_eq, decide_true, Bool.and_true]
        cases hkd1 : kernelDmaComplete cfg m.world preSqes.length openOutcome with
        | none => rw [hw1_eq] at hkd1; contradiction
        | some w1 =>
          have hp1 := guard_tryStep_preserves hm.guard_inv (c := .kernelDmaComplete preSqes.length openOutcome) hkd1
          rw [hw1_eq] at hkd1; injection hkd1 with hw1_def; subst w1
          have hw2_eq : kernelDmaComplete cfg w1Val preSqes.length readOutcome = some w2Val := by
            cases hof : openFailed with
            | true =>
              simp only [kernelDmaComplete, kernelComplete, List.length_append, List.length_singleton,
                hcq1, ↓reduceIte, hsp2, hpre_any, Bool.false_eq_true, hval_read, Bool.not_true,
                hof, updFun_same, c2, readRes, w1Val, w2Val]
            | false =>
              simp only [kernelDmaComplete, kernelComplete, List.length_append, List.length_singleton,
                hcq1, ↓reduceIte, hsp2, hpre_any, Bool.false_eq_true, hval_read, Bool.not_true,
                hof, hcf0, LinkKind.beq_eq, reduceCtorEq, decide_false, Bool.and_false, c2, readRes, w1Val, w2Val]
          cases hkd2 : kernelDmaComplete cfg w1Val preSqes.length readOutcome with
          | none => rw [hw2_eq] at hkd2; contradiction
          | some w2 =>
            have hp2 := guard_tryStep_preserves hp1.1 (c := .kernelDmaComplete preSqes.length readOutcome) hkd2
            rw [hw2_eq] at hkd2; injection hkd2 with hw2_def; subst w2
            have hw3_eq : kernelDmaComplete cfg w2Val preSqes.length .ok = some w3Val := by
              have hfd_ov : updFun (updFun m.world.ring.fd ch.fd (if openRes ≥ 0 then .open else .closing))
                  ch.fd .closing = updFun m.world.ring.fd ch.fd .closing := by
                funext x; by_cases hx : x = ch.fd <;> simp [updFun, hx]
              cases hof : openFailed with
              | true =>
                have hneg_open : ¬(openRes ≥ 0) := by
                  simp only [openFailed, decide_eq_true_eq] at hof; omega
                simp only [kernelDmaComplete, kernelComplete, List.length_append, List.length_singleton,
                  hcq2, ↓reduceIte, hsp3, hpre_any, Bool.false_eq_true, hval_ok, Bool.not_true,
                  hof, hneg_open, updFun_same, c3, closeRes, w2Val, w3Val]
              | false =>
                simp only [kernelDmaComplete, kernelComplete, List.length_append, List.length_singleton,
                  hcq2, ↓reduceIte, hsp3, hpre_any, Bool.false_eq_true, hval_ok, Bool.not_true,
                  hof, hcf0, outcomeResult, hfd_ov, LinkKind.beq_eq, reduceCtorEq, decide_false,
                  Bool.and_false, c3, closeRes, w2Val, w3Val]
            cases hkd3 : kernelDmaComplete cfg w2Val preSqes.length .ok with
            | none => rw [hw3_eq] at hkd3; contradiction
            | some w3 =>
              have hp3 := guard_tryStep_preserves hp2.1 (c := .kernelDmaComplete preSqes.length .ok) hkd3
              rw [hw3_eq] at hkd3; injection hkd3 with hw3_def; subst w3
              have hprog3 : GuardProgress m.world w3Val := (hp1.2.trans hp2.2).trans hp3.2
              have hch_priv_inFlight : m.world.priv.buf ch.buf = .inFlight := by
                have hbm := hp3.1.buf_match ch.buf
                simp only [w3Val, updFun_same] at hbm
                exact bufMatches_ring_completed hbm rfl
              have hch_lt : ch.buf.val < MAX_SLOTS := Nat.lt_of_lt_of_le ch.buf.isLt hm.numBufs_le
              have hfd_nd := hm.fd_nodup
              simp only [allActiveFds, hif_split, List.map_append, List.map_cons] at hfd_nd
              have hcf_other : ∀ cid', cid' ≠ ch.cid →
                  (if openFailed then updFun m.world.ring.chainFailed ch.cid true
                   else m.world.ring.chainFailed) cid' = m.world.ring.chainFailed cid' := by
                intro cid' hne
                cases openFailed <;> simp [updFun, hne]
              dsimp only [preSqes] at hw1_eq hw2_eq hw3_eq
              simp only [hw2_eq, hw3_eq]
              refine ⟨⟨hm.numBufs_le, hm.numFds_le, hp3.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hprog3⟩
              · cases m.completedChains <;> simp [IoRingBss.wr32, hm.ring_fd_bss]
              · intro b'
                have hb'_lt : b'.val < MAX_SLOTS := Nat.lt_of_lt_of_le b'.isLt hm.numBufs_le
                cases m.completedChains with
                | nil => simp [w3Val, IoRingBss.wr32_other _ _ (offBuf_ne_cqe hb'_lt hch_lt), hm.buf_bss b']
                | cons _ _ => exact hm.buf_bss b'
              · intro f'
                have hf'_lt : f'.val < MAX_SLOTS := Nat.lt_of_lt_of_le f'.isLt hm.numFds_le
                cases m.completedChains with
                | nil => simp [w3Val, IoRingBss.wr32_other _ _ (offFd_ne_cqe hf'_lt hch_lt), hm.fd_bss f']
                | cons _ _ => exact hm.fd_bss f'
              · intro b'
                have hb'_lt : b'.val < MAX_SLOTS := Nat.lt_of_lt_of_le b'.isLt hm.numBufs_le
                cases m.completedChains with
                | nil => simp [w3Val, IoRingBss.wr32_other _ _ (offLink_ne_cqe hb'_lt hch_lt), hm.link_bss b']
                | cons _ _ => exact hm.link_bss b'
              · cases m.completedChains with
                | nil => simp [IoRingBss.wr32_other _ _ (offCqe_ne_sq hch_lt).symm, hm.sq_armed_bss]
                | cons _ _ => exact hm.sq_armed_bss
              · exact hm.sq_eq
              · intro sc hsc
                have hsp' := hm.sq_buf_queued sc hsc
                have hsc_ne : sc.cid ≠ ch.cid := (hsp'.2.2.2 ch (by rw [hif_split]; simp)).symm
                refine ⟨hsp'.1, hsp'.2.1, ?_, ?_⟩
                · dsimp only [w3Val]; rw [hcf_other sc.cid hsc_ne]; exact hsp'.2.2.1
                · intro ch' hch'
                  apply hsp'.2.2.2 ch'
                  rw [hif_split]
                  simp only [List.mem_append, List.mem_cons] at hch' ⊢
                  rcases hch' with hch' | hch'
                  · exact Or.inl hch'
                  · exact Or.inr (Or.inr hch')
              · exact hm.sq_only_queued
              · simp [w3Val, List.flatMap_append, preSqes, postSqes]
              · rw [List.map_append, List.nodup_append]
                rw [List.nodup_append] at hcid_nd
                have hcons := List.nodup_cons.mp hcid_nd.2.1
                exact ⟨hcid_nd.1, hcons.2, fun x hx y hy => hcid_nd.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩
              · intro ch' hch'
                have hne : ch'.cid ≠ ch.cid := by
                  rcases List.mem_append.mp hch' with h1 | h2
                  · exact hpre_ne ch' h1
                  · exact hpost_ne ch' h2
                dsimp only [w3Val]; rw [hcf_other ch'.cid hne]
                apply hm.inFlight_not_failed ch'
                rw [hif_split]
                rcases List.mem_append.mp hch' with h1 | h2
                · exact List.mem_append_left _ h1
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
              · simp [w3Val, hm.cq_eq, List.flatMap_append, CompletedChain.cqes, List.append_assoc, c1, c2, c3,
                  openRes, openFailed, readRes, closeRes]
              · intro ch' hch'
                simp only [List.mem_append, List.mem_singleton] at hch'
                rcases hch' with hch' | rfl
                · have hsh := hm.cq_shape ch' hch'
                  have hne_f : ch'.fd ≠ ch.fd := by
                    intro heq
                    rw [List.nodup_append] at hfd_nd
                    exact hfd_nd.2.2 ch.fd (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_self ..)))
                      ch'.fd (List.mem_map.mpr ⟨ch', hch', rfl⟩) heq.symm
                  refine ⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2.1, hsh.2.2.2.2.2.1,
                    hsh.2.2.2.2.2.2.1, hsh.2.2.2.2.2.2.2.1, hsh.2.2.2.2.2.2.2.2.1,
                    by dsimp only [w3Val]; rw [updFun_other _ _ hne_f]; exact hsh.2.2.2.2.2.2.2.2.2.1,
                    hsh.2.2.2.2.2.2.2.2.2.2⟩
                · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [w3Val], hch_priv_inFlight⟩
              · intro b'
                have hb'_lt : b'.val < MAX_SLOTS := Nat.lt_of_lt_of_le b'.isLt hm.numBufs_le
                cases hcc : m.completedChains with
                | nil =>
                  simp only [List.nil_append]
                  by_cases he : ch.buf = b'
                  · subst he; simp
                  · have hne : b'.val ≠ ch.buf.val := fun h => he (Fin.ext h.symm)
                    have hr0 := hm.cq_head_ready b'
                    rw [hcc] at hr0
                    simp [IoRingBss.wr32_other _ _ (offCqe_ne_cqe hb'_lt hch_lt hne), he, hr0]
                | cons ch0 rest0 =>
                  simp only [List.cons_append]
                  have hr0 := hm.cq_head_ready b'
                  rw [hcc] at hr0
                  exact hr0
              · simp only [allActiveFds, List.map_append, List.map_cons, List.map_nil]
                exact nodup_move_mid_to_end hfd_nd
              · intro f'
                have hiff := hm.fd_opening_iff f'
                simp only [allActiveFds, hif_split, List.map_append, List.map_cons, List.map_nil,
                  List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hiff ⊢
                rw [hiff]
                constructor
                · rintro ((h1 | (h2 | rfl | h3)) | h4)
                  · exact Or.inl (Or.inl h1)
                  · exact Or.inl (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inl (Or.inr (Or.inr h3))
                  · exact Or.inr (Or.inl h4)
                · rintro ((h1 | (h2 | h3)) | (h4 | rfl))
                  · exact Or.inl (Or.inl h1)
                  · exact Or.inl (Or.inr (Or.inl h2))
                  · exact Or.inl (Or.inr (Or.inr (Or.inr h3)))
                  · exact Or.inr h4
                  · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact ⟨hm, GuardProgress.refl _⟩
  · exact ⟨hm, GuardProgress.refl _⟩

theorem stepX86_preserves {spec : X86IoRingSpec} {procs : List GuardProc}
    (ok : checkX86IoRingGuardModule spec procs = true)
    (m : IoRingMachineState spec.cfg) (hm : MachineInv spec.cfg m) (ev : X86TraceEvent) :
    MachineInv spec.cfg (stepX86 spec procs m ev) ∧
    GuardProgress m.world (stepX86 spec procs m ev).world := by
  cases ev with
  | call inv => exact invokeBytes_preserves ok m hm inv
  | kernelCompleteChain idx oOut rOut => exact kernelCompleteChainStep_preserves spec.cfg m hm idx oOut rOut

/-! ## 7. Main Machine-Byte Safety Theorems -/

/-- Every `0x0F 0x05` (`syscall`) instruction executed by ANY procedure in a checked
    x86-64 `io_uring` guard module is strictly `SYS_IO_URING_ENTER (426)` with
    `rdi = cfg.ringFd`, `rsi = 3`, `r8 = 0`, `r9 = 0`, guarded by `bufState == sqQueued`
    and `linkTag == IOSQE_IO_HARDLINK (0x08)`, and transitions `bufState := inFlight`
    if and only if the kernel returns non-negative (`3`). -/
theorem x86_iouring_issued_enter_exact {spec : X86IoRingSpec} {procs : List GuardProc}
    (ok : checkX86IoRingGuardModule spec procs = true)
    (m : IoRingMachineState spec.cfg) (hm : MachineInv spec.cfg m)
    (c : Invocation) (e : SyscallEvent)
    (he : (invokeBytes spec procs m c).issued = some e) :
    ∃ b : Fin spec.cfg.numBufs,
      e.nr = SYS_IO_URING_ENTER.toUInt64 ∧
      e.args.rdi = spec.cfg.ringFd ∧
      e.args.rsi = 3 ∧
      e.args.r8 = 0 ∧
      e.args.r9 = 0 ∧
      m.bss.mem32 (offBufState b.val) = BUF_STATE_SQ_QUEUED.toUInt32 ∧
      m.bss.mem32 (offLinkTag b.val) = IOSQE_IO_HARDLINK.toUInt32 ∧
      m.world.priv.buf b = .sqQueued ∧
      m.world.ring.buf b = .sqQueued ∧
      (!negative e.result →
        (invokeBytes spec procs m c).bss.mem32 (offBufState b.val) = BUF_STATE_IN_FLIGHT.toUInt32) := by
  have hspec := module_spec ok
  unfold invokeBytes at he ⊢
  rw [decoded_export ok c.index] at he ⊢
  cases ho : spec.ops[c.index]? with
  | none => simp [ho] at he
  | some op =>
    simp only [ho, Option.map_some] at he ⊢
    have hop_ok := spec_op_valid hspec (List.mem_of_getElem? ho)
    have hnegep : negative eperm = true := by decide
    have hneg0 : negative 0 = false := by decide
    have hneg3 : negative 3 = false := by decide
    cases hact : op.action with
    | submitChain b f reqLen =>
      have hex := exec_submitChain spec.cfg c { m with regs := c.regs, zf := false, sf := false, issued := none } b f reqLen
      have hpat : pattern op = pattern ⟨"", .submitChain b f reqLen⟩ := by simp [pattern, hact]
      rw [← hpat] at hex; dsimp only at hex
      split at hex
      · rcases hex with ⟨hrax, hiss, _⟩
        simp only [hact, hrax, hneg0, Bool.false_eq_true, ↓reduceIte] at he
        split at he
        · split at he
          · split at he <;> simp [hiss] at he
          · simp [hiss] at he
        · simp [hiss] at he
      · rcases hex with ⟨hrax, hiss, _⟩
        simp [hrax, hnegep, hiss] at he
    | reclaim b f =>
      have hex := exec_reclaim spec.cfg c { m with regs := c.regs, zf := false, sf := false, issued := none } b f
      have hpat : pattern op = pattern ⟨"", .reclaim b f⟩ := by simp [pattern, hact]
      rw [← hpat] at hex; dsimp only at hex
      split at hex
      · rcases hex with ⟨hrax, hiss, _⟩
        simp only [hact, hrax, hneg0, Bool.false_eq_true, ↓reduceIte] at he
        split at he <;> simp [hiss] at he
      · rcases hex with ⟨hrax, hiss, _⟩
        simp [hrax, hnegep, hiss] at he
    | cpuGate b =>
      have hex := exec_cpuGate spec.cfg c { m with regs := c.regs, zf := false, sf := false, issued := none } b
      have hpat : pattern op = pattern ⟨"", .cpuGate b⟩ := by simp [pattern, hact]
      rw [← hpat] at hex; dsimp only at hex
      split at hex
      · rcases hex with ⟨hrax, hiss, _⟩
        simp only [hact, hrax, hneg0, Bool.false_eq_true, ↓reduceIte] at he
        split at he <;> simp [hiss] at he
      · rcases hex with ⟨hrax, hiss, _⟩
        simp [hrax, hnegep, hiss] at he
    | release b =>
      have hex := exec_release spec.cfg c { m with regs := c.regs, zf := false, sf := false, issued := none } b
      have hpat : pattern op = pattern ⟨"", .release b⟩ := by simp [pattern, hact]
      rw [← hpat] at hex; dsimp only at hex
      split at hex
      · rcases hex with ⟨hrax, hiss, _⟩
        simp only [hact, hrax, hneg0, Bool.false_eq_true, ↓reduceIte] at he
        split at he <;> simp [hiss] at he
      · rcases hex with ⟨hrax, hiss, _⟩
        simp [hrax, hnegep, hiss] at he
    | enter b =>
      simp only [checkX86IoRingOp, hact, decide_eq_true_eq] at hop_ok
      have hb_lt : b < spec.cfg.numBufs := hop_ok
      have bf_lt : b < MAX_SLOTS := Nat.lt_of_lt_of_le hb_lt hm.numBufs_le
      let bf : Fin spec.cfg.numBufs := ⟨b, hb_lt⟩
      have hex := exec_enter spec.cfg c { m with regs := c.regs, zf := false, sf := false, issued := none } b
      have hpat : pattern op = pattern ⟨"", .enter b⟩ := by simp [pattern, hact]
      rw [← hpat] at hex; dsimp only at hex
      split at hex
      · rename_i hcond
        rcases hcond with ⟨hb_bss, hlk_bss⟩
        have hb_priv : m.world.priv.buf bf = .sqQueued :=
          bufState_code_inj ((hm.buf_bss bf).symm.trans hb_bss)
        have hb_ring : m.world.ring.buf bf = .sqQueued := by
          have := hm.guard_inv.buf_match bf; rw [hb_priv] at this; exact this
        cases hge : guardEnter spec.cfg m.world m.bss.ringFd 3 (c.regs .rdx).toUInt32 (c.regs .r10).toUInt32 c.result with
        | none =>
          simp only [hge] at hex
          rcases hex with ⟨hrax, hiss, _⟩
          simp only [hrax, hnegep, ↓reduceIte, hiss, Option.some.injEq] at he
          subst e
          refine ⟨bf, rfl, hm.ring_fd_bss, rfl, rfl, rfl, hb_bss, hlk_bss, hb_priv, hb_ring, fun hn => ?_⟩
          split at hn
          · rename_i hneg; simp [hneg] at hn
          · simp [hnegep] at hn
        | some w' =>
          simp only [hge] at hex
          split at hex
          · rcases hex with ⟨hrax, hiss, _, hbss_eq, hsqc_eq, _⟩
            simp only [hact, hrax, hneg3, Bool.false_eq_true, ↓reduceIte] at he ⊢
            have hiss' : some ⟨SYS_IO_URING_ENTER.toUInt64, ⟨m.bss.ringFd, 3, c.regs .rdx, c.regs .r10, 0, 0⟩, 3⟩ = some e := by
              cases hsq : (execute spec.cfg c (pattern op).length (pattern op)
                  { m with regs := c.regs, zf := false, sf := false, issued := none }).sqChain <;>
                simp [hsq, hiss] at he ⊢ <;> exact he
            injection hiss' with he_eq; subst e
            refine ⟨bf, rfl, hm.ring_fd_bss, rfl, rfl, rfl, hb_bss, hlk_bss, hb_priv, hb_ring, fun _ => ?_⟩
            cases hsq : (execute spec.cfg c (pattern op).length (pattern op)
                { m with regs := c.regs, zf := false, sf := false, issued := none }).sqChain <;>
              simp [hbss_eq, bf, IoRingBss.wr32_other _ _ (offBuf_ne_sq bf_lt)]
          · rcases hex with ⟨hrax, hiss, _⟩
            simp only [hrax, hnegep, ↓reduceIte, hiss, Option.some.injEq] at he
            subst e
            refine ⟨bf, rfl, hm.ring_fd_bss, rfl, rfl, rfl, hb_bss, hlk_bss, hb_priv, hb_ring, fun hn => ?_⟩
            split at hn
            · rename_i hneg; simp [hneg] at hn
            · simp [hnegep] at hn
      · rcases hex with ⟨hrax, hiss, _⟩
        simp [hrax, hnegep, hiss] at he

/-- Invoking `iouring_guard_cpu_gate` on any buffer slot that is kernel-owned
    (`sqQueued`, `inFlight`) or unreclaimed (`completed`) ALWAYS returns `-1` (`eperm`)
    and never grants CPU access. -/
theorem x86_iouring_cpu_gate_safe {spec : X86IoRingSpec} {procs : List GuardProc}
    (ok : checkX86IoRingGuardModule spec procs = true)
    (m : IoRingMachineState spec.cfg) (hm : MachineInv spec.cfg m)
    (c : Invocation) {name : String} {b : Fin spec.cfg.numBufs}
    (hop : spec.ops[c.index]? = some ⟨name, .cpuGate b.val⟩)
    (hk : m.world.ring.buf b = .sqQueued ∨ m.world.ring.buf b = .inFlight ∨ m.world.ring.buf b = .completed) :
    let m' := invokeBytes spec procs m c
    m'.regs .rax = eperm ∧ m'.world = m.world ∧ m'.bss = m.bss := by
  have hpriv : m.world.priv.buf b = .sqQueued ∨ m.world.priv.buf b = .inFlight := by
    rcases hk with h | h | h
    · exact Or.inl (bufMatches_ring_sqQueued (hm.guard_inv.buf_match b) h)
    · exact Or.inr (bufMatches_ring_inFlight (hm.guard_inv.buf_match b) h)
    · exact Or.inr (bufMatches_ring_completed (hm.guard_inv.buf_match b) h)
  have hne_own : m.bss.mem32 (offBufState b.val) ≠ BUF_STATE_OWNED.toUInt32 := by
    rw [hm.buf_bss b]; rcases hpriv with h | h <;> rw [h] <;> decide
  have hne_rec : m.bss.mem32 (offBufState b.val) ≠ BUF_STATE_RECLAIMED.toUInt32 := by
    rw [hm.buf_bss b]; rcases hpriv with h | h <;> rw [h] <;> decide
  have hnegep : negative eperm = true := by decide
  have hex := exec_cpuGate spec.cfg c { m with regs := c.regs, zf := false, sf := false, issued := none } b.val
  have hpat : pattern ⟨name, .cpuGate b.val⟩ = pattern ⟨"", .cpuGate b.val⟩ := rfl
  rw [← hpat] at hex
  simp only [hne_own, hne_rec, or_self, ↓reduceIte] at hex
  dsimp only
  unfold invokeBytes
  rw [decoded_export ok c.index, hop]
  simp only [Option.map_some, hex.1, hnegep, ↓reduceIte]
  exact ⟨trivial, hex.2.2.1, hex.2.2.2.1⟩

/-- Invoking `iouring_guard_submit_chain` with `IOSQE_IO_LINK` (`0x04`) in `rdi` ALWAYS
    returns `-1` (`eperm`) and leaves both private BSS and ring state completely unchanged. -/
theorem x86_iouring_softlink_rejected {spec : X86IoRingSpec} {procs : List GuardProc}
    (ok : checkX86IoRingGuardModule spec procs = true)
    (m : IoRingMachineState spec.cfg) (c : Invocation)
    {name : String} {b f reqLen : Nat}
    (hop : spec.ops[c.index]? = some ⟨name, .submitChain b f reqLen⟩)
    (hsoft : (c.regs .rdi).toUInt32 = IOSQE_IO_LINK.toUInt32) :
    let m' := invokeBytes spec procs m c
    m'.regs .rax = eperm ∧ m'.world = m.world ∧ m'.bss = m.bss := by
  have hne_hard : (c.regs .rdi).toUInt32 ≠ IOSQE_IO_HARDLINK.toUInt32 := by
    rw [hsoft]; decide
  have hnegep : negative eperm = true := by decide
  have hex := exec_submitChain spec.cfg c { m with regs := c.regs, zf := false, sf := false, issued := none } b f reqLen
  have hpat : pattern ⟨name, .submitChain b f reqLen⟩ = pattern ⟨"", .submitChain b f reqLen⟩ := rfl
  rw [← hpat] at hex
  simp only [hne_hard, and_false, ↓reduceIte] at hex
  dsimp only
  unfold invokeBytes
  rw [decoded_export ok c.index, hop]
  simp only [Option.map_some, hex.1, hnegep, ↓reduceIte]
  exact ⟨trivial, hex.2.2.1, hex.2.2.2.1⟩

/-- Main concrete machine-byte multi-call trace safety theorem:
    If `checkX86IoRingGuardModule` accepts a module's raw x86-64 ELF `.text` bytes,
    then EVERY multi-call machine execution trace (with hostile caller registers,
    arbitrary kernel returns, out-of-order DMA completions, short reads, peer resets,
    and rejected calls) satisfies full `Core.IoRingGuard` safety, exact `0x0F 0x05`
    `SYS_IO_URING_ENTER (426)` syscall checking, exact buffer/fd conservation,
    `IOSQE_IO_HARDLINK`-only chain enforcement, and monotonic progress. -/
theorem x86_iouring_guard_module_trace_safe {spec : X86IoRingSpec} {procs : List GuardProc}
    (ok : checkX86IoRingGuardModule spec procs = true)
    (trace : List X86TraceEvent) :
    let m := runX86IoRing spec procs trace
    MachineInv spec.cfg m ∧
    GuardInv spec.cfg m.world ∧
    -- (a) CPU NEVER accesses a kernel-owned (`sqQueued`/`inFlight`) or unreclaimed (`completed`) slot
    (∀ b : Fin spec.cfg.numBufs,
      (m.world.ring.buf b = .sqQueued ∨ m.world.ring.buf b = .inFlight ∨ m.world.ring.buf b = .completed) →
      guardCpuAccess spec.cfg m.world b = none ∧ m.world.ring.lastCpuBuf ≠ some b) ∧
    (∀ ev ∈ m.world.cpuHistory, ev.stateAtAccess = .owned ∨ ev.stateAtAccess = .reclaimed) ∧
    -- (b) No double-submit / no in-flight buffer resubmission / exact `0F 05` syscall 426
    (∀ b : Fin spec.cfg.numBufs,
      countBufSq m.world.ring.sq b + countBufSq m.world.ring.inFlight b + countBufCq m.world.ring.cq b ≤ 1) ∧
    (∀ ev ∈ m.world.enterHistory, ev.nr = SYS_IO_URING_ENTER.toUInt64 ∧ ev.ringFd = spec.cfg.ringFd) ∧
    (∀ c e, (invokeBytes spec procs m c).issued = some e →
      e.nr = SYS_IO_URING_ENTER.toUInt64 ∧ e.args.rdi = spec.cfg.ringFd ∧ e.args.rsi = 3) ∧
    -- (c) `softLink` (`IOSQE_IO_LINK`) chains are statically rejected; all `readFixed` SQEs use `hardLink`
    (∀ e ∈ m.world.ring.sq ++ m.world.ring.inFlight, e.op = .readFixed → e.link = .hardLink) ∧
    -- (d) Exact buffer & direct-fd conservation at every machine trace state
    (countBufState m.world.ring.buf .owned + countBufState m.world.ring.buf .sqQueued +
      countBufState m.world.ring.buf .inFlight + countBufState m.world.ring.buf .completed +
      countBufState m.world.ring.buf .reclaimed = spec.cfg.numBufs) ∧
    (countFdState m.world.ring.fd .closed + countFdState m.world.ring.fd .opening +
      countFdState m.world.ring.fd .open + countFdState m.world.ring.fd .closing = spec.cfg.numFds) ∧
    -- (e) Monotonic progress for all continuations
    (∀ tail, GuardProgress m.world (runX86IoRing spec procs (trace ++ tail)).world) := by
  have hsafe := MallowCert.Core.Guard.Trace.guard_trace_safe
    (stepX86 spec procs) (MachineInv spec.cfg)
    (fun a b => GuardProgress a.world b.world)
    (fun _ => GuardProgress.refl _)
    (fun h1 h2 => h1.trans h2)
    (stepX86_preserves ok)
  have hm : MachineInv spec.cfg (runX86IoRing spec procs trace) :=
    (hsafe (initMachineState spec.cfg) (init_machine_inv (module_spec ok)) trace).1
  have hi := hm.guard_inv
  refine ⟨hm, hi,
    fun b hk => cpu_access_rejected_until_reclaimed hi b hk,
    hi.cpu_history_safe,
    fun b => (no_double_submit hi.ring_wf b).1,
    fun ev hev => ⟨(hi.enter_history_valid ev hev).1, (hi.enter_history_valid ev hev).2.1⟩,
    fun c e he => by
      obtain ⟨_, hnr, hrdi, hrsi, _⟩ := x86_iouring_issued_enter_exact ok _ hm c e he
      exact ⟨hnr, hrdi, hrsi⟩,
    hi.hardlink_only,
    buffer_conservation _,
    fd_conservation _,
    fun tail => ?_⟩
  simp only [runX86IoRing, List.foldl_append]
  exact (hsafe _ hm tail).2

/-! ## 8. Concrete Machine-Byte Fixtures & Negative Tampering Witnesses -/

def buildIoRingGuardProcs (spec : X86IoRingSpec) : List GuardProc :=
  spec.ops.zipIdx.map fun (op, i) =>
    ⟨op.name, ⟨((encodeIoRingGuard i (pattern op)).getD []).toArray⟩⟩

/-- Concrete single-slot `io_uring` guard spec with 1 disjoint 4096 B buffer slot,
    1 direct-fd slot, loader-owned ring fd 7, SQ/CQ capacity 8. -/
def defaultIoRingSpec : X86IoRingSpec where
  cfg := {
    poolStart := 0x500000
    poolEnd := 0x502000
    bufSlots := [⟨0x500000, 4096⟩]
    numFds := 1
    ringFd := 7
    sqCap := 8
    cqCap := 8
  }
  ops := [
    ⟨"iouring_guard_submit_chain", .submitChain 0 0 4096⟩,
    ⟨"iouring_guard_enter",        .enter 0⟩,
    ⟨"iouring_guard_reclaim",      .reclaim 0 0⟩,
    ⟨"iouring_guard_cpu_gate",     .cpuGate 0⟩,
    ⟨"iouring_guard_release",      .release 0⟩
  ]

/-- Independent raw x86-64 machine-byte fixture for `defaultIoRingSpec`
    (verified against GNU objdump; slot 1 `iouring_guard_enter` executes
    `mov eax, 0x1aa` (`426`) + `0x0f 0x05` (`syscall`)). -/
def defaultIoRingGuard : List GuardProc := [
  ⟨"iouring_guard_submit_chain", ⟨#[
    0x8b,0x05,0x0a,0x00,0x01,0x00,0x81,0xf8,0x00,0x00,0x00,0x00,0x0f,0x85,0x5e,0x00,
    0x00,0x00,0x8b,0x05,0xf8,0x03,0x01,0x00,0x81,0xf8,0x00,0x00,0x00,0x00,0x0f,0x85,
    0x4c,0x00,0x00,0x00,0x8b,0x05,0xde,0xff,0x00,0x00,0x81,0xf8,0x00,0x00,0x00,0x00,
    0x0f,0x85,0x3a,0x00,0x00,0x00,0x81,0xff,0x08,0x00,0x00,0x00,0x0f,0x85,0x2e,0x00,
    0x00,0x00,0xc7,0x05,0xc4,0xff,0x00,0x00,0x01,0x00,0x00,0x00,0xc7,0x05,0xba,0x03,
    0x01,0x00,0x01,0x00,0x00,0x00,0xc7,0x05,0xb4,0xff,0x00,0x00,0x08,0x00,0x00,0x00,
    0xc7,0x05,0x9e,0xff,0x00,0x00,0x01,0x00,0x00,0x00,0xb8,0x00,0x00,0x00,0x00,0xc3,
    0x48,0xc7,0xc0,0xff,0xff,0xff,0xff,0xc3 ]⟩⟩,
  ⟨"iouring_guard_enter", ⟨#[
    0x8b,0x05,0x8a,0xff,0x00,0x00,0x81,0xf8,0x01,0x00,0x00,0x00,0x0f,0x85,0x59,0x00,
    0x00,0x00,0x8b,0x05,0x7c,0xff,0x00,0x00,0x81,0xf8,0x08,0x00,0x00,0x00,0x0f,0x85,
    0x47,0x00,0x00,0x00,0xb8,0xaa,0x01,0x00,0x00,0x48,0x8b,0x3d,0x50,0xff,0x00,0x00,
    0xbe,0x03,0x00,0x00,0x00,0x48,0x89,0xd2,0x4d,0x89,0xd2,0x41,0xb8,0x00,0x00,0x00,
    0x00,0x41,0xb9,0x00,0x00,0x00,0x00,0x0f,0x05,0x48,0x81,0xf8,0x00,0x00,0x00,0x00,
    0x0f,0x88,0x15,0x00,0x00,0x00,0xc7,0x05,0x30,0xff,0x00,0x00,0x02,0x00,0x00,0x00,
    0xc7,0x05,0x1e,0xff,0x00,0x00,0x00,0x00,0x00,0x00,0xc3,0x48,0xc7,0xc0,0xff,0xff,
    0xff,0xff,0xc3 ]⟩⟩,
  ⟨"iouring_guard_reclaim", ⟨#[
    0x8b,0x05,0x0a,0xff,0x00,0x00,0x81,0xf8,0x02,0x00,0x00,0x00,0x0f,0x85,0x36,0x00,
    0x00,0x00,0x8b,0x05,0x00,0xff,0x00,0x00,0x81,0xf8,0x01,0x00,0x00,0x00,0x0f,0x85,
    0x24,0x00,0x00,0x00,0xc7,0x05,0xe2,0xfe,0x00,0x00,0x04,0x00,0x00,0x00,0xc7,0x05,
    0xd8,0x02,0x01,0x00,0x00,0x00,0x00,0x00,0xc7,0x05,0xd6,0xfe,0x00,0x00,0x00,0x00,
    0x00,0x00,0xb8,0x00,0x00,0x00,0x00,0xc3,0x48,0xc7,0xc0,0xff,0xff,0xff,0xff,0xc3 ]⟩⟩,
  ⟨"iouring_guard_cpu_gate", ⟨#[
    0x8b,0x05,0x8a,0xfe,0x00,0x00,0x81,0xf8,0x00,0x00,0x00,0x00,0x0f,0x84,0x0c,0x00,
    0x00,0x00,0x81,0xf8,0x04,0x00,0x00,0x00,0x0f,0x85,0x06,0x00,0x00,0x00,0xb8,0x00,
    0x00,0x00,0x00,0xc3,0x48,0xc7,0xc0,0xff,0xff,0xff,0xff,0xc3 ]⟩⟩,
  ⟨"iouring_guard_release", ⟨#[
    0x8b,0x05,0x0a,0xfe,0x00,0x00,0x81,0xf8,0x04,0x00,0x00,0x00,0x0f,0x85,0x1a,0x00,
    0x00,0x00,0xc7,0x05,0xf4,0xfd,0x00,0x00,0x00,0x00,0x00,0x00,0xc7,0x05,0xee,0xfd,
    0x00,0x00,0x00,0x00,0x00,0x00,0xb8,0x00,0x00,0x00,0x00,0xc3,0x48,0xc7,0xc0,0xff,
    0xff,0xff,0xff,0xc3 ]⟩⟩
]

theorem defaultIoRingGuard_checked :
    checkX86IoRingGuardModule defaultIoRingSpec defaultIoRingGuard = true := by
  decide +kernel

theorem defaultIoRingGuard_trace_safe (trace : List X86TraceEvent) :
    let m := runX86IoRing defaultIoRingSpec defaultIoRingGuard trace
    MachineInv defaultIoRingSpec.cfg m ∧
    GuardInv defaultIoRingSpec.cfg m.world ∧
    (∀ b : Fin defaultIoRingSpec.cfg.numBufs,
      (m.world.ring.buf b = .sqQueued ∨ m.world.ring.buf b = .inFlight ∨ m.world.ring.buf b = .completed) →
      guardCpuAccess defaultIoRingSpec.cfg m.world b = none ∧ m.world.ring.lastCpuBuf ≠ some b) ∧
    (∀ c e, (invokeBytes defaultIoRingSpec defaultIoRingGuard m c).issued = some e →
      e.nr = SYS_IO_URING_ENTER.toUInt64 ∧ e.args.rdi = defaultIoRingSpec.cfg.ringFd ∧ e.args.rsi = 3) ∧
    (∀ e ∈ m.world.ring.sq ++ m.world.ring.inFlight, e.op = .readFixed → e.link = .hardLink) := by
  have h := x86_iouring_guard_module_trace_safe defaultIoRingGuard_checked trace
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

#guard (defaultIoRingGuard.map (fun p => (p.name, p.text.data.toList)) ==
        (buildIoRingGuardProcs defaultIoRingSpec).map (fun p => (p.name, p.text.data.toList)))

/-- Concrete dual-slot `io_uring` guard spec (2 disjoint 4096 B buffer slots + 2 direct-fd slots)
    supporting concurrent in-flight 3-SQE chains across both slots. -/
def dualSlotIoRingSpec : X86IoRingSpec where
  cfg := {
    poolStart := 0x500000
    poolEnd := 0x504000
    bufSlots := [⟨0x500000, 4096⟩, ⟨0x501000, 4096⟩]
    numFds := 2
    ringFd := 7
    sqCap := 8
    cqCap := 8
  }
  ops := [
    ⟨"iouring_guard_submit_chain_0", .submitChain 0 0 4096⟩,
    ⟨"iouring_guard_enter_0",        .enter 0⟩,
    ⟨"iouring_guard_reclaim_0",      .reclaim 0 0⟩,
    ⟨"iouring_guard_cpu_gate_0",     .cpuGate 0⟩,
    ⟨"iouring_guard_release_0",      .release 0⟩,
    ⟨"iouring_guard_submit_chain_1", .submitChain 1 1 4096⟩,
    ⟨"iouring_guard_enter_1",        .enter 1⟩,
    ⟨"iouring_guard_reclaim_1",      .reclaim 1 1⟩,
    ⟨"iouring_guard_cpu_gate_1",     .cpuGate 1⟩,
    ⟨"iouring_guard_release_1",      .release 1⟩
  ]

def dualSlotIoRingGuard : List GuardProc := buildIoRingGuardProcs dualSlotIoRingSpec

-- Verify the concrete `iouring_guard_enter` text literally contains `0x0f 0x05` (`syscall`)
-- and `0xb8 0xaa 0x01 0x00 0x00` (`mov eax, 426` = `SYS_IO_URING_ENTER`).
private def enterText : ByteArray := (defaultIoRingGuard[1]?.map (·.text)).getD .empty

#guard checkX86IoRingGuardModule defaultIoRingSpec defaultIoRingGuard
#guard checkX86IoRingGuardModule dualSlotIoRingSpec dualSlotIoRingGuard
#guard enterText.size == 115
#guard (enterText[36]! == 0xb8 &&
        enterText[37]! == 0xaa &&
        enterText[38]! == 0x01 &&
        enterText[39]! == 0x00 &&
        enterText[40]! == 0x00)
#guard (enterText[71]! == 0x0f &&
        enterText[72]! == 0x05)

-- Helper for single-byte and instruction-field tampering tests.
def tamperProcs (ps : List GuardProc) (i : Nat) (f : ByteArray → ByteArray) : List GuardProc :=
  ps.modify i fun proc => { proc with text := f proc.text }

-- Negative witness 1a: Skipping the `bufState == sqQueued` check before `0F 05`
-- by zeroing the first `jne` displacement (byte 14 of `iouring_guard_enter`).
#guard !checkX86IoRingGuardModule defaultIoRingSpec
  (tamperProcs defaultIoRingGuard 1 (·.set! 14 0))

-- Negative witness 1b: Checking `bufState == owned (0)` instead of `sqQueued (1)` before `0F 05`
-- (byte 8 of `iouring_guard_enter`).
#guard !checkX86IoRingGuardModule defaultIoRingSpec
  (tamperProcs defaultIoRingGuard 1 (·.set! 8 0))

-- Negative witness 2a: Emitting wrong syscall number `425` (`SYS_IO_URING_SETUP`)
-- instead of `426` (`SYS_IO_URING_ENTER`) (byte 37: `0xaa -> 0xa9`).
#guard !checkX86IoRingGuardModule defaultIoRingSpec
  (tamperProcs defaultIoRingGuard 1 (·.set! 37 0xa9))

-- Negative witness 2b: Emitting wrong syscall number `9` (`SYS_MMAP`)
-- instead of `426` (`SYS_IO_URING_ENTER`) (bytes 37..38: `0xaa 0x01 -> 0x09 0x00`).
#guard !checkX86IoRingGuardModule defaultIoRingSpec
  (tamperProcs defaultIoRingGuard 1 fun b => (b.set! 37 0x09).set! 38 0x00)

-- Negative witness 3a: Allowing `IOSQE_IO_LINK` (`0x04`) instead of `IOSQE_IO_HARDLINK` (`0x08`)
-- in `iouring_guard_submit_chain` (`cmp edi, 8` immediate at byte 56).
#guard !checkX86IoRingGuardModule defaultIoRingSpec
  (tamperProcs defaultIoRingGuard 0 (·.set! 56 IOSQE_IO_LINK))

-- Negative witness 3b: Allowing `IOSQE_IO_LINK` (`0x04`) instead of `IOSQE_IO_HARDLINK` (`0x08`)
-- in `iouring_guard_enter` (`cmp eax, 8` immediate at byte 26).
#guard !checkX86IoRingGuardModule defaultIoRingSpec
  (tamperProcs defaultIoRingGuard 1 (·.set! 26 IOSQE_IO_LINK))

-- Negative witness 4a: Allowing CPU access while `inFlight` (`2`) instead of `reclaimed` (`4`)
-- in `iouring_guard_cpu_gate` (`cmp eax, 4` immediate at byte 20).
#guard !checkX86IoRingGuardModule defaultIoRingSpec
  (tamperProcs defaultIoRingGuard 3 (·.set! 20 BUF_STATE_IN_FLIGHT))

-- Negative witness 4b: Skipping the `reclaimed` rejection jump in `iouring_guard_cpu_gate`
-- (zeroing the `jne` displacement at byte 26).
#guard !checkX86IoRingGuardModule defaultIoRingSpec
  (tamperProcs defaultIoRingGuard 3 (·.set! 26 0))

-- Negative witness 5a: Corrupting a single byte of the emitted `0F 05` syscall instruction
-- (`0x05 -> 0x07` at byte 72 of `iouring_guard_enter`).
#guard !checkX86IoRingGuardModule defaultIoRingSpec
  (tamperProcs defaultIoRingGuard 1 (·.set! 72 0x07))

-- Negative witness 5b: Corrupting a single byte of the RIP-relative private BSS displacement
-- in `iouring_guard_enter` (byte 2).
#guard !checkX86IoRingGuardModule defaultIoRingSpec
  (tamperProcs defaultIoRingGuard 1 fun b => b.set! 2 (b[2]! ^^^ 0x01))

-- Negative witness 5c: Zeroing the `js` error branch after `0F 05` so a failed syscall
-- would advance `bufState` to `inFlight` (byte 82 of `iouring_guard_enter`).
#guard !checkX86IoRingGuardModule defaultIoRingSpec
  (tamperProcs defaultIoRingGuard 1 (·.set! 82 0))

-- Negative witness 5d: Inserting a second `0F 05` `syscall` immediately after the first.
#guard !checkX86IoRingGuardModule defaultIoRingSpec
  (tamperProcs defaultIoRingGuard 1 fun b => b.extract 0 73 ++ ⟨#[0x0f, 0x05]⟩ ++ b.extract 73 b.size)

-- Negative witness 5e: Skipping the `cqeReady` check in `iouring_guard_reclaim`
-- (allowing premature reclaim while DMA is still in flight).
#guard !checkX86IoRingGuardModule defaultIoRingSpec
  (tamperProcs defaultIoRingGuard 2 (·.set! 32 0))

-- Negative witness 5f: Overlapping buffer slots in config rejected by `checkX86IoRingGuardModule`.
#guard !checkX86IoRingGuardModule
  { dualSlotIoRingSpec with cfg := { dualSlotIoRingSpec.cfg with bufSlots := [⟨0x500000, 4096⟩, ⟨0x500800, 4096⟩] } }
  dualSlotIoRingGuard

end MallowCert.X86.IoRingGuard
