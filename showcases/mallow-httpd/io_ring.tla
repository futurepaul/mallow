----------------------------- MODULE io_ring -----------------------------
(*
 * Single-owner io_uring proactor + connection/buffer-ownership state machine
 * for mallow-httpd (Lean-4-certified HTTP/1.1 + pool KV server).
 *
 * Models the exact linear ownership discipline enforced statically by Mallow:
 *   Owned -> SqQueued -> InFlight -> Completed -> Reclaimed -> Owned
 *
 * Covers:
 *   - Bounded connection pool slots (`1..NumConns`) and fixed buffer pool (`1..NumBufs`)
 *   - Bounded Submission Queue (`SqCap`) with ring-full backpressure
 *   - Bounded Completion Queue (`CqCap`)
 *   - Asynchronous peer TCP reset (`ClientResetMidFlight`) while I/O is queued or in-flight
 *   - Strict conservation of all `NumBufs` pool buffers (zero leaks, zero double-completion)
 *   - Zero CPU reads/writes while kernel owns buffer (`SqQueued` or `InFlight`)
 *)

EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS
  NumConns,   \* Number of fixed connection slots in pool (>= 1)
  NumBufs,    \* Number of fixed I/O buffers in pool (>= 1)
  SqCap,      \* Submission Queue ring capacity (>= 1)
  CqCap       \* Completion Queue ring capacity (>= 1)

ASSUME
  /\ NumConns \in Nat /\ NumConns >= 1
  /\ NumBufs \in Nat  /\ NumBufs >= 1
  /\ SqCap \in Nat    /\ SqCap >= 1
  /\ CqCap \in Nat    /\ CqCap >= 1

ConnIds    == 1..NumConns
BufIds     == 1..NumBufs
OptConnIds == 0..NumConns
OptBufIds  == 0..NumBufs

BufStates  == {"Owned", "SqQueued", "InFlight", "Completed", "Reclaimed"}
ConnStates == {"Free", "RecvReady", "RecvSubmitted", "SendReady", "SendSubmitted", "Closing"}
Ops        == {"None", "Recv", "Send"}
CqeResults == {"Ok", "ECONNRESET"}

SqEntrySet == [buf: BufIds, conn: ConnIds, op: {"Recv", "Send"}]
CqEntrySet == [buf: BufIds, conn: ConnIds, res: CqeResults]

VARIABLES
  bufState,     \* [BufIds -> BufStates]: single-owner lifecycle state of each buffer
  bufOwner,     \* [BufIds -> OptConnIds]: 0 = free pool, c = bound to connection slot c
  connState,    \* [ConnIds -> ConnStates]: proactor state of each connection slot
  connBuf,      \* [ConnIds -> OptBufIds]: 0 = unbound, b = bound buffer
  sq,           \* Bounded FIFO sequence of SQEs awaiting kernel pickup
  inFlightOp,   \* [BufIds -> Ops]: kernel DMA operation currently in flight on buffer b
  cq,           \* Bounded FIFO sequence of CQEs awaiting CPU io_reclaim
  clientReset,  \* [ConnIds -> BOOLEAN]: peer TCP RST arrived mid-flight
  cpuTouch,     \* OptBufIds: buffer read/written by CPU on the last step (0 if none)
  lastCqeRes    \* [ConnIds -> CqeResults]: result observed on last io_reclaim for conn c

vars == <<bufState, bufOwner, connState, connBuf, sq, inFlightOp, cq,
          clientReset, cpuTouch, lastCqeRes>>

\* Helper: number of times buffer `b` appears in sequence `seq`.
CountInSeq(seq, b) ==
  Cardinality({i \in 1..Len(seq) : seq[i].buf = b})

\* Partition of all `NumBufs` buffers into 5 disjoint ownership buckets.
FreePoolBufs == {b \in BufIds : bufOwner[b] = 0 /\ bufState[b] = "Owned"}
CpuConnBufs  == {b \in BufIds : bufOwner[b] /= 0 /\ bufState[b] \in {"Owned", "Reclaimed"}}
SqBufs       == {b \in BufIds : bufState[b] = "SqQueued"}
InFlightBufs == {b \in BufIds : bufState[b] = "InFlight"}
CqBufs       == {b \in BufIds : bufState[b] = "Completed"}

----------------------------------------------------------------------------
\* Initial state: all connection slots Free, all buffers Owned in the free pool.
----------------------------------------------------------------------------

Init ==
  /\ bufState    = [b \in BufIds |-> "Owned"]
  /\ bufOwner    = [b \in BufIds |-> 0]
  /\ connState   = [c \in ConnIds |-> "Free"]
  /\ connBuf     = [c \in ConnIds |-> 0]
  /\ sq          = <<>>
  /\ inFlightOp  = [b \in BufIds |-> "None"]
  /\ cq          = <<>>
  /\ clientReset = [c \in ConnIds |-> FALSE]
  /\ cpuTouch    = 0
  /\ lastCqeRes  = [c \in ConnIds |-> "Ok"]

----------------------------------------------------------------------------
\* Transitions
----------------------------------------------------------------------------

\* 1. Accept a new TCP connection into free slot `c` and bind free buffer `b`.
AcceptConn(c, b) ==
  /\ connState[c] = "Free"
  /\ connBuf[c] = 0
  /\ bufOwner[b] = 0
  /\ bufState[b] = "Owned"
  /\ connState'   = [connState EXCEPT ![c] = "RecvReady"]
  /\ connBuf'     = [connBuf EXCEPT ![c] = b]
  /\ bufOwner'    = [bufOwner EXCEPT ![b] = c]
  /\ clientReset' = [clientReset EXCEPT ![c] = FALSE]
  /\ lastCqeRes'  = [lastCqeRes EXCEPT ![c] = "Ok"]
  /\ cpuTouch'    = b
  /\ UNCHANGED <<bufState, sq, inFlightOp, cq>>

\* 2. CPU submits RECV SQE for connection `c` (Owned -> SqQueued).
\*    Backpressure: disabled when Submission Queue is full (`Len(sq) = SqCap`).
SubmitRecv(c) ==
  /\ connState[c] = "RecvReady"
  /\ connBuf[c] /= 0
  /\ Len(sq) < SqCap
  /\ LET b == connBuf[c] IN
     /\ bufState[b] = "Owned"
     /\ bufState'  = [bufState EXCEPT ![b] = "SqQueued"]
     /\ connState' = [connState EXCEPT ![c] = "RecvSubmitted"]
     /\ sq'        = Append(sq, [buf |-> b, conn |-> c, op |-> "Recv"])
     /\ cpuTouch'  = 0
     /\ UNCHANGED <<bufOwner, connBuf, inFlightOp, cq, clientReset, lastCqeRes>>

\* 3. CPU submits SEND SQE for connection `c` (Owned -> SqQueued).
\*    Backpressure: disabled when Submission Queue is full (`Len(sq) = SqCap`).
SubmitSend(c) ==
  /\ connState[c] = "SendReady"
  /\ connBuf[c] /= 0
  /\ Len(sq) < SqCap
  /\ LET b == connBuf[c] IN
     /\ bufState[b] = "Owned"
     /\ bufState'  = [bufState EXCEPT ![b] = "SqQueued"]
     /\ connState' = [connState EXCEPT ![c] = "SendSubmitted"]
     /\ sq'        = Append(sq, [buf |-> b, conn |-> c, op |-> "Send"])
     /\ cpuTouch'  = 0
     /\ UNCHANGED <<bufOwner, connBuf, inFlightOp, cq, clientReset, lastCqeRes>>

\* 4. Kernel `io_uring_enter` dequeues head SQE (SqQueued -> InFlight).
KernelPickUpSq ==
  /\ Len(sq) > 0
  /\ LET e == Head(sq) IN
     /\ bufState[e.buf] = "SqQueued"
     /\ inFlightOp[e.buf] = "None"
     /\ sq'         = Tail(sq)
     /\ bufState'   = [bufState EXCEPT ![e.buf] = "InFlight"]
     /\ inFlightOp' = [inFlightOp EXCEPT ![e.buf] = e.op]
     /\ cpuTouch'   = 0
     /\ UNCHANGED <<bufOwner, connState, connBuf, cq, clientReset, lastCqeRes>>

\* 5. Peer resets TCP connection mid-flight (while op is SqQueued or InFlight).
\*    CPU MUST NOT touch or free the buffer until kernel posts CQE and CPU reclaims it.
ClientResetMidFlight(c) ==
  /\ connState[c] \in {"RecvSubmitted", "SendSubmitted"}
  /\ clientReset[c] = FALSE
  /\ clientReset' = [clientReset EXCEPT ![c] = TRUE]
  /\ cpuTouch'    = 0
  /\ UNCHANGED <<bufState, bufOwner, connState, connBuf, sq, inFlightOp, cq, lastCqeRes>>

\* 6. Kernel completes in-flight DMA on buffer `b` and appends one CQE (InFlight -> Completed).
\*    Respects bounded Completion Queue (`Len(cq) < CqCap`).
KernelComplete(b) ==
  /\ bufState[b] = "InFlight"
  /\ inFlightOp[b] /= "None"
  /\ bufOwner[b] /= 0
  /\ Len(cq) < CqCap
  /\ LET c == bufOwner[b]
         possibleRes == IF clientReset[c] THEN {"ECONNRESET", "Ok"} ELSE {"Ok"}
     IN \E r \in possibleRes :
       /\ bufState'   = [bufState EXCEPT ![b] = "Completed"]
       /\ inFlightOp' = [inFlightOp EXCEPT ![b] = "None"]
       /\ cq'         = Append(cq, [buf |-> b, conn |-> c, res |-> r])
       /\ cpuTouch'   = 0
       /\ UNCHANGED <<bufOwner, connState, connBuf, sq, clientReset, lastCqeRes>>

\* 7. CPU executes `io_reclaim` on head CQE (Completed -> Reclaimed).
\*    Never depends on SQ space, preventing SQ/CQ circular deadlock!
CpuReclaimCqe ==
  /\ Len(cq) > 0
  /\ LET e == Head(cq) IN
     /\ bufState[e.buf] = "Completed"
     /\ cq'         = Tail(cq)
     /\ bufState'   = [bufState EXCEPT ![e.buf] = "Reclaimed"]
     /\ lastCqeRes' = [lastCqeRes EXCEPT ![e.conn] = e.res]
     /\ cpuTouch'   = e.buf
     /\ UNCHANGED <<bufOwner, connState, connBuf, sq, inFlightOp, clientReset>>

\* 8. CPU processes reclaimed buffer (http_parse_request + kv_get/kv_put/kv_delete + http_build_response)
\*    and returns buffer to CPU Owned state (Reclaimed -> Owned).
CpuProcessReclaimed(c) ==
  /\ connBuf[c] /= 0
  /\ LET b == connBuf[c] IN
     /\ bufState[b] = "Reclaimed"
     /\ bufState' = [bufState EXCEPT ![b] = "Owned"]
     /\ connState' =
          [connState EXCEPT ![c] =
            IF connState[c] = "RecvSubmitted" /\ lastCqeRes[c] = "Ok" /\ ~clientReset[c]
            THEN "SendReady"
            ELSE "Closing"]
     /\ cpuTouch' = b
     /\ UNCHANGED <<bufOwner, connBuf, sq, inFlightOp, cq, clientReset, lastCqeRes>>

\* 9. CPU closes connection `c` and returns its Owned buffer `b` cleanly to the free pool.
CloseConn(c) ==
  /\ connState[c] = "Closing"
  /\ connBuf[c] /= 0
  /\ LET b == connBuf[c] IN
     /\ bufState[b] = "Owned"
     /\ connState'   = [connState EXCEPT ![c] = "Free"]
     /\ connBuf'     = [connBuf EXCEPT ![c] = 0]
     /\ bufOwner'    = [bufOwner EXCEPT ![b] = 0]
     /\ clientReset' = [clientReset EXCEPT ![c] = FALSE]
     /\ lastCqeRes'  = [lastCqeRes EXCEPT ![c] = "Ok"]
     /\ cpuTouch'    = 0
     /\ UNCHANGED <<bufState, sq, inFlightOp, cq>>

Next ==
  \/ \E c \in ConnIds, b \in BufIds : AcceptConn(c, b)
  \/ \E c \in ConnIds : SubmitRecv(c)
  \/ \E c \in ConnIds : SubmitSend(c)
  \/ KernelPickUpSq
  \/ \E c \in ConnIds : ClientResetMidFlight(c)
  \/ \E b \in BufIds : KernelComplete(b)
  \/ CpuReclaimCqe
  \/ \E c \in ConnIds : CpuProcessReclaimed(c)
  \/ \E c \in ConnIds : CloseConn(c)

\* Fairness: kernel drains SQ (WF) and completes in-flight ops whenever CQ has room (SF);
\* CPU drains CQ (WF), processes reclaimed completions (WF), and closes finished slots (WF).
Fairness ==
  /\ WF_vars(KernelPickUpSq)
  /\ \A b \in BufIds : SF_vars(KernelComplete(b))
  /\ WF_vars(CpuReclaimCqe)
  /\ \A c \in ConnIds : WF_vars(CpuProcessReclaimed(c))
  /\ \A c \in ConnIds : WF_vars(CloseConn(c))

Spec == Init /\ [][Next]_vars /\ Fairness

----------------------------------------------------------------------------
\* Safety Invariants
----------------------------------------------------------------------------

\* 1. TypeOK: all variables remain well-typed and within ring/pool bounds.
TypeOK ==
  /\ bufState \in [BufIds -> BufStates]
  /\ bufOwner \in [BufIds -> OptConnIds]
  /\ connState \in [ConnIds -> ConnStates]
  /\ connBuf \in [ConnIds -> OptBufIds]
  /\ Len(sq) <= SqCap
  /\ \A i \in 1..Len(sq) : sq[i] \in SqEntrySet
  /\ inFlightOp \in [BufIds -> Ops]
  /\ Len(cq) <= CqCap
  /\ \A i \in 1..Len(cq) : cq[i] \in CqEntrySet
  /\ clientReset \in [ConnIds -> BOOLEAN]
  /\ cpuTouch \in OptBufIds
  /\ lastCqeRes \in [ConnIds -> CqeResults]

\* 2. NoUseWhileInFlight: CPU never reads/writes a buffer in SqQueued or InFlight,
\*    and no ready-for-CPU connection holds a kernel-owned buffer.
NoUseWhileInFlight ==
  /\ (cpuTouch /= 0 => bufState[cpuTouch] \in {"Owned", "Reclaimed"})
  /\ \A b \in BufIds :
       bufState[b] \in {"SqQueued", "InFlight"} => cpuTouch /= b
  /\ \A c \in ConnIds :
       connState[c] \in {"RecvReady", "SendReady", "Closing"} =>
         (connBuf[c] /= 0 /\ bufState[connBuf[c]] = "Owned")

\* 3. NoDoubleCompletion: every buffer appears in at most ONE ring/kernel stage
\*    and at most ONCE inside sq or cq (no duplicate SQE, no duplicate CQE).
NoDoubleCompletion ==
  \A b \in BufIds :
    /\ (bufState[b] = "SqQueued"  <=>
          CountInSeq(sq, b) = 1 /\ inFlightOp[b] = "None" /\ CountInSeq(cq, b) = 0)
    /\ (bufState[b] = "InFlight"  <=>
          CountInSeq(sq, b) = 0 /\ inFlightOp[b] /= "None" /\ CountInSeq(cq, b) = 0)
    /\ (bufState[b] = "Completed" <=>
          CountInSeq(sq, b) = 0 /\ inFlightOp[b] = "None" /\ CountInSeq(cq, b) = 1)
    /\ (bufState[b] \in {"Owned", "Reclaimed"} <=>
          CountInSeq(sq, b) = 0 /\ inFlightOp[b] = "None" /\ CountInSeq(cq, b) = 0)

\* 4. NoLostBuffer: exact conservation of all `NumBufs` pool buffers across the
\*    5 disjoint ownership buckets + exact bijection between connBuf and bufOwner.
NoLostBuffer ==
  /\ FreePoolBufs \cup CpuConnBufs \cup SqBufs \cup InFlightBufs \cup CqBufs = BufIds
  /\ Cardinality(FreePoolBufs)
       + Cardinality(CpuConnBufs)
       + Cardinality(SqBufs)
       + Cardinality(InFlightBufs)
       + Cardinality(CqBufs) = NumBufs
  /\ \A c \in ConnIds :
       (connState[c] = "Free" <=> connBuf[c] = 0)
  /\ \A c \in ConnIds, b \in BufIds :
       (connBuf[c] = b <=> bufOwner[b] = c)
  /\ \A b \in BufIds :
       bufOwner[b] = 0 => bufState[b] = "Owned"

\* 5. RingBackpressureSafe: ring lengths match queued/completed buffer cardinalities
\*    and never exceed configured SQ/CQ ring capacities.
RingBackpressureSafe ==
  /\ Len(sq) = Cardinality(SqBufs)
  /\ Len(sq) <= SqCap
  /\ Len(cq) = Cardinality(CqBufs)
  /\ Len(cq) <= CqCap

----------------------------------------------------------------------------
\* Liveness Properties (checked alongside TLC built-in DeadlockFreedom)
----------------------------------------------------------------------------

\* Every submitted buffer (SqQueued or InFlight) eventually completes and is reclaimed/owned.
AllSubmittedEventuallyComplete ==
  \A b \in BufIds :
    (bufState[b] \in {"SqQueued", "InFlight"})
      ~> (bufState[b] \in {"Completed", "Reclaimed", "Owned"})

\* Every completed CQE is eventually reclaimed by CPU.
CompletedEventuallyReclaimed ==
  \A b \in BufIds :
    (bufState[b] = "Completed") ~> (bufState[b] \in {"Reclaimed", "Owned"})

\* Every reclaimed buffer eventually returns to CPU Owned state (never stuck).
ReclaimedEventuallyOwned ==
  \A b \in BufIds :
    (bufState[b] = "Reclaimed") ~> (bufState[b] = "Owned")

============================================================================
