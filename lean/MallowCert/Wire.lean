import MallowCert.PolicyWire
import MallowCert.Mach
import MallowCert.Policy
import MallowCert.X86.Infer
import MallowCert.X86.Cold

namespace MallowCert

/-- One tagged instruction. Primitive reads, including nested enum and option
    discriminants, come from the typed schema in Mach.lean. -/
def decodeMachInsn (r : WireReader) : Option (MachInsn × WireReader) :=
  WireField.read.run r

def machMaxInsns : Nat := 1_000_000

/-- Framing and syntactic decoding only. The FFI probe additionally checks
    every operand with wellFormed. No certificate is implied by either step. -/
def decodeMachInsnStream (bytes : ByteArray) : Option (Array MachInsn) := do
  let (magic, r) ← WireReader.u32.run ⟨bytes, 0⟩
  guard (magic == machWireMagic)
  let (version, r) ← WireReader.u16.run r
  guard (version == machWireVersion)
  let (fingerprint, r) ← WireReader.u64.run r
  guard (fingerprint == machSchemaFingerprint)
  let (count, r) ← WireReader.u32.run r
  let n := count.toNat
  guard (n ≤ machMaxInsns && 2 * n ≤ r.remaining)
  let mut cursor := r
  let mut insns := Array.emptyWithCapacity n
  for _ in [:n] do
    let (ins, next) ← decodeMachInsn cursor
    insns := insns.push ins
    cursor := next
  guard (cursor.pos == bytes.size)
  return insns

private def sample : ByteArray := Id.run do
  let mut b := ByteArray.mk #[77, 87, 77, 49, 1, 0]
  for i in [:8] do
    b := b.push (machSchemaFingerprint >>> (8 * i).toUInt64).toUInt8
  -- callerStackLoad w32 r15 0x12345678, then ret
  return b ++ ByteArray.mk #[2,0,0,0, 0x74,0, 2,15, 0x78,0x56,0x34,0x12, 3,0]

#guard decodeMachInsnStream sample == some #[.callerStackLoad .w32 .r15 0x12345678, .ret]
#guard (decodeMachInsnStream (sample.set! 0 0)).isNone
#guard (decodeMachInsnStream (sample.set! 4 2)).isNone
#guard (decodeMachInsnStream (sample.set! 6 (sample[6]! ^^^ 1))).isNone
#guard (decodeMachInsnStream (sample.set! 17 255)).isNone
#guard (decodeMachInsnStream (sample.set! 19 255)).isNone
#guard (decodeMachInsnStream (sample.set! 20 4)).isNone
#guard (decodeMachInsnStream (sample.set! 21 16)).isNone
#guard (List.range sample.size).all fun n => (decodeMachInsnStream (sample.extract 0 n)).isNone
#guard (decodeMachInsnStream (sample.push 0)).isNone


-- Permanent memory-ALU tags, including the last legal opcode and an invalid one.
private def memSample : ByteArray := ByteArray.mk #[
  0x96,0, 15, 1,1, 2,1, 1,4, 1,2, 1, 32,0,0,0,0,0,0,0, 0,32]
#guard ((decodeMachInsn ⟨memSample, 0⟩).map Prod.fst) == some
  (.vecAluMem .vpcmpgtw ⟨.v1,.w256⟩ ⟨.v2,.w256⟩ ⟨⟨some .rsi, some .rcx, 1, 32, none⟩, 32⟩)
#guard ((decodeMachInsn ⟨memSample.set! 2 21, 0⟩).map Prod.fst) == some
  (.vecAluMem .vfmadd231ps ⟨.v1,.w256⟩ ⟨.v2,.w256⟩ ⟨⟨some .rsi, some .rcx, 1, 32, none⟩, 32⟩)
private def zmmSample : ByteArray := ByteArray.mk #[
  0x96,0, 24, 31,2, 16,2, 1,4, 1,2, 1, 64,0,0,0,0,0,0,0, 0,64]
#guard ((decodeMachInsn ⟨zmmSample, 0⟩).map Prod.fst) == some
  (.vecAluMem .vpxord ⟨.v31,.w512⟩ ⟨.v16,.w512⟩ ⟨⟨some .rsi, some .rcx, 1, 64, none⟩, 64⟩)
#guard (decodeMachInsn ⟨zmmSample.set! 2 255, 0⟩).isNone
#guard (decodeMachInsn ⟨zmmSample.set! 3 32, 0⟩).isNone
#guard (decodeMachInsn ⟨zmmSample.set! 4 3, 0⟩).isNone

/- MWC1. All integers are little endian. Counts, lengths, IDs and sizes
   are u32 unless marked otherwise. Variable lists use u32 element counts.
   One count covers instructions and the per-PC certificate records. Each
   record starts with a tag: bit 0 marks an explicit invariant, bits 1 and 2
   the fall-through and branch renamings. An entry alone with no hints
   requests inference over the annotated CFG. In explicit certificates a
   missing invariant is the fall-through postcondition of the previous PC.
   Like the text format, facts are prepended in encounter order, and caller
   slots and u32 intervals are shared implicit tails of every invariant. -/
def certWireMagic : UInt32 := 0x3143574d
def policyWireMagic : UInt32 := PolicyWire.x86Magic
def certWireVersion : UInt16 := 2

def certSchemaFingerprint : UInt64 :=
  let schema := String.intercalate "\n" [
    "MWC1/v2/mach:u64/schema:u64/symbols:[utf8]/stack/imports:[sym,bool]/public:[global]/procs:[proc]",
    "MWP1/export:name,io:bool,caps*6,args:[slot,bool],transfers:bool,retained:[rid]",
    "MWP1/static:global,name,initializer:writable?empty:size-bytes",
    "global:rid,size,writable:bool,align,fields:[lo,stop],linkVisible:bool",
    "proc:sym,io:bool,export:bool,transfers:bool,retained:[rid],local,total,rank,maxRid,globals:[global],args:[slot,bool],arrays:[i64,len,elem],n,insn*n,(tag:u8{1:inv,2:[fallPair],4:[branchPair]})*n,result:u8{none,atMost:u64,below:reg}",
    "inv:sp:i64,next,rdx:?Width,flags,vals*16,caps*16,iv:[id,u64,u64],tn:[id,u64,u64],diff:[id,id,u64],sum:[id,id,id],scale:[id,id,u64,u64],sext32:[id],prefix:[?MaskReg,id,id,u32],initBytes:u32,live:[rid],pending:[rid],slots:[slot]",
    "slot:off:i64,id,cap/flags:u8{none,cmpVals:Width,id,id;cmpImm:Width,id,u64;testSelf:Width,id}",
    "cap:u8{scalar,raw,ptr:rid,min,bool,[lo,stop];slice:rid,len,elem,bool;opt:rid,min,bool,[lo,stop]}"]
  schema.toUTF8.data.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037

/-- Preserve the concrete operands until after object verification. There is
    only one instruction array. The safety program is its projection. -/
structure WireMachProc where
  name : String
  io : Bool
  exported : Bool
  transfers : Bool
  retained : List RegionId
  insns : Array MachInsn
  cert : Certificate
  localStackBound : Nat
  totalStackBound : Nat
  rank : Nat
  result : RetBound
  inferenceFailure : Option X86Infer.Failure := none

/-- The safety projection of a body, with the summaries of its private callees. -/
def bundleOf (names : Array String) (procs : List WireMachProc) (b : WireMachProc) : ProcBundle :=
  let prog := b.insns.map fun ins =>
    match ins with
    | .callSafe id .. => ins.toInsn (names.getD id.toNat "") names
    | .tailCallTable .. => ins.toInsn "" names
    | _ => ins.toInsn
  let lookup := fun name => match procs.find? (·.name == name) with
    | some c => if c.exported then RetBound.none else c.result
    | none => .none
  ⟨b.name, b.io, b.exported, b.transfers, b.retained, annotateCalls lookup prog, b.cert,
    b.localStackBound, b.totalStackBound, b.rank, b.result⟩

def programOf (names : Array String) (imports : List (String × Bool)) (publicGlobals : List GlobalSpec)
    (procs : List WireMachProc) (stackBound : Nat) : ProgramModule :=
  ⟨imports, publicGlobals, procs.map (bundleOf names procs), stackBound⟩

/-- `program` stores the projection, so checkers that look up one procedure at
    a time do not project the whole module again. Its type fixes its value. -/
structure WireMachModule where
  names : Array String
  imports : List (String × Bool)
  publicGlobals : List GlobalSpec
  procs : List WireMachProc
  stackBound : Nat
  program : { p : ProgramModule // p = programOf names imports publicGlobals procs stackBound } :=
    ⟨programOf names imports publicGlobals procs stackBound, rfl⟩

def WireMachProc.toBundle (m : WireMachModule) (b : WireMachProc) : ProcBundle :=
  bundleOf m.names m.procs b

def WireMachModule.toProgramModule (m : WireMachModule) : ProgramModule := m.program.val

theorem WireMachModule.toProgramModule_eq (m : WireMachModule) : m.toProgramModule =
    ⟨m.imports, m.publicGlobals, m.procs.map (WireMachProc.toBundle m), m.stackBound⟩ :=
  m.program.property

/-- MWP1 extension v1. Old policies have a bounded export count directly
    after the fingerprint. The reserved 0xffffffff count introduces the new
    fields before that count, so truncation cannot drop a restriction. -/
structure ProcPolicy where
  name : String
  fuelReg : Option Reg

structure ModulePolicy extends PublicPolicy where
  hermetic : Bool := false
  hasUnsafe : Bool := false
  procs : List ProcPolicy := []

def checkFuelBounded (fuelReg : Reg) (code : Array MachInsn) (invs : Array AbsState) : Bool :=
  checkFuelProgram fuelReg (code.map (·.toInsn)) invs

def writableArg : RegCap → Option RegionId
  | .ptrRegion i _ true _ | .sliceRegion i _ _ true _ => some i
  | _ => none

def isGuardedCap : RegCap → Bool
  | .sliceRegion _ _ _ _ true => true
  | _ => false

def hasGuardedExport (x : ExportPolicy) : Bool :=
  Reg.all.any (fun r => isGuardedCap (x.cap r)) ||
  x.callerArgs.any (fun a => isGuardedCap a.slot.cap)

def hasGuardedProc (b : ProcBundle) : Bool :=
  b.cert.callerArgs.any (fun a => isGuardedCap a.slot.cap) ||
  b.cert.invs.any (fun a => Reg.all.any (fun r => isGuardedCap (a.regCaps r)) ||
    a.slots.any (fun s => isGuardedCap s.cap))

def writableArgs (b : ProcBundle) (entry : AbsState) : List RegionId :=
  [Reg.rdi, .rsi, .rdx, .rcx, .r8, .r9].filterMap (writableArg ∘ entry.regCaps) ++
    b.cert.callerArgs.filterMap (writableArg ∘ Slot.cap ∘ CallerArg.slot)

/-- Never give a callee write authority over a region outside the caller's
    writable arguments. This checks the same region map as stepModule. -/
def guestCall (m : ProgramModule) (a : AbsState) (allowed : List RegionId) (name : String) : Bool :=
  match m.procs.find? (·.name == name) with
  | none => false
  | some c => match c.cert.invs[0]? with
    | none => false
    | some e => (writableArgs c e).all fun i =>
      ((regionMap a e c).get i).any (allowed.contains ·)

def guestInsn (m : ProgramModule) (b : ProcBundle) (a : AbsState)
    (allowed : List RegionId) (i : Insn) : Bool :=
  let store := fun op n => (accessRegion a op).any (allowed.contains ·) &&
    checkAccessBytes b.cert.maxRid b.cert.globals a op true n
  match i with
  | .callSafe name io .. => !io && guestCall m a allowed name
  | .tailCallTable _ scratch base d ts io _ =>
    !io && (d :: ts.toList).all (guestCall m (a.writeScalars scratch base) allowed)
  | .ioSubmit .. | .ioReclaim .. | .unsafeOp => false
  | .storeReg _ op _ | .storeImm _ op _ => store op op.width.bytes
  | .vecStore _ v => if v.stack then v.inFrame a.spDelta else store v.addr v.size.bytes
  | .maskedMove true lane _ k _ v =>
    (accessRegion a v.addr).any (allowed.contains ·) && checkMasked a true lane k v
  | .stackStore _ d push =>
    let sp := if push then a.spDelta - 8 else a.spDelta
    decide (-4096 ≤ sp ∧ 0 ≤ d ∧ sp + d + 8 ≤ 0)
  | .stackZero n => decide (a.spDelta + n ≤ 0)
  | .arrStore op .. => checkArray b.cert.arrays a op
  | _ => true

def hermeticProc (m : ProgramModule) (b : ProcBundle) : Bool :=
  !b.io && !b.transfers && !hasGuardedProc b && match b.cert.invs[0]? with
  | none => false
  | some e =>
    let allowed := writableArgs b e
    m.publicGlobals.all (fun g => !allowed.contains g.rid) &&
    (List.range b.prog.size).all fun pc =>
      match b.prog[pc]?, b.cert.invs[pc]? with
      | some i, some a => guestInsn m b a allowed i
      | _, _ => false

def checkHermetic (p : ModulePolicy) (m : ProgramModule) : Bool :=
  !p.hasUnsafe && p.imports.isEmpty && p.publicGlobals.all (!·.writable) &&
  p.exports.all (fun x => !x.io && !hasGuardedExport x) && m.imports.isEmpty && m.procs.all (hermeticProc m)

def checkProcPolicy (m : WireMachModule) (x : ProcPolicy) : Bool :=
  match x.fuelReg with
  | none => true
  | some r => m.procs.any fun b =>
    b.name == x.name && checkFuelBounded r b.insns b.cert.invs &&
    certifyProgram (b.insns.map (·.toInsn)) b.cert

def checkSandbox (p : ModulePolicy) (m : WireMachModule) : Bool :=
  (!p.hermetic || checkHermetic p m.toProgramModule) && p.procs.all (checkProcPolicy m)

namespace CertWire
open WireReader PolicyWire

private def nat : WireDecode Nat := return (← u32).toNat
private def wide : WireDecode Nat := return (← u64).toNat
private def signed : WireDecode Int := return (← u64).toInt64.toInt
private def bit : WireDecode Bool := WireField.read
private def word : WireDecode (BitVec 64) := return (← u64).toBitVec

private def count (limit minBytes : Nat) : WireDecode Nat := do
  let n ← nat
  guard (n ≤ limit && minBytes * n ≤ (← get).remaining)
  return n

private def fixed (n : Nat) (item : WireDecode α) : WireDecode (Array α) := do
  let mut xs := Array.emptyWithCapacity n
  for _ in [:n] do xs := xs.push (← item)
  return xs

private def facts (minBytes : Nat) (item : WireDecode α) (tail : List α := [])
    (limit : Nat := x86MaxRows.toNat) : WireDecode (List α) := do
  let n ← count limit minBytes
  let mut xs := tail
  for _ in [:n] do xs := (← item) :: xs
  return xs

private def pair : WireDecode (Nat × Nat) := return (← nat, ← nat)

private def fields (size : Nat) : WireDecode FieldSpans := do
  let spans ← facts 8 pair
  guard (spans.all fun (lo, stop) => lo < stop && stop ≤ size)
  return spans.reverse

private def global : WireDecode GlobalSpec := do
  let rid ← nat
  let size ← nat
  return ⟨rid, size, ← bit, ← nat, ← fields size, ← bit⟩

private def cap : WireDecode RegCap := do
  let tag ← byte
  match tag with
  | x86Scalar => return .scalar
  | x86Raw => return .rawPtr
  | x86Ptr | x86OptPtr =>
    let rid ← nat
    let size ← nat
    let wr ← bit
    let fs ← fields size
    return if tag == x86Ptr then .ptrRegion rid size wr fs else .optPtr rid size wr fs
  | x86Slice => return .sliceRegion (← nat) (← nat) (← nat) (← bit) false
  | x86GuardedSlice =>
    let rid ← nat
    let len ← nat
    let es ← nat
    let wr ← bit
    guard ([1, 2, 4, 8].contains es)
    return .sliceRegion rid len es wr true
  | _ => failure

private def slot : WireDecode Slot := return ⟨← signed, ← nat, ← cap⟩

private def flags : WireDecode FlagFact := do
  match ← byte with
  | 0 => return .none
  | 1 => return .cmpVals (← WireField.read) (← nat) (← nat)
  | 2 => return .cmpImm (← WireField.read) (← nat) (← word)
  | 3 => return .testSelf (← WireField.read) (← nat)
  | _ => failure

private def invariant (inputs : List Slot) : WireDecode AbsState := do
  let spDelta ← signed
  let nextVal ← nat
  let rdxSignExt : Option Width ← WireField.read
  guard (rdxSignExt.all Width.wide)
  let fl ← flags
  let vals ← fixed 16 nat
  let caps ← fixed 16 cap
  let intervals ← facts 20 (do return (← nat, Interval.mk (← word) (← word)))
  let tnums ← facts 20 (do return (← nat, Tnum.mk (← word) (← word)))
  let diffs ← facts 16 (do return DiffEdge.mk (← nat) (← nat) (← wide))
  let sums ← facts 12 (do return SumEq.mk (← nat) (← nat) (← nat))
  let scaledBy ← facts 24 (do return ScaledBy.mk (← nat) (← nat) (← wide) (← wide))
  let sext32 ← facts 4 nat
  let maskPrefixes ← facts 13 (do return MaskPrefixFact.mk (← WireField.read) (← nat) (← nat) (← nat))
  let initBytes ← nat
  let liveRegs ← facts 4 nat
  let pending ← facts 4 nat
  let slots ← facts 13 (do let s ← slot; guard (s.off < 0); return s) inputs
  return { regVals := fun r => vals.getD r.toNat 0, regCaps := fun r => caps.getD r.toNat .scalar
           intervals, tnums, diffs, sums, scaledBy, sext32, maskPrefixes, liveRegs := liveRegs.reverse, flags := fl
           rdxSignExt, spDelta, initBytes, slots, nextVal, pending }

private def symbol : WireDecode String := do
  let len ← count x86MaxName.toNat 1
  guard (len > 0)
  let r ← get
  let some name := String.fromUTF8? (r.bytes.extract r.pos (r.pos + len)) | failure
  guard (!name.contains '\x00' && !name.any Char.isWhitespace)
  set { r with pos := r.pos + len }
  return name

private def symbols : WireDecode (Array String) := do
  let n ← count 8192 5
  let mut names := Array.emptyWithCapacity n
  let mut seen : Std.HashSet String := {}
  for _ in [:n] do
    let name ← symbol
    guard (!seen.contains name)
    names := names.push name
    seen := seen.insert name
  return names

private def resolve (names : Array String) (id : Nat) : WireDecode String := do
  let some name := names[id]? | failure
  return name

private def instruction (names : Array String) : WireDecode MachInsn := do
  let ins ← (decodeMachInsn : WireDecode MachInsn)
  guard ins.wellFormed
  match ins with
  | .callSafe id .. => guard (id.toNat < names.size)
  | .tailCallTable _ _ _ d ts .. =>
    guard (d.toNat < names.size && ts.all (fun id => id.toNat < names.size))
  | _ => pure ()
  return ins

private def args : WireDecode (List CallerArg) :=
  facts 14 (do return CallerArg.mk (← slot) (← bit)) [] x86MaxArgs.toNat

/-- MWP1 uses inline names, never IDs from the untrusted symbol table.
    The MWC1 fingerprint covers the shared cap, slot and global encodings.
    Both readers prepend caller arguments and globals in encounter order. -/
def readPolicy : WireDecode ModulePolicy := do
  guard ((← u32) == policyWireMagic)
  guard ((← u64) == certSchemaFingerprint)
  let start ← get
  let (hermetic, hasUnsafe, procs) ← if (← u32) == x86GuestMarker then do
    guard ((← byte) == x86GuestVersion)
    let hermetic ← bit
    let hasUnsafe ← bit
    let procs ← facts 6 (do
      let name ← symbol
      let reg ← byte
      let fuelReg ← if reg == x86NoFuel then pure none else do
        let some r := Reg.ofNat? reg.toNat | failure
        pure (some r)
      return ProcPolicy.mk name fuelReg)
    guard (procs.map ProcPolicy.name).Nodup
    pure (hermetic, hasUnsafe, procs)
  else do
    set start
    pure (false, false, [])
  let exports ← facts 16 (do
    return ExportPolicy.mk (← symbol) (← bit) (← cap) (← cap) (← cap) (← cap) (← cap) (← cap) (← args) (← bit) (← facts 4 nat))
  let imports ← facts 6 (do return ImportPolicy.mk (← symbol) (← bit))
  let statics ← facts 23 (do
    let g ← global
    let name ← symbol
    let n := if g.writable then 0 else g.size
    let r ← get
    guard (n ≤ r.remaining)
    set { r with pos := r.pos + n }
    return (g, name, r.bytes.extract r.pos (r.pos + n)))
  guard ((← get).remaining == 0)
  return { exports, imports, publicGlobals := statics.map Prod.fst, objects := statics.map Prod.snd, hermetic, hasUnsafe, procs }

/-- A body whose certificate still lacks the invariants to be derived. The
    postcondition of a call depends on the summaries of later procedures. -/
private structure SparseProc where
  proc : WireMachProc
  invs : Array (Option AbsState)

private def SparseProc.expand (names : Array String) (procs : List WireMachProc) (s : SparseProc) :
    Option WireMachProc := do
  let p := s.proc
  let c := p.cert
  let prog := (bundleOf names procs p).prog
  if p.result.cold && !X86.Cold.valid (X86.Cold.saved p.insns prog) p.insns c.arrays then
    return { p with inferenceFailure := some (0,"invalid cold save/restore frame") }
  let some entry ← s.invs[0]? | none
  if (s.invs.all Option.isNone (start := 1)) && c.fallRens.all List.isEmpty &&
      c.branchRens.all List.isEmpty then
    match inferProcCert.propose c.maxRid c.globals entry c.callerArgs c.arrays prog with
    | .error why =>
      -- A well-framed but unprovable body must be rejected, not reported
      -- as a parse error. An empty invariant array always fails checkEntry.
      return { p with inferenceFailure := some why }
    | .ok cert =>
      -- As with the other proposed facts, checkLink verifies retention at
      -- every return and policyMatches checks the exported effect.
      let retained := if p.io && p.retained.isEmpty then
        c.globals.filterMap fun g =>
          if prog.zip cert.invs |>.any (fun (i, a) => i == .ret && !a.liveRegs.contains g.rid)
          then some g.rid else none
        else p.retained
      return { p with cert, retained }
  let invs ← expandInvs c.globals prog s.invs
  return { p with cert := { c with invs } }

private def bundle (names : Array String) : WireDecode SparseProc := do
  let name ← resolve names (← nat)
  let io ← bit
  let exported ← bit
  let transfers ← bit
  let retained ← facts 4 nat
  let localStackBound ← nat
  let totalStackBound ← nat
  let rank ← nat
  let maxRid ← nat
  guard (maxRid ≤ 65536)
  let globals ← facts 18 global
  let callerArgs ← args
  let arrays ← facts 16 (do return StackArray.mk (← signed) (← nat) (← nat))
  -- Minimum 2 opcode bytes and a tag per PC.
  let n ← count machMaxInsns 3
  guard (n > 0)
  let insns ← fixed n (instruction names)
  let inputs := callerArgs.map CallerArg.slot
  let mut invs := Array.emptyWithCapacity n
  let mut fallRens := Array.emptyWithCapacity n
  let mut branchRens := Array.emptyWithCapacity n
  for _ in [:n] do
    let tag ← byte
    guard (tag < 8)
    let ren (bit : UInt8) : WireDecode (List (ValId × ValId)) :=
      if tag &&& bit == 0 then pure [] else return (← facts 8 pair).reverse
    invs := invs.push (← if tag &&& 1 == 0 then pure none else some <$> invariant inputs)
    fallRens := fallRens.push (← ren 2)
    branchRens := branchRens.push (← ren 4)
  let cert := { maxRid, globals, invs := #[], fallRens, branchRens, callerArgs, arrays : Certificate }
  let tag ← byte
  let cold := tag &&& 4 != 0
  let bound ← match tag &&& 251 with
    | 0 => pure RetBound.none
    | 1 => pure (RetBound.atMost (← word))
    | 2 => do
      let some r := Reg.ofNat? (← byte).toNat | failure
      pure (.below r)
    | _ => failure
  let result := {bound with cold}
  if cold then
    guard (!exported && !io)
  else
    guard (insns.all fun i => match i with
      | .vecStore .. | .vecLoad .. => match i.toInsn with
        | .vecStore _ m | .vecLoad _ m => !m.stack
        | _ => false
      | _ => true)
  return ⟨{ name, io, exported, transfers, retained, insns, cert, localStackBound, totalStackBound, rank, result }, invs⟩

def read : WireDecode WireMachModule := do
  guard ((← u32) == certWireMagic)
  guard ((← u16) == certWireVersion)
  guard ((← u64) == machSchemaFingerprint)
  guard ((← u64) == certSchemaFingerprint)
  let names ← symbols
  let stackBound ← nat
  let imports ← facts 5 (do return (← resolve names (← nat), ← bit))
  let publicGlobals ← facts 18 global
  guard (publicGlobals.map GlobalSpec.rid).Nodup
  let sparse := (← fixed (← count 4096 185) (bundle names)).toList
  guard ((← get).remaining == 0)
  let some procs := sparse.mapM (SparseProc.expand names (sparse.map SparseProc.proc)) | failure
  return { names, imports, publicGlobals, procs, stackBound }

end CertWire

def decodeWireMachModule (bytes : ByteArray) : Option WireMachModule := do
  guard (bytes.size ≤ 128 * 1024 * 1024)
  return (← CertWire.read.run ⟨bytes, 0⟩).1

def decodeCertModule (bytes : ByteArray) : Option ProgramModule :=
  (decodeWireMachModule bytes).map WireMachModule.toProgramModule

def certifyWire (bytes : ByteArray) : UInt32 :=
  match decodeCertModule bytes with
  | none => 2
  | some m => if certifyModule m then 0 else 1

def decodeModulePolicy (bytes : ByteArray) : Option ModulePolicy := do
  guard (bytes.size ≤ PolicyWire.x86MaxBytes.toNat)
  return (← CertWire.readPolicy.run ⟨bytes, 0⟩).1

def decodePublicPolicy (bytes : ByteArray) : Option PublicPolicy :=
  (decodeModulePolicy bytes).map ModulePolicy.toPublicPolicy

def certifyWireWithPolicy (policy cert : ByteArray) : UInt32 :=
  match decodeModulePolicy policy, decodeWireMachModule cert with
  | some p, some m => if checkModuleWithPolicy p.toPublicPolicy m.toProgramModule && checkSandbox p m then 0 else 1
  | _, _ => 2

-- One symbol "f", no imports/public globals, one exported procedure.
private def certBody (n : UInt8) (insns records : List UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.mk #[77,87,67,49,2,0]
  for fp in [machSchemaFingerprint, certSchemaFingerprint] do
    for i in [:8] do b := b.push (fp >>> (8 * i).toUInt64).toUInt8
  b := b ++ ByteArray.mk #[1,0,0,0, 1,0,0,0, 102, 0,0,0,0, 0,0,0,0, 0,0,0,0, 1,0,0,0,
                          0,0,0,0, 0,1,0, 0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0,
                          16,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0, n,0,0,0]
  return b ++ ByteArray.mk (insns ++ records ++ [0]).toArray

/-- All registers hold scalars and nothing else is known. -/
private def plainState (rax next : UInt8) : List UInt8 :=
  [0,0,0,0,0,0,0,0, next,0,0,0, 0,0, rax,0,0,0] ++
    (List.range 15).flatMap (fun i => [i.toUInt8 + 1,0,0,0]) ++ List.replicate 60 0

private def certSample : ByteArray := certBody 1 [3,0] (1 :: plainState 0 16)

#guard certifyWire certSample == 0
#guard certifyWire (certSample.set! 93 8) == 1
#guard certifyWire (certSample.set! 0 0) == 2
#guard certifyWire (certSample.set! 4 1) == 2
#guard certifyWire (certSample.set! 6 (certSample[6]! ^^^ 1)) == 2
#guard certifyWire (certSample.set! 14 (certSample[14]! ^^^ 1)) == 2
#guard certifyWire (certSample.set! 25 255) == 2
#guard certifyWire (certSample.set! 30 255) == 2
#guard certifyWire (certSample.set! 47 1) == 2
#guard certifyWire (certSample.set! 51 2) == 2
#guard certifyWire (certSample.set! 106 255) == 2
#guard certifyWire (certSample.extract 0 (certSample.size - 1)) == 2
#guard certifyWire (certSample.push 0) == 2

-- Replace ret with a syntactically valid call carrying an out-of-range ID.
#guard certifyWire (certSample.extract 0 90 ++ ByteArray.mk #[128,0, 1,0,0,0, 0, 0,0,0,0, 0] ++
  certSample.extract 92 certSample.size) == 2

-- Derived invariants. inc rax is 51,0,1,3,0, jmp is 100,0,target and a record is
-- its tag, an optional state and optional renamings.
private def inc : List UInt8 := [51,0,1,3,0]
private def jmp (pc : UInt8) : List UInt8 := [100,0,pc,0,0,0]
private def entry : List UInt8 := plainState 0 16
private def ren (tgt src : UInt8) : List UInt8 := [1,0,0,0, tgt,0,0,0, src,0,0,0]

#guard certifyWire (certBody 3 (inc ++ inc ++ [3,0]) (1 :: entry ++ [0, 0])) == 0
-- Inference needs an entry and handles jumps and unreachable code.
#guard certifyWire (certBody 1 [3,0] [0]) == 2
#guard certifyWire (certBody 2 (jmp 1 ++ [3,0]) (1 :: entry ++ [0])) == 0
#guard certifyWire (certBody 2 (jmp 1 ++ [3,0]) (1 :: entry ++ 1 :: entry)) == 0
#guard certifyWire (certBody 2 [3,0,3,0] (1 :: entry ++ [0])) == 0
#guard certifyWire (certBody 2 (inc ++ [3,0]) (1 :: entry ++ [8])) == 2
-- A stale explicit state is still checked, as is a branch out of the body.
#guard certifyWire (certBody 2 (inc ++ [3,0]) (1 :: entry ++ 1 :: entry)) == 1
#guard certifyWire (certBody 2 (inc ++ jmp 2) (1 :: entry ++ [0])) == 1
-- The entry cannot be weakened. An internal loop header can be inferred.
#guard certifyWire (certBody 2 (inc ++ jmp 0) (1 :: entry ++ [0])) == 1
#guard certifyWire (certBody 3 (inc ++ inc ++ jmp 1) (1 :: entry ++ [0, 0])) == 0
#guard certifyWire (certBody 3 ([1,0] ++ inc ++ jmp 1)
  (3 :: entry ++ ren 16 0 ++ 1 :: plainState 16 17 ++ 4 :: ren 16 17)) == 0
#guard certifyWire (certBody 3 ([1,0] ++ inc ++ jmp 1)
  (3 :: entry ++ ren 16 0 ++ 1 :: plainState 16 17 ++ [0])) == 1

private def policySample : ByteArray :=
  ByteArray.mk #[77,87,80,49] ++ certSample.extract 14 22 ++
    ByteArray.mk #[1,0,0,0, 1,0,0,0, 102, 0, 0,0,0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0,0]

#guard certifyWireWithPolicy policySample certSample == 0
#guard certifyWireWithPolicy certSample policySample == 2
#guard certifyWireWithPolicy (policySample.push 0) certSample == 2
#guard (List.range policySample.size).all fun n =>
  (decodePublicPolicy (policySample.extract 0 n)).isNone
-- Valid MWC1 in isolation, but no longer the exported scalar f.
#guard certifyWireWithPolicy policySample (certSample.set! 52 0) == 1
#guard certifyWireWithPolicy policySample (certSample.set! 51 1) == 1
#guard certifyWireWithPolicy policySample (certSample.set! 176 1) == 1
#guard certifyWireWithPolicy policySample (certSample.set! 171 1) == 1
#guard certifyWireWithPolicy policySample (certSample.extract 0 35 ++
  ByteArray.mk #[1,0,0,0, 0,0,0,0, 0] ++ certSample.extract 39 certSample.size) == 1
#guard certifyWireWithPolicy policySample (certSample.extract 0 39 ++
  ByteArray.mk #[1,0,0,0, 0,0,0,0, 8,0,0,0, 1, 8,0,0,0, 0,0,0,0, 1] ++
  certSample.extract 43 certSample.size) == 1

-- Both widths certify alone. Only the width specified by the caller is allowed.
private def callerSample : ByteArray :=
  ByteArray.mk #[1,0,0,0, 8,0,0,0,0,0,0,0, 16,0,0,0, 0,0]
private def stackPolicySample : ByteArray :=
  policySample.extract 0 28 ++ callerSample ++ policySample.extract 32 policySample.size
private def stackCertSample : ByteArray :=
  certSample.extract 0 78 ++ callerSample ++ (certSample.set! 101 17).extract 82 certSample.size

#guard certifyWireWithPolicy stackPolicySample stackCertSample == 0
#guard certifyWire (stackCertSample.set! 95 1) == 0
#guard certifyWireWithPolicy stackPolicySample (stackCertSample.set! 95 1) == 1

end MallowCert
