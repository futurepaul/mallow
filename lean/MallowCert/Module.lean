import MallowCert.Certify

namespace MallowCert

deriving instance ReflBEq, LawfulBEq for GlobalSpec

structure ProcBundle where
  name : String
  io : Bool
  exported : Bool
  transfers : Bool
  retained : List RegionId
  prog : Array Insn
  cert : Certificate
  localStackBound : Nat
  totalStackBound : Nat
  rank : Nat
  result : RetBound := .none

/-- Imports are explicit ABI assumptions. Non-I/O borrows end when the call returns. -/
structure ProgramModule where
  imports : List (String × Bool)
  publicGlobals : List GlobalSpec
  procs : List ProcBundle
  stackBound : Nat

/-- The policy covers all static regions. Only exported symbols are
    accessible by name to opaque imports. -/
def ProgramModule.linkGlobals (m : ProgramModule) : List GlobalSpec :=
  m.publicGlobals.filter GlobalSpec.linkVisible

/-- Attach only summaries of private definitions. checkLink independently
    checks the annotation, including for modules built without a decoder. -/
def annotateCalls (lookup : String → RetBound) (prog : Array Insn) : Array Insn :=
  prog.map fun ins => match ins with
    | .callSafe name io args tail _ => .callSafe name io args tail (lookup name)
    | i => i

def ProgramModule.resultOf (m : ProgramModule) (name : String) : RetBound :=
  match m.procs.find? (·.name == name) with
  | some c => if c.exported then .none else c.result
  | none => .none

def entryShape (a : AbsState) (args : List CallerArg := []) : Bool :=
  Reg.all.all (fun r => a.regVals r == r.toNat) &&
  (decide (a.scaledBy = []) && (decide (a.sext32 = []) && decide (a.maskPrefixes = []))) && decide (a.sums = []) && decide (a.flags = .none) && decide (a.rdxSignExt = none) &&
  (decide (a.spDelta = 0) && decide (a.initBytes = 0)) && decide (a.slots = args.map CallerArg.slot) && (a.nextVal == 16 + args.length && a.pending.isEmpty)

/-- Both host and internal calls use the same entry-relative ABI. -/
def validCallerArgs (b : ProcBundle) (a : AbsState) : Bool :=
  let args := b.cert.callerArgs
  let scalarId := fun v =>
    match Reg.ofNat? v with
    | some r => r != .rsp && a.regCaps r == .scalar
    | none => args.any fun p => p.slot.vid == v && p.slot.cap == .scalar
  let paired := fun cap => match cap with
    | RegCap.sliceRegion _ len elem _ gd => scalarId len && decide (0 < elem ∧ elem < 2^64) && (!gd || [1, 2, 4, 8].contains elem)
    | _ => true
  decide (args.map (·.slot.off)).Nodup && decide (args.map (·.slot.vid)).Nodup &&
    Reg.all.all (fun r => paired (a.regCaps r)) &&
    args.all fun p =>
      decide (8 ≤ p.slot.off ∧ p.slot.off % 8 = 0 ∧ p.slot.off < 2^31 ∧
        16 ≤ p.slot.vid ∧ p.slot.vid < 16 + args.length) &&
      (match p.slot.cap with
       | .scalar => true
       | .ptrRegion .. | .sliceRegion .. => !p.u32
       | _ => false) && paired p.slot.cap &&
      (regionOf p.slot.cap).all (fun rid => decide (rid < b.cert.maxRid) &&
        b.cert.globals.all (·.rid != rid))

/-- Reserve array bytes throughout the procedure, even at PCs where no
    invariant mentions the spill. Explicitly check pushes and vector writes. -/
def arrayLayout (b : ProcBundle) : Bool :=
  let arrays := b.cert.arrays
  arrays.isEmpty || (decide (arrays.map StackArray.base).Nodup &&
    arrays.all fun ar =>
      [1,2,4,8].contains ar.elem &&
      decide (0 < ar.len ∧ ar.len % ar.elem = 0 ∧ -(b.localStackBound : Int) ≤ ar.base ∧
        -4096 ≤ ar.base ∧ ar.base + ar.len ≤ 0) &&
      arrays.all (fun other => other.base == ar.base || decide (ar.disjoint other.base other.len)) &&
      (List.range b.prog.size).all fun pc =>
        match b.prog[pc]?, b.cert.invs[pc]? with
        | some ins, some a =>
          a.slots.all (fun p => decide (ar.disjoint p.off 8)) &&
          match ins with
          | .stackStore _ d push =>
            decide (ar.disjoint ((if push then a.spDelta - 8 else a.spDelta) + d) 8)
          | .vecStore _ m => !m.stack || decide (ar.disjoint (a.spDelta + m.addr.disp) m.size.bytes)
          | .nop | .assertFact .. | .movReg .. | .movImm .. | .movzxReg .. | .movzxMem ..
          | .movsxReg .. | .movsxMem .. | .cmovReg .. | .loadMem .. | .storeReg .. | .storeImm ..
          | .lea .. | .aluReg .. | .aluImm .. | .imulReg .. | .imulImm .. | .incDec ..
          | .cmpMem .. | .setcc .. | .adcReg .. | .unary64 .. | .rotateCL .. | .cmpReg .. | .cmpImm ..
          | .testReg .. | .cqo .. | .divU .. | .divS .. | .jmp .. | .jcc .. | .jmpTable .. | .stackLoad ..
          | .arrLoad .. | .arrStore .. | .bswap .. | .count .. | .crc32 .. | .aluMem ..
          | .vecLoad .. | .vecPure | .ucomis .. | .vecPtest .. | .vecToGpr .. | .gprToVec .. | .bzhi .. | .kmovFromGpr .. | .kmovToGpr .. | .maskAlu .. | .vecToMask .. | .maskedMove .. | .shrx ..
          | .shlx .. | .sarx .. | .stackZero .. | .adjRsp .. | .callSafe .. | .tailCallTable .. | .ioSubmit .. | .ioReclaim ..
          | .mul .. | .xchg .. | .neg .. | .callerStackLoad .. | .trap | .ret | .unsafeOp => true
        | _, _ => false)

/-- Even when the successor drops a spill, its concrete qword write
    cannot leave pointer or saved-register bytes in a scalar array. -/
theorem arrayLayout_spill {b : ProcBundle} {ar : StackArray} {pc a r disp push}
    (hl : arrayLayout b = true) (ha : ar ∈ b.cert.arrays)
    (hp : pc < b.prog.size) (hi : b.prog[pc]? = some (.stackStore r disp push))
    (hinv : b.cert.invs[pc]? = some a) :
    ar.disjoint ((if push then a.spDelta - 8 else a.spDelta) + disp) 8 := by
  simp only [arrayLayout, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, List.all_eq_true] at hl
  rcases hl with empty | hl
  · simp [empty] at ha
  have ok := (hl.2 ar ha).2 pc (List.mem_range.mpr hp)
  simp only [hi, hinv, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2

def validInstructions (b : ProcBundle) : Bool :=
  b.cert.invs.all (fun a => a.spDelta % 8 == 0) && b.prog.all fun ins =>
    match ins with
    | .ioSubmit _ | .ioReclaim _ => b.transfers
    | .lea _ _ op => op.global.all fun id => b.cert.globals.any (·.rid == id)
    | .stackStore r disp push => r != .rsp && (!push || disp == 0)
    | .stackLoad _ disp pop => !pop || disp == 0
    | .nop | .assertFact .. | .movReg .. | .movImm .. | .movzxReg .. | .movzxMem ..
    | .movsxReg .. | .movsxMem .. | .cmovReg .. | .loadMem .. | .storeReg .. | .storeImm ..
    | .aluReg .. | .aluImm .. | .imulReg .. | .imulImm .. | .incDec .. | .cmpMem .. | .setcc .. | .adcReg ..
    | .unary64 .. | .rotateCL .. | .cmpReg .. | .cmpImm .. | .testReg .. | .cqo .. | .divU ..
    | .divS .. | .jmp .. | .jcc .. | .jmpTable .. | .arrLoad .. | .arrStore .. | .bswap .. | .count ..
    | .crc32 .. | .aluMem .. | .vecLoad .. | .vecStore .. | .vecPure | .ucomis .. | .vecPtest ..
    | .vecToGpr .. | .gprToVec .. | .bzhi .. | .kmovFromGpr .. | .kmovToGpr .. | .maskAlu .. | .vecToMask .. | .maskedMove .. | .shrx .. | .shlx .. | .sarx .. | .stackZero .. | .adjRsp .. | .callSafe .. | .tailCallTable ..
    | .mul .. | .xchg .. | .neg .. | .callerStackLoad .. | .trap | .ret | .unsafeOp => true

def checkEntry (b : ProcBundle) : Bool :=
  match b.cert.invs[0]? with
  | none => false
  | some a => entryShape a b.cert.callerArgs && (validInstructions b && arrayLayout b && validCallerArgs b a &&
      (b.io || !b.transfers) && (b.transfers || b.retained.isEmpty) &&
      b.retained.all (fun id => b.cert.globals.any (·.rid == id)) &&
      decide (b.cert.globals.map GlobalSpec.rid).Nodup &&
      b.cert.globals.all (fun g => decide g.align.isPowerOfTwo && a.liveRegs.contains g.rid &&
        Reg.all.all (fun r => regionOf (a.regCaps r) != some g.rid)) &&
      (!b.exported || (decide (a.intervals = []) &&
        a.tnums.isEmpty && a.diffs.isEmpty)))

/-- The pushed return address shifts the outgoing argument area by one word.
    Only initialized slots in the caller's own frame may be forwarded. -/
def outgoing (a : AbsState) (p : CallerArg) : Option Slot :=
  a.slots.find? fun q => q.off == a.spDelta + p.slot.off - 8 && decide (q.off ≤ -8)

def actual (a : AbsState) (c : ProcBundle) (v : ValId) : ValId :=
  match Reg.ofNat? v with
  | some r => a.regVals r
  | none => (((c.cert.callerArgs.find? (·.slot.vid == v)).bind (outgoing a)).map Slot.vid).getD (a.regVals .rax)

def checkRequires (a e : AbsState) (c : ProcBundle) : Bool :=
  e.intervals.all (fun p => (a.getInterval (actual a c p.1)).subsumedBy p.2) &&
  e.tnums.all (fun p => (a.getTnum (actual a c p.1)).subsumedBy p.2) &&
  e.diffs.all (fun d => proveDiffLe (actual a c d.lhs) (actual a c d.rhs) d.offset a.diffs)

/-- Derive pointer obligations from the callee, independent of caller annotations. -/
def formal (e : AbsState) (r : Reg) : CallArgCheck :=
  match e.regCaps r with
  | .scalar | .rawPtr => .scalar
  | .optPtr _ n w fs | .ptrRegion _ n w fs => .ptrRegion r n w fs
  | .sliceRegion _ l n w _ =>
    -- Split handles have no register-only annotation. mapsCap checks both words.
    match Reg.ofNat? l with
    | some lr => .sliceRegion r lr n w
    | none => .scalar

/-- Reject repeated formal IDs, including stack aliases. -/
def uniqueRegions (e : AbsState) (c : ProcBundle) : Bool :=
  decide ((c.cert.globals.map GlobalSpec.rid ++ Reg.all.filterMap (regionOf ∘ e.regCaps) ++
    c.cert.callerArgs.filterMap (regionOf ∘ Slot.cap ∘ CallerArg.slot)).Nodup)

/-- The finite domain makes the inverse lookup executable without iterating
    over an untrusted maximum RID. -/
structure RegionMap where
  ids : List RegionId
  resolve : RegionId → Option RegionId

def RegionMap.get (ρ : RegionMap) (i : RegionId) : Option RegionId :=
  if i ∈ ρ.ids then ρ.resolve i else none

/-- Only a unique borrower can write back. Shared views of an actual
    region are read-only, even if the caller owns writable memory. -/
def RegionMap.inverse (ρ : RegionMap) (j : RegionId) : Option RegionId :=
  match ρ.ids.filter (fun i => ρ.resolve i == some j) with
  | [i] => some i
  | _ => none

def RegionMap.borrow (ρ : RegionMap) (i j : RegionId) (r : Region) : Region :=
  { r with writable := ρ.inverse j == some i && r.writable }

def regionMap (a e : AbsState) (c : ProcBundle) : RegionMap :=
  ⟨e.liveRegs, fun i =>
    if c.cert.globals.any (fun g => g.rid == i) then some i
    else match Reg.all.find? (fun r => regionOf (e.regCaps r) == some i) with
      | some r => regionOf (a.regCaps r)
      | none => do
        let p ← c.cert.callerArgs.find? (fun p => regionOf p.slot.cap == some i)
        regionOf (← outgoing a p).cap⟩

def buildCalleeMem (ρ : RegionMap) (caller : Mem) : Mem :=
  ⟨fun i => (ρ.get i).bind fun j => (caller.regions j).map (ρ.borrow i j), 0⟩

/-- A borrow sufficient for an opaque call need not supply the exact
    field layout or slice length required by an internal entry invariant. -/
def mapsCap (a : AbsState) (c : ProcBundle) (ρ : RegionMap) (src dst : RegCap) : Bool :=
  match dst with
  | .scalar | .rawPtr => true
  | .ptrRegion i n w fs | .optPtr i n w fs =>
    match src with
    | .ptrRegion j m wr gs => ρ.get i == some j && decide (gs = fs ∧ n ≤ m ∧ (w = true → wr = true ∧ ρ.inverse j = some i))
    | .sliceRegion j _ _ wr _ => ρ.get i == some j && decide ([] = fs ∧ n = 0 ∧ (w = true → wr = true ∧ ρ.inverse j = some i))
    | _ => false
  | .sliceRegion i l n w g =>
    match src with
    | .sliceRegion j v m wr gs => ρ.get i == some j &&
        decide (v = actual a c l ∧ m = n ∧ (w = true → wr = true ∧ ρ.inverse j = some i) ∧ (g = true → gs = true))
    | _ => false

def checkOutgoing (a e : AbsState) (c : ProcBundle) : Bool :=
  c.cert.callerArgs.all fun p =>
    match outgoing a p with
    | none => false
    | some q =>
      decide (8 ≤ p.slot.off) && actual a c p.slot.vid == q.vid &&
      (p.slot.cap != .scalar || q.cap == .scalar) &&
      mapsCap a c (regionMap a e c) q.cap p.slot.cap

/-- Global and potentially retained borrows must always be exclusive.
    For pure calls mapsCap checks exclusivity of each writable argument.
    Every entry liveness fact must be backed by a live caller region. -/
def separated (a e : AbsState) (c : ProcBundle) : Bool :=
  let ρ := regionMap a e c
  (uniqueRegions e c && checkOutgoing a e c) &&
  c.cert.globals.all (fun g => ρ.get g.rid == some g.rid && ρ.inverse g.rid == some g.rid) &&
  Reg.all.all (fun r => mapsCap a c ρ (a.regCaps r) (e.regCaps r)) &&
  e.liveRegs.all fun i =>
    decide (i < c.cert.maxRid) &&
    match ρ.get i with
    | none => false
    | some j => a.liveRegs.contains j && (!c.io || ρ.inverse j == some i)

/-- Caller borrows are synchronous even for I/O. Only explicitly retained
    globals may be absent on return. -/
def ioPost (b c : ProcBundle) (pc : Nat) (ρ : RegionMap) : Bool :=
  match b.cert.invs[pc+1]? with
  | none => false
  | some post => post.liveRegs.all fun j =>
    (ρ.inverse j).all fun i => !c.retained.contains i

def globalsAvailable (b : ProcBundle) (globals : List GlobalSpec) (a : AbsState) : Bool :=
  globals.all fun g => b.cert.globals.any (· == g) && a.liveRegs.contains g.rid

/-- Transfer effects are transitive. No retained global may reappear as
    live in the caller until a separate reclamation instruction. -/
def propagates (b c : ProcBundle) (pc : Nat) : Bool :=
  (!c.transfers || b.transfers) &&
  match b.cert.invs[pc+1]? with
  | none => false
  | some post => c.retained.all fun id => !post.liveRegs.contains id

/-- I/O completion receipts can only name real parameters. A stack argument
    requires an ordinary call, since a tail jump has no outgoing frame. -/
def validCallABI (b : ProcBundle) (pc : Nat) (io : Bool) (args : List CallArgCheck)
    (e : AbsState) (callee : ProcBundle) : Bool :=
  (!io || (b.transfers && args.all (fun arg => arg == .scalar ||
    Reg.all.any (fun r => arg == formal e r)))) &&
  (callee.cert.callerArgs.isEmpty || match b.prog[pc]? with
    | some (.callSafe _ _ _ false _) => true
    | _ => false)

def checkTarget (b : ProcBundle) (pc : Nat) (a : AbsState) (io : Bool) (args : List CallArgCheck)
    (callee : ProcBundle) : Bool :=
  match callee.cert.invs[0]? with
  | none => false
  | some e =>
    (callee.io == io && validCallABI b pc io args e callee) &&
    checkRequires a e callee && separated a e callee &&
    globalsAvailable b callee.cert.globals a && (propagates b callee pc &&
      ioPost b callee pc (regionMap a e callee)) &&
    Reg.all.all (fun r => checkCallArg b.cert.maxRid a (formal e r) &&
      (decide (formal e r = .scalar) || args.any (fun arg => decide (arg = formal e r))))

/-- A tail jump reuses the caller's return address. The summary is followed
    by a synthetic return, which also checks preservation of the outer frame. -/
def validCallFrame (b : ProcBundle) (pc : Nat) (sp : Int) (tailCall : Bool) : Bool :=
  if tailCall then sp == 0 && decide (b.prog[pc + 1]? = some .ret)
  else (sp + 8) % 16 == 0

/-- An opaque I/O import may retain every link-visible object. Its
    continuation must forget them until an explicit ownership restoration. -/
def externalPost (m : ProgramModule) (b : ProcBundle) (pc : Nat) (io : Bool) : Bool :=
  !io || (b.transfers &&
    match b.cert.invs[pc+1]? with
    | none => false
    | some post => m.linkGlobals.all fun g => !post.liveRegs.contains g.rid)

/-- Call annotations describe the GP words, in order. Floating-point arguments
    occupy a separate register bank. A slice consumes two consecutive words. -/
def externRegisters (a : AbsState) : List Reg → List CallArgCheck → Bool
  | _, [] => true
  | r :: rs, .scalar :: args => a.regCaps r == .scalar && externRegisters a rs args
  | r :: rs, .ptrRegion p .. :: args => p == r && externRegisters a rs args
  | r :: l :: rs, .sliceRegion p n stride _ :: args =>
      p == r && n == l && a.regCaps l == .scalar && 0 < stride && externRegisters a rs args
  | _, _ => false

def CallArgCheck.writes : CallArgCheck → Bool
  | .scalar => false
  | .ptrRegion _ _ w _ | .sliceRegion _ _ _ w => w

def CallArgCheck.region (a : AbsState) (arg : CallArgCheck) : Option RegionId :=
  arg.ptr.bind fun r => regionOf (a.regCaps r)

/-- checkInsn checks the live capability, size, field protections and permission
    of every borrow. The linker additionally rules out writable aliases, including
    a second route to a public global. I/O imports still take scalars only. -/
def externReady (m : ProgramModule) (a : AbsState) (io : Bool) (args : List CallArgCheck) : Bool :=
  (!io || args.all (fun arg => decide (arg = .scalar))) &&
  externRegisters a [.rdi, .rsi, .rdx, .rcx, .r8, .r9] args &&
  decide (args.Pairwise fun x y =>
    (x.writes = false ∧ y.writes = false) ∨ x.region a ≠ y.region a) &&
  args.all fun arg => m.linkGlobals.all fun g =>
    (!arg.writes && !g.writable) || arg.region a != some g.rid

def linked (m : ProgramModule) (b : ProcBundle) (a : AbsState)
    (pc : Nat) (name : String) (io : Bool) (args : List CallArgCheck) (tailCall : Bool) : Bool :=
  validCallFrame b pc a.spDelta tailCall && (!io || b.io) &&
  match m.procs.find? (·.name == name) with
  | none => m.imports.contains (name, io) &&
      externReady m a io args &&
      globalsAvailable b m.linkGlobals a && externalPost m b pc io
  | some c => checkTarget b pc a io args c

def coldSavedGpr : List Reg := [.rcx,.rdx,.rsi,.rdi,.r8,.r9,.r10,.r11]

def checkReturn (a : AbsState) (result : RetBound) : Bool :=
  (!result.cold || coldSavedGpr.all (fun r => a.regVals r == r.toNat)) &&
  match result.fact with
  | .none => true
  | .atMost k => decide ((a.getInterval (a.regVals .rax)).hi ≤ k)
  | .below r => checkSlack a (a.regVals .rax) r.toNat 1

theorem checkReturn_sound {maxRid globals s a env result}
    (hs : Satisfies maxRid globals s a env) (ok : checkReturn a result = true) :
    RetBound.accepts s.entry (s.regs.get .rax) result = true ∧
    (result.cold = true → ∀ r ∈ coldSavedGpr, s.regs.get r = s.entry.get r) := by
  obtain ⟨fact,cold⟩ := result
  simp only [checkReturn,Bool.and_eq_true] at ok
  obtain ⟨keep,ok⟩ := ok
  constructor
  case right =>
    intro hc r hr
    change cold = true at hc
    simp [hc,List.all_eq_true] at keep
    rw [hs.regVals, keep r hr, hs.saved r (Reg.mem_all r)]
  cases fact with
  | none => rfl
  | atMost k =>
    simp only [RetBound.accepts, decide_eq_true_eq, hs.regVals]
    exact BitVec.le_trans (hs.getInterval_sound _).2 (of_decide_eq_true ok)
  | below r =>
    simp only [RetBound.accepts, decide_eq_true_eq, hs.regVals, ← hs.saved r (Reg.mem_all r)]
    exact BitVec.lt_def.mpr (checkSlack_sound hs ok)

def checkTailReturn (b c : ProcBundle) (a : AbsState) : Bool :=
  !(b.result.cold || c.result.cold) && match b.result.fact with
  | .none => true
  | .atMost k => !c.exported && match c.result.fact with
    | .atMost k' => decide (k' ≤ k)
    | _ => false
  | .below r => !c.exported && match c.result.fact with
    | .below r' => r' == r && a.regVals r == r.toNat
    | _ => false

def checkTailTarget (b : ProcBundle) (e0 a : AbsState) (io : Bool) (args : List CallArgCheck)
    (callee : ProcBundle) : Bool :=
  match callee.cert.invs[0]? with
  | none => false
  | some e =>
    let ρ := regionMap a e callee
    callee.io == io && callee.cert.callerArgs.isEmpty &&
    (!io || (b.transfers && args.all (fun arg => arg == .scalar ||
      Reg.all.any (fun r => arg == formal e r)))) &&
    checkRequires a e callee && separated a e callee &&
    globalsAvailable b callee.cert.globals a &&
    (!callee.transfers || b.transfers) &&
    (e0.liveRegs.all fun id => b.retained.contains id ||
      match ρ.inverse id with | none => true | some i => !callee.retained.contains i) &&
    (b.cert.globals.all fun g => b.retained.contains g.rid ||
      match ρ.inverse g.rid with | none => true | some i => !callee.retained.contains i) &&
    checkTailReturn b callee a &&
    Reg.all.all (fun r => checkCallArg b.cert.maxRid a (formal e r) &&
      (decide (formal e r = .scalar) || args.any (fun arg => decide (arg = formal e r))))

def checkLink (m : ProgramModule) (b : ProcBundle) (pc : Nat) : Bool :=
  match b.prog[pc]?, b.cert.invs[pc]?, b.cert.invs[0]? with
  | some ins, some a, some e =>
    match ins with
    | .callSafe name io args tailCall result => linked m b a pc name io args tailCall &&
        decide (result = m.resultOf name)
    | .tailCallTable _ scratch base defName targets io args =>
        let a' := a.writeScalars scratch base
        a.spDelta == 0 && scratch.isCallerSaved && base.isCallerSaved && (!io || b.io) &&
        (e.liveRegs.all fun id => b.retained.contains id || a.liveRegs.contains id) &&
        (b.cert.globals.all fun g => b.retained.contains g.rid || a.liveRegs.contains g.rid) &&
        (defName :: targets.toList).all fun name =>
          match m.procs.find? (·.name == name) with
          | none => false
          | some c => checkTailTarget b e a' io args c
    | .ret => (e.liveRegs.all (fun id => b.retained.contains id || a.liveRegs.contains id)) &&
        b.cert.globals.all (fun g => b.retained.contains g.rid || a.liveRegs.contains g.rid) &&
        checkReturn a b.result
    | .nop | .assertFact .. | .movReg .. | .movImm .. | .movzxReg .. | .movzxMem ..
    | .movsxReg .. | .movsxMem .. | .cmovReg .. | .loadMem .. | .storeReg .. | .storeImm ..
    | .lea .. | .aluReg .. | .aluImm .. | .imulReg .. | .imulImm .. | .incDec .. | .cmpMem ..
    | .setcc .. | .adcReg .. | .unary64 .. | .rotateCL .. | .cmpReg .. | .cmpImm .. | .testReg .. | .cqo ..
    | .divU .. | .divS .. | .jmp .. | .jcc .. | .jmpTable .. | .stackStore .. | .stackLoad .. | .arrLoad ..
    | .arrStore .. | .bswap .. | .count .. | .crc32 .. | .aluMem .. | .vecLoad .. | .vecStore ..
    | .vecPure | .ucomis .. | .vecPtest .. | .vecToGpr .. | .gprToVec .. | .bzhi .. | .kmovFromGpr .. | .kmovToGpr .. | .maskAlu .. | .vecToMask .. | .maskedMove .. | .shrx .. | .shlx .. | .sarx ..
    | .stackZero .. | .adjRsp .. | .ioSubmit .. | .ioReclaim ..
    | .mul .. | .xchg .. | .neg .. | .callerStackLoad .. | .trap | .unsafeOp => true
  | _, _, _ => false

/-- Bytes already committed at callee entry, measured from caller entry RSP.
    A tail jump reuses the caller's return address. -/
def callDepth (sp : Int) (tailCall : Bool) : Nat :=
  (-sp).toNat + if tailCall then 0 else 8

/-- The untrusted rank must strictly decrease even along zero-cost tail edges.
    An import's return address counts, but its own frame is outside the module. -/
def checkStackAt (m : ProgramModule) (b : ProcBundle) (pc : Nat) : Bool :=
  match b.prog[pc]?, b.cert.invs[pc]? with
  | some ins, some a =>
    decide ((-a.spDelta).toNat ≤ b.localStackBound) &&
    match ins with
    | .callSafe name _ _ tailCall _ =>
      let cost := callDepth a.spDelta tailCall
      match m.procs.find? (·.name == name) with
      | none => decide (cost ≤ b.totalStackBound)
      | some c => decide (c.rank < b.rank ∧ cost + c.totalStackBound ≤ b.totalStackBound)
    | .tailCallTable _ _ _ defName targets _ _ =>
      decide (a.spDelta = 0) &&
      (defName :: targets.toList).all fun name =>
        match m.procs.find? (·.name == name) with
        | none => false
        | some c => decide (c.totalStackBound ≤ b.totalStackBound)
    | .nop | .assertFact .. | .movReg .. | .movImm .. | .movzxReg .. | .movzxMem ..
    | .movsxReg .. | .movsxMem .. | .cmovReg .. | .loadMem .. | .storeReg .. | .storeImm ..
    | .lea .. | .aluReg .. | .aluImm .. | .imulReg .. | .imulImm .. | .incDec .. | .cmpMem ..
    | .setcc .. | .adcReg .. | .unary64 .. | .rotateCL .. | .cmpReg .. | .cmpImm .. | .testReg .. | .cqo ..
    | .divU .. | .divS .. | .jmp .. | .jcc .. | .jmpTable .. | .stackStore .. | .stackLoad .. | .arrLoad ..
    | .arrStore .. | .bswap .. | .count .. | .crc32 .. | .aluMem .. | .vecLoad .. | .vecStore ..
    | .vecPure | .ucomis .. | .vecPtest .. | .vecToGpr .. | .gprToVec .. | .bzhi .. | .kmovFromGpr .. | .kmovToGpr .. | .maskAlu .. | .vecToMask .. | .maskedMove .. | .shrx .. | .shlx .. | .sarx ..
    | .stackZero .. | .adjRsp .. | .ioSubmit .. | .ioReclaim ..
    | .mul .. | .xchg .. | .neg .. | .callerStackLoad .. | .trap | .ret | .unsafeOp => true
  | _, _ => false

def checkStack (m : ProgramModule) (b : ProcBundle) : Bool :=
  decide (b.localStackBound ≤ b.totalStackBound ∧ b.totalStackBound ≤ m.stackBound) &&
  (List.range b.prog.size).all (checkStackAt m b)

def certifyModule (m : ProgramModule) : Bool :=
  decide (m.procs.map ProcBundle.name).Nodup && !m.procs.isEmpty &&
  m.procs.all (checkStack m) &&
  m.procs.all (fun b => certifyProgram b.prog b.cert && checkEntry b &&
    (List.range b.prog.size).all (checkLink m b))

theorem stackChecks {m : ProgramModule} {b : ProcBundle}
    (h : certifyModule m = true) (hb : b ∈ m.procs) :
    (b.localStackBound ≤ b.totalStackBound ∧ b.totalStackBound ≤ m.stackBound) ∧
    ∀ pc, pc < b.prog.size → checkStackAt m b pc = true := by
  simp only [certifyModule, Bool.and_eq_true, List.all_eq_true] at h
  have checks := h.1.2 b hb
  simpa only [checkStack, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    using checks

/-- All internal calls in the instruction arrays, including unreachable sites. -/
def CallEdge (m : ProgramModule) (b c : ProcBundle) : Prop :=
  b ∈ m.procs ∧ ∃ pc name io args tailCall result,
    pc < b.prog.size ∧ b.prog[pc]? = some (.callSafe name io args tailCall result) ∧
    m.procs.find? (·.name == name) = some c

theorem certifyModule_acyclic {m : ProgramModule} (h : certifyModule m = true) :
    ∀ b, ¬ Relation.TransGen (CallEdge m) b b := by
  have edge : ∀ {b c}, CallEdge m b c → c.rank < b.rank := by
    rintro b c ⟨hb, pc, name, io, args, tailCall, result, hp, ins, target⟩
    have ok := (stackChecks h hb).2 pc hp
    cases ha : b.cert.invs[pc]? with
    | none => simp [checkStackAt, ins, ha] at ok
    | some a =>
      simp only [checkStackAt, ins, ha, target, Bool.and_eq_true, decide_eq_true_eq] at ok
      exact ok.2.1
  have path : ∀ {b c}, Relation.TransGen (CallEdge m) b c → c.rank < b.rank := by
    intro b c p
    induction p with
    | single e => exact edge e
    | tail _ e ih => exact Nat.lt_trans (edge e) ih
  exact fun b p => Nat.lt_irrefl b.rank (path p)

def entryEnv (rf : RegFile) (v : ValId) := rf.get ((Reg.ofNat? v).getD .rax)

def incoming (s : MachineState) (off : Int) : Option (BitVec 64) :=
  if off ≥ 8 then s.slots (s.mem.spDelta + off - 8) else none

def callEnv (s : MachineState) (c : ProcBundle) (v : ValId) : BitVec 64 :=
  match Reg.ofNat? v with
  | some r => s.regs.get r
  | none => match c.cert.callerArgs.find? (·.slot.vid == v) with
    | some p => (incoming s p.slot.off).getD (s.regs.get .rax)
    | none => s.regs.get .rax

theorem outgoing_word {maxRid globals s a env p q}
    (hs : Satisfies maxRid globals s a env) (h : outgoing a p = some q)
    (pos : 8 ≤ p.slot.off) :
    incoming s p.slot.off = some (env q.vid) ∧ CapValid maxRid s.mem env (env q.vid) q.cap := by
  have eq := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at eq
  simpa only [incoming, pos, ↓reduceIte, hs.spDelta, eq.1] using hs.slots q (List.mem_of_find?_eq_some h)

def requiresHold (e : AbsState) (s : MachineState) (c : ProcBundle) : Prop :=
  (∀ p ∈ e.intervals, p.2.contains (callEnv s c p.1)) ∧
  (∀ p ∈ e.tnums, p.2.contains (callEnv s c p.1)) ∧
  (∀ d ∈ e.diffs, d.holds (callEnv s c))

theorem callEnv_eq {maxRid globals s a env e c}
    (hs : Satisfies maxRid globals s a env) (sep : separated a e c = true) :
    callEnv s c = env ∘ actual a c := by
  funext v
  simp only [Function.comp_apply, callEnv, actual]
  cases hr : Reg.ofNat? v with
  | some r => exact hs.regVals r
  | none =>
    cases hp : c.cert.callerArgs.find? (·.slot.vid == v) with
    | none => exact hs.regVals .rax
    | some p =>
      simp only [separated, checkOutgoing, Bool.and_eq_true, List.all_eq_true] at sep
      have ok := sep.1.1.1.2 p (List.mem_of_find?_eq_some hp)
      cases hq : outgoing a p with
      | none => simp [hq] at ok
      | some q =>
        simp only [hq, Bool.and_eq_true, decide_eq_true_eq] at ok
        simp only [Option.bind_some, hq, (outgoing_word hs hq ok.1.1.1).1]
        rfl

theorem checkRequires_sound {maxRid globals s a env e c}
    (hs : Satisfies maxRid globals s a env) (sep : separated a e c = true)
    (hr : checkRequires a e c = true) : requiresHold e s c := by
  unfold requiresHold
  rw [callEnv_eq hs sep]
  simp only [checkRequires, Bool.and_eq_true, List.all_eq_true] at hr
  exact ⟨fun p hp => Interval.subsumedBy_sound (hr.1.1 p hp) (hs.getInterval_sound _),
         fun p hp => Tnum.subsumedBy_sound (hr.1.2 p hp) (hs.getTnum_sound _),
         fun d hd => proveDiffLe_sound env _ _ _ a.diffs hs.diffs (hr.2 d hd)⟩

def globalsLive (globals : List GlobalSpec) (caller : Mem) : Prop :=
  ∀ g ∈ globals, ∃ r, caller.regions g.rid = some r ∧
    r.alive = true ∧ r.inFlight = false ∧ r.base.toNat + r.span < 2^64

theorem globalsAvailable_sound {b : ProcBundle} {globals s a env}
    (hs : Satisfies b.cert.maxRid b.cert.globals s a env)
    (available : globalsAvailable b globals a = true) : globalsLive globals s.mem := by
  simp only [globalsAvailable, List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at available
  exact fun g hg => (hs.liveRegs g.rid (available g hg).2).2

/-- The ABI supplies a fresh frame and maps parameter regions. Globals keep
    the caller's region records, including the actual in-flight bits. -/
structure FrameView (c : ProcBundle) (e : AbsState) (s : MachineState) (mem : Mem) : Prop where
  wf : MemWF c.cert.maxRid c.cert.globals mem
  sp : mem.spDelta = 0
  caps : ∀ r, CapValid c.cert.maxRid mem (callEnv s c) (s.regs.get r) (e.regCaps r)
  slots : SlotsValid c.cert.maxRid mem (callEnv s c) (incoming s) (c.cert.callerArgs.map CallerArg.slot)
  shared : ∀ g ∈ c.cert.globals, mem.regions g.rid = s.mem.regions g.rid
  localLive : ∀ id ∈ e.liveRegs, (∀ g ∈ c.cert.globals, g.rid ≠ id) → id < c.cert.maxRid ∧
    ∃ r, mem.regions id = some r ∧ r.alive = true ∧ r.inFlight = false ∧
         r.base.toNat + r.span < 2^64

private theorem RegionMap.unique {ρ : RegionMap} {i j} (h : ρ.inverse j = some i) :
    ρ.ids.filter (fun k => ρ.resolve k == some j) = [i] := by
  unfold RegionMap.inverse at h
  split at h
  · cases h; assumption
  · contradiction

theorem RegionMap.of_inverse {ρ : RegionMap} {i j} (h : ρ.inverse j = some i) :
    ρ.get i = some j := by
  have m : i ∈ ρ.ids.filter (fun k => ρ.resolve k == some j) := by simp [unique h]
  obtain ⟨mem, eq⟩ := List.mem_filter.mp m
  simpa [get, mem] using eq

private theorem RegionMap.shared {ρ : RegionMap} {i k j} (ne : i ≠ k)
    (hi : ρ.get i = some j) (hk : ρ.get k = some j) : ρ.inverse j = none := by
  cases h : ρ.inverse j with
  | none => rfl
  | some l =>
    have one {x} (hx : ρ.get x = some j) : x = l := by
      have m : x ∈ ρ.ids.filter (fun y => ρ.resolve y == some j) := by
        unfold get at hx
        split at hx
        · exact List.mem_filter.mpr ⟨by assumption, beq_iff_eq.mpr hx⟩
        · contradiction
      simpa [unique h] using m
    exact (ne ((one hi).trans (one hk).symm)).elim

theorem separated_live {a e c} (sep : separated a e c = true) {i} (hi : i ∈ e.liveRegs) :
    i < c.cert.maxRid ∧ ∃ j, (regionMap a e c).get i = some j ∧
      j ∈ a.liveRegs := by
  simp only [separated, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at sep
  have h := sep.2 i hi
  cases hget : (regionMap a e c).get i with
  | none => simp [hget] at h
  | some j => exact ⟨h.1, j, rfl, by simp only [hget, Bool.and_eq_true] at h; simpa using h.2.1⟩

theorem separated_get {a e c} (sep : separated a e c = true) {i j}
    (h : (regionMap a e c).get i = some j) :
    i ∈ e.liveRegs ∧ i < c.cert.maxRid ∧ j ∈ a.liveRegs := by
  have hi : i ∈ e.liveRegs := by
    unfold RegionMap.get at h
    split at h
    · assumption
    · contradiction
  obtain ⟨lt, k, hk, rest⟩ := separated_live sep hi
  rw [h] at hk
  cases hk
  exact ⟨hi, lt, rest⟩

theorem separated_global {a e c} (sep : separated a e c = true) {g} (hg : g ∈ c.cert.globals) :
    (regionMap a e c).get g.rid = some g.rid := by
  simp only [separated, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at sep
  exact (sep.1.1.2 g hg).1

theorem separated_global_inverse {a e c} (sep : separated a e c = true) {g} (hg : g ∈ c.cert.globals) :
    (regionMap a e c).inverse g.rid = some g.rid := by
  simp only [separated, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at sep
  exact (sep.1.1.2 g hg).2

private theorem mappedCap_valid {maxRid globals s a env e c val src dst}
    (hs : Satisfies maxRid globals s a env) (sep : separated a e c = true)
    (cap : CapValid maxRid s.mem env val src)
    (ok : mapsCap a c (regionMap a e c) src dst = true) :
    CapValid c.cert.maxRid (buildCalleeMem (regionMap a e c) s.mem) (callEnv s c) val dst := by
  have lift {i j reg} (h : (regionMap a e c).get i = some j) (hr : s.mem.regions j = some reg) :
      (buildCalleeMem (regionMap a e c) s.mem).regions i = some ((regionMap a e c).borrow i j reg) := by
    simp [buildCalleeMem, h, hr]
  cases dst with
  | scalar | rawPtr => trivial
  | ptrRegion i n w fs | optPtr i n w fs =>
    try intro _
    cases src <;> simp only [mapsCap, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.false_eq_true] at ok
    case ptrRegion =>
      obtain ⟨_, reg, hr, alive, base, len, nw, perm, fields⟩ := cap
      exact ⟨(separated_get sep ok.1).2.1, _, lift ok.1 hr, alive, base,
        Nat.le_trans ok.2.2.1 len, nw, (fun hw => Bool.and_eq_true_iff.mpr
          ⟨beq_iff_eq.mpr (ok.2.2.2 hw).2, perm (ok.2.2.2 hw).1⟩), fields.trans ok.2.1⟩
    case sliceRegion =>
      obtain ⟨_, _, _, reg, hr, alive, base, _, nw, perm, fields, _⟩ := cap
      exact ⟨(separated_get sep ok.1).2.1, _, lift ok.1 hr, alive, base,
        by rw [ok.2.2.1]; exact Nat.zero_le _, nw, (fun hw => Bool.and_eq_true_iff.mpr
          ⟨beq_iff_eq.mpr (ok.2.2.2 hw).2, perm (ok.2.2.2 hw).1⟩), fields.trans ok.2.1⟩
  | sliceRegion i l n w g =>
    cases src <;> simp only [mapsCap, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.false_eq_true] at ok
    case sliceRegion =>
      obtain ⟨_, pos, lt, reg, hr, alive, base, len, nw, perm, fields, guardH⟩ := cap
      rw [← ok.2.2.1]
      refine ⟨(separated_get sep ok.1).2.1, pos, lt, _, lift ok.1 hr, alive,
        base, ?_, nw, (fun hw => Bool.and_eq_true_iff.mpr
          ⟨beq_iff_eq.mpr (ok.2.2.2.1 hw).2, perm (ok.2.2.2.1 hw).1⟩), fields, fun hg => guardH (ok.2.2.2.2 hg)⟩
      change reg.len = _
      rw [len, ok.2.1, callEnv_eq hs sep]
      rfl

/-- Internal entry has a concrete witness, including physical separation
    of all present regions and ownership of every live parameter. -/
theorem buildCalleeMem_frameView_of_sep {b c : ProcBundle} {s a env e}
    (hs : Satisfies b.cert.maxRid b.cert.globals s a env)
    (sep : separated a e c = true) (available : globalsAvailable b c.cert.globals a = true) :
    FrameView c e s (buildCalleeMem (regionMap a e c) s.mem) := by
  simp only [globalsAvailable, List.all_eq_true, Bool.and_eq_true, List.any_eq_true,
    beq_iff_eq] at available
  have shared (g) (hg : g ∈ c.cert.globals) :
      (buildCalleeMem (regionMap a e c) s.mem).regions g.rid = s.mem.regions g.rid := by
    cases hr : s.mem.regions g.rid <;>
      simp [buildCalleeMem, separated_global sep hg, hr, RegionMap.borrow, separated_global_inverse sep hg]
  have maps := sep
  simp only [separated, checkOutgoing, Bool.and_eq_true, List.all_eq_true] at maps
  refine ⟨⟨?_, ?_⟩, rfl, fun r => mappedCap_valid hs sep (hs.regCaps r)
    (maps.1.2 r (Reg.mem_all r)), ?_, shared, ?_⟩
  · intro i k ri rk _ _ ne hi hk
    cases fi : (regionMap a e c).get i with
    | none => simp [buildCalleeMem, fi] at hi
    | some j =>
      cases fk : (regionMap a e c).get k with
      | none => simp [buildCalleeMem, fk] at hk
      | some l =>
        obtain ⟨_, r, hr, _⟩ := hs.liveRegs j (separated_get sep fi).2.2
        obtain ⟨_, t, ht, _⟩ := hs.liveRegs l (separated_get sep fk).2.2
        simp [buildCalleeMem, fi, hr] at hi
        simp [buildCalleeMem, fk, ht] at hk
        subst ri rk
        by_cases eq : j = l
        · subst l
          simp [Region.separated, RegionMap.borrow, RegionMap.shared ne fi fk]
        · intro w
          apply hs.memWf.1 j l r t (hs.liveRegs j (separated_get sep fi).2.2).1
            (hs.liveRegs l (separated_get sep fk).2.2).1 eq hr ht
          exact w.imp (fun hw => (Bool.and_eq_true_iff.mp hw).2)
            (fun hw => (Bool.and_eq_true_iff.mp hw).2)
  · intro g hg
    obtain ⟨_, hg', rfl⟩ := (available g hg).1
    rw [shared _ hg]
    exact ⟨(separated_get sep (separated_global sep hg)).2.1, (hs.memWf.2 _ hg').2⟩
  · intro slot h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    have ok := maps.1.1.1.2 p hp
    cases hq : outgoing a p with
    | none => simp [hq] at ok
    | some q =>
      simp only [hq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
      have word := outgoing_word hs hq ok.1.1.1
      have eq : callEnv s c p.slot.vid = env q.vid := by
        rw [callEnv_eq hs sep, Function.comp_apply, ok.1.1.2]
      rw [eq]
      exact ⟨word.1, mappedCap_valid hs sep word.2 ok.2⟩
  · intro i hi _
    obtain ⟨lt, j, hj, live⟩ := separated_live sep hi
    obtain ⟨r, hr, rest⟩ := (hs.liveRegs j live).2
    exact ⟨lt, (regionMap a e c).borrow i j r, by simp [buildCalleeMem, hj, hr], rest⟩

theorem buildCalleeMem_frameView {b c : ProcBundle} {s a env pc io args e}
    (hs : Satisfies b.cert.maxRid b.cert.globals s a env)
    (he : c.cert.invs[0]? = some e) (target : checkTarget b pc a io args c = true) :
    FrameView c e s (buildCalleeMem (regionMap a e c) s.mem) := by
  simp only [checkTarget, he, Bool.and_eq_true, List.all_eq_true] at target
  exact buildCalleeMem_frameView_of_sep hs target.1.1.1.2 target.1.1.2

/-- Each callee sees arbitrary fresh scalar stack contents, independently
    of the caller's frame. The continuation retains the caller's bytes. -/
def invoke (s : MachineState) (mem : Mem) (bytes : Int → UInt8) : MachineState :=
  { s with pc := 0, mem, entry := s.regs, slots := incoming s, stackBytes := bytes, stackInit := fun _ => false, ioCompleted := fun _ => false }

theorem transferEntry {c : ProcBundle} {s : MachineState} {e mem bytes}
    (he : entryShape e c.cert.callerArgs = true) (hr : requiresHold e s c)
    (ready : globalsLive c.cert.globals s.mem) (hv : FrameView c e s mem) :
    Satisfies c.cert.maxRid c.cert.globals (invoke s mem bytes) e (callEnv s c) := by
  simp only [entryShape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨reg, ⟨scaled, sx, masks⟩⟩, sums⟩, flags⟩, rdx⟩, ⟨sp, init⟩⟩, slots⟩, _, pending⟩ := he
  have val (r : Reg) : callEnv s c r.toNat = s.regs.get r := by
    cases r <;> rfl
  exact {
    initialized := by intro k lo hi; omega
    pending := by simp [List.isEmpty_iff.mp pending]
    memWf := hv.wf
    regVals := fun r => by rw [reg r (Reg.mem_all r), val]; rfl
    regCaps := hv.caps
    intervals := hr.1
    tnums := hr.2.1
    diffs := hr.2.2
    sums := by simp [sums]
    scaledBy := by simp [scaled]
    sext32 := by simp [sx]
    maskPrefixes := by simp [masks]
    liveRegs := by
      intro id hid
      by_cases h : ∃ g ∈ c.cert.globals, g.rid = id
      · obtain ⟨g, hg, rfl⟩ := h
        refine ⟨(hv.wf.2 g hg).1, ?_⟩
        simp only [invoke, hv.shared g hg]
        exact ready g hg
      · exact hv.localLive id hid (by simpa using h)
    flags := by rw [flags]; trivial
    rdxSignExt := by rw [rdx]; trivial
    spDelta := by rw [sp]; exact hv.sp
    slots := by rw [slots]; exact hv.slots
    saved := fun r _ => val r
  }

/-- Procedures may rely on a subset of the declared static objects.
    Physical separation still covers the entire memory, including objects
    not named by the procedure. -/
theorem MemWF.restrict {maxRid globals used m} (h : MemWF maxRid globals m)
    (subset : ∀ g ∈ used, g ∈ globals) : MemWF maxRid used m :=
  ⟨h.1, fun g hg => h.2 g (subset g hg)⟩

/-- Interpret the extra value IDs using the actual caller-supplied words.
    The ABI assumptions below concern only registers, memory regions, and
    declared arguments. No arbitrary exported entry facts are assumed. -/
def abiEnv (rf : RegFile) (words : ValId → BitVec 64) (id : ValId) : BitVec 64 :=
  if id < 16 then entryEnv rf id else words id

theorem exportedEntry {b : ProcBundle} {e : AbsState} {s : MachineState} {words : ValId → BitVec 64}
    (hc : checkEntry b = true) (hex : b.exported = true) (he : b.cert.invs[0]? = some e)
    (hmem : MemWF b.cert.maxRid b.cert.globals s.mem) (hsp : s.mem.spDelta = 0)
    (hsaved : s.entry = s.regs)
    (hcaps : ∀ r, CapValid b.cert.maxRid s.mem (abiEnv s.regs words) (s.regs.get r) (e.regCaps r))
    (hlive : ∀ id ∈ e.liveRegs, id < b.cert.maxRid ∧ ∃ r,
      s.mem.regions id = some r ∧ r.alive = true ∧ r.inFlight = false ∧ r.base.toNat + r.span < 2^64)
    (hargs : ∀ p ∈ b.cert.callerArgs, s.slots p.slot.off = some (abiEnv s.regs words p.slot.vid) ∧
      CapValid b.cert.maxRid s.mem (abiEnv s.regs words) (abiEnv s.regs words p.slot.vid) p.slot.cap) :
    Satisfies b.cert.maxRid b.cert.globals s e (abiEnv s.regs words) := by
  simp only [checkEntry, he, hex, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, List.isEmpty_iff] at hc
  obtain ⟨shape, _, ⟨hiv, htn⟩, hd⟩ := hc
  simp only [entryShape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at shape
  obtain ⟨⟨⟨⟨⟨⟨⟨reg, ⟨scaled, sx, masks⟩⟩, sums⟩, flags⟩, rdx⟩, ⟨sp, init⟩⟩, slots⟩, _, pending⟩ := shape
  have val (r : Reg) : abiEnv s.regs words r.toNat = s.regs.get r := by cases r <;> rfl
  exact {
    initialized := by intro k lo hi; omega
    pending := by simp [List.isEmpty_iff.mp pending]
    memWf := hmem
    regVals := fun r => by rw [reg r (Reg.mem_all r), val]
    regCaps := hcaps
    intervals := by simp [hiv]
    tnums := by simp [htn]
    diffs := by simp [hd]
    sums := by simp [sums]
    scaledBy := by simp [scaled]
    sext32 := by simp [sx]
    maskPrefixes := by simp [masks]
    liveRegs := hlive
    flags := by rw [flags]; trivial
    rdxSignExt := by rw [rdx]; trivial
    spDelta := hsp.trans sp.symm
    slots := by
      rw [slots]
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact hargs p hp
    saved := fun r _ => by rw [hsaved, val]
  }

#print axioms exportedEntry

def argValid (b : ProcBundle) (s : MachineState) (arg : CallArgCheck) : Bool :=
  arg.holds s.mem b.cert.maxRid s.regs

theorem formalValid {b : ProcBundle} {s a env arg}
    (hs : Satisfies b.cert.maxRid b.cert.globals s a env)
    (hc : checkCallArg b.cert.maxRid a arg = true) : argValid b s arg = true := by
  exact checkCallArg_sound hs hc

/-- A normal return restores the entry registers and frame. Every procedure
    returns all borrows except policy-listed retained globals. -/
def returnsCleanly (b : ProcBundle) (s : MachineState) : Prop :=
  s.mem.spDelta = 0 ∧ (∀ r ∈ Reg.saved, s.regs.get r = s.entry.get r) ∧
  (∀ e, b.cert.invs[0]? = some e → ∀ id ∈ e.liveRegs, id ∉ b.retained →
    ∃ reg, s.mem.regions id = some reg ∧ reg.alive = true ∧ reg.inFlight = false) ∧
  (∀ g ∈ b.cert.globals, g.rid ∉ b.retained →
    ∃ reg, s.mem.regions g.rid = some reg ∧ reg.alive = true ∧ reg.inFlight = false) ∧
  RetBound.accepts s.entry (s.regs.get .rax) b.result = true ∧
  (b.result.cold = true → ∀ r ∈ coldSavedGpr, s.regs.get r = s.entry.get r)

theorem return_sound {m : ProgramModule} {b : ProcBundle} {s : MachineState} {a env}
    (hp : s.pc < b.prog.size) (ha : b.cert.invs[s.pc]? = some a)
    (hs : Satisfies b.cert.maxRid b.cert.globals s a env)
    (hc : certifyProgram b.prog b.cert = true) (hl : checkLink m b s.pc = true)
    (hr : b.prog[s.pc]? = some .ret) : returnsCleanly b s := by
  simp only [certifyProgram, Bool.and_eq_true, List.all_eq_true] at hc
  have ck := hc.2 s.pc (List.mem_range.mpr hp)
  rw [hr, ha] at ck
  simp only [Bool.and_eq_true] at ck
  have ret := ck.2
  simp only [checkInsn, ha, Insn.validWidths, Insn.stackSafe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ret
  split at ret
  · contradiction
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ret
  have exits := hl
  refine ⟨hs.spDelta.trans ret.1, ?_, ?_, ?_, ?_⟩
  · intro r h
    rw [hs.regVals, ret.2 r h, hs.saved r (Reg.mem_all r)]
  · intro e he id hid hfree
    simp only [checkLink, hr, ha, he, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
      List.contains_iff_mem] at hl
    obtain ⟨_, reg, hr, alive, nf, _⟩ := hs.liveRegs id ((hl.1.1 id hid).resolve_left hfree)
    exact ⟨reg, hr, alive, nf⟩
  · intro g hg hfree
    cases he : b.cert.invs[0]? with
    | none => simp [checkLink, hr, ha, he] at exits
    | some e =>
      simp only [checkLink, hr, ha, he, Bool.and_eq_true, List.all_eq_true,
        Bool.or_eq_true, List.contains_iff_mem] at exits
      obtain ⟨_, reg, hr, alive, nf, _⟩ := hs.liveRegs g.rid ((exits.1.2 g hg).resolve_left hfree)
      exact ⟨reg, hr, alive, nf⟩

  · cases he : b.cert.invs[0]? with
    | none => simp [checkLink, hr, ha, he] at hl
    | some e =>
      simp only [checkLink, hr, ha, he, Bool.and_eq_true] at hl
      exact checkReturn_sound hs hl.2

/-! ## Effects of concrete execution -/

/-- A procedure may change bytes and transfer ownership. Its memory
    domain, physical layout, permissions and protected bytes are fixed. -/
def RegionEffect (before after : Option Region) : Prop :=
  match before with
  | none => after = none
  | some r => ∃ data flight, after = some { r with bytes := data, inFlight := flight } ∧
      ∀ f ∈ r.fields, ∀ k, f.1 ≤ k ∧ k < f.2 → data k = r.bytes k

def MemEffect (before after : Mem) : Prop :=
  ∀ i, RegionEffect (before.regions i) (after.regions i)

theorem RegionEffect.refl (r) : RegionEffect r r := by
  cases r with
  | none => rfl
  | some r => exact ⟨r.bytes, r.inFlight, rfl, fun _ _ _ _ => rfl⟩

theorem MemEffect.refl (m) : MemEffect m m := fun _ => RegionEffect.refl _

theorem MemEffect.trans {m n p} (h : MemEffect m n) (k : MemEffect n p) : MemEffect m p := by
  intro i
  have a := h i
  have b := k i
  cases hi : m.regions i with
  | none =>
    rw [hi] at a
    change n.regions i = none at a
    rwa [a] at b
  | some r =>
    rw [hi] at a
    obtain ⟨_, _, ha, fa⟩ := a
    rw [ha] at b
    obtain ⟨d, fl, hb, fb⟩ := b
    exact ⟨d, fl, hb, fun f hf j hj => (fb f hf j hj).trans (fa f hf j hj)⟩

theorem MemEffect.present {m n : Mem} (h : MemEffect m n) {i r} (hi : m.regions i = some r) :
    ∃ data flight, n.regions i = some { r with bytes := data, inFlight := flight } ∧
      ∀ f ∈ r.fields, ∀ k, f.1 ≤ k ∧ k < f.2 → data k = r.bytes k := by
  have a := h i
  rw [hi] at a
  exact a

theorem MemEffect.wf {m n maxRid globals} (h : MemEffect m n) (hw : MemWF maxRid globals m) :
    MemWF maxRid globals n := by
  constructor
  · intro i j ri rj hi hj ne fi fj
    cases ai : m.regions i with
    | none => have e := h i; simp [RegionEffect, ai, fi] at e
    | some x =>
      cases aj : m.regions j with
      | none => have e := h j; simp [RegionEffect, aj, fj] at e
      | some y =>
        obtain ⟨_, _, ei, _⟩ := h.present ai
        obtain ⟨_, _, ej, _⟩ := h.present aj
        rw [ei] at fi; cases fi
        rw [ej] at fj; cases fj
        exact hw.1 i j x y hi hj ne ai aj
  · intro g hg
    obtain ⟨lt, r, hr, rest⟩ := hw.2 g hg
    obtain ⟨_, _, eq, _⟩ := h.present hr
    exact ⟨lt, _, eq, rest⟩

theorem MemEffect.cap {m n maxRid env val cap} (h : MemEffect m n)
    (hc : CapValid maxRid m env val cap) : CapValid maxRid n env val cap := by
  cases cap with
  | scalar | rawPtr => trivial
  | optPtr =>
    intro nz
    obtain ⟨lt, _, hr, rest⟩ := hc nz
    obtain ⟨_, _, eq, _⟩ := h.present hr
    exact ⟨lt, _, eq, rest⟩
  | ptrRegion =>
    obtain ⟨lt, _, hr, rest⟩ := hc
    obtain ⟨_, _, eq, _⟩ := h.present hr
    exact ⟨lt, _, eq, rest⟩
  | sliceRegion =>
    obtain ⟨lt, pos, size, _, hr, rest⟩ := hc
    obtain ⟨_, _, eq, _⟩ := h.present hr
    exact ⟨lt, pos, size, _, eq, rest⟩

/-- The audited extern may replace data bytes. It returns all borrows,
    preserving the layout, protected fields and ownership of every region.
    The proof permits arbitrary changes to unprotected data, so it does
    not depend on knowing which values the external code stores. -/
structure ExternEffect (before after : Mem) : Prop where
  effect : MemEffect before after
  sp : after.spDelta = before.spDelta
  ownership : ∀ i r, before.regions i = some r →
    ∃ data, after.regions i = some { r with bytes := data }

theorem ExternEffect.preserves {s : MachineState} {mem maxRid globals a env}
    (h : ExternEffect s.mem mem) (hs : Satisfies maxRid globals s a env) :
    Satisfies maxRid globals { s with mem } a env := by
  refine { hs with
    memWf := h.effect.wf hs.memWf
    spDelta := h.sp.trans hs.spDelta
    regCaps := fun r => h.effect.cap (hs.regCaps r)
    slots := fun p hp => ⟨(hs.slots p hp).1, h.effect.cap (hs.slots p hp).2⟩
    liveRegs := ?_
    pending := ?_ }
  · intro i hi
    obtain ⟨lt, r, hr, rest⟩ := hs.liveRegs i hi
    obtain ⟨_, eq⟩ := h.ownership i r hr
    exact ⟨lt, _, eq, rest⟩
  · intro i hi
    obtain ⟨lt, r, hr, rest⟩ := hs.pending i hi
    obtain ⟨_, eq⟩ := h.ownership i r hr
    exact ⟨lt, _, eq, rest⟩

/-- The register oracle can clobber any caller-saved register. The caller's
    stack and saved registers are untouched by the call summary. -/
theorem extern_frame {prog : Array Insn} {s t : MachineState} {maxRid name args tailCall result}
    (hi : prog[s.pc]? = some (.callSafe name false args tailCall result))
    (hn : stepConcrete prog s maxRid = .next t) :
    t.mem = s.mem ∧ t.slots = s.slots ∧ t.stackBytes = s.stackBytes ∧ t.stackInit = s.stackInit ∧
    ∀ r ∈ Reg.saved, t.regs.get r = s.regs.get r := by
  simp only [stepConcrete, hi, Insn.stackSafe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hn
  split at hn <;> try cases hn
  split at hn <;> cases hn
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro r hr
  cases r <;> first | rfl | simp [Reg.saved] at hr

/-- At every certified program point, check both the ordinary continuation
    (arbitrary caller-saved clobbers) and each internal invocation recursively. -/
def moduleSafe (m : ProgramModule) : Nat → ProcBundle → MachineState → Prop
  | 0, _, _ => True
  | n+1, b, s =>
    runsSafely b.prog b.cert.maxRid (n+1) s ∧
    (b.prog[s.pc]? = some .ret → returnsCleanly b s) ∧
    (∀ name io args tailCall result, b.prog[s.pc]? = some (.callSafe name io args tailCall result) →
      validCallFrame b s.pc s.mem.spDelta tailCall = true ∧ (io = true → b.io = true) ∧
      (((name, io) ∈ m.imports ∧ (∀ arg ∈ args, argValid b s arg) ∧
        (∃ a, b.cert.invs[s.pc]? = some a ∧
          externReady m a io args = true) ∧
        globalsLive m.linkGlobals s.mem ∧ externalPost m b s.pc io = true ∧
        (io = false → ∀ t mem, stepConcrete b.prog s b.cert.maxRid = .next t →
          ExternEffect t.mem mem → moduleSafe m n b { t with mem })) ∨
      ∃ c ∈ m.procs, c.name = name ∧ c.io = io ∧
        ∃ e, c.cert.invs[0]? = some e ∧ requiresHold e s c ∧
          (∀ r, argValid b s (formal e r)) ∧
          globalsLive c.cert.globals s.mem ∧ propagates b c s.pc = true ∧
          (∃ a, b.cert.invs[s.pc]? = some a ∧ separated a e c = true ∧
            FrameView c e s (buildCalleeMem (regionMap a e c) s.mem)) ∧
          ∀ mem bytes, FrameView c e s mem → moduleSafe m n c (invoke s mem bytes))) ∧
    (∀ s', stepConcrete b.prog s b.cert.maxRid = .next s' → moduleSafe m n b s')

theorem certifyModule_sound {m : ProgramModule} (h : certifyModule m = true) :
    ∀ n b, b ∈ m.procs → ∀ s : MachineState, s.pc < b.prog.size →
      (∃ a env, b.cert.invs[s.pc]? = some a ∧ Satisfies b.cert.maxRid b.cert.globals s a env) →
      moduleSafe m n b s := by
  simp only [certifyModule, Bool.and_eq_true, List.all_eq_true] at h
  have checks := h.2
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro b hb s hp hi
    obtain ⟨a, env, ha, hs⟩ := hi
    obtain ⟨⟨hc, he⟩, hl⟩ := checks b hb
    have step := step_preserves_certified b.prog b.cert hc s hp env ⟨a, ha, hs⟩
    have cont : ∀ s', stepConcrete b.prog s b.cert.maxRid = .next s' → moduleSafe m n b s' := by
      intro s' hn
      rw [hn] at step
      exact ih b hb s' step.1 step.2
    refine ⟨?_, return_sound hp ha hs hc (hl _ (List.mem_range.mpr hp)), ?_, cont⟩
    · have ck := hc
      simp only [certifyProgram, Bool.and_eq_true, List.all_eq_true] at ck
      have bound := ck.2 s.pc (List.mem_range.mpr hp)
      rw [Array.getElem?_eq_getElem hp, ha] at bound
      simp only [Bool.and_eq_true, decide_eq_true_eq] at bound
      refine ⟨by rw [hs.spDelta]; exact bound.1, ?_⟩
      cases hx : stepConcrete b.prog s b.cert.maxRid with
      | fault => rw [hx] at step; exact step
      | trap | halted => trivial
      | next s' =>
        have next := cont s' hx
        cases n with
        | zero => trivial
        | succ _ => exact next.1
    · intro name io args tailCall result hi
      have link := hl s.pc (List.mem_range.mpr hp)
      unfold checkEntry at he
      cases h0 : b.cert.invs[0]? with
      | none => simp [h0] at he
      | some e =>
        simp only [checkLink, hi, ha, h0, linked, Bool.and_eq_true] at link
        have link := link.1
        refine ⟨by rw [hs.spDelta]; exact link.1.1, ?_, ?_⟩
        · intro hio
          simpa [hio] using link.1.2
        have link := link.2
        cases hf : m.procs.find? (·.name == name) with
        | none =>
          left
          simp only [hf, Bool.and_eq_true, List.contains_iff_mem] at link
          obtain ⟨⟨⟨imported, ready⟩, available⟩, post⟩ := link
          refine ⟨imported, ?_, ⟨a, ha, ready⟩, globalsAvailable_sound (b := b) hs available, post, ?_⟩
          · by_cases valid : args.all (CallArgCheck.holds s.mem b.cert.maxRid s.regs) = true
            · exact List.all_eq_true.mp valid
            · simp [stepConcrete, hi, Insn.stackSafe, valid] at step
          · intro _ t mem hn effect
            rw [hn] at step
            obtain ⟨hp', a', env', ha', hs'⟩ := step
            exact ih b hb _ hp' ⟨a', env', ha', effect.preserves hs'⟩
        | some c =>
          right
          have hc := List.mem_of_find?_eq_some hf
          have checksC := checks c hc
          have shape := checksC.1.2
          cases hce : c.cert.invs[0]? with
          | none => simp [checkEntry, hce] at shape
          | some ce =>
            simp only [checkEntry, hce, Bool.and_eq_true] at shape
            simp only [hf] at link
            have view := buildCalleeMem_frameView hs hce link
            simp only [checkTarget, hce, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at link
            obtain ⟨⟨⟨⟨⟨⟨hio, _⟩, hreq⟩, sep⟩, hg⟩, ⟨post, _⟩⟩, argsOk⟩ := link
            have req := checkRequires_sound hs sep hreq
            have ready := globalsAvailable_sound (b := b) hs hg
            refine ⟨c, hc, by simpa using List.find?_some hf, hio, ce, hce, req,
              fun r => formalValid (b := b) hs (argsOk r (Reg.mem_all r)).1, ready, post, ?_, ?_⟩
            · exact ⟨a, ha, sep, view⟩
            intro mem bytes hv
            have pos := checksC.1.1
            simp only [certifyProgram, Bool.and_eq_true, decide_eq_true_eq] at pos
            exact ih c hc (invoke s mem bytes) pos.1.1
              ⟨ce, _, hce, transferEntry (s := s) shape.1 req ready hv⟩

/-- Stack depths observed in any finite prefix of the module semantics.
    A call has two branches: `next` explores the continuation after the
    caller's frame is restored, and `enter` explores the callee while the
    caller's bytes are still outstanding. `call` includes the return address
    even on an import. The external implementation's own stack and any
    reentry from outside this module are ABI obligations. -/
inductive StackUse (m : ProgramModule) : ProcBundle → MachineState → Nat → Prop
  | here {b s} : StackUse m b s (-s.mem.spDelta).toNat
  | next {b s s' depth} : stepConcrete b.prog s b.cert.maxRid = .next s' →
      StackUse m b s' depth → StackUse m b s depth
  | call {b s name io args tailCall result} :
      b.prog[s.pc]? = some (.callSafe name io args tailCall result) →
      StackUse m b s (callDepth s.mem.spDelta tailCall)
  | tailTable {b s idx sc ba d ts io args} :
      b.prog[s.pc]? = some (.tailCallTable idx sc ba d ts io args) →
      StackUse m b s (callDepth s.mem.spDelta true)
  | enter {b s name io args tailCall result c e mem bytes depth} :
      b.prog[s.pc]? = some (.callSafe name io args tailCall result) →
      m.procs.find? (·.name == name) = some c →
      c.cert.invs[0]? = some e → FrameView c e s mem →
      StackUse m c (invoke s mem bytes) depth →
      StackUse m b s (callDepth s.mem.spDelta tailCall + depth)

/-- The local and transitive budgets apply to actual SP deltas, for all
    choices of call oracles and ABI frame views. -/
theorem certifyModule_stack {m : ProgramModule} (h : certifyModule m = true)
    {b s depth} (use : StackUse m b s depth) (hb : b ∈ m.procs) (hp : s.pc < b.prog.size)
    (hi : ∃ a env, b.cert.invs[s.pc]? = some a ∧ Satisfies b.cert.maxRid b.cert.globals s a env) :
    depth ≤ b.totalStackBound ∧ b.totalStackBound ≤ m.stackBound := by
  have checks := h
  simp only [certifyModule, Bool.and_eq_true, List.all_eq_true] at checks
  induction use with
  | @here b s =>
    obtain ⟨a, env, ha, hs⟩ := hi
    have ⟨bounds, atPc⟩ := stackChecks h hb
    have ok := atPc s.pc hp
    simp only [checkStackAt, Array.getElem?_eq_getElem hp, ha, Bool.and_eq_true,
      decide_eq_true_eq] at ok
    rw [hs.spDelta]
    exact ⟨Nat.le_trans ok.1 bounds.1, bounds.2⟩
  | @next b s s' depth hn _ ih =>
    obtain ⟨a, env, ha, hs⟩ := hi
    have step := step_preserves_certified b.prog b.cert (checks.2 b hb).1.1 s hp env ⟨a, ha, hs⟩
    rw [hn] at step
    exact ih hb step.1 step.2
  | @call b s name io args tailCall result ins =>
    obtain ⟨a, env, ha, hs⟩ := hi
    have ⟨bounds, atPc⟩ := stackChecks h hb
    have ok := atPc s.pc hp
    refine ⟨?_, bounds.2⟩
    rw [hs.spDelta]
    cases target : m.procs.find? (·.name == name) <;>
      simp only [checkStackAt, ins, ha, target, Bool.and_eq_true, decide_eq_true_eq] at ok
    · exact ok.2
    · exact Nat.le_trans (Nat.le_add_right _ _) ok.2.2
  | @tailTable b s idx sc ba d ts io args ins =>
    obtain ⟨a, env, ha, hs⟩ := hi
    have ⟨bounds, atPc⟩ := stackChecks h hb
    have ok := atPc s.pc hp
    simp only [checkStackAt, ins, ha, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨?_, bounds.2⟩
    simp [callDepth, hs.spDelta, ok.2.1]
  | @enter b s name io args tailCall result c e mem bytes depth ins target he hv _ ih =>
    obtain ⟨a, env, ha, hs⟩ := hi
    have ⟨bounds, atPc⟩ := stackChecks h hb
    have ok := atPc s.pc hp
    simp only [checkStackAt, ins, ha, target, Bool.and_eq_true, decide_eq_true_eq] at ok
    have link := (checks.2 b hb).2 s.pc (List.mem_range.mpr hp)
    cases h0 : b.cert.invs[0]? with
    | none => simp [checkLink, ins, ha, h0] at link
    | some _ =>
      simp only [checkLink, ins, ha, h0, linked, target, checkTarget, he, Bool.and_eq_true] at link
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, req⟩, sep⟩, available⟩, _⟩, _⟩ := link.1.2
      have hc := List.mem_of_find?_eq_some target
      have ⟨⟨pos, shape⟩, _⟩ := checks.2 c hc
      simp only [checkEntry, he, Bool.and_eq_true] at shape
      simp only [certifyProgram, Bool.and_eq_true, decide_eq_true_eq] at pos
      have init := transferEntry (s := s) (bytes := bytes) shape.1 (checkRequires_sound hs sep req)
        (globalsAvailable_sound (b := b) hs available) hv
      have nested := ih hc pos.1.1 ⟨e, _, he, init⟩
      rw [hs.spDelta]
      exact ⟨Nat.le_trans (Nat.add_le_add_left nested.1 _) ok.2.2, bounds.2⟩

private theorem effect_update {m : Mem} {i r data fl} (hr : m.regions i = some r)
    (fields : ∀ f ∈ r.fields, ∀ k, f.1 ≤ k ∧ k < f.2 → data k = r.bytes k) :
    MemEffect m { m with regions := fun j =>
      if j == i then some { r with bytes := data, inFlight := fl } else m.regions j } := by
  intro j
  by_cases eq : j = i
  · subst j; simp only [hr, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, _, rfl, fields⟩
  · simp only [beq_false_of_ne eq, Bool.false_eq_true, ↓reduceIte]
    exact RegionEffect.refl _

private theorem effect_mark {m n addr k} (h : stepConcrete.mark addr k m = some n) :
    MemEffect m n := by
  induction k with
  | zero => cases h
  | succ k ih =>
    unfold stepConcrete.mark at h
    split at h
    · rename_i r hr
      split at h
      · cases h; exact effect_update hr (fun _ _ _ _ => rfl)
      · exact ih h
    · exact ih h

private theorem effect_unmark {s m n addr k} (h : stepConcrete.unmark s addr k m = some n) :
    MemEffect m n := by
  induction k with
  | zero => cases h
  | succ k ih =>
    unfold stepConcrete.unmark at h
    split at h
    · rename_i r hr
      split at h
      · cases h; exact effect_update hr (fun _ _ _ _ => rfl)
      · exact ih h
    · exact ih h

private theorem masked_effect {maxRid wr lane reg k z m n s t}
    (h : maskedLanes maxRid wr lane reg k z m n s = some t) :
    t.entry = s.entry ∧ MemEffect s.mem t.mem := by
  induction n generalizing s with
  | zero => cases h; exact ⟨rfl, MemEffect.refl _⟩
  | succ j ih =>
    rw [maskedLanes] at h
    dsimp only at h
    split at h
    · split at h <;> (have e := ih h; exact e)
    · split at h
      · contradiction
      split at h
      · contradiction
      rename_i rid r hf
      split at h
      · rename_i hw
        rw [hw] at hf
        obtain ⟨entry,eff⟩ := ih h
        refine ⟨entry, MemEffect.trans ?_ eff⟩
        have fields := rawStore_preserves_fields (s.vregs reg >>> (8*(j*lane))) hf
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at fields
        exact effect_update (findValidRegion_spec hf).1 fields
      · have e := ih h; exact e

private def stepEffect (s : MachineState) (ins : Option Insn) : StepResult → Prop
  | .halted => ins = some .ret ∨ ∃ idx sc ba d ts io args, ins = some (.tailCallTable idx sc ba d ts io args)
  | .next t => t.entry = s.entry ∧ MemEffect s.mem t.mem
  | .trap | .fault => True

set_option maxHeartbeats 1200000 in
private theorem concrete_effect (prog s maxRid) :
    stepEffect s prog[s.pc]? (stepConcrete prog s maxRid) := by
  unfold stepConcrete
  cases hi : prog[s.pc]? with
  | none => trivial
  | some ins =>
    simp only
    split
    · trivial
    -- Most instructions preserve regions definitionally. The remaining
    -- cases are stores and the ownership operations.
    cases ins <;> dsimp only <;>
      repeat' first
        | exact True.intro
        | exact ⟨rfl, fun _ => RegionEffect.refl _⟩
        | exact Or.inl rfl
        | exact Or.inr ⟨_,_,_,_,_,_,_,rfl⟩
        | split
    all_goals
      first
      | rename_i hf
        exact ⟨rfl, effect_update (findValidRegion_spec hf).1 (rawStore_preserves_fields _ hf)⟩
      | rename_i hf; have e := masked_effect hf; exact e
      | exact ⟨rfl, effect_mark (by assumption)⟩
      | exact ⟨rfl, effect_unmark (by assumption)⟩

/-! ## Returning across a region map -/

/-- Copy the entire returned record, including bytes and ownership.
    The caller's own SP and all unpassed regions are left alone. -/
def mergeRegions (lookup : RegionId → Option RegionId) (caller callee : Mem) : Mem :=
  { caller with regions := fun j => match lookup j with
    | some i => callee.regions i
    | none => caller.regions j }

def writeBack (ρ : RegionMap) := mergeRegions ρ.inverse

theorem writeBack_unmapped {ρ : RegionMap} {j} (h : ρ.inverse j = none) (caller callee) :
    (writeBack ρ caller callee).regions j = caller.regions j := by
  simp [writeBack, mergeRegions, h]

theorem writeBack_mapped {ρ : RegionMap} {i j} (h : ρ.inverse j = some i) (caller callee) :
    (writeBack ρ caller callee).regions j = callee.regions i := by
  simp [writeBack, mergeRegions, h]

theorem writeBack_effect {ρ caller callee}
    (h : MemEffect (buildCalleeMem ρ caller) callee) :
    MemEffect caller (writeBack ρ caller callee) := by
  intro j
  cases hi : ρ.inverse j with
  | none => rw [writeBack_unmapped hi]; exact RegionEffect.refl _
  | some i =>
    rw [writeBack_mapped hi]
    cases hr : caller.regions j <;>
      simpa [buildCalleeMem, RegionMap.of_inverse hi, hr, RegionMap.borrow, hi] using h i

theorem writeBack_memWF {ρ caller callee maxRid globals}
    (hw : MemWF maxRid globals caller) (h : MemEffect (buildCalleeMem ρ caller) callee) :
    MemWF maxRid globals (writeBack ρ caller callee) :=
  (writeBack_effect h).wf hw

private theorem mapped_return_live {b c : ProcBundle} {a e pc io args post t j i}
    (he : c.cert.invs[0]? = some e) (ht : checkTarget b pc a io args c = true)
    (hp : b.cert.invs[pc+1]? = some post) (clean : returnsCleanly c t)
    (live : j ∈ post.liveRegs) (inv : (regionMap a e c).inverse j = some i) :
    ∃ r, t.mem.regions i = some r ∧ r.alive = true ∧ r.inFlight = false := by
  simp only [checkTarget, he, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨_, sep⟩, _⟩, _, out⟩, _⟩ := ht
  apply clean.2.2.1 e he i (separated_get sep (RegionMap.of_inverse inv)).1
  simp only [ioPost, hp, List.all_eq_true] at out
  simpa [inv] using out j live

/-- RSP is frame-relative in MachineState. Restore the caller's base;
    every other general register comes from the actual return. -/
def restore (s : MachineState) (lookup : RegionId → Option RegionId) (t : MachineState) : MachineState :=
  { s with
    pc := s.pc + 1, regs := t.regs.set .rsp (s.regs.get .rsp), flags := {},
    mem := mergeRegions lookup s.mem t.mem, kregs := t.kregs, vregs := t.vregs, vecCount := t.vecCount,
    callCount := t.callCount }

/-- Issue receipts in the caller namespace using the original argument registers. -/
def saveCaller (b : ProcBundle) (s : MachineState) : MachineState :=
  { s with ioCompleted := match b.prog[s.pc]? with
      | some (.callSafe _ io args _ _) => s.afterCall io args
      | _ => s.ioCompleted }

def resume (b : ProcBundle) (s : MachineState) (ρ : RegionMap) := restore (saveCaller b s) ρ.inverse

theorem resume_regs {s t : MachineState} {c} (clean : returnsCleanly c t)
    (entry : t.entry = s.regs) :
    t.regs.set .rsp (s.regs.get .rsp) =
      ⟨fun r => if (if c.exported then RetBound.none else c.result).clobbers r then t.regs.get r else s.regs.get r⟩ := by
  have saved := clean.2.1
  rw [entry] at saved
  unfold RegFile.set
  congr 1
  funext r
  have extra := clean.2.2.2.2.2
  rw [entry] at extra
  cases c.exported <;> simp only [Bool.false_eq_true, ↓reduceIte, RetBound.clobbers] <;>
    cases hr : c.result.cold <;> cases r <;>
    first | rfl | exact saved _ (by decide) | exact extra hr _ (by decide)

def AtInvariant (b : ProcBundle) (s : MachineState) : Prop :=
  s.pc < b.prog.size ∧ ∃ a env, b.cert.invs[s.pc]? = some a ∧
    Satisfies b.cert.maxRid b.cert.globals s a env

/-- Instantiate the local call rule with the actual result registers.
    Transport its postcondition to the merged memory using ownership
    guarantees from the callee's return and the link checks. -/
theorem writeBack_preserves {b c : ProcBundle} {s t : MachineState} {a e env name io args tailCall result}
    (cert : certifyProgram b.prog b.cert = true) (hp : s.pc < b.prog.size)
    (ha : b.cert.invs[s.pc]? = some a) (hs : Satisfies b.cert.maxRid b.cert.globals s a env)
    (ins : b.prog[s.pc]? = some (.callSafe name io args tailCall result))
    (he : c.cert.invs[0]? = some e) (ht : checkTarget b s.pc a io args c = true)
    (agrees : result = if c.exported then .none else c.result)
    (entry : t.entry = s.regs) (clean : returnsCleanly c t)
    (effect : MemEffect (buildCalleeMem (regionMap a e c) s.mem) t.mem) :
    AtInvariant b (resume b s (regionMap a e c) t) := by
  let model := { s with maskOracle := fun _ => t.kregs, callOracle := fun _ => t.regs.get }
  have hm : Satisfies b.cert.maxRid b.cert.globals model a env := { hs with }
  have ok : RetBound.accepts s.regs (t.regs.get .rax) result = true := by
    rw [agrees]
    split
    · rfl
    · rw [← entry]; exact clean.2.2.2.2.1
  have step := step_preserves_certified b.prog b.cert cert model hp env ⟨a, ha, hm⟩
  simp only [stepConcrete, model, ins, ok, Insn.stackSafe, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] at step
  cases hargs : args.all (CallArgCheck.holds s.mem b.cert.maxRid s.regs) <;>
    simp only [hargs, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at step
  obtain ⟨lt, post, env', hpost, sat⟩ := step
  have merged := writeBack_effect effect
  refine ⟨lt, post, env', hpost, ?_⟩
  simp only [resume, restore, saveCaller, ins]
  rw [resume_regs clean entry, ← agrees]
  refine { sat with
    pending := fun j hj => by
      obtain ⟨lt, old, hold, status⟩ := sat.pending j hj
      have oldEq : s.mem.regions j = some old := hold
      cases inv : (regionMap a e c).inverse j with
      | none => exact ⟨lt, old, (writeBack_unmapped inv _ _).trans oldEq, status⟩
      | some i =>
        have sep := ht
        simp only [checkTarget, he, Bool.and_eq_true] at sep
        have live := (separated_get sep.1.1.1.2 (RegionMap.of_inverse inv)).2.2
        obtain ⟨_, _, eq, _, nf, _⟩ := hs.liveRegs j live
        rw [oldEq] at eq; cases eq
        obtain ⟨_, _, new, _⟩ := merged.present oldEq
        exact ⟨lt, _, new, Or.inr (status.resolve_left (by simp [nf]))⟩
    memWf := merged.wf hs.memWf
    regCaps := fun r => merged.cap (sat.regCaps r)
    slots := fun p h => ⟨(sat.slots p h).1, merged.cap (sat.slots p h).2⟩
    liveRegs := ?_ }
  intro j hj
  obtain ⟨bound, old, hold, alive, nf, nw⟩ := sat.liveRegs j hj
  refine ⟨bound, ?_⟩
  cases inv : (regionMap a e c).inverse j with
  | none => exact ⟨old, (writeBack_unmapped inv _ _).trans hold, alive, nf, nw⟩
  | some i =>
    obtain ⟨r, hr, ha', nf'⟩ := mapped_return_live he ht hpost clean hj inv
    have new : (writeBack (regionMap a e c) s.mem t.mem).regions j = some r := by
      simp [writeBack, mergeRegions, inv, hr]
    obtain ⟨_, _, eq, _⟩ := merged.present hold
    refine ⟨r, new, ha', nf', ?_⟩
    rw [eq] at new
    cases new
    exact nw

/-! ## Whole-module execution -/

/-- A sequence of tail jumps shares one return address. Keep a snapshot
    of the outermost memory and a composed lookup into the active view. -/
structure TailView where
  saved : MachineState
  lookup : RegionId → Option RegionId

def finishTail (path : Option TailView) (t : MachineState) : MachineState :=
  match path with
  | none => t
  | some v => restore v.saved v.lookup t

def extendTail (path : Option TailView) (b : ProcBundle) (s : MachineState) (ρ : RegionMap) : Option TailView :=
  match path with
  | none => some ⟨saveCaller b s, ρ.inverse⟩
  | some v =>
    -- Commit writes made before the jump, including regions the next
    -- callee won't see. Forward only the remaining shared regions.
    some ⟨{ v.saved with mem := mergeRegions v.lookup v.saved.mem s.mem },
      fun j => (v.lookup j).bind ρ.inverse⟩

theorem finishTail_extend (path b s ρ t) :
    finishTail (extendTail path b s ρ) t = finishTail path (resume b s ρ t) := by
  cases path with
  | none => rfl
  | some v =>
    have mem : mergeRegions (fun j => (v.lookup j).bind ρ.inverse)
        (mergeRegions v.lookup v.saved.mem s.mem) t.mem =
        mergeRegions v.lookup v.saved.mem (writeBack ρ s.mem t.mem) := by
      unfold writeBack mergeRegions
      congr 1
      funext j
      cases h : v.lookup j with
      | none => simp [h]
      | some i => cases hi : ρ.inverse i <;> simp [h, hi]
    have regs : (t.regs.set .rsp (s.regs.get .rsp)).set .rsp (v.saved.regs.get .rsp) =
        t.regs.set .rsp (v.saved.regs.get .rsp) := by
      unfold RegFile.set
      congr 1
      funext r
      by_cases h : r = .rsp <;> simp [h]
    simp only [finishTail, extendTail, resume, restore, saveCaller, mem, regs, writeBack]

/-- The saved machine contains caller slots, stack bytes, entry registers,
    memory and SP. The return PC is the successor of the saved call PC. -/
structure CallFrame where
  caller : ProcBundle
  saved : MachineState
  regionMap : RegionMap
  path : Option TailView

def CallFrame.returnPc (f : CallFrame) := f.saved.pc + 1

structure ModuleState where
  cur : ProcBundle
  active : MachineState
  frames : List CallFrame := []
  path : Option TailView := none

inductive ModuleResult where
  | next (state : ModuleState)
  | halted (returned : MachineState)
  | trap
  | fault

def enterModule (q : ModuleState) (c : ProcBundle) (ρ : RegionMap) (tailCall : Bool)
    (bytes : Int → UInt8) : ModuleState :=
  let s := q.active
  let init := invoke s (buildCalleeMem ρ s.mem) bytes
  if tailCall then ⟨c, init, q.frames, extendTail q.path q.cur s ρ⟩
  else ⟨c, init, ⟨q.cur, s, ρ, q.path⟩ :: q.frames, none⟩

def returnModule (frames : List CallFrame) (t : MachineState) : ModuleResult :=
  match frames with
  | [] => .halted t
  | f :: rest => .next ⟨f.caller, resume f.caller f.saved f.regionMap t, rest, f.path⟩

/-- Only opaque imports use the local call oracle. A local halt is a
    checked RET, which either pops a frame or returns to the host. -/
def localStep (q : ModuleState) : ModuleResult :=
  match stepConcrete q.cur.prog q.active q.cur.cert.maxRid with
  | .next t => .next { q with active := t }
  | .halted => returnModule q.frames (finishTail q.path q.active)
  | .fault => .fault
  | .trap => .trap

def dispatchState (s : MachineState) (scratch base : Reg) : MachineState :=
  let clobber := s.callOracle s.callCount
  { s with
    regs := (s.regs.set scratch (clobber scratch)).set base (clobber base),
    flags := {},
    callCount := s.callCount + 1 }

theorem dispatchState_satisfies {maxRid globals s a env} (scratch base : Reg)
    (hwf : a.wf = true) (hs : Satisfies maxRid globals s a env) :
    ∃ env', Satisfies maxRid globals (dispatchState s scratch base) (a.writeScalars scratch base) env' := by
  obtain ⟨env', hs'⟩ := writeScalars_sound scratch base s.pc
    (s.callOracle s.callCount scratch) (s.callOracle s.callCount base) {} hwf hs
  exact ⟨env', { hs' with }⟩

theorem tailReturn_clean {b c : ProcBundle} {s t : MachineState} {e0 a env idx scratch base defName targets io args ce}
    (cert : certifyProgram b.prog b.cert = true) (hp : s.pc < b.prog.size)
    (h0 : b.cert.invs[0]? = some e0) (ha : b.cert.invs[s.pc]? = some a)
    (hs : Satisfies b.cert.maxRid b.cert.globals s a env)
    (ins : b.prog[s.pc]? = some (.tailCallTable idx scratch base defName targets io args))
    (hce : c.cert.invs[0]? = some ce)
    (hsp0 : a.spDelta = 0) (hsc : scratch.isCallerSaved = true) (hba : base.isCallerSaved = true)
    (hlive : ∀ id ∈ e0.liveRegs, b.retained.contains id = true ∨ a.liveRegs.contains id = true)
    (hglob : ∀ g ∈ b.cert.globals, b.retained.contains g.rid = true ∨ a.liveRegs.contains g.rid = true)
    (ht : checkTailTarget b e0 (a.writeScalars scratch base) io args c = true)
    (entry : t.entry = (dispatchState s scratch base).regs)
    (clean : returnsCleanly c t) :
    returnsCleanly b (resume b (dispatchState s scratch base) (regionMap (a.writeScalars scratch base) ce c) t) := by
  let a' := a.writeScalars scratch base
  let s' := dispatchState s scratch base
  let ρ := regionMap a' ce c
  have hchk := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).2 s.pc (List.mem_range.mpr hp)
  rw [ins, ha] at hchk
  have hci := (Bool.and_eq_true_iff.mp hchk).2
  simp only [checkInsn, ha, Insn.validWidths, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hci
  split at hci
  · contradiction
  split at hci
  · contradiction
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hci
  have hsaved_a : ∀ r ∈ Reg.saved, a.regVals r = r.toNat := hci.1.2
  have hsaved_s : ∀ r ∈ Reg.saved, s.regs.get r = s.entry.get r := fun r hr => by
    rw [hs.regVals r, hsaved_a r hr, hs.saved r (Reg.mem_all r)]
  have hnot_saved (r : Reg) (hr : r ∈ Reg.saved) : r ≠ scratch ∧ r ≠ base := by
    simp only [Reg.saved, List.mem_cons, List.not_mem_nil, or_false] at hr
    constructor <;> (intro h; subst h; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction)
  have hsaved_s' : ∀ r ∈ Reg.saved, s'.regs.get r = s.entry.get r := fun r hr => by
    have ⟨hn1, hn2⟩ := hnot_saved r hr
    simp only [s', dispatchState, RegFile.set, hn1, hn2, ↓reduceIte]
    exact hsaved_s r hr
  simp only [checkTailTarget, hce, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, sep⟩, _⟩, _⟩, hlive_c⟩, hglob_c⟩, hret_c⟩, _⟩ := ht
  refine ⟨by simp [resume, restore, saveCaller, mergeRegions, dispatchState, hs.spDelta, hsp0], ?_, ?_, ?_, ?_⟩
  · intro r hr
    have hrsp : r ≠ .rsp := by intro h; subst h; simp [Reg.saved] at hr
    simp only [resume, restore, saveCaller, RegFile.set, hrsp, ↓reduceIte]
    rw [clean.2.1 r hr, entry]
    exact hsaved_s' r hr
  · intro e he id hid hfree
    rw [h0] at he; cases he
    have hid_live : id ∈ a.liveRegs := by
      rcases hlive id hid with hr | hl
      · exact absurd (List.contains_iff_mem.mp hr) hfree
      · exact List.contains_iff_mem.mp hl
    cases hinv : (regionMap (a.writeScalars scratch base) ce c).inverse id with
    | none =>
      obtain ⟨_, reg, hr, hal, hnf, _⟩ := hs.liveRegs id hid_live
      exact ⟨reg, by simp [resume, restore, saveCaller, mergeRegions, hinv, dispatchState, hr], hal, hnf⟩
    | some i =>
      have hi_live : i ∈ ce.liveRegs := (separated_get sep (RegionMap.of_inverse hinv)).1
      have hi_free : i ∉ c.retained := by
        have h := (hlive_c id hid).resolve_left hfree
        simpa [hinv] using h
      obtain ⟨reg, hr, hal, hnf⟩ := clean.2.2.1 ce hce i hi_live hi_free
      exact ⟨reg, by simp [resume, restore, saveCaller, mergeRegions, hinv, hr], hal, hnf⟩
  · intro g hg hfree
    have hg_live : g.rid ∈ a.liveRegs := by
      rcases hglob g hg with hr | hl
      · exact absurd (List.contains_iff_mem.mp hr) hfree
      · exact List.contains_iff_mem.mp hl
    cases hinv : (regionMap (a.writeScalars scratch base) ce c).inverse g.rid with
    | none =>
      obtain ⟨_, reg, hr, hal, hnf, _⟩ := hs.liveRegs g.rid hg_live
      exact ⟨reg, by simp [resume, restore, saveCaller, mergeRegions, hinv, dispatchState, hr], hal, hnf⟩
    | some i =>
      have hi_live : i ∈ ce.liveRegs := (separated_get sep (RegionMap.of_inverse hinv)).1
      have hi_free : i ∉ c.retained := by
        have h := (hglob_c g hg).resolve_left hfree
        simpa [hinv] using h
      obtain ⟨reg, hr, hal, hnf⟩ := clean.2.2.1 ce hce i hi_live hi_free
      exact ⟨reg, by simp [resume, restore, saveCaller, mergeRegions, hinv, hr], hal, hnf⟩
  · constructor
    case right =>
      intro cold
      simp [checkTailReturn,cold] at hret_c
    simp only [resume, restore, saveCaller, RegFile.set, show (Reg.rax ≠ Reg.rsp) by decide, ↓reduceIte]
    unfold checkTailReturn at hret_c
    replace hret_c := (Bool.and_eq_true _ _ |>.mp hret_c).2
    unfold RetBound.accepts
    cases hres : b.result.fact with
    | none => rfl
    | atMost k =>
      simp only [hres, Bool.and_eq_true] at hret_c
      cases hcres : c.result.fact with
      | none | below _ => simp [hcres] at hret_c
      | atMost k' =>
        simp only [hcres, decide_eq_true_eq] at hret_c
        have hct := clean.2.2.2.2.1
        simp only [hcres, RetBound.accepts, decide_eq_true_eq] at hct
        simp only [decide_eq_true_eq]
        exact BitVec.le_trans hct hret_c.2
    | below r =>
      simp only [hres, Bool.and_eq_true] at hret_c
      cases hcres : c.result.fact with
      | none | atMost _ => simp [hcres] at hret_c
      | below r' =>
        simp only [hcres, Bool.and_eq_true, beq_iff_eq] at hret_c
        obtain ⟨_, hr', hreg⟩ := hret_c
        subst hr'
        have hct := clean.2.2.2.2.1
        simp only [RetBound.accepts, hcres, entry, decide_eq_true_eq] at hct ⊢
        have hwf : a.wf = true := by
          cases h1 : a.wf
          · simp [checkInsn, ha, h1] at hchk
          · rfl
        obtain ⟨env', hs'⟩ := dispatchState_satisfies scratch base hwf hs
        have heq : s'.regs.get r' = s.entry.get r' := by
          rw [hs'.regVals r', hreg, hs'.saved r' (Reg.mem_all r')]
          rfl
        rwa [heq] at hct

def stepModule (m : ProgramModule) (q : ModuleState)
    (bytes : Int → UInt8 := fun _ => 0) : ModuleResult :=
  match q.cur.prog[q.active.pc]? with
  | some (.callSafe name _ _ tailCall _) =>
    match m.procs.find? (·.name == name) with
    | none => localStep q
    | some c =>
      match q.cur.cert.invs[q.active.pc]?, c.cert.invs[0]? with
      | some a, some e => .next (enterModule q c (regionMap a e c) tailCall bytes)
      | _, _ => .fault
  | some (.tailCallTable idx scratch base defName targets _ _) =>
    let name := targets[(q.active.regs.get idx).toNat]?.getD defName
    match m.procs.find? (·.name == name) with
    | none => .fault
    | some c =>
      match q.cur.cert.invs[q.active.pc]?, c.cert.invs[0]? with
      | some a, some e =>
        let a' := a.writeScalars scratch base
        let s' := dispatchState q.active scratch base
        .next (enterModule { q with active := s' } c (regionMap a' e c) true bytes)
      | _, _ => .fault
  | _ => localStep q

def frameDepth : List CallFrame → Nat
  | [] => 0
  | f :: fs => frameDepth fs + callDepth f.saved.mem.spDelta false

/-- Includes the transient return address at a call instruction, even
    for an opaque import. Tail jumps do not allocate an address. -/
def ModuleState.stackDepth (q : ModuleState) : Nat :=
  frameDepth q.frames + match q.cur.prog[q.active.pc]? with
  | some (.callSafe _ _ _ tailCall _) => callDepth q.active.mem.spDelta tailCall
  | some (.tailCallTable ..) => callDepth q.active.mem.spDelta true
  | _ => (-q.active.mem.spDelta).toNat

/-- A clean halt belongs to the original entry, including after a tail
    chain. The host receives the final memory in its original namespace. -/
def CleanHalt (root : ProcBundle) (initial t : MachineState) : Prop :=
  t.entry = initial.entry ∧ MemEffect initial.mem t.mem ∧ returnsCleanly root t

private structure Ready (m : ProgramModule) (q : ModuleState) (k : MachineState → Prop) : Prop where
  member : q.cur ∈ m.procs
  inv : AtInvariant q.cur q.active
  budget : frameDepth q.frames + q.cur.totalStackBound ≤ m.stackBound
  cont : ∀ t, t.entry = q.active.entry → MemEffect q.active.mem t.mem →
    returnsCleanly q.cur t → k (finishTail q.path t)

/-- Interpret each suspended call by what it must establish when a
    concrete return reaches it. Only the proof recurses over frames. -/
private def Pending (m : ProgramModule) (root : ProcBundle) (initial : MachineState) :
    List CallFrame → MachineState → Prop
  | [], t => CleanHalt root initial t
  | f :: fs, t =>
    Ready m ⟨f.caller, resume f.caller f.saved f.regionMap t, fs, f.path⟩ (Pending m root initial fs)

private def StackInvariant (m : ProgramModule) (root : ProcBundle) (initial : MachineState)
    (q : ModuleState) : Prop :=
  Ready m q (Pending m root initial q.frames)

private def ResultInvariant (m : ProgramModule) (root : ProcBundle) (initial : MachineState) :
    ModuleResult → Prop
  | .next q => StackInvariant m root initial q
  | .halted t => CleanHalt root initial t
  | .trap => True
  | .fault => False

private theorem Ready.advance {m q k t} (h : Ready m q k) (inv : AtInvariant q.cur t)
    (entry : t.entry = q.active.entry) (effect : MemEffect q.active.mem t.mem) :
    Ready m { q with active := t } k :=
  ⟨h.member, inv, h.budget, fun u eq eff => h.cont u (eq.trans entry) (effect.trans eff)⟩

private theorem checkedProc {m b} (cert : certifyModule m = true) (hb : b ∈ m.procs) :
    (certifyProgram b.prog b.cert = true ∧ checkEntry b = true) ∧
    ∀ pc, pc < b.prog.size → checkLink m b pc = true := by
  simp only [certifyModule, Bool.and_eq_true, List.all_eq_true, List.mem_range] at cert
  exact cert.2 b hb

private theorem ready_return {m q k} (cert : certifyModule m = true) (h : Ready m q k)
    (ret : q.cur.prog[q.active.pc]? = some .ret) : k (finishTail q.path q.active) := by
  obtain ⟨hp, _, _, ha, hs⟩ := h.inv
  have checks := checkedProc cert h.member
  exact h.cont _ rfl (MemEffect.refl _)
    (return_sound hp ha hs checks.1.1 (checks.2 _ hp) ret)

private theorem local_preserves {m root initial q} (cert : certifyModule m = true)
    (h : StackInvariant m root initial q)
    (ntt : ∀ idx sc ba d ts io args, q.cur.prog[q.active.pc]? ≠ some (.tailCallTable idx sc ba d ts io args)) :
    ResultInvariant m root initial (localStep q) := by
  obtain ⟨hp, a, env, ha, hs⟩ := h.inv
  have step := step_preserves_certified q.cur.prog q.cur.cert (checkedProc cert h.member).1.1
    q.active hp env ⟨a, ha, hs⟩
  have eff := concrete_effect q.cur.prog q.active q.cur.cert.maxRid
  unfold localStep
  cases hx : stepConcrete q.cur.prog q.active q.cur.cert.maxRid <;> rw [hx] at step eff
  case fault => exact step
  case trap => trivial
  case next => exact h.advance step eff.1 eff.2
  case halted =>
    rcases eff with hret | ⟨idx, sc, ba, d, ts, io, args, htt⟩
    · have done := ready_return cert h hret
      cases hf : q.frames <;> rw [hf] at done <;> exact done
    · exact absurd htt (ntt idx sc ba d ts io args)

private theorem depth_bound {m root initial q} (cert : certifyModule m = true)
    (h : StackInvariant m root initial q) : q.stackDepth ≤ m.stackBound := by
  apply Nat.le_trans _ h.budget
  apply Nat.add_le_add_left
  apply (certifyModule_stack cert _ h.member h.inv.1 h.inv.2).1
  split
  · exact .call (by assumption)
  · exact .tailTable (by assumption)
  · exact .here

/-- Keep the actual saved counter in the non-tail continuation. The
    callee must return it intact even when it uses RBP internally. -/
private def afterInternal (m : ProgramModule) (q : ModuleState) (k : MachineState → Prop)
    (ρ : RegionMap) (tailCall : Bool) : MachineState → Prop :=
  if tailCall then k else fun t =>
    let u := resume q.cur q.active ρ t
    Ready m { q with active := u } k ∧ u.regs.get .rbp = q.active.regs.get .rbp

private theorem enter_ready {m q k c a env name io args tailCall result}
    (cert : certifyModule m = true) (h : Ready m q k)
    (ha : q.cur.cert.invs[q.active.pc]? = some a)
    (hs : Satisfies q.cur.cert.maxRid q.cur.cert.globals q.active a env)
    (ins : q.cur.prog[q.active.pc]? = some (.callSafe name io args tailCall result))
    (find : m.procs.find? (·.name == name) = some c) (bytes) :
    ∃ e, c.cert.invs[0]? = some e ∧
      Ready m (enterModule q c (regionMap a e c) tailCall bytes)
        (afterInternal m q k (regionMap a e c) tailCall) := by
  have hp := h.inv.1
  have checks := checkedProc cert h.member
  have link := checks.2 _ hp
  cases h0 : q.cur.cert.invs[0]? with
  | none => simp [checkLink, h0] at link
  | some _ =>
    simp only [checkLink, ins, ha, h0, linked, find, Bool.and_eq_true] at link
    have agrees := of_decide_eq_true link.2
    simp only [ProgramModule.resultOf, find] at agrees
    have link := link.1
    have target := link.2
    have hc := List.mem_of_find?_eq_some find
    have ⟨pos, shape⟩ := (checkedProc cert hc).1
    cases he : c.cert.invs[0]? with
    | none => simp [checkTarget, he] at target
    | some e =>
      refine ⟨e, rfl, ?_⟩
      have view := buildCalleeMem_frameView hs he target
      have ht := target
      simp only [checkTarget, he, Bool.and_eq_true] at ht
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, req⟩, sep⟩, avail⟩, _⟩, _⟩ := ht
      simp only [checkEntry, he, Bool.and_eq_true] at shape
      simp only [certifyProgram, Bool.and_eq_true, decide_eq_true_eq] at pos
      let ρ := regionMap a e c
      have init : AtInvariant c (invoke q.active (buildCalleeMem ρ q.active.mem) bytes) :=
        ⟨pos.1.1, e, _, he, transferEntry (s := q.active) shape.1 (checkRequires_sound hs sep req)
          (globalsAvailable_sound (b := q.cur) hs avail) view⟩
      have resumeOK (t : MachineState) (entry : t.entry = q.active.regs)
          (eff : MemEffect (buildCalleeMem ρ q.active.mem) t.mem) (clean : returnsCleanly c t) :=
        h.advance (writeBack_preserves checks.1.1 hp ha hs ins he target agrees entry clean eff)
          rfl (writeBack_effect eff)
      have cost := (stackChecks cert h.member).2 _ hp
      simp only [checkStackAt, ins, ha, find, Bool.and_eq_true, decide_eq_true_eq] at cost
      have bound := Nat.le_trans (Nat.add_le_add_left cost.2.2 _) h.budget
      rw [← hs.spDelta, ← Nat.add_assoc] at bound
      cases tailCall with
      | false =>
        refine ⟨hc, init, bound, ?_⟩
        intro t entry eff clean
        refine ⟨resumeOK t entry eff clean, ?_⟩
        change (t.regs.set .rsp (q.active.regs.get .rsp)).get .rbp = _
        rw [resume_regs clean entry]
        rfl
      | true =>
        simp only [validCallFrame, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at link
        have ret := link.1.1.2
        refine ⟨hc, init, Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) bound, ?_⟩
        intro t entry eff clean
        change k (finishTail (extendTail q.path q.cur q.active ρ) t)
        rw [finishTail_extend]
        exact ready_return cert (resumeOK t entry eff clean) ret

private theorem enterTail_ready {m q k a env idx scratch base defName targets io args}
    (cert : certifyModule m = true) (h : Ready m q k)
    (ha : q.cur.cert.invs[q.active.pc]? = some a)
    (hs : Satisfies q.cur.cert.maxRid q.cur.cert.globals q.active a env)
    (ins : q.cur.prog[q.active.pc]? = some (.tailCallTable idx scratch base defName targets io args))
    (bytes) :
    let name := targets[(q.active.regs.get idx).toNat]?.getD defName
    ∃ c e, m.procs.find? (·.name == name) = some c ∧ c.cert.invs[0]? = some e ∧
      Ready m (enterModule { q with active := dispatchState q.active scratch base } c
        (regionMap (a.writeScalars scratch base) e c) true bytes) k := by
  intro name
  have hp := h.inv.1
  have checks := checkedProc cert h.member
  have link := checks.2 _ hp
  have hmem : name ∈ defName :: targets.toList := by
    simp only [name]
    cases hg : targets[(q.active.regs.get idx).toNat]? with
    | none => simp
    | some t =>
      simp only [Option.getD_some, List.mem_cons]
      exact Or.inr (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))
  cases h0 : q.cur.cert.invs[0]? with
  | none => simp [checkLink, h0] at link
  | some e0 =>
    simp only [checkLink, ins, ha, h0, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      Bool.or_eq_true] at link
    obtain ⟨⟨⟨⟨⟨⟨hsp0, hsc⟩, hba⟩, _⟩, hlive⟩, hglob⟩, hall⟩ := link
    have hname := hall name hmem
    cases find : m.procs.find? (·.name == name) with
    | none => simp [find] at hname
    | some c =>
      simp only [find] at hname
      have hc := List.mem_of_find?_eq_some find
      have ⟨pos, shape⟩ := (checkedProc cert hc).1
      cases he : c.cert.invs[0]? with
      | none => simp [checkTailTarget, he] at hname
      | some e =>
        refine ⟨c, e, rfl, he, ?_⟩
        have hwf : a.wf = true := by
          have hck := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checks.1.1).2 q.active.pc (List.mem_range.mpr hp)
          rw [ins, ha] at hck
          have hci := (Bool.and_eq_true_iff.mp hck).2
          cases h1 : a.wf
          · simp [checkInsn, ha, h1] at hci
          · rfl
        obtain ⟨env', hs'⟩ := dispatchState_satisfies scratch base hwf hs
        have ht := hname
        simp only [checkTailTarget, he, Bool.and_eq_true] at ht
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, req⟩, sep⟩, avail⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := ht
        have view := buildCalleeMem_frameView_of_sep (b := q.cur) (c := c) hs' sep avail
        simp only [checkEntry, he, Bool.and_eq_true] at shape
        simp only [certifyProgram, Bool.and_eq_true, decide_eq_true_eq] at pos
        let a' := a.writeScalars scratch base
        let s' := dispatchState q.active scratch base
        let ρ := regionMap a' e c
        have init : AtInvariant c (invoke s' (buildCalleeMem ρ s'.mem) bytes) :=
          ⟨pos.1.1, e, _, he, transferEntry (s := s') shape.1 (checkRequires_sound hs' sep req)
            (globalsAvailable_sound (b := q.cur) hs' avail) view⟩
        have cost := (stackChecks cert h.member).2 _ hp
        simp only [checkStackAt, ins, ha, Bool.and_eq_true, List.all_eq_true] at cost
        have hcb := cost.2.2 name hmem
        simp only [find, decide_eq_true_eq] at hcb
        have bound := Nat.le_trans (Nat.add_le_add_left hcb _) h.budget
        refine ⟨hc, init, bound, ?_⟩
        intro t entry eff clean
        change k (finishTail (extendTail q.path q.cur s' ρ) t)
        rw [finishTail_extend]
        have hclean := tailReturn_clean checks.1.1 hp h0 ha hs ins he hsp0 hsc hba hlive hglob hname entry clean
        exact h.cont _ rfl (writeBack_effect eff) hclean

private theorem stepModule_preserves {m root initial q} (cert : certifyModule m = true)
    (h : StackInvariant m root initial q) (bytes) :
    ResultInvariant m root initial (stepModule m q bytes) := by
  unfold stepModule
  split
  · rename_i name io args tailCall result ins
    split
    · exact local_preserves cert h (by intro _ _ _ _ _ _ _ eq; rw [ins] at eq; cases eq)
    · rename_i c find
      obtain ⟨_, a, _, ha, hs⟩ := h.inv
      obtain ⟨e, he, ready⟩ := enter_ready cert h ha hs ins find bytes
      rw [ha, he]
      cases tailCall with
      | true => exact ready
      | false =>
        exact ⟨ready.member, ready.inv, ready.budget, fun t eq eff clean =>
          (ready.cont t eq eff clean).1⟩
  · rename_i idx scratch base defName targets io args ins
    obtain ⟨_, a, _, ha, hs⟩ := h.inv
    obtain ⟨c, e, find, he, ready⟩ := enterTail_ready cert h ha hs ins bytes
    simp only [find, ha, he]
    exact ready
  · rename_i h1 h2
    exact local_preserves cert h (fun idx sc ba d ts io args eq => h2 idx sc ba d ts io args eq)

/-- Every finite prefix, for arbitrary fresh stack bytes at every call.
    The depth bound also holds at the endpoint of the prefix. -/
def callStackSafe (m : ProgramModule) (root : ProcBundle) (initial : MachineState) :
    Nat → ModuleState → Prop
  | 0, q => q.stackDepth ≤ m.stackBound
  | n+1, q => q.stackDepth ≤ m.stackBound ∧ ∀ bytes,
    match stepModule m q bytes with
    | .next q' => callStackSafe m root initial n q'
    | .halted t => CleanHalt root initial t
    | .trap => True
    | .fault => False

private theorem stackInvariant_safe {m root initial} (cert : certifyModule m = true) (n) :
    ∀ q, StackInvariant m root initial q → callStackSafe m root initial n q := by
  induction n with
  | zero => exact fun _ h => depth_bound cert h
  | succ n ih =>
    intro q h
    refine ⟨depth_bound cert h, fun bytes => ?_⟩
    have step := stepModule_preserves cert h bytes
    cases hx : stepModule m q bytes <;> rw [hx] at step
    case next q' => exact ih q' step
    all_goals exact step

/-- No oracle for internal return values or assumption of a callee
    memory view. All suspended and active frames share the module budget. -/
theorem certifyModule_callStack_sound {m : ProgramModule} {b : ProcBundle} {s : MachineState}
    {e env} (cert : certifyModule m = true) (hb : b ∈ m.procs) (pc : s.pc = 0)
    (he : b.cert.invs[0]? = some e) (hs : Satisfies b.cert.maxRid b.cert.globals s e env) :
    ∀ n, callStackSafe m b s n { cur := b, active := s } := by
  have pos := (checkedProc cert hb).1.1
  simp only [certifyProgram, Bool.and_eq_true, decide_eq_true_eq] at pos
  have inv : AtInvariant b s :=
    ⟨by rw [pc]; exact pos.1.1, e, env, by rw [pc, he], hs⟩
  intro n
  apply stackInvariant_safe cert
  exact ⟨hb, inv,
    by simpa [frameDepth] using (stackChecks cert hb).1.2,
    fun _ eq eff clean => ⟨eq, eff, clean⟩⟩

/-! ## Whole-module fuel

The table is an untrusted bottom-up computation. Its keys propose a
closed set of acyclic procedures. Recheck every body and every call edge,
including the cost inequality, independently of sorting and lookup. -/

private def stepScale (costs : Std.HashMap String Nat) (b : ProcBundle) : Nat :=
  b.prog.foldl (fun k i => match i with
    | .callSafe name .. => max k (costs.getD name 0)
    | _ => k) 0 + 1

private def procSteps (costs : Std.HashMap String Nat) (b : ProcBundle) : Nat :=
  max 1 b.prog.size * stepScale costs b

private def helperCosts (m : ProgramModule) : Std.HashMap String Nat :=
  (m.procs.mergeSort (fun a b => a.rank ≤ b.rank)).foldl (fun costs b =>
    if b.prog.all (fun i => match i with
      | .callSafe name .. => costs.contains name
      | _ => true) && checkAcyclicProgram b.prog then
      costs.insert b.name (procSteps costs b)
    else costs) {}

/-- Closure of `root` under `tailCallTable` edges (untrusted proposal; every
    member is independently rechecked by `checkFuelModule`). -/
def tailReach (m : ProgramModule) (root : String) : List String := Id.run do
  let mut seen : List String := [root]
  for _ in [:m.procs.length] do
    let mut grew := false
    for p in m.procs do
      if seen.contains p.name then
        for i in p.prog do
          if let .tailCallTable _ _ _ d ts _ _ := i then
            for name in d :: ts.toList do
              if !seen.contains name then
                seen := name :: seen
                grew := true
    if !grew then break
  return seen

private def tailStepBound (costs : Std.HashMap String Nat) (m : ProgramModule)
    (ts : List String) : Nat :=
  ts.foldl (fun k name => match m.procs.find? (·.name == name) with
    | some c => max k (procSteps costs c)
    | none => k) 1

/-- One pass of the bounded body (or the largest body in its cyclic
    `tailCallTable` dispatch group). Each local step pays for one instruction
    plus the largest helper it could invoke. Leaves retain their exact size. -/
def moduleStepBound (m : ProgramModule) (b : ProcBundle) : Nat :=
  max (procSteps (helperCosts m) b) (tailStepBound (helperCosts m) m (tailReach m b.name))

theorem moduleStepBound_pos (m b) : 0 < moduleStepBound m b :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)) (Nat.succ_pos _))
    (Nat.le_max_left ..)

private def checkFuelProc (m : ProgramModule) (costs : Std.HashMap String Nat)
    (mode : Option Reg) (b : ProcBundle) (tailSet : List String := []) : Bool :=
  let scale := stepScale costs b
  checkFuelBody mode b.prog b.cert.invs && b.prog.all fun i =>
    match i with
    | .callSafe name io _ _ _ =>
      match m.procs.find? (·.name == name) with
      | none => false
      | some c => !io && costs.contains c.name && decide (c.rank < b.rank ∧ costs.getD c.name 0 < scale)
    | .tailCallTable _ scratch base d ts io _ =>
      match mode with
      | none => false
      | some r =>
        !io && scratch != r && base != r &&
        (d :: ts.toList).all fun name =>
          match m.procs.find? (·.name == name) with
          | none => false
          | some c => tailSet.contains c.name
    | _ => true

def checkFuelModule (m : ProgramModule) (b : ProcBundle) (r : Reg) : Bool :=
  let costs := helperCosts m
  let ts := tailReach m b.name
  let bound := moduleStepBound m b
  ts.contains b.name &&
  checkFuelProc m costs (some r) b ts &&
    (m.procs.all fun c => !ts.contains c.name ||
      (checkFuelProc m costs (some r) c ts && decide (procSteps costs c ≤ bound))) &&
    m.procs.all fun c => !costs.contains c.name ||
      (checkFuelProc m costs none c && decide (procSteps costs c ≤ costs.getD c.name 0))

-- Validate each cached cost once so repeated calls do not rescan the body.
private def CheckedHelpers (m : ProgramModule) (costs : Std.HashMap String Nat) : Prop :=
  ∀ c ∈ m.procs, costs.contains c.name = true →
    checkFuelProc m costs none c = true ∧ procSteps costs c ≤ costs.getD c.name 0

private def CheckedTailGroup (m : ProgramModule) (costs : Std.HashMap String Nat)
    (r : Reg) (ts : List String) (M : Nat) : Prop :=
  ∀ c ∈ m.procs, ts.contains c.name = true →
    checkFuelProc m costs (some r) c ts = true ∧ procSteps costs c ≤ M

private theorem fuelChecks {m b r} (ok : checkFuelModule m b r = true) :
    checkFuelProc m (helperCosts m) (some r) b (tailReach m b.name) = true ∧
    CheckedTailGroup m (helperCosts m) r (tailReach m b.name) (moduleStepBound m b) ∧
    CheckedHelpers m (helperCosts m) := by
  simp only [checkFuelModule, Bool.and_eq_true, List.all_eq_true] at ok
  refine ⟨ok.1.1.2, ?_, ?_⟩
  · intro c hc mem
    have h := ok.1.2 c hc
    rw [mem] at h
    simpa using h
  · intro c hc mem
    have h := ok.2 c hc
    rw [mem] at h
    simpa using h

/-- Count the final RET too. Neither a trap nor a fault has a constructor.
    An internal RET produces a next state, never an early halt. -/
inductive ModuleReturnsWithin (m : ProgramModule) (bytes : Int → UInt8) : Nat → ModuleState → Prop
  | halt {q t n} : stepModule m q bytes = .halted t → ModuleReturnsWithin m bytes (n+1) q
  | next {q u n} : stepModule m q bytes = .next u → ModuleReturnsWithin m bytes n u →
      ModuleReturnsWithin m bytes (n+1) q

private theorem ModuleReturnsWithin.mono {m bytes q n k} (h : ModuleReturnsWithin m bytes n q)
    (le : n ≤ k) : ModuleReturnsWithin m bytes k q := by
  induction h generalizing k with
  | halt hx => cases k with
    | zero => omega
    | succ => exact .halt hx
  | next hx _ ih => cases k with
    | zero => omega
    | succ => exact .next hx (ih (by omega))

private def returnsTo (m : ProgramModule) (bytes : Int → UInt8) (frames : List CallFrame)
    (reserve : Nat) (t : MachineState) : Prop :=
  match returnModule frames t with
  | .halted _ => True
  | .next q => ModuleReturnsWithin m bytes reserve q
  | _ => False

private theorem checked_helper {m : ProgramModule} {costs : Std.HashMap String Nat}
    {mode ts} {b : ProcBundle} {pc : Nat} {name io args tailCall result}
    (closed : CheckedHelpers m costs)
    (ok : checkFuelProc m costs mode b ts = true)
    (hi : b.prog[pc]? = some (.callSafe name io args tailCall result)) :
    ∃ c, m.procs.find? (·.name == name) = some c ∧ checkFuelProc m costs none c = true ∧
      procSteps costs c < stepScale costs b := by
  have checked := Array.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨hp, eq⟩ := Array.getElem?_eq_some_iff.mp hi
  have h := checked pc hp
  rw [eq] at h
  cases find : m.procs.find? (·.name == name) with
  | none => simp [find] at h
  | some c =>
    simp only [find, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨valid, size⟩ := closed c (List.mem_of_find?_eq_some find) h.1.2
    exact ⟨c, rfl, valid, Nat.lt_of_le_of_lt size h.2.2⟩

/-- A checked graph is closed under every call, even one in an
    unreachable block. Expose this without depending on the cost table. -/
theorem checkFuelModule_closed {m b r} (ok : checkFuelModule m b r = true) :
    ∃ valid : Option Reg → ProcBundle → Prop, valid (some r) b ∧
      ∀ mode p, valid mode p → checkFuelBody mode p.prog p.cert.invs = true ∧
        ∀ (pc : Nat) name io args tailCall result,
          p.prog[pc]? = some (.callSafe name io args tailCall result) →
          ∃ c, m.procs.find? (·.name == name) = some c ∧ valid none c := by
  obtain ⟨root, _, closed⟩ := fuelChecks ok
  refine ⟨fun mode p => checkFuelProc m (helperCosts m) mode p (if mode.isSome then tailReach m b.name else []) = true,
    root, ?_⟩
  intro mode p valid
  refine ⟨(Bool.and_eq_true_iff.mp valid).1, ?_⟩
  intro pc name io args tailCall result hi
  obtain ⟨c, find, callee, _⟩ := checked_helper closed valid hi
  exact ⟨c, find, callee⟩

/-- The reserve belongs to the suspended continuation. On a call, give
    one scale unit (less the CALL itself) to the callee and keep the rest
    for the caller. Cyclic `tailCallTable` transitions decrement the shared
    fuel credit by 1 and pay `M` for the callee's entire pass. -/
private theorem fuel_runs {m : ProgramModule} {costs : Std.HashMap String Nat}
    {r0 : Reg} {ts : List String} {M : Nat}
    (cert : certifyModule m = true)
    (tailOk : CheckedTailGroup m costs r0 ts M)
    (closed : CheckedHelpers m costs)
    (bytes : Int → UInt8) (n : Nat) (q : ModuleState) (mode : Option Reg) (reserve : Nat)
    (hmode : mode = none ∨ mode = some r0)
    (hbound : mode = some r0 → procSteps costs q.cur ≤ M)
    (ready : Ready m q (returnsTo m bytes q.frames reserve))
    (ok : checkFuelProc m costs mode q.cur (if mode.isSome then ts else []) = true)
    (budget : scaledFuelSteps M (stepScale costs q.cur) mode q.cur.prog q.active + reserve ≤ n) :
    ModuleReturnsWithin m bytes n q := by
  induction n using Nat.strongRecOn generalizing q mode reserve with
  | ind n ih =>
    obtain ⟨hp, a, env, ha, hs⟩ := ready.inv
    have hi := Array.getElem?_eq_getElem hp
    have body := (Bool.and_eq_true_iff.mp ok).1
    have scale : 0 < stepScale costs q.cur := Nat.succ_pos _
    have pos := scaledFuelSteps_pos (M := M) (scale := stepScale costs q.cur) (s := q.active) body hi ha
    cases n with
    | zero => omega
    | succ n =>
      by_cases call : ∃ name io args tailCall result,
          q.cur.prog[q.active.pc]? = some (.callSafe name io args tailCall result)
      · obtain ⟨name, io, args, tailCall, result, ins⟩ := call
        obtain ⟨c, find, helper, small⟩ := checked_helper closed ok ins
        obtain ⟨e, he, child⟩ := enter_ready cert ready ha hs ins find bytes
        let ρ := regionMap a e c
        have hM_c : c.prog.size * stepScale costs c ≤ procSteps costs c :=
          Nat.mul_le_mul_right _ (Nat.le_max_right 1 c.prog.size)
        have start : scaledFuelSteps M (stepScale costs c) none c.prog
            (invoke q.active (buildCalleeMem ρ q.active.mem) bytes) ≤ procSteps costs c := by
          simp only [scaledFuelSteps, Nat.zero_mul, Nat.zero_add]
          exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le ..)) hM_c
        refine .next (u := enterModule q c ρ tailCall bytes)
          (by simp only [stepModule, ins, find, ha, he, ρ]) ?_
        cases tailCall with
        | true =>
          apply ih n (by omega) _ none reserve (Or.inl rfl) (by simp) child helper
          exact Nat.le_trans (Nat.add_le_add_right start reserve) (by omega)
        | false =>
          let rest := n - procSteps costs c
          refine ih n (by omega) _ none rest (Or.inl rfl) (by simp) ⟨child.member, child.inv, child.budget, ?_⟩ helper
            (Nat.le_trans (Nat.add_le_add_right start rest) (by unfold rest; omega))
          intro t entry eff clean
          obtain ⟨back, saved⟩ := child.cont t entry eff clean
          let u := resume q.cur q.active ρ t
          change ModuleReturnsWithin m bytes rest { q with active := u }
          refine ih rest (by unfold rest; omega) _ mode reserve hmode hbound back ok ?_
          have drop := scaledFuelSteps_resume (M := M) (scale := stepScale costs q.cur)
            (s := q.active) (t := u) body ins ha rfl saved
          change scaledFuelSteps M (stepScale costs q.cur) mode q.cur.prog u + reserve ≤ rest
          unfold rest
          omega
      · by_cases tail : ∃ idx sc ba d tgs io args,
            q.cur.prog[q.active.pc]? = some (.tailCallTable idx sc ba d tgs io args)
        · obtain ⟨idx, sc, ba, d, tgs, io, args, ins⟩ := tail
          have hchecked := Array.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 q.active.pc hp
          have hins : q.cur.prog[q.active.pc] = .tailCallTable idx sc ba d tgs io args :=
            Option.some.inj (hi.symm.trans ins)
          rw [hins] at hchecked
          rcases hmode with rfl | rfl
          · simp at hchecked
          obtain ⟨c, e, find, he, child⟩ := enterTail_ready cert ready ha hs ins bytes
          let name := tgs[(q.active.regs.get idx).toNat]?.getD d
          have hmem : name ∈ d :: tgs.toList := by
            simp only [name]
            cases hg : tgs[(q.active.regs.get idx).toNat]? with
            | none => simp
            | some t =>
              simp only [Option.getD_some, List.mem_cons]
              exact Or.inr (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))
          simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at hchecked
          have hne_sc : sc ≠ r0 := hchecked.1.1.2
          have hne_ba : ba ≠ r0 := hchecked.1.2
          have hct := hchecked.2 name hmem
          dsimp only [name] at hct
          rw [find] at hct
          obtain ⟨c_ok, c_bound⟩ := tailOk c (List.mem_of_find?_eq_some find) hct
          have hcM : c.prog.size * stepScale costs c ≤ M :=
            Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_right 1 c.prog.size)) c_bound
          let a' := a.writeScalars sc ba
          let s' := dispatchState q.active sc ba
          let ρ := regionMap a' e c
          let init := invoke s' (buildCalleeMem ρ s'.mem) bytes
          have hreg : init.regs.get r0 = q.active.regs.get r0 := by
            simp only [init, invoke, s', dispatchState, RegFile.set, Ne.symm hne_sc, Ne.symm hne_ba, ↓reduceIte]
          have hstart : scaledFuelSteps M (stepScale costs c) (some r0) c.prog init ≤
              ((q.active.regs.get r0).toNat + 1) * M := by
            have h1 := scaledFuelSteps_entry (M := M) (scale := stepScale costs c) (mode := some r0)
              (p := c.prog) (s := init) rfl hcM
            dsimp only at h1
            rw [hreg] at h1
            simpa [Nat.succ_mul] using h1
          have hpc2 : 2 ≤ q.active.pc := by
            have hfat := List.all_eq_true.mp (Bool.and_eq_true_iff.mp body).2 q.active.pc (List.mem_range.mpr hp)
            rw [ins, ha] at hfat
            simp only [checkFuelAt, Bool.and_eq_true] at hfat
            have hop := hfat.1.2
            by_cases h0 : q.active.pc == 0
            · simp [h0] at hop
            · by_cases h1 : q.active.pc == 1
              · simp [h0, h1] at hop
              · simp only [beq_iff_eq] at h0 h1; omega
          have hcred : fuelCredit r0 q.cur.prog q.active = (q.active.regs.get r0).toNat + 1 := by
            simp [fuelCredit, Nat.not_lt.mpr hpc2, ins]
          have hlt_cur : ((q.active.regs.get r0).toNat + 1) * M + stepScale costs q.cur ≤
              scaledFuelSteps M (stepScale costs q.cur) (some r0) q.cur.prog q.active := by
            have hfat := List.all_eq_true.mp (Bool.and_eq_true_iff.mp body).2 q.active.pc (List.mem_range.mpr hp)
            rw [ins, ha] at hfat
            have hrb := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hfat).1).1
            dsimp only at hrb
            simp only [scaledFuelSteps, Option.isSome_some, hcred]
            have h1 : 1 ≤ q.cur.prog.size - (fuelRanks q.cur.prog true).getD q.active.pc q.cur.prog.size := by omega
            have h2 : stepScale costs q.cur ≤
                (q.cur.prog.size - (fuelRanks q.cur.prog true).getD q.active.pc q.cur.prog.size) *
                stepScale costs q.cur := by
              simpa using Nat.mul_le_mul_right (stepScale costs q.cur) h1
            omega
          refine .next (u := enterModule { q with active := s' } c ρ true bytes)
            (by simp only [stepModule, ins, find, ha, he, a', s', ρ]) ?_
          exact ih n (by omega) _ (some r0) reserve (Or.inr rfl) (fun _ => c_bound) child c_ok (by
            change scaledFuelSteps M (stepScale costs c) (some r0) c.prog init + reserve ≤ n
            omega)
        · have localOp : ∀ name io args tailCall result,
              q.cur.prog[q.active.pc] ≠ .callSafe name io args tailCall result := by
            intro name io args tailCall result eq
            exact call ⟨_, _, _, _, _, hi.trans (congrArg some eq)⟩
          have noTail : ∀ idx sc ba d tgs io args,
              q.cur.prog[q.active.pc] ≠ .tailCallTable idx sc ba d tgs io args := by
            intro idx sc ba d tgs io args eq
            exact tail ⟨_, _, _, _, _, _, _, hi.trans (congrArg some eq)⟩
          have localEq : stepModule m q bytes = localStep q := by
            unfold stepModule
            split
            · exact (call ⟨_, _, _, _, _, by assumption⟩).elim
            · exact (tail ⟨_, _, _, _, _, _, _, by assumption⟩).elim
            · rfl
          have hcurM : q.cur.prog.size * stepScale costs q.cur ≤
              (if mode.isSome then M else q.cur.prog.size * stepScale costs q.cur) := by
            rcases hmode with rfl | rfl
            · exact Nat.le_refl _
            · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_right 1 q.cur.prog.size)) (hbound rfl)
          have progress := scaledFuelSteps_step (M := if mode.isSome then M else q.cur.prog.size * stepScale costs q.cur)
            (scale := stepScale costs q.cur) scale hcurM body hi ha hs localOp noTail
          have safe := step_preserves_certified _ _ (checkedProc cert ready.member).1.1
            q.active hp env ⟨a, ha, hs⟩
          have eff := concrete_effect q.cur.prog q.active q.cur.cert.maxRid
          unfold localStep at localEq
          cases hx : stepConcrete q.cur.prog q.active q.cur.cert.maxRid <;>
            rw [hx] at progress safe eff localEq
          case fault => exact False.elim safe
          case trap => exact False.elim progress
          case next t =>
            have hdrop : scaledFuelSteps M (stepScale costs q.cur) mode q.cur.prog t <
                scaledFuelSteps M (stepScale costs q.cur) mode q.cur.prog q.active := by
              cases mode with
              | none =>
                simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, scaledFuelSteps,
                  Nat.zero_mul, Nat.zero_add] at progress ⊢
                omega
              | some r =>
                simp only [Option.isSome_some, ↓reduceIte] at progress
                omega
            refine .next localEq (ih n (by omega) _ mode reserve hmode hbound (ready.advance safe eff.1 eff.2) ok ?_)
            change scaledFuelSteps M (stepScale costs q.cur) mode q.cur.prog t + reserve ≤ n
            omega
          case halted =>
            rcases eff with hret | ⟨idx, sc, ba, d, tgs, io, args, htt⟩
            · have done := ready_return cert ready hret
              unfold returnsTo at done
              cases hr : returnModule q.frames (finishTail q.path q.active) <;> rw [hr] at done localEq
              case next => exact .next localEq (ModuleReturnsWithin.mono done (by omega))
              case halted => exact .halt localEq
              all_goals contradiction
            · exact (tail ⟨idx, sc, ba, d, tgs, io, args, htt⟩).elim

theorem bounded_module_terminates {m : ProgramModule} {b : ProcBundle} {r : Reg}
    (cert : certifyModule m = true) (hb : b ∈ m.procs) (bounded : checkFuelModule m b r = true)
    (bytes : Int → UInt8) (s : MachineState) (pc : s.pc = 0)
    (entry : ∃ a env, b.cert.invs[0]? = some a ∧ Satisfies b.cert.maxRid b.cert.globals s a env) :
    ModuleReturnsWithin m bytes (((s.regs.get r).toNat + 1) * moduleStepBound m b)
      ⟨b, s, [], none⟩ := by
  have pos := (checkedProc cert hb).1.1
  simp only [certifyProgram, Bool.and_eq_true, decide_eq_true_eq] at pos
  have inv : AtInvariant b s := ⟨by rw [pc]; exact pos.1.1, by rw [pc]; exact entry⟩
  obtain ⟨checked, tailOk, closed⟩ := fuelChecks bounded
  have hbm : procSteps (helperCosts m) b ≤ moduleStepBound m b := Nat.le_max_left ..
  have hbsize : b.prog.size * stepScale (helperCosts m) b ≤ moduleStepBound m b :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_right 1 b.prog.size)) hbm
  apply fuel_runs cert tailOk closed bytes _ _ (some r) 0 (Or.inr rfl) (fun _ => hbm) _ checked
  · have h1 := scaledFuelSteps_entry (M := moduleStepBound m b) (scale := stepScale (helperCosts m) b)
      (mode := some r) (p := b.prog) (s := s) pc hbsize
    simpa [Nat.succ_mul, Nat.add_zero] using h1
  · exact ⟨hb, inv, by simpa [frameDepth] using (stackChecks cert hb).1.2,
      fun _ _ _ _ => True.intro⟩

/-! ## Regression checks

One ordinary call and two tail jumps rename the same parameter three times.
The leaf changes a global, submits and reclaims the parameter, and returns a value
different from both the initial RAX and the external call oracle. -/
namespace CallStackTest

private def global0 : GlobalSpec := ⟨0, 8, true, 8, [], true⟩

private def testEntry (i : Nat) : AbsState :=
  ⟨Reg.toNat, fun r => if r == .rdi then .ptrRegion i 8 true [] else .scalar,
    [], [], [], [], [], [], [], [0, i], .none, none, 0, 0, [], 16, []⟩

private def testPost (a : AbsState) : AbsState :=
  Reg.all.foldl (fun st r => if r.isCallerSaved then
    st.writeFresh r Interval.full Tnum.unknown .scalar false else st) a

private def mkProc (name : String) (rank : Nat) (code : Array Insn) (invs : Array AbsState) : ProcBundle :=
  ⟨name, true, false, true, [], code, {
    maxRid := 6, globals := [global0], invs,
    fallRens := #[], branchRens := #[] }, 0, 0, rank, .none⟩

private def call (name : String) (tailCall : Bool) : Insn :=
  .callSafe name true [.ptrRegion .rdi 8 true []] tailCall

private def rootP : ProcBundle :=
  let a := testEntry 1
  let b := { a with spDelta := -8 }
  let p := testPost b
  { mkProc "root" 3 #[.adjRsp (-8), call "one" false, .adjRsp 8, .ret]
    #[a, b, p, { p with spDelta := 0 }] with localStackBound := 8, totalStackBound := 16 }

private def jumpP (name target : String) (rid rank : Nat) : ProcBundle :=
  let a := testEntry rid
  mkProc name rank #[call target true, .ret] #[a, testPost a]

private def leafP : ProcBundle :=
  let a := testEntry 4
  let sent := { a with liveRegs := [0], pending := [4] }
  let result := a.writeFresh .rax Interval.full Tnum.unknown
  mkProc "leaf" 0 #[.storeImm .w64 { base := some .rdi } 77,
    .storeImm .w64 { global := some 0 } 42, .ioSubmit .rdi, .ioReclaim .rdi, .movImm .w64 .rax 123, .ret]
    #[a, a, a, sent, a, result]

private def program : ProgramModule :=
  ⟨[], [global0], [rootP, jumpP "one" "two" 2 2, jumpP "two" "leaf" 3 1, leafP], 16⟩

#guard certifyModule program

private def reg (base : Nat) : Region :=
  ⟨BitVec.ofNat 64 base, 8, true, false, true, fun _ => 17, [], 0⟩

private def start : MachineState :=
  let rf : RegFile := ⟨fun r => if r == .rdi then 32 else 0⟩
  { pc := 0, regs := rf, entry := rf, flags := {}
    mem := ⟨fun i => if i == 0 then some (reg 16) else if i == 1 then some (reg 32)
      else if i == 5 then some (reg 48) else none, 0⟩
    stackBytes := fun _ => 53
    slots := fun off => if off == 8 then some 65 else none
    callOracle := fun _ _ => 99 }

private def runTest : Nat → ModuleState → Bool
  | 0, _ => false
  | n+1, q =>
    q.stackDepth ≤ 16 && q.frames.length ≤ 1 &&
    match stepModule program q with
    | .next next => runTest n next
    | .halted t =>
      t.pc == 3 && t.regs.get .rax == 123 && t.stackBytes 0 == 53 && t.slots 8 == some 65 &&
      (t.mem.regions 0).any (fun g => g.bytes 0 == 42 && !g.inFlight) &&
      (t.mem.regions 1).any (fun r => r.bytes 0 == 77 && !r.inFlight) &&
      (t.mem.regions 5).any (fun r => r.bytes 0 == 17 && !r.inFlight)
    | _ => false

#guard runTest 12 { cur := rootP, active := start }

private def roArgs (i j : Nat) : AbsState :=
  { testEntry i with liveRegs := [0, i, j], regCaps := fun r => match r with
    | .rdi => .ptrRegion i 8 false []
    | .rsi => .ptrRegion j 8 false []
    | _ => .scalar }

private def pureLeaf := { leafP with io := false, transfers := false }

#guard separated (roArgs 1 2) (roArgs 3 4) pureLeaf
#guard separated (roArgs 1 1) (roArgs 3 4) pureLeaf
#guard !separated (roArgs 1 1) (roArgs 3 4) leafP
#guard !separated (roArgs 1 0) (roArgs 3 4) pureLeaf
#guard !separated (roArgs 1 2) (roArgs 3 3) pureLeaf

private def stackPtr : CallerArg := ⟨⟨8, 16, .ptrRegion 4 8 true []⟩, false⟩
private def stackProc : ProcBundle :=
  { pureLeaf with cert := { pureLeaf.cert with callerArgs := [stackPtr] } }
private def wideEntry : AbsState :=
  { testEntry 3 with slots := [stackPtr.slot], nextVal := 17, liveRegs := [0,3,4] }
private def wideCaller : AbsState :=
  { testEntry 1 with spDelta := -8, slots := [⟨-8, 16, .ptrRegion 2 8 true []⟩], nextVal := 17, liveRegs := [0,1,2] }

#guard validCallerArgs stackProc wideEntry
#guard separated wideCaller wideEntry stackProc
#guard !separated { wideCaller with slots := [] } wideEntry stackProc
#guard !separated { wideCaller with slots := [⟨-8,16,.ptrRegion 1 8 true []⟩] } wideEntry stackProc
#guard !separated { wideCaller with slots := [⟨-8,16,.ptrRegion 2 8 false []⟩] } wideEntry stackProc
#guard !validCallABI (jumpP "a" "b" 1 1) 0 false [] wideEntry stackProc
#guard validCallABI rootP 1 false [] wideEntry stackProc
#guard incoming { start with mem := { start.mem with spDelta := -8 }, slots := fun off => if off == -8 then some 23 else none } 8 == some 23

private def narrowProc : ProcBundle :=
  { pureLeaf with cert := { pureLeaf.cert with callerArgs := [⟨⟨8, 16, .scalar⟩, true⟩] } }
private def scalarCaller := { wideCaller with slots := [⟨-8,16,.scalar⟩] }
#guard checkOutgoing scalarCaller wideEntry narrowProc
#guard checkOutgoing { scalarCaller with intervals := [(16, Interval.u32Any)] } wideEntry narrowProc

private def ioCheck (next : Insn) : Bool :=
  let a := testEntry 1
  let sent := { a with liveRegs := [0], pending := [1] }
  let b := mkProc "io" 0 #[.ioSubmit .rdi, next, .ret] #[a, sent, a]
  certifyModule ⟨[], [global0], [b], 0⟩

#guard !certifyModule ⟨[], [global0], [mkProc "escape" 0 #[.ioSubmit .rdi, .ret]
  #[testEntry 1, { testEntry 1 with liveRegs := [0] }]], 0⟩
#guard ioCheck (.ioReclaim .rdi)
#guard !ioCheck (.ioSubmit .rdi)
#guard !ioCheck (.storeImm .w64 { base := some .rdi } 9)
#guard !checkEntry { leafP with io := false }
#guard !checkEntry { leafP with retained := [5] }
#guard !certifyModule ⟨[], [global0], [mkProc "io" 0 #[.ioReclaim .rdi, .ret]
  #[testEntry 1, testEntry 1]], 0⟩

private def faults (s : MachineState) (ins : Insn) : Bool :=
  match stepConcrete #[ins] { s with pc := 0 } with | .fault => true | _ => false

#guard faults start (.ioReclaim .rdi)
#guard faults start (.ioReclaim .rax)
#guard match stepConcrete #[.ioSubmit .rdi] start with
  | .next busy => faults busy (.ioSubmit .rdi) && faults busy (.storeImm .w64 { base := some .rdi } 8) &&
    !faults busy (.ioReclaim .rdi)
  | _ => false

end CallStackTest

#print axioms certifyModule_acyclic
#print axioms certifyModule_stack
#print axioms certifyModule_sound

end MallowCert
