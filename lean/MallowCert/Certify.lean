/-
  MallowCert/Certify.lean
  Phase 3: Certified single-pass invariant checker for post-expansion Mallow x86-64 programs,
  with master 0-`sorry` soundness theorem `certifyProgram_sound`:

    If `certifyProgram prog cert = true`, then starting from ANY valid entry `MachineState`
    satisfying `cert.invs[0]`, executing `prog` for ANY number of steps `n` NEVER hits
    `StepResult.fault` (no OOB access, no read-only write, no InFlight/alias DMA violation,
    no `#DE` divide-by-zero or quotient overflow, no stack imbalance, no `rsp` clobber,
    no bad callee capability, no pointer-field overwrite, no false assertion, no unsafe opcode).
-/
import MallowCert.Machine
import MallowCert.Domain

namespace MallowCert

/-! ## 1. Auxiliary BitVec, LawfulBEq & Memory Lemmas -/

instance : LawfulBEq Reg where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq Width where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq AluOp where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq Cond where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

def Reg.all : List Reg :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .rsp,
   .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

theorem Reg.mem_all (r : Reg) : r ∈ Reg.all := by
  cases r <;> simp [Reg.all]

theorem Tnum.wf_of_contains {t : Tnum} {x : BitVec 64} (h : t.contains x) : t.wf := by
  unfold Tnum.contains Tnum.wf at *; bv_decide

theorem readBits_eq_of_le_mask {w : Width} {x : BitVec 64} (hle : x ≤ w.mask64) :
    readBits w x = x := by
  cases w <;> unfold readBits Width.mask64 at * <;> bv_decide

theorem readBits_w64 (x : BitVec 64) : readBits .w64 x = x := by
  unfold readBits Width.mask64; bv_decide

theorem writeBits_w64 (old v : BitVec 64) : writeBits .w64 old v = v := rfl

theorem writeBits_w32_u32Any (old res : BitVec 64) :
    Interval.u32Any.contains (writeBits .w32 old res) ∧ Tnum.u32Any.contains (writeBits .w32 old res) := by
  unfold writeBits Interval.u32Any Interval.contains Tnum.u32Any Tnum.contains
  bv_decide

theorem le_u8_contains (dstW : Width) (old v0 : BitVec 64)
    (hw : dstW = .w32 ∨ dstW = .w64) (hle : v0 ≤ 0xFF#64) :
    Interval.u8Any.contains (writeBits dstW old v0) ∧ Tnum.u8Any.contains (writeBits dstW old v0) := by
  rcases hw with rfl | rfl <;>
    exact ⟨by unfold writeBits Interval.u8Any Interval.contains; bv_decide,
           by unfold writeBits Tnum.u8Any Tnum.contains; bv_decide⟩

theorem le_u16_contains (dstW : Width) (old v0 : BitVec 64)
    (hw : dstW = .w32 ∨ dstW = .w64) (hle : v0 ≤ 0xFFFF#64) :
    Interval.u16Any.contains (writeBits dstW old v0) ∧ Tnum.u16Any.contains (writeBits dstW old v0) := by
  rcases hw with rfl | rfl <;>
    exact ⟨by unfold writeBits Interval.u16Any Interval.contains; bv_decide,
           by unfold writeBits Tnum.u16Any Tnum.contains; bv_decide⟩

theorem le_u32_contains (old v0 : BitVec 64) (hle : v0 ≤ 0xFFFFFFFF#64) :
    Interval.u32Any.contains (writeBits .w64 old v0) ∧ Tnum.u32Any.contains (writeBits .w64 old v0) :=
  ⟨by unfold writeBits Interval.u32Any Interval.contains; bv_decide,
   by unfold writeBits Tnum.u32Any Tnum.contains; bv_decide⟩

theorem readBits_writeBits_u8 (dstW : Width) (old v : BitVec 64)
    (hw : dstW = .w32 ∨ dstW = .w64) :
    Interval.u8Any.contains (writeBits dstW old (readBits .w8 v)) ∧
    Tnum.u8Any.contains (writeBits dstW old (readBits .w8 v)) := by
  rcases hw with rfl | rfl <;>
    unfold writeBits readBits Width.mask64 Interval.u8Any Interval.contains Tnum.u8Any Tnum.contains <;>
    bv_decide

theorem readBits_writeBits_u16 (dstW : Width) (old v : BitVec 64)
    (hw : dstW = .w32 ∨ dstW = .w64) :
    Interval.u16Any.contains (writeBits dstW old (readBits .w16 v)) ∧
    Tnum.u16Any.contains (writeBits dstW old (readBits .w16 v)) := by
  rcases hw with rfl | rfl <;>
    unfold writeBits readBits Width.mask64 Interval.u16Any Interval.contains Tnum.u16Any Tnum.contains <;>
    bv_decide

theorem readBits_writeBits_u32 (dstW : Width) (old v : BitVec 64)
    (hw : dstW = .w32 ∨ dstW = .w64) :
    Interval.u32Any.contains (writeBits dstW old (readBits .w32 v)) ∧
    Tnum.u32Any.contains (writeBits dstW old (readBits .w32 v)) := by
  rcases hw with rfl | rfl <;>
    unfold writeBits readBits Width.mask64 Interval.u32Any Interval.contains Tnum.u32Any Tnum.contains <;>
    bv_decide

theorem evalAlu_xor_self_zero (w : Width) (x : BitVec 64) :
    (w = .w32 ∨ w = .w64) → evalAlu .xor w x x = 0#64 := by
  intro hw
  rcases hw with rfl | rfl <;> unfold evalAlu readBits writeBits Width.mask64 <;> bv_decide

theorem evalAlu_sub_self_zero (w : Width) (x : BitVec 64) :
    (w = .w32 ∨ w = .w64) → evalAlu .sub w x x = 0#64 := by
  intro hw
  rcases hw with rfl | rfl <;> unfold evalAlu readBits writeBits Width.mask64 <;> bv_decide

theorem rawWriteOK_mono {fields lo stop lo' stop'}
    (h : rawWriteOK fields lo stop = true) (hl : lo ≤ lo') (hu : stop' ≤ stop) :
    rawWriteOK fields lo' stop' = true := by
  simp only [rawWriteOK, List.all_eq_true, decide_eq_true_eq] at h ⊢
  intro f hf
  have := h f hf
  omega

/-- Soundness of fixed-size region access (`ptrRegion` or global) with optional scaled index. -/
theorem ptrAccess_sound (m : Mem) (rid : RegionId) (r : Region)
    (hreg : m.regions rid = some r) (halive : r.alive = true) (hnf : r.inFlight = false)
    (hwr : isWrite = false ∨ r.writable = true)
    (hnowrap : r.base.toNat + r.len < 2^64)
    (disp accessBytes : Nat) (idx : BitVec 64) (scale : Nat)
    (hfit : idx.toNat * scale + disp + accessBytes ≤ r.len)
    (hscale_lt : scale < 2^64)
    (hfields : isWrite = false ∨ rawWriteOK r.fields (idx.toNat * scale + disp)
      (idx.toNat * scale + disp + accessBytes) = true) :
    let addr := r.base + idx * BitVec.ofNat 64 scale + BitVec.ofInt 64 (Int.ofNat disp)
    m.canAccess rid addr accessBytes isWrite = true := by
  have hidx_lt : idx.toNat * scale < 2^64 := by omega
  have hdisp_lt : disp < 2^64 := by omega
  have hmul_bv : (idx * BitVec.ofNat 64 scale).toNat = idx.toNat * scale := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hscale_lt, Nat.mod_eq_of_lt hidx_lt]
  have hdisp_bv : (BitVec.ofInt 64 (Int.ofNat disp)).toNat = disp := by
    simp [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdisp_lt]
  have haddr_nat : (r.base + idx * BitVec.ofNat 64 scale + BitVec.ofInt 64 (Int.ofNat disp)).toNat
      = r.base.toNat + idx.toNat * scale + disp := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hmul_bv, hdisp_bv]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold Mem.canAccess
  have hwr_b : (!isWrite || r.writable) = true := by
    rcases hwr with h | h <;> simp [h]
  simp only [hreg, halive, hnf, hwr_b, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ⟨by omega, hnowrap⟩, ?_⟩
  rw [haddr_nat, Nat.add_assoc, Nat.add_sub_cancel_left]
  simpa only [Bool.or_eq_true, Bool.not_eq_true'] using hfields

/-- Soundness of base-only fixed-size access (`index = none`). -/
theorem ptrAccessNoIdx_sound (m : Mem) (rid : RegionId) (r : Region)
    (hreg : m.regions rid = some r) (halive : r.alive = true) (hnf : r.inFlight = false)
    (hwr : isWrite = false ∨ r.writable = true)
    (hnowrap : r.base.toNat + r.len < 2^64)
    (disp accessBytes : Nat) (hfit : disp + accessBytes ≤ r.len)
    (hfields : isWrite = false ∨ rawWriteOK r.fields disp (disp + accessBytes) = true) :
    let addr := r.base + 0#64 + BitVec.ofInt 64 (Int.ofNat disp)
    m.canAccess rid addr accessBytes isWrite = true := by
  have h := ptrAccess_sound m rid r hreg halive hnf hwr hnowrap disp accessBytes 0#64 1 (by simpa using hfit) (by decide) (by simpa using hfields)
  simpa using h

/-- Soundness of base-only slice access (`index = none`, e.g. `rx[4]`). -/
theorem sliceAccessNoIdx_sound (m : Mem) (rid : RegionId) (r : Region)
    (hreg : m.regions rid = some r) (halive : r.alive = true) (hnf : r.inFlight = false)
    (hwr : isWrite = false ∨ r.writable = true)
    (hnowrap : r.base.toNat + r.len < 2^64)
    (hfields : r.fields = []) (elemSize sliceLen disp accessBytes : Nat)
    (hes : elemSize ≥ 1) (hes_lt : elemSize < 2^64) (hlen : r.len = sliceLen * elemSize)
    (hslack : (disp + accessBytes + elemSize - 1) / elemSize ≤ sliceLen) :
    let addr := r.base + 0#64 + BitVec.ofInt 64 (Int.ofNat disp)
    m.canAccess rid addr accessBytes isWrite = true := by
  have h := sliceAccess_sound m rid r hreg halive hnf hwr hfields hnowrap elemSize sliceLen disp accessBytes 0#64
    hes hes_lt hlen (by simpa using hslack)
  simpa using h

/-! ## 2. Abstract State & Certificate Schema -/

/-- Exact flag relationship to symbolic values. -/
inductive FlagFact where
  | none
  | cmpVals  (w : Width) (lhs rhs : ValId)
  | cmpImm   (w : Width) (lhs : ValId) (imm : BitVec 64)
  | testSelf (w : Width) (v : ValId)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Unsigned no-wrap exact sum equality: `a + b = sum` in natural numbers. -/
structure SumEq where
  a   : ValId
  b   : ValId
  sum : ValId
  deriving DecidableEq, Repr, BEq

/-- Global/rodata region specification (constant across the proc). -/
structure GlobalSpec where
  rid      : RegionId
  size     : Nat
  writable : Bool
  align    : Nat := 1
  fields   : FieldSpans := []
  /-- Opaque imports can address only symbols visible to the linker. -/
  linkVisible : Bool := true
  deriving DecidableEq, Repr, BEq

/-- None refers to the immutable GPR value from BZHI. A K-register
    fact is killed by writes to that register and by calls. -/
structure MaskPrefixFact where
  k : Option MaskReg
  vid : ValId
  count : ValId
  bits : Nat
  deriving DecidableEq, Repr

def MaskPrefixFact.holds (p : MaskPrefixFact) (bank : MaskBank) (env : ValId → BitVec 64) :=
  PrefixBits ((p.k.map (fun k => bank k.index)).getD (env p.vid)) (env p.count) p.bits

/-- Abstract state invariant at a single PC. -/
structure AbsState where
  regVals    : Reg → ValId
  regCaps    : Reg → RegCap
  intervals  : List (ValId × Interval)
  tnums      : List (ValId × Tnum)
  diffs      : List DiffEdge
  sums       : List SumEq
  scaledBy   : List ScaledBy
  maskPrefixes : List MaskPrefixFact := []
  sext32     : List ValId := []
  liveRegs   : List RegionId
  flags      : FlagFact
  rdxSignExt : Option Width
  spDelta    : Int
  initBytes  : Nat := 0 -- initialized prefix starting at current RSP
  slots      : List Slot
  nextVal    : ValId
  pending    : List RegionId := []

def AbsState.getInterval (abs : AbsState) (v : ValId) : Interval :=
  match abs.intervals.find? (fun p => p.1 == v) with
  | some (_, iv) => iv
  | none => Interval.full

def AbsState.getTnum (abs : AbsState) (v : ValId) : Tnum :=
  match abs.tnums.find? (fun p => p.1 == v) with
  | some (_, tn) => tn
  | none => Tnum.unknown

/-- Freshness check: every `ValId` referenced in `abs` is strictly `< abs.nextVal`. -/
def RegCap.valsLt (cap : RegCap) (n : ValId) : Bool :=
  match cap with
  | .scalar | .rawPtr | .optPtr _ _ _ _ | .ptrRegion _ _ _ _ => true
  | .sliceRegion _ lv _ _ => decide (lv < n)

def FlagFact.valsLt (f : FlagFact) (n : ValId) : Bool :=
  match f with
  | .none => true
  | .cmpVals _ a b => decide (a < n) && decide (b < n)
  | .cmpImm _ a _ => decide (a < n)
  | .testSelf _ a => decide (a < n)

def AbsState.wf (abs : AbsState) : Bool :=
  Reg.all.all (fun r => decide (abs.regVals r < abs.nextVal) && (abs.regCaps r).valsLt abs.nextVal) &&
  abs.intervals.all (fun p => decide (p.1 < abs.nextVal)) &&
  abs.tnums.all (fun p => decide (p.1 < abs.nextVal)) &&
  abs.diffs.all (fun e => decide (e.lhs < abs.nextVal) && decide (e.rhs < abs.nextVal)) &&
  (abs.sums.all (fun se => decide (se.a < abs.nextVal) && decide (se.b < abs.nextVal) && decide (se.sum < abs.nextVal)) &&
   abs.scaledBy.all (fun p => decide (p.scaled < abs.nextVal) && decide (p.idx < abs.nextVal)) &&
   (abs.sext32.all (fun v => decide (v < abs.nextVal)) &&
    abs.maskPrefixes.all (fun p => decide (p.vid < abs.nextVal ∧ p.count < abs.nextVal)))) &&
  abs.flags.valsLt abs.nextVal &&
  (decide (16 ≤ abs.nextVal) &&
   abs.slots.all (fun p => decide (p.vid < abs.nextVal) && p.cap.valsLt abs.nextVal))

/-- A caller-supplied qword. Only a narrow load establishes a u32 range. -/
structure CallerArg where
  slot : Slot
  u32 : Bool := false
  deriving DecidableEq, Repr

structure StackArray where
  base : Int
  len : Nat
  elem : Nat
  deriving DecidableEq, Repr

def StackArray.disjoint (a : StackArray) (off : Int) (n : Nat) : Prop :=
  off + n ≤ a.base ∨ a.base + a.len ≤ off

instance (a : StackArray) (off : Int) (n : Nat) : Decidable (a.disjoint off n) := by
  unfold StackArray.disjoint
  infer_instance

/-- Program certificate emitted by the Rust verifier for a single post-expansion MIR proc. -/
structure Certificate where
  maxRid     : Nat
  globals    : List GlobalSpec
  invs       : Array AbsState
  /-- Optional ValId renaming hints per PC: `(fallthroughRen, branchTargetRen)`.
      Completely untrusted — `subsumes` checks every constraint on the resulting map! -/
  fallRens   : Array (List (ValId × ValId))
  branchRens : Array (List (ValId × ValId))
  callerArgs : List CallerArg := []
  arrays     : List StackArray := []

/-! ## 3. Concrete Semantics of Invariants (`Satisfies`) -/

/-- Memory structural well-formedness (physical separation including in-flight regions; preserved by every safe step). -/
def MemWF (maxRid : Nat) (globals : List GlobalSpec) (m : Mem) : Prop :=
  (∀ i j ri rj, i < maxRid → j < maxRid → i ≠ j →
    m.regions i = some ri → m.regions j = some rj → ri.separated rj) ∧
  (∀ g ∈ globals, g.rid < maxRid ∧ ∃ r, m.regions g.rid = some r ∧
    r.alive = true ∧ g.size ≤ r.len ∧ r.base.toNat + r.len < 2^64 ∧
    (g.writable = true → r.writable = true) ∧ g.align ∣ r.base.toNat ∧ r.fields = g.fields)

/-- Concrete meaning of a `RegCap` for a concrete 64-bit value `val`. -/
def CapValid (maxRid : Nat) (m : Mem) (env : ValId → BitVec 64) (val : BitVec 64) (cap : RegCap) : Prop :=
  match cap with
  | .scalar | .rawPtr => True
  | .optPtr rid minBytes wr fields => val ≠ 0#64 →
      rid < maxRid ∧ ∃ r, m.regions rid = some r ∧ r.alive = true ∧
      val = r.base ∧ minBytes ≤ r.len ∧ r.base.toNat + r.len < 2^64 ∧
      (wr = true → r.writable = true) ∧ r.fields = fields
  | .ptrRegion rid minBytes wr fields =>
      rid < maxRid ∧ ∃ r, m.regions rid = some r ∧ r.alive = true ∧
      val = r.base ∧ minBytes ≤ r.len ∧ r.base.toNat + r.len < 2^64 ∧
      (wr = true → r.writable = true) ∧ r.fields = fields
  | .sliceRegion rid lenVal elemSize wr =>
      rid < maxRid ∧ elemSize ≥ 1 ∧ elemSize < 2^64 ∧
      ∃ r, m.regions rid = some r ∧ r.alive = true ∧
      val = r.base ∧ r.len = (env lenVal).toNat * elemSize ∧ r.base.toNat + r.len < 2^64 ∧
      (wr = true → r.writable = true) ∧ r.fields = []

/-- Concrete meaning of `FlagFact`. -/
def FlagFact.holds (f : FlagFact) (fl : Flags) (env : ValId → BitVec 64) : Prop :=
  match f with
  | .none => True
  | .cmpVals w lhs rhs => fl = cmpFlags w (env lhs) (env rhs)
  | .cmpImm w lhs imm => fl = cmpFlags w (env lhs) imm
  | .testSelf w v => fl = testFlags w (env v) (env v)

/-- Concrete meaning of `rdxSignExt`. -/
def RdxSignExtHolds (opt : Option Width) (rf : RegFile) : Prop :=
  match opt with
  | none => True
  | some .w64 =>
      rf.get .rdx = if (rf.get .rax &&& 0x8000000000000000#64) != 0#64 then 0xFFFFFFFFFFFFFFFF#64 else 0#64
  | some .w32 =>
      rf.get .rdx = if (rf.get .rax &&& 0x80000000#64) != 0#64 then 0x00000000FFFFFFFF#64 else 0#64
  | some _ => False

/-- Sparse, entry-SP-relative qword facts. Absence means uninitialized or forgotten. -/
def SlotsValid (maxRid : Nat) (m : Mem) (env : ValId → BitVec 64)
    (stk : Int → Option (BitVec 64)) (slots : List Slot) : Prop :=
  ∀ p ∈ slots, stk p.off = some (env p.vid) ∧ CapValid maxRid m env (env p.vid) p.cap

/-- Full concretization relation `Satisfies maxRid globals s abs env`. -/
structure Satisfies (maxRid : Nat) (globals : List GlobalSpec) (s : MachineState) (abs : AbsState)
    (env : ValId → BitVec 64) : Prop where
  memWf      : MemWF maxRid globals s.mem
  regVals    : ∀ r : Reg, s.regs.get r = env (abs.regVals r)
  regCaps    : ∀ r : Reg, CapValid maxRid s.mem env (s.regs.get r) (abs.regCaps r)
  intervals  : ∀ p ∈ abs.intervals, p.2.contains (env p.1)
  tnums      : ∀ p ∈ abs.tnums, p.2.contains (env p.1)
  diffs      : ∀ e ∈ abs.diffs, e.holds env
  sums       : ∀ se ∈ abs.sums, (env se.a).toNat + (env se.b).toNat = (env se.sum).toNat
  scaledBy   : ∀ p ∈ abs.scaledBy, p.holds env
  maskPrefixes : ∀ p ∈ abs.maskPrefixes, p.holds s.kregs env
  sext32     : ∀ v ∈ abs.sext32, signExtendBits .w32 (env v) = env v
  liveRegs   : ∀ rid ∈ abs.liveRegs, rid < maxRid ∧
                 ∃ r, s.mem.regions rid = some r ∧ r.alive = true ∧ r.inFlight = false ∧
                      r.base.toNat + r.len < 2^64
  pending    : ∀ id ∈ abs.pending, id < maxRid ∧ ∃ r, s.mem.regions id = some r ∧
                 (r.inFlight = true ∨ s.ioCompleted r.base = true)
  flags      : abs.flags.holds s.flags env
  rdxSignExt : RdxSignExtHolds abs.rdxSignExt s.regs
  spDelta    : s.mem.spDelta = abs.spDelta
  initialized : ∀ k, abs.spDelta ≤ k → k < abs.spDelta + abs.initBytes → s.stackInit k = true
  slots      : SlotsValid maxRid s.mem env s.slots abs.slots
  saved      : ∀ r ∈ Reg.all, env r.toNat = s.entry.get r

theorem Satisfies.getInterval_sound {maxRid globals s abs env}
    (hs : Satisfies maxRid globals s abs env) (v : ValId) :
    (abs.getInterval v).contains (env v) := by
  unfold AbsState.getInterval
  cases hf : abs.intervals.find? (fun p => p.1 == v) with
  | none => exact Interval.full_contains _
  | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have heq : p.1 = v := by simpa using List.find?_some hf
      have h := hs.intervals p hmem
      rwa [heq] at h

theorem Satisfies.getTnum_sound {maxRid globals s abs env}
    (hs : Satisfies maxRid globals s abs env) (v : ValId) :
    (abs.getTnum v).contains (env v) := by
  unfold AbsState.getTnum
  cases hf : abs.tnums.find? (fun p => p.1 == v) with
  | none => exact Tnum.unknown_contains _
  | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have heq : p.1 = v := by simpa using List.find?_some hf
      have h := hs.tnums p hmem
      rwa [heq] at h

/-! ## Zero-byte proof obligations for static and elided checks -/

def FactReg.iv (r : FactReg) (a : AbsState) := a.getInterval (a.regVals r.reg)

/-- Difference edges concern full registers. Narrow operands may use those
    edges only when the interval proves truncation is lossless. -/
def checkOrder (a : AbsState) (l r : FactReg) (slack : Nat) : Bool :=
  (l.iv a).fitsInBits l.w && (r.iv a).fitsInBits r.w &&
  (decide ((l.iv a).hi.toNat + slack ≤ (r.iv a).lo.toNat) ||
    proveDiffLe (a.regVals l.reg) (a.regVals r.reg) slack a.diffs)

def checkAssertFact (a : AbsState) : AssertFact → Bool
  | .ltUnsigned l r => checkOrder a l r 1
  | .leUnsigned l r => checkOrder a l r 0
  | .ltConst r n => (r.iv a).fitsInBits r.w && decide ((r.iv a).hi.toNat < n)
  | .geConst r n => (r.iv a).fitsInBits r.w && decide (n ≤ (r.iv a).lo.toNat)
  | .nonZero r =>
    ((r.iv a).fitsInBits r.w && decide (0 < (r.iv a).lo.toNat)) ||
    readBits r.w (a.getTnum (a.regVals r.reg)).val != 0#64
  | .aligned r n =>
    decide n.toNat.isPowerOfTwo && (r.iv a).fitsInBits r.w &&
      (a.getTnum (a.regVals r.reg)).isAligned n

theorem FactReg.read_eq {maxRid globals s a env} (hs : Satisfies maxRid globals s a env)
    {r : FactReg} (fits : (r.iv a).fitsInBits r.w = true) :
    r.read s = env (a.regVals r.reg) := by
  simp only [FactReg.read, hs.regVals]
  exact readBits_eq_of_le_mask (BitVec.le_trans (hs.getInterval_sound _).2 (of_decide_eq_true fits))

theorem checkOrder_sound {maxRid globals s a env l r slack}
    (hs : Satisfies maxRid globals s a env) (h : checkOrder a l r slack = true) :
    (l.read s).toNat + slack ≤ (r.read s).toNat := by
  simp only [checkOrder, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rw [FactReg.read_eq hs h.1.1, FactReg.read_eq hs h.1.2]
  rcases h.2 with hi | hd
  · exact Nat.le_trans (Nat.add_le_add_right (BitVec.le_def.mp (hs.getInterval_sound _).2) _)
      (Nat.le_trans hi (BitVec.le_def.mp (hs.getInterval_sound _).1))
  · exact proveDiffLe_sound env _ _ _ _ hs.diffs hd

theorem checkAssertFact_sound {maxRid globals s a env f}
    (hs : Satisfies maxRid globals s a env) (h : checkAssertFact a f = true) :
    concreteFact s f = true := by
  cases f <;> simp only [checkAssertFact, concreteFact, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at h ⊢
  case ltUnsigned => exact checkOrder_sound hs h
  case leUnsigned => exact checkOrder_sound hs h
  case ltConst r n =>
    rw [FactReg.read_eq hs h.1]
    exact Nat.lt_of_le_of_lt (BitVec.le_def.mp (hs.getInterval_sound _).2) h.2
  case geConst r n =>
    rw [FactReg.read_eq hs h.1]
    exact Nat.le_trans h.2 (BitVec.le_def.mp (hs.getInterval_sound _).1)
  case nonZero r =>
    rcases h with ⟨fits, pos⟩ | nz
    · rw [FactReg.read_eq hs fits]
      have := Nat.lt_of_lt_of_le pos (BitVec.le_def.mp (hs.getInterval_sound (a.regVals r.reg)).1)
      intro hz
      simp [hz] at this
    · have ht := hs.getTnum_sound (a.regVals r.reg)
      unfold Tnum.contains at ht
      rw [← ht] at nz
      simp only [FactReg.read, hs.regVals, readBits] at nz ⊢
      rw [BitVec.and_assoc, BitVec.and_comm _ r.w.mask64, ← BitVec.and_assoc] at nz
      intro hz
      simp [hz] at nz
  case aligned r n =>
    rw [FactReg.read_eq hs h.1.2]
    exact ⟨h.1.1, Tnum.isAligned_sound h.2 (hs.getTnum_sound _)⟩

/-! ## 4. Decidable Subsumption with ValId Renaming + Proof of Soundness -/

def applyRen (ren : List (ValId × ValId)) (v : ValId) : ValId :=
  match ren.find? (fun p => p.1 == v) with
  | some (_, v') => v'
  | none => v

/-- A join may forget region details, but only scalars can flow into scalars.
    This applies to saved stack slots as well as to registers. -/
def capSubsumed (srcCap tgtCap : RegCap) (ren : List (ValId × ValId)) : Bool :=
  match tgtCap with
  | .scalar => srcCap == .scalar
  | .rawPtr => true
  | .optPtr rid n w fields =>
      decide (srcCap = .optPtr rid n w fields ∨ srcCap = .ptrRegion rid n w fields)
  | .ptrRegion ridT minT wrT fsT =>
      match srcCap with
      | .ptrRegion ridS minS wrS fsS =>
          (ridS == ridT) && decide (minT ≤ minS) && (!wrT || wrS) && decide (fsS = fsT)
      | _ => false
  | .sliceRegion ridT lenT esT wrT =>
      match srcCap with
      | .sliceRegion ridS lenS esS wrS =>
          (ridS == ridT) && (applyRen ren lenT == lenS) && (esS == esT) && (!wrT || wrS)
      | _ => false

def flagSubsumed (srcF tgtF : FlagFact) (ren : List (ValId × ValId)) : Bool :=
  match tgtF with
  | .none => true
  | .cmpVals wT aT bT =>
      match srcF with
      | .cmpVals wS aS bS => (wS == wT) && (applyRen ren aT == aS) && (applyRen ren bT == bS)
      | _ => false
  | .cmpImm wT aT immT =>
      match srcF with
      | .cmpImm wS aS immS => (wS == wT) && (applyRen ren aT == aS) && (immS == immT)
      | _ => false
  | .testSelf wT aT =>
      match srcF with
      | .testSelf wS aS => (wS == wT) && (applyRen ren aT == aS)
      | _ => false

def slotsSubsumed (ren : List (ValId × ValId)) (src tgt : List Slot) : Bool :=
  tgt.all fun t => src.any fun a =>
    a.off == t.off && applyRen ren t.vid == a.vid && capSubsumed a.cap t.cap ren

/-- A bound between two values. Most needed bounds are single edges, so look
    for one, then for a short path, before the full relaxation. -/
def edgeLe (lhs rhs : ValId) (needed : Nat) (edges : List DiffEdge) : Bool :=
  edges.any (fun e => e.lhs == lhs && e.rhs == rhs && decide (needed ≤ e.offset)) ||
  (maxDiffSlack lhs rhs edges 2).any (fun s => decide (needed ≤ s)) ||
  proveDiffLe lhs rhs needed edges

theorem edgeLe_sound (env : ValId → BitVec 64) (lhs rhs : ValId) (needed : Nat)
    (edges : List DiffEdge) (hedges : ∀ e ∈ edges, e.holds env)
    (h : edgeLe lhs rhs needed edges = true) :
    (env lhs).toNat + needed ≤ (env rhs).toNat := by
  simp only [edgeLe, Bool.or_eq_true] at h
  rcases h with (one | short) | full
  · obtain ⟨e, he, ok⟩ := List.any_eq_true.mp one
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    have hd := hedges e he
    unfold DiffEdge.holds at hd
    rw [ok.1.1, ok.1.2] at hd
    omega
  · cases hs : maxDiffSlack lhs rhs edges 2 with
    | none => simp [hs] at short
    | some k =>
      simp only [hs, Option.any_some, decide_eq_true_eq] at short
      have := maxDiffSlack_sound env lhs rhs edges hedges 2 hs
      omega
  · exact proveDiffLe_sound env lhs rhs needed edges hedges full

/-- Decidable list equality that stops at a shared tail. A successor state
    extends the fact lists of its predecessor, so only new facts are compared.
    `ptr` is `withPtrEq`, which the compiler only accepts at concrete types. -/
@[specialize] def sameList [DecidableEq α]
    (ptr : (a b : List α) → (k : Unit → Bool) → (a = b → k () = true) → Bool)
    (hw : ∀ a b k h, ptr a b k h = k ()) : (as bs : List α) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
  | a :: as, b :: bs =>
    if head : a = b then
      match withPtrEqDecEq ptr hw as bs (fun _ => sameList ptr hw as bs) with
      | isTrue tail => isTrue (by rw [head, tail])
      | isFalse ne => isFalse (by simp [ne])
    else isFalse (by simp [head])

local infix:50 " =ₗ " => fun x y =>
  @decide (x = y) (withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y
    fun _ => sameList withPtrEq (fun _ _ _ _ => rfl) x y)

/-- Two descriptions of the same abstract state. The register maps have a
    finite domain, so this decides equality, including of the functions. -/
def AbsState.same (a b : AbsState) : Bool :=
  decide (a.nextVal = b.nextVal ∧ a.spDelta = b.spDelta ∧ a.initBytes = b.initBytes ∧
    a.flags = b.flags ∧ a.rdxSignExt = b.rdxSignExt) &&
  Reg.all.all (fun r => decide (a.regVals r = b.regVals r) && decide (a.regCaps r = b.regCaps r)) &&
  (a.intervals =ₗ b.intervals) && (a.tnums =ₗ b.tnums) && (a.diffs =ₗ b.diffs) &&
  (a.sums =ₗ b.sums) && (a.scaledBy =ₗ b.scaledBy) && (a.maskPrefixes =ₗ b.maskPrefixes) &&
  (a.sext32 =ₗ b.sext32) && (a.liveRegs =ₗ b.liveRegs) && (a.slots =ₗ b.slots) &&
  (a.pending =ₗ b.pending)

theorem AbsState.same_iff {a b : AbsState} : a.same b = true ↔ a = b := by
  constructor
  · intro h
    simp only [AbsState.same, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nv, sp, ib, fl, rx⟩, regs⟩, iv⟩, tn⟩, df⟩, sm⟩, sc⟩, mp⟩, sx⟩, lr⟩, sl⟩, pd⟩ := h
    have rv : a.regVals = b.regVals := funext fun r => (regs r (Reg.mem_all r)).1
    have rc : a.regCaps = b.regCaps := funext fun r => (regs r (Reg.mem_all r)).2
    cases a; cases b
    simp_all
  · rintro rfl
    simp [AbsState.same]

def subsumesRen (src tgt : AbsState) (ren : List (ValId × ValId)) : Bool :=
  Reg.all.all (fun r =>
    (applyRen ren (tgt.regVals r) == src.regVals r) &&
    capSubsumed (src.regCaps r) (tgt.regCaps r) ren) &&
  tgt.intervals.all (fun p => (src.getInterval (applyRen ren p.1)).subsumedBy p.2) &&
  tgt.tnums.all (fun p => (src.getTnum (applyRen ren p.1)).subsumedBy p.2) &&
  tgt.diffs.all (fun e => edgeLe (applyRen ren e.lhs) (applyRen ren e.rhs) e.offset src.diffs) &&
  tgt.sums.all (fun se =>
    src.sums.any (fun s2 =>
      (s2.a == applyRen ren se.a) && (s2.b == applyRen ren se.b) && (s2.sum == applyRen ren se.sum))) &&
  tgt.scaledBy.all (fun p =>
    src.scaledBy.any (fun q => q.scaled == applyRen ren p.scaled &&
      q.idx == applyRen ren p.idx && q.stride == p.stride && decide (q.extra ≤ p.extra))) &&
  (tgt.sext32.all (fun v => src.sext32.contains (applyRen ren v)) &&
   tgt.maskPrefixes.all (fun p => decide (MaskPrefixFact.mk p.k (applyRen ren p.vid) (applyRen ren p.count) p.bits ∈ src.maskPrefixes))) &&
  (tgt.liveRegs.all (fun rid => src.liveRegs.contains rid) &&
   tgt.pending.all (fun rid => src.pending.contains rid)) &&
  flagSubsumed src.flags tgt.flags ren &&
  (match tgt.rdxSignExt with | none => true | some w => src.rdxSignExt == some w) &&
  (src.spDelta == tgt.spDelta && decide (tgt.initBytes ≤ src.initBytes)) &&
  (slotsSubsumed ren src.slots tgt.slots && Reg.all.all (fun r => applyRen ren r.toNat == r.toNat))

theorem capSubsumed_sound {maxRid m env val srcCap tgtCap ren}
    (hsub : capSubsumed srcCap tgtCap ren = true)
    (hsrc : CapValid maxRid m env val srcCap) :
    CapValid maxRid m (fun v => env (applyRen ren v)) val tgtCap := by
  cases tgtCap with
  | scalar | rawPtr => trivial
  | optPtr rid n w fields =>
      simp only [capSubsumed, decide_eq_true_eq] at hsub
      rcases hsub with rfl | rfl
      · exact hsrc
      · exact fun _ => hsrc
  | ptrRegion ridT minT wrT fsT =>
      cases srcCap with
      | ptrRegion ridS minS wrS fsS =>
          simp only [capSubsumed, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            Bool.or_eq_true, Bool.not_eq_true'] at hsub
          rcases hsub with ⟨⟨⟨hrid, hmin⟩, hwr⟩, rfl⟩
          subst hrid
          rcases hsrc with ⟨hlt, r, hreg, halive, hbase, hlen, hnw, hrwr, hfields⟩
          refine ⟨hlt, r, hreg, halive, hbase, by omega, hnw, fun ht => ?_, hfields⟩
          rcases hwr with hf | hws
          · simp [ht] at hf
          · exact hrwr hws
      | _ => simp [capSubsumed] at hsub
  | sliceRegion ridT lenT esT wrT =>
      cases srcCap with
      | sliceRegion ridS lenS esS wrS =>
          simp only [capSubsumed, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
            Bool.not_eq_true'] at hsub
          rcases hsub with ⟨⟨⟨hrid, hlenV⟩, hes⟩, hwr⟩
          subst hrid; subst hes
          rcases hsrc with ⟨hlt, hes1, heslt, r, hreg, halive, hbase, hlen, hnw, hrwr, hfields⟩
          refine ⟨hlt, hes1, heslt, r, hreg, halive, hbase, ?_, hnw, fun ht => ?_, hfields⟩
          · dsimp only; rw [hlenV]; exact hlen
          · rcases hwr with hf | hws
            · simp [ht] at hf
            · exact hrwr hws
      | _ => simp [capSubsumed] at hsub

theorem slotsSubsumed_sound {maxRid m env ren stk ps pt}
    (hsub : slotsSubsumed ren ps pt = true)
    (hs : SlotsValid maxRid m env stk ps) :
    SlotsValid maxRid m (fun v => env (applyRen ren v)) stk pt := by
  intro p hp
  obtain ⟨q, hq, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp hsub p hp)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  dsimp only
  rw [← h.1.1, h.1.2]
  exact ⟨(hs q hq).1, capSubsumed_sound h.2 (hs q hq).2⟩

theorem subsumesRen_sound {maxRid globals s src tgt ren env}
    (hsub : subsumesRen src tgt ren = true)
    (hs : Satisfies maxRid globals s src env) :
    Satisfies maxRid globals s tgt (fun v => env (applyRen ren v)) := by
  unfold subsumesRen at hsub
  simp only [Bool.and_eq_true] at hsub
  rcases hsub with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hregs, hivs⟩, htns⟩, hdiffs⟩, hsums⟩, hscaled⟩, ⟨hsx, hmasks⟩⟩, hlive, hpending⟩, hfl⟩, hrdx⟩, ⟨hsp, hinit⟩⟩, hpush⟩
  rw [List.all_eq_true] at hregs hivs htns hdiffs hsums hscaled hsx hmasks hlive hpending
  refine
    { memWf := hs.memWf
      regVals := fun r => by
        have hr := hregs r (Reg.mem_all r)
        simp only [Bool.and_eq_true, beq_iff_eq] at hr
        rw [hr.1]; exact hs.regVals r
      regCaps := fun r => by
        have hr := hregs r (Reg.mem_all r)
        simp only [Bool.and_eq_true] at hr
        exact capSubsumed_sound hr.2 (hs.regCaps r)
      intervals := fun p hp =>
        Interval.subsumedBy_sound (hivs p hp) (hs.getInterval_sound (applyRen ren p.1))
      tnums := fun p hp =>
        Tnum.subsumedBy_sound (htns p hp) (hs.getTnum_sound (applyRen ren p.1))
      diffs := fun e he => by
        unfold DiffEdge.holds
        exact edgeLe_sound env _ _ _ src.diffs hs.diffs (hdiffs e he)
      sums := fun se hse => by
        have hany := hsums se hse
        rw [List.any_eq_true] at hany
        rcases hany with ⟨s2, hs2mem, hs2eq⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hs2eq
        rcases hs2eq with ⟨⟨ha, hb⟩, hsm⟩
        have h := hs.sums s2 hs2mem
        rwa [ha, hb, hsm] at h
      scaledBy := fun p hp => by
        obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp (hscaled p hp)
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at eq
        obtain ⟨k, hk, val⟩ := hs.scaledBy q hq
        rw [eq.1.1.1, eq.1.1.2, eq.1.2] at val
        exact ⟨k, Nat.le_trans hk eq.2, val⟩
      maskPrefixes := fun p hp => hs.maskPrefixes _ (of_decide_eq_true (hmasks p hp))
      sext32 := fun v hv => hs.sext32 _ (List.contains_iff_mem.mp (hsx v hv))
      pending := fun id h => hs.pending id (List.contains_iff_mem.mp (hpending id h))
      liveRegs := fun rid hrid => by
        have hc := hlive rid hrid
        simp only [List.contains_eq_mem, decide_eq_true_eq] at hc
        exact hs.liveRegs rid hc
      flags := by
        cases hfT : tgt.flags with
        | none => trivial
        | cmpVals wT aT bT =>
            cases hfS : src.flags with
            | cmpVals wS aS bS =>
                simp only [hfT, hfS, flagSubsumed, Bool.and_eq_true, beq_iff_eq] at hfl
                rcases hfl with ⟨⟨hw, ha⟩, hb⟩
                subst hw
                have h := hs.flags; simp only [hfS, FlagFact.holds] at h
                simp only [FlagFact.holds, ha, hb]; exact h
            | _ => simp [hfT, hfS, flagSubsumed] at hfl
        | cmpImm wT aT immT =>
            cases hfS : src.flags with
            | cmpImm wS aS immS =>
                simp only [hfT, hfS, flagSubsumed, Bool.and_eq_true, beq_iff_eq] at hfl
                rcases hfl with ⟨⟨hw, ha⟩, hi⟩
                subst hw; subst hi
                have h := hs.flags; simp only [hfS, FlagFact.holds] at h
                simp only [FlagFact.holds, ha]; exact h
            | _ => simp [hfT, hfS, flagSubsumed] at hfl
        | testSelf wT aT =>
            cases hfS : src.flags with
            | testSelf wS aS =>
                simp only [hfT, hfS, flagSubsumed, Bool.and_eq_true, beq_iff_eq] at hfl
                rcases hfl with ⟨hw, ha⟩
                subst hw
                have h := hs.flags; simp only [hfS, FlagFact.holds] at h
                simp only [FlagFact.holds, ha]; exact h
            | _ => simp [hfT, hfS, flagSubsumed] at hfl
      rdxSignExt := by
        cases hopt : tgt.rdxSignExt with
        | none => trivial
        | some w =>
            simp only [hopt, beq_iff_eq] at hrdx
            have h := hs.rdxSignExt
            rw [hrdx] at h; exact h
      spDelta := by
        simp only [beq_iff_eq] at hsp
        rw [← hsp]; exact hs.spDelta
      initialized := by
        simp only [beq_iff_eq, decide_eq_true_eq] at hsp hinit
        intro k lo hi
        exact hs.initialized k (by omega) (by omega)
      slots := slotsSubsumed_sound hpush.1 hs.slots
      saved := fun r hr => by
        rw [eq_of_beq (List.all_eq_true.mp hpush.2 r hr)]
        exact hs.saved r hr }

/-- A derived successor invariant is the postcondition itself, so it carries
    no join obligation. Any other successor needs the full subsumption check. -/
def subsumes (src tgt : AbsState) (ren : List (ValId × ValId)) : Bool :=
  src.same tgt || subsumesRen src tgt ren

theorem subsumes_refl (a : AbsState) (ren : List (ValId × ValId)) : subsumes a a ren = true := by
  simp [subsumes, AbsState.same_iff.mpr]

theorem subsumes_sound {maxRid globals s src tgt ren env}
    (hsub : subsumes src tgt ren = true) (hs : Satisfies maxRid globals s src env) :
    ∃ env', Satisfies maxRid globals s tgt env' := by
  rcases Bool.or_eq_true_iff.mp hsub with same | join
  · exact ⟨env, AbsState.same_iff.mp same ▸ hs⟩
  · exact ⟨_, subsumesRen_sound join hs⟩

/-! ## 5. Memory Access, Division, Call, and Transfer Checking -/

/-- A fixed-size layout or global can be indexed. Check the entire range
    of possible starts, including both endpoints of the index interval. -/
def checkFixedAccess (a : AbsState) (index : Option Reg) (scale disp n size : Nat)
    (fields : FieldSpans) (wr : Bool) : Bool :=
  match index with
  | none => decide (disp + n ≤ size) && (!wr || rawWriteOK fields disp (disp + n))
  | some ix =>
    let iv := a.getInterval (a.regVals ix)
    let stop := iv.hi.toNat * scale + disp + n
    decide (scale < 2^64) && decide (stop ≤ size) &&
      (!wr || rawWriteOK fields (iv.lo.toNat * scale + disp) stop)

theorem checkFixedAccess_sound {maxRid globals s a env index scale disp n size wr rid r}
    (hs : Satisfies maxRid globals s a env)
    (hr : s.mem.regions rid = some r) (ha : r.alive = true) (hnf : r.inFlight = false)
    (hw : wr = false ∨ r.writable = true) (hnw : r.base.toNat + r.len < 2^64) (hlen : size ≤ r.len)
    (h : checkFixedAccess a index scale disp n size r.fields wr = true) :
    let offset := match (generalizing := false) index with
      | some ix => s.regs.get ix * BitVec.ofNat 64 scale
      | none => 0#64
    s.mem.canAccess rid (r.base + offset + BitVec.ofInt 64 (Int.ofNat disp)) n wr = true := by
  cases index <;> simp only [checkFixedAccess, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h ⊢
  case none =>
    exact ptrAccessNoIdx_sound s.mem rid r hr ha hnf hw hnw disp n (Nat.le_trans h.1 hlen) h.2
  case some ix =>
    rw [hs.regVals ix]
    have iv := hs.getInterval_sound (a.regVals ix)
    have hlo := Nat.mul_le_mul_right scale (BitVec.le_def.mp iv.1)
    have hhi := Nat.mul_le_mul_right scale (BitVec.le_def.mp iv.2)
    refine ptrAccess_sound s.mem rid r hr ha hnf hw hnw disp n _ scale (by omega) h.1.1 ?_
    exact h.2.imp_right fun ok => rawWriteOK_mono ok (by omega) (by omega)

def checkSlack (a : AbsState) (idx len needed : Nat) : Bool :=
  decide ((a.getInterval idx).hi.toNat + needed ≤ (a.getInterval len).lo.toNat) ||
    edgeLe idx len needed a.diffs ||
    a.diffs.any (fun e => e.lhs == idx && decide (needed ≤ e.offset) &&
      decide ((a.getInterval e.rhs).hi ≤ (a.getInterval len).lo)) ||
    a.diffs.any (fun e => e.rhs == len &&
      decide ((a.getInterval idx).hi.toNat + needed ≤ (a.getInterval e.lhs).lo.toNat + e.offset))

theorem checkSlack_sound {maxRid globals s a env idx len needed}
    (hs : Satisfies maxRid globals s a env) (h : checkSlack a idx len needed = true) :
    (env idx).toNat + needed ≤ (env len).toNat := by
  simp only [checkSlack, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((hi | hd) | edge) | lower
  · have := BitVec.le_def.mp (hs.getInterval_sound idx).2
    have := BitVec.le_def.mp (hs.getInterval_sound len).1
    omega
  · exact edgeLe_sound env _ _ _ _ hs.diffs hd

  · obtain ⟨e, he, ok⟩ := List.any_eq_true.mp edge
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    have hd := hs.diffs e he
    unfold DiffEdge.holds at hd
    rw [ok.1.1] at hd
    have := BitVec.le_def.mp (BitVec.le_trans (hs.getInterval_sound e.rhs).2
      (BitVec.le_trans ok.2 (hs.getInterval_sound len).1))
    omega

  · obtain ⟨e, he, ok⟩ := List.any_eq_true.mp lower
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    have hd := hs.diffs e he
    unfold DiffEdge.holds at hd
    rw [ok.1] at hd
    have := BitVec.le_def.mp (hs.getInterval_sound e.lhs).1
    have := BitVec.le_def.mp (hs.getInterval_sound idx).2
    omega

/-- Check if a `MemOp` access (`isWrite = false` load, `true` store) is provably safe. -/
def checkAccessBytes (maxRid : Nat) (globals : List GlobalSpec) (abs : AbsState)
    (memOp : MemOp) (isWrite : Bool) (accBytes : Nat) : Bool :=
  if memOp.disp < 0 then false
  else
    let dispNat := memOp.disp.toNat
    match memOp.global with
    | some gid =>
        match memOp.base with
        | some _ => false
        | none =>
            match globals.find? (fun g => g.rid == gid) with
            | none => false
            | some g =>
                decide (gid < maxRid) && abs.liveRegs.contains gid && (!isWrite || g.writable) &&
                checkFixedAccess abs memOp.index memOp.scale dispNat accBytes g.size g.fields isWrite
    | none =>
        match memOp.base with
        | none => false
        | some baseReg =>
            match abs.regCaps baseReg with
            | .scalar | .rawPtr | .optPtr _ _ _ _ => false
            | .ptrRegion rid minB wr fields =>
                decide (rid < maxRid) && abs.liveRegs.contains rid && (!isWrite || wr) &&
                checkFixedAccess abs memOp.index memOp.scale dispNat accBytes minB fields isWrite
            | .sliceRegion rid lenVal es wr =>
                decide (rid < maxRid) && decide (es ≥ 1) && decide (es < 2^64) &&
                abs.liveRegs.contains rid && (!isWrite || wr) &&
                let needed := (dispNat + accBytes + es - 1) / es
                match memOp.index with
                | none =>
                    decide (needed ≤ (abs.getInterval lenVal).lo.toNat)
                | some ix =>
                    (memOp.scale == es && checkSlack abs (abs.regVals ix) lenVal needed) ||
                    (memOp.scale == 1 && decide (dispNat + accBytes ≤ es) &&
                      abs.scaledBy.any (fun p => p.scaled == abs.regVals ix &&
                        p.stride == es && decide (p.extra + dispNat + accBytes ≤ es) && checkSlack abs p.idx lenVal 1))

theorem checkAccessBytes_sound {maxRid globals s abs env memOp isWrite accBytes}
    (hs : Satisfies maxRid globals s abs env)
    (hchk : checkAccessBytes maxRid globals abs memOp isWrite accBytes = true) :
    (findValidRegion s.mem (evalMemAddr s.regs s.mem memOp) accBytes isWrite maxRid).isSome = true := by
  unfold checkAccessBytes at hchk
  split at hchk
  · simp at hchk
  · rename_i hdisp_not_neg
    have hdisp_eq : BitVec.ofInt 64 memOp.disp = BitVec.ofInt 64 (Int.ofNat memOp.disp.toNat) := by
      congr 1; rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg (Int.not_lt.mp hdisp_not_neg)]
    cases hglob : memOp.global with
    | some gid =>
        simp only [hglob] at hchk
        cases hbase : memOp.base with
        | some _ => simp [hbase] at hchk
        | none =>
            simp only [hbase] at hchk
            cases hgf : globals.find? (fun g => g.rid == gid) with
            | none => simp [hgf] at hchk
            | some g =>
                simp only [hgf, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem,
                  Bool.or_eq_true, Bool.not_eq_true'] at hchk
                rcases hchk with ⟨⟨⟨hlt, hlive⟩, hwr⟩, hidxChk⟩
                have hgmem := List.mem_of_find?_eq_some hgf
                have hgid : g.rid = gid := by simpa using List.find?_some hgf
                have ⟨_, r, hr_reg, hr_alive, hr_len, hr_nw, hr_wr, _, hf⟩ := hs.memWf.2 g hgmem
                rw [hgid] at hr_reg
                have ⟨_, r', hr'_reg, _, hr'_nf, _⟩ := hs.liveRegs gid hlive
                rw [hr_reg] at hr'_reg; cases hr'_reg
                have hwr_prop : isWrite = false ∨ r.writable = true := by
                  rcases hwr with h | h
                  · exact Or.inl h
                  · exact Or.inr (hr_wr h)
                apply findValidRegion_isSome hlt
                unfold evalMemAddr
                simp only [hglob, hr_reg, hdisp_eq]
                rw [← hf] at hidxChk
                have access := checkFixedAccess_sound hs hr_reg hr_alive hr'_nf hwr_prop hr_nw hr_len hidxChk
                exact access
    | none =>
        simp only [hglob] at hchk
        cases hbase : memOp.base with
        | none => simp [hbase] at hchk
        | some baseReg =>
            simp only [hbase] at hchk
            have hcap := hs.regCaps baseReg
            cases hrc : abs.regCaps baseReg with
            | scalar | rawPtr | optPtr _ _ _ _ => simp [hrc] at hchk
            | ptrRegion rid minB wr fields =>
                simp only [hrc, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem,
                  Bool.or_eq_true, Bool.not_eq_true'] at hchk
                rw [hrc] at hcap
                rcases hchk with ⟨⟨⟨hlt, hlive⟩, hwr⟩, hidxChk⟩
                rcases hcap with ⟨_, r, hr_reg, hr_alive, hr_base, hr_min, hr_nw, hr_wr, hf⟩
                have ⟨_, r', hr'_reg, _, hr'_nf, _⟩ := hs.liveRegs rid hlive
                rw [hr_reg] at hr'_reg; cases hr'_reg
                have hwr_prop : isWrite = false ∨ r.writable = true := by
                  rcases hwr with h | h
                  · exact Or.inl h
                  · exact Or.inr (hr_wr h)
                apply findValidRegion_isSome hlt
                unfold evalMemAddr
                simp only [hglob, hbase, hr_base, hdisp_eq]
                rw [← hf] at hidxChk
                have access := checkFixedAccess_sound hs hr_reg hr_alive hr'_nf hwr_prop hr_nw hr_min hidxChk
                exact access
            | sliceRegion rid lenVal es wr =>
                simp only [hrc, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem,
                  Bool.or_eq_true, Bool.not_eq_true'] at hchk
                rw [hrc] at hcap
                rcases hchk with ⟨⟨⟨⟨⟨hlt, hes1⟩, heslt⟩, hlive⟩, hwr⟩, hidxChk⟩
                rcases hcap with ⟨_, _, _, r, hr_reg, hr_alive, hr_base, hr_len, hr_nw, hr_wr, hf⟩
                have ⟨_, r', hr'_reg, _, hr'_nf, _⟩ := hs.liveRegs rid hlive
                rw [hr_reg] at hr'_reg; cases hr'_reg
                have hwr_prop : isWrite = false ∨ r.writable = true := by
                  rcases hwr with h | h
                  · exact Or.inl h
                  · exact Or.inr (hr_wr h)
                apply findValidRegion_isSome hlt
                unfold evalMemAddr
                simp only [hglob, hbase, hr_base, hdisp_eq]
                cases hix : memOp.index with
                | none =>
                    simp only [hix, decide_eq_true_eq] at hidxChk ⊢
                    have hlen_iv := hs.getInterval_sound lenVal
                    have hlo : (abs.getInterval lenVal).lo.toNat ≤ (env lenVal).toNat := BitVec.le_def.mp hlen_iv.1
                    exact sliceAccessNoIdx_sound s.mem rid r hr_reg hr_alive hr'_nf hwr_prop hr_nw hf
                      es (env lenVal).toNat memOp.disp.toNat accBytes hes1 heslt hr_len (by omega)
                | some ix =>
                    simp only [hix, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hidxChk ⊢
                    rw [hs.regVals ix]
                    rcases hidxChk with ⟨hscale, slack⟩ | ⟨⟨hscale, fit⟩, scaled⟩
                    · rw [hscale]
                      exact sliceAccess_sound s.mem rid r hr_reg hr_alive hr'_nf hwr_prop hf hr_nw
                        es (env lenVal).toNat memOp.disp.toNat accBytes _ hes1 heslt hr_len
                        (checkSlack_sound hs slack)
                    · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at scaled
                      obtain ⟨p, hp, ⟨⟨hval, hstride⟩, fit⟩, slack⟩ := scaled
                      rw [hscale, ← hval]
                      rw [← hstride] at fit hr_len
                      have bound := ScaledBy.inBounds (hs.scaledBy p hp) (checkSlack_sound hs slack) fit
                        (by omega)
                      exact ptrAccess_sound s.mem rid r hr_reg hr_alive hr'_nf hwr_prop hr_nw
                        memOp.disp.toNat accBytes _ 1 (by omega) (by decide)
                        (Or.inr (by simp [hf, rawWriteOK]))

def checkMemAccess (maxRid : Nat) (globals : List GlobalSpec) (abs : AbsState)
    (m : MemOp) (wr : Bool) : Bool :=
  checkAccessBytes maxRid globals abs m wr m.width.bytes

theorem checkMemAccess_sound {maxRid globals s abs env memOp isWrite}
    (hs : Satisfies maxRid globals s abs env)
    (hchk : checkMemAccess maxRid globals abs memOp isWrite = true) :
    (findValidRegion s.mem (evalMemAddr s.regs s.mem memOp) memOp.width.bytes isWrite maxRid).isSome = true :=
  checkAccessBytes_sound hs hchk

def regionOf : RegCap → Option RegionId
  | .scalar | .rawPtr => none
  | .optPtr rid .. | .ptrRegion rid .. | .sliceRegion rid .. => some rid

/-- Calls return their borrows. The linker checks retained globals separately. -/
def callLive (a : AbsState) (_io : Bool) (_args : List CallArgCheck) : List RegionId :=
  a.liveRegs

def callPending (a : AbsState) (_io : Bool) (_args : List CallArgCheck) : List RegionId :=
  a.pending

/-- Mutable pointers must retain the same field protections at a call.
    A mutable byte slice cannot reinterpret a protected record. -/
def checkCallArg (maxRid : Nat) (abs : AbsState) (chk : CallArgCheck) : Bool :=
  match chk with
  | .scalar => true
  | .ptrRegion r minB wr fs =>
      match abs.regCaps r with
      | .ptrRegion rid b w fields =>
          decide (rid < maxRid) && abs.liveRegs.contains rid && decide (minB ≤ b) &&
            (!wr || (w && decide (fields = fs)))
      | .sliceRegion rid _ _ w =>
          decide (rid < maxRid) && abs.liveRegs.contains rid && (minB == 0) &&
            (!wr || (w && decide ([] = fs)))
      | _ => false
  | .sliceRegion pr lr es wr =>
      match abs.regCaps pr with
      | .sliceRegion rid lenV es' w =>
          decide (rid < maxRid) && abs.liveRegs.contains rid && (es' == es) && (!wr || w) &&
          (lenV == abs.regVals lr || proveDiffLe (abs.regVals lr) lenV 0 abs.diffs)
      | .ptrRegion rid minB w fields =>
          decide (rid < maxRid) && abs.liveRegs.contains rid && (!wr || (w && decide (fields = []))) &&
          decide ((abs.getInterval (abs.regVals lr)).hi.toNat * es ≤ minB)
      | _ => false

theorem canBorrow_sound {maxRid globals s abs env rid reg addr n wr fs}
    (hs : Satisfies maxRid globals s abs env) (live : rid ∈ abs.liveRegs)
    (hr : s.mem.regions rid = some reg) (base : addr = reg.base) (fit : n ≤ reg.len)
    (perm : wr = false ∨ (reg.writable = true ∧ reg.fields = fs)) :
    s.mem.canBorrow maxRid addr n wr fs = true := by
  obtain ⟨hlt, r, hr', ha, hnf, hnw⟩ := hs.liveRegs rid live
  rw [hr] at hr'; cases hr'
  refine List.any_eq_true.mpr ⟨rid, List.mem_range.mpr hlt, ?_⟩
  simp only [hr, ha, hnf, base, fit, hnw, Bool.not_false, beq_self_eq_true, decide_true,
    Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq]
  exact perm

theorem checkCallArg_sound {maxRid globals s abs env chk}
    (hs : Satisfies maxRid globals s abs env)
    (hchk : checkCallArg maxRid abs chk = true) :
    chk.holds s.mem maxRid s.regs = true := by
  cases chk with
  | scalar => rfl
  | ptrRegion r minB wr fs =>
      have hcap := hs.regCaps r
      cases hrc : abs.regCaps r <;> rw [hrc] at hcap <;>
        simp only [checkCallArg, hrc, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
          beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.false_eq_true] at hchk
      case ptrRegion =>
          obtain ⟨⟨⟨_, live⟩, hmin⟩, perm⟩ := hchk
          obtain ⟨_, reg, hr, _, hb, hl, _, hw, hf⟩ := hcap
          exact canBorrow_sound hs live hr hb (Nat.le_trans hmin hl)
            (perm.imp_right fun h => ⟨hw h.1, hf.trans h.2⟩)
      case sliceRegion =>
          obtain ⟨⟨⟨_, live⟩, rfl⟩, perm⟩ := hchk
          obtain ⟨_, _, _, reg, hr, _, hb, _, _, hw, hf⟩ := hcap
          exact canBorrow_sound hs live hr hb (Nat.zero_le _)
            (perm.imp_right fun h => ⟨hw h.1, hf.trans h.2⟩)
  | sliceRegion pr lr es wr =>
      have hcap := hs.regCaps pr
      cases hrc : abs.regCaps pr <;> rw [hrc] at hcap <;>
        simp only [checkCallArg, hrc, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
          beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.false_eq_true] at hchk
      case sliceRegion rid lenV es' w =>
          obtain ⟨⟨⟨⟨_, live⟩, rfl⟩, perm⟩, hlen⟩ := hchk
          obtain ⟨_, _, _, reg, hr, _, hb, hl, _, hw, hf⟩ := hcap
          refine canBorrow_sound hs live hr hb ?_ (perm.imp_right fun h => ⟨hw h, hf⟩)
          rw [hl, hs.regVals lr]
          apply Nat.mul_le_mul_right
          rcases hlen with heq | hd
          · rw [heq]; exact Nat.le_refl _
          · exact proveDiffLe_sound env _ _ _ _ hs.diffs hd
      case ptrRegion =>
          obtain ⟨⟨⟨_, live⟩, perm⟩, hfit⟩ := hchk
          obtain ⟨_, reg, hr, _, hb, hl, _, hw, hf⟩ := hcap
          refine canBorrow_sound hs live hr hb ?_ (perm.imp_right fun h => ⟨hw h.1, hf.trans h.2⟩)
          rw [hs.regVals lr]
          exact Nat.le_trans (Nat.mul_le_mul_right _ (BitVec.le_def.mp (hs.getInterval_sound _).2)) (Nat.le_trans hfit hl)

/-! ## 6. Abstract Post-State Transfer & Branch Refinement -/

/-- Helper to write a fresh value `newVid = abs.nextVal` into `dst` with given `iv`, `tn`, `cap`. -/
def AbsState.writeFresh (abs : AbsState) (dst : Reg) (iv : Interval) (tn : Tnum)
    (cap : RegCap := .scalar) (keepFlags : Bool := true) : AbsState :=
  { abs with
    regVals    := fun r => if r == dst then abs.nextVal else abs.regVals r
    regCaps    := fun r => if r == dst then cap else abs.regCaps r
    intervals  := (abs.nextVal, iv) :: abs.intervals
    tnums      := (abs.nextVal, tn) :: abs.tnums
    flags      := if keepFlags then abs.flags else .none
    rdxSignExt := if dst == .rax || dst == .rdx then none else abs.rdxSignExt
    nextVal    := abs.nextVal + 1 }

/-- Helper to copy an existing `ValId` and `RegCap` into `dst` (e.g., 64-bit `mov dst, src`). -/
def AbsState.copyReg (abs : AbsState) (dst : Reg) (vid : ValId) (cap : RegCap) : AbsState :=
  { abs with
    regVals    := fun r => if r == dst then vid else abs.regVals r
    regCaps    := fun r => if r == dst then cap else abs.regCaps r
    rdxSignExt := if dst == .rax || dst == .rdx then none else abs.rdxSignExt }

/-- A full register or slot copy preserves the value ID and its capability. -/
theorem copyReg_sound {maxRid globals s abs env dst v vid cap}
    (hs : Satisfies maxRid globals s abs env)
    (hv : v = env vid) (hc : CapValid maxRid s.mem env v cap) :
    Satisfies maxRid globals { s with pc := s.pc + 1, regs := s.regs.write dst .w64 v }
      (abs.copyReg dst vid cap) env := by
  refine { hs with regVals := ?_, regCaps := ?_, rdxSignExt := ?_ }
  · intro r
    by_cases h : r = dst <;> simp [AbsState.copyReg, RegFile.write, RegFile.set, writeBits, h, hv, hs.regVals]
  · intro r
    by_cases h : r = dst
    · subst r; simpa [AbsState.copyReg, RegFile.write, RegFile.set, writeBits] using hc
    · simpa [AbsState.copyReg, RegFile.write, RegFile.set, h] using hs.regCaps r
  · unfold AbsState.copyReg
    by_cases hd : (dst == .rax || dst == .rdx) = true
    · simp [hd, RdxSignExtHolds]
    · have hne1 : Reg.rax ≠ dst := fun h => by subst h; simp at hd
      have hne2 : Reg.rdx ≠ dst := fun h => by subst h; simp at hd
      have h := hs.rdxSignExt
      cases ho : abs.rdxSignExt with
      | none => simp [hd, RdxSignExtHolds]
      | some w => rw [ho] at h; cases w <;>
          simp [hd, RdxSignExtHolds, RegFile.write, RegFile.set, hne1, hne2] at h ⊢ <;> exact h

/-- Helper lemma: updating `env` at a fresh `v = abs.nextVal` preserves all old facts when `abs.wf = true`! -/
theorem env_upd_old {env : ValId → BitVec 64} {n x : ValId} {v : BitVec 64} (hlt : x < n) :
    (if (x == n) = true then v else env x) = env x := by
  have hne : (x == n) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
  simp [hne]

/-- A fresh write preserves well-formedness if the new capability's value IDs are in scope. -/
theorem writeFresh_preserves_wf (abs : AbsState) (dst : Reg) (iv : Interval) (tn : Tnum)
    (keepFlags : Bool) (hwf : abs.wf = true) {cap : RegCap}
    (hcap : cap.valsLt (abs.nextVal + 1) = true) :
    (abs.writeFresh dst iv tn cap keepFlags).wf = true := by
  unfold AbsState.wf at hwf ⊢
  unfold AbsState.writeFresh
  simp only [Bool.and_eq_true, List.all_eq_true] at hwf ⊢
  rcases hwf with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨⟨h5, hscaled⟩, ⟨hsx, hmasks⟩⟩⟩, h6⟩, h7⟩
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro r' hr'
    by_cases heq : r' = dst
    · subst heq; simp [hcap]
    · have hne : (r' == dst) = false := beq_false_of_ne heq
      have h := h1 r' hr'; simp only [decide_eq_true_eq] at h
      simp only [hne, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      refine ⟨Nat.lt_succ_of_lt h.1, ?_⟩
      cases hcap : abs.regCaps r' with
      | scalar | rawPtr | optPtr _ _ _ _ | ptrRegion _ _ _ _ => rfl
      | sliceRegion _ lv _ _ =>
          rw [hcap] at h; simp only [RegCap.valsLt, decide_eq_true_eq] at h ⊢
          exact Nat.lt_succ_of_lt h.2
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · simp
    · have h := h2 p hm; simp only [decide_eq_true_eq] at h ⊢; exact Nat.lt_succ_of_lt h
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · simp
    · have h := h3 p hm; simp only [decide_eq_true_eq] at h ⊢; exact Nat.lt_succ_of_lt h
  · intro e he
    have h := h4 e he; simp only [decide_eq_true_eq] at h ⊢
    exact ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro se hse
      have h := h5 se hse; simp only [decide_eq_true_eq] at h ⊢
      exact ⟨⟨Nat.lt_succ_of_lt h.1.1, Nat.lt_succ_of_lt h.1.2⟩, Nat.lt_succ_of_lt h.2⟩
    · intro p hp
      have h := hscaled p hp
      simp only [decide_eq_true_eq] at h ⊢
      exact ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2⟩
    · constructor
      · intro v hv
        exact decide_eq_true (Nat.lt_succ_of_lt (of_decide_eq_true (hsx v hv)))
      · intro p hp
        have h := of_decide_eq_true (hmasks p hp)
        exact decide_eq_true ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2⟩
  · cases keepFlags with
    | false => rfl
    | true =>
        simp only [↓reduceIte]
        cases hf : abs.flags with
        | none => rfl
        | cmpVals _ a b =>
            rw [hf] at h6; simp only [FlagFact.valsLt, Bool.and_eq_true, decide_eq_true_eq] at h6 ⊢
            exact ⟨Nat.lt_succ_of_lt h6.1, Nat.lt_succ_of_lt h6.2⟩
        | cmpImm _ a _ =>
            rw [hf] at h6; simp only [FlagFact.valsLt, decide_eq_true_eq] at h6 ⊢
            exact Nat.lt_succ_of_lt h6
        | testSelf _ a =>
            rw [hf] at h6; simp only [FlagFact.valsLt, decide_eq_true_eq] at h6 ⊢
            exact Nat.lt_succ_of_lt h6
  · refine ⟨by have hmin : 16 ≤ abs.nextVal := of_decide_eq_true h7.1; exact decide_eq_true (show 16 ≤ abs.nextVal + 1 from Nat.le.step hmin), ?_⟩
    intro p hp
    have h := h7.2 p hp; simp only [decide_eq_true_eq] at h ⊢
    refine ⟨Nat.lt_succ_of_lt h.1, ?_⟩
    cases hcap : p.cap with
    | scalar | rawPtr | optPtr _ _ _ _ | ptrRegion _ _ _ _ => rfl
    | sliceRegion _ lv _ _ =>
        rw [hcap] at h; simp only [RegCap.valsLt, decide_eq_true_eq] at h ⊢
        exact Nat.lt_succ_of_lt h.2

theorem CapValid_spDelta {maxRid m sp' env val cap}
    (hc : CapValid maxRid m env val cap) :
    CapValid maxRid { m with spDelta := sp' } env val cap := by
  cases cap <;> exact hc

theorem CapValid_env_upd {maxRid m env n val cap v}
    (hlt : cap.valsLt n = true) (hc : CapValid maxRid m env val cap) :
    CapValid maxRid m (fun k => if k == n then v else env k) val cap := by
  cases cap with
  | scalar | rawPtr => trivial
  | optPtr _ _ _ _ | ptrRegion _ _ _ _ => exact hc
  | sliceRegion rid lv es wr =>
      simp only [RegCap.valsLt, decide_eq_true_eq] at hlt
      rcases hc with ⟨h1, h2, h3, r, h4, h5, h6, h7, h8, h9⟩
      refine ⟨h1, h2, h3, r, h4, h5, h6, ?_, h8, h9⟩
      dsimp only; rw [env_upd_old hlt]; exact h7

theorem SlotsValid_env_upd {maxRid m env n v stk ps}
    (hall : ps.all (fun p : Slot => decide (p.vid < n) && p.cap.valsLt n) = true)
    (hs : SlotsValid maxRid m env stk ps) :
    SlotsValid maxRid m (fun k => if k == n then v else env k) stk ps := by
  intro p hp
  have h := List.all_eq_true.mp hall p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  dsimp only
  rw [env_upd_old h.1]
  exact ⟨(hs p hp).1, CapValid_env_upd h.2 (hs p hp).2⟩

theorem FlagFact_env_upd {f : FlagFact} {fl : Flags} {env : ValId → BitVec 64} {n : ValId} {v : BitVec 64}
    (hlt : f.valsLt n = true) (hf : f.holds fl env) :
    f.holds fl (fun k => if k == n then v else env k) := by
  cases f with
  | none => trivial
  | cmpVals w a b =>
      simp only [FlagFact.valsLt, Bool.and_eq_true, decide_eq_true_eq] at hlt
      simp only [FlagFact.holds] at hf ⊢
      rw [env_upd_old hlt.1, env_upd_old hlt.2]; exact hf
  | cmpImm w a imm =>
      simp only [FlagFact.valsLt, decide_eq_true_eq] at hlt
      simp only [FlagFact.holds] at hf ⊢
      rw [env_upd_old hlt]; exact hf
  | testSelf w a =>
      simp only [FlagFact.valsLt, decide_eq_true_eq] at hlt
      simp only [FlagFact.holds] at hf ⊢
      rw [env_upd_old hlt]; exact hf

/-- Soundness of `AbsState.writeFresh` for ANY register update writing `newVal` into `dst`. -/
theorem writeFresh_sound {maxRid globals s abs env dst newVal iv tn cap keepFlags newFlags}
    (hwf : abs.wf = true)
    (hs : Satisfies maxRid globals s abs env)
    (hiv : iv.contains newVal)
    (htn : tn.contains newVal)
    (hcap : CapValid maxRid s.mem (fun k => if k == abs.nextVal then newVal else env k) newVal cap)
    (hfl : keepFlags = true → newFlags = s.flags) :
    let env' := fun k => if k == abs.nextVal then newVal else env k
    Satisfies maxRid globals
      { s with pc := s.pc + 1, regs := s.regs.set dst newVal, flags := newFlags }
      (abs.writeFresh dst iv tn cap keepFlags) env' := by
  intro env'
  unfold AbsState.wf at hwf
  simp only [Bool.and_eq_true] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨hregs, hivs⟩, htns⟩, hdiffs⟩, ⟨⟨hsums, hscaled⟩, ⟨hsx, hmasks⟩⟩⟩, hflagsLt⟩, hpushLt⟩
  rw [List.all_eq_true] at hregs hivs htns hdiffs hsums hscaled hsx hmasks
  refine
    { memWf := hs.memWf
      regVals := fun r => by
        unfold AbsState.writeFresh RegFile.set
        by_cases hr : r = dst
        · subst hr; simp [env']
        · have hne : (r == dst) = false := beq_false_of_ne hr
          have hlt := hregs r (Reg.mem_all r)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
          simp only [hr, ↓reduceIte, hne, Bool.false_eq_true, env']
          rw [env_upd_old hlt.1]; exact hs.regVals r
      regCaps := fun r => by
        unfold AbsState.writeFresh RegFile.set
        by_cases hr : r = dst
        · subst hr; simpa [env'] using hcap
        · have hne : (r == dst) = false := beq_false_of_ne hr
          have hlt := hregs r (Reg.mem_all r)
          simp only [Bool.and_eq_true] at hlt
          simp only [hr, ↓reduceIte, hne]
          exact CapValid_env_upd hlt.2 (hs.regCaps r)
      intervals := fun p hp => by
        unfold AbsState.writeFresh at hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · simpa [env'] using hiv
        · have hlt : p.1 < abs.nextVal := by simpa using hivs p hmem
          dsimp only [env']; rw [env_upd_old hlt]; exact hs.intervals p hmem
      tnums := fun p hp => by
        unfold AbsState.writeFresh at hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · simpa [env'] using htn
        · have hlt : p.1 < abs.nextVal := by simpa using htns p hmem
          dsimp only [env']; rw [env_upd_old hlt]; exact hs.tnums p hmem
      diffs := fun e he => by
        have hlt := hdiffs e he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
        unfold DiffEdge.holds
        dsimp only [env']
        rw [env_upd_old hlt.1, env_upd_old hlt.2]; exact hs.diffs e he
      sums := fun se hse => by
        have hlt := hsums se hse
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
        dsimp only [env']
        rw [env_upd_old hlt.1.1, env_upd_old hlt.1.2, env_upd_old hlt.2]; exact hs.sums se hse
      scaledBy := fun p hp => by
        have hlt := hscaled p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
        dsimp only [ScaledBy.holds, env']
        rw [env_upd_old hlt.1, env_upd_old hlt.2]
        exact hs.scaledBy p hp
      maskPrefixes := fun p hp => by
        have h := of_decide_eq_true (hmasks p hp)
        dsimp only [MaskPrefixFact.holds, env']
        rw [env_upd_old h.1, env_upd_old h.2]
        exact hs.maskPrefixes p hp
      sext32 := fun v hv => by
        dsimp only [env']
        rw [env_upd_old (of_decide_eq_true (hsx v hv))]
        exact hs.sext32 v hv
      pending := hs.pending
      liveRegs := hs.liveRegs
      flags := by
        unfold AbsState.writeFresh
        cases keepFlags with
        | false => trivial
        | true =>
            simp only [↓reduceIte]
            rw [hfl rfl]
            exact FlagFact_env_upd hflagsLt hs.flags
      rdxSignExt := by
        unfold AbsState.writeFresh
        by_cases hd : (dst == .rax || dst == .rdx) = true
        · simp [hd, RdxSignExtHolds]
        · simp only [hd]
          have hne_rax : Reg.rax ≠ dst := by
            intro h; subst h; simp at hd
          have hne_rdx : Reg.rdx ≠ dst := by
            intro h; subst h; simp at hd
          have h := hs.rdxSignExt
          cases hopt : abs.rdxSignExt with
          | none => trivial
          | some w =>
              rw [hopt] at h
              cases w <;> simp [RdxSignExtHolds, RegFile.set, hne_rax, hne_rdx] at h ⊢ <;> exact h
      spDelta := hs.spDelta, initialized := hs.initialized
      slots := SlotsValid_env_upd hpushLt.2 hs.slots
      saved := fun r hr => by
        have hmin := of_decide_eq_true hpushLt.1
        have hsmall : r.toNat < 16 := by cases r <;> decide
        dsimp only [env']
        rw [env_upd_old (Nat.lt_of_lt_of_le hsmall hmin)]
        exact hs.saved r hr }

def Cond.neg : Cond → Cond
  | .sign => .notSign | .notSign => .sign
  | .eq  => .ne  | .ne  => .eq
  | .ltU => .geU | .geU => .ltU
  | .gtU => .leU | .leU => .gtU
  | .ltS => .geS | .geS => .ltS
  | .gtS => .leS | .leS => .gtS

/-- Refine an `AbsState` along a branch condition (`taken = true` or `false`). -/
def nonNullCap (abs : AbsState) (v : ValId) (r : Reg) : RegCap :=
  match abs.regCaps r with
  | .optPtr rid n wr fields => if abs.regVals r == v then .ptrRegion rid n wr fields else .optPtr rid n wr fields
  | cap => cap

theorem nonNullCap_sound {maxRid globals s abs env v}
    (hs : Satisfies maxRid globals s abs env) (hn : env v ≠ 0#64) (r : Reg) :
    CapValid maxRid s.mem env (s.regs.get r) (nonNullCap abs v r) := by
  have hc := hs.regCaps r
  unfold nonNullCap
  cases he : abs.regCaps r <;> rw [he] at hc
  case optPtr =>
    by_cases h : abs.regVals r = v
    · simp only [h, beq_self_eq_true, ↓reduceIte]
      exact hc (by rw [hs.regVals, h]; exact hn)
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]
      exact hc
  all_goals exact hc

private def refineSignedVals (abs : AbsState) (w : Width) (x y : ValId) (strict : Bool) : AbsState :=
  let a := abs.getInterval x
  let b := abs.getInterval y
  let pair := Interval.signedPair w a b strict
  { abs with
    intervals := (x, pair.1) :: (y, pair.2) :: abs.intervals
    diffs := if Interval.sameSign w a b then ⟨x, y, strict.toNat⟩ :: abs.diffs else abs.diffs }

private theorem fits_mask {w : Width} {v : BitVec 64} (h : readBits w v = v) :
    v ≤ w.mask64 := by
  rw [← h]; unfold readBits; bv_decide

private theorem refineSignedVals_sound {maxRid globals s abs env w x y strict}
    (hs : Satisfies maxRid globals s abs env) (hy : readBits w (env y) = env y)
    (h : SignedBelow w (env x) (env y) strict) :
    Satisfies maxRid globals s (refineSignedVals abs w x y strict) env := by
  have pair := Interval.signedPair_sound (hs.getInterval_sound x) (hs.getInterval_sound y)
    (fits_mask hy) h
  unfold refineSignedVals
  refine { hs with intervals := ?_, diffs := ?_ }
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact pair.1
    rcases List.mem_cons.mp hp with rfl | hp
    · exact pair.2.1
    exact hs.intervals p hp
  · intro e he
    dsimp only at he
    split at he
    · rename_i same
      rcases List.mem_cons.mp he with rfl | he
      · exact pair.2.2 same
      exact hs.diffs e he
    exact hs.diffs e he

private theorem addInterval_sound {maxRid globals s abs env v iv}
    (hs : Satisfies maxRid globals s abs env) (h : Interval.contains iv (env v)) :
    Satisfies maxRid globals s { abs with intervals := (v, iv) :: abs.intervals } env := by
  refine { hs with intervals := ?_ }
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h
  exact hs.intervals p hp

def refineCond (abs : AbsState) (cond : Cond) (taken : Bool) : AbsState :=
  let effCond : Cond := if taken then cond else cond.neg
  match abs.flags with
  | .none => abs
  | .cmpVals w lhs rhs =>
      let fits := (w == .w64) ||
        (w == .w32 && (abs.getInterval lhs).fitsInBits .w32 && (abs.getInterval rhs).fitsInBits .w32)
      if !fits then abs
      else match effCond with
      | .ltS => refineSignedVals abs w lhs rhs true
      | .leS => refineSignedVals abs w lhs rhs false
      | .gtS => refineSignedVals abs w rhs lhs true
      | .geS => refineSignedVals abs w rhs lhs false
      | .ltU => { abs with diffs := ⟨lhs, rhs, 1⟩ :: abs.diffs }
      | .leU => { abs with diffs := ⟨lhs, rhs, 0⟩ :: abs.diffs }
      | .geU =>
          -- The fall-through of CMOVB in max(x,k) preserves both the
          -- relation to k and the lower bound needed by division.
          { abs with
            diffs := ⟨rhs, lhs, 0⟩ :: abs.diffs,
            intervals := (lhs, (abs.getInterval lhs).clampGe (abs.getInterval rhs).lo) :: abs.intervals }
      | .gtU => { abs with diffs := ⟨rhs, lhs, 1⟩ :: abs.diffs }
      | .eq  => { abs with diffs := ⟨lhs, rhs, 0⟩ :: ⟨rhs, lhs, 0⟩ :: abs.diffs }
      | _    => abs
  | .cmpImm w lhs raw =>
      let imm := readBits w raw
      let fits := (w == .w64) ||
        (w == .w32 && (abs.getInterval lhs).fitsInBits .w32)
      if !fits then abs
      else
        let iv := abs.getInterval lhs
        match effCond with
        | .ltS =>
            let pair := Interval.signedPair w iv (Interval.singleton imm) true
            { abs with intervals := (lhs, pair.1) :: abs.intervals }
        | .leS =>
            let pair := Interval.signedPair w iv (Interval.singleton imm) false
            { abs with intervals := (lhs, pair.1) :: abs.intervals }
        | .gtS =>
            let pair := Interval.signedPair w (Interval.singleton imm) iv true
            { abs with intervals := (lhs, pair.2) :: abs.intervals }
        | .geS =>
            let pair := Interval.signedPair w (Interval.singleton imm) iv false
            { abs with intervals := (lhs, pair.2) :: abs.intervals }
        | .ltU => { abs with intervals := (lhs, iv.clampLt imm) :: abs.intervals }
        | .leU => { abs with intervals := (lhs, iv.clampLe imm) :: abs.intervals }
        | .geU =>
            let iv' := iv.clampGe imm
            -- SWAR / unrolled loop derivation: if `a + lhs = sum` and `lhs ≥ imm`, then `a + imm ≤ sum`!
            let extraDiffs := abs.sums.filterMap (fun se =>
              if se.b == lhs then some ⟨se.a, se.sum, imm.toNat⟩
              else if se.a == lhs then some ⟨se.b, se.sum, imm.toNat⟩
              else none)
            { abs with intervals := (lhs, iv') :: abs.intervals, diffs := extraDiffs ++ abs.diffs }
        | .gtU =>
            if imm < 0xFFFFFFFFFFFFFFFF#64 then
              let bound := imm + 1#64
              let iv' := iv.clampGe bound
              let extraDiffs := abs.sums.filterMap (fun se =>
                if se.b == lhs then some ⟨se.a, se.sum, bound.toNat⟩
                else if se.a == lhs then some ⟨se.b, se.sum, bound.toNat⟩
                else none)
              { abs with intervals := (lhs, iv') :: abs.intervals, diffs := extraDiffs ++ abs.diffs }
            else abs
        | .eq  =>
            { abs with
              intervals := (lhs, Interval.singleton imm) :: abs.intervals
              tnums := (lhs, Tnum.const imm) :: abs.tnums }
        | .ne  =>
            if imm == 0#64 then { abs with intervals := (lhs, iv.clampGe 1#64) :: abs.intervals }
            else if imm == w.mask64 then { abs with intervals := (lhs, iv.clampLt imm) :: abs.intervals }
            else abs
        | _ => abs
  | .testSelf w v =>
      let fits := (w == .w64) || (w == .w32 && (abs.getInterval v).fitsInBits .w32)
      -- Nonzero low bits imply nonzero full value, but low-bit equality
      -- to zero implies full-width equality only for a known extension.
      if !(fits || effCond == .ne) then abs
      else match effCond with
      | .ne => { abs with regCaps := nonNullCap abs v, intervals := (v, (abs.getInterval v).clampGe 1#64) :: abs.intervals }
      | .eq =>
          { abs with
            intervals := (v, Interval.singleton 0#64) :: abs.intervals
            tnums := (v, Tnum.const 0#64) :: abs.tnums }
      | _ => abs

theorem evalCond_neg (c : Cond) (f : Flags) :
    evalCond c.neg f = !evalCond c f := by
  rcases f with ⟨zf, cf, sf, of⟩
  cases c <;> cases zf <;> cases cf <;> cases sf <;> cases of <;> rfl

theorem cmpFlags_ltU {w : Width} {a b : BitVec 64}
    (ha : readBits w a = a) (hb : readBits w b = b)
    (h : evalCond .ltU (cmpFlags w a b) = true) : a.toNat < b.toNat := by
  unfold evalCond cmpFlags at h
  rw [ha, hb] at h
  simpa using h

theorem cmpFlags_geU {w : Width} {a b : BitVec 64}
    (ha : readBits w a = a) (hb : readBits w b = b)
    (h : evalCond .geU (cmpFlags w a b) = true) : b.toNat ≤ a.toNat := by
  unfold evalCond cmpFlags at h
  rw [ha, hb] at h
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
  omega

theorem cmpFlags_eq {w : Width} {a b : BitVec 64}
    (ha : readBits w a = a) (hb : readBits w b = b)
    (h : evalCond .eq (cmpFlags w a b) = true) : a = b := by
  unfold evalCond cmpFlags at h
  rw [ha, hb] at h
  have ha' : a &&& w.mask64 = a := ha
  have hb' : b &&& w.mask64 = b := hb
  cases w <;> unfold Width.mask64 at ha' hb' h <;> bv_decide

theorem cmpFlags_ne {w : Width} {a b : BitVec 64}
    (ha : readBits w a = a) (hb : readBits w b = b)
    (h : evalCond .ne (cmpFlags w a b) = true) : a ≠ b := by
  intro heq; subst heq
  unfold evalCond cmpFlags at h
  rw [ha] at h
  simp at h

theorem cmpFlags_leU {w : Width} {a b : BitVec 64}
    (ha : readBits w a = a) (hb : readBits w b = b)
    (h : evalCond .leU (cmpFlags w a b) = true) : a.toNat ≤ b.toNat := by
  unfold evalCond cmpFlags at h
  simp only [Bool.or_eq_true] at h
  rcases h with hlt | heq
  · have := cmpFlags_ltU ha hb (by unfold evalCond cmpFlags; exact hlt); omega
  · have := cmpFlags_eq ha hb (by unfold evalCond cmpFlags; exact heq); rw [this]; omega

theorem cmpFlags_gtU {w : Width} {a b : BitVec 64}
    (ha : readBits w a = a) (hb : readBits w b = b)
    (h : evalCond .gtU (cmpFlags w a b) = true) : b.toNat < a.toNat := by
  unfold evalCond cmpFlags at h
  simp only [Bool.and_eq_true] at h
  have hge := cmpFlags_geU ha hb (by unfold evalCond cmpFlags; exact h.1)
  have hne := cmpFlags_ne ha hb (by unfold evalCond cmpFlags; exact h.2)
  have hnat_ne : a.toNat ≠ b.toNat := fun he => hne (BitVec.eq_of_toNat_eq he)
  omega

theorem testFlags_eq {w : Width} {a : BitVec 64}
    (ha : readBits w a = a)
    (h : evalCond .eq (testFlags w a a) = true) : a = 0#64 := by
  unfold evalCond testFlags at h
  rw [ha] at h
  bv_decide

theorem testFlags_ne {w : Width} {a : BitVec 64}
    (h : evalCond .ne (testFlags w a a) = true) : a ≠ 0#64 := by
  intro ha
  simp [ha, evalCond, testFlags, readBits] at h

theorem refineCond_sound {maxRid globals s abs env cond taken}
    (hs : Satisfies maxRid globals s abs env)
    (hcond : evalCond cond s.flags = taken) :
    Satisfies maxRid globals s (refineCond abs cond taken) env := by
  have heff : evalCond (if taken then cond else cond.neg) s.flags = true := by
    cases taken
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [evalCond_neg, hcond]; rfl
    · simp only [↓reduceIte]; exact hcond
  unfold refineCond
  generalize (if taken then cond else cond.neg) = effCond at heff ⊢
  cases hfl : abs.flags with
  | none => exact hs
  | cmpVals w lhs rhs =>
      dsimp only
      split
      · exact hs
      · rename_i hfits_b
        have hfits : ((w == .w64) || (w == .w32 && (abs.getInterval lhs).fitsInBits .w32 && (abs.getInterval rhs).fitsInBits .w32)) = true := by
          cases h : ((w == .w64) || (w == .w32 && (abs.getInterval lhs).fitsInBits .w32 && (abs.getInterval rhs).fitsInBits .w32))
          · simp [h] at hfits_b
          · rfl
        have hread : readBits w (env lhs) = env lhs ∧ readBits w (env rhs) = env rhs := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Interval.fitsInBits, decide_eq_true_eq] at hfits
          rcases hfits with rfl | ⟨⟨rfl, hl⟩, hr⟩
          · exact ⟨readBits_w64 _, readBits_w64 _⟩
          · have h1 := hs.getInterval_sound lhs
            have h2 := hs.getInterval_sound rhs
            exact ⟨readBits_eq_of_le_mask (BitVec.le_trans h1.2 hl),
                   readBits_eq_of_le_mask (BitVec.le_trans h2.2 hr)⟩
        have hsf := hs.flags; simp only [hfl, FlagFact.holds] at hsf
        have hfl_keep : (FlagFact.cmpVals w lhs rhs).holds s.flags env := hfl ▸ hs.flags
        rw [hsf] at heff
        have signed := cmpFlags_signed hread.1 hread.2
        cases effCond with
        | ltS => exact refineSignedVals_sound hs hread.2 (signed.1 heff)
        | leS => exact refineSignedVals_sound hs hread.2 (signed.2.1 heff)
        | gtS => exact refineSignedVals_sound hs hread.1 (signed.2.2.1 heff)
        | geS => exact refineSignedVals_sound hs hread.1 (signed.2.2.2 heff)
        | ltU =>
            have hlt := cmpFlags_ltU hread.1 hread.2 heff
            have hd : ∀ e ∈ (⟨lhs, rhs, 1⟩ :: abs.diffs), e.holds env := by
              intro e he; rcases List.mem_cons.mp he with rfl | hm
              · unfold DiffEdge.holds; dsimp only; omega
              · exact hs.diffs e hm
            exact { hs with diffs := hd, flags := hfl_keep }
        | leU =>
            have hle := cmpFlags_leU hread.1 hread.2 heff
            have hd : ∀ e ∈ (⟨lhs, rhs, 0⟩ :: abs.diffs), e.holds env := by
              intro e he; rcases List.mem_cons.mp he with rfl | hm
              · unfold DiffEdge.holds; dsimp only; omega
              · exact hs.diffs e hm
            exact { hs with diffs := hd, flags := hfl_keep }
        | geU =>
            have hge := cmpFlags_geU hread.1 hread.2 heff
            have hd : ∀ e ∈ (⟨rhs, lhs, 0⟩ :: abs.diffs), e.holds env := by
              intro e he; rcases List.mem_cons.mp he with rfl | hm
              · unfold DiffEdge.holds; dsimp only; omega
              · exact hs.diffs e hm
            have bound := Nat.le_trans (BitVec.le_def.mp (hs.getInterval_sound rhs).1) hge
            refine { hs with diffs := hd, flags := hfl_keep, intervals := ?_ }
            intro p hp
            rcases List.mem_cons.mp hp with rfl | old
            · exact Interval.clampGe_sound (hs.getInterval_sound lhs) bound
            · exact hs.intervals p old
        | gtU =>
            have hgt := cmpFlags_gtU hread.1 hread.2 heff
            have hd : ∀ e ∈ (⟨rhs, lhs, 1⟩ :: abs.diffs), e.holds env := by
              intro e he; rcases List.mem_cons.mp he with rfl | hm
              · unfold DiffEdge.holds; dsimp only; omega
              · exact hs.diffs e hm
            exact { hs with diffs := hd, flags := hfl_keep }
        | eq =>
            have heq := cmpFlags_eq hread.1 hread.2 heff
            have hd : ∀ e ∈ (⟨lhs, rhs, 0⟩ :: ⟨rhs, lhs, 0⟩ :: abs.diffs), e.holds env := by
              intro e he; rcases List.mem_cons.mp he with rfl | he'
              · unfold DiffEdge.holds; dsimp only; rw [heq]; omega
              · rcases List.mem_cons.mp he' with rfl | hm
                · unfold DiffEdge.holds; dsimp only; rw [heq]; omega
                · exact hs.diffs e hm
            exact { hs with diffs := hd, flags := hfl_keep }
        | _ => exact hs
  | cmpImm w lhs raw =>
      dsimp only
      split
      · exact hs
      · rename_i hfits
        have hl : readBits w (env lhs) = env lhs := by
          simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true,
            Bool.and_eq_true, beq_iff_eq, Interval.fitsInBits, decide_eq_true_eq] at hfits
          rcases hfits with rfl | ⟨rfl, fit⟩
          · exact readBits_w64 _
          · exact readBits_eq_of_le_mask (BitVec.le_trans (hs.getInterval_sound lhs).2 fit)
        have hsf := hs.flags; simp only [hfl, FlagFact.holds] at hsf
        have hfl_keep : (FlagFact.cmpImm w lhs raw).holds s.flags env := hfl ▸ hs.flags
        have mask : readBits w (readBits w raw) = readBits w raw := by unfold readBits; bv_decide
        have norm : cmpFlags w (env lhs) raw = cmpFlags w (env lhs) (readBits w raw) := by
          unfold cmpFlags; rw [mask]
        rw [hsf, norm] at heff
        generalize readBits w raw = imm at mask heff ⊢
        have hread := And.intro hl mask
        have signed := cmpFlags_signed hl mask
        have hi := hs.getInterval_sound lhs
        have hk := Interval.singleton_contains imm
        cases effCond with
        | ltS => rw [← hfl]; exact addInterval_sound hs (Interval.signedPair_sound hi hk (fits_mask mask) (signed.1 heff)).1
        | leS => rw [← hfl]; exact addInterval_sound hs (Interval.signedPair_sound hi hk (fits_mask mask) (signed.2.1 heff)).1
        | gtS => rw [← hfl]; exact addInterval_sound hs (Interval.signedPair_sound hk hi (fits_mask hl) (signed.2.2.1 heff)).2.1
        | geS => rw [← hfl]; exact addInterval_sound hs (Interval.signedPair_sound hk hi (fits_mask hl) (signed.2.2.2 heff)).2.1
        | ltU =>
            have hlt := cmpFlags_ltU hread.1 hread.2 heff
            have hi : ∀ p ∈ ((lhs, (abs.getInterval lhs).clampLt imm) :: abs.intervals), p.2.contains (env p.1) := by
              intro p hp; rcases List.mem_cons.mp hp with rfl | hm
              · exact Interval.clampLt_sound (hs.getInterval_sound lhs) hlt
              · exact hs.intervals p hm
            exact { hs with intervals := hi, flags := hfl_keep }
        | leU =>
            have hle := cmpFlags_leU hread.1 hread.2 heff
            have hi : ∀ p ∈ ((lhs, (abs.getInterval lhs).clampLe imm) :: abs.intervals), p.2.contains (env p.1) := by
              intro p hp; rcases List.mem_cons.mp hp with rfl | hm
              · exact Interval.clampLe_sound (hs.getInterval_sound lhs) hle
              · exact hs.intervals p hm
            exact { hs with intervals := hi, flags := hfl_keep }
        | geU =>
            have hge := cmpFlags_geU hread.1 hread.2 heff
            have hi : ∀ p ∈ ((lhs, (abs.getInterval lhs).clampGe imm) :: abs.intervals), p.2.contains (env p.1) := by
              intro p hp; rcases List.mem_cons.mp hp with rfl | hm
              · exact Interval.clampGe_sound (hs.getInterval_sound lhs) hge
              · exact hs.intervals p hm
            have hd : ∀ e ∈ (abs.sums.filterMap (fun se =>
                if se.b == lhs then some ⟨se.a, se.sum, imm.toNat⟩
                else if se.a == lhs then some ⟨se.b, se.sum, imm.toNat⟩
                else none) ++ abs.diffs), e.holds env := by
              intro e he; rcases List.mem_append.mp he with hex | hm
              · rw [List.mem_filterMap] at hex
                rcases hex with ⟨se, hsemem, hsome⟩
                have hsum := hs.sums se hsemem
                split at hsome
                · rename_i hbe
                  have hbe' : se.b = lhs := by simpa using hbe
                  cases hsome; unfold DiffEdge.holds; dsimp only; rw [hbe'] at hsum; omega
                · split at hsome
                  · rename_i hae
                    have hae' : se.a = lhs := by simpa using hae
                    cases hsome; unfold DiffEdge.holds; dsimp only; rw [hae'] at hsum; omega
                  · cases hsome
              · exact hs.diffs e hm
            exact { hs with intervals := hi, diffs := hd, flags := hfl_keep }
        | gtU =>
            have hgt := cmpFlags_gtU hread.1 hread.2 heff
            dsimp only
            split
            · rename_i hlt_max
              have hbound_nat : (imm + 1#64).toNat = imm.toNat + 1 := by
                have hlt' : imm.toNat < 2^64 - 1 := by
                  have h1 : imm < 0xFFFFFFFFFFFFFFFF#64 := by simpa using hlt_max
                  have h2 := BitVec.lt_def.mp h1; simpa using h2
                rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
              have hge' : (imm + 1#64).toNat ≤ (env lhs).toNat := by omega
              have hi : ∀ p ∈ ((lhs, (abs.getInterval lhs).clampGe (imm + 1#64)) :: abs.intervals), p.2.contains (env p.1) := by
                intro p hp; rcases List.mem_cons.mp hp with rfl | hm
                · exact Interval.clampGe_sound (hs.getInterval_sound lhs) hge'
                · exact hs.intervals p hm
              have hd : ∀ e ∈ (abs.sums.filterMap (fun se =>
                  if se.b == lhs then some ⟨se.a, se.sum, (imm + 1#64).toNat⟩
                  else if se.a == lhs then some ⟨se.b, se.sum, (imm + 1#64).toNat⟩
                  else none) ++ abs.diffs), e.holds env := by
                intro e he; rcases List.mem_append.mp he with hex | hm
                · rw [List.mem_filterMap] at hex
                  rcases hex with ⟨se, hsemem, hsome⟩
                  have hsum := hs.sums se hsemem
                  split at hsome
                  · rename_i hbe
                    have hbe' : se.b = lhs := by simpa using hbe
                    cases hsome; unfold DiffEdge.holds; dsimp only; rw [hbe'] at hsum; omega
                  · split at hsome
                    · rename_i hae
                      have hae' : se.a = lhs := by simpa using hae
                      cases hsome; unfold DiffEdge.holds; dsimp only; rw [hae'] at hsum; omega
                    · cases hsome
                · exact hs.diffs e hm
              exact { hs with intervals := hi, diffs := hd, flags := hfl_keep }
            · exact hs
        | eq =>
            have heq := cmpFlags_eq hread.1 hread.2 heff
            have hi : ∀ p ∈ ((lhs, Interval.singleton imm) :: abs.intervals), p.2.contains (env p.1) := by
              intro p hp; rcases List.mem_cons.mp hp with rfl | hm
              · rw [heq]; exact Interval.singleton_contains imm
              · exact hs.intervals p hm
            have ht : ∀ p ∈ ((lhs, Tnum.const imm) :: abs.tnums), p.2.contains (env p.1) := by
              intro p hp; rcases List.mem_cons.mp hp with rfl | hm
              · rw [heq]; exact Tnum.const_contains imm
              · exact hs.tnums p hm
            exact { hs with intervals := hi, tnums := ht, flags := hfl_keep }
        | ne =>
            have hne := cmpFlags_ne hread.1 hread.2 heff
            dsimp only
            split
            · rename_i himm0
              have himm0' : imm = 0#64 := by simpa using himm0
              subst himm0'
              have hge1 : (1#64).toNat ≤ (env lhs).toNat := by
                have hnz : (env lhs).toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))
                simp; omega
              have hi : ∀ p ∈ ((lhs, (abs.getInterval lhs).clampGe 1#64) :: abs.intervals), p.2.contains (env p.1) := by
                intro p hp; rcases List.mem_cons.mp hp with rfl | hm
                · exact Interval.clampGe_sound (hs.getInterval_sound lhs) hge1
                · exact hs.intervals p hm
              exact { hs with intervals := hi, flags := hfl_keep }
            · split
              · rename_i hm
                have bound := fits_mask hl
                rw [← eq_of_beq hm] at bound
                have lt : env lhs < imm := by bv_decide
                rw [← hfl]
                exact addInterval_sound hs (Interval.clampLt_sound hi (BitVec.lt_def.mp lt))
              · exact hs
        | _ => exact hs
  | testSelf w v =>
      dsimp only
      split
      · exact hs
      · rename_i hfits_b
        have hsf := hs.flags; simp only [hfl, FlagFact.holds] at hsf
        have hfl_keep : (FlagFact.testSelf w v).holds s.flags env := hfl ▸ hs.flags
        rw [hsf] at heff
        cases effCond with
        | ne =>
            have hne := testFlags_ne heff
            have hge1 : (1#64).toNat ≤ (env v).toNat := by
              have hnz : (env v).toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))
              simp; omega
            have hi : ∀ p ∈ ((v, (abs.getInterval v).clampGe 1#64) :: abs.intervals), p.2.contains (env p.1) := by
              intro p hp; rcases List.mem_cons.mp hp with rfl | hm
              · exact Interval.clampGe_sound (hs.getInterval_sound v) hge1
              · exact hs.intervals p hm
            exact { hs with regCaps := nonNullCap_sound hs hne, intervals := hi, flags := hfl_keep }
        | eq =>
            have hfits : ((w == .w64) || (w == .w32 && (abs.getInterval v).fitsInBits .w32)) = true := by
              cases h : ((w == .w64) || (w == .w32 && (abs.getInterval v).fitsInBits .w32))
              · simp [h] at hfits_b
              · rfl
            have hread : readBits w (env v) = env v := by
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Interval.fitsInBits, decide_eq_true_eq] at hfits
              rcases hfits with rfl | ⟨rfl, hl⟩
              · exact readBits_w64 _
              · exact readBits_eq_of_le_mask (BitVec.le_trans (hs.getInterval_sound v).2 hl)
            have heq := testFlags_eq hread heff
            have hi : ∀ p ∈ ((v, Interval.singleton 0#64) :: abs.intervals), p.2.contains (env p.1) := by
              intro p hp; rcases List.mem_cons.mp hp with rfl | hm
              · rw [heq]; exact Interval.singleton_contains 0#64
              · exact hs.intervals p hm
            have ht : ∀ p ∈ ((v, Tnum.const 0#64) :: abs.tnums), p.2.contains (env p.1) := by
              intro p hp; rcases List.mem_cons.mp hp with rfl | hm
              · rw [heq]; exact Tnum.const_contains 0#64
              · exact hs.tnums p hm
            exact { hs with intervals := hi, tnums := ht, flags := hfl_keep }
        | _ => exact hs

/-! ## 7. Single-Instruction Certificate Checker (`checkInsn`) + Master Soundness Theorem -/

def aluRegIv (w : Width) : Interval :=
  match w with | .w32 => Interval.u32Any | _ => Interval.full

def aluRegTnum (op : AluOp) (w : Width) (tnDst tnSrc : Tnum) : Tnum :=
  match op with
  | .and => tnDst.andBits tnSrc w
  | .or  => tnDst.orBits tnSrc w
  | .xor => tnDst.xorBits tnSrc w
  | .add => tnDst.addBits tnSrc w
  | .sub => tnDst.subBits tnSrc w
  | _    => match w with | .w32 => Tnum.u32Any | _ => Tnum.unknown

/-- Arithmetic and conditional moves can preserve pointer bits even when
    the result no longer identifies a region. -/
def RegCap.derived (a : RegCap) (b : RegCap := .scalar) : RegCap :=
  if a == .scalar && b == .scalar then .scalar else .rawPtr

theorem derived_valid {maxRid m env val a b} :
    CapValid maxRid m env val (RegCap.derived a b) := by
  unfold RegCap.derived
  split <;> trivial

theorem derived_valsLt {a b n} : (RegCap.derived a b).valsLt n = true := by
  unfold RegCap.derived
  split <;> rfl

/-- Two simultaneous register results. Conservatively forget flags and
    retain pointer taint from either input on both outputs. -/
def AbsState.writePair (a : AbsState) (l r src : Reg) : AbsState :=
  let cap := (a.regCaps l).derived (a.regCaps src)
  (a.writeFresh l .full .unknown cap false).writeFresh r .full .unknown cap false

theorem writePair_sound {maxRid globals s abs env} (l r src : Reg) (x y : BitVec 64) (f : Flags)
    (hwf : abs.wf = true) (hs : Satisfies maxRid globals s abs env) :
    ∃ env', Satisfies maxRid globals
      { s with pc := s.pc + 1, regs := (s.regs.set l x).set r y, flags := f }
      (abs.writePair l r src) env' := by
  let cap := (abs.regCaps l).derived (abs.regCaps src)
  have step := writeFresh_sound (dst := l) (cap := cap) (keepFlags := false) (newFlags := f)
    hwf hs (Interval.full_contains x) (Tnum.unknown_contains x) derived_valid (by simp)
  have mid : Satisfies maxRid globals { s with regs := s.regs.set l x, flags := f }
      (abs.writeFresh l .full .unknown cap false) _ := { step with }
  have wf := writeFresh_preserves_wf abs l .full .unknown false hwf (cap := cap) derived_valsLt
  exact ⟨_, writeFresh_sound (dst := r) (cap := cap) (keepFlags := false) (newFlags := f)
    wf mid (Interval.full_contains y) (Tnum.unknown_contains y) derived_valid (by simp)⟩

def AbsState.divCap (a : AbsState) (divisor : Reg) : RegCap :=
  (a.regCaps .rax).derived ((a.regCaps .rdx).derived (a.regCaps divisor))

/-- For a limit plus an offset equal to the length, either order of the
    add operands may supply the offset. The strict comparison can be transitive. -/
def addBelowSum (a : AbsState) (x y : ValId) (se : SumEq) : Bool :=
  (x == se.b && checkSlack a y se.a 1) ||
  (y == se.b && checkSlack a x se.a 1)

theorem addBelowSum_sound {maxRid globals s a env x y se}
    (hs : Satisfies maxRid globals s a env) (hm : se ∈ a.sums)
    (h : addBelowSum a x y se = true) :
    (env x + env y).toNat + 1 ≤ (env se.sum).toNat := by
  apply add_below_sum
  have := hs.sums se hm
  simp only [addBelowSum, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> have := checkSlack_sound hs h <;> omega

def addScale (a : AbsState) (x y : ValId) (p : ScaledBy) : Option ScaledBy :=
  if p.scaled == x then
    some ⟨a.nextVal, p.idx, p.stride, p.extra + (a.getInterval y).hi.toNat⟩
  else none

theorem addScale_sound {maxRid globals s a env x y p q}
    (hwf : a.wf = true) (hs : Satisfies maxRid globals s a env) (hm : p ∈ a.scaledBy)
    (h : addScale a x y p = some q) :
    q.holds (fun k => if k == a.nextVal then env x + env y else env k) := by
  unfold addScale at h
  split at h
  · rename_i eq
    cases h
    simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    have lt := (hwf.1.1.2.1.2 p hm).2
    obtain ⟨k, hk, val⟩ := hs.scaledBy p hm
    rw [eq_of_beq eq] at val
    simp only [ScaledBy.holds, beq_self_eq_true, ↓reduceIte, env_upd_old lt]
    refine ⟨k + (env y).toNat, Nat.add_le_add hk (BitVec.le_def.mp (hs.getInterval_sound y).2), ?_⟩
    rw [BitVec.toNat_add, val, Nat.mod_add_mod, Nat.add_assoc]
  · cases h

/-- Compute abstract post-state for an ALU reg-reg op. -/
def stepAluRegAbs (abs : AbsState) (op : AluOp) (w : Width) (dst src : Reg) : AbsState :=
  let vDst := abs.regVals dst
  let vSrc := abs.regVals src
  let tnDst := abs.getTnum vDst
  let tnSrc := abs.getTnum vSrc
  if dst == src && (op == .xor || op == .sub) && (w == .w32 || w == .w64) then
    abs.writeFresh dst (Interval.singleton 0#64) (Tnum.const 0#64) .scalar false
  else
    let tn' := aluRegTnum op w tnDst tnSrc
    let iv' := if op == .add then (abs.getInterval vDst).addBits (abs.getInterval vSrc) w else aluRegIv w
    let base := abs.writeFresh dst iv' tn' ((abs.regCaps dst).derived (abs.regCaps src)) false
    if op == .sub && w == .w64 && checkSlack abs vSrc vDst 0 then
      { base with sums := ⟨abs.nextVal, vSrc, vDst⟩ :: base.sums,
                  diffs := ⟨abs.nextVal, vDst, (abs.getInterval vSrc).lo.toNat⟩ :: base.diffs }
    else if op == .add && w == .w64 then
      let extra : List DiffEdge := abs.sums.filterMap fun se =>
        if addBelowSum abs vDst vSrc se then some ⟨abs.nextVal, se.sum, 1⟩ else none
      { base with diffs := extra ++ base.diffs
                  scaledBy := abs.scaledBy.filterMap (addScale abs vDst vSrc) ++ base.scaledBy }
    else if op == .and && w == .w64 then
      { base with diffs := ⟨abs.nextVal, vSrc, 0⟩ :: ⟨abs.nextVal, vDst, 0⟩ :: base.diffs }
    else
      base

def aluImmIv (op : AluOp) (w : Width) (ivDst : Interval) (k : BitVec 64) : Interval :=
  match op with
  | .and => ivDst.andMaskBits k w
  | .shr => ivDst.shrConstBits k w
  | .shl => ivDst.shlConstBits k w
  | .add => ivDst.addConstBits k w
  | .sub => ivDst.subConstBits k w
  | _    => match w with | .w32 => Interval.u32Any | _ => Interval.full

def aluImmTnum (op : AluOp) (w : Width) (tnDst : Tnum) (k : BitVec 64) : Tnum :=
  match op with
  | .and => tnDst.andBits (Tnum.const k) w
  | .or  => tnDst.orBits (Tnum.const k) w
  | .xor => tnDst.xorBits (Tnum.const k) w
  | .add => tnDst.addBits (Tnum.const k) w
  | .sub => tnDst.subBits (Tnum.const k) w
  | .shl => tnDst.shlConstBits k w
  | .shr => tnDst.shrConstBits k w
  | .sar => match w with | .w32 => Tnum.u32Any | _ => Tnum.unknown

/-- Only full-width products retain the relation to the original index. -/
def recordScale (a post : AbsState) (src : Reg) (stride : Nat) : AbsState :=
  { post with scaledBy := ⟨a.nextVal, a.regVals src, stride, 0⟩ :: post.scaledBy }

theorem recordScale_sound {maxRid globals s a env s' post v src stride}
    (hwf : a.wf = true) (hs : Satisfies maxRid globals s a env)
    (hp : Satisfies maxRid globals s' post (fun k => if k == a.nextVal then v else env k))
    (hm : v.toNat = (s.regs.get src).toNat * stride % 2^64) :
    Satisfies maxRid globals s' (recordScale a post src stride)
      (fun k => if k == a.nextVal then v else env k) := by
  refine { hp with scaledBy := fun p h => ?_ }
  rcases List.mem_cons.mp h with rfl | h
  · simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    have lt := (hwf.1.1.1.1.1.1 src (Reg.mem_all src)).1
    simp only [ScaledBy.holds, beq_self_eq_true, ↓reduceIte, env_upd_old lt]
    exact ⟨0, Nat.le_refl _, by simpa [hs.regVals src] using hm⟩
  · exact hp.scaledBy p h

/-- Compute abstract post-state for an ALU reg-imm op. -/
def stepAluImmAbs (abs : AbsState) (op : AluOp) (w : Width) (dst : Reg) (imm : Int) : AbsState :=
  let vDst := abs.regVals dst
  let ivDst := abs.getInterval vDst
  let tnDst := abs.getTnum vDst
  let k := BitVec.ofInt 64 imm
  let iv' := aluImmIv op w ivDst k
  let tn' := aluImmTnum op w tnDst k
  let base := abs.writeFresh dst iv' tn' (abs.regCaps dst).derived false
  -- Propagate difference slack across `add dst, k` (`dst + k ≤ rhs` -> `dst' + (slack - k) ≤ rhs`)!
  if op == .add && w == .w64 && imm ≥ 0 then
    let kNat := k.toNat
    let newDiffs := abs.diffs.filterMap (fun e =>
      if e.lhs == vDst && e.offset ≥ kNat then some ⟨abs.nextVal, e.rhs, e.offset - kNat⟩
      else none)
    let post := { base with diffs := newDiffs ++ base.diffs }
    if abs.diffs.any (fun e => e.lhs == vDst && decide (kNat ≤ e.offset)) then
      { post with diffs := ⟨vDst, abs.nextVal, kNat⟩ :: post.diffs
                  intervals := (abs.nextVal, ⟨if ivDst.lo ≤ iv'.lo then iv'.lo else ivDst.lo, iv'.hi⟩) :: post.intervals }
    else post
  else if op == .shl && w == .w64 then
    recordScale abs base dst (2 ^ (k &&& 63#64).toNat)
  else if op == .sub && w == .w64 && k ≤ ivDst.lo then
    { base with diffs := ⟨abs.nextVal, vDst, k.toNat⟩ :: base.diffs }
  else
    base

def movzxRegIv (abs : AbsState) (dstW srcW : Width) (src : Reg) : Interval :=
  if dstW == .w32 || dstW == .w64 then
    match srcW with
    | .w8 => Interval.u8Any | .w16 => Interval.u16Any
    | .w32 => Interval.u32Any
    | .w64 => if dstW == .w64 then abs.getInterval (abs.regVals src) else Interval.u32Any
  else Interval.full

def movzxRegTnum (abs : AbsState) (dstW srcW : Width) (src : Reg) : Tnum :=
  if dstW == .w32 || dstW == .w64 then
    match srcW with
    | .w8 => Tnum.u8Any | .w16 => Tnum.u16Any
    | .w32 => Tnum.u32Any
    | .w64 => if dstW == .w64 then abs.getTnum (abs.regVals src) else Tnum.u32Any
  else Tnum.unknown

def movzxMemIv (dstW memW : Width) : Interval :=
  if dstW == .w32 || dstW == .w64 then
    match memW with
    | .w8 => Interval.u8Any | .w16 => Interval.u16Any
    | .w32 => Interval.u32Any | .w64 => Interval.full
  else Interval.full

def movzxMemTnum (dstW memW : Width) : Tnum :=
  if dstW == .w32 || dstW == .w64 then
    match memW with
    | .w8 => Tnum.u8Any | .w16 => Tnum.u16Any
    | .w32 => Tnum.u32Any | .w64 => Tnum.unknown
  else Tnum.unknown

/-- Check alignment through a direct symbol or the exact-base pointer
    capability produced by LEA. All additions are modulo 2^64. -/
def globalAligned (globals : List GlobalSpec) (rid n : Nat) : Bool :=
  globals.any fun g => g.rid == rid && decide (n ∣ g.align)

def checkVecAlign (globals : List GlobalSpec) (a : AbsState) (m : VecMem) : Bool :=
  let n := m.size.bytes
  let baseOk := match m.addr.global with
    | some rid => globalAligned globals rid n
    | none => match m.addr.base with
      | some b => match a.regCaps b with
        | .ptrRegion rid _ _ _ => globalAligned globals rid n
        | _ => false
      | none => false
  let idxOk := match m.addr.index with
    | none => true
    | some i =>
      let iv := a.getInterval (a.regVals i)
      iv.lo == iv.hi && decide (n ∣ (iv.lo * BitVec.ofNat 64 m.addr.scale).toNat)
  baseOk && idxOk && decide (n ∣ (BitVec.ofInt 64 m.addr.disp).toNat)

theorem globalAligned_sound {maxRid globals s a env rid n}
    (hs : Satisfies maxRid globals s a env) (h : globalAligned globals rid n = true) :
    ∃ r, s.mem.regions rid = some r ∧ n ∣ r.base.toNat := by
  simp only [globalAligned, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨g, hg, rfl, hd⟩ := h
  obtain ⟨_, r, hr, _, _, _, _, ha, _⟩ := hs.memWf.2 g hg
  exact ⟨r, hr, Nat.dvd_trans hd ha⟩

theorem checkVecAlign_sound {maxRid globals s a env m}
    (hs : Satisfies maxRid globals s a env) (h : checkVecAlign globals a m = true) :
    (evalMemAddr s.regs s.mem m.addr).toNat % m.size.bytes = 0 := by
  simp only [checkVecAlign, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb, hi⟩, hd⟩ := h
  unfold evalMemAddr
  dsimp only
  rw [BitVec.toNat_add, BitVec.toNat_add]
  apply Nat.mod_eq_zero_of_dvd
  refine (Nat.dvd_mod_iff m.size.dvd_modulus).mpr (Nat.dvd_add
    ((Nat.dvd_mod_iff m.size.dvd_modulus).mpr (Nat.dvd_add ?_ ?_)) hd)
  · cases hg : m.addr.global with
    | some rid =>
      rw [hg] at hb
      obtain ⟨r, hr, ha⟩ := globalAligned_sound hs hb
      simp only [hr]; exact ha
    | none =>
      rw [hg] at hb
      cases hbase : m.addr.base with
      | none => simp [hbase] at hb
      | some b =>
        have hc := hs.regCaps b
        cases hcap : a.regCaps b <;> simp [hbase, hcap] at hb
        rw [hcap] at hc
        obtain ⟨_, r, hr, _, heq, _⟩ := hc
        obtain ⟨_, hr', ha⟩ := globalAligned_sound hs hb
        rw [hr] at hr'; cases hr'
        simp only [heq]; exact ha
  · cases hix : m.addr.index with
    | none => exact Nat.dvd_zero _
    | some i =>
      simp only [hix, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
      have hiv := hs.getInterval_sound (a.regVals i)
      have he : env (a.regVals i) = (a.getInterval (a.regVals i)).lo :=
        BitVec.le_antisymm (hi.1.symm ▸ hiv.2) hiv.1
      simp only [hs.regVals i, he]; exact hi.2

/-- Use the full operand width (including 64 bytes for ZMM) for both read and
    write proofs. Only the 16-byte entry alignment is available on the stack. -/
def checkVecAccess (maxRid : Nat) (globals : List GlobalSpec) (a : AbsState)
    (wr aligned : Bool) (m : VecMem) : Bool :=
  if m.stack then
    m.inFrame a.spDelta && (!aligned || (m.size.bytes == 16 && m.stackAligned 0 a.spDelta))
  else
    (!aligned || checkVecAlign globals a m) &&
      checkAccessBytes maxRid globals a m.addr wr m.size.bytes

theorem checkVecAccess_sound {maxRid globals s a env wr aligned m}
    (hs : Satisfies maxRid globals s a env)
    (h : checkVecAccess maxRid globals a wr aligned m = true) :
    if m.stack then
      (m.inFrame s.mem.spDelta && (!aligned || m.stackAligned s.stackBlock s.mem.spDelta)) = true
    else
      (aligned = true → (evalMemAddr s.regs s.mem m.addr).toNat % m.size.bytes = 0) ∧
      (findValidRegion s.mem (evalMemAddr s.regs s.mem m.addr) m.size.bytes wr maxRid).isSome = true := by
  rw [hs.spDelta]
  unfold checkVecAccess at h
  split <;> rename_i hstk <;>
    simp only [hstk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    exact ⟨h.1, h.2.imp_right (fun ha => m.stackAligned_of_entry _ ha _)⟩
  · refine ⟨fun ha => ?_, checkAccessBytes_sound hs h.2⟩
    exact checkVecAlign_sound hs (h.1.resolve_left (by simp [ha]))

theorem vecReadable_sound {maxRid globals s a env aligned m}
    (hs : Satisfies maxRid globals s a env)
    (h : checkVecAccess maxRid globals a false aligned m = true) :
    vecReadable s maxRid aligned m = true := by
  have hc := checkVecAccess_sound hs h
  unfold vecReadable
  split <;> rename_i hstk <;> simp only [hstk, ↓reduceIte] at hc
  · exact hc
  · cases aligned <;> simp [hc.2, hc.1]

def vecStorePost (a : AbsState) (m : VecMem) : AbsState :=
  if m.stack then { a with slots := a.slots.filter (fun q => m.disjoint a.spDelta q.off) }
  else a

def checkScalar (maxRid : Nat) (globals : List GlobalSpec) (a : AbsState) : ScalarSrc → Bool
  | .reg _ r => r != .rsp
  | .mem m => checkMemAccess maxRid globals a m false

theorem readScalar_sound {maxRid globals s a env src}
    (hs : Satisfies maxRid globals s a env) (h : checkScalar maxRid globals a src = true) :
    ∃ v, readScalar s maxRid src = some v := by
  cases src with
  | reg => exact ⟨_, rfl⟩
  | mem m =>
    have hf := checkMemAccess_sound (memOp := m) (isWrite := false) hs h
    cases hr : findValidRegion s.mem (evalMemAddr s.regs s.mem m) m.width.bytes false maxRid with
    | none => simp [hr] at hf
    | some pr => simp [readScalar, hr]

def scanNonZero (a : AbsState) : ScalarSrc → Bool
  | .mem _ => false
  | .reg w r =>
    let iv := a.getInterval (a.regVals r)
    iv.fitsInBits w && decide (0#64 < iv.lo)

theorem scanNonZero_sound {maxRid globals s a env src v}
    (hs : Satisfies maxRid globals s a env) (h : scanNonZero a src = true)
    (hr : readScalar s maxRid src = some v) : v ≠ 0#64 := by
  cases src with
  | mem => cases h
  | reg w r =>
    simp only [scanNonZero, Interval.fitsInBits, Bool.and_eq_true, decide_eq_true_eq] at h
    have iv := hs.getInterval_sound (a.regVals r)
    simp only [readScalar, Option.some.injEq, hs.regVals r,
      readBits_eq_of_le_mask (BitVec.le_trans iv.2 h.1)] at hr
    rw [← hr]
    intro hz
    have hlo := iv.1
    rw [hz] at hlo
    exact (Nat.not_lt_of_le (BitVec.le_def.mp hlo)) (BitVec.lt_def.mp h.2)

theorem scalarWrite_sound (w : Width) (old x : BitVec 64) :
    (aluRegIv w).contains (writeBits w old x) ∧
    (if w == .w32 then Tnum.u32Any else Tnum.unknown).contains (writeBits w old x) := by
  cases w <;> first
    | exact writeBits_w32_u32Any _ _
    | exact ⟨Interval.full_contains _, Tnum.unknown_contains _⟩

theorem countResult_sound (op : CountOp) (w : Width) (old x : BitVec 64)
    (hw : w = .w32 ∨ w = .w64) :
    let v := writeBits w old (BitVec.ofNat 64 (countBits op w x))
    (countInterval op w).contains v ∧ Tnum.u8Any.contains v := by
  have ⟨hiv, hv⟩ := countValue_le op w x
  refine ⟨?_, (le_u8_contains w old _ hw hv).2⟩
  rcases hw with rfl | rfl
  · change (countInterval op .w32).contains (readBits .w32 _)
    rw [readBits_eq_of_le_mask (BitVec.le_trans hv (by decide : 0xff#64 ≤ Width.w32.mask64))]
    exact hiv
  · exact hiv

theorem vecResult_sound (w bits : Width) (old x : BitVec 64) (hw : w = .w32 ∨ w = .w64) :
    let v := writeBits w old (readBits bits x)
    (movzxMemIv w bits).contains v ∧ (movzxMemTnum w bits).contains v := by
  have ok : (w == .w32 || w == .w64) = true := by simpa using hw
  simp only [movzxMemIv, movzxMemTnum, ok, ↓reduceIte]
  cases bits with
  | w8 => exact readBits_writeBits_u8 _ _ _ hw
  | w16 => exact readBits_writeBits_u16 _ _ _ hw
  | w32 => exact readBits_writeBits_u32 _ _ _ hw
  | w64 => exact ⟨Interval.full_contains _, Tnum.unknown_contains _⟩

/-- Candidate bounds substitute the fresh result for the selected input.
    Try weak order too, since a strict comparison can become equality on
    the other arm of min/max. Only facts checked on both arms survive. -/
def cmovCandidates (a : AbsState) (v fresh : ValId) : List DiffEdge :=
  a.diffs.flatMap fun e =>
    let candidates (l r : ValId) : List DiffEdge :=
      if e.offset = 0 then [⟨l, r, 0⟩] else [⟨l, r, e.offset⟩, ⟨l, r, 0⟩]
    if e.lhs = v then candidates fresh e.rhs
    else if e.rhs = v then candidates e.lhs fresh
    else []

def cmovCheck (a : AbsState) (w : Width) (v fresh : ValId) (e : DiffEdge) : Bool :=
  let sub := fun k => if k == fresh then v else k
  let l := sub e.lhs
  let r := sub e.rhs
  (w == .w64 || (w == .w32 && (a.getInterval v).fitsInBits w)) &&
    (decide ((a.getInterval l).hi.toNat + e.offset ≤ (a.getInterval r).lo.toNat) ||
      proveDiffLe l r e.offset a.diffs)

theorem cmovCheck_sound {maxRid globals s a env w v fresh e} (old : BitVec 64)
    (hs : Satisfies maxRid globals s a env) (h : cmovCheck a w v fresh e = true) :
    e.holds (fun k => if k == fresh then writeBits w old (env v) else env k) := by
  simp only [cmovCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hv : writeBits w old (env v) = env v := by
    rcases h.1 with rfl | ⟨rfl, fits⟩
    · rfl
    · exact readBits_eq_of_le_mask (w := .w32)
        (BitVec.le_trans (hs.getInterval_sound _).2 (of_decide_eq_true fits))
  rw [hv]
  have sub (k : ValId) : (if k == fresh then env v else env k) =
      env (if k = fresh then v else k) := by by_cases hk : k = fresh <;> simp [hk]
  simp only [DiffEdge.holds, sub]
  rcases h.2 with hi | hd
  · exact Nat.le_trans (Nat.add_le_add_right (BitVec.le_def.mp (hs.getInterval_sound _).2) _)
      (Nat.le_trans hi (BitVec.le_def.mp (hs.getInterval_sound _).1))
  · exact proveDiffLe_sound env _ _ _ _ hs.diffs hd

def cmovPost (a : AbsState) (w : Width) (c : Cond) (dst src : Reg) (base : AbsState) : AbsState :=
  let t := refineCond a c true
  let f := refineCond a c false
  let x := a.regVals src
  let y := a.regVals dst
  let n := a.nextVal
  let candidates := cmovCandidates t x n ++ cmovCandidates f y n
  let common := candidates.filter fun e => cmovCheck t w x n e && cmovCheck f w y n e
  let sx := w == .w64 && a.sext32.contains x && a.sext32.contains y
  { base with
    diffs := common ++ base.diffs,
    sext32 := if sx then n :: base.sext32 else base.sext32 }

theorem cmovPost_sound {maxRid globals s a env w c dst src base}
    (hs : Satisfies maxRid globals s a env) :
    let v := writeBits w (s.regs.get dst) (if evalCond c s.flags then s.regs.get src else s.regs.get dst)
    let s' := { s with pc := s.pc+1, regs := s.regs.set dst v }
    let env' := fun k => if k == a.nextVal then v else env k
    Satisfies maxRid globals s' base env' →
    Satisfies maxRid globals s' (cmovPost a w c dst src base) env' := by
  intro v s' env' hb
  refine { hb with sext32 := ?sxProof, diffs := fun e he => ?_ }
  case sxProof =>
    intro k hk
    simp only [cmovPost] at hk
    split at hk
    · rename_i sx
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at sx
      rcases List.mem_cons.mp hk with rfl | old
      · simp only [env', beq_self_eq_true, ↓reduceIte, v, sx.1.1, writeBits, hs.regVals]
        split
        · exact hs.sext32 _ sx.1.2
        · exact hs.sext32 _ sx.2
      · exact hb.sext32 _ old
    · exact hb.sext32 _ hk
  simp only [cmovPost, List.mem_append, List.mem_filter, Bool.and_eq_true] at he
  rcases he with ⟨_, ht, hf⟩ | he
  · cases hc : evalCond c s.flags
    · simp only [env', v, hc, Bool.false_eq_true, ↓reduceIte, hs.regVals dst]
      exact cmovCheck_sound _ (refineCond_sound hs hc) hf
    · simp only [env', v, hc, ↓reduceIte, hs.regVals src]
      exact cmovCheck_sound _ (refineCond_sound hs hc) ht
  · exact hb.diffs e he

theorem trunc32_le (v : BitVec 64) : (v &&& 0xffffffff#64) ≤ v := by
  rw [BitVec.le_def, BitVec.toNat_and]
  exact Nat.and_le_left

/-- The edge points at the old source ID, even for an in-place mov. -/
def truncPost (a : AbsState) (w : Width) (src : Reg) (post : AbsState) : AbsState :=
  if w == .w32 && a.regCaps src == .scalar then
    { post with diffs := ⟨a.nextVal, a.regVals src, 0⟩ :: post.diffs }
  else post

theorem truncPost_sound {maxRid globals s a env w dst src post}
    (hwf : a.wf = true) (hs : Satisfies maxRid globals s a env) :
    let v := writeBits w (s.regs.get dst) (s.regs.get src)
    let s' := { s with pc := s.pc+1, regs := s.regs.set dst v }
    let env' := fun k => if k == a.nextVal then v else env k
    Satisfies maxRid globals s' post env' →
    Satisfies maxRid globals s' (truncPost a w src post) env' := by
  intro v s' env' hb
  unfold truncPost
  split
  · next h =>
      refine { hb with diffs := fun e he => ?_ }
      rcases List.mem_cons.mp he with rfl | he
      · simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
        have old : env' (a.regVals src) = env (a.regVals src) :=
          env_upd_old (hwf.1.1.1.1.1.1 src (Reg.mem_all src)).1
        have fresh : env' a.nextVal = v := by simp [env']
        have hw : w = .w32 := eq_of_beq (Bool.and_eq_true_iff.mp h).1
        simp only [DiffEdge.holds, fresh, old, Nat.add_zero, v, hw, hs.regVals]
        exact BitVec.le_def.mp (trunc32_le _)
      · exact hb.diffs e he
  · exact hb

def stackIndexIv (a : AbsState) (m : MemOp) : Interval :=
  match m.index with
  | none => .singleton 0
  | some ix => a.getInterval (a.regVals ix)

/-- Check the complete byte range before reducing the index product to machine
    width. The declared region itself must already be allocated at this PC. -/
def checkArray (arrays : List StackArray) (a : AbsState) (m : MemOp) : Bool :=
  let iv := stackIndexIv a m
  let start := a.spDelta + m.disp
  m.base == some .rsp && m.global.isNone && [1,2,4,8].contains m.scale &&
  m.index.all (fun r => r != .rsp && a.regCaps r == .scalar) &&
  decide (0 ≤ m.disp ∧ m.disp < 2^31 ∧ iv.hi.toNat * m.scale < 2^64) &&
  arrays.any fun ar =>
    ar.elem == m.width.bytes &&
    decide (a.spDelta ≤ ar.base ∧ ar.base + ar.len ≤ 0 ∧
      ar.base ≤ start + (iv.lo.toNat * m.scale : Nat) ∧
      start + (iv.hi.toNat * m.scale : Nat) + m.width.bytes ≤ ar.base + ar.len) &&
    a.slots.all (fun q => decide (ar.disjoint q.off 8))

theorem checkArray_sound {maxRid globals s a env arrays m}
    (hs : Satisfies maxRid globals s a env) (h : checkArray arrays a m = true) :
    m.inFrame s = true ∧
    (∃ ar ∈ arrays, ar.base ≤ m.stackAddr s ∧ m.stackAddr s + m.width.bytes ≤ ar.base + ar.len) ∧
    ∀ q ∈ a.slots, q.off + 8 ≤ m.stackAddr s ∨ m.stackAddr s + m.width.bytes ≤ q.off := by
  simp only [checkArray, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    decide_eq_true_eq, StackArray.disjoint] at h
  obtain ⟨⟨⟨⟨_, scale⟩, _⟩, _, _, bound⟩, ar, har, ⟨_, frame, top, lo, hi⟩, slots⟩ := h
  let ix := m.stackIndex s
  have iv : (stackIndexIv a m).contains ix := by
    simp only [stackIndexIv, ix, MemOp.stackIndex]
    cases m.index with
    | none => exact Interval.singleton_contains _
    | some r => dsimp only; rw [hs.regVals r]; exact hs.getInterval_sound _
  have l := Nat.mul_le_mul_right m.scale (BitVec.le_def.mp iv.1)
  have u := Nat.mul_le_mul_right m.scale (BitVec.le_def.mp iv.2)
  have sc : m.scale < 2^64 := by simp at scale; omega
  have prod := Nat.lt_of_le_of_lt u bound
  have addr : m.stackAddr s = a.spDelta + m.disp + (ix.toNat * m.scale : Nat) := by
    rw [MemOp.stackAddr, hs.spDelta, BitVec.toNat_mul, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt sc, Nat.mod_eq_of_lt prod]
  have left : ar.base ≤ m.stackAddr s := by omega
  have right : m.stackAddr s + m.width.bytes ≤ ar.base + ar.len := by omega
  refine ⟨?_, ⟨ar, har, left, right⟩, ?_⟩
  · simp only [MemOp.inFrame, decide_eq_true_eq, hs.spDelta]; omega
  · intro q hq
    have := slots q hq
    omega

def initializedArrays (arrays : List StackArray) (a : AbsState) : List StackArray :=
  arrays.filter fun ar => decide (ar.base + ar.len ≤ a.spDelta + a.initBytes)

theorem checkArray_initialized {maxRid globals s a env arrays m}
    (hs : Satisfies maxRid globals s a env)
    (h : checkArray (initializedArrays arrays a) a m = true) :
    m.initialized s = true := by
  obtain ⟨frame, ⟨ar, mem, _, hi⟩, _⟩ := checkArray_sound hs h
  have endBound := of_decide_eq_true (List.mem_filter.mp mem).2
  simp only [MemOp.inFrame, decide_eq_true_eq, hs.spDelta] at frame
  apply List.all_eq_true.mpr
  intro i hi'
  have := List.mem_range.mp hi'
  exact hs.initialized _ (by omega) (by omega)

theorem stackRead_sound (dw mw : Width) (old bytes off) :
    let val := writeBits dw old (stackRead bytes off mw)
    (movzxMemIv dw mw).contains val ∧ (movzxMemTnum dw mw).contains val := by
  intro val
  cases dw <;> cases mw <;> first
    | exact ⟨Interval.full_contains _, Tnum.unknown_contains _⟩
    | exact readBits_writeBits_u8 _ _ _ (by simp)
    | exact readBits_writeBits_u16 _ _ _ (by simp)
    | exact readBits_writeBits_u32 _ _ _ (by simp)

theorem stackWrite_outside {bytes off n v k} (h : k < off ∨ off + (n : Nat) ≤ k) :
    stackWrite bytes off n v k = bytes k := by
  unfold stackWrite
  split <;> first | rfl | omega

def Width.wide (w : Width) : Bool := w == .w32 || w == .w64

/-- Narrow registers are only read for stores, extensions, CL counts and
    CRC inputs. Keep partial-register semantics available to diff-exec. -/
def Insn.validWidths : Insn → Bool
  | .movReg w .. | .movImm w .. | .cmovReg _ w .. | .lea w .. | .aluImm _ w ..
  | .imulReg w .. | .imulImm w .. | .incDec _ w .. | .cmpReg w .. | .cmpImm w ..
  | .testReg w .. | .cqo w | .divU w .. | .divS w .. | .bswap w .. | .bzhi w .. | .shrx w .. | .shlx w .. | .sarx w ..
  | .mul w .. | .xchg w ..
  | .neg w .. | .callerStackLoad w .. | .rotateCL _ w _ | .vecToGpr _ w _ => w.wide
  | .assertFact (.ltUnsigned x y) | .assertFact (.leUnsigned x y) => x.w.wide && y.w.wide
  | .assertFact (.ltConst x _) | .assertFact (.geConst x _)
  | .assertFact (.nonZero x) | .assertFact (.aligned x _) => x.w.wide
  | .movzxReg w sw .. | .movsxReg w sw .. => w.wide && decide (sw.bits < w.bits)
  | .movzxMem w _ m | .movsxMem w _ m => w.wide && decide (m.width.bits < w.bits)
  | .arrLoad w _ m => w.wide && decide (m.width.bits ≤ w.bits)
  | .loadMem w _ m => w.wide && w == m.width
  | .storeReg w m _ | .storeImm w m _ => w == m.width
  | .aluReg op w _ src => w.wide && (match op with
    | .shl | .shr | .sar => src == .rcx
    | .add | .sub | .and | .or | .xor => true)
  | .aluMem _ _ m | .cmpMem _ m _ => m.width.wide
  | .count _ _ src => src.width.wide
  | .maskedMove wr lane _ k z m =>
      k != .k0 && (!wr || !z) && m.size == .w512 && [1,4,8].contains lane
  | .kmovFromGpr .. => true
  | .setcc .. => false
  | .nop | .unary64 .. | .jmp .. | .jcc .. | .stackStore .. | .stackLoad .. | .arrStore ..
  | .crc32 .. | .vecLoad .. | .vecStore .. | .vecPure | .ucomis .. | .vecPtest .. | .gprToVec .. | .stackZero .. | .adjRsp ..
  | .callSafe .. | .ioSubmit .. | .ioReclaim .. | .trap | .ret | .unsafeOp => true

/-- Only an exact 64-bit address copy preserves a region. Other address
    calculations may still contain bits from the global, base or index. -/
def leaCap (globals : List GlobalSpec) (abs : AbsState) (w : Width) (m : MemOp) : RegCap :=
  if w == .w64 && m.index.isNone && m.disp == 0 then
    match m.global, m.base with
    | some gid, none =>
        match globals.find? (fun g => g.rid == gid) with
        | some g => .ptrRegion gid g.size g.writable g.fields
        | none => .rawPtr
    | none, some base => abs.regCaps base
    | some _, some _ => .rawPtr
    | none, none => .scalar
  else
    let base := if m.global.isSome then .rawPtr else (m.base.map abs.regCaps).getD .scalar
    base.derived ((m.index.map abs.regCaps).getD .scalar)

/-- A sign-extended i32 has only one possible 64-bit representation for
    each low word, even after a 64-bit compare spanning several high words. -/
def AbsState.excludes (abs : AbsState) (w : Width) (r : Reg) (k : BitVec 64) : Bool :=
  let v := abs.regVals r
  let iv := abs.getInterval v
  let tn := abs.getTnum v
  excludesWord w iv tn k || (w == .w32 && abs.sext32.contains v &&
    excludesWord .w64 iv tn (signExtendBits .w32 k))

theorem excludes_sound {maxRid globals s abs env w}
    (hs : Satisfies maxRid globals s abs env) (r : Reg) (k : BitVec 64)
    (h : abs.excludes w r k = true) : readBits w (s.regs.get r) ≠ k := by
  rw [hs.regVals]
  have hi := hs.getInterval_sound (abs.regVals r)
  have ht := hs.getTnum_sound (abs.regVals r)
  simp only [AbsState.excludes, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  rcases h with h | ⟨⟨rfl, mem⟩, h⟩
  · exact excludesWord_sound hi ht h
  · intro eq
    apply excludesWord_sound hi ht h
    rw [readBits_w64, ← eq]
    have low (x : BitVec 64) : signExtendBits .w32 (readBits .w32 x) = signExtendBits .w32 x := by
      unfold signExtendBits readBits Width.mask64; bv_decide
    rw [low, hs.sext32 _ mem]

def AbsState.divSignedSafe (abs : AbsState) (w : Width) (divisor : Reg) : Bool :=
  abs.rdxSignExt == some w && abs.excludes w divisor 0#64 &&
    (abs.excludes w divisor w.mask64 || abs.excludes w .rax w.signBit)

theorem divSignedSafe_sound {maxRid globals s abs env w divisor}
    (hs : Satisfies maxRid globals s abs env) (h : abs.divSignedSafe w divisor = true) :
    (execDivS w (s.regs.get .rax) (s.regs.get .rdx) (s.regs.get divisor)).isSome = true := by
  simp only [AbsState.divSignedSafe, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  have hnz := excludes_sound hs divisor _ h.1.2
  have hov : ¬(readBits w (s.regs.get .rax) = w.signBit ∧
      readBits w (s.regs.get divisor) = w.mask64) := by
    intro bad
    rcases h.2 with hd | ha
    · exact excludes_sound hs divisor _ hd bad.2
    · exact excludes_sound hs .rax _ ha bad.1
  have sign := hs.rdxSignExt
  rw [h.1.1] at sign
  cases w with
  | w8 | w16 => exact False.elim sign
  | w32 => unfold RdxSignExtHolds at sign; rw [sign]; exact divS32_no_fault _ _ hnz hov
  | w64 => unfold RdxSignExtHolds at sign; rw [sign]; exact divS64_no_fault _ _ hnz hov

theorem divSigned_result {w a d b q r} (h : execDivS w a d b = some (q, r)) :
    let iv := if w == .w32 then Interval.u32Any else Interval.full
    let tn := if w == .w32 then Tnum.u32Any else Tnum.unknown
    iv.contains q ∧ tn.contains q ∧ iv.contains r ∧ tn.contains r := by
  by_cases hw : w = .w32
  · subst w
    simp only [execDivS, show (Width.w32 == Width.w8) = false by decide,
      Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    split at h
    · cases h
    cases h
    exact ⟨(writeBits_w32_u32Any _ _).1, (writeBits_w32_u32Any _ _).2,
      (writeBits_w32_u32Any _ _).1, (writeBits_w32_u32Any _ _).2⟩
  · simp only [beq_false_of_ne hw, Bool.false_eq_true, ↓reduceIte]
    exact ⟨Interval.full_contains _, Tnum.unknown_contains _, Interval.full_contains _, Tnum.unknown_contains _⟩

def movsxRegIv (a : AbsState) (dw sw : Width) (src : Reg) : Interval :=
  let iv := a.getInterval (a.regVals src)
  if dw == .w64 && iv.lo == iv.hi then Interval.singleton (signExtendBits sw iv.lo)
  else if dw == .w32 then Interval.u32Any else Interval.full

def movsxPost (a : AbsState) (dw sw : Width) (dst src : Reg) : AbsState :=
  let tn := if dw == .w32 then Tnum.u32Any else Tnum.unknown
  let post := a.writeFresh dst (movsxRegIv a dw sw src) tn (a.regCaps src).derived true
  if dw == .w64 && sw == .w32 then { post with sext32 := a.nextVal :: a.sext32 } else post

theorem movsxRegIv_sound {maxRid globals s a env} (hs : Satisfies maxRid globals s a env)
    (dw sw : Width) (dst src : Reg) :
    (movsxRegIv a dw sw src).contains (writeBits dw (s.regs.get dst) (signExtendBits sw (s.regs.get src))) := by
  simp only [movsxRegIv, Bool.and_eq_true, beq_iff_eq]
  split
  · rename_i h
    have hi := hs.getInterval_sound (a.regVals src)
    have eq := BitVec.le_antisymm hi.1 (h.2.symm ▸ hi.2)
    rw [hs.regVals src, ← eq, h.1]
    exact Interval.singleton_contains _
  · cases dw <;> simp [writeBits, Interval.u32Any, Interval.full, Interval.contains] <;> bv_decide

def bzhiPost (a : AbsState) (w : Width) (d r c : Reg) : AbsState :=
  let base := a.writeFresh d Interval.full Tnum.unknown ((a.regCaps r).derived (a.regCaps c)) false
  let x := a.getInterval (a.regVals r)
  if x.lo == x.hi && readBits w x.lo == w.mask64 && (a.getInterval (a.regVals c)).hi ≤ 255#64 then
    { base with maskPrefixes := ⟨none, a.nextVal, a.regVals c, w.bits⟩ :: a.maskPrefixes }
  else base

theorem bzhiPost_sound {maxRid globals s a env} (w : Width) (d r c : Reg)
    (hwf : a.wf = true) (hs : Satisfies maxRid globals s a env) :
    let v := bzhiBits w (s.regs.get r) (s.regs.get c)
    Satisfies maxRid globals
      { s with pc := s.pc+1, regs := s.regs.set d v, flags := bzhiFlags w v (s.regs.get c) }
      (bzhiPost a w d r c) (fun k => if k == a.nextVal then v else env k) := by
  intro v
  have base := writeFresh_sound (dst := d) (newVal := v) (iv := Interval.full)
    (tn := Tnum.unknown) (cap := (a.regCaps r).derived (a.regCaps c)) (keepFlags := false)
    (newFlags := bzhiFlags w v (s.regs.get c)) hwf hs (Interval.full_contains _)
    (Tnum.unknown_contains _) derived_valid (by simp)
  unfold bzhiPost
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    refine { base with maskPrefixes := fun p hp => ?_ }
    rcases List.mem_cons.mp hp with rfl | hm
    · simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
      have lt := (hwf.1.1.1.1.1.1 c (Reg.mem_all c)).1
      have hx := hs.getInterval_sound (a.regVals r)
      have ex := BitVec.le_antisymm hx.1 (by rw [h.1.1]; exact hx.2)
      dsimp only [MaskPrefixFact.holds, Option.map, Option.getD]
      rw [env_upd_old lt, ite_eq_left (by simp)]
      unfold v
      rw [hs.regVals, hs.regVals, ← ex]
      exact bzhi_prefix w _ _ h.1.2 (BitVec.le_trans (hs.getInterval_sound _).2 h.2)
    · exact base.maskPrefixes p hm
  · exact base

def kmovPost (a : AbsState) (w : MaskWidth) (k : MaskReg) (r : Reg) : AbsState :=
  let added := a.maskPrefixes.filterMap fun p =>
    if p.k.isNone && p.vid == a.regVals r && w.width.bits ≤ p.bits then
      some { p with k := some k, bits := w.width.bits }
    else none
  { a with maskPrefixes := added ++ a.maskPrefixes.filter (fun p => decide (p.k ≠ some k)) }

theorem kmovPost_sound {maxRid globals s a env} (w : MaskWidth) (k : MaskReg) (r : Reg)
    (hs : Satisfies maxRid globals s a env) :
    Satisfies maxRid globals (s.kmov w k r) (kmovPost a w k r) env := by
  refine { hs with maskPrefixes := fun p hp => ?_ }
  rcases List.mem_append.mp hp with h | h
  · obtain ⟨q,hq,eq⟩ := List.mem_filterMap.mp h
    split at eq
    · rename_i cond
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, decide_eq_true_eq] at cond
      cases eq
      have pre := hs.maskPrefixes q hq
      simp only [MaskPrefixFact.holds, cond.1.1, Option.map, Option.getD, cond.1.2] at pre
      intro j hj
      simp only [MachineState.kmov, Option.map, Option.getD, beq_self_eq_true, ↓reduceIte,
        readBits_low _ _ j hj, hs.regVals]
      exact pre j (Nat.lt_of_lt_of_le hj cond.2)
    · contradiction
  · obtain ⟨hm,hne⟩ := List.mem_filter.mp h
    have pre := hs.maskPrefixes p hm
    unfold MaskPrefixFact.holds at pre ⊢
    cases he : p.k with
    | none => rw [he] at pre; exact pre
    | some l =>
      have ne : l.index ≠ k.index := by
        have : l ≠ k := by intro h; exact of_decide_eq_true hne (by rw [he,h])
        cases l <;> cases k <;> first | contradiction | decide
      rw [he] at pre
      simp only [MachineState.kmov, Option.map, beq_false_of_ne ne, Bool.false_eq_true, ↓reduceIte]
      exact pre

/-- Exact no-wrap subtraction supplies count + index = length. A second
    slice may have a larger length. Static slack also suffices. -/
def prefixFits (a : AbsState) (count len lanes : Nat) (ix : Option Reg) : Bool :=
  let n := min (a.getInterval count).hi.toNat lanes
  match ix with
  | none => checkSlack a count len 0 || decide (n ≤ (a.getInterval len).lo.toNat)
  | some i => checkSlack a (a.regVals i) len n || a.sums.any fun se =>
      checkSlack a count se.a 0 && se.b == a.regVals i && checkSlack a se.sum len 0

def checkMasked (a : AbsState) (wr : Bool) (lane : Nat) (k : MaskReg) (m : VecMem) : Bool :=
  let lanes := m.size.bytes / lane
  a.maskPrefixes.any fun p =>
    decide (p.k = some k ∧ lanes ≤ p.bits) &&
    ((a.getInterval p.count).hi == 0#64 ||
      (m.addr.global.isNone && m.addr.disp == 0 &&
       match m.addr.base with
       | none => false
       | some b => match a.regCaps b with
         | .sliceRegion rid len es writable =>
            a.liveRegs.contains rid && (!wr || writable) && lane == es &&
            (m.addr.index.isNone || m.addr.scale == es) &&
            prefixFits a p.count len lanes m.addr.index
         | _ => false))

theorem prefixFits_sound {maxRid globals s a env count len lanes ix j}
    (hs : Satisfies maxRid globals s a env) (hj : j < lanes) (hc : j < (env count).toNat)
    (h : prefixFits a count len lanes ix = true) :
    ((ix.map s.regs.get).getD 0#64).toNat + (j+1) ≤ (env len).toNat := by
  have hi := BitVec.le_def.mp (hs.getInterval_sound count).2
  cases ix with
  | none =>
    simp only [prefixFits, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [Option.map, Option.getD, BitVec.toNat_zero]
    rcases h with h | h
    · have := checkSlack_sound hs h; omega
    · have := BitVec.le_def.mp (hs.getInterval_sound len).1; omega
  | some i =>
    simp only [prefixFits, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Option.map, Option.getD, hs.regVals]
    rcases h with h | ⟨se,hm,⟨ha,hb⟩,h⟩
    · have := checkSlack_sound hs h; omega
    · have eq := hs.sums se hm
      rw [hb] at eq
      have := checkSlack_sound hs ha
      have := checkSlack_sound hs h
      omega

theorem activeLane_sound {maxRid globals s a env wr lane k m j}
    (hs : Satisfies maxRid globals s a env) (h : checkMasked a wr lane k m = true)
    (hj : j < m.size.bytes / lane) (onBit : (s.kregs k.index).getLsbD j = true) :
    let start := (evalMemAddr s.regs s.mem m.addr).toNat + j*lane
    start + lane < 2^64 ∧
      (findValidRegion s.mem (BitVec.ofNat 64 start) lane wr maxRid).isSome = true := by
  intro start
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨hk,bits⟩,h⟩ := h
  have mask := hs.maskPrefixes p hp
  simp only [MaskPrefixFact.holds, hk, Option.map, Option.getD] at mask
  have hc := (mask j (Nat.lt_of_lt_of_le hj bits)).mp onBit
  rcases h with hz | ⟨⟨hg,hd⟩,h⟩
  · have hi := (hs.getInterval_sound p.count).2
    rw [hz] at hi
    have := BitVec.le_def.mp hi
    change (env p.count).toNat ≤ 0 at this
    omega
  cases hb : m.addr.base with
  | none => simp [hb] at h
  | some b =>
    rw [hb] at h
    have cap := hs.regCaps b
    cases he : a.regCaps b <;> simp only [he, Bool.false_eq_true] at h
    case sliceRegion rid len es writable =>
      rw [he] at cap
      obtain ⟨lt,_,eslt,r,hr,alive,base,hlen,nw,perm,fields⟩ := cap
      simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨⟨⟨live,hw⟩,rfl⟩,scale⟩,fit⟩ := h
      obtain ⟨_,r',hr',_,nf,_⟩ := hs.liveRegs rid live
      rw [hr] at hr'; cases hr'
      let idx := (m.addr.index.map s.regs.get).getD 0
      have bound : idx.toNat + (j+1) ≤ (env len).toNat := prefixFits_sound hs hj hc fit
      have mul := Nat.mul_le_mul_right lane bound
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, ← hlen] at mul
      have ea : evalMemAddr s.regs s.mem m.addr = r.base + idx * BitVec.ofNat 64 lane := by
        unfold evalMemAddr
        rcases scale with hn | hscl
        · simp [idx, hg, hb, base, hd, hn]
        · cases hx : m.addr.index <;> simp [idx, hg, hb, base, hd, hx, hscl]
      have addr : start = r.base.toNat + idx.toNat * lane + j*lane := by
        unfold start
        rw [ea, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt eslt,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      refine ⟨by omega, findValidRegion_isSome lt ?_⟩
      have hw' : (!wr || r.writable) = true := by
        rcases hw with h | h
        · simp [h]
        · simp [perm h]
      simp only [Mem.canAccess, hr, alive, nf, hw', Bool.not_false, Bool.true_and,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show start < 2^64 by omega), fields, rawWriteOK,
        List.all_nil, Bool.or_true, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      omega

def returnPost (a post : AbsState) : RetBound → AbsState
  | .none => post
  | .atMost k => { post with intervals := (post.regVals .rax, ⟨0, k⟩) :: post.intervals }
  | .below r => { post with diffs := ⟨post.regVals .rax, a.regVals r, 1⟩ :: post.diffs }

theorem returnPost_sound {maxRid globals s a env t post env' bound}
    (hwf : a.wf = true) (hs : Satisfies maxRid globals s a env)
    (hp : Satisfies maxRid globals t post env') (old : ∀ v, v < a.nextVal → env' v = env v)
    (ok : RetBound.accepts s.regs (t.regs.get .rax) bound = true) :
    Satisfies maxRid globals t (returnPost a post bound) env' := by
  cases bound with
  | none => exact hp
  | atMost k =>
    refine { hp with intervals := fun p h => ?_ }
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨by simp [BitVec.le_def], by rw [← hp.regVals]; exact of_decide_eq_true ok⟩
    · exact hp.intervals p h
  | below r =>
    refine { hp with diffs := fun d h => ?_ }
    rcases List.mem_cons.mp h with rfl | h
    · simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
      have lt := (hwf.1.1.1.1.1.1 r (Reg.mem_all r)).1
      simp only [DiffEdge.holds, old _ lt, ← hs.regVals r, ← hp.regVals]
      exact BitVec.lt_def.mp (of_decide_eq_true ok)
    · exact hp.diffs d h

def remPost (a post : AbsState) (d : Reg) : AbsState :=
  { post with diffs := ⟨post.regVals .rdx, a.regVals d, 1⟩ :: post.diffs }

theorem execDivU_rem {w x y d q r} (wide : w = Width.w32 ∨ w = .w64)
    (h : execDivU w x y d = some (q,r)) : r.toNat < d.toNat := by
  have small : (w == Width.w8) = false := by rcases wide with rfl | rfl <;> decide
  have mask : (readBits w d).toNat ≤ d.toNat := by
    rw [← BitVec.le_def]; unfold readBits; bv_decide
  have write (n : Nat) : (writeBits w y (BitVec.ofNat 64 n)).toNat ≤ n := by
    have le : writeBits w y (BitVec.ofNat 64 n) ≤ BitVec.ofNat 64 n := by
      rcases wide with rfl | rfl <;> simp only [writeBits] <;> bv_decide
    exact Nat.le_trans (BitVec.le_def.mp le) (Nat.mod_le _ _)
  unfold execDivU at h
  simp only [small, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · rename_i nz
    simp only [beq_iff_eq] at nz
    split at h
    · cases h
    · cases h
      exact Nat.lt_of_le_of_lt (write _) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero nz)) mask)

theorem remPost_sound {maxRid globals s a env t post env' d}
    (hs : Satisfies maxRid globals s a env) (hp : Satisfies maxRid globals t post env')
    (old : env' (a.regVals d) = env (a.regVals d))
    (lt : (t.regs.get .rdx).toNat < (s.regs.get d).toNat) :
    Satisfies maxRid globals t (remPost a post d) env' := by
  refine { hp with diffs := fun e h => ?_ }
  rcases List.mem_cons.mp h with rfl | h
  · simp only [DiffEdge.holds, old, ← hs.regVals d, ← hp.regVals]
    exact lt
  · exact hp.diffs e h

/-- Check a single instruction at `pc` against the certificate `cert`. -/
def checkInsn (prog : Array Insn) (cert : Certificate) (pc : Nat) (ins : Insn) : Bool :=
  match cert.invs[pc]? with
  | none => false
  | some abs =>
      if !abs.wf then false
      else if !ins.validWidths then false
      else if !ins.stackSafe then false
      else
        let fallRen := cert.fallRens.getD pc []
        let brRen := cert.branchRens.getD pc []
        let checkNext (targetPc : Nat) (post : AbsState) (ren : List (ValId × ValId)) : Bool :=
          match cert.invs[targetPc]? with
          | none => false
          | some tgt => decide (targetPc < prog.size) && subsumes post tgt ren
        match ins with
        | .assertFact f => checkAssertFact abs f && checkNext (pc + 1) abs fallRen
        | .nop => checkNext (pc + 1) abs fallRen
        | .movReg w dst src =>
            if dst == .rsp then false
            else
              let post :=
                if w == .w64 then abs.copyReg dst (abs.regVals src) (abs.regCaps src)
                else
                  let iv := (abs.getInterval (abs.regVals src)).truncateBits w
                  let tn := (abs.getTnum (abs.regVals src)).truncateBits w
                  truncPost abs w src (abs.writeFresh dst iv tn (abs.regCaps src).derived true)
              checkNext (pc + 1) post fallRen
        | .movImm w dst imm =>
            if dst == .rsp then false
            else
              let v := BitVec.ofInt 64 imm
              let iv := (Interval.singleton v).truncateBits w
              let tn := (Tnum.const v).truncateBits w
              let post := abs.writeFresh dst iv tn .scalar true
              checkNext (pc + 1) post fallRen
        | .movzxReg dstW srcW dst src =>
            if dst == .rsp then false
            else
              checkNext (pc + 1) (abs.writeFresh dst (movzxRegIv abs dstW srcW src) (movzxRegTnum abs dstW srcW src) (abs.regCaps src).derived true) fallRen
        | .movzxMem dstW dst memOp =>
            if dst == .rsp then false
            else if !checkMemAccess cert.maxRid cert.globals abs memOp false then false
            else
              checkNext (pc + 1) (abs.writeFresh dst (movzxMemIv dstW memOp.width) (movzxMemTnum dstW memOp.width) .scalar true) fallRen
        | .movsxReg dstW srcW dst src =>
            if dst == .rsp then false
            else checkNext (pc + 1) (movsxPost abs dstW srcW dst src) fallRen
        | .movsxMem dstW dst memOp =>
            if dst == .rsp then false
            else if !checkMemAccess cert.maxRid cert.globals abs memOp false then false
            else
              let iv := if dstW == .w32 then Interval.u32Any else Interval.full
              let tn := if dstW == .w32 then Tnum.u32Any else Tnum.unknown
              checkNext (pc + 1) (abs.writeFresh dst iv tn .scalar true) fallRen
        | .cmovReg cond w dst src =>
            if dst == .rsp then false
            else
              let ivDst := (refineCond abs cond false).getInterval (abs.regVals dst)
              let ivSrc := (refineCond abs cond true).getInterval (abs.regVals src)
              let iv := (ivDst.join ivSrc).truncateBits w
              let tn := (((refineCond abs cond false).getTnum (abs.regVals dst)).join ((refineCond abs cond true).getTnum (abs.regVals src))).truncateBits w
              let base := abs.writeFresh dst iv tn ((abs.regCaps dst).derived (abs.regCaps src)) true
              checkNext (pc + 1) (cmovPost abs w cond dst src base) fallRen
        | .loadMem w dst memOp =>
            if dst == .rsp then false
            else if !checkMemAccess cert.maxRid cert.globals abs memOp false then false
            else
              let iv := if w == .w32 then Interval.u32Any else Interval.full
              let tn := if w == .w32 then Tnum.u32Any else Tnum.unknown
              checkNext (pc + 1) (abs.writeFresh dst iv tn .scalar true) fallRen
        | .storeReg _ memOp src =>
            if !checkMemAccess cert.maxRid cert.globals abs memOp true then false
            else abs.regCaps src == .scalar && checkNext (pc + 1) abs fallRen
        | .storeImm _ memOp _ =>
            if !checkMemAccess cert.maxRid cert.globals abs memOp true then false
            else checkNext (pc + 1) abs fallRen
        | .lea w dst memOp =>
            if dst == .rsp then false
            else
              let cap := leaCap cert.globals abs w memOp
              let iv := if w == .w32 then Interval.u32Any else Interval.full
              let tn := if w == .w32 then Tnum.u32Any else Tnum.unknown
              checkNext (pc + 1) (abs.writeFresh dst iv tn cap true) fallRen
        | .aluReg op w dst src =>
            if dst == .rsp then false
            else checkNext (pc + 1) (stepAluRegAbs abs op w dst src) fallRen
        | .aluImm op w dst imm =>
            if dst == .rsp then false
            else checkNext (pc + 1) (stepAluImmAbs abs op w dst imm) fallRen
        | .imulReg w dst src =>
            if dst == .rsp then false
            else
              let iv := if w == .w32 then Interval.u32Any else Interval.full
              let tn := if w == .w32 then Tnum.u32Any else Tnum.unknown
              checkNext (pc + 1) (abs.writeFresh dst iv tn ((abs.regCaps dst).derived (abs.regCaps src)) false) fallRen
        | .imulImm w dst src imm =>
            if dst == .rsp then false
            else
              let iv := (abs.getInterval (abs.regVals src)).mulConstBits (BitVec.ofInt 64 imm) w
              let tn := if w == .w32 then Tnum.u32Any else Tnum.unknown
              let base := abs.writeFresh dst iv tn (abs.regCaps src).derived false
              let post := if w == .w64 then recordScale abs base src (BitVec.ofInt 64 imm).toNat else base
              checkNext (pc + 1) post fallRen
        | .incDec isInc w dst =>
            if dst == .rsp then false
            else
              let op := if isInc then AluOp.add else AluOp.sub
              checkNext (pc + 1) (stepAluImmAbs abs op w dst 1) fallRen
        | .cmpMem _ memOp _ =>
            if !checkMemAccess cert.maxRid cert.globals abs memOp false then false
            else checkNext (pc + 1) { abs with flags := .none } fallRen
        | .setcc .. => false
        | .rotateCL _ w dst =>
            if dst == .rsp then false
            else checkNext (pc+1) (abs.writeFresh dst (aluRegIv w)
              (if w == .w32 then Tnum.u32Any else Tnum.unknown) ((abs.regCaps dst).derived (abs.regCaps .rcx)) false) fallRen
        | .mul _ src => checkNext (pc+1) (abs.writePair .rax .rdx src) fallRen
        | .xchg _ l r => checkNext (pc+1) (abs.writePair l r r) fallRen
        | .neg _ dst | .unary64 dst _ =>
            if dst == .rsp then false
            else checkNext (pc+1) (abs.writeFresh dst Interval.full Tnum.unknown (abs.regCaps dst).derived false) fallRen
        | .cmpReg w lhs rhs =>
            let post := { abs with flags := .cmpVals w (abs.regVals lhs) (abs.regVals rhs) }
            checkNext (pc + 1) post fallRen
        | .cmpImm w lhs imm =>
            let post := { abs with flags := .cmpImm w (abs.regVals lhs) (BitVec.ofInt 64 imm) }
            checkNext (pc + 1) post fallRen
        | .testReg w lhs rhs =>
            let fl := if lhs == rhs then FlagFact.cmpImm w (abs.regVals lhs) 0#64 else .none
            checkNext (pc + 1) { abs with flags := fl } fallRen
        | .cqo w =>
            if w != .w32 && w != .w64 then false
            else
              let iv := if w == .w32 then Interval.u32Any else Interval.full
              let tn := if w == .w32 then Tnum.u32Any else Tnum.unknown
              let post := { abs.writeFresh .rdx iv tn .scalar true with rdxSignExt := some w }
              checkNext (pc + 1) post fallRen
        | .divU w divisor =>
            let vDiv := abs.regVals divisor
            let vRdx := abs.regVals .rdx
            let ivDiv := abs.getInterval vDiv
            let tnDiv := abs.getTnum vDiv
            let ivRdx := abs.getInterval vRdx
            let safe : Bool :=
              match w with
              | .w64 =>
                  (ivDiv.lo ≥ 1#64 || tnDiv.isNonZero) &&
                  (ivRdx.hi < ivDiv.lo || ivRdx.hi == 0#64 || proveDiffLe vRdx vDiv 1 abs.diffs)
              | .w32 =>
                  ivDiv.fitsInBits .w32 && ivRdx.fitsInBits .w32 &&
                  (ivDiv.lo ≥ 1#64 || tnDiv.isNonZero) &&
                  (ivRdx.hi < ivDiv.lo || ivRdx.hi == 0#64 || proveDiffLe vRdx vDiv 1 abs.diffs)
              | _ => false
            if !safe then false
            else
              let iv := if w == .w32 then Interval.u32Any else Interval.full
              let tn := if w == .w32 then Tnum.u32Any else Tnum.unknown
              let post1 := abs.writeFresh .rax iv tn (abs.divCap divisor) false
              let post2 := post1.writeFresh .rdx iv tn (abs.divCap divisor) false
              checkNext (pc + 1) (remPost abs post2 divisor) fallRen
        | .divS w divisor =>
            if !abs.divSignedSafe w divisor then false
            else
              let iv := if w == .w32 then Interval.u32Any else Interval.full
              let tn := if w == .w32 then Tnum.u32Any else Tnum.unknown
              let post1 := abs.writeFresh .rax iv tn (abs.divCap divisor) false
              let post2 := post1.writeFresh .rdx iv tn (abs.divCap divisor) false
              checkNext (pc + 1) post2 fallRen
        | .jmp target =>
            checkNext target abs brRen
        | .jcc cond target =>
            let postTaken := refineCond abs cond true
            let postFall  := refineCond abs cond false
            checkNext target postTaken brRen && checkNext (pc + 1) postFall fallRen
        | .stackStore r disp push =>
            let sp := if push then abs.spDelta - 8 else abs.spDelta
            let addr := sp + disp
            if disp < 0 || disp % 8 != 0 || addr + 8 > 0 then false else
            let slots := ⟨addr, abs.regVals r, abs.regCaps r⟩ :: abs.slots.filter (·.off != addr)
            checkNext (pc+1) { abs with spDelta := sp, initBytes := if push then 0 else abs.initBytes, slots } fallRen
        | .stackLoad r disp pop =>
            let addr := abs.spDelta + disp
            let sp := if pop then abs.spDelta + 8 else abs.spDelta
            if invalidStackLoad r disp addr pop then false else
            (decide (addr + 8 ≤ 0) || cert.callerArgs.any (·.slot.off == addr)) &&
            match abs.slots.find? (·.off == addr) with
            | none => false
            | some p =>
              checkNext (pc+1) { abs.copyReg r p.vid p.cap with
                spDelta := sp, initBytes := if pop then 0 else abs.initBytes, slots := abs.slots.filter (fun q => sp ≤ q.off) } fallRen
        | .callerStackLoad w dst off =>
            let addr : Int := 8 + off.toNat
            if invalidStackLoad dst (addr - abs.spDelta) addr false then false else
            cert.callerArgs.any (·.slot.off == addr) &&
            match abs.slots.find? (·.off == addr) with
            | none => false
            | some p =>
              -- A full load retains the caller's value ID (notably slice lengths).
              -- Truncation needs a fresh value and cannot preserve a pointer.
              let post := if w == .w64 then abs.copyReg dst p.vid p.cap else
                abs.writeFresh dst (aluRegIv w)
                  (if w == .w32 then Tnum.u32Any else Tnum.unknown) p.cap.derived true
              checkNext (pc+1) post fallRen
        | .arrLoad w dst m =>
            dst != .rsp && checkArray (initializedArrays cert.arrays abs) abs m &&
            checkNext (pc+1) (abs.writeFresh dst (movzxMemIv w m.width) (movzxMemTnum w m.width)) fallRen
        | .arrStore m src _ =>
            src.all (fun r => abs.regCaps r == .scalar) &&
            checkArray cert.arrays abs m && checkNext (pc+1) abs fallRen
        | .stackZero n =>
            decide (0 < n ∧ n ≤ 4096 ∧ n % 8 = 0 ∧ abs.spDelta + n ≤ 0) &&
            abs.slots.all (fun q => decide (q.off + 8 ≤ abs.spDelta ∨ abs.spDelta + n ≤ q.off)) &&
            checkNext (pc+1) { abs.writeFresh .r11 Interval.full Tnum.unknown .scalar false with initBytes := n } fallRen
        | .adjRsp delta =>
            let sp := abs.spDelta + delta
            checkNext (pc+1) { abs with spDelta := sp, initBytes := 0, flags := .none, slots := abs.slots.filter (fun q => max sp abs.spDelta ≤ q.off) } fallRen
        | .bswap w dst =>
            dst != .rsp && (w == .w32 || w == .w64) &&
              checkNext (pc+1) (abs.writeFresh dst (aluRegIv w)
                (if w == .w32 then Tnum.u32Any else Tnum.unknown) (abs.regCaps dst).derived true) fallRen
        | .count op dst src =>
            dst != .rsp && (src.width == .w32 || src.width == .w64) &&
              checkScalar cert.maxRid cert.globals abs src && (!op.isScan || scanNonZero abs src) &&
              checkNext (pc+1) (abs.writeFresh dst (countInterval op src.width) Tnum.u8Any .scalar false) fallRen
        | .crc32 dst src =>
            dst != .rsp && checkScalar cert.maxRid cert.globals abs src &&
              checkNext (pc+1) (abs.writeFresh dst Interval.u32Any Tnum.u32Any .scalar true) fallRen
        | .aluMem _ dst m =>
            dst != .rsp && checkScalar cert.maxRid cert.globals abs (.mem m) &&
              checkNext (pc+1) (abs.writeFresh dst (aluRegIv m.width)
                (if m.width == .w32 then Tnum.u32Any else Tnum.unknown) (abs.regCaps dst).derived false) fallRen
        | .ucomis .. => checkNext (pc+1) { abs with flags := .none } fallRen
        | .vecPure => checkNext (pc+1) abs fallRen
        | .gprToVec src =>
            src != .rsp && abs.regCaps src == .scalar && checkNext (pc+1) abs fallRen
        | .vecLoad aligned m =>
            checkVecAccess cert.maxRid cert.globals abs false aligned m &&
              checkNext (pc+1) abs fallRen
        | .vecStore aligned m =>
            checkVecAccess cert.maxRid cert.globals abs true aligned m &&
              checkNext (pc+1) (vecStorePost abs m) fallRen
        | .vecPtest aligned m =>
            m.all (checkVecAccess cert.maxRid cert.globals abs false aligned) &&
              checkNext (pc+1) { abs with flags := .none } fallRen
        | .vecToGpr dst w bits =>
            dst != .rsp && (w == .w32 || w == .w64) && decide (bits.bits ≤ w.bits) &&
              checkNext (pc+1) (abs.writeFresh dst (movzxMemIv w bits) (movzxMemTnum w bits) .scalar true) fallRen
        | .bzhi w d r c =>
            d != .rsp && checkNext (pc+1) (bzhiPost abs w d r c) fallRen
        | .kmovFromGpr w k r => checkNext (pc+1) (kmovPost abs w k r) fallRen
        | .maskedMove wr lane _ k _ m =>
            checkMasked abs wr lane k m && checkNext (pc+1) abs fallRen
        | .shrx w dst src count =>
            let k := abs.getInterval (abs.regVals count)
            let iv := if k.lo == k.hi then (abs.getInterval (abs.regVals src)).shrConstBits k.lo w
                      else aluRegIv w
            dst != .rsp && (w == .w32 || w == .w64) &&
              checkNext (pc+1) (abs.writeFresh dst iv
                (if w == .w32 then Tnum.u32Any else Tnum.unknown) ((abs.regCaps src).derived (abs.regCaps count)) true) fallRen
        | .shlx w dst src count =>
            let k := abs.getInterval (abs.regVals count)
            let iv := if k.lo == k.hi then (abs.getInterval (abs.regVals src)).shlConstBits k.lo w
                      else aluRegIv w
            dst != .rsp && (w == .w32 || w == .w64) &&
              checkNext (pc+1) (abs.writeFresh dst iv
                (if w == .w32 then Tnum.u32Any else Tnum.unknown) ((abs.regCaps src).derived (abs.regCaps count)) true) fallRen
        | .sarx w dst src count =>
            dst != .rsp && (w == .w32 || w == .w64) &&
              checkNext (pc+1) (abs.writeFresh dst (aluRegIv w)
                (if w == .w32 then Tnum.u32Any else Tnum.unknown) ((abs.regCaps src).derived (abs.regCaps count)) true) fallRen
        | .callSafe _ io argChecks _ bound =>
            if !(argChecks.all (checkCallArg cert.maxRid abs)) then false
            else
              let clobberPost :=
                Reg.all.foldl (fun st r =>
                  if r.isCallerSaved then st.writeFresh r Interval.full Tnum.unknown .scalar false
                  else st) { abs with maskPrefixes := [], flags := .none, rdxSignExt := none, liveRegs := callLive abs io argChecks, pending := callPending abs io argChecks }
              checkNext (pc + 1) (returnPost abs clobberPost bound) fallRen
        | .ioSubmit r =>
            let ridOpt : Option RegionId :=
              match abs.regCaps r with
              -- Ownership changes require a unique base, even for empty buffers.
              | .ptrRegion rid _ true _ | .sliceRegion rid _ _ true => some rid
              | _ => none
            match ridOpt with
            | none => false
            | some rid =>
                if !abs.liveRegs.contains rid then false
                else
                  let post := { abs with liveRegs := abs.liveRegs.filter (· != rid), pending := rid :: abs.pending }
                  checkNext (pc + 1) post fallRen
        | .ioReclaim r =>
            let ridOpt : Option RegionId :=
              match abs.regCaps r with
              -- Ownership changes require a unique base, even for empty buffers.
              | .ptrRegion rid _ true _ | .sliceRegion rid _ _ true => some rid
              | _ => none
            match ridOpt with
            | none => false
            | some rid =>
                if !abs.pending.contains rid then false else
                let post := { abs with liveRegs := rid :: abs.liveRegs, pending := abs.pending.filter (· != rid) }
                checkNext (pc + 1) post fallRen
        | .trap => true
        | .ret => abs.spDelta == 0 && Reg.saved.all (fun r => abs.regVals r == r.toNat)
        | .unsafeOp => false

/-- The state after falling through `ins`, or none if it cannot fall through.
    This mirrors the postconditions of checkInsn and is only used to rebuild
    invariants that a certificate leaves out. It is not trusted: checkInsn
    compares every rebuilt invariant with its own postcondition. -/
def fallPost (globals : List GlobalSpec) (abs : AbsState) (ins : Insn) : Option AbsState :=
  let wordIv (w : Width) := if w == .w32 then Interval.u32Any else Interval.full
  let wordTn (w : Width) := if w == .w32 then Tnum.u32Any else Tnum.unknown
  let word (w : Width) (dst : Reg) (cap : RegCap) (keep : Bool) :=
    abs.writeFresh dst (wordIv w) (wordTn w) cap keep
  let shift (w : Width) (dst src count : Reg) (iv : Interval) :=
    abs.writeFresh dst iv (wordTn w) ((abs.regCaps src).derived (abs.regCaps count)) true
  let owned (r : Reg) : Option RegionId :=
    match abs.regCaps r with
    | .ptrRegion rid _ true _ | .sliceRegion rid _ _ true => some rid
    | _ => none
  match ins with
  | .assertFact _ | .nop | .storeReg .. | .storeImm .. | .arrStore .. | .vecPure | .gprToVec _
  | .vecLoad .. | .maskedMove .. => some abs
  | .movReg w dst src =>
      if w == .w64 then some (abs.copyReg dst (abs.regVals src) (abs.regCaps src))
      else some <| truncPost abs w src <| abs.writeFresh dst
        ((abs.getInterval (abs.regVals src)).truncateBits w)
        ((abs.getTnum (abs.regVals src)).truncateBits w) (abs.regCaps src).derived true
  | .movImm w dst imm =>
      let v := BitVec.ofInt 64 imm
      some (abs.writeFresh dst ((Interval.singleton v).truncateBits w) ((Tnum.const v).truncateBits w) .scalar true)
  | .movzxReg dstW srcW dst src =>
      some (abs.writeFresh dst (movzxRegIv abs dstW srcW src) (movzxRegTnum abs dstW srcW src) (abs.regCaps src).derived true)
  | .movzxMem dstW dst m => some (abs.writeFresh dst (movzxMemIv dstW m.width) (movzxMemTnum dstW m.width) .scalar true)
  | .movsxReg dstW srcW dst src => some (movsxPost abs dstW srcW dst src)
  | .movsxMem w dst _ | .loadMem w dst _ => some (word w dst .scalar true)
  | .cmovReg cond w dst src =>
      let f := refineCond abs cond false
      let t := refineCond abs cond true
      let iv := ((f.getInterval (abs.regVals dst)).join (t.getInterval (abs.regVals src))).truncateBits w
      let tn := ((f.getTnum (abs.regVals dst)).join (t.getTnum (abs.regVals src))).truncateBits w
      some (cmovPost abs w cond dst src
        (abs.writeFresh dst iv tn ((abs.regCaps dst).derived (abs.regCaps src)) true))
  | .lea w dst m => some (word w dst (leaCap globals abs w m) true)
  | .aluReg op w dst src => some (stepAluRegAbs abs op w dst src)
  | .aluImm op w dst imm => some (stepAluImmAbs abs op w dst imm)
  | .imulReg w dst src => some (word w dst ((abs.regCaps dst).derived (abs.regCaps src)) false)
  | .imulImm w dst src imm =>
      let k := BitVec.ofInt 64 imm
      let base := abs.writeFresh dst ((abs.getInterval (abs.regVals src)).mulConstBits k w) (wordTn w)
        (abs.regCaps src).derived false
      some (if w == .w64 then recordScale abs base src k.toNat else base)
  | .incDec isInc w dst => some (stepAluImmAbs abs (if isInc then .add else .sub) w dst 1)
  | .cmpMem .. | .ucomis .. | .vecPtest .. => some { abs with flags := .none }
  | .rotateCL _ w dst => some (abs.writeFresh dst (aluRegIv w) (wordTn w)
      ((abs.regCaps dst).derived (abs.regCaps .rcx)) false)
  | .mul _ src => some (abs.writePair .rax .rdx src)
  | .xchg _ l r => some (abs.writePair l r r)
  | .neg _ dst | .unary64 dst _ =>
      some (abs.writeFresh dst Interval.full Tnum.unknown (abs.regCaps dst).derived false)
  | .cmpReg w lhs rhs => some { abs with flags := .cmpVals w (abs.regVals lhs) (abs.regVals rhs) }
  | .cmpImm w lhs imm => some { abs with flags := .cmpImm w (abs.regVals lhs) (BitVec.ofInt 64 imm) }
  | .testReg w lhs rhs =>
      some { abs with flags := if lhs == rhs then FlagFact.cmpImm w (abs.regVals lhs) 0#64 else .none }
  | .cqo w => some { word w .rdx .scalar true with rdxSignExt := some w }
  | .divU w d | .divS w d =>
      let post := (word w .rax (abs.divCap d) false).writeFresh .rdx (wordIv w) (wordTn w) (abs.divCap d) false
      some (if let .divU .. := ins then remPost abs post d else post)
  | .jcc cond _ => some (refineCond abs cond false)
  | .stackStore r disp push =>
      let sp := if push then abs.spDelta - 8 else abs.spDelta
      let addr := sp + disp
      let slots := ⟨addr, abs.regVals r, abs.regCaps r⟩ :: abs.slots.filter (·.off != addr)
      some { abs with spDelta := sp, initBytes := if push then 0 else abs.initBytes, slots }
  | .stackLoad r disp pop => do
      let sp := if pop then abs.spDelta + 8 else abs.spDelta
      let p ← abs.slots.find? (·.off == abs.spDelta + disp)
      return { abs.copyReg r p.vid p.cap with
        spDelta := sp, initBytes := if pop then 0 else abs.initBytes, slots := abs.slots.filter (fun q => sp ≤ q.off) }
  | .callerStackLoad w dst off => do
      let addr : Int := 8 + off.toNat
      let p ← abs.slots.find? (·.off == addr)
      return if w == .w64 then abs.copyReg dst p.vid p.cap
        else abs.writeFresh dst (aluRegIv w) (wordTn w) p.cap.derived true
  | .arrLoad w dst m => some (abs.writeFresh dst (movzxMemIv w m.width) (movzxMemTnum w m.width))
  | .stackZero n => some { abs.writeFresh .r11 Interval.full Tnum.unknown .scalar false with initBytes := n }
  | .adjRsp delta =>
      let sp := abs.spDelta + delta
      some { abs with spDelta := sp, initBytes := 0, flags := .none, slots := abs.slots.filter (fun q => max sp abs.spDelta ≤ q.off) }
  | .bswap w dst => some (abs.writeFresh dst (aluRegIv w) (wordTn w) (abs.regCaps dst).derived true)
  | .count op dst src => some (abs.writeFresh dst (countInterval op src.width) Tnum.u8Any .scalar false)
  | .crc32 dst _ => some (abs.writeFresh dst Interval.u32Any Tnum.u32Any .scalar true)
  | .aluMem _ dst m => some (abs.writeFresh dst (aluRegIv m.width) (wordTn m.width) (abs.regCaps dst).derived false)
  | .vecStore _ m => some (vecStorePost abs m)
  | .vecToGpr dst w bits => some (abs.writeFresh dst (movzxMemIv w bits) (movzxMemTnum w bits) .scalar true)
  | .bzhi w d r c => some (bzhiPost abs w d r c)
  | .kmovFromGpr w k r => some (kmovPost abs w k r)
  | .shrx w dst src count =>
      let k := abs.getInterval (abs.regVals count)
      some (shift w dst src count (if k.lo == k.hi then (abs.getInterval (abs.regVals src)).shrConstBits k.lo w else aluRegIv w))
  | .shlx w dst src count =>
      let k := abs.getInterval (abs.regVals count)
      some (shift w dst src count (if k.lo == k.hi then (abs.getInterval (abs.regVals src)).shlConstBits k.lo w else aluRegIv w))
  | .sarx w dst src count => some (shift w dst src count (aluRegIv w))
  | .callSafe _ io args _ bound =>
      some <| returnPost abs (Reg.all.foldl (fun st r =>
        if r.isCallerSaved then st.writeFresh r Interval.full Tnum.unknown .scalar false else st)
        { abs with maskPrefixes := [], flags := .none, rdxSignExt := none, liveRegs := callLive abs io args, pending := callPending abs io args }) bound
  | .ioSubmit r => do
      let rid ← owned r
      return { abs with liveRegs := abs.liveRegs.filter (· != rid), pending := rid :: abs.pending }
  | .ioReclaim r => do
      let rid ← owned r
      return { abs with liveRegs := rid :: abs.liveRegs, pending := abs.pending.filter (· != rid) }
  | .setcc .. | .jmp _ | .trap | .ret | .unsafeOp => none

/-- Store the register maps in arrays. Each step wraps the previous maps in a
    closure, so a long run of derived states would otherwise read slowly. -/
def AbsState.flatten (a : AbsState) : AbsState :=
  let vals := (Reg.all.map a.regVals).toArray
  let caps := (Reg.all.map a.regCaps).toArray
  { a with regVals := fun r => vals.getD r.toNat 0, regCaps := fun r => caps.getD r.toNat .scalar }

theorem AbsState.flatten_eq (a : AbsState) : a.flatten = a := by
  cases a
  simp only [AbsState.flatten, AbsState.mk.injEq, and_self, and_true]
  constructor <;> funext r <;> cases r <;> rfl

def maxFacts : Nat := 4096

def AbsState.bounded (a : AbsState) : Bool :=
  a.intervals.length ≤ maxFacts && a.tnums.length ≤ maxFacts && a.diffs.length ≤ maxFacts &&
  a.sums.length ≤ maxFacts && a.scaledBy.length ≤ maxFacts && a.maskPrefixes.length ≤ maxFacts &&
  a.sext32.length ≤ maxFacts && a.slots.length ≤ maxFacts

/-- Rebuild the dense invariant array from a sparse one. A missing entry is
    the fall-through postcondition of the previous PC. This fails if there is
    none, or if the facts outgrow the limit on explicit states. -/
def expandInvs (globals : List GlobalSpec) (prog : Array Insn)
    (sparse : Array (Option AbsState)) : Option (Array AbsState) := do
  let mut invs := Array.emptyWithCapacity sparse.size
  let mut prev : Option AbsState := none
  for a in sparse, pc in [0:sparse.size] do
    let next ← match a with
      | some a => pure a
      | none => do
        let post ← fallPost globals (← prev) (← prog[pc - 1]?)
        guard post.bounded
        pure post.flatten
    invs := invs.push next
    prev := some next
  return invs

/-- Check a single procedure. Module.lean separately verifies its incoming and outgoing contracts.
    Also enforces the 4096-byte (1 OS guard page) stack frame budget at every PC (`-4096 ≤ spDelta ≤ 0`). -/
def certifyProgram (prog : Array Insn) (cert : Certificate) : Bool :=
  decide (prog.size > 0) &&
  decide (cert.invs.size == prog.size) &&
  (List.range prog.size).all (fun pc =>
    match prog[pc]?, cert.invs[pc]? with
    | some ins, some abs =>
        decide (-4096 ≤ abs.spDelta ∧ abs.spDelta ≤ 0) && checkInsn prog cert pc ins
    | _, _ => false)

/-- Every certified register store outside qword spills and every GPR-to-vector move
    reads a scalar in the invariant at that instruction. -/
theorem certifyProgram_scalar_source {prog : Array Insn} {cert : Certificate}
    (h : certifyProgram prog cert = true) {pc : Nat} {a : AbsState} {src : Reg}
    (hp : pc < prog.size) (ha : cert.invs[pc]? = some a)
    (hi : (∃ w m, prog[pc] = .storeReg w m src) ∨ prog[pc] = .gprToVec src ∨
        (∃ m imm, prog[pc] = .arrStore m (some src) imm)) :
    a.regCaps src = .scalar := by
  have hc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 pc (List.mem_range.mpr hp)
  rw [Array.getElem?_eq_getElem hp, ha] at hc
  have chk : checkInsn prog cert pc prog[pc] = true := (Bool.and_eq_true_iff.mp hc).2
  have scalar : (a.regCaps src == .scalar) = true := by
    by_cases hs : (a.regCaps src == .scalar) = true
    · exact hs
    · rcases hi with ⟨w, m, hi⟩ | hi | ⟨m, imm, hi⟩ <;> simp [hi, checkInsn, ha, hs] at chk
  cases hr : a.regCaps src <;> rw [hr] at scalar <;> first | rfl | cases scalar

/-! ## 8. Master Zero-`sorry` Soundness Proof (`certifyProgram_sound`) -/

/-- Helper lemmas for `Mem` updates preserving `MemWF` and `CapValid`. -/
theorem store_preserves_memWF {maxRid globals m rid r off n bits} {v : BitVec bits}
    (hwf : MemWF maxRid globals m) (hreg : m.regions rid = some r) :
    let m' := { m with regions := fun k => if k == rid then some (storeBytesToRegion r off n v) else m.regions k }
    MemWF maxRid globals m' := by
  refine ⟨fun i j ri rj hi hj hne hmi hmj => ?_, fun g hg => ?_⟩
  · by_cases hiR : i = rid <;> by_cases hjR : j = rid
    · exact absurd (hiR.trans hjR.symm) hne
    · subst hiR
      have hjf : (j == i) = false := beq_false_of_ne (Ne.symm hne)
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hmi
      simp only [hjf, Bool.false_eq_true, ↓reduceIte] at hmj
      subst hmi; exact hwf.1 i j r rj hi hj hne hreg hmj
    · subst hjR
      have hif : (i == j) = false := beq_false_of_ne hne
      simp only [hif, Bool.false_eq_true, ↓reduceIte] at hmi
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hmj
      subst hmj; exact hwf.1 i j ri r hi hj hne hmi hreg
    · have hif : (i == rid) = false := beq_false_of_ne hiR
      have hjf : (j == rid) = false := beq_false_of_ne hjR
      simp only [hif, Bool.false_eq_true, ↓reduceIte] at hmi
      simp only [hjf, Bool.false_eq_true, ↓reduceIte] at hmj
      exact hwf.1 i j ri rj hi hj hne hmi hmj
  · rcases hwf.2 g hg with ⟨hlt, rg, hrg, ha, hsz, hnw, hwr, halign⟩
    refine ⟨hlt, ?_⟩
    by_cases hgr : g.rid = rid
    · rw [hgr] at hrg ⊢
      rw [hrg] at hreg; cases hreg
      exact ⟨storeBytesToRegion r off n v, by simp, ha, hsz, hnw, hwr, halign⟩
    · have hf : (g.rid == rid) = false := beq_false_of_ne hgr
      exact ⟨rg, by simp [hf, hrg], ha, hsz, hnw, hwr, halign⟩

theorem store_preserves_capValid {maxRid m rid r off n env val cap bits} {v : BitVec bits}
    (hreg : m.regions rid = some r) (hc : CapValid maxRid m env val cap) :
    let m' := { m with regions := fun k => if k == rid then some (storeBytesToRegion r off n v) else m.regions k }
    CapValid maxRid m' env val cap := by
  cases cap with
  | scalar | rawPtr => trivial
  | optPtr k minB wr fields =>
      dsimp only
      intro hn
      rcases hc hn with ⟨hlt, rk, hrk, ha, hb, hl, hnw, hw⟩
      refine ⟨hlt, ?_⟩
      by_cases hk : k = rid
      · subst hk; rw [hrk] at hreg; cases hreg
        exact ⟨storeBytesToRegion r off n v, by simp, ha, hb, hl, hnw, hw⟩
      · have hf : (k == rid) = false := beq_false_of_ne hk
        exact ⟨rk, by simp [hf, hrk], ha, hb, hl, hnw, hw⟩
  | ptrRegion k minB wr fields =>
      rcases hc with ⟨hlt, rk, hrk, ha, hb, hl, hnw, hw⟩
      refine ⟨hlt, ?_⟩
      by_cases hk : k = rid
      · subst hk; rw [hrk] at hreg; cases hreg
        exact ⟨storeBytesToRegion r off n v, by simp, ha, hb, hl, hnw, hw⟩
      · have hf : (k == rid) = false := beq_false_of_ne hk
        exact ⟨rk, by simp [hf, hrk], ha, hb, hl, hnw, hw⟩
  | sliceRegion k lv es wr =>
      rcases hc with ⟨hlt, hes1, heslt, rk, hrk, ha, hb, hl, hnw, hw⟩
      refine ⟨hlt, hes1, heslt, ?_⟩
      by_cases hk : k = rid
      · subst hk; rw [hrk] at hreg; cases hreg
        exact ⟨storeBytesToRegion r off n v, by simp, ha, hb, hl, hnw, hw⟩
      · have hf : (k == rid) = false := beq_false_of_ne hk
        exact ⟨rk, by simp [hf, hrk], ha, hb, hl, hnw, hw⟩

theorem store_preserves_slots {maxRid m rid r off n env bits} {v : BitVec bits}
    (hreg : m.regions rid = some r) :
    ∀ {stk ps}, SlotsValid maxRid m env stk ps →
      SlotsValid maxRid { m with regions := fun k => if k == rid then some (storeBytesToRegion r off n v) else m.regions k } env stk ps
  := by
  intro stk ps hs p hp
  exact ⟨(hs p hp).1, store_preserves_capValid hreg (hs p hp).2⟩

theorem findValidRegion_spec {m addr n wr maxRid rid r}
    (hf : findValidRegion m addr n wr maxRid = some (rid, r)) :
    m.regions rid = some r ∧ m.canAccess rid addr n wr = true ∧ rid < maxRid := by
  induction maxRid with
  | zero => cases hf
  | succ j ih =>
    have earlier (h : findValidRegion m addr n wr j = some (rid, r)) :
        m.regions rid = some r ∧ m.canAccess rid addr n wr = true ∧ rid < j+1 :=
      ⟨(ih h).1, (ih h).2.1, Nat.lt_succ_of_lt (ih h).2.2⟩
    unfold findValidRegion at hf
    split at hf
    · rename_i allowed
      cases hm : m.regions j with
      | none => rw [hm] at hf; exact earlier hf
      | some rj => rw [hm] at hf; cases hf; exact ⟨hm, allowed, Nat.lt_succ_self _⟩
    · exact earlier hf

/-- A successful scalar or vector store preserves all other region records
    (including every byte). No physical byte written can belong to another
    region, even one temporarily inaccessible due to an I/O transfer. -/
theorem rawStore_isolated {m addr n maxRid globals rid r bits} (v : BitVec bits)
    (hwf : MemWF maxRid globals m)
    (hf : findValidRegion m addr n true maxRid = some (rid, r)) :
    let r' := storeBytesToRegion r (addr.toNat - r.base.toNat) n v
    let m' := { m with regions := fun k => if k == rid then some r' else m.regions k }
    MemWF maxRid globals m' ∧
    (∀ j, j ≠ rid → m'.regions j = m.regions j) ∧
    ∀ j other, j < maxRid → j ≠ rid → m.regions j = some other →
      ∀ k, k < other.len →
        other.base.toNat + k < addr.toNat ∨ addr.toNat + n ≤ other.base.toNat + k := by
  obtain ⟨hr, ok, lt⟩ := findValidRegion_spec hf
  refine ⟨store_preserves_memWF hwf hr, fun j ne => by simp [ne], ?_⟩
  intro j other hj ne ho k hk
  simp only [Mem.canAccess, hr, Bool.and_eq_true, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at ok
  by_cases hn : n = 0
  · omega
  have sep := (hwf.1 rid j r other lt hj ne.symm hr ho (.inl ok.1.1.2)).2 (by omega) (by omega)
  omega

/-- Every successful raw store, including an arbitrary vector payload,
    leaves every byte of every protected field of its region unchanged. -/
theorem rawStore_preserves_fields {m addr n maxRid rid r bits} (v : BitVec bits)
    (hf : findValidRegion m addr n true maxRid = some (rid, r))
    (f : Nat × Nat) (hfield : f ∈ r.fields) (i : Nat) (hi : f.1 ≤ i ∧ i < f.2) :
    (storeBytesToRegion r (addr.toNat - r.base.toNat) n v).bytes i = r.bytes i := by
  obtain ⟨hr, ok, _⟩ := findValidRegion_spec hf
  simp only [Mem.canAccess, hr, Bool.and_eq_true, Bool.not_true, Bool.false_or,
    rawWriteOK, List.all_eq_true, decide_eq_true_eq] at ok
  have disjoint := ok.2.2 f hfield
  simp only [storeBytesToRegion, Bool.and_eq_true, decide_eq_true_eq]
  rw [ite_eq_right (by omega)]

theorem storeRegion_sound {maxRid globals s a env addr n rid r bits} {v : BitVec bits}
    (hs : Satisfies maxRid globals s a env)
    (hf : findValidRegion s.mem addr n true maxRid = some (rid, r)) (vc : Nat) :
    let r' := storeBytesToRegion r (addr.toNat - r.base.toNat) n v
    let m' := { s.mem with regions := fun k => if k == rid then some r' else s.mem.regions k }
    Satisfies maxRid globals { s with pc := s.pc+1, mem := m', vecCount := vc } a env := by
  intro r' m'
  have hreg := (findValidRegion_spec hf).1
  refine { hs with
    memWf := (rawStore_isolated v hs.memWf hf).1
    regCaps := fun r0 => store_preserves_capValid hreg (hs.regCaps r0)
    slots := store_preserves_slots hreg hs.slots
    pending := fun id hid => by
      obtain ⟨lt, old, eq, hp⟩ := hs.pending id hid
      by_cases h : id = rid
      · subst id; rw [eq] at hreg; cases hreg
        exact ⟨lt, r', by simp [m'], hp⟩
      · exact ⟨lt, old, by simp [m', h, eq], hp⟩
    liveRegs := fun id hid => ?_ }
  obtain ⟨hlt, r0, hr0, ha, hnf, hnw⟩ := hs.liveRegs id hid
  refine ⟨hlt, ?_⟩
  by_cases heq : id = rid
  · subst id; rw [hr0] at hreg; cases hreg
    exact ⟨r', by simp [m'], ha, hnf, hnw⟩
  · exact ⟨r0, by simp [m', heq, hr0], ha, hnf, hnw⟩

theorem maskedLanes_sound {maxRid globals a env wr lane k m} (reg : Fin 32) (z : Bool)
    (h : checkMasked a wr lane k m = true) (n : Nat) (hn : n ≤ m.size.bytes / lane)
    {s : MachineState} (hs : Satisfies maxRid globals s a env) :
    ∃ t, maskedLanes maxRid wr lane reg k z m n s = some t ∧ Satisfies maxRid globals t a env := by
  induction n generalizing s with
  | zero => exact ⟨s,rfl,hs⟩
  | succ j ih =>
    rw [maskedLanes]
    dsimp only
    split
    · apply ih (by omega)
      split <;> exact { hs with }
    · rename_i active
      have onBit : (s.kregs k.index).getLsbD j = true := by simpa using active
      obtain ⟨nw,ok⟩ := activeLane_sound hs h hn onBit
      rw [ite_eq_right (Nat.not_le.mpr nw)]
      obtain ⟨⟨rid,r⟩,eq⟩ := Option.isSome_iff_exists.mp ok
      rw [eq]
      dsimp only
      split
      · rename_i hw
        rw [hw] at eq
        have store := storeRegion_sound (v := s.vregs reg >>> (8*(j*lane))) hs eq s.vecCount
        dsimp only at store
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at store
        apply ih (by omega)
        exact { store with }
      · apply ih (by omega)
        exact { hs with }

theorem setInFlight_preserves_memWF {maxRid globals m rid r fl}
    (hwf : MemWF maxRid globals m) (hreg : m.regions rid = some r) :
    let m' := { m with regions := fun k => if k == rid then some { r with inFlight := fl } else m.regions k }
    MemWF maxRid globals m' := by
  refine ⟨fun i j ri rj hi hj hne hmi hmj => ?_, fun g hg => ?_⟩
  · by_cases hiR : i = rid <;> by_cases hjR : j = rid
    · exact absurd (hiR.trans hjR.symm) hne
    · subst hiR
      have hjf : (j == i) = false := beq_false_of_ne (Ne.symm hne)
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hmi
      simp only [hjf, Bool.false_eq_true, ↓reduceIte] at hmj
      subst hmi; exact hwf.1 i j r rj hi hj hne hreg hmj
    · subst hjR
      have hif : (i == j) = false := beq_false_of_ne hne
      simp only [hif, Bool.false_eq_true, ↓reduceIte] at hmi
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hmj
      subst hmj; exact hwf.1 i j ri r hi hj hne hmi hreg
    · have hif : (i == rid) = false := beq_false_of_ne hiR
      have hjf : (j == rid) = false := beq_false_of_ne hjR
      simp only [hif, Bool.false_eq_true, ↓reduceIte] at hmi
      simp only [hjf, Bool.false_eq_true, ↓reduceIte] at hmj
      exact hwf.1 i j ri rj hi hj hne hmi hmj
  · rcases hwf.2 g hg with ⟨hlt, rg, hrg, ha, hsz, hnw, hwr, halign⟩
    refine ⟨hlt, ?_⟩
    by_cases hgr : g.rid = rid
    · rw [hgr] at hrg ⊢
      rw [hrg] at hreg; cases hreg
      exact ⟨{ r with inFlight := fl }, by simp, ha, hsz, hnw, hwr, halign⟩
    · have hf : (g.rid == rid) = false := beq_false_of_ne hgr
      exact ⟨rg, by simp [hf, hrg], ha, hsz, hnw, hwr, halign⟩

theorem setInFlight_preserves_capValid {maxRid m rid r fl env val cap}
    (hreg : m.regions rid = some r) (hc : CapValid maxRid m env val cap) :
    let m' := { m with regions := fun k => if k == rid then some { r with inFlight := fl } else m.regions k }
    CapValid maxRid m' env val cap := by
  cases cap with
  | scalar | rawPtr => trivial
  | optPtr k minB wr fields =>
      dsimp only
      intro hn
      rcases hc hn with ⟨hlt, rk, hrk, ha, hb, hl, hnw, hw⟩
      refine ⟨hlt, ?_⟩
      by_cases hk : k = rid
      · subst hk; rw [hrk] at hreg; cases hreg
        exact ⟨{ r with inFlight := fl }, by simp, ha, hb, hl, hnw, hw⟩
      · have hf : (k == rid) = false := beq_false_of_ne hk
        exact ⟨rk, by simp [hf, hrk], ha, hb, hl, hnw, hw⟩
  | ptrRegion k minB wr fields =>
      rcases hc with ⟨hlt, rk, hrk, ha, hb, hl, hnw, hw⟩
      refine ⟨hlt, ?_⟩
      by_cases hk : k = rid
      · subst hk; rw [hrk] at hreg; cases hreg
        exact ⟨{ r with inFlight := fl }, by simp, ha, hb, hl, hnw, hw⟩
      · have hf : (k == rid) = false := beq_false_of_ne hk
        exact ⟨rk, by simp [hf, hrk], ha, hb, hl, hnw, hw⟩
  | sliceRegion k lv es wr =>
      rcases hc with ⟨hlt, hes1, heslt, rk, hrk, ha, hb, hl, hnw, hw⟩
      refine ⟨hlt, hes1, heslt, ?_⟩
      by_cases hk : k = rid
      · subst hk; rw [hrk] at hreg; cases hreg
        exact ⟨{ r with inFlight := fl }, by simp, ha, hb, hl, hnw, hw⟩
      · have hf : (k == rid) = false := beq_false_of_ne hk
        exact ⟨rk, by simp [hf, hrk], ha, hb, hl, hnw, hw⟩

theorem setInFlight_preserves_slots {maxRid m rid r fl env}
    (hreg : m.regions rid = some r) :
    ∀ {stk ps}, SlotsValid maxRid m env stk ps →
      SlotsValid maxRid { m with regions := fun k => if k == rid then some { r with inFlight := fl } else m.regions k } env stk ps
  := by
  intro stk ps hs p hp
  exact ⟨(hs p hp).1, setInFlight_preserves_capValid hreg (hs p hp).2⟩

/-- Helper for `stepConcrete.mark` (`ioSubmit`): finds unique `rid < maxRid` and sets only `rid.inFlight := true`. -/
theorem ioSubmit_mark_exact {maxRid globals m rid r}
    (hwf : MemWF maxRid globals m)
    (hlt : rid < maxRid) (hreg : m.regions rid = some r)
    (hw : r.writable = true) (halive : r.alive = true) (hnf : r.inFlight = false) :
    ∀ k, k ≤ maxRid → rid < k →
      stepConcrete.mark r.base k m =
        some { m with regions := fun j => if j == rid then some { r with inFlight := true } else m.regions j } := by
  intro k hle hk
  induction k with
  | zero => omega
  | succ n ih =>
      unfold stepConcrete.mark
      by_cases hnr : n = rid
      · subst hnr
        simp only [hreg, halive, hnf, Bool.not_false, Bool.true_and, beq_self_eq_true, ↓reduceIte]
      · have hlt_n : n < maxRid := by omega
        cases hmn : m.regions n with
        | none => exact ih (by omega) (by omega)
        | some rn =>
            have hbase_ne : r.base ≠ rn.base := (hwf.1 rid n r rn hlt hlt_n (Ne.symm hnr) hreg hmn (.inl hw)).1
            have hbeq_f : (r.base == rn.base) = false := beq_false_of_ne hbase_ne
            simp only [hbeq_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact ih (by omega) (by omega)

theorem ioReclaim_unmark_exact {maxRid globals m rid r} (s : MachineState)
    (hwf : MemWF maxRid globals m) (hlt : rid < maxRid) (hreg : m.regions rid = some r)
    (hw : r.writable = true) (halive : r.alive = true) (pending : r.inFlight = true ∨ s.ioCompleted r.base = true) :
    ∀ k, k ≤ maxRid → rid < k →
      stepConcrete.unmark s r.base k m =
        some { m with regions := fun j => if j == rid then some { r with inFlight := false } else m.regions j } := by
  intro k hle hk
  induction k with
  | zero => omega
  | succ n ih =>
    unfold stepConcrete.unmark
    by_cases hnr : n = rid
    · subst n
      rcases pending with h | h <;> simp [hreg, halive, h]
    · cases hmn : m.regions n with
      | none => exact ih (by omega) (by omega)
      | some rn =>
        have ne := (hwf.1 rid n r rn hlt (by omega) (Ne.symm hnr) hreg hmn (.inl hw)).1
        simp only [beq_false_of_ne ne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ih (by omega) (by omega)

/-- Helper for `stepAluRegAbs` soundness. -/
theorem stepAluRegAbs_sound {maxRid globals s abs env op w dst src}
    {fl : Flags} (hwf : abs.wf = true) (hs : Satisfies maxRid globals s abs env) :
    let v' := evalAlu op w (s.regs.get dst) (s.regs.get src)
    let env' := fun k => if k == abs.nextVal then v' else env k
    Satisfies maxRid globals
      { s with pc := s.pc + 1, regs := s.regs.set dst v', flags := fl }
      (stepAluRegAbs abs op w dst src) env' := by
  intro v' env'
  unfold stepAluRegAbs
  split
  · rename_i hzero
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hzero
    rcases hzero with ⟨⟨hdst, hop⟩, hw⟩
    subst hdst
    have hv0 : v' = 0#64 := by
      dsimp only [v']
      rcases hop with rfl | rfl
      · exact evalAlu_xor_self_zero w _ hw
      · exact evalAlu_sub_self_zero w _ hw
    simp only [env', hv0]
    exact writeFresh_sound (dst := dst) (newVal := 0#64) (cap := .scalar) (keepFlags := false) (newFlags := fl)
      hwf hs (Interval.singleton_contains 0#64) (Tnum.const_contains 0#64) trivial (by intro h; cases h)
  · have htn_src := hs.getTnum_sound (abs.regVals src)
    have htn_dst := hs.getTnum_sound (abs.regVals dst)
    rw [← hs.regVals src] at htn_src
    rw [← hs.regVals dst] at htn_dst
    have hiv_sound : (if op == .add then (abs.getInterval (abs.regVals dst)).addBits (abs.getInterval (abs.regVals src)) w else aluRegIv w).contains v' := by
      split
      · rename_i hadd
        have hop : op = .add := eq_of_beq hadd
        subst hop
        have hiv_dst := hs.getInterval_sound (abs.regVals dst)
        have hiv_src := hs.getInterval_sound (abs.regVals src)
        rw [← hs.regVals dst] at hiv_dst
        rw [← hs.regVals src] at hiv_src
        exact Interval.addBits_sound w hiv_dst hiv_src
      · dsimp only [v', aluRegIv]
        cases w
        · exact Interval.full_contains _
        · exact Interval.full_contains _
        · unfold evalAlu; exact (writeBits_w32_u32Any _ _).1
        · exact Interval.full_contains _
    have htn_sound : (aluRegTnum op w (abs.getTnum (abs.regVals dst)) (abs.getTnum (abs.regVals src))).contains v' := by
      dsimp only [v', aluRegTnum]
      cases op with
      | and => exact Tnum.andBits_sound w htn_dst htn_src
      | or  => exact Tnum.orBits_sound w htn_dst htn_src
      | xor => exact Tnum.xorBits_sound w htn_dst htn_src
      | add => exact Tnum.addBits_sound w (Tnum.wf_of_contains htn_dst) (Tnum.wf_of_contains htn_src) htn_dst htn_src
      | sub => exact Tnum.subBits_sound w (Tnum.wf_of_contains htn_dst) (Tnum.wf_of_contains htn_src) htn_dst htn_src
      | shl | shr | sar =>
          cases w
          · exact Tnum.unknown_contains _
          · exact Tnum.unknown_contains _
          · unfold evalAlu; exact (writeBits_w32_u32Any _ _).2
          · exact Tnum.unknown_contains _
    have hbase := writeFresh_sound (dst := dst) (newVal := v')
      (cap := (abs.regCaps dst).derived (abs.regCaps src)) (keepFlags := false) (newFlags := fl)
      hwf hs hiv_sound htn_sound derived_valid (by intro h; cases h)
    dsimp only
    split
    · rename_i hsub
      simp only [Bool.and_eq_true, beq_iff_eq] at hsub
      rcases hsub with ⟨⟨rfl, rfl⟩, hdiff⟩
      have hle := checkSlack_sound hs hdiff
      have hsrc_lt : abs.regVals src < abs.nextVal := by
        unfold AbsState.wf at hwf; simp only [Bool.and_eq_true] at hwf
        have hr := (List.all_eq_true.mp hwf.1.1.1.1.1.1) src (Reg.mem_all src)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; exact hr.1
      have hdst_lt : abs.regVals dst < abs.nextVal := by
        unfold AbsState.wf at hwf; simp only [Bool.and_eq_true] at hwf
        have hr := (List.all_eq_true.mp hwf.1.1.1.1.1.1) dst (Reg.mem_all dst)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; exact hr.1
      have sum : (env' (abs.regVals src)).toNat + (env' abs.nextVal).toNat =
          (env' (abs.regVals dst)).toNat := by
        dsimp only [env']
        rw [env_upd_old hsrc_lt, env_upd_old hdst_lt]
        simp only [beq_self_eq_true, ↓reduceIte]
        dsimp only [v', evalAlu, writeBits]
        rw [readBits_w64, readBits_w64, hs.regVals dst, hs.regVals src,
            BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
        omega
      refine { hbase with sums := fun se hse => ?_, diffs := fun e he => ?_ }
      · rcases List.mem_cons.mp he with rfl | hmem
        · change (env' abs.nextVal).toNat + (abs.getInterval (abs.regVals src)).lo.toNat ≤
            (env' (abs.regVals dst)).toNat
          have hlo := BitVec.le_def.mp (hs.getInterval_sound (abs.regVals src)).1
          have heq : env' (abs.regVals src) = env (abs.regVals src) := env_upd_old hsrc_lt
          rw [heq] at sum
          omega
        · exact hbase.diffs e hmem
      · rcases List.mem_cons.mp hse with rfl | hmem
        · exact (Nat.add_comm _ _).trans sum
        · exact hbase.sums se hmem
    · split
      · rename_i hadd
        simp only [Bool.and_eq_true, beq_iff_eq] at hadd
        rcases hadd with ⟨rfl, rfl⟩
        refine { hbase with scaledBy := fun p hp => ?_, diffs := fun e he => ?_ }
        · rcases List.mem_append.mp he with hnew | hold
          · obtain ⟨se, hm, heq⟩ := List.mem_filterMap.mp hnew
            split at heq
            · rename_i h
              cases heq
              simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
              have lt := (hwf.1.1.2.1.1 se hm).2
              simp only [DiffEdge.holds, env', beq_self_eq_true, ↓reduceIte, env_upd_old lt]
              dsimp only [v', evalAlu, writeBits]
              rw [readBits_w64, readBits_w64, hs.regVals dst, hs.regVals src]
              exact addBelowSum_sound hs hm h
            · cases heq
          · exact hbase.diffs e hold
        · rcases List.mem_append.mp hp with hnew | hold
          · obtain ⟨q, hq, eq⟩ := List.mem_filterMap.mp hnew
            dsimp only [env', v', evalAlu, writeBits]
            rw [readBits_w64, readBits_w64, hs.regVals dst, hs.regVals src]
            exact addScale_sound hwf hs hq eq
          · exact hbase.scaledBy p hold
      · split
        · rename_i h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
          have lt := fun r => (hwf.1.1.1.1.1.1 r (Reg.mem_all r)).1
          refine { hbase with diffs := fun e he => ?_ }
          rcases List.mem_cons.mp he with rfl | he
          · simp only [DiffEdge.holds, env', beq_self_eq_true, ↓reduceIte, env_upd_old (lt src),
              v', evalAlu, writeBits, readBits_w64, ← hs.regVals src, Nat.add_zero, ← BitVec.le_def]
            bv_decide
          rcases List.mem_cons.mp he with rfl | hold
          · simp only [DiffEdge.holds, env', beq_self_eq_true, ↓reduceIte, env_upd_old (lt dst),
              v', evalAlu, writeBits, readBits_w64, ← hs.regVals dst, Nat.add_zero, ← BitVec.le_def]
            bv_decide
          exact hbase.diffs e hold
        · exact hbase

/-- Helper for `stepAluImmAbs` soundness. -/
theorem stepAluImmAbs_sound {maxRid globals s abs env op w dst imm}
    {fl : Flags} (hwf : abs.wf = true) (hs : Satisfies maxRid globals s abs env) :
    let v' := evalAlu op w (s.regs.get dst) (BitVec.ofInt 64 imm)
    let env' := fun k => if k == abs.nextVal then v' else env k
    Satisfies maxRid globals
      { s with pc := s.pc + 1, regs := s.regs.set dst v', flags := fl }
      (stepAluImmAbs abs op w dst imm) env' := by
  intro v' env'
  unfold stepAluImmAbs
  have hiv_dst := hs.getInterval_sound (abs.regVals dst)
  have htn_dst := hs.getTnum_sound (abs.regVals dst)
  rw [← hs.regVals dst] at hiv_dst htn_dst
  let k := BitVec.ofInt 64 imm
  have htn_k : (Tnum.const k).contains k := Tnum.const_contains k
  have hiv_sound : (aluImmIv op w (abs.getInterval (abs.regVals dst)) k).contains v' := by
    dsimp only [v', k, aluImmIv]
    cases op with
    | and => exact Interval.andMaskBits_sound w hiv_dst
    | shr => exact Interval.shrConstBits_sound k w hiv_dst
    | shl => exact Interval.shlConstBits_sound k w hiv_dst
    | add => exact Interval.addConstBits_sound w hiv_dst
    | sub => exact Interval.subConstBits_sound w hiv_dst
    | or | xor | sar =>
        cases w
        · exact Interval.full_contains _
        · exact Interval.full_contains _
        · unfold evalAlu; exact (writeBits_w32_u32Any _ _).1
        · exact Interval.full_contains _
  have htn_sound : (aluImmTnum op w (abs.getTnum (abs.regVals dst)) k).contains v' := by
    dsimp only [v', k, aluImmTnum]
    cases op with
    | and => exact Tnum.andBits_sound w htn_dst htn_k
    | or  => exact Tnum.orBits_sound w htn_dst htn_k
    | xor => exact Tnum.xorBits_sound w htn_dst htn_k
    | add => exact Tnum.addBits_sound w (Tnum.wf_of_contains htn_dst) (Tnum.wf_of_contains htn_k) htn_dst htn_k
    | sub => exact Tnum.subBits_sound w (Tnum.wf_of_contains htn_dst) (Tnum.wf_of_contains htn_k) htn_dst htn_k
    | shl => exact Tnum.shlConstBits_sound k w htn_dst
    | shr => exact Tnum.shrConstBits_sound k w htn_dst
    | sar =>
        cases w
        · exact Tnum.unknown_contains _
        · exact Tnum.unknown_contains _
        · unfold evalAlu; exact (writeBits_w32_u32Any _ _).2
        · exact Tnum.unknown_contains _
  have hbase := writeFresh_sound (dst := dst) (newVal := v')
    (cap := (abs.regCaps dst).derived) (keepFlags := false) (newFlags := fl)
    hwf hs hiv_sound htn_sound derived_valid (by intro h; cases h)
  dsimp only
  split
  · rename_i hadd
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hadd
    rcases hadd with ⟨⟨rfl, rfl⟩, _⟩
    let post := { abs.writeFresh dst (aluImmIv .add .w64 (abs.getInterval (abs.regVals dst)) k)
        (aluImmTnum .add .w64 (abs.getTnum (abs.regVals dst)) k) (abs.regCaps dst).derived false with
      diffs := abs.diffs.filterMap (fun (e : DiffEdge) =>
        if e.lhs == abs.regVals dst && e.offset ≥ k.toNat then some (DiffEdge.mk abs.nextVal e.rhs (e.offset - k.toNat))
        else none) ++ abs.diffs }
    have hp : Satisfies maxRid globals { s with pc := s.pc + 1, regs := s.regs.set dst v', flags := fl } post env' := by
      refine { hbase with diffs := fun e he => ?_ }
      rcases List.mem_append.mp he with hnew | hold
      · rw [List.mem_filterMap] at hnew
        rcases hnew with ⟨e0, he0mem, hsome⟩
        split at hsome
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨hlhs, hoff⟩
          cases hsome
          have he0 := hs.diffs e0 he0mem
          unfold DiffEdge.holds at he0 ⊢
          have hrhs_lt : e0.rhs < abs.nextVal := by
            unfold AbsState.wf at hwf; simp only [Bool.and_eq_true] at hwf
            have hd := (List.all_eq_true.mp hwf.1.1.1.2) e0 he0mem
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.2
          dsimp only [env']
          rw [env_upd_old hrhs_lt]
          simp only [beq_self_eq_true, ↓reduceIte]
          dsimp only [v', evalAlu, writeBits]
          rw [readBits_w64, readBits_w64, hs.regVals dst]
          rw [hlhs] at he0
          have hrhs_lt64 : (env e0.rhs).toNat < 2^64 := (env e0.rhs).isLt
          dsimp only [k] at hoff ⊢
          have hadd_nat : (env (abs.regVals dst) + BitVec.ofInt 64 imm).toNat = (env (abs.regVals dst)).toNat + (BitVec.ofInt 64 imm).toNat := by
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
          omega
        · cases hsome
      · exact hbase.diffs e hold
    split
    · rename_i ok
      obtain ⟨e, hm, h⟩ := List.any_eq_true.mp ok
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have edge := hs.diffs e hm
      unfold DiffEdge.holds at edge
      rw [h.1] at edge
      simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
      have lt := (hwf.1.1.1.1.1.1 dst (Reg.mem_all dst)).1
      have eq : v'.toNat = (env (abs.regVals dst)).toNat + k.toNat := by
        dsimp only [v', evalAlu, writeBits, k]
        rw [readBits_w64, readBits_w64, hs.regVals dst, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      refine { hp with diffs := fun d hd => ?_, intervals := fun p hp' => ?_ }
      · rcases List.mem_cons.mp hp' with rfl | hp'
        · simp only [env', beq_self_eq_true, ↓reduceIte]
          refine ⟨?_, hiv_sound.2⟩
          split
          · exact hiv_sound.1
          rw [BitVec.le_def, eq, ← hs.regVals dst]
          exact Nat.le_trans (BitVec.le_def.mp hiv_dst.1) (Nat.le_add_right _ _)
        · exact hp.intervals p hp'
      · rcases List.mem_cons.mp hd with rfl | hd
        · simp only [DiffEdge.holds, env', beq_self_eq_true, ↓reduceIte, env_upd_old lt]
          exact Nat.le_of_eq eq.symm
        · exact hp.diffs d hd
    · exact hp
  · split
    · rename_i hshl
      simp only [Bool.and_eq_true, beq_iff_eq] at hshl
      rcases hshl with ⟨rfl, rfl⟩
      apply recordScale_sound hwf hs hbase
      dsimp only [v', evalAlu, writeBits]
      rw [readBits_w64, readBits_w64, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    · split
      · rename_i hsub
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsub
        rcases hsub with ⟨⟨rfl, rfl⟩, hle⟩
        refine { hbase with diffs := fun e he => ?_ }
        rcases List.mem_cons.mp he with rfl | hold
        · simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
          have lt := (hwf.1.1.1.1.1.1 dst (Reg.mem_all dst)).1
          simp only [DiffEdge.holds, env', beq_self_eq_true, ↓reduceIte, env_upd_old lt]
          dsimp only [v', evalAlu, writeBits]
          have hk := BitVec.le_trans hle hiv_dst.1
          rw [readBits_w64, readBits_w64, BitVec.toNat_sub_of_le hk, ← hs.regVals dst]
          have := BitVec.le_def.mp hk
          omega
        · exact hbase.diffs e hold
      · exact hbase

theorem callPending_sound {maxRid globals s abs env io args}
    (hs : Satisfies maxRid globals s abs env) (_ok : args.all (checkCallArg maxRid abs) = true) :
    ∀ id ∈ callPending abs io args, id < maxRid ∧ ∃ r, s.mem.regions id = some r ∧
      (r.inFlight = true ∨ s.afterCall io args r.base = true) := by
  intro id hid
  obtain ⟨lt, r, eq, flight⟩ := hs.pending id hid
  exact ⟨lt, r, eq, flight.imp_right fun h => by simp [MachineState.afterCall, h]⟩

/-- Helper for `callSafe` fold clobbering caller-saved registers. -/
theorem callSafe_fold_sound {maxRid globals} {clobber : Reg → BitVec 64} :
    ∀ (rs : List Reg) (s : MachineState) (abs : AbsState) (env : ValId → BitVec 64),
      abs.wf = true →
      Satisfies maxRid globals s abs env →
      ∃ env', (∀ v, v < abs.nextVal → env' v = env v) ∧
        Satisfies maxRid globals
          { s with regs := ⟨fun r => if r ∈ rs ∧ r.isCallerSaved then clobber r else s.regs.get r⟩ }
          (rs.foldl (fun st r => if r.isCallerSaved then st.writeFresh r Interval.full Tnum.unknown .scalar false else st) abs)
          env' := by
  intro rs
  induction rs with
  | nil =>
      intro s abs env _ hs
      exact ⟨env, fun _ _ => rfl, by simpa using hs⟩
  | cons r rest ih =>
      intro s abs env hwf hs
      simp only [List.foldl_cons]
      by_cases hcs : r.isCallerSaved = true
      · simp only [hcs, ↓reduceIte]
        have hstep := writeFresh_sound (dst := r) (newVal := clobber r)
          (iv := Interval.full) (tn := Tnum.unknown) (cap := .scalar) (keepFlags := false) (newFlags := s.flags)
          hwf hs (Interval.full_contains _) (Tnum.unknown_contains _) trivial (by intro h; cases h)
        have hwf' : (abs.writeFresh r Interval.full Tnum.unknown .scalar false).wf = true :=
          writeFresh_preserves_wf abs r Interval.full Tnum.unknown false hwf rfl
        let s1 := { s with regs := s.regs.set r (clobber r) }
        have hs1 : Satisfies maxRid globals s1 (abs.writeFresh r Interval.full Tnum.unknown .scalar false) _ :=
          { hstep with }
        rcases ih s1 _ _ hwf' hs1 with ⟨env', old, hs'⟩
        refine ⟨env', fun v hv => (old v (Nat.lt_succ_of_lt hv)).trans (env_upd_old hv), ?_⟩
        have hregs_eq :
            (⟨fun r' => if r' ∈ rest ∧ r'.isCallerSaved then clobber r' else s1.regs.get r'⟩ : RegFile)
            = ⟨fun r' => if r' ∈ r :: rest ∧ r'.isCallerSaved then clobber r' else s.regs.get r'⟩ := by
          congr 1; funext r'
          dsimp only [s1, RegFile.set]
          by_cases h1 : r' ∈ rest ∧ r'.isCallerSaved
          · have h2 : r' ∈ r :: rest ∧ r'.isCallerSaved := ⟨List.mem_cons_of_mem r h1.1, h1.2⟩
            simp [h1, h2]
          · by_cases heq : r' = r
            · subst heq; simp [hcs]
            · have h2 : ¬(r' ∈ r :: rest ∧ r'.isCallerSaved) := by
                intro ⟨hm, hc⟩; rcases List.mem_cons.mp hm with rfl | hrest
                · exact heq rfl
                · exact h1 ⟨hrest, hc⟩
              simp [h1, heq]
        rwa [hregs_eq] at hs'
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte]
        rcases ih s abs env hwf hs with ⟨env', old, hs'⟩
        refine ⟨env', old, ?_⟩
        have hregs_eq :
            (⟨fun r' => if r' ∈ rest ∧ r'.isCallerSaved then clobber r' else s.regs.get r'⟩ : RegFile)
            = ⟨fun r' => if r' ∈ r :: rest ∧ r'.isCallerSaved then clobber r' else s.regs.get r'⟩ := by
          congr 1; funext r'
          by_cases h1 : r' ∈ rest ∧ r'.isCallerSaved
          · have h2 : r' ∈ r :: rest ∧ r'.isCallerSaved := ⟨List.mem_cons_of_mem r h1.1, h1.2⟩
            simp [h1, h2]
          · have h2 : ¬(r' ∈ r :: rest ∧ r'.isCallerSaved) := by
              intro ⟨hm, hc⟩; rcases List.mem_cons.mp hm with rfl | hrest
              · exact hcs hc
              · exact h1 ⟨hrest, hc⟩
            simp only [h1, h2, ↓reduceIte]
        rwa [hregs_eq] at hs'

set_option maxHeartbeats 2400000 in
/-- Single-step preservation theorem: if `certifyProgram prog cert = true` and `s` satisfies
    `cert.invs[s.pc]`, then `stepConcrete prog s cert.maxRid` NEVER faults, and if it yields
    `.next s'`, then `s'.pc < prog.size` and `s'` satisfies `cert.invs[s'.pc]`! -/
theorem step_preserves_certified (prog : Array Insn) (cert : Certificate)
    (hcert : certifyProgram prog cert = true)
    (s : MachineState) (hpc : s.pc < prog.size)
    (env : ValId → BitVec 64)
    (hinv : ∃ abs, cert.invs[s.pc]? = some abs ∧ Satisfies cert.maxRid cert.globals s abs env) :
    match stepConcrete prog s cert.maxRid with
    | .fault => False
    | .halted => True
    | .trap => True
    | .next s' => s'.pc < prog.size ∧
        ∃ abs' env', cert.invs[s'.pc]? = some abs' ∧ Satisfies cert.maxRid cert.globals s' abs' env' := by
  unfold certifyProgram at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
  rcases hcert with ⟨⟨hpos, hsize⟩, hall⟩
  rw [List.all_eq_true] at hall
  have hchk_all := hall s.pc (List.mem_range.mpr hpc)
  rcases hinv with ⟨abs, habs_eq, hs⟩
  have hins_eq : prog[s.pc]? = some prog[s.pc] := by simp [hpc]
  rw [hins_eq, habs_eq] at hchk_all
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk_all
  have hchk : checkInsn prog cert s.pc prog[s.pc] = true := hchk_all.2
  unfold stepConcrete
  rw [hins_eq]
  dsimp only
  unfold checkInsn at hchk
  rw [habs_eq] at hchk
  dsimp only at hchk
  by_cases hwf : abs.wf = true
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have widths : prog[s.pc].validWidths = true := by
      by_cases hn : prog[s.pc].validWidths = true
      · exact hn
      simp [hn] at hchk
    simp only [widths, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have safe : prog[s.pc].stackSafe = true := by
      by_cases hn : prog[s.pc].stackSafe = true
      · exact hn
      simp [hn] at hchk
    simp only [safe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
    -- Helper to discharge `checkNext target post ren`!
    have finishNext : ∀ {s' : MachineState} {post : AbsState} {ren : List (ValId × ValId)} {env' : ValId → BitVec 64},
        (match cert.invs[s'.pc]? with
         | none => false
         | some tgt => decide (s'.pc < prog.size) && subsumes post tgt ren) = true →
        Satisfies cert.maxRid cert.globals s' post env' →
        s'.pc < prog.size ∧ ∃ abs' env'', cert.invs[s'.pc]? = some abs' ∧ Satisfies cert.maxRid cert.globals s' abs' env'' := by
      intro s' post ren env' hc hsp
      cases ht : cert.invs[s'.pc]? with
      | none => simp [ht] at hc
      | some tgt =>
          simp only [ht, Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨env'', sat⟩ := subsumes_sound hc.2 hsp
          exact ⟨hc.1, tgt, env'', rfl, sat⟩
    cases h_ins : prog[s.pc] with
    | assertFact f =>
        rw [h_ins] at hchk
        obtain ⟨hf, hn⟩ := Bool.and_eq_true_iff.mp hchk
        simp only [checkAssertFact_sound hs hf, ↓reduceIte]
        exact finishNext (s' := { s with pc := s.pc + 1 }) hn { hs with }
    | nop =>
        rw [h_ins] at hchk
        exact finishNext hchk { hs with }
    | movReg w dst src =>
        rw [h_ins] at hchk
        by_cases hrsp : (dst == .rsp) = true
        · simp [hrsp] at hchk
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
          by_cases hw64 : (w == .w64) = true
          · have hw64' : w = .w64 := by simpa using hw64
            subst hw64'
            simp only [beq_self_eq_true, ↓reduceIte] at hchk
            exact finishNext hchk (copyReg_sound (dst := dst) hs (hs.regVals src) (hs.regCaps src))
          · simp only [hw64] at hchk
            have hsrc_iv := hs.getInterval_sound (abs.regVals src)
            rw [← hs.regVals src] at hsrc_iv
            have hsrc_tn := hs.getTnum_sound (abs.regVals src)
            rw [← hs.regVals src] at hsrc_tn
            have hiv := Interval.truncateBits_sound (old := s.regs.get dst) w hsrc_iv
            have htn := Tnum.truncateBits_sound (old := s.regs.get dst) w hsrc_tn
            have hstep := writeFresh_sound (dst := dst) (newVal := writeBits w (s.regs.get dst) (s.regs.get src))
              (cap := (abs.regCaps src).derived) (keepFlags := true) (newFlags := s.flags) hwf hs hiv htn derived_valid (fun _ => rfl)
            exact finishNext hchk (truncPost_sound (dst := dst) (src := src) (w := w) hwf hs hstep)
    | movImm w dst imm =>
        rw [h_ins] at hchk
        by_cases hrsp : (dst == .rsp) = true
        · simp [hrsp] at hchk
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
          have hiv := Interval.truncateBits_sound (old := s.regs.get dst) w (Interval.singleton_contains (BitVec.ofInt 64 imm))
          have htn := Tnum.truncateBits_sound (old := s.regs.get dst) w (Tnum.const_contains (BitVec.ofInt 64 imm))
          have hstep := writeFresh_sound (dst := dst) (newVal := writeBits w (s.regs.get dst) (BitVec.ofInt 64 imm))
            (cap := .scalar) (keepFlags := true) (newFlags := s.flags) hwf hs hiv htn trivial (fun _ => rfl)
          exact finishNext hchk hstep
    | movzxReg dstW srcW dst src =>
        rw [h_ins] at hchk
        by_cases hrsp : (dst == .rsp) = true
        · simp [hrsp] at hchk
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
          let v := readBits srcW (s.regs.get src)
          have hiv : (movzxRegIv abs dstW srcW src).contains (writeBits dstW (s.regs.get dst) v) := by
            unfold movzxRegIv
            have hsrc_iv := hs.getInterval_sound (abs.regVals src)
            rw [← hs.regVals src] at hsrc_iv
            cases dstW with
            | w8 | w16 => exact Interval.full_contains _
            | w32 =>
                cases srcW with
                | w8  => exact (readBits_writeBits_u8 .w32 _ _ (Or.inl rfl)).1
                | w16 => exact (readBits_writeBits_u16 .w32 _ _ (Or.inl rfl)).1
                | w32 => exact (readBits_writeBits_u32 .w32 _ _ (Or.inl rfl)).1
                | w64 => exact (writeBits_w32_u32Any _ _).1
            | w64 =>
                cases srcW with
                | w8  => exact (readBits_writeBits_u8 .w64 _ _ (Or.inr rfl)).1
                | w16 => exact (readBits_writeBits_u16 .w64 _ _ (Or.inr rfl)).1
                | w32 => exact (readBits_writeBits_u32 .w64 _ _ (Or.inr rfl)).1
                | w64 => dsimp only [v]; rw [readBits_w64, writeBits_w64]; exact hsrc_iv
          have htn : (movzxRegTnum abs dstW srcW src).contains (writeBits dstW (s.regs.get dst) v) := by
            unfold movzxRegTnum
            have hsrc_tn := hs.getTnum_sound (abs.regVals src)
            rw [← hs.regVals src] at hsrc_tn
            cases dstW with
            | w8 | w16 => exact Tnum.unknown_contains _
            | w32 =>
                cases srcW with
                | w8  => exact (readBits_writeBits_u8 .w32 _ _ (Or.inl rfl)).2
                | w16 => exact (readBits_writeBits_u16 .w32 _ _ (Or.inl rfl)).2
                | w32 => exact (readBits_writeBits_u32 .w32 _ _ (Or.inl rfl)).2
                | w64 => exact (writeBits_w32_u32Any _ _).2
            | w64 =>
                cases srcW with
                | w8  => exact (readBits_writeBits_u8 .w64 _ _ (Or.inr rfl)).2
                | w16 => exact (readBits_writeBits_u16 .w64 _ _ (Or.inr rfl)).2
                | w32 => exact (readBits_writeBits_u32 .w64 _ _ (Or.inr rfl)).2
                | w64 => dsimp only [v]; rw [readBits_w64, writeBits_w64]; exact hsrc_tn
          have hstep := writeFresh_sound (dst := dst) (newVal := writeBits dstW (s.regs.get dst) v)
            (cap := (abs.regCaps src).derived) (keepFlags := true) (newFlags := s.flags) hwf hs hiv htn derived_valid (fun _ => rfl)
          exact finishNext hchk hstep
    | movzxMem dstW dst memOp =>
        rw [h_ins] at hchk
        by_cases hrsp : (dst == .rsp) = true
        · simp [hrsp] at hchk
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
          by_cases hmem : checkMemAccess cert.maxRid cert.globals abs memOp false = true
          · simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
            have hfind := checkMemAccess_sound hs hmem
            cases hf : findValidRegion s.mem (evalMemAddr s.regs s.mem memOp) memOp.width.bytes false cert.maxRid with
            | none => simp [hf] at hfind
            | some pr =>
                rcases pr with ⟨rid, r⟩
                dsimp only
                let off := (evalMemAddr s.regs s.mem memOp).toNat - r.base.toNat
                let loaded := loadBytesFromRegion r off memOp.width.bytes
                have hgo_lt : ∀ i acc, loadBytesFromRegion.go r off i acc < (acc + 1) * 2^(8 * i) := by
                  intro i
                  induction i with
                  | zero => intro acc; simp [loadBytesFromRegion.go]
                  | succ k ih =>
                      intro acc
                      unfold loadBytesFromRegion.go
                      have hb : (r.bytes (off + k)).toNat < 256 := (r.bytes (off + k)).toNat_lt
                      have hrec := ih (acc * 256 + (r.bytes (off + k)).toNat)
                      have hpow : 2^(8 * (k + 1)) = 256 * 2^(8 * k) := by
                        rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
                      rw [hpow]
                      have hle : (acc * 256 + (r.bytes (off + k)).toNat + 1) ≤ (acc + 1) * 256 := by omega
                      have hmul := Nat.mul_le_mul_right (2^(8 * k)) hle
                      rw [Nat.mul_assoc] at hmul
                      exact Nat.lt_of_lt_of_le hrec hmul
                have hload_nat_le : ∀ n : Nat, (loadBytesFromRegion r off n).toNat < 2^(8 * n) := by
                  intro n; unfold loadBytesFromRegion
                  have h0 := hgo_lt n 0; simp only [Nat.zero_add, Nat.one_mul] at h0
                  rw [BitVec.toNat_ofNat]
                  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h0
                have hbound_w : ∀ (w0 : Width) (v0 : BitVec 64),
                    (w0 = .w8 → v0.toNat < 256) →
                    (w0 = .w16 → v0.toNat < 65536) →
                    (w0 = .w32 → v0.toNat < 4294967296) →
                    (movzxMemIv dstW w0).contains (writeBits dstW (s.regs.get dst) v0) ∧
                    (movzxMemTnum dstW w0).contains (writeBits dstW (s.regs.get dst) v0) := by
                  intro w0 v0 h8 h16 h32
                  unfold movzxMemIv movzxMemTnum
                  cases dstW with
                  | w8 | w16 => exact ⟨Interval.full_contains _, Tnum.unknown_contains _⟩
                  | w32 =>
                      cases w0 with
                      | w8 =>
                          have hle : v0 ≤ 0xFF#64 := BitVec.le_def.mpr (by have := h8 rfl; simp; omega)
                          exact le_u8_contains .w32 _ v0 (Or.inl rfl) hle
                      | w16 =>
                          have hle : v0 ≤ 0xFFFF#64 := BitVec.le_def.mpr (by have := h16 rfl; simp; omega)
                          exact le_u16_contains .w32 _ v0 (Or.inl rfl) hle
                      | w32 => exact writeBits_w32_u32Any _ _
                      | w64 => exact ⟨Interval.full_contains _, Tnum.unknown_contains _⟩
                  | w64 =>
                      cases w0 with
                      | w8 =>
                          have hle : v0 ≤ 0xFF#64 := BitVec.le_def.mpr (by have := h8 rfl; simp; omega)
                          exact le_u8_contains .w64 _ v0 (Or.inr rfl) hle
                      | w16 =>
                          have hle : v0 ≤ 0xFFFF#64 := BitVec.le_def.mpr (by have := h16 rfl; simp; omega)
                          exact le_u16_contains .w64 _ v0 (Or.inr rfl) hle
                      | w32 =>
                          have hle : v0 ≤ 0xFFFFFFFF#64 := BitVec.le_def.mpr (by have := h32 rfl; simp; omega)
                          exact le_u32_contains _ v0 hle
                      | w64 => exact ⟨Interval.full_contains _, Tnum.unknown_contains _⟩
                have hpair := hbound_w memOp.width loaded
                  (fun hw => by dsimp only [loaded]; rw [hw]; exact hload_nat_le 1)
                  (fun hw => by dsimp only [loaded]; rw [hw]; exact hload_nat_le 2)
                  (fun hw => by dsimp only [loaded]; rw [hw]; exact hload_nat_le 4)
                have hstep := writeFresh_sound (dst := dst) (newVal := writeBits dstW (s.regs.get dst) loaded)
                  (cap := .scalar) (keepFlags := true) (newFlags := s.flags) hwf hs hpair.1 hpair.2 trivial (fun _ => rfl)
                exact finishNext hchk hstep
          · simp [hmem] at hchk
    | movsxReg dstW srcW dst src =>
        rw [h_ins] at hchk
        by_cases hrsp : (dst == .rsp) = true
        · simp [hrsp] at hchk
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
          let v := writeBits dstW (s.regs.get dst) (signExtendBits srcW (s.regs.get src))
          have hiv := movsxRegIv_sound hs dstW srcW dst src
          have htn : (if dstW == .w32 then Tnum.u32Any else Tnum.unknown).contains v := by
            cases dstW <;> simp [v, writeBits, Tnum.u32Any, Tnum.unknown, Tnum.contains] <;> bv_decide
          have hstep := writeFresh_sound (dst := dst) (newVal := v)
            (cap := (abs.regCaps src).derived) (keepFlags := true) (newFlags := s.flags) hwf hs hiv htn derived_valid (fun _ => rfl)
          have post : Satisfies cert.maxRid cert.globals
              { s with pc := s.pc + 1, regs := s.regs.set dst v }
              (movsxPost abs dstW srcW dst src)
              (fun k => if k == abs.nextVal then v else env k) := by
            by_cases hw : (dstW == .w64 && srcW == .w32) = true
            · simp only [movsxPost, hw, ↓reduceIte]
              simp only [Bool.and_eq_true, beq_iff_eq] at hw
              rcases hw with ⟨rfl, rfl⟩
              refine { hstep with sext32 := fun i hi => ?_ }
              rcases List.mem_cons.mp hi with rfl | hi
              · simp only [beq_self_eq_true, ↓reduceIte, v, writeBits, signExtendBits]
                bv_decide
              · exact hstep.sext32 i hi
            · simp only [movsxPost, hw]
              exact hstep
          exact finishNext hchk post
    | movsxMem dstW dst memOp =>
        rw [h_ins] at hchk
        by_cases hrsp : (dst == .rsp) = true
        · simp [hrsp] at hchk
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
          by_cases hmem : checkMemAccess cert.maxRid cert.globals abs memOp false = true
          · simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
            have hfind := checkMemAccess_sound hs hmem
            cases hf : findValidRegion s.mem (evalMemAddr s.regs s.mem memOp) memOp.width.bytes false cert.maxRid with
            | none => simp [hf] at hfind
            | some pr =>
                rcases pr with ⟨rid, r⟩
                let v := writeBits dstW (s.regs.get dst) (signExtendBits memOp.width (loadBytesFromRegion r ((evalMemAddr s.regs s.mem memOp).toNat - r.base.toNat) memOp.width.bytes))
                have hiv : (if dstW == .w32 then Interval.u32Any else Interval.full).contains v := by
                  cases dstW <;> simp [v, writeBits, Interval.u32Any, Interval.full, Interval.contains] <;> bv_decide
                have htn : (if dstW == .w32 then Tnum.u32Any else Tnum.unknown).contains v := by
                  cases dstW <;> simp [v, writeBits, Tnum.u32Any, Tnum.unknown, Tnum.contains] <;> bv_decide
                have hstep := writeFresh_sound (dst := dst) (newVal := v)
                  (cap := .scalar) (keepFlags := true) (newFlags := s.flags) hwf hs hiv htn trivial (fun _ => rfl)
                exact finishNext hchk hstep
          · simp [hmem] at hchk
    | cmovReg cond w dst src =>
        rw [h_ins] at hchk
        by_cases hrsp : (dst == .rsp) = true
        · simp [hrsp] at hchk
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
          let rawV := if evalCond cond s.flags then s.regs.get src else s.regs.get dst
          let newV := writeBits w (s.regs.get dst) rawV
          have hreg_eq : (if evalCond cond s.flags then s.regs.write dst w (s.regs.get src) else s.regs.write dst w (s.regs.get dst)) = s.regs.set dst newV := by
            cases h : evalCond cond s.flags <;> simp [h, newV, rawV, RegFile.write]
          rw [hreg_eq]
          have hiv_raw : (((refineCond abs cond false).getInterval (abs.regVals dst)).join ((refineCond abs cond true).getInterval (abs.regVals src))).contains rawV := by
            dsimp only [rawV]
            by_cases hc : evalCond cond s.flags = true
            · simp only [hc, ↓reduceIte]
              exact Interval.join_sound_right (by rw [hs.regVals src]; exact (refineCond_sound hs hc).getInterval_sound _)
            · simp only [hc]
              exact Interval.join_sound_left (by rw [hs.regVals dst]; exact (refineCond_sound hs (Bool.eq_false_iff.mpr hc)).getInterval_sound _)
          have htn_raw : (((refineCond abs cond false).getTnum (abs.regVals dst)).join ((refineCond abs cond true).getTnum (abs.regVals src))).contains rawV := by
            dsimp only [rawV]
            by_cases hc : evalCond cond s.flags = true
            · simp only [hc, ↓reduceIte]
              exact Tnum.join_sound_right (by rw [hs.regVals src]; exact (refineCond_sound hs hc).getTnum_sound _)
            · simp only [hc]
              exact Tnum.join_sound_left (by rw [hs.regVals dst]; exact (refineCond_sound hs (Bool.eq_false_iff.mpr hc)).getTnum_sound _)
          have hbase := writeFresh_sound (dst := dst) (newVal := newV)
            (cap := (abs.regCaps dst).derived (abs.regCaps src)) (keepFlags := true) (newFlags := s.flags) hwf hs
            (Interval.truncateBits_sound w hiv_raw) (Tnum.truncateBits_sound w htn_raw) derived_valid (fun _ => rfl)
          exact finishNext hchk (cmovPost_sound (w := w) (c := cond) (dst := dst) (src := src) hs hbase)
    | loadMem w dst memOp =>
        rw [h_ins] at hchk
        by_cases hrsp : (dst == .rsp) = true
        · simp [hrsp] at hchk
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
          by_cases hmem : checkMemAccess cert.maxRid cert.globals abs memOp false = true
          · simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
            have hfind := checkMemAccess_sound hs hmem
            cases hf : findValidRegion s.mem (evalMemAddr s.regs s.mem memOp) memOp.width.bytes false cert.maxRid with
            | none => simp [hf] at hfind
            | some pr =>
                rcases pr with ⟨rid, r⟩
                let v := writeBits w (s.regs.get dst) (loadBytesFromRegion r ((evalMemAddr s.regs s.mem memOp).toNat - r.base.toNat) memOp.width.bytes)
                have hiv : (if w == .w32 then Interval.u32Any else Interval.full).contains v := by
                  cases w <;> simp [v, writeBits, Interval.u32Any, Interval.full, Interval.contains] <;> bv_decide
                have htn : (if w == .w32 then Tnum.u32Any else Tnum.unknown).contains v := by
                  cases w <;> simp [v, writeBits, Tnum.u32Any, Tnum.unknown, Tnum.contains] <;> bv_decide
                have hstep := writeFresh_sound (dst := dst) (newVal := v)
                  (cap := .scalar) (keepFlags := true) (newFlags := s.flags) hwf hs hiv htn trivial (fun _ => rfl)
                exact finishNext hchk hstep
          · simp [hmem] at hchk
    | storeReg w memOp src =>
        rw [h_ins] at hchk; dsimp only
        by_cases hmem : checkMemAccess cert.maxRid cert.globals abs memOp true = true
        · simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          have hfind := checkMemAccess_sound hs hmem
          cases hf : findValidRegion s.mem (evalMemAddr s.regs s.mem memOp) memOp.width.bytes true cert.maxRid with
          | none => simp [hf] at hfind
          | some pr =>
              rcases pr with ⟨rid, r⟩
              exact finishNext (Bool.and_eq_true_iff.mp hchk).2
                (storeRegion_sound (v := readBits w (s.regs.get src)) hs hf s.vecCount)
        · simp [hmem] at hchk
    | storeImm _ memOp imm =>
        rw [h_ins] at hchk; dsimp only
        by_cases hmem : checkMemAccess cert.maxRid cert.globals abs memOp true = true
        · simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          have hfind := checkMemAccess_sound hs hmem
          cases hf : findValidRegion s.mem (evalMemAddr s.regs s.mem memOp) memOp.width.bytes true cert.maxRid with
          | none => simp [hf] at hfind
          | some pr =>
              rcases pr with ⟨rid, r⟩
              exact finishNext hchk (storeRegion_sound (v := (BitVec.ofInt 64 imm)) hs hf s.vecCount)
        · simp [hmem] at hchk
    | lea w dst memOp =>
        rw [h_ins] at hchk
        by_cases hrsp : (dst == .rsp) = true
        · simp [hrsp] at hchk
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
          let addr := evalMemAddr s.regs s.mem memOp
          let v := writeBits w (s.regs.get dst) addr
          have hiv : (if w == .w32 then Interval.u32Any else Interval.full).contains v := by
            cases w <;> simp [v, writeBits, Interval.u32Any, Interval.full, Interval.contains] <;> bv_decide
          have htn : (if w == .w32 then Tnum.u32Any else Tnum.unknown).contains v := by
            cases w <;> simp [v, writeBits, Tnum.u32Any, Tnum.unknown, Tnum.contains] <;> bv_decide
          let cap := leaCap cert.globals abs w memOp
          have hcap : CapValid cert.maxRid s.mem (fun k => if k == abs.nextVal then v else env k) v cap := by
            dsimp only [cap, leaCap]
            split
            · rename_i hzero
              simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hzero
              rcases hzero with ⟨⟨rfl, hix⟩, hdisp⟩
              cases hgl : memOp.global with
              | some gid =>
                  cases hba : memOp.base with
                  | some _ => simp [CapValid]
                  | none =>
                      cases hgf : cert.globals.find? (fun g => g.rid == gid) with
                      | none => simp [hgf, CapValid]
                      | some g =>
                          simp only [hgf]
                          have hgmem := List.mem_of_find?_eq_some hgf
                          have hgid : g.rid = gid := by simpa using List.find?_some hgf
                          rcases hs.memWf.2 g hgmem with ⟨hlt, r, hreg, ha, hsz, hnw, hwr, _, hf⟩
                          rw [hgid] at hlt hreg
                          refine ⟨hlt, r, hreg, ha, ?_, hsz, hnw, hwr, hf⟩
                          dsimp only [v, addr, evalMemAddr, writeBits]
                          simp [hgl, hix, hdisp, hreg]
              | none =>
                  cases hba : memOp.base with
                  | none => simp [CapValid]
                  | some baseReg =>

                      have hbase_lt : (abs.regCaps baseReg).valsLt abs.nextVal = true := by
                        unfold AbsState.wf at hwf; simp only [Bool.and_eq_true] at hwf
                        have h := (List.all_eq_true.mp hwf.1.1.1.1.1.1) baseReg (Reg.mem_all baseReg)
                        simp only [Bool.and_eq_true] at h; exact h.2
                      have hv_eq : v = s.regs.get baseReg := by
                        dsimp only [v, addr, evalMemAddr, writeBits]
                        simp [hgl, hba, hix, hdisp]
                      rw [hv_eq]
                      exact CapValid_env_upd hbase_lt (hs.regCaps baseReg)
            · exact derived_valid
          have hstep := writeFresh_sound (dst := dst) (newVal := v) (cap := cap)
            (keepFlags := true) (newFlags := s.flags) hwf hs hiv htn hcap (fun _ => rfl)
          exact finishNext hchk hstep
    | aluReg op w dst src =>
        rw [h_ins] at hchk
        by_cases hrsp : (dst == .rsp) = true
        · simp [hrsp] at hchk
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
          exact finishNext hchk (stepAluRegAbs_sound hwf hs)
    | aluImm op w dst imm =>
        rw [h_ins] at hchk
        by_cases hrsp : (dst == .rsp) = true
        · simp [hrsp] at hchk
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
          exact finishNext hchk (stepAluImmAbs_sound hwf hs)
    | imulReg w dst src =>
        rw [h_ins] at hchk
        by_cases hrsp : (dst == .rsp) = true
        · simp [hrsp] at hchk
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
          let v := writeBits w (s.regs.get dst) (readBits w (s.regs.get dst) * readBits w (s.regs.get src))
          have hiv : (if w == .w32 then Interval.u32Any else Interval.full).contains v := by
            cases w <;> simp [v, writeBits, Interval.u32Any, Interval.full, Interval.contains] <;> bv_decide
          have htn : (if w == .w32 then Tnum.u32Any else Tnum.unknown).contains v := by
            cases w <;> simp [v, writeBits, Tnum.u32Any, Tnum.unknown, Tnum.contains] <;> bv_decide
          have hstep := writeFresh_sound (dst := dst) (newVal := v) (cap := (abs.regCaps dst).derived (abs.regCaps src))
            (keepFlags := false) (newFlags := {}) hwf hs hiv htn derived_valid (by intro h; cases h)
          exact finishNext hchk hstep
    | imulImm w dst src imm =>
        rw [h_ins] at hchk
        by_cases hrsp : (dst == .rsp) = true
        · simp [hrsp] at hchk
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
          let v := writeBits w (s.regs.get dst) (readBits w (s.regs.get src) * readBits w (BitVec.ofInt 64 imm))
          have hiv : ((abs.getInterval (abs.regVals src)).mulConstBits (BitVec.ofInt 64 imm) w).contains v := by
            have hsrc := hs.getInterval_sound (abs.regVals src)
            rw [← hs.regVals src] at hsrc
            exact Interval.mulConstBits_sound w hsrc
          have htn : (if w == .w32 then Tnum.u32Any else Tnum.unknown).contains v := by
            cases w <;> simp [v, writeBits, Tnum.u32Any, Tnum.unknown, Tnum.contains] <;> bv_decide
          have hstep := writeFresh_sound (dst := dst) (newVal := v) (cap := (abs.regCaps src).derived)
            (keepFlags := false) (newFlags := {}) hwf hs hiv htn derived_valid (by intro h; cases h)
          by_cases hw : w = .w64
          · subst w
            simp only [beq_self_eq_true, ↓reduceIte] at hchk
            have hm := recordScale_sound (src := src) (stride := (BitVec.ofInt 64 imm).toNat)
              hwf hs hstep (by
                dsimp only [v, writeBits]
                rw [readBits_w64, readBits_w64, BitVec.toNat_mul])
            exact finishNext hchk hm
          · have hn : (w == .w64) = false := beq_false_of_ne hw
            simp only [hn, Bool.false_eq_true, ↓reduceIte] at hchk
            exact finishNext hchk hstep
    | incDec isInc w dst =>
        rw [h_ins] at hchk
        by_cases hrsp : (dst == .rsp) = true
        · simp [hrsp] at hchk
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
          have h1 : BitVec.ofInt 64 1 = 1#64 := rfl
          have hstep := stepAluImmAbs_sound (fl := { (aluFlags (if isInc then .add else .sub) w (s.regs.get dst) 1#64 s.flags) with cf := s.flags.cf }) (op := if isInc then AluOp.add else AluOp.sub) (w := w) (dst := dst) (imm := 1) hwf hs
          rw [h1] at hstep
          exact finishNext hchk hstep
    | cmpMem lhs memOp reverse =>
        rw [h_ins] at hchk
        by_cases hmem : checkMemAccess cert.maxRid cert.globals abs memOp false = true
        · simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          have hfind := checkMemAccess_sound hs hmem
          dsimp only
          cases hf : findValidRegion s.mem (evalMemAddr s.regs s.mem memOp) memOp.width.bytes false cert.maxRid with
          | none => simp [hf] at hfind
          | some pr =>
              rcases pr with ⟨rid, r⟩
              let v := loadBytesFromRegion r ((evalMemAddr s.regs s.mem memOp).toNat - r.base.toNat) memOp.width.bytes
              let f := if reverse then cmpFlags memOp.width v (s.regs.get lhs) else cmpFlags memOp.width (s.regs.get lhs) v
              have hv : Satisfies cert.maxRid cert.globals { s with pc := s.pc+1, flags := f }
                  { abs with flags := .none } env := { hs with flags := trivial }
              exact finishNext hchk hv
        · simp [hmem] at hchk
    | setcc dst cond => simp [h_ins] at hchk
    | rotateCL right w dst =>
        rw [h_ins] at hchk
        by_cases hrsp : (dst == .rsp) = true
        · simp [hrsp] at hchk
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
          let n := (s.regs.get .rcx).toNat % w.bits
          let v := (s.regs.get dst).truncate w.bits
          let result := if right then v.rotateRight n else v.rotateLeft n
          have ht := scalarWrite_sound w (s.regs.get dst) (result.setWidth 64)
          exact finishNext hchk (writeFresh_sound (dst := dst) (cap := (abs.regCaps dst).derived (abs.regCaps .rcx))
            (keepFlags := false) hwf hs ht.1 ht.2 derived_valid (by simp))
    | mul w src =>
        rw [h_ins] at hchk widths
        have hn : (w == .w8) = false := by cases w <;> first | rfl | contradiction
        simp only [hn, Bool.false_eq_true, ↓reduceIte]
        let prod := (readBits w (s.regs.get .rax)).toNat * (readBits w (s.regs.get src)).toNat
        let hi := BitVec.ofNat 64 (prod >>> w.bits)
        let lo := BitVec.ofNat 64 prod
        let rf := s.regs.write .rax w lo
        obtain ⟨_, step⟩ := writePair_sound .rax .rdx src (writeBits w (s.regs.get .rax) lo)
          (writeBits w (rf.get .rdx) hi) { cf := hi != 0, of := hi != 0 } hwf hs
        exact finishNext hchk step
    | xchg w l r =>
        rw [h_ins] at hchk
        let rf := s.regs.write l w (s.regs.get r)
        obtain ⟨_, step⟩ := writePair_sound l r r (writeBits w (s.regs.get l) (s.regs.get r))
          (writeBits w (rf.get r) (s.regs.get l)) s.flags hwf hs
        exact finishNext hchk step
    | neg w dst | unary64 dst rotate =>
        rw [h_ins] at hchk
        by_cases hrsp : (dst == .rsp) = true
        · simp [hrsp] at hchk
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
          exact finishNext hchk (writeFresh_sound (dst := dst) (cap := (abs.regCaps dst).derived)
            (keepFlags := false) hwf hs (Interval.full_contains _) (Tnum.unknown_contains _) derived_valid (by simp))
    | cmpReg w lhs rhs =>
        rw [h_ins] at hchk
        have hs' : Satisfies cert.maxRid cert.globals
            { s with pc := s.pc + 1, flags := cmpFlags w (s.regs.get lhs) (s.regs.get rhs) }
            { abs with flags := .cmpVals w (abs.regVals lhs) (abs.regVals rhs) } env :=
          { hs with flags := by simp [FlagFact.holds, hs.regVals lhs, hs.regVals rhs] }
        exact finishNext hchk hs'
    | cmpImm w lhs imm =>
        rw [h_ins] at hchk
        have hs' : Satisfies cert.maxRid cert.globals
            { s with pc := s.pc + 1, flags := cmpFlags w (s.regs.get lhs) (BitVec.ofInt 64 imm) }
            { abs with flags := .cmpImm w (abs.regVals lhs) (BitVec.ofInt 64 imm) } env :=
          { hs with flags := by simp [FlagFact.holds, hs.regVals lhs] }
        exact finishNext hchk hs'
    | testReg w lhs rhs =>
        rw [h_ins] at hchk
        have hfl' : (if lhs == rhs then FlagFact.cmpImm w (abs.regVals lhs) 0#64 else .none).holds
            (testFlags w (s.regs.get lhs) (s.regs.get rhs)) env := by
          by_cases heq : (lhs == rhs) = true
          · have heq' : lhs = rhs := by simpa using heq
            subst heq'; simp [FlagFact.holds, hs.regVals lhs, testSelf_eq_cmpZero]
          · simp [heq, FlagFact.holds]
        have hs' : Satisfies cert.maxRid cert.globals
            { s with pc := s.pc + 1, flags := testFlags w (s.regs.get lhs) (s.regs.get rhs) }
            { abs with flags := if lhs == rhs then FlagFact.cmpImm w (abs.regVals lhs) 0#64 else .none } env :=
          { hs with flags := hfl' }
        exact finishNext hchk hs'
    | cqo w =>
        rw [h_ins] at hchk
        cases w with
        | w8 | w16 => simp at hchk
        | w32 =>
            simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hchk
            let sign := if (s.regs.get .rax &&& 0x80000000#64) != 0#64 then 0x00000000FFFFFFFF#64 else 0#64
            have hiv : Interval.u32Any.contains sign := by dsimp only [sign]; split <;> (unfold Interval.u32Any Interval.contains; bv_decide)
            have htn : Tnum.u32Any.contains sign := by dsimp only [sign]; split <;> (unfold Tnum.u32Any Tnum.contains; bv_decide)
            have hstep := writeFresh_sound (dst := .rdx) (newVal := sign) (cap := .scalar)
              (keepFlags := true) (newFlags := s.flags) hwf hs hiv htn trivial (fun _ => rfl)
            have hrdx' : RdxSignExtHolds (some .w32) (s.regs.set .rdx sign) := by
              simp [RdxSignExtHolds, RegFile.set, sign]
            have hs' : Satisfies cert.maxRid cert.globals
                { s with pc := s.pc + 1, regs := s.regs.set .rdx sign, flags := s.flags }
                { abs.writeFresh .rdx Interval.u32Any Tnum.u32Any .scalar true with rdxSignExt := some .w32 } _ :=
              { hstep with rdxSignExt := hrdx' }
            exact finishNext hchk hs'
        | w64 =>
            simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hchk
            let sign := if (s.regs.get .rax &&& 0x8000000000000000#64) != 0#64 then 0xFFFFFFFFFFFFFFFF#64 else 0#64
            have hstep := writeFresh_sound (dst := .rdx) (newVal := sign)
              (iv := Interval.full) (tn := Tnum.unknown) (cap := .scalar)
              (keepFlags := true) (newFlags := s.flags) hwf hs (Interval.full_contains _) (Tnum.unknown_contains _) trivial (fun _ => rfl)
            have hrdx' : RdxSignExtHolds (some .w64) (s.regs.set .rdx sign) := by
              simp [RdxSignExtHolds, RegFile.set, sign]
            have hs' : Satisfies cert.maxRid cert.globals
                { s with pc := s.pc + 1, regs := s.regs.set .rdx sign, flags := s.flags }
                { abs.writeFresh .rdx Interval.full Tnum.unknown .scalar true with rdxSignExt := some .w64 } _ :=
              { hstep with rdxSignExt := hrdx' }
            exact finishNext hchk hs'
    | divU w divisor =>
        rw [h_ins] at hchk; dsimp only
        cases w with
        | w8 | w16 => simp at hchk
        | w64 =>
            dsimp only at hchk
            split at hchk
            · simp at hchk
            · rename_i hsafe_neg
              have hsafe : ((decide (1#64 ≤ (abs.getInterval (abs.regVals divisor)).lo) || (abs.getTnum (abs.regVals divisor)).isNonZero) &&
                  (decide ((abs.getInterval (abs.regVals .rdx)).hi < (abs.getInterval (abs.regVals divisor)).lo) ||
                   ((abs.getInterval (abs.regVals .rdx)).hi == 0#64) ||
                   proveDiffLe (abs.regVals .rdx) (abs.regVals divisor) 1 abs.diffs)) = true := by
                cases h : ((decide (1#64 ≤ (abs.getInterval (abs.regVals divisor)).lo) || (abs.getTnum (abs.regVals divisor)).isNonZero) &&
                  (decide ((abs.getInterval (abs.regVals .rdx)).hi < (abs.getInterval (abs.regVals divisor)).lo) ||
                   ((abs.getInterval (abs.regVals .rdx)).hi == 0#64) ||
                   proveDiffLe (abs.regVals .rdx) (abs.regVals divisor) 1 abs.diffs))
                · simp [h] at hsafe_neg
                · rfl
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hsafe
              have hivDiv := hs.getInterval_sound (abs.regVals divisor)
              have htnDiv := hs.getTnum_sound (abs.regVals divisor)
              have hivRdx := hs.getInterval_sound (abs.regVals .rdx)
              rw [← hs.regVals divisor] at hivDiv htnDiv
              rw [← hs.regVals .rdx] at hivRdx
              have hnz : s.regs.get divisor ≠ 0#64 := by
                rcases hsafe.1 with hlo | htn
                · have h1 := BitVec.le_trans hlo hivDiv.1; bv_decide
                · exact Tnum.isNonZero_sound htn htnDiv
              have hlt : (s.regs.get .rdx).toNat < (s.regs.get divisor).toNat := by
                rcases hsafe.2 with (hivLt | hr0) | hdiff
                · have h1 := BitVec.le_def.mp hivRdx.2
                  have h2 := BitVec.lt_def.mp hivLt
                  have h3 := BitVec.le_def.mp hivDiv.1
                  omega
                · have h1 := BitVec.le_def.mp hivRdx.2
                  rw [hr0] at h1
                  have hdnz : (s.regs.get divisor).toNat ≠ 0 := by
                    intro hz; apply hnz; apply BitVec.eq_of_toNat_eq; simpa using hz
                  simp at h1; omega
                · have h := proveDiffLe_sound env _ _ _ abs.diffs hs.diffs hdiff
                  rw [← hs.regVals .rdx, ← hs.regVals divisor] at h; omega
              have hdivOk := divU64_no_fault (s.regs.get .rax) (s.regs.get .rdx) (s.regs.get divisor) hnz hlt
              cases hd : execDivU .w64 (s.regs.get .rax) (s.regs.get .rdx) (s.regs.get divisor) with
              | none => simp [hd] at hdivOk
              | some qr =>
                  rcases qr with ⟨newRax, newRdx⟩
                  have hstep1 := writeFresh_sound (dst := .rax) (newVal := newRax)
                    (iv := Interval.full) (tn := Tnum.unknown) (cap := abs.divCap divisor)
                    (keepFlags := false) (newFlags := {}) hwf hs (Interval.full_contains _) (Tnum.unknown_contains _) derived_valid (by intro h; cases h)
                  have hstep1' : Satisfies cert.maxRid cert.globals
                      { s with pc := s.pc, regs := s.regs.set .rax newRax, flags := {} }
                      (abs.writeFresh .rax Interval.full Tnum.unknown (abs.divCap divisor) false) _ := { hstep1 with }
                  have hwf1 : (abs.writeFresh .rax Interval.full Tnum.unknown (abs.divCap divisor) false).wf = true :=
                    writeFresh_preserves_wf abs .rax Interval.full Tnum.unknown false hwf derived_valsLt
                  have hstep2 := writeFresh_sound (dst := .rdx) (newVal := newRdx)
                    (iv := Interval.full) (tn := Tnum.unknown) (cap := abs.divCap divisor)
                    (keepFlags := false) (newFlags := {}) hwf1 hstep1' (Interval.full_contains _) (Tnum.unknown_contains _) derived_valid (by intro h; cases h)
                  have old := hwf
                  simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at old
                  have lt := (old.1.1.1.1.1.1 divisor (Reg.mem_all divisor)).1
                  exact finishNext hchk (remPost_sound (d := divisor) hs hstep2
                    (by simp only [AbsState.writeFresh, beq_iff_eq, Nat.ne_of_lt lt, Nat.ne_of_lt (show abs.regVals divisor < abs.nextVal + 1 from Nat.lt_succ_of_lt lt), ↓reduceIte])
                    (execDivU_rem (by simp) hd))
        | w32 =>
            dsimp only at hchk
            split at hchk
            · simp at hchk
            · rename_i hsafe_neg
              have hsafe : ((abs.getInterval (abs.regVals divisor)).fitsInBits .w32 &&
                  (abs.getInterval (abs.regVals .rdx)).fitsInBits .w32 &&
                  (decide (1#64 ≤ (abs.getInterval (abs.regVals divisor)).lo) || (abs.getTnum (abs.regVals divisor)).isNonZero) &&
                  (decide ((abs.getInterval (abs.regVals .rdx)).hi < (abs.getInterval (abs.regVals divisor)).lo) ||
                   ((abs.getInterval (abs.regVals .rdx)).hi == 0#64) ||
                   proveDiffLe (abs.regVals .rdx) (abs.regVals divisor) 1 abs.diffs)) = true := by
                cases h : ((abs.getInterval (abs.regVals divisor)).fitsInBits .w32 &&
                  (abs.getInterval (abs.regVals .rdx)).fitsInBits .w32 &&
                  (decide (1#64 ≤ (abs.getInterval (abs.regVals divisor)).lo) || (abs.getTnum (abs.regVals divisor)).isNonZero) &&
                  (decide ((abs.getInterval (abs.regVals .rdx)).hi < (abs.getInterval (abs.regVals divisor)).lo) ||
                   ((abs.getInterval (abs.regVals .rdx)).hi == 0#64) ||
                   proveDiffLe (abs.regVals .rdx) (abs.regVals divisor) 1 abs.diffs))
                · simp [h] at hsafe_neg
                · rfl
              simp only [Bool.and_eq_true, Bool.or_eq_true, Interval.fitsInBits, decide_eq_true_eq, beq_iff_eq] at hsafe
              have hivDiv := hs.getInterval_sound (abs.regVals divisor)
              have htnDiv := hs.getTnum_sound (abs.regVals divisor)
              have hivRdx := hs.getInterval_sound (abs.regVals .rdx)
              rw [← hs.regVals divisor] at hivDiv htnDiv
              rw [← hs.regVals .rdx] at hivRdx
              have hreadDiv : readBits .w32 (s.regs.get divisor) = s.regs.get divisor :=
                readBits_eq_of_le_mask (BitVec.le_trans hivDiv.2 hsafe.1.1.1)
              have hreadRdx : readBits .w32 (s.regs.get .rdx) = s.regs.get .rdx :=
                readBits_eq_of_le_mask (BitVec.le_trans hivRdx.2 hsafe.1.1.2)
              have hnz : readBits .w32 (s.regs.get divisor) ≠ 0#64 := by
                rw [hreadDiv]
                rcases hsafe.1.2 with hlo | htn
                · have h1 := BitVec.le_trans hlo hivDiv.1; bv_decide
                · exact Tnum.isNonZero_sound htn htnDiv
              have hlt : (readBits .w32 (s.regs.get .rdx)).toNat < (readBits .w32 (s.regs.get divisor)).toNat := by
                rw [hreadDiv, hreadRdx]
                rcases hsafe.2 with (hivLt | hr0) | hdiff
                · have h1 := BitVec.le_def.mp hivRdx.2
                  have h2 := BitVec.lt_def.mp hivLt
                  have h3 := BitVec.le_def.mp hivDiv.1
                  omega
                · have h1 := BitVec.le_def.mp hivRdx.2
                  rw [hr0] at h1
                  have hdnz : (s.regs.get divisor).toNat ≠ 0 := by
                    intro hz; apply hnz; rw [hreadDiv]; apply BitVec.eq_of_toNat_eq; simpa using hz
                  simp at h1; omega
                · have h := proveDiffLe_sound env _ _ _ abs.diffs hs.diffs hdiff
                  rw [← hs.regVals .rdx, ← hs.regVals divisor] at h; omega
              have hdivOk := divU32_no_fault (s.regs.get .rax) (s.regs.get .rdx) (s.regs.get divisor) hnz hlt
              cases hd : execDivU .w32 (s.regs.get .rax) (s.regs.get .rdx) (s.regs.get divisor) with
              | none => simp [hd] at hdivOk
              | some qr =>
                  rcases qr with ⟨newRax, newRdx⟩
                  have hqr_w32 : Interval.u32Any.contains newRax ∧ Tnum.u32Any.contains newRax ∧
                                 Interval.u32Any.contains newRdx ∧ Tnum.u32Any.contains newRdx := by
                    unfold execDivU at hd
                    have hwne : (Width.w32 == Width.w8) = false := by decide
                    simp only [hwne, Bool.false_eq_true, ↓reduceIte] at hd
                    split at hd
                    · cases hd
                    · split at hd
                      · cases hd
                      · simp only [Option.some.injEq, Prod.mk.injEq] at hd
                        rcases hd with ⟨rfl, rfl⟩
                        exact ⟨(writeBits_w32_u32Any _ _).1, (writeBits_w32_u32Any _ _).2,
                               (writeBits_w32_u32Any _ _).1, (writeBits_w32_u32Any _ _).2⟩
                  have hstep1 := writeFresh_sound (dst := .rax) (newVal := newRax)
                    (iv := Interval.u32Any) (tn := Tnum.u32Any) (cap := abs.divCap divisor)
                    (keepFlags := false) (newFlags := {}) hwf hs hqr_w32.1 hqr_w32.2.1 derived_valid (by intro h; cases h)
                  have hstep1' : Satisfies cert.maxRid cert.globals
                      { s with pc := s.pc, regs := s.regs.set .rax newRax, flags := {} }
                      (abs.writeFresh .rax Interval.u32Any Tnum.u32Any (abs.divCap divisor) false) _ := { hstep1 with }
                  have hwf1 : (abs.writeFresh .rax Interval.u32Any Tnum.u32Any (abs.divCap divisor) false).wf = true :=
                    writeFresh_preserves_wf abs .rax Interval.u32Any Tnum.u32Any false hwf derived_valsLt
                  have hstep2 := writeFresh_sound (dst := .rdx) (newVal := newRdx)
                    (iv := Interval.u32Any) (tn := Tnum.u32Any) (cap := abs.divCap divisor)
                    (keepFlags := false) (newFlags := {}) hwf1 hstep1' hqr_w32.2.2.1 hqr_w32.2.2.2 derived_valid (by intro h; cases h)
                  have old := hwf
                  simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at old
                  have lt := (old.1.1.1.1.1.1 divisor (Reg.mem_all divisor)).1
                  exact finishNext hchk (remPost_sound (d := divisor) hs hstep2
                    (by simp only [AbsState.writeFresh, beq_iff_eq, Nat.ne_of_lt lt, Nat.ne_of_lt (show abs.regVals divisor < abs.nextVal + 1 from Nat.lt_succ_of_lt lt), ↓reduceIte])
                    (execDivU_rem (by simp) hd))
    | divS w divisor =>
        rw [h_ins] at hchk; dsimp only
        by_cases hsafe : abs.divSignedSafe w divisor = true
        · simp only [hsafe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          have hdivOk := divSignedSafe_sound hs hsafe
          cases hd : execDivS w (s.regs.get .rax) (s.regs.get .rdx) (s.regs.get divisor) with
          | none => simp [hd] at hdivOk
          | some qr =>
              rcases qr with ⟨q, r⟩
              let iv := if w == .w32 then Interval.u32Any else Interval.full
              let tn := if w == .w32 then Tnum.u32Any else Tnum.unknown
              have bounds := divSigned_result hd
              have hstep1 := writeFresh_sound (dst := .rax) (newVal := q)
                (iv := iv) (tn := tn) (cap := abs.divCap divisor)
                (keepFlags := false) (newFlags := {}) hwf hs bounds.1 bounds.2.1 derived_valid (by intro h; cases h)
              have hstep1' : Satisfies cert.maxRid cert.globals
                  { s with pc := s.pc, regs := s.regs.set .rax q, flags := {} }
                  (abs.writeFresh .rax iv tn (abs.divCap divisor) false) _ := { hstep1 with }
              have hwf1 : (abs.writeFresh .rax iv tn (abs.divCap divisor) false).wf = true :=
                writeFresh_preserves_wf abs .rax iv tn false hwf derived_valsLt
              have hstep2 := writeFresh_sound (dst := .rdx) (newVal := r)
                (iv := iv) (tn := tn) (cap := abs.divCap divisor)
                (keepFlags := false) (newFlags := {}) hwf1 hstep1' bounds.2.2.1 bounds.2.2.2 derived_valid (by intro h; cases h)
              exact finishNext hchk hstep2
        · simp [hsafe] at hchk
    | jmp target =>
        rw [h_ins] at hchk
        have hs' : Satisfies cert.maxRid cert.globals { s with pc := target } abs env := { hs with }
        exact finishNext hchk hs'
    | jcc cond target =>
        rw [h_ins] at hchk
        simp only [Bool.and_eq_true] at hchk
        dsimp only
        cases hbr : evalCond cond s.flags with
        | true =>
            simp only [↓reduceIte]
            have hs' : Satisfies cert.maxRid cert.globals { s with pc := target } (refineCond abs cond true) env :=
              { refineCond_sound hs hbr with }
            exact finishNext hchk.1 hs'
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hs' : Satisfies cert.maxRid cert.globals { s with pc := s.pc + 1 } (refineCond abs cond false) env :=
              { refineCond_sound hs hbr with }
            exact finishNext hchk.2 hs'
    | stackStore r disp push =>
        rw [h_ins] at hchk
        dsimp only at hchk ⊢
        rw [hs.spDelta]
        by_cases h : (disp < 0 || disp % 8 != 0 || (if push then abs.spDelta - 8 else abs.spDelta) + disp + 8 > 0) = true
        · simp [h] at hchk
        · simp only [h] at hchk ⊢
          refine finishNext (env' := env) hchk ?_
          refine { hs with
            regCaps := fun r0 => CapValid_spDelta (hs.regCaps r0)
            spDelta := rfl
            initialized := by
              cases push
              · exact hs.initialized
              · simp
                omega
            slots := ?_ }
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hm
          · simp only [setSlot, ↓reduceIte, hs.regVals r]
            exact ⟨trivial, CapValid_spDelta (by rw [← hs.regVals r]; exact hs.regCaps r)⟩
          · obtain ⟨hm, hne⟩ := List.mem_filter.mp hm
            simp only [bne_iff_ne] at hne
            exact ⟨by simp only [setSlot, hne, ↓reduceIte]; exact (hs.slots p hm).1,
                   CapValid_spDelta (hs.slots p hm).2⟩
    | stackLoad r disp pop =>
        rw [h_ins] at hchk
        dsimp only at hchk ⊢
        rw [hs.spDelta]
        by_cases h : invalidStackLoad r disp (abs.spDelta + disp) pop = true
        · simp [h] at hchk
        · simp only [h] at hchk ⊢
          have hchk := (Bool.and_eq_true_iff.mp hchk).2
          cases hf : abs.slots.find? (·.off == abs.spDelta + disp) with
          | none => simp [hf] at hchk
          | some p =>
            have hm := hs.slots p (List.mem_of_find?_eq_some hf)
            have hoff : p.off = abs.spDelta + disp := by simpa using List.find?_some hf
            rw [hoff] at hm
            rw [hm.1]
            simp only [hf] at hchk
            refine finishNext (env' := env) hchk ?_
            refine { hs with
              regVals := ?_, regCaps := ?_, rdxSignExt := ?_, spDelta := rfl, initialized := ?_, slots := ?_ }
            · intro r0
              by_cases he : r0 = r <;> simp [AbsState.copyReg, RegFile.set, he, hs.regVals]
            · intro r0
              by_cases he : r0 = r
              · subst r0; simp only [AbsState.copyReg, RegFile.set, beq_self_eq_true, ↓reduceIte]
                exact CapValid_spDelta hm.2
              · simp only [AbsState.copyReg, RegFile.set, he, beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
                exact CapValid_spDelta (hs.regCaps r0)
            · unfold AbsState.copyReg
              by_cases hd : (r == .rax || r == .rdx) = true
              · simp [hd, RdxSignExtHolds]
              · have hne1 : Reg.rax ≠ r := fun h => by subst h; simp at hd
                have hne2 : Reg.rdx ≠ r := fun h => by subst h; simp at hd
                have h0 := hs.rdxSignExt
                cases ho : abs.rdxSignExt with
                | none => simp [hd, RdxSignExtHolds]
                | some w0 => rw [ho] at h0; cases w0 <;> simp [hd, RdxSignExtHolds, RegFile.set, hne1, hne2] at h0 ⊢ <;> exact h0
            · intro k lo hi
              cases pop
              · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true lo, hs.initialized k lo hi⟩
              · simp at lo hi
                omega
            · intro q hq
              obtain ⟨hq, hle⟩ := List.mem_filter.mp hq
              simp only [decide_eq_true_eq] at hle
              exact ⟨by simp only [keepSlots, hle, ↓reduceIte]; exact (hs.slots q hq).1,
                     CapValid_spDelta (hs.slots q hq).2⟩
    | callerStackLoad w dst off =>
        rw [h_ins] at hchk
        dsimp only at hchk ⊢
        rw [hs.spDelta]
        by_cases h : invalidStackLoad dst ((8 + off.toNat : Int) - abs.spDelta) (8 + off.toNat : Int) false = true
        · simp [h] at hchk
        · simp only [h, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
          have hchk := (Bool.and_eq_true_iff.mp hchk).2
          cases hf : abs.slots.find? (·.off == (8 + off.toNat : Int)) with
          | none => simp [hf] at hchk
          | some p =>
            have hp := List.mem_of_find?_eq_some hf
            have hm := hs.slots p hp
            have hoff : p.off = (8 + off.toNat : Int) := by simpa using List.find?_some hf
            rw [hoff] at hm
            rw [hm.1]
            simp only [hf] at hchk
            by_cases hw : (w == .w64) = true
            · have he : w = .w64 := by simpa using hw
              subst w
              simp only [beq_self_eq_true, ↓reduceIte] at hchk
              exact finishNext hchk (copyReg_sound (dst := dst) hs rfl hm.2)
            · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hchk
              have ht := scalarWrite_sound w (s.regs.get dst) (env p.vid)
              exact finishNext hchk (writeFresh_sound (dst := dst) (keepFlags := true)
                (cap := p.cap.derived) (newFlags := s.flags) hwf hs ht.1 ht.2 derived_valid (by simp))
    | arrLoad w dst m =>
        rw [h_ins] at hchk
        obtain ⟨hc, hn⟩ := Bool.and_eq_true_iff.mp hchk
        obtain ⟨hd, hm⟩ := Bool.and_eq_true_iff.mp hc
        have ok := (checkArray_sound hs hm).1
        have init := checkArray_initialized hs hm
        simp only [bne_iff_ne] at hd
        simp only [beq_false_of_ne hd, ok, init, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        have pair := stackRead_sound w m.width (s.regs.get dst) s.stackBytes (m.stackAddr s)
        exact finishNext hn (writeFresh_sound (dst := dst) (cap := .scalar) (keepFlags := true)
          (newFlags := s.flags) hwf hs pair.1 pair.2 trivial (fun _ => rfl))
    | arrStore m src imm =>
        rw [h_ins] at hchk
        obtain ⟨hc, hn⟩ := Bool.and_eq_true_iff.mp hchk
        obtain ⟨ok, _, disj⟩ := checkArray_sound hs (Bool.and_eq_true_iff.mp hc).2
        simp only [ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine finishNext (env' := env) (post := abs) (s' := s.storeArray m src imm)
          hn { hs with initialized := fun k lo hi => Bool.or_eq_true_iff.mpr (Or.inr (hs.initialized k lo hi)),
                       slots := fun q hq => ?_ }
        simp only [MachineState.storeArray, disj q hq, ↓reduceIte]
        exact hs.slots q hq
    | stackZero n =>
        rw [h_ins] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
        obtain ⟨⟨⟨_, _, _, bound⟩, disj⟩, hn⟩ := hchk
        have safe : ¬ s.mem.spDelta + n > 0 := by rw [hs.spDelta]; omega
        simp only [safe, ↓reduceIte]
        have fresh := writeFresh_sound (dst := .r11) (cap := .scalar) (keepFlags := false)
          (newFlags := { zf := true, cf := s.flags.cf }) hwf hs
          (Interval.full_contains 0) (Tnum.unknown_contains 0) trivial (by simp)
        refine finishNext (post := { abs.writeFresh .r11 Interval.full Tnum.unknown .scalar false with initBytes := n })
          (s' := { s with
            pc := s.pc+1, regs := s.regs.set .r11 0, flags := { zf := true, cf := s.flags.cf },
            stackInit := markBytes s.stackInit s.mem.spDelta n,
            stackBytes := stackWrite s.stackBytes s.mem.spDelta n 0,
            slots := fun k => if k + 8 ≤ s.mem.spDelta ∨ s.mem.spDelta + n ≤ k then s.slots k else none })
          hn { fresh with initialized := ?_, slots := ?_ }
        · intro k lo hi
          change abs.spDelta ≤ k at lo
          change k < abs.spDelta + n at hi
          simp [markBytes, hs.spDelta, lo, hi]
        · intro q hq
          have hd := disj q hq
          simp only [hs.spDelta, hd, ↓reduceIte]
          exact fresh.slots q hq
    | adjRsp delta =>
        rw [h_ins] at hchk
        dsimp only at hchk ⊢
        rw [hs.spDelta]
        let sp := abs.spDelta + delta
        let flags := aluFlags (if delta < 0 then .sub else .add) .w64
          (s.regs.get .rsp + BitVec.ofInt 64 abs.spDelta) (BitVec.ofNat 64 delta.natAbs) s.flags
        refine finishNext (env' := env) (s' := { s with pc := s.pc+1, flags := flags, slots := keepSlots s.slots (max sp abs.spDelta), stackInit := fun k => decide (max sp abs.spDelta ≤ k) && s.stackInit k, mem := { s.mem with spDelta := sp } }) hchk ?_
        refine { hs with
          regCaps := fun r => CapValid_spDelta (hs.regCaps r)
          flags := trivial, spDelta := rfl, initialized := by intro k lo hi; simp at lo hi; omega
          slots := ?_ }
        intro q hq
        obtain ⟨hq, hle⟩ := List.mem_filter.mp hq
        simp only [decide_eq_true_eq] at hle
        exact ⟨by simp only [keepSlots, sp, hle, ↓reduceIte]; exact (hs.slots q hq).1,
               CapValid_spDelta (hs.slots q hq).2⟩
    | bswap w dst =>
        rw [h_ins] at hchk
        simp only [Bool.and_eq_true, bne_iff_ne] at hchk
        obtain ⟨⟨hr, _⟩, hn⟩ := hchk
        simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]
        have ht := scalarWrite_sound w (s.regs.get dst) (swapBytes w (s.regs.get dst))
        exact finishNext hn (writeFresh_sound (dst := dst) (cap := (abs.regCaps dst).derived)
          (keepFlags := true) hwf hs ht.1 ht.2 derived_valid (fun _ => rfl))
    | count op dst src =>
        rw [h_ins] at hchk
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, Bool.not_eq_true'] at hchk
        obtain ⟨⟨⟨⟨hr, hw⟩, hc⟩, hz⟩, hn⟩ := hchk
        simp only [beq_iff_eq] at hw
        obtain ⟨v, hv⟩ := readScalar_sound hs hc
        have safe : (op.isScan && v == 0) = false := by
          rcases hz with h | h
          · simp [h]
          · simp [scanNonZero_sound hs h hv]
        simp only [beq_false_of_ne hr, hv, safe, Bool.false_eq_true, ↓reduceIte]
        have ht := countResult_sound op src.width (s.regs.get dst) v hw
        exact finishNext hn (writeFresh_sound (dst := dst) (cap := .scalar)
          (keepFlags := false) hwf hs ht.1 ht.2 trivial (by simp))
    | crc32 dst src =>
        rw [h_ins] at hchk
        simp only [Bool.and_eq_true, bne_iff_ne] at hchk
        obtain ⟨⟨hr, hc⟩, hn⟩ := hchk
        obtain ⟨v, hv⟩ := readScalar_sound hs hc
        simp only [beq_false_of_ne hr, hv, Bool.false_eq_true, ↓reduceIte]
        have ht := writeBits_w32_u32Any (s.regs.get dst) (crc32c (s.regs.get dst) v src.width)
        exact finishNext hn (writeFresh_sound (dst := dst) (cap := .scalar)
          (keepFlags := true) hwf hs ht.1 ht.2 trivial (fun _ => rfl))
    | aluMem op dst m =>
        rw [h_ins] at hchk
        simp only [Bool.and_eq_true, bne_iff_ne] at hchk
        obtain ⟨⟨hr, hc⟩, hn⟩ := hchk
        obtain ⟨v, hv⟩ := readScalar_sound hs hc
        simp only [beq_false_of_ne hr, hv, Bool.false_eq_true, ↓reduceIte]
        have ht : (aluRegIv m.width).contains (evalAlu op m.width (s.regs.get dst) v) ∧
            (if m.width == .w32 then Tnum.u32Any else Tnum.unknown).contains
              (evalAlu op m.width (s.regs.get dst) v) := scalarWrite_sound _ _ _
        exact finishNext hn (writeFresh_sound (dst := dst) (cap := (abs.regCaps dst).derived)
          (keepFlags := false) hwf hs ht.1 ht.2 derived_valid (by simp))
    | ucomis dbl l r =>
        rw [h_ins] at hchk
        exact finishNext (post := { abs with flags := .none }) (env' := env)
          (s' := { s with pc := s.pc+1, flags := ucomisFlags dbl (s.vregs l) (s.vregs r) })
          hchk { hs with flags := trivial }
    | vecPure =>
        rw [h_ins] at hchk
        exact finishNext hchk { hs with }
    | gprToVec src =>
        rw [h_ins] at hchk
        simp only [Bool.and_eq_true, bne_iff_ne] at hchk
        simp only [beq_false_of_ne hchk.1.1, Bool.false_eq_true, ↓reduceIte]
        exact finishNext hchk.2 { hs with }
    | vecLoad aligned m =>
        rw [h_ins] at hchk
        simp only [Bool.and_eq_true] at hchk
        simp only [vecReadable_sound hs hchk.1, ↓reduceIte]
        exact finishNext hchk.2 { hs with }
    | vecPtest aligned m =>
        rw [h_ins] at hchk
        simp only [Bool.and_eq_true] at hchk
        have h : m.all (vecReadable s cert.maxRid aligned) = true := by
          cases m with
          | none => rfl
          | some m => exact vecReadable_sound (m := m) (aligned := aligned) hs hchk.1
        simp only [h, ↓reduceIte]
        exact finishNext (post := { abs with flags := .none }) (env' := env)
          (s' := { s with pc := s.pc+1, flags := (s.vecOracle s.vecCount).flags, vecCount := s.vecCount+1 })
          hchk.2 { hs with flags := trivial }
    | vecToGpr dst w bits =>
        rw [h_ins] at hchk
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨⟨hr, hw⟩, _⟩, hn⟩ := hchk
        simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]
        have ht := vecResult_sound w bits (s.regs.get dst) ((s.vecOracle s.vecCount).data.truncate 64) hw
        have hs' : Satisfies cert.maxRid cert.globals { s with vecCount := s.vecCount+1 } abs env := { hs with }
        exact finishNext hn (writeFresh_sound (dst := dst) (cap := .scalar)
          (keepFlags := true) hwf hs' ht.1 ht.2 trivial (fun _ => rfl))
    | vecStore aligned m =>
        rw [h_ins] at hchk
        simp only [Bool.and_eq_true] at hchk
        have hc := checkVecAccess_sound hs hchk.1
        have hn := hchk.2
        cases hstk : m.stack <;> simp only [vecStorePost, hstk, Bool.false_eq_true, ↓reduceIte] at hc hn ⊢
        · have ok : (aligned && (evalMemAddr s.regs s.mem m.addr).toNat % m.size.bytes != 0) = false := by
            cases aligned <;> simp [hc.1]
          simp only [ok, Bool.false_eq_true, ↓reduceIte]
          cases hf : findValidRegion s.mem (evalMemAddr s.regs s.mem m.addr) m.size.bytes true cert.maxRid with
          | none => simp [hf] at hc
          | some pr =>
            obtain ⟨rid, r⟩ := pr
            exact finishNext hn (storeRegion_sound (v := (s.vecOracle s.vecCount).data) hs hf (s.vecCount+1))
        · simp only [hc, ↓reduceIte]
          refine finishNext (env' := env)
            (post := { abs with slots := abs.slots.filter (fun q => m.disjoint abs.spDelta q.off) })
            (s' := { s with pc := s.pc+1, vecCount := s.vecCount+1,
                            slots := fun k => if m.disjoint s.mem.spDelta k then s.slots k else none })
            hn { hs with slots := fun q hq => ?_ }
          have hq := List.mem_filter.mp hq
          have sv := hs.slots q hq.1
          simp only [hs.spDelta, hq.2, ↓reduceIte]
          exact sv
    | bzhi w d r c =>
        rw [h_ins] at hchk
        obtain ⟨hd,hn⟩ := Bool.and_eq_true_iff.mp hchk
        simp only [beq_false_of_ne (bne_iff_ne.mp hd), Bool.false_eq_true, ↓reduceIte]
        exact finishNext hn (bzhiPost_sound w d r c hwf hs)
    | kmovFromGpr w k r =>
        rw [h_ins] at hchk
        exact finishNext hchk (kmovPost_sound w k r hs)
    | maskedMove wr lane reg k z m =>
        rw [h_ins] at hchk
        obtain ⟨hc,hn⟩ := Bool.and_eq_true_iff.mp hchk
        obtain ⟨t,eq,ht⟩ := maskedLanes_sound reg z hc _ (Nat.le_refl _) hs
        simp only [eq]
        exact finishNext (s' := { t with pc := s.pc+1 }) (env' := env) (post := abs) hn { ht with }
    | shrx w dst src count =>
        rw [h_ins] at hchk
        simp only [Bool.and_eq_true, bne_iff_ne] at hchk
        obtain ⟨⟨hr, _⟩, hn⟩ := hchk
        simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]
        let k := abs.getInterval (abs.regVals count)
        let val := evalAlu .shr w (s.regs.get src) (s.regs.get count)
        have ht : (aluRegIv w).contains val ∧
            (if w == .w32 then Tnum.u32Any else Tnum.unknown).contains val := scalarWrite_sound _ _ _
        have hiv : (if k.lo == k.hi then (abs.getInterval (abs.regVals src)).shrConstBits k.lo w
                    else aluRegIv w).contains val := by
          split
          · rename_i he
            have hc : k.contains (s.regs.get count) := by rw [hs.regVals]; exact hs.getInterval_sound _
            have heq := BitVec.le_antisymm hc.1 (show s.regs.get count ≤ k.lo by rw [eq_of_beq he]; exact hc.2)
            rw [heq]
            exact Interval.shrConstBits_sound _ _ (by rw [hs.regVals]; exact hs.getInterval_sound _)
          · exact ht.1
        exact finishNext hn (writeFresh_sound (dst := dst) (cap := (abs.regCaps src).derived (abs.regCaps count))
          (keepFlags := true) hwf hs hiv ht.2 derived_valid (fun _ => rfl))
    | shlx w dst src count =>
        rw [h_ins] at hchk
        simp only [Bool.and_eq_true, bne_iff_ne] at hchk
        obtain ⟨⟨hr, _⟩, hn⟩ := hchk
        simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]
        let k := abs.getInterval (abs.regVals count)
        let val := evalAlu .shl w (s.regs.get src) (s.regs.get count)
        have ht : (aluRegIv w).contains val ∧
            (if w == .w32 then Tnum.u32Any else Tnum.unknown).contains val := scalarWrite_sound _ _ _
        have hiv : (if k.lo == k.hi then (abs.getInterval (abs.regVals src)).shlConstBits k.lo w
                    else aluRegIv w).contains val := by
          split
          · rename_i he
            have hc : k.contains (s.regs.get count) := by rw [hs.regVals]; exact hs.getInterval_sound _
            have heq := BitVec.le_antisymm hc.1 (show s.regs.get count ≤ k.lo by rw [eq_of_beq he]; exact hc.2)
            rw [heq]
            exact Interval.shlConstBits_sound _ _ (by rw [hs.regVals]; exact hs.getInterval_sound _)
          · exact ht.1
        exact finishNext hn (writeFresh_sound (dst := dst) (cap := (abs.regCaps src).derived (abs.regCaps count))
          (keepFlags := true) hwf hs hiv ht.2 derived_valid (fun _ => rfl))
    | sarx w dst src count =>
        rw [h_ins] at hchk
        simp only [Bool.and_eq_true, bne_iff_ne] at hchk
        obtain ⟨⟨hr, _⟩, hn⟩ := hchk
        simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]
        let val := evalAlu .sar w (s.regs.get src) (s.regs.get count)
        have ht : (aluRegIv w).contains val ∧
            (if w == .w32 then Tnum.u32Any else Tnum.unknown).contains val := scalarWrite_sound _ _ _
        exact finishNext hn (writeFresh_sound (dst := dst) (cap := (abs.regCaps src).derived (abs.regCaps count))
          (keepFlags := true) hwf hs ht.1 ht.2 derived_valid (fun _ => rfl))
    | callSafe name io argChecks tailCall bound =>
        rw [h_ins] at hchk; dsimp only
        by_cases hargs : argChecks.all (checkCallArg cert.maxRid abs) = true
        · simp only [hargs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          have hargsOk : argChecks.all (CallArgCheck.holds s.mem cert.maxRid s.regs) = true :=
            List.all_eq_true.mpr fun chk hmem => checkCallArg_sound hs (List.all_eq_true.mp hargs chk hmem)
          rw [hargsOk]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases ok : RetBound.accepts s.regs (s.callOracle s.callCount .rax) bound with
          | false => simp
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hwf0 : ({ abs with maskPrefixes := [], flags := .none, rdxSignExt := none, liveRegs := callLive abs io argChecks, pending := callPending abs io argChecks } : AbsState).wf = true := by
              unfold AbsState.wf at hwf ⊢; simp only [Bool.and_eq_true] at hwf ⊢
              exact ⟨⟨⟨⟨⟨⟨hwf.1.1.1.1.1.1, hwf.1.1.1.1.1.2⟩, hwf.1.1.1.1.2⟩, hwf.1.1.1.2⟩, ⟨hwf.1.1.2.1, hwf.1.1.2.2.1, rfl⟩⟩, rfl⟩, hwf.2⟩
            have hs0 : Satisfies cert.maxRid cert.globals
                { s with pc := s.pc + 1, flags := {}, callCount := s.callCount + 1,
                         kregs := s.maskOracle s.callCount, ioCompleted := s.afterCall io argChecks,
                         vregs := (s.vecOracle s.vecCount).bank, vecCount := s.vecCount+1 }
                { abs with maskPrefixes := [], flags := .none, rdxSignExt := none, liveRegs := callLive abs io argChecks, pending := callPending abs io argChecks } env :=
              { hs with
                flags := trivial, rdxSignExt := trivial
                maskPrefixes := by simp
                pending := callPending_sound hs hargs
                liveRegs := hs.liveRegs }
            rcases callSafe_fold_sound (clobber := s.callOracle s.callCount) Reg.all _ _ env hwf0 hs0 with ⟨env', old, hs'⟩
            have hregs_eq :
                (⟨fun r => if r ∈ Reg.all ∧ r.isCallerSaved then s.callOracle s.callCount r else s.regs.get r⟩ : RegFile)
                = ⟨fun r => if r.isCallerSaved then s.callOracle s.callCount r else s.regs.get r⟩ := by
              congr 1; funext r; simp [Reg.mem_all r]
            rw [hregs_eq] at hs'
            exact finishNext hchk (returnPost_sound (bound := bound) hwf hs hs' old ok)
        · simp [hargs] at hchk
    | ioSubmit r =>
        rw [h_ins] at hchk
        have hcap := hs.regCaps r
        have hSubmitCase : ∀ (rid : RegionId),
            (∃ reg, s.mem.regions rid = some reg ∧ s.regs.get r = reg.base ∧ reg.writable = true) →
            (if !abs.liveRegs.contains rid then false
             else match cert.invs[s.pc + 1]? with
               | none => false
               | some tgt => decide (s.pc + 1 < prog.size) &&
                   subsumes { abs with liveRegs := abs.liveRegs.filter (· != rid), pending := rid :: abs.pending } tgt (cert.fallRens.getD s.pc [])) = true →
            match (match stepConcrete.mark (s.regs.get r) cert.maxRid s.mem with
              | none => StepResult.fault
              | some mem' => StepResult.next { s with pc := s.pc + 1, mem := mem' }) with
            | .fault => False | .halted => True | .trap => True
            | .next s' => s'.pc < prog.size ∧ ∃ abs' env', cert.invs[s'.pc]? = some abs' ∧ Satisfies cert.maxRid cert.globals s' abs' env' := by
          intro rid ⟨r2, hr2, hb, hw⟩ hsubChk
          by_cases hlive : abs.liveRegs.contains rid = true
          · simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsubChk
            have hliveMem : rid ∈ abs.liveRegs := by simpa [List.contains_eq_mem] using hlive
            have ⟨hlt, reg, hreg, halive, hnf, _⟩ := hs.liveRegs rid hliveMem
            rw [hreg] at hr2; cases hr2
            rw [hb, ioSubmit_mark_exact hs.memWf hlt hreg hw halive hnf cert.maxRid (Nat.le_refl _) hlt]
            let m' := { s.mem with regions := fun j => if j == rid then some { r2 with inFlight := true } else s.mem.regions j }
            have hs' : Satisfies cert.maxRid cert.globals { s with pc := s.pc + 1, mem := m' }
                { abs with liveRegs := abs.liveRegs.filter (· != rid), pending := rid :: abs.pending } env :=
              { memWf := setInFlight_preserves_memWF hs.memWf hreg
                regVals := hs.regVals
                regCaps := fun r0 => setInFlight_preserves_capValid hreg (hs.regCaps r0)
                intervals := hs.intervals
                tnums := hs.tnums
                diffs := hs.diffs
                sums := hs.sums
                scaledBy := hs.scaledBy, sext32 := hs.sext32, maskPrefixes := hs.maskPrefixes
                pending := fun id hid => by
                  by_cases same : id = rid
                  · subst id
                    exact ⟨hlt, { r2 with inFlight := true }, by simp [m'], Or.inl rfl⟩
                  · obtain ⟨lt, old, eq, pending⟩ := hs.pending id ((List.mem_cons.mp hid).resolve_left same)
                    exact ⟨lt, old, by simp [m', same, eq], pending⟩
                liveRegs := fun rid' hrid' => by
                  rw [List.mem_filter] at hrid'
                  have hne : rid' ≠ rid := by simpa using hrid'.2
                  have hne_b : (rid' == rid) = false := beq_false_of_ne hne
                  rcases hs.liveRegs rid' hrid'.1 with ⟨hlt', r0, hr0, ha0, hnf0, hnw0⟩
                  exact ⟨hlt', r0, by simp [m', hne_b, hr0], ha0, hnf0, hnw0⟩
                flags := hs.flags
                rdxSignExt := hs.rdxSignExt
                spDelta := hs.spDelta, initialized := hs.initialized
                slots := setInFlight_preserves_slots hreg hs.slots, saved := hs.saved }
            exact finishNext hsubChk hs'
          · have hlf : abs.liveRegs.contains rid = false := Bool.eq_false_iff.mpr hlive
            rw [hlf] at hsubChk; simp at hsubChk
        cases hrc : abs.regCaps r with
        | scalar | rawPtr | optPtr _ _ _ _ => simp [hrc] at hchk
        | ptrRegion rid _ wr _ =>
            cases wr
            · simp [hrc] at hchk
            simp only [hrc] at hchk
            rw [hrc] at hcap
            rcases hcap with ⟨_, r2, hr2, _, hb, _, _, hw, _⟩
            exact hSubmitCase rid ⟨r2, hr2, hb, hw rfl⟩ hchk
        | sliceRegion rid _ _ wr =>
            cases wr
            · simp [hrc] at hchk
            simp only [hrc] at hchk
            rw [hrc] at hcap
            rcases hcap with ⟨_, _, _, r2, hr2, _, hb, _, _, hw, _⟩
            exact hSubmitCase rid ⟨r2, hr2, hb, hw rfl⟩ hchk
    | ioReclaim r =>
        rw [h_ins] at hchk
        have hcap := hs.regCaps r
        have hReclaimCase : ∀ (rid : RegionId),
            (rid < cert.maxRid ∧ ∃ reg, s.mem.regions rid = some reg ∧ reg.alive = true ∧
              s.regs.get r = reg.base ∧ reg.base.toNat + reg.len < 2^64 ∧ reg.writable = true) →
            (if !abs.pending.contains rid then false else
              match cert.invs[s.pc + 1]? with
              | none => false
              | some tgt => decide (s.pc + 1 < prog.size) &&
                  subsumes { abs with liveRegs := rid :: abs.liveRegs, pending := abs.pending.filter (· != rid) }
                    tgt (cert.fallRens.getD s.pc [])) = true →
            match (match stepConcrete.unmark s (s.regs.get r) cert.maxRid s.mem with
              | none => StepResult.fault
              | some mem' => StepResult.next { s with pc := s.pc + 1, mem := mem', ioCompleted := fun a => a != s.regs.get r && s.ioCompleted a }) with
            | .fault => False | .halted => True | .trap => True
            | .next s' => s'.pc < prog.size ∧ ∃ abs' env', cert.invs[s'.pc]? = some abs' ∧ Satisfies cert.maxRid cert.globals s' abs' env' := by
          intro rid ⟨hlt, reg, hreg, halive, hbase, hnw, hw⟩ hrecChk
          by_cases hp : abs.pending.contains rid = true
          · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrecChk
            obtain ⟨_, _, eq, pending⟩ := hs.pending rid (List.contains_iff_mem.mp hp)
            rw [hreg] at eq; cases eq
            rw [hbase, ioReclaim_unmark_exact s hs.memWf hlt hreg hw halive pending cert.maxRid (Nat.le_refl _) hlt]
            let m' := { s.mem with regions := fun j => if j == rid then some { reg with inFlight := false } else s.mem.regions j }
            have hs' : Satisfies cert.maxRid cert.globals
                { s with pc := s.pc + 1, mem := m', ioCompleted := fun a => a != reg.base && s.ioCompleted a }
                { abs with liveRegs := rid :: abs.liveRegs, pending := abs.pending.filter (· != rid) } env := by
              refine { hs with
                memWf := setInFlight_preserves_memWF hs.memWf hreg
                regCaps := fun r0 => setInFlight_preserves_capValid hreg (hs.regCaps r0)
                slots := setInFlight_preserves_slots hreg hs.slots
                pending := ?_
                liveRegs := ?_ }
              · intro id hid
                by_cases same : id = rid
                · subst id
                  exact ⟨hlt, { reg with inFlight := false }, by simp [m'], halive, rfl, hnw⟩
                · obtain ⟨lt, old, ho, rest⟩ := hs.liveRegs id ((List.mem_cons.mp hid).resolve_left same)
                  exact ⟨lt, old, by simp [m', same, ho], rest⟩
              · intro id hid
                obtain ⟨mem, ne⟩ := List.mem_filter.mp hid
                have diff : id ≠ rid := by simpa using ne
                obtain ⟨lt, old, ho, status⟩ := hs.pending id mem
                have base := (hs.memWf.1 id rid old reg lt hlt diff ho hreg (.inr hw)).1
                exact ⟨lt, old, by simp [m', diff, ho], status.imp_right fun h => by simp [base, h]⟩
            exact finishNext hrecChk hs'
          · rw [Bool.eq_false_iff.mpr hp] at hrecChk; simp at hrecChk
        cases hrc : abs.regCaps r with
        | scalar | rawPtr | optPtr _ _ _ _ => simp [hrc] at hchk
        | ptrRegion rid _ wr _ =>
            cases wr
            · simp [hrc] at hchk
            simp only [hrc] at hchk
            rw [hrc] at hcap
            rcases hcap with ⟨h1, rg, h2, h3, h4, _, h5, hw, _⟩
            exact hReclaimCase rid ⟨h1, rg, h2, h3, h4, h5, hw rfl⟩ hchk
        | sliceRegion rid _ _ wr =>
            cases wr
            · simp [hrc] at hchk
            simp only [hrc] at hchk
            rw [hrc] at hcap
            rcases hcap with ⟨h1, _, _, rg, h2, h3, h4, _, h5, hw, _⟩
            exact hReclaimCase rid ⟨h1, rg, h2, h3, h4, h5, hw rfl⟩ hchk
    | trap => trivial
    | ret =>
        rw [h_ins] at hchk
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
        have hsp0 : abs.spDelta = 0 := hchk.1
        have hsave : (Reg.saved.all fun r => s.regs.get r == s.entry.get r) = true := by
          apply List.all_eq_true.mpr
          intro r hr
          rw [hs.regVals r, hchk.2 r hr, hs.saved r (Reg.mem_all r)]
          simp
        have hsp_s : s.mem.spDelta = 0 := hs.spDelta.trans hsp0
        simp [hsp_s, hsave]
    | unsafeOp =>
        rw [h_ins] at hchk; simp at hchk
  · simp [hwf] at hchk

/-- Multi-step operational execution up to `n` steps: proves execution NEVER faults AND
    stays within the 4096-byte (1 OS guard page) stack frame budget at every step! -/
def runsSafely (prog : Array Insn) (maxRid : Nat) : Nat → MachineState → Prop
  | 0, _ => True
  | n + 1, s =>
      (-4096 ≤ s.mem.spDelta ∧ s.mem.spDelta ≤ 0) ∧
      match stepConcrete prog s maxRid with
      | .fault => False
      | .halted => True
      | .trap => True
      | .next s' => runsSafely prog maxRid n s'

/-- Single-procedure soundness.
    If `certifyProgram prog cert = true`, then for EVERY valid entry state `s0` at `pc = 0`
    satisfying `cert.invs[0]` (for ANY register values, ANY memory contents, ANY callee oracle!)
    and for EVERY step bound `n : Nat`, stepping `prog` NEVER hits `StepResult.fault`
    AND stays strictly within `-4096 ≤ spDelta ≤ 0` (1 OS guard page) at every step! -/
theorem certifyProgram_sound (prog : Array Insn) (cert : Certificate)
    (hcert : certifyProgram prog cert = true)
    (s0 : MachineState) (hpc0 : s0.pc = 0)
    (env0 : ValId → BitVec 64)
    (hinit : ∃ abs0, cert.invs[0]? = some abs0 ∧ Satisfies cert.maxRid cert.globals s0 abs0 env0) :
    ∀ n : Nat, runsSafely prog cert.maxRid n s0 := by
  have hcert' := hcert
  unfold certifyProgram at hcert'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert'
  rcases hcert' with ⟨⟨hpos, _⟩, hall⟩
  rw [List.all_eq_true] at hall
  have hgo : ∀ n (s : MachineState), s.pc < prog.size →
      (∃ abs env, cert.invs[s.pc]? = some abs ∧ Satisfies cert.maxRid cert.globals s abs env) →
      runsSafely prog cert.maxRid n s := by
    intro n
    induction n with
    | zero => intro _ _ _; trivial
    | succ k ih =>
        intro s hpc ⟨abs, env, habs, hs⟩
        unfold runsSafely
        have hpc_chk := hall s.pc (List.mem_range.mpr hpc)
        have hins_eq : prog[s.pc]? = some prog[s.pc] := by simp [hpc]
        rw [hins_eq, habs] at hpc_chk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpc_chk
        have hsp_b : -4096 ≤ s.mem.spDelta ∧ s.mem.spDelta ≤ 0 := by
          rw [hs.spDelta]; exact hpc_chk.1
        refine ⟨hsp_b, ?_⟩
        have hstep := step_preserves_certified prog cert hcert s hpc env ⟨abs, habs, hs⟩
        cases hres : stepConcrete prog s cert.maxRid with
        | fault => rw [hres] at hstep; exact hstep
        | halted => trivial
        | trap => trivial
        | next s' =>
            rw [hres] at hstep
            exact ih s' hstep.1 hstep.2
  intro n
  apply hgo n s0 (by omega)
  rw [hpc0]
  rcases hinit with ⟨abs0, h0, hs0⟩
  exact ⟨abs0, env0, h0, hs0⟩

/-- Proves that `Satisfies` (the precondition of `certifyProgram_sound`)
    is concretely satisfiable for any well-formed unconstrained procedure entry state,
    under the size, capability and shape hypotheses below. -/
theorem initAbs_non_vacuous (maxRid : Nat) (globals : List GlobalSpec) (abs0 : AbsState)
    (fieldMap : RegionId → FieldSpans)
    (hfields : ∀ g ∈ globals, fieldMap g.rid = g.fields)
    (hmax : maxRid ≤ 64)
    (hglob : ∀ g ∈ globals, g.rid < maxRid ∧ g.size ≤ 0x80000 ∧ g.align ∣ 0x100000)
    (hinj : ∀ r1 r2 : Reg, abs0.regVals r1 = abs0.regVals r2 → r1 = r2)
    (hcaps : ∀ r : Reg, match abs0.regCaps r with
      | .scalar | .rawPtr | .optPtr _ _ _ _ => True
      | .ptrRegion rid minB _ fields => rid < maxRid ∧ minB ≤ 0x80000 ∧ fieldMap rid = fields
      | .sliceRegion rid lv es _ => rid < maxRid ∧ 1 ≤ es ∧ es < 2^64 ∧ fieldMap rid = [] ∧
          (∀ r', abs0.regVals r' = lv → abs0.regCaps r' = .scalar))
    (hslice_disj : ∀ r rid lv es wr, abs0.regCaps r = .sliceRegion rid lv es wr →
      (∀ g ∈ globals, g.rid ≠ rid) ∧ (∀ r' minB wr' fs, abs0.regCaps r' ≠ .ptrRegion rid minB wr' fs))
    (hlive : ∀ rid ∈ abs0.liveRegs, rid < maxRid) (hpending : abs0.pending = [])
    (hiv : abs0.intervals = [])
    (htn : abs0.tnums = [])
    (hdiff : abs0.diffs = [])
    (hsum : abs0.sums = [])
    (hscaled : abs0.scaledBy = [])
    (hmasks : abs0.maskPrefixes = [])
    (hsx : abs0.sext32 = [])
    (hfl : abs0.flags = .none)
    (hrdx : abs0.rdxSignExt = none)
    (hsp : abs0.spDelta = 0)
    (hinit : abs0.initBytes = 0)
    (hpush : abs0.slots = []) :
    ∃ (s0 : MachineState) (env0 : ValId → BitVec 64),
      s0.pc = 0 ∧ Satisfies maxRid globals s0 abs0 env0 := by
  let regionBase : Nat → BitVec 64 := fun k => BitVec.ofNat 64 ((k + 1) * 0x100000)
  have hbase_nat : ∀ k : Nat, k < maxRid → (regionBase k).toNat = (k + 1) * 0x100000 := by
    intro k hk
    change ((k + 1) * 0x100000) % 2^64 = (k + 1) * 0x100000
    exact Nat.mod_eq_of_lt (by omega)
  let isSliceRid : Nat → Bool := fun k =>
    Reg.all.any (fun r => match abs0.regCaps r with | .sliceRegion rid _ _ _ => rid == k | _ => false)
  let mkReg : Nat → Region := fun k =>
    { base := regionBase k, len := if isSliceRid k then 0 else 0x80000,
      fields := fieldMap k, writable := true, alive := true, inFlight := false, bytes := fun _ => 0 }
  have hmk_len_le : ∀ k : Nat, (mkReg k).len ≤ 0x80000 := by
    intro k; dsimp only [mkReg]; split <;> omega
  have hmk_nowrap : ∀ k : Nat, k < maxRid → (mkReg k).base.toNat + (mkReg k).len < 2^64 := by
    intro k hk
    have hbn := hbase_nat k hk
    have hll := hmk_len_le k
    dsimp only [mkReg] at hll ⊢
    rw [hbn]; omega
  let mem0 : Mem :=
    { regions := fun k => if k < maxRid then some (mkReg k) else none, spDelta := 0 }
  let env0 : ValId → BitVec 64 := fun v =>
    match Reg.all.find? (fun r => abs0.regVals r == v) with
    | some r =>
        match abs0.regCaps r with
        | .ptrRegion rid _ _ _ => regionBase rid
        | .sliceRegion rid _ _ _ => regionBase rid
        | .scalar | .rawPtr | .optPtr _ _ _ _ => 0#64
    | none => 0#64
  let s0 : MachineState :=
    { pc := 0, regs := ⟨fun r => env0 (abs0.regVals r)⟩, flags := {}, mem := mem0, entry := ⟨fun r => env0 r.toNat⟩ }
  have henv_reg : ∀ r : Reg,
      env0 (abs0.regVals r) =
        match abs0.regCaps r with
        | .ptrRegion rid _ _ _ => regionBase rid
        | .sliceRegion rid _ _ _ => regionBase rid
        | .scalar | .rawPtr | .optPtr _ _ _ _ => 0#64 := by
    intro r
    dsimp only [env0]
    cases hf : Reg.all.find? (fun r' => abs0.regVals r' == abs0.regVals r) with
    | none =>
        have hfalse := List.find?_eq_none.mp hf r (Reg.mem_all r)
        simp at hfalse
    | some r' =>
        have hsome := List.find?_some hf
        have heq : r' = r := hinj r' r (by simpa using hsome)
        subst heq; rfl
  have henv_scalar : ∀ v, (∀ r', abs0.regVals r' = v → abs0.regCaps r' = .scalar) → env0 v = 0#64 := by
    intro v hsc
    dsimp only [env0]
    cases hf : Reg.all.find? (fun r' => abs0.regVals r' == v) with
    | none => rfl
    | some r' =>
        have hsome := List.find?_some hf
        have hc := hsc r' (by simpa using hsome)
        simp only [hc]
  have hnot_slice_of_not : ∀ k : Nat,
      (∀ r rid lv es wr, abs0.regCaps r = .sliceRegion rid lv es wr → rid ≠ k) →
      isSliceRid k = false := by
    intro k hno
    dsimp only [isSliceRid]
    rw [List.any_eq_false]
    intro r _
    cases hc : abs0.regCaps r with
    | scalar | rawPtr => simp
    | optPtr _ _ _ _ | ptrRegion _ _ _ _ => simp
    | sliceRegion rid lv es wr =>
        have hne := hno r rid lv es wr hc
        simp [hne]
  refine ⟨s0, env0, rfl, {
    memWf := ⟨fun i j ri rj hi hj hne hmi hmj => by
      simp only [s0, mem0, hi, hj, ↓reduceIte, Option.some.injEq] at hmi hmj
      subst hmi; subst hmj
      have hbi := hbase_nat i hi
      have hbj := hbase_nat j hj
      intro _
      constructor
      · intro heq
        have hnat : (regionBase i).toNat = (regionBase j).toNat := congrArg BitVec.toNat heq
        omega
      · intro _ _
        have li := hmk_len_le i
        have lj := hmk_len_le j
        dsimp only [mkReg] at li lj ⊢
        omega
    , fun g hg => by
      rcases hglob g hg with ⟨hlt, hsz, halign⟩
      have hns : isSliceRid g.rid = false := hnot_slice_of_not g.rid (fun r rid lv es wr hc heq =>
        (hslice_disj r rid lv es wr hc).1 g hg heq.symm)
      refine ⟨hlt, mkReg g.rid, by simp [s0, mem0, hlt], rfl, ?_, hmk_nowrap g.rid hlt, fun _ => rfl, ?_, hfields g hg⟩
      · dsimp only [mkReg]; rw [hns]; simpa using hsz
      · dsimp only [mkReg]; rw [hbase_nat g.rid hlt]
        exact Nat.dvd_trans halign (Nat.dvd_mul_left _ _)⟩
    regVals := fun _ => rfl
    regCaps := fun r => by
      have hc := hcaps r
      have hev := henv_reg r
      change CapValid maxRid mem0 env0 (env0 (abs0.regVals r)) (abs0.regCaps r)
      rw [hev]
      cases hcr : abs0.regCaps r with
      | scalar | rawPtr => trivial
      | optPtr _ _ _ _ => exact fun hn => False.elim (hn rfl)
      | ptrRegion rid minB wr fields =>
          rw [hcr] at hc
          rcases hc with ⟨hlt, hmin, hf⟩
          have hns : isSliceRid rid = false := hnot_slice_of_not rid (fun r0 rid0 lv0 es0 wr0 hc0 heq => by
            subst heq; exact (hslice_disj r0 rid0 lv0 es0 wr0 hc0).2 r minB wr fields hcr)
          refine ⟨hlt, mkReg rid, by simp [mem0, hlt], rfl, rfl, ?_, hmk_nowrap rid hlt, fun _ => rfl, hf⟩
          dsimp only [mkReg]; rw [hns]; simpa using hmin
      | sliceRegion rid lv es wr =>
          rw [hcr] at hc
          rcases hc with ⟨hlt, hes1, heslt, hf, hsc⟩
          have hlv0 : env0 lv = 0#64 := henv_scalar lv hsc
          have his : isSliceRid rid = true := by
            dsimp only [isSliceRid]
            rw [List.any_eq_true]
            exact ⟨r, Reg.mem_all r, by simp [hcr]⟩
          refine ⟨hlt, hes1, heslt, mkReg rid, by simp [mem0, hlt], rfl, rfl, ?_, hmk_nowrap rid hlt, fun _ => rfl, hf⟩
          dsimp only [mkReg]; rw [his, hlv0]; simp
    intervals := by rw [hiv]; intro p hp; cases hp
    tnums := by rw [htn]; intro p hp; cases hp
    diffs := by rw [hdiff]; intro e he; cases he
    sums := by rw [hsum]; intro se hse; cases hse
    scaledBy := by simp [hscaled]
    maskPrefixes := by simp [hmasks]
    sext32 := by simp [hsx]
    pending := by simp [hpending]
    liveRegs := fun rid hrid => by
      have hlt := hlive rid hrid
      exact ⟨hlt, mkReg rid, by simp [s0, mem0, hlt], rfl, rfl, hmk_nowrap rid hlt⟩
    flags := by rw [hfl]; trivial
    rdxSignExt := by rw [hrdx]; trivial
    spDelta := by rw [hsp]
    initialized := by intro k lo hi; omega
    slots := by simp [SlotsValid, hpush]
    saved := fun _ _ => rfl }⟩

#print axioms certifyProgram_sound
#print axioms initAbs_non_vacuous

end MallowCert
