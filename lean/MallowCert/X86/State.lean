import MallowCert.Core.DiffGraph

/-! Abstract machine state, concrete invariants and assertion facts. -/
namespace MallowCert

/-! ## Auxiliary BitVec, LawfulBEq & Memory Lemmas -/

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
  unfold Tnum.contains at h
  unfold Tnum.wf
  rw [← h, BitVec.and_assoc]
  simp

theorem readBits_toNat (w : Width) (x : BitVec 64) :
    (readBits w x).toNat = x.toNat % 2^w.bits := by
  have mask : w.mask64.toNat = 2^w.bits - 1 := by cases w <;> rfl
  rw [readBits, BitVec.toNat_and, mask, Nat.and_two_pow_sub_one_eq_mod]

theorem readBits_le_mask (w : Width) (x : BitVec 64) : readBits w x ≤ w.mask64 := by
  rw [BitVec.le_def, readBits, BitVec.toNat_and]
  exact Nat.and_le_right

theorem readBits_eq_of_le_mask {w : Width} {x : BitVec 64} (hle : x ≤ w.mask64) :
    readBits w x = x := by
  apply BitVec.eq_of_toNat_eq
  rw [readBits_toNat]
  apply Nat.mod_eq_of_lt
  cases w <;> exact Nat.lt_succ_of_le (BitVec.le_def.mp hle)

theorem readBits_w64 (x : BitVec 64) : readBits .w64 x = x := by
  exact BitVec.and_allOnes

theorem writeBits_w64 (old v : BitVec 64) : writeBits .w64 old v = v := rfl

private theorem mask_contains (w : Width) {x : BitVec 64} (h : x ≤ w.mask64) :
    (Interval.mk 0 w.mask64).contains x ∧ (Tnum.mk 0 w.mask64).contains x := by
  refine ⟨⟨BitVec.le_def.mpr (Nat.zero_le _), h⟩, ?_⟩
  change x &&& ~~~w.mask64 = 0
  rw [← readBits_eq_of_le_mask h, readBits, BitVec.and_assoc]
  simp

theorem wide_write_le (w : Width) (old v : BitVec 64) (hw : w = .w32 ∨ w = .w64) :
    writeBits w old v ≤ v := by
  rcases hw with rfl | rfl
  · rw [BitVec.le_def, writeBits, BitVec.toNat_and]
    exact Nat.and_le_left
  · exact BitVec.le_refl _

theorem writeBits_w32_u32Any (old res : BitVec 64) :
    Interval.u32Any.contains (writeBits .w32 old res) ∧ Tnum.u32Any.contains (writeBits .w32 old res) := by
  exact mask_contains .w32 (readBits_le_mask .w32 res)

theorem writeBits_contains (w : Width) (old res : BitVec 64) :
    (if w == .w32 then Interval.u32Any else Interval.full).contains (writeBits w old res) ∧
    (if w == .w32 then Tnum.u32Any else Tnum.unknown).contains (writeBits w old res) := by
  by_cases hw : w = .w32
  · subst w; exact writeBits_w32_u32Any old res
  · simp only [beq_false_of_ne hw, Bool.false_eq_true, ↓reduceIte]
    exact ⟨Interval.full_contains _, Tnum.unknown_contains _⟩

theorem le_u8_contains (dstW : Width) (old v0 : BitVec 64)
    (hw : dstW = .w32 ∨ dstW = .w64) (hle : v0 ≤ 0xFF#64) :
    Interval.u8Any.contains (writeBits dstW old v0) ∧ Tnum.u8Any.contains (writeBits dstW old v0) :=
  mask_contains .w8 (BitVec.le_trans (wide_write_le dstW old v0 hw) hle)

theorem le_u16_contains (dstW : Width) (old v0 : BitVec 64)
    (hw : dstW = .w32 ∨ dstW = .w64) (hle : v0 ≤ 0xFFFF#64) :
    Interval.u16Any.contains (writeBits dstW old v0) ∧ Tnum.u16Any.contains (writeBits dstW old v0) :=
  mask_contains .w16 (BitVec.le_trans (wide_write_le dstW old v0 hw) hle)

theorem le_u32_contains (old v0 : BitVec 64) (hle : v0 ≤ 0xFFFFFFFF#64) :
    Interval.u32Any.contains (writeBits .w64 old v0) ∧ Tnum.u32Any.contains (writeBits .w64 old v0) :=
  mask_contains .w32 hle

theorem readBits_writeBits_u8 (dstW : Width) (old v : BitVec 64)
    (hw : dstW = .w32 ∨ dstW = .w64) :
    Interval.u8Any.contains (writeBits dstW old (readBits .w8 v)) ∧
    Tnum.u8Any.contains (writeBits dstW old (readBits .w8 v)) := by
  exact le_u8_contains dstW old _ hw (readBits_le_mask .w8 v)

theorem readBits_writeBits_u16 (dstW : Width) (old v : BitVec 64)
    (hw : dstW = .w32 ∨ dstW = .w64) :
    Interval.u16Any.contains (writeBits dstW old (readBits .w16 v)) ∧
    Tnum.u16Any.contains (writeBits dstW old (readBits .w16 v)) := by
  exact le_u16_contains dstW old _ hw (readBits_le_mask .w16 v)

theorem readBits_writeBits_u32 (dstW : Width) (old v : BitVec 64)
    (hw : dstW = .w32 ∨ dstW = .w64) :
    Interval.u32Any.contains (writeBits dstW old (readBits .w32 v)) ∧
    Tnum.u32Any.contains (writeBits dstW old (readBits .w32 v)) := by
  rcases hw with rfl | rfl
  · exact writeBits_w32_u32Any _ _
  · exact le_u32_contains old _ (readBits_le_mask .w32 v)

theorem evalAlu_xor_self_zero (w : Width) (x : BitVec 64) :
    (w = .w32 ∨ w = .w64) → evalAlu .xor w x x = 0#64 := by
  intro hw
  rcases hw with rfl | rfl <;> simp [evalAlu, writeBits]

theorem evalAlu_sub_self_zero (w : Width) (x : BitVec 64) :
    (w = .w32 ∨ w = .w64) → evalAlu .sub w x x = 0#64 := by
  intro hw
  rcases hw with rfl | rfl <;> simp [evalAlu, writeBits]

theorem rawWriteOK_mono {fields lo stop lo' stop'}
    (h : rawWriteOK fields lo stop = true) (hl : lo ≤ lo') (hu : stop' ≤ stop) :
    rawWriteOK fields lo' stop' = true := by
  simp only [rawWriteOK, List.all_eq_true, decide_eq_true_eq] at h ⊢
  intro f hf
  have := h f hf
  omega

/-- Soundness of fixed-size region access (`ptrRegion`, global, or guarded span) with optional scaled index. -/
theorem ptrAccess_sound (m : Mem) (rid : RegionId) (r : Region)
    (hreg : m.regions rid = some r) (halive : r.alive = true) (hnf : r.inFlight = false)
    (hwr : isWrite = false ∨ r.writable = true)
    (hnowrap : r.base.toNat + r.span < 2^64)
    (disp accessBytes : Nat) (idx : BitVec 64) (scale : Nat)
    (hfit : idx.toNat * scale + disp + accessBytes ≤ r.span)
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
    (hnowrap : r.base.toNat + r.span < 2^64)
    (disp accessBytes : Nat) (hfit : disp + accessBytes ≤ r.len)
    (hfields : isWrite = false ∨ rawWriteOK r.fields disp (disp + accessBytes) = true) :
    let addr := r.base + 0#64 + BitVec.ofInt 64 (Int.ofNat disp)
    m.canAccess rid addr accessBytes isWrite = true := by
  have h := ptrAccess_sound m rid r hreg halive hnf hwr hnowrap disp accessBytes 0#64 1
    (by have := r.len_le_span; simpa using Nat.le_trans hfit this) (by decide) (by simpa using hfields)
  simpa using h

/-- Soundness of base-only slice access (`index = none`, e.g. `rx[4]`). -/
theorem sliceAccessNoIdx_sound (m : Mem) (rid : RegionId) (r : Region)
    (hreg : m.regions rid = some r) (halive : r.alive = true) (hnf : r.inFlight = false)
    (hwr : isWrite = false ∨ r.writable = true)
    (hnowrap : r.base.toNat + r.span < 2^64)
    (hfields : r.fields = []) (elemSize sliceLen disp accessBytes : Nat)
    (hes : elemSize ≥ 1) (hes_lt : elemSize < 2^64) (hlen : r.len = sliceLen * elemSize)
    (hslack : (disp + accessBytes + elemSize - 1) / elemSize ≤ sliceLen) :
    let addr := r.base + 0#64 + BitVec.ofInt 64 (Int.ofNat disp)
    m.canAccess rid addr accessBytes isWrite = true := by
  have h := sliceAccess_sound m rid r hreg halive hnf hwr hfields hnowrap elemSize sliceLen disp accessBytes 0#64
    hes hes_lt hlen (by simpa using hslack)
  simpa using h

/-- Soundness of base-only `guarded_u32` slice access (`index = none`). -/
theorem guardedSliceAccessNoIdx_sound (m : Mem) (rid : RegionId) (r : Region)
    (hreg : m.regions rid = some r) (halive : r.alive = true) (hnf : r.inFlight = false)
    (hwr : isWrite = false ∨ r.writable = true)
    (hnowrap : r.base.toNat + r.span < 2^64)
    (hfields : r.fields = []) (elemSize disp accessBytes : Nat)
    (hes : elemSize ≥ 1) (hes_lt : elemSize < 2^64)
    (hguard : 2^32 * elemSize ≤ r.guardLen)
    (hslack : (disp + accessBytes + elemSize - 1) / elemSize ≤ 2^32) :
    let addr := r.base + 0#64 + BitVec.ofInt 64 (Int.ofNat disp)
    m.canAccess rid addr accessBytes isWrite = true := by
  have h := guardedSliceAccess_sound m rid r hreg halive hnf hwr hfields hnowrap elemSize disp accessBytes 0#64
    hes hes_lt hguard (by simpa using hslack)
  simpa using h

/-! ## Abstract State & Certificate Schema -/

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

/-- First fact wins, both for individual reads and indexed joins. -/
@[inline] def factValue (found : Option (ValId × α)) (fallback : α) : α :=
  match found with
  | some p => p.2
  | none => fallback

def AbsState.getInterval (abs : AbsState) (v : ValId) : Interval :=
  factValue (abs.intervals.find? (fun p => p.1 == v)) ⟨0#64, BitVec.allOnes 64⟩

def AbsState.getTnum (abs : AbsState) (v : ValId) : Tnum :=
  factValue (abs.tnums.find? (fun p => p.1 == v)) Tnum.unknown

/-- Freshness check: every `ValId` referenced in `abs` is strictly `< abs.nextVal`. -/
def RegCap.valsLt (cap : RegCap) (n : ValId) : Bool :=
  match cap with
  | .scalar | .rawPtr | .optPtr _ _ _ _ | .ptrRegion _ _ _ _ => true
  | .sliceRegion _ lv _ _ _ => decide (lv < n)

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

/-! ## Concrete Semantics of Invariants (`Satisfies`) -/

/-- Memory structural well-formedness (physical separation including in-flight regions; preserved by every safe step). -/
def MemWF (maxRid : Nat) (globals : List GlobalSpec) (m : Mem) : Prop :=
  (∀ i j ri rj, i < maxRid → j < maxRid → i ≠ j →
    m.regions i = some ri → m.regions j = some rj → ri.separated rj) ∧
  (∀ g ∈ globals, g.rid < maxRid ∧ ∃ r, m.regions g.rid = some r ∧
    r.alive = true ∧ g.size ≤ r.len ∧ r.base.toNat + r.span < 2^64 ∧
    (g.writable = true → r.writable = true) ∧ g.align ∣ r.base.toNat ∧ r.fields = g.fields)

/-- Concrete meaning of a `RegCap` for a concrete 64-bit value `val`. -/
def CapValid (maxRid : Nat) (m : Mem) (env : ValId → BitVec 64) (val : BitVec 64) (cap : RegCap) : Prop :=
  match cap with
  | .scalar | .rawPtr => True
  | .optPtr rid minBytes wr fields => val ≠ 0#64 →
      rid < maxRid ∧ ∃ r, m.regions rid = some r ∧ r.alive = true ∧
      val = r.base ∧ minBytes ≤ r.len ∧ r.base.toNat + r.span < 2^64 ∧
      (wr = true → r.writable = true) ∧ r.fields = fields
  | .ptrRegion rid minBytes wr fields =>
      rid < maxRid ∧ ∃ r, m.regions rid = some r ∧ r.alive = true ∧
      val = r.base ∧ minBytes ≤ r.len ∧ r.base.toNat + r.span < 2^64 ∧
      (wr = true → r.writable = true) ∧ r.fields = fields
  | .sliceRegion rid lenVal elemSize wr guarded =>
      rid < maxRid ∧ elemSize ≥ 1 ∧ elemSize < 2^64 ∧
      ∃ r, m.regions rid = some r ∧ r.alive = true ∧
      val = r.base ∧ r.len = (env lenVal).toNat * elemSize ∧ r.base.toNat + r.span < 2^64 ∧
      (wr = true → r.writable = true) ∧ r.fields = [] ∧
      (guarded = true → elemSize ∈ ([1, 2, 4, 8] : List Nat) ∧ 2^32 * elemSize ≤ r.guardLen)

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
                      r.base.toNat + r.span < 2^64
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
  have graph : Core.DiffGraph.Holds { ranges := abs.intervals } env :=
    ⟨by simp, by simp, hs.intervals⟩
  have h := Core.DiffGraph.contains_nat.mpr (graph.bounds v)
  simp only [AbsState.getInterval, Core.DiffGraph.interval] at h ⊢
  cases hf : abs.intervals.find? (fun p => p.1 == v) <;> rw [hf] at h <;> exact h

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

end MallowCert
