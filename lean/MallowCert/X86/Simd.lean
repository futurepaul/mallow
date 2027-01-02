import MallowCert.X86.Scalar
import MallowCert.X86.Mem

/-! Vector accesses, mask prefixes and active-lane preservation. -/
namespace MallowCert

/-- Register-only vector instructions preserve every scalar and memory
    invariant for arbitrary vector results, including implicit vector inputs. -/
theorem vecPure_sound {maxRid globals s a env} {prog : Array Insn}
    (hs : Satisfies maxRid globals s a env) (h : prog[s.pc]? = some .vecPure) :
    stepConcrete prog s maxRid = .next s.vecStep ∧
    Satisfies maxRid globals s.vecStep a env := by
  exact ⟨by simp [stepConcrete, h, Insn.stackSafe], { hs with }⟩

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

/-- At the base of a byte slice the 128-bit broadcast source needs
    sixteen proven bytes, even if the destination is a YMM register. -/
theorem broadcast128_bound {maxRid globals a rid len wr}
    (cap : AbsState.regCaps a .rdi = .sliceRegion rid len 1 wr)
    (ok : checkVecAccess maxRid globals a false false
      ⟨⟨some .rdi, none, 1, 0, none, .w64⟩, .w128⟩ = true) :
    16 ≤ (a.getInterval len).lo.toNat := by
  simp [checkVecAccess, VecMem.stack, VecWidth.bytes, checkAccessBytes, cap,
    Core.elements] at ok
  exact ok.2

def vecStorePost (a : AbsState) (m : VecMem) : AbsState :=
  if m.stack then { a with slots := a.slots.filter (fun q => m.disjoint a.spDelta q.off) }
  else a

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

def clearMask (a : AbsState) (k : MaskReg) : AbsState :=
  { a with maskPrefixes := a.maskPrefixes.filter (fun p => decide (p.k ≠ some k)) }

theorem clearMask_sound {maxRid globals s a env} (k : MaskReg) (v : BitVec 64) (vc : Nat)
    (hs : Satisfies maxRid globals s a env) :
    Satisfies maxRid globals
      { s with pc := s.pc + 1, kregs := fun i => if i == k.index then v else s.kregs i, vecCount := vc }
      (clearMask a k) env := by
  refine { hs with maskPrefixes := fun p hp => ?_ }
  obtain ⟨hm, hne⟩ := List.mem_filter.mp hp
  have pre := hs.maskPrefixes p hm
  unfold MaskPrefixFact.holds at pre ⊢
  cases he : p.k with
  | none => rw [he] at pre; exact pre
  | some l =>
    have ne : l.index ≠ k.index := by
      have : l ≠ k := by intro h; exact of_decide_eq_true hne (by rw [he, h])
      cases l <;> cases k <;> first | contradiction | decide
    rw [he] at pre
    simp only [Option.map, beq_false_of_ne ne, Bool.false_eq_true, ↓reduceIte]
    exact pre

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
         | .sliceRegion rid len es writable _ =>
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
    case sliceRegion rid len es writable _ =>
      rw [he] at cap
      obtain ⟨lt,_,eslt,r,hr,alive,base,hlen,nw,perm,fields,_⟩ := cap
      have hsp : r.len ≤ r.span := r.len_le_span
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

end MallowCert
