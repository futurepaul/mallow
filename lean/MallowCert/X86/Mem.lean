import MallowCert.X86.Scalar

/-! Stack arrays, memory updates, I/O ownership and call clobbers. -/
namespace MallowCert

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
  | sliceRegion k lv es wr gd =>
      rcases hc with ⟨hlt, hes1, heslt, rk, hrk, ha, hb, hl, hnw, hw, hf, hgd⟩
      refine ⟨hlt, hes1, heslt, ?_⟩
      by_cases hk : k = rid
      · subst hk; rw [hrk] at hreg; cases hreg
        exact ⟨storeBytesToRegion r off n v, by simp, ha, hb, hl, hnw, hw, hf, hgd⟩
      · have hne : (k == rid) = false := beq_false_of_ne hk
        exact ⟨rk, by simp [hne, hrk], ha, hb, hl, hnw, hw, hf, hgd⟩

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
      ∀ k, k < other.span →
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
  | sliceRegion k lv es wr gd =>
      rcases hc with ⟨hlt, hes1, heslt, rk, hrk, ha, hb, hl, hnw, hw, hf, hgd⟩
      refine ⟨hlt, hes1, heslt, ?_⟩
      by_cases hk : k = rid
      · subst hk; rw [hrk] at hreg; cases hreg
        exact ⟨{ r with inFlight := fl }, by simp, ha, hb, hl, hnw, hw, hf, hgd⟩
      · have hne : (k == rid) = false := beq_false_of_ne hk
        exact ⟨rk, by simp [hne, hrk], ha, hb, hl, hnw, hw, hf, hgd⟩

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

theorem callPending_sound {maxRid globals s abs env io args}
    (hs : Satisfies maxRid globals s abs env) (_ok : args.all (checkCallArg maxRid abs) = true) :
    ∀ id ∈ callPending abs io args, id < maxRid ∧ ∃ r, s.mem.regions id = some r ∧
      (r.inFlight = true ∨ s.afterCall io args r.base = true) := by
  intro id hid
  obtain ⟨lt, r, eq, flight⟩ := hs.pending id hid
  exact ⟨lt, r, eq, flight.imp_right fun h => by simp [MachineState.afterCall, h]⟩

/-- Helper for `callSafe` fold clobbering caller-saved registers. -/
theorem callSafe_fold_sound {maxRid globals} (bound : RetBound) {clobber : Reg → BitVec 64} :
    ∀ (rs : List Reg) (s : MachineState) (abs : AbsState) (env : ValId → BitVec 64),
      abs.wf = true →
      Satisfies maxRid globals s abs env →
      ∃ env', (∀ v, v < abs.nextVal → env' v = env v) ∧
        Satisfies maxRid globals
          { s with regs := ⟨fun r => if r ∈ rs ∧ bound.clobbers r then clobber r else s.regs.get r⟩ }
          (rs.foldl (fun st r => if bound.clobbers r then st.writeFresh r Interval.full Tnum.unknown .scalar false else st) abs)
          env' := by
  intro rs
  induction rs with
  | nil =>
      intro s abs env _ hs
      exact ⟨env, fun _ _ => rfl, by simpa using hs⟩
  | cons r rest ih =>
      intro s abs env hwf hs
      simp only [List.foldl_cons]
      by_cases hcs : bound.clobbers r = true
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
            (⟨fun r' => if r' ∈ rest ∧ bound.clobbers r' then clobber r' else s1.regs.get r'⟩ : RegFile)
            = ⟨fun r' => if r' ∈ r :: rest ∧ bound.clobbers r' then clobber r' else s.regs.get r'⟩ := by
          congr 1; funext r'
          dsimp only [s1, RegFile.set]
          by_cases h1 : r' ∈ rest ∧ bound.clobbers r'
          · have h2 : r' ∈ r :: rest ∧ bound.clobbers r' := ⟨List.mem_cons_of_mem r h1.1, h1.2⟩
            simp [h1, h2]
          · by_cases heq : r' = r
            · subst heq; simp [hcs]
            · have h2 : ¬(r' ∈ r :: rest ∧ bound.clobbers r') := by
                intro ⟨hm, hc⟩; rcases List.mem_cons.mp hm with rfl | hrest
                · exact heq rfl
                · exact h1 ⟨hrest, hc⟩
              simp [h1, heq]
        rwa [hregs_eq] at hs'
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte]
        rcases ih s abs env hwf hs with ⟨env', old, hs'⟩
        refine ⟨env', old, ?_⟩
        have hregs_eq :
            (⟨fun r' => if r' ∈ rest ∧ bound.clobbers r' then clobber r' else s.regs.get r'⟩ : RegFile)
            = ⟨fun r' => if r' ∈ r :: rest ∧ bound.clobbers r' then clobber r' else s.regs.get r'⟩ := by
          congr 1; funext r'
          by_cases h1 : r' ∈ rest ∧ bound.clobbers r'
          · have h2 : r' ∈ r :: rest ∧ bound.clobbers r' := ⟨List.mem_cons_of_mem r h1.1, h1.2⟩
            simp [h1, h2]
          · have h2 : ¬(r' ∈ r :: rest ∧ bound.clobbers r') := by
              intro ⟨hm, hc⟩; rcases List.mem_cons.mp hm with rfl | hrest
              · exact hcs hc
              · exact h1 ⟨hrest, hc⟩
            simp only [h1, h2, ↓reduceIte]
        rwa [hregs_eq] at hs'

end MallowCert
