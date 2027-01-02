import MallowCert.X86.State

/-! Fresh values, register writes and branch refinement. -/
namespace MallowCert

/-! ## Abstract Post-State Transfer & Branch Refinement -/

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
      | sliceRegion _ lv _ _ _ =>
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
    | sliceRegion _ lv _ _ _ =>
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
  | sliceRegion rid lv es wr gd =>
      simp only [RegCap.valsLt, decide_eq_true_eq] at hlt
      rcases hc with ⟨h1, h2, h3, r, h4, h5, h6, h7, h8, h9, h10, h11⟩
      refine ⟨h1, h2, h3, r, h4, h5, h6, ?_, h8, h9, h10, h11⟩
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
  | .overflow => .noOverflow | .noOverflow => .overflow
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
  rw [← h]
  exact readBits_le_mask w v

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
  have hz : readBits w (a - b) = 0#64 := eq_of_beq h
  have diff := congrArg BitVec.toNat hz
  rw [readBits_toNat, BitVec.toNat_sub] at diff
  have la := fits_mask ha
  have lb := fits_mask hb
  apply BitVec.eq_of_toNat_eq
  cases w <;> simp [Width.mask64, Width.bits, BitVec.le_def] at la lb diff <;> omega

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
  simpa using h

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
        have mask : readBits w (readBits w raw) = readBits w raw :=
          readBits_eq_of_le_mask (readBits_le_mask w raw)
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
                have lt : env lhs < imm := BitVec.lt_def.mpr
                  (Nat.lt_of_le_of_ne (BitVec.le_def.mp bound) (fun eq => hne (BitVec.eq_of_toNat_eq eq)))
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

end MallowCert
