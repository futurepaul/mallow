import MallowCert.X86.Check

/-! Preservation for arithmetic, comparisons, division, shifts and branches. -/
namespace MallowCert

set_option maxHeartbeats 1500000 in
theorem stepScalar_sound (ins : Insn) (family : ins.stepFamily = .scalar) : StepRule ins := by
  intro prog cert s abs env hins ha hs hwf widths safe hchk
  simp only [stepConcrete, hins, safe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [checkInsn, ha, hwf, widths, safe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  cases h_ins : ins with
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
          exact (writeBits_contains w _ _).1
        have htn : (if w == .w32 then Tnum.u32Any else Tnum.unknown).contains v := by
          exact (writeBits_contains w _ _).2
        have hstep := writeFresh_sound (dst := dst) (newVal := v) (cap := (abs.regCaps dst).derived (abs.regCaps src))
          (keepFlags := false) (newFlags := productFlags true w (s.regs.get dst) (s.regs.get src)) hwf hs hiv htn derived_valid (by intro h; cases h)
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
          exact (writeBits_contains w _ _).2
        have hstep := writeFresh_sound (dst := dst) (newVal := v) (cap := (abs.regCaps src).derived)
          (keepFlags := false) (newFlags := productFlags true w (s.regs.get src) (BitVec.ofInt 64 imm)) hwf hs hiv htn derived_valid (by intro h; cases h)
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
  | setcc d c =>
      simp only [h_ins, Bool.and_eq_true, bne_iff_ne] at hchk
      simp only [beq_false_of_ne hchk.1, Bool.false_eq_true, ↓reduceIte]
      refine finishNext hchk.2 (writeFresh_sound (keepFlags := true) (cap := .scalar)
        hwf hs ?_ (Tnum.unknown_contains _) trivial (fun _ => rfl))
      split <;> unfold Interval.contains <;> decide
  | adcReg sub w d r =>
      simp only [h_ins, Bool.and_eq_true, bne_iff_ne] at hchk
      simp only [beq_false_of_ne hchk.1, Bool.false_eq_true, ↓reduceIte]
      exact finishNext hchk.2 (writeFresh_sound (dst := d) (cap := (abs.regCaps d).derived (abs.regCaps r))
        (keepFlags := false) hwf hs (Interval.full_contains _) (Tnum.unknown_contains _) derived_valid (by simp))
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
        (writeBits w (rf.get .rdx) hi) (productFlags false w (s.regs.get .rax) (s.regs.get src)) hwf hs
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
          have hiv : Interval.u32Any.contains sign := by
            dsimp only [sign]; split <;> unfold Interval.u32Any Interval.contains <;> decide
          have htn : Tnum.u32Any.contains sign := by
            dsimp only [sign]; split <;> unfold Tnum.u32Any Tnum.contains <;> decide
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
              · intro hz
                have h1 := BitVec.le_trans hlo hivDiv.1
                rw [hz] at h1
                exact absurd h1 (by decide)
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
              · intro hz
                have h1 := BitVec.le_trans hlo hivDiv.1
                rw [hz] at h1
                exact absurd h1 (by decide)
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
  | jmpTable idx scratch base defaultPc targets =>
      rw [h_ins] at hchk
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, List.all_eq_true] at hchk
      obtain ⟨⟨_, hdef⟩, htgts⟩ := hchk
      by_cases hk : (s.regs.get idx).toNat < targets.size
      · simp only [hk, ↓reduceDIte]
        have hmem : targets[(s.regs.get idx).toNat] ∈ targets.toList :=
          Array.mem_toList_iff.mpr (Array.getElem_mem hk)
        have htgt := htgts _ hmem
        obtain ⟨env', hs'⟩ := writeScalars_sound scratch base targets[(s.regs.get idx).toNat]
          (BitVec.ofNat 64 (s.regs.get idx).toNat) (BitVec.ofNat 64 targets[(s.regs.get idx).toNat])
          (cmpFlags .w64 (s.regs.get idx) (BitVec.ofNat 64 targets.size)) hwf hs
        cases ht : cert.invs[targets[(s.regs.get idx).toNat]]? with
        | none => simp [ht] at htgt
        | some tgt =>
          simp only [ht, Bool.and_eq_true, decide_eq_true_eq] at htgt
          obtain ⟨env'', sat⟩ := subsumes_sound htgt.2 hs'
          exact ⟨htgt.1, tgt, env'', rfl, sat⟩
      · simp only [hk, ↓reduceDIte]
        obtain ⟨env', hs'⟩ := writeScalars_sound scratch base defaultPc
          (s.regs.get scratch) (s.regs.get base)
          (cmpFlags .w64 (s.regs.get idx) (BitVec.ofNat 64 targets.size)) hwf hs
        have hreg : (s.regs.set scratch (s.regs.get scratch)).set base (s.regs.get base) = s.regs := by
          cases s.regs with
          | mk g =>
            unfold RegFile.set
            congr 1; funext r
            by_cases h1 : r = base <;> by_cases h2 : r = scratch <;> simp_all
        rw [hreg] at hs'
        cases ht : cert.invs[defaultPc]? with
        | none => simp [ht] at hdef
        | some tgt =>
          simp only [ht, Bool.and_eq_true, decide_eq_true_eq] at hdef
          obtain ⟨env'', sat⟩ := subsumes_sound hdef.2 hs'
          exact ⟨hdef.1, tgt, env'', rfl, sat⟩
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
  | _ => simp [h_ins, Insn.stepFamily] at family

end MallowCert
