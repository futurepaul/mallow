import MallowCert.X86.Check

/-! Preservation for data movement, addressing, loads, stores and the stack. -/
namespace MallowCert

set_option maxHeartbeats 1500000 in
theorem stepData_sound (ins : Insn) (family : ins.stepFamily = .data) : StepRule ins := by
  intro prog cert s abs env hins ha hs hwf widths safe hchk
  simp only [stepConcrete, hins, safe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [checkInsn, ha, hwf, widths, safe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  cases h_ins : ins with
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
  | _ => simp [h_ins, Insn.stepFamily] at family

end MallowCert
