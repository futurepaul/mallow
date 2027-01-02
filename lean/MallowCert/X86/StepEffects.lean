import MallowCert.X86.Check

/-! Preservation for SIMD, masks, calls, I/O and termination. -/
namespace MallowCert

set_option maxHeartbeats 1500000 in
theorem stepEffects_sound (ins : Insn) (family : ins.stepFamily = .effects) : StepRule ins := by
  intro prog cert s abs env hins ha hs hwf widths safe hchk
  simp only [stepConcrete, hins, safe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [checkInsn, ha, hwf, widths, safe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  cases h_ins : ins with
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
  | kmovToGpr w dst k =>
      rw [h_ins] at hchk
      simp only [Bool.and_eq_true, bne_iff_ne] at hchk
      obtain ⟨hr, hn⟩ := hchk
      simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]
      have hw : (if w == .w64 then Width.w64 else .w32) = .w32 ∨
          (if w == .w64 then Width.w64 else .w32) = .w64 := by cases w <;> simp
      have ht := vecResult_sound (if w == .w64 then .w64 else .w32) w.width (s.regs.get dst) (s.kregs k.index) hw
      exact finishNext hn (writeFresh_sound (dst := dst) (cap := .scalar)
        (keepFlags := true) hwf hs ht.1 ht.2 trivial (fun _ => rfl))
  | maskAlu op w dst lhs rhs =>
      rw [h_ins] at hchk
      exact finishNext hchk (clearMask_sound dst (evalMaskAlu op w (s.kregs lhs.index) (s.kregs rhs.index)) s.vecCount hs)
  | vecToMask dst =>
      rw [h_ins] at hchk
      exact finishNext hchk (clearMask_sound dst ((s.vecOracle s.vecCount).data.truncate 64) (s.vecCount + 1) hs)
  | maskedMove wr lane reg k z m =>
      rw [h_ins] at hchk
      obtain ⟨hc,hn⟩ := Bool.and_eq_true_iff.mp hchk
      obtain ⟨t,eq,ht⟩ := maskedLanes_sound reg z hc _ (Nat.le_refl _) hs
      simp only [eq]
      exact finishNext (s' := { t with pc := s.pc+1 }) (env' := env) (post := abs) hn { ht with }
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
      | sliceRegion rid _ _ wr _ =>
          cases wr
          · simp [hrc] at hchk
          simp only [hrc] at hchk
          rw [hrc] at hcap
          rcases hcap with ⟨_, _, _, r2, hr2, _, hb, _, _, hw, _, _⟩
          exact hSubmitCase rid ⟨r2, hr2, hb, hw rfl⟩ hchk
  | ioReclaim r =>
      rw [h_ins] at hchk
      have hcap := hs.regCaps r
      have hReclaimCase : ∀ (rid : RegionId),
          (rid < cert.maxRid ∧ ∃ reg, s.mem.regions rid = some reg ∧ reg.alive = true ∧
            s.regs.get r = reg.base ∧ reg.base.toNat + reg.span < 2^64 ∧ reg.writable = true) →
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
      | sliceRegion rid _ _ wr _ =>
          cases wr
          · simp [hrc] at hchk
          simp only [hrc] at hchk
          rw [hrc] at hcap
          rcases hcap with ⟨h1, _, _, rg, h2, h3, h4, _, h5, hw, _, _⟩
          exact hReclaimCase rid ⟨h1, rg, h2, h3, h4, h5, hw rfl⟩ hchk
  | trap => trivial
  | tailCallTable idx scratch base defName targets io argChecks =>
      rw [h_ins] at hchk
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq,
        Bool.not_eq_true', List.all_eq_true] at hchk
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩, hne⟩, hle⟩, _⟩, hsp0⟩, hsaved⟩, hargs⟩ := hchk
      have hsp_s : s.mem.spDelta = 0 := hs.spDelta.trans hsp0
      have hsave : (Reg.saved.all fun r => s.regs.get r == s.entry.get r) = true := by
        apply List.all_eq_true.mpr
        intro r hr
        rw [hs.regVals r, hsaved r hr, hs.saved r (Reg.mem_all r)]
        simp
      have hargOk : (argChecks.all (CallArgCheck.holds s.mem cert.maxRid s.regs)) = true :=
        List.all_eq_true.mpr (fun a ha => checkCallArg_sound hs (hargs a ha))
      simp [h1, h2, h3, h4, h5, h6, hne, show ¬(targets.size > 4096) by omega, hsp_s, hsave, hargOk]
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
  | _ => simp [h_ins, Insn.stepFamily] at family

/-- Recover the actual SysV dispatch word and the relation between two
    actual length words. The latter may name initialized outgoing slots. -/
theorem dispatch_width {n g s a env} (hs : Satisfies n g s a env)
    (hw : 0 < (a.getInterval (a.regVals .rdi)).lo.toNat) :
    0 < (s.regs.get .rdi).toNat := by
  rw [hs.regVals]
  exact Nat.lt_of_lt_of_le hw (BitVec.le_def.mp (hs.getInterval_sound _).1)

theorem dispatch_lengths {n g s a env x y} (hs : Satisfies n g s a env)
    (h : checkSlack a x y 0 || proveDiffLe x y 0 a.diffs) :
    (env x).toNat ≤ (env y).toNat := by
  rcases Bool.or_eq_true_iff.mp h with slack | diff
  · exact checkSlack_sound hs slack
  · exact proveDiffLe_sound env _ _ _ _ hs.diffs diff

/-- The successor in the decoded instruction array. Call returns are the
    following PC, including the synthetic RET after a tail call. -/
def Insn.successor (i : Insn) (s : MachineState) : Nat :=
  match i with
  | .jmp j => j
  | .jcc c j => if evalCond c s.flags then j else s.pc + 1
  | .jmpTable idx _ _ d ts =>
      let k := (s.regs.get idx).toNat
      if h : k < ts.size then ts[k] else d
  | _ => s.pc + 1

def StepShape (i : Insn) (s : MachineState) : StepResult → Prop
  | .next t => t.pc = i.successor s
  | .halted => i = .ret ∨ ∃ idx sc ba d ts io args, i = .tailCallTable idx sc ba d ts io args
  | .trap => i = .trap ∨ ∃ name io args tail bound, i = .callSafe name io args tail bound
  | .fault => True

set_option maxHeartbeats 1200000 in
theorem step_shape {p : Array Insn} {s : MachineState} {i} (hi : p[s.pc]? = some i) (k) :
    StepShape i s (stepConcrete p s k) := by
  by_cases ok : i.stackSafe = true
  · simp only [stepConcrete,hi,ok,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    cases i <;> dsimp only <;>
      repeat' first
        | exact True.intro
        | exact rfl
        | exact Or.inl rfl
        | exact Or.inr ⟨_,_,_,_,_,rfl⟩
        | exact Or.inr ⟨_,_,_,_,_,_,_,rfl⟩
        | solve | simp [StepShape, Insn.successor, *]
        | split
  · simp [stepConcrete,hi,ok,StepShape]

end MallowCert
