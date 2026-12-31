import MallowCert.X86.StepData
import MallowCert.X86.StepScalar
import MallowCert.X86.StepEffects

/-! Single-step and whole-program soundness, and realizability of initial invariants. -/
namespace MallowCert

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
  have checked := hchk
  unfold checkInsn at checked
  rw [habs_eq] at checked
  by_cases hwf : abs.wf = true
  · by_cases widths : prog[s.pc].validWidths = true
    · by_cases safe : prog[s.pc].stackSafe = true
      · have rule : StepRule prog[s.pc] := by
          cases hf : prog[s.pc].stepFamily with
          | data => exact stepData_sound _ hf
          | scalar => exact stepScalar_sound _ hf
          | effects => exact stepEffects_sound _ hf
        have step := rule prog cert s abs env hins_eq habs_eq hs hwf widths safe hchk
        cases hx : stepConcrete prog s cert.maxRid <;> rw [hx] at step <;> exact step
      · simp [safe, widths, hwf] at checked
    · simp [widths, hwf] at checked
  · simp [hwf] at checked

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
    simp only [regionBase, BitVec.toNat_ofNat]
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
