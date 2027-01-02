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
      | .sliceRegion rid lv es _ gd => rid < maxRid ∧ 1 ≤ es ∧ es < 2^64 ∧ fieldMap rid = [] ∧
          (gd = true → es ∈ ([1, 2, 4, 8] : List Nat)) ∧
          (∀ r', abs0.regVals r' = lv → abs0.regCaps r' = .scalar))
    (hslice_disj : ∀ r rid lv es wr gd, abs0.regCaps r = .sliceRegion rid lv es wr gd →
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
  let regionBase : Nat → BitVec 64 := fun k => BitVec.ofNat 64 ((k + 1) * 0x1000000000)
  have hbase_nat : ∀ k : Nat, k < maxRid → (regionBase k).toNat = (k + 1) * 0x1000000000 := by
    intro k hk
    simp only [regionBase, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  let isSliceRid : Nat → Bool := fun k =>
    Reg.all.any (fun r => match abs0.regCaps r with | .sliceRegion rid _ _ _ _ => rid == k | _ => false)
  let isGuardedRid : Nat → Bool := fun k =>
    Reg.all.any (fun r => match abs0.regCaps r with | .sliceRegion rid _ _ _ true => rid == k | _ => false)
  let mkReg : Nat → Region := fun k =>
    { base := regionBase k, len := if isSliceRid k then 0 else 0x80000,
      fields := fieldMap k, guardLen := if isGuardedRid k then 0x800000000 else 0,
      writable := true, alive := true, inFlight := false, bytes := fun _ => 0 }
  have hmk_span_le : ∀ k : Nat, (mkReg k).span ≤ 0x800000000 := by
    intro k; dsimp only [Region.span, mkReg]; split <;> split <;> omega
  have hmk_nowrap : ∀ k : Nat, k < maxRid → (mkReg k).base.toNat + (mkReg k).span < 2^64 := by
    intro k hk
    have hbn := hbase_nat k hk
    have hsl := hmk_span_le k
    dsimp only [mkReg] at hsl ⊢
    rw [hbn]; omega
  let mem0 : Mem :=
    { regions := fun k => if k < maxRid then some (mkReg k) else none, spDelta := 0 }
  let env0 : ValId → BitVec 64 := fun v =>
    match Reg.all.find? (fun r => abs0.regVals r == v) with
    | some r =>
        match abs0.regCaps r with
        | .ptrRegion rid _ _ _ => regionBase rid
        | .sliceRegion rid _ _ _ _ => regionBase rid
        | .scalar | .rawPtr | .optPtr _ _ _ _ => 0#64
    | none => 0#64
  let s0 : MachineState :=
    { pc := 0, regs := ⟨fun r => env0 (abs0.regVals r)⟩, flags := {}, mem := mem0, entry := ⟨fun r => env0 r.toNat⟩ }
  have henv_reg : ∀ r : Reg,
      env0 (abs0.regVals r) =
        match abs0.regCaps r with
        | .ptrRegion rid _ _ _ => regionBase rid
        | .sliceRegion rid _ _ _ _ => regionBase rid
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
      (∀ r rid lv es wr gd, abs0.regCaps r = .sliceRegion rid lv es wr gd → rid ≠ k) →
      isSliceRid k = false := by
    intro k hno
    dsimp only [isSliceRid]
    rw [List.any_eq_false]
    intro r _
    cases hc : abs0.regCaps r with
    | scalar | rawPtr => simp
    | optPtr _ _ _ _ | ptrRegion _ _ _ _ => simp
    | sliceRegion rid lv es wr gd =>
        have hne := hno r rid lv es wr gd hc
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
        have si := hmk_span_le i
        have sj := hmk_span_le j
        dsimp only [mkReg] at si sj ⊢
        omega
    , fun g hg => by
      rcases hglob g hg with ⟨hlt, hsz, halign⟩
      have hns : isSliceRid g.rid = false := hnot_slice_of_not g.rid (fun r rid lv es wr gd hc heq =>
        (hslice_disj r rid lv es wr gd hc).1 g hg heq.symm)
      refine ⟨hlt, mkReg g.rid, by simp [s0, mem0, hlt], rfl, ?_, hmk_nowrap g.rid hlt, fun _ => rfl, ?_, hfields g hg⟩
      · dsimp only [mkReg]; rw [hns]; simpa using hsz
      · dsimp only [mkReg]; rw [hbase_nat g.rid hlt]
        exact Nat.dvd_trans halign (Nat.dvd_trans (show 0x100000 ∣ 0x1000000000 by decide) (Nat.dvd_mul_left _ _))⟩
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
          have hns : isSliceRid rid = false := hnot_slice_of_not rid (fun r0 rid0 lv0 es0 wr0 gd0 hc0 heq => by
            subst heq; exact (hslice_disj r0 rid0 lv0 es0 wr0 gd0 hc0).2 r minB wr fields hcr)
          refine ⟨hlt, mkReg rid, by simp [mem0, hlt], rfl, rfl, ?_, hmk_nowrap rid hlt, fun _ => rfl, hf⟩
          dsimp only [mkReg]; rw [hns]; simpa using hmin
      | sliceRegion rid lv es wr gd =>
          rw [hcr] at hc
          rcases hc with ⟨hlt, hes1, heslt, hf, hgd, hsc⟩
          have hlv0 : env0 lv = 0#64 := henv_scalar lv hsc
          have his : isSliceRid rid = true := by
            dsimp only [isSliceRid]
            rw [List.any_eq_true]
            exact ⟨r, Reg.mem_all r, by simp [hcr]⟩
          refine ⟨hlt, hes1, heslt, mkReg rid, by simp [mem0, hlt], rfl, rfl, ?_, hmk_nowrap rid hlt, fun _ => rfl, hf, fun hgt => ?_⟩
          · dsimp only [mkReg]; rw [his, hlv0]; simp
          · have hes_mem := hgd hgt
            have hig : isGuardedRid rid = true := by
              dsimp only [isGuardedRid]
              rw [List.any_eq_true]
              exact ⟨r, Reg.mem_all r, by simp [hcr, hgt]⟩
            refine ⟨hes_mem, ?_⟩
            dsimp only [mkReg]
            rw [hig]
            simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hes_mem ⊢
            rcases hes_mem with rfl | rfl | rfl | rfl <;> decide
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


private theorem masked_regs {n wr lane reg k z m j s t}
    (h : maskedLanes n wr lane reg k z m j s = some t) : t.regs = s.regs := by
  induction j generalizing s with
  | zero => cases h; rfl
  | succ j ih =>
    rw [maskedLanes] at h
    dsimp only at h
    split at h
    · split at h <;> (have e := ih h; exact e)
    · split at h
      · contradiction
      split at h
      · contradiction
      split at h <;> (have e := ih h; exact e)

private def regularResult (s : MachineState) (i : Insn) : StepResult → Prop
  | .fault => True
  | .trap => False
  | .halted => i = .ret
  | .next t => t.pc ∈ fuelSucc s.pc i ∧ t.regs.get .rbp = s.regs.get .rbp

set_option linter.unusedSimpArgs false in
/- Ordinary instructions cannot change the dedicated register. Handle
    implicit outputs (including exchange, division and SIMD) explicitly. -/
set_option maxHeartbeats 2500000 in
private theorem fuel_regular_step (prog : Array Insn) (s : MachineState) (n : Nat) (i : Insn)
    (hi : prog[s.pc]? = some i) (ok : fuelRegular i = true) :
    regularResult s i (stepConcrete prog s n) := by

  by_cases h : i.stackSafe = true
  · simp only [stepConcrete, hi, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases i <;> simp only [fuelRegular, decide_eq_true_eq, Bool.false_eq_true] at ok <;> try contradiction
    all_goals
      dsimp only
      repeat' first
        | exact True.intro
        | exact rfl
        | exact ⟨List.mem_singleton_self _, rfl⟩
        | solve | refine ⟨List.mem_singleton_self _, ?_⟩; simp [RegFile.write, RegFile.set, ok]
        | solve | refine ⟨List.mem_singleton_self _, ?_⟩; simp [RegFile.write, RegFile.set, ok.1, ok.2]
        | solve | rename_i hm; have hm' := masked_regs hm; simp [regularResult, fuelSucc, hm']
        | solve | simp [regularResult, fuelSucc, RegFile.set, ok.1, ok.2, Array.mem_toList_iff, Array.getElem_mem]
        | solve | simp [regularResult, fuelSucc]
        | split
  · simp [stepConcrete, hi, h, regularResult]

def fuelCredit (r : Reg) (p : Array Insn) (s : MachineState) : Nat :=
  if s.pc < 2 then (s.regs.get r).toNat
  else match p[s.pc]? with
    | some .ret => 0
    | some (.tailCallTable ..) => (s.regs.get r).toNat + 1
    | _ => (s.regs.get .rbp).toNat

private theorem credit_le {s : MachineState} {r p} (h : 2 ≤ s.pc)
    (nt : p[s.pc]?.any isTailCallTable = false) :
    fuelCredit r p s ≤ (s.regs.get .rbp).toNat := by
  simp only [fuelCredit, Nat.not_lt.mpr h, ↓reduceIte]
  cases hi : p[s.pc]? with
  | none => simp
  | some ins =>
    rw [hi] at nt
    cases ins <;> simp [isTailCallTable] at nt ⊢ <;> omega

private def fuelResult (r : Reg) (p : Array Insn) (s : MachineState) (i : Insn) : StepResult → Prop
  | .fault => True
  | .trap => False
  | .halted => i = .ret
  | .next t => t.pc ∈ fuelSucc s.pc i ∧ fuelCredit r p t ≤ fuelCredit r p s ∧
      (i = fuelSub → fuelCredit r p t < fuelCredit r p s)

private theorem fuel_step {r p ranks s i a n g e calls}
    (hr : [.rdi, .rsi, .rdx, .rcx, .r8, .r9].contains r = true)
    (hi : p[s.pc]? = some i) (hs : Satisfies n g s a e)
    (check : checkFuelAt r p ranks s.pc i a calls = true)
    (localOp : (calls && fuelCall i) = false) :
    fuelResult r p s i (stepConcrete p s n) := by
  simp only [checkFuelAt, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at check
  obtain ⟨⟨_, op⟩, edges⟩ := check
  split at op
  · rename_i hpc
    have eq := of_decide_eq_true op
    subst i
    simp only [stepConcrete, hi, Insn.stackSafe, show (Reg.rbp != Reg.rsp) = true by decide,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · trivial
    simp [fuelResult, fuelSucc, fuelSub, fuelCredit, hpc]
  split at op
  · rename_i hpc
    have eq := of_decide_eq_true op
    subst i
    have nt := (edges (s.pc + 1) (by simp [fuelSucc])).2.2.resolve_left (by intro h; cases h)
    simp only [stepConcrete, hi]
    by_cases ok : (Insn.movReg .w64 .rbp r).stackSafe = true
    · simp only [ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, show (Reg.rbp == Reg.rsp) = false by decide]
      refine ⟨List.mem_singleton_self _, ?_, by simp [fuelSub]⟩
      apply Nat.le_trans (credit_le (by dsimp; omega) nt)
      simp [fuelCredit, hpc, RegFile.write, RegFile.set, writeBits]
    · simp [ok, fuelResult]
  have hp : 2 ≤ s.pc := by omega
  split at op
  · subst i
    have pos := of_decide_eq_true (Bool.and_eq_true_iff.mp op).1
    have lo := BitVec.le_def.mp (hs.getInterval_sound (a.regVals .rbp)).1
    rw [← hs.regVals] at lo
    have ge : 1#64 ≤ s.regs.get .rbp := BitVec.le_def.mpr (by change 1 ≤ _; omega)
    have lt : (evalAlu .sub .w64 (s.regs.get .rbp) (BitVec.ofInt 64 1)).toNat <
        (s.regs.get .rbp).toNat := by
      change (evalAlu .sub .w64 _ 1#64).toNat < _
      simp only [evalAlu, readBits_w64, writeBits_w64, BitVec.toNat_sub_of_le ge]
      change _ - 1 < _
      omega
    have nt := (edges (s.pc + 1) (by simp [fuelSucc, fuelSub])).2.2.resolve_left (by decide)
    simp only [stepConcrete, hi, fuelSub, Insn.stackSafe, show (Reg.rbp == Reg.rsp) = false by decide,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨List.mem_singleton_self _, ?_⟩
    suffices ∀ t : MachineState, 2 ≤ t.pc → p[t.pc]?.any isTailCallTable = false →
        (t.regs.get .rbp).toNat < (s.regs.get .rbp).toNat →
        fuelCredit r p t ≤ fuelCredit r p s ∧ (fuelSub = fuelSub → fuelCredit r p t < fuelCredit r p s) by
      apply this _ (by dsimp; omega) nt
      exact lt
    intro t ht hnt hlt
    have left := Nat.lt_of_le_of_lt (credit_le (r := r) (p := p) ht hnt) hlt
    simp [fuelCredit, Nat.not_lt.mpr hp, hi, fuelSub, Nat.not_lt.mpr ht] at left ⊢
    exact ⟨Nat.le_of_lt left, left⟩
  split at op
  · subst i
    simp only [stepConcrete, hi, Insn.stackSafe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · trivial
    split
    · trivial
    cases hnext : p[s.pc + 1]? with
    | none => simp [hnext] at op
    | some nxt =>
      cases nxt <;> simp only [hnext, Bool.false_eq_true] at op <;> try contradiction
      · simp only [Bool.and_eq_true] at op
        have hslack := checkSlack_sound hs op.2
        rw [← hs.regVals r, ← hs.regVals .rbp] at hslack
        have hne : r ≠ .rbp := by
          intro heq; subst heq; simp at hr
        simp only [fuelResult, fuelSucc, fuelSub, fuelCredit, Nat.not_lt.mpr (show 2 ≤ s.pc + 1 by omega),
          Nat.not_lt.mpr hp, hi, hnext, ↓reduceIte, RegFile.set, hne,
          List.mem_singleton, true_and, reduceCtorEq, false_implies, and_true]
        exact hslack
      · simp [fuelResult, fuelSucc, fuelSub, fuelCredit, Nat.not_lt.mpr (show 2 ≤ s.pc + 1 by omega), hnext]
  rename_i ne restore
  have step := fuel_regular_step p s n i hi (by simpa [localOp] using op)
  cases h : stepConcrete p s n <;> rw [h] at step
  case next t =>
    obtain ⟨edge, eq⟩ := step
    have ht := (edges t.pc edge).1.resolve_left (Nat.not_lt.mpr hp)
    have hnt := (edges t.pc edge).2.2.resolve_left restore
    have nr : i ≠ .ret := by intro h; simp [h, fuelSucc] at edge
    have ntt : ∀ a b c d ts io args, i ≠ .tailCallTable a b c d ts io args := by
      intro a b c d ts io args h; simp [h, fuelSucc] at edge
    refine ⟨edge, Nat.le_trans (credit_le ht hnt) ?_, fun h => (ne h).elim⟩
    have hc : fuelCredit r p s = (s.regs.get .rbp).toNat := by
      simp only [fuelCredit, Nat.not_lt.mpr hp, ↓reduceIte, hi]
      cases i <;> first | rfl | exact (nr rfl).elim | exact (ntt _ _ _ _ _ _ _ rfl).elim
    rw [hc, eq]
    exact Nat.le_refl _
  all_goals exact step

/-- `none` is the acyclic helper case. Only the bounded caller has a
    dedicated register and permission to reset the topological rank. -/
def checkFuelBody (mode : Option Reg) (p : Array Insn) (invs : Array AbsState) : Bool :=
  match mode with
  | some r => checkFuelProgram r p invs true
  | none => checkAcyclicProgram p

def localFuelSteps (mode : Option Reg) (p : Array Insn) (s : MachineState) : Nat :=
  let rank := (fuelRanks p mode.isSome).getD s.pc p.size
  (match mode with | some r => fuelCredit r p s | none => 0) * p.size + (p.size - rank)

def scaledFuelSteps (M scale : Nat) (mode : Option Reg) (p : Array Insn) (s : MachineState) : Nat :=
  let rank := (fuelRanks p mode.isSome).getD s.pc p.size
  (match mode with | some r => fuelCredit r p s | none => 0) * M + (p.size - rank) * scale

theorem localFuelSteps_entry {mode p s} (pc : s.pc = 0) :
    localFuelSteps mode p s ≤
      ((match mode with | some r => (s.regs.get r).toNat | none => 0) + 1) * p.size := by
  cases mode <;> simp [localFuelSteps, fuelCredit, pc, Nat.succ_mul]

theorem scaledFuelSteps_entry {M scale mode p s} (pc : s.pc = 0) (hM : p.size * scale ≤ M) :
    scaledFuelSteps M scale mode p s ≤
      (match mode with | some r => (s.regs.get r).toNat * M + M | none => p.size * scale) := by
  cases mode with
  | none =>
    simp only [scaledFuelSteps, Nat.zero_mul, Nat.zero_add]
    exact Nat.mul_le_mul_right scale (Nat.sub_le ..)
  | some r =>
    simp only [scaledFuelSteps, fuelCredit, pc, show (0 : Nat) < 2 by decide, ↓reduceIte]
    exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_right scale (Nat.sub_le ..)) hM) _

private theorem fuelAt {s : MachineState} {p invs i a r}
    (ok : checkFuelProgram r p invs true = true)
    (hi : p[s.pc]? = some i) (ha : invs[s.pc]? = some a) :
    checkFuelAt r p (fuelRanks p) s.pc i a true = true := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ (List.mem_range.mpr
    (Array.getElem?_eq_some_iff.mp hi).choose)
  simpa only [hi, ha] using h

private theorem acyclicAt {pc p i}
    (ok : checkAcyclicProgram p = true) (hi : p[pc]? = some i) :
    let rank := fun j => (fuelRanks p false).getD j p.size
    (acyclicInsn i = true ∧ rank pc < p.size) ∧ ∀ t ∈ fuelSucc pc i, rank pc < rank t := by
  have h := List.all_eq_true.mp ok _ (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hi).choose)
  simpa only [hi, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using h

theorem localFuelSteps_pos {mode p invs s i a}
    (ok : checkFuelBody mode p invs = true)
    (hi : p[s.pc]? = some i) (ha : invs[s.pc]? = some a) :
    0 < localFuelSteps mode p s := by
  cases mode with
  | none => exact Nat.add_pos_right _ (Nat.sub_pos_of_lt (acyclicAt ok hi).1.2)
  | some r =>
    have chk := fuelAt (s := s) ok hi ha
    exact Nat.add_pos_right _ (Nat.sub_pos_of_lt (of_decide_eq_true
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp chk).1).1))

theorem scaledFuelSteps_pos {M scale mode p invs s i a}
    (ok : checkFuelBody mode p invs = true)
    (hi : p[s.pc]? = some i) (ha : invs[s.pc]? = some a) :
    scale ≤ scaledFuelSteps M scale mode p s := by
  cases mode with
  | none =>
    have hlt := (acyclicAt ok hi).1.2
    dsimp only at hlt
    simp only [scaledFuelSteps, Option.isSome_none, Nat.zero_mul, Nat.zero_add]
    have h1 : 1 ≤ p.size - (fuelRanks p false).getD s.pc p.size := by omega
    simpa using Nat.mul_le_mul_right scale h1
  | some r =>
    have chk := fuelAt (s := s) ok hi ha
    have hlt := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp chk).1).1
    dsimp only at hlt
    simp only [scaledFuelSteps, Option.isSome_some]
    have h1 : 1 ≤ p.size - (fuelRanks p true).getD s.pc p.size := by omega
    have h2 : scale ≤ (p.size - (fuelRanks p true).getD s.pc p.size) * scale := by
      simpa using Nat.mul_le_mul_right scale h1
    omega

private def acyclicResult (pc : Nat) (i : Insn) : StepResult → Prop
  | .fault | .halted => True
  | .trap => False
  | .next t => t.pc ∈ fuelSucc pc i

set_option maxHeartbeats 1200000 in
private theorem acyclic_step {p : Array Insn} {s : MachineState} {i n}
    (hi : p[s.pc]? = some i) (ok : acyclicInsn i = true)
    (localOp : ∀ name io args tailCall result, i ≠ .callSafe name io args tailCall result) :
    acyclicResult s.pc i (stepConcrete p s n) := by
  simp only [stepConcrete, hi]
  split
  · trivial
  cases i <;> first
    | exact (localOp _ _ _ _ _ rfl).elim
    | contradiction
    | dsimp only
      repeat' first
        | exact True.intro
        | exact List.mem_singleton_self _
        | solve | simp [acyclicResult, fuelSucc, Array.mem_toList_iff, Array.getElem_mem]
        | solve | simp [acyclicResult, fuelSucc]
        | split

theorem scaledFuelSteps_step {M scale mode p invs s i a n g e}
    (hscale : 0 < scale) (hM : p.size * scale ≤ M)
    (ok : checkFuelBody mode p invs = true)
    (hi : p[s.pc]? = some i) (ha : invs[s.pc]? = some a) (hs : Satisfies n g s a e)
    (localOp : ∀ name io args tailCall result, i ≠ .callSafe name io args tailCall result)
    (noTail : ∀ idx sc ba d ts io args, i ≠ .tailCallTable idx sc ba d ts io args) :
    match stepConcrete p s n with
    | .fault | .halted => True
    | .trap => False
    | .next t => scaledFuelSteps M scale mode p t + scale ≤ scaledFuelSteps M scale mode p s ∨
        scaledFuelSteps M scale mode p t < scaledFuelSteps M scale mode p s := by
  cases mode with
  | none =>
    have chk := acyclicAt ok hi
    have step := acyclic_step (s := s) (n := n) hi chk.1.1 localOp
    cases h : stepConcrete p s n <;> rw [h] at step <;> try exact step
    case next t =>
      have edge := chk.2 t.pc step
      have bound := chk.1.2
      dsimp only at edge bound
      simp only [scaledFuelSteps, Option.isSome_none, Nat.zero_mul, Nat.zero_add]
      left
      have hle : p.size - (fuelRanks p false).getD t.pc p.size + 1 ≤ p.size - (fuelRanks p false).getD s.pc p.size := by omega
      have hmul := Nat.mul_le_mul_right scale hle
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact hmul
  | some r =>
    have chk := fuelAt (s := s) ok hi ha
    have hr := (Bool.and_eq_true_iff.mp ok).1
    have step := fuel_step hr hi hs chk (by
      cases i <;> first | rfl | exact (localOp _ _ _ _ _ rfl).elim | exact (noTail _ _ _ _ _ _ _ rfl).elim)
    cases h : stepConcrete p s n <;> rw [h] at step
    case next t =>
      obtain ⟨edge, le, sub⟩ := step
      have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp chk).1).1
      have ord := (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp chk).2 t.pc edge)).2.1
      simp only [scaledFuelSteps, Option.isSome_some]
      dsimp only at ord bound
      rcases ord with debit | lt
      · right
        have drop := Nat.mul_le_mul_right M (sub debit)
        rw [Nat.succ_mul] at drop
        have hrem : (p.size - (fuelRanks p true).getD t.pc p.size) * scale ≤ M :=
          Nat.le_trans (Nat.mul_le_mul_right scale (Nat.sub_le ..)) hM
        have hpos : 0 < (p.size - (fuelRanks p true).getD s.pc p.size) * scale :=
          Nat.mul_pos (by omega) hscale
        omega
      · left
        have mono := Nat.mul_le_mul_right M le
        have hle : p.size - (fuelRanks p true).getD t.pc p.size + 1 ≤ p.size - (fuelRanks p true).getD s.pc p.size := by omega
        have hmul := Nat.mul_le_mul_right scale hle
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
    all_goals first | trivial | exact step

/-- A call spends one local instruction once the actual callee returns.
    No property of caller-saved registers or the call oracle is needed. -/
theorem scaledFuelSteps_resume {M scale mode p invs s a name io args tailCall result t}
    (ok : checkFuelBody mode p invs = true)
    (hi : p[s.pc]? = some (.callSafe name io args tailCall result)) (ha : invs[s.pc]? = some a)
    (pc : t.pc = s.pc + 1) (saved : t.regs.get .rbp = s.regs.get .rbp) :
    scaledFuelSteps M scale mode p t + scale ≤ scaledFuelSteps M scale mode p s := by
  cases mode with
  | none =>
    have chk := acyclicAt ok hi
    have edge := chk.2 t.pc (by simp [fuelSucc, pc])
    have bound := chk.1.2
    dsimp only at edge bound
    simp only [scaledFuelSteps, Option.isSome_none, Nat.zero_mul, Nat.zero_add]
    have hle : p.size - (fuelRanks p false).getD t.pc p.size + 1 ≤ p.size - (fuelRanks p false).getD s.pc p.size := by omega
    have hmul := Nat.mul_le_mul_right scale hle
    rw [Nat.add_mul, Nat.one_mul] at hmul
    exact hmul
  | some r =>
    have chk := fuelAt (s := s) ok hi ha
    simp only [checkFuelAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, fuelSucc,
      List.mem_singleton, beq_iff_eq, fuelSub, reduceCtorEq, false_or] at chk
    obtain ⟨⟨bound, op⟩, edges⟩ := chk
    have hp : 2 ≤ s.pc := by split at op <;> simp_all <;> omega
    have he := edges t.pc pc
    have edge := he.2.1
    have hnt := he.2.2
    have le : fuelCredit r p t ≤ fuelCredit r p s := by
      apply Nat.le_trans (credit_le (by omega) hnt)
      simp [fuelCredit, Nat.not_lt.mpr hp, hi, saved]
    have mono := Nat.mul_le_mul_right M le
    simp only [scaledFuelSteps, Option.isSome_some]
    have hle : p.size - (fuelRanks p true).getD t.pc p.size + 1 ≤ p.size - (fuelRanks p true).getD s.pc p.size := by omega
    have hmul := Nat.mul_le_mul_right scale hle
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-- Counts the RET itself. Neither a fault nor a trap has a constructor. -/
inductive ReturnsWithin (code : Array Insn) (maxRid : Nat) : Nat → MachineState → Prop
  | ret {s k} : code[s.pc]? = some .ret → stepConcrete code s maxRid = .halted →
      ReturnsWithin code maxRid (k+1) s
  | next {s t k} : stepConcrete code s maxRid = .next t → ReturnsWithin code maxRid k t →
      ReturnsWithin code maxRid (k+1) s

/-- The lexicographic rank is (remaining fuel, size - topological PC).
    Ordinary edges advance the second coordinate. A debit may reset it
    but is strictly positive by the certified invariant at the subtraction. -/
theorem bounded_fuel_terminates (code : Array Insn) (cert : Certificate) (fuelReg : Reg)
    (safe : certifyProgram code cert = true)
    (bounded : checkFuelProgram fuelReg code cert.invs = true)
    (s : MachineState) (pc : s.pc = 0)
    (entry : ∃ a env, cert.invs[0]? = some a ∧ Satisfies cert.maxRid cert.globals s a env) :
    ReturnsWithin code cert.maxRid (((s.regs.get fuelReg).toNat + 1) * code.size) s := by
  let rank := fun pc => (fuelRanks code).getD pc code.size
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp bounded).2
  have hfr := (Bool.and_eq_true_iff.mp bounded).1
  have go : ∀ k t, t.pc < code.size →
      (∃ a env, cert.invs[t.pc]? = some a ∧ Satisfies cert.maxRid cert.globals t a env) →
      fuelCredit fuelReg code t * code.size + (code.size - rank t.pc) ≤ k →
      ReturnsWithin code cert.maxRid k t := by
    intro k
    induction k with
    | zero =>
      intro t hp ⟨a, env, ha, _⟩ budget
      have chk := checked _ (List.mem_range.mpr hp)
      rw [Array.getElem?_eq_getElem hp, ha] at chk
      have bound : rank t.pc < code.size := of_decide_eq_true
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp chk).1).1
      omega
    | succ k ih =>
      intro t hp ⟨a, env, ha, hs⟩ budget
      have hi := Array.getElem?_eq_getElem hp
      have chk := checked _ (List.mem_range.mpr hp)
      rw [hi, ha] at chk
      have action := fuel_step hfr hi hs chk rfl
      have step := step_preserves_certified code cert safe t hp env ⟨a, ha, hs⟩
      cases h : stepConcrete code t cert.maxRid <;> rw [h] at step action
      case fault => exact False.elim step
      case trap => exact False.elim action
      case halted => exact .ret (hi.trans (congrArg some action)) h
      case next u =>
        refine .next h (ih u step.1 step.2 ?_)
        obtain ⟨edge, le, sub⟩ := action
        have bound : rank t.pc < code.size := of_decide_eq_true
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp chk).1).1
        have ord : code[t.pc] = fuelSub ∨ rank t.pc < rank u.pc :=
          (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp chk).2 u.pc edge)).2.1
        rcases ord with debit | lt
        · have drop := Nat.mul_le_mul_right code.size (sub debit)
          rw [Nat.succ_mul] at drop
          omega
        · have mono := Nat.mul_le_mul_right code.size le
          omega
  have pos : 0 < code.size := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp safe).1).1
  apply go _ s (by omega) (by rw [pc]; exact entry)
  simp only [fuelCredit, pc, show 0 < 2 by decide, ↓reduceIte, Nat.succ_mul]
  omega

end MallowCert
