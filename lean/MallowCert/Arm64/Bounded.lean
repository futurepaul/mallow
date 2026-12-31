import MallowCert.Arm64.Sound

namespace MallowCert.Arm64

/-- Counts RET itself. Each transition executes a fetched instruction.
    There is no constructor for faults, traps, calls, or timeouts. -/
inductive ReturnsWithin (im : Image) (entry : State) : Nat → State → Prop where
  | ret {s n} : fetch im s = some .ret → Returned im entry s →
      step im s .ret = some (resume s) → ReturnsWithin im entry (n+1) s
  | next {i s t n} : fetch im s = some i → i ≠ .ret → (∀ name, i ≠ .bl name) →
      step im s i = some t → ReturnsWithin im entry n t → ReturnsWithin im entry (n+1) s

namespace Fuel
variable {im : Image} {s t : State} {pc : Nat} {i : Arm64Insn}

private theorem put_keep (s : State) {d : R} (ne : Arm64Reg.x15 ≠ d) (v : X) :
    (s.put d v).x .x15 = s.x .x15 := by
  unfold State.put
  split <;> try split <;> simp [ne]
  rfl

private theorem branch_step {take : Bool} {k : Int} (hp : s.pc = im.base + 4*pc)
    (st : branch s take k = some t) :
    (t.pc-im.base)/4 = ((pc : Int) + if take then k else 1).toNat ∧ t.x .x15 = s.x .x15 := by
  simp [branch,guard,Option.bind_eq_some_iff] at st
  obtain ⟨_,rfl⟩ := st
  cases take <;> simp <;> omega

set_option maxHeartbeats 1000000 in
private theorem regular_step (hp : s.pc = im.base + 4*pc) (ok : regular i = true)
    (nr : i ≠ .ret) (st : step im s i = some t) :
    (t.pc-im.base)/4 ∈ exits pc i ∧ t.x .x15 = s.x .x15 := by
  have valid : i.valid = true := by
    by_cases h : i.valid = true
    · exact h
    simp [step,guard,h,Option.bind_eq_some_iff] at st
  cases i <;> simp only [regular,decide_eq_true_eq,Bool.false_eq_true] at ok <;> try contradiction
  all_goals
    simp only [step,valid,guard,ite_true,pure,Option.bind_eq_bind,Option.bind_some] at st
    simp only [exits,List.mem_cons,List.not_mem_nil,or_false]
  case b => exact branch_step hp st
  case cbz | cbnz | tb | tbnz63 | bCond =>
    obtain ⟨pos,eq⟩ := branch_step hp st
    refine ⟨?_,eq⟩
    rw [pos]
    split <;> simp
  all_goals
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at st
    try (guard_hyp st : ∃ _, _; obtain ⟨_,_,st⟩ := st)
  case' mem | memF => split at st
  all_goals
    try simp only [Option.some.injEq] at st
    subst t
    try simp only [put_pc,State.putV,State.store]
    refine ⟨by omega,?_⟩
    first
    | exact True.intro
    | rfl
    | exact put_keep _ ok _
    | rw [put_keep _ ok.2,put_keep _ ok.1]
    | apply put_keep; exact of_decide_eq_true ((Bool.or_eq_true_iff.mp ok).resolve_left (by assumption))

private theorem guarded_positive (hp : s.pc = im.base + 4*pc)
    (g : guarded im.code pc i = true) (st : step im s i = some t)
    (fall : (t.pc-im.base)/4 = pc+1) : 0 < (t.x .x15).toNat := by
  unfold guarded at g
  split at g
  · have dist := of_decide_eq_true (Bool.and_eq_true_iff.mp g).1
    simp only [step,guard,Arm64Insn.valid,pure,Option.bind_eq_bind] at st
    obtain ⟨pos,eq⟩ := branch_step hp st
    rw [eq]
    by_cases z : s.x .x15 = 0
    · simp [clip,State.read,z] at pos
      omega
    · exact Nat.pos_of_ne_zero (fun h => z (BitVec.eq_of_toNat_eq h))
  · contradiction

private def credit (p : Arm64Policy) (r : R) (pc : Nat) (s : State) : Nat :=
  if pc = p.start then (s.read r).toNat else (s.x .x15).toNat

private theorem fuel_step {p : Arm64Policy} {r : R}
    (hp : s.pc = im.base + 4*pc)
    (op : (if pc = p.start then init r i else debit i || regular i) = true)
    (positive : debit i = true → 0 < (s.x .x15).toNat)
    (nr : i ≠ .ret) (st : step im s i = some t) :
    (t.pc-im.base)/4 ∈ exits pc i ∧ (t.x .x15).toNat ≤ credit p r pc s ∧
      (debit i = true → (t.x .x15).toNat < credit p r pc s) := by
  unfold credit
  split at op
  · rename_i eq
    unfold init at op
    split at op
    · have := of_decide_eq_true op
      subst r
      simp [step,guard,Option.bind_eq_some_iff] at st
      obtain ⟨_,rfl⟩ := st
      simp [exits,State.put,clip,eq,debit]
      omega
    · contradiction
  rename_i ne
  rw [ite_eq_right ne]
  by_cases hd : debit i = true
  · have pos := positive hd
    unfold debit at hd
    split at hd
    · have k := beq_iff_eq.mp hd
      subst_vars
      cases st
      have ge : 1#64 ≤ s.x .x15 := BitVec.le_def.mpr pos
      have lt : (s.x .x15 - 1#64).toNat < (s.x .x15).toNat := by
        rw [BitVec.toNat_sub_of_le ge]
        change _ - 1 < _
        omega
      exact ⟨List.mem_singleton.mpr (by change (s.pc+4-im.base)/4 = pc+1; omega),Nat.le_of_lt lt,fun _ => lt⟩
    · contradiction
  obtain ⟨pos,eq⟩ := regular_step hp ((Bool.or_eq_true_iff.mp op).resolve_left hd) nr st
  exact ⟨pos,by simp [eq],fun d => (hd d).elim⟩

private theorem pc_of_fetch {i} (aligned : im.base % 4 = 0) (h : fetch im s = some i) :
    s.pc = im.base + 4*((s.pc-im.base)/4) ∧ im.code[(s.pc-im.base)/4]? = some i := by
  simp [fetch,guard,Option.bind_eq_some_iff] at h
  exact ⟨by omega,h.2⟩

theorem terminates {p : Arm64Policy} {r : R} {e : State} (safe : Safe im e)
    (ok : check p im.code r = true) (layout : Layout im) (entry : e.pc = im.base + 4*p.start) :
    ReturnsWithin im e (((e.read r).toNat + 1) * im.code.size) e := by
  let rank := fun pc => (ranks p im.code).getD (pc-p.start) im.code.size
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range'] at ok
  obtain ⟨⟨_,start⟩,all⟩ := ok
  have go : ∀ k s pc, Reachable im e [e] s → (s.pc-im.base)/4 = pc →
      p.start ≤ pc → pc < limit p im.code →
      (im.code[pc]?.any debit = true → 0 < (s.x .x15).toNat) →
      credit p r pc s * im.code.size + (im.code.size - rank pc) ≤ k →
      ReturnsWithin im e k s := by
    intro k
    induction k with
    | zero =>
      intro s pc _ _ lo hi _ budget
      have chk := all pc ⟨pc-p.start,by omega,by omega⟩
      cases eq : im.code[pc]? with
      | none => simp [eq] at chk
      | some i =>
        simp only [eq,Option.any_some,checkAt,Bool.and_eq_true,decide_eq_true_eq] at chk
        have : rank pc < im.code.size := chk.1.1
        omega
    | succ k ih =>
      intro s pc reach pos lo hi positive budget
      obtain ⟨_,_,_,_,i,fi,_,ret,progress⟩ := safe _ _ _ reach
      obtain ⟨hp,word⟩ := pc_of_fetch layout.1 fi
      rw [pos] at hp word
      have chk := all pc ⟨pc-p.start,by omega,by omega⟩
      simp only [word,Option.any_some,checkAt,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at chk
      obtain ⟨⟨bound,op⟩,edges⟩ := chk
      change rank pc < im.code.size at bound
      by_cases nr : i = .ret
      · subst i
        exact .ret fi (ret rfl) rfl
      have nc : ∀ n, i ≠ .bl n := by rintro n rfl; split at op <;> contradiction
      obtain ⟨t,st⟩ := progress.resolve_right (by rintro ⟨_,rfl⟩; split at op <;> contradiction)
      rw [word] at positive
      obtain ⟨edge,le,lt⟩ := fuel_step (p := p) (r := r) hp op positive nr st
      let dst := (t.pc-im.base)/4
      obtain ⟨⟨⟨low,high⟩,order⟩,guarded⟩ := edges _ edge
      refine .next fi nr nc st (ih t dst (.next reach fi nr nc st) rfl (Nat.le_of_lt low) high ?_ ?_)
      · intro d
        have g := (Bool.or_eq_true_iff.mp guarded).resolve_left (by simp; exact d)
        exact guarded_positive hp (Bool.and_eq_true_iff.mp g).2 st
          (of_decide_eq_true (Bool.and_eq_true_iff.mp g).1)
      · rw [credit, ite_eq_right (Nat.ne_of_gt low)]
        rcases Bool.or_eq_true_iff.mp order with spent | inc
        · have drop := Nat.mul_le_mul_right im.code.size (lt spent)
          rw [Nat.succ_mul] at drop
          omega
        · have : rank pc < rank dst := of_decide_eq_true inc
          have := Nat.mul_le_mul_right im.code.size le
          omega
  refine go _ e p.start .start (by omega) (Nat.le_refl _) start ?_ ?_
  · have chk := all p.start ⟨0,by omega,by omega⟩
    cases eq : im.code[p.start]? with
    | none => simp
    | some i =>
      simp only [eq,Option.any_some,checkAt,ite_true,Bool.and_eq_true] at chk
      have h := chk.1.2
      unfold init at h
      split at h <;> simp_all only [Option.any_some,debit,Bool.false_eq_true,false_implies]
  · simp only [credit,ite_true,Nat.add_mul,Nat.one_mul]
    omega

end Fuel

/-- Deterministic A64 execution reaches a clean RET within the stated
    instruction budget, including the prologue, epilogue and RET itself. -/
theorem arm64_bounded_fuel_terminates {p : Arm64Policy} {cert : Arm64Cert} {im : Image}
    {e : State} {r : R} (certified : arm64_certify p cert im.code = true)
    (fuel : p.fuelReg = some r) (wf : MemWF im) (layout : Layout im) (he : Entry p im e) :
    ReturnsWithin im e (((e.read r).toNat + 1) * im.code.size) e := by
  apply Fuel.terminates (arm64_certify_sound certified wf layout he) _ layout he.pc
  simp only [arm64_certify,checkProc,checkArm64Fuel,fuel,Bool.and_eq_true] at certified
  exact certified.1.1.1.1

end MallowCert.Arm64
