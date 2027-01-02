import MallowCert.Arm64.Sound

namespace MallowCert.Arm64

/-- A concrete execution ending at the indicated RET. Each BL executes its
    entire child, including RET, before the caller resumes at the actual LR. -/
inductive RunToRet (im : Image) : State → Nat → State → State → Prop where
  | ret {entry s n} : fetch im s = some .ret → Returned im entry s →
      step im s .ret = some (resume s) → 0 < n → RunToRet im entry n s s
  | next {entry i s t u m n} : fetch im s = some i → i ≠ .ret → (∀ name, i ≠ .bl name) →
      step im s i = some t → RunToRet im entry m t u → m < n → RunToRet im entry n s u
  | call {entry name s t v u k m n} : fetch im s = some (.bl name) →
      step im s (.bl name) = some t → RunToRet im t k t v →
      RunToRet im entry m (resume v) u → k + m < n → RunToRet im entry n s u

def ReturnsWithin (im : Image) (entry : State) (n : Nat) (s : State) : Prop :=
  ∃ u, RunToRet im entry n s u

theorem RunToRet.finish {im e n s u root fs} (run : RunToRet im e n s u)
    (reach : Reachable im root (e::fs) s) :
    Reachable im root (e::fs) u ∧ fetch im u = some .ret ∧ Returned im e u := by
  induction run generalizing fs with
  | ret fi post _ _ => exact ⟨reach,fi,post⟩
  | next fi nr nc st _ _ ih => exact ih (.next reach fi nr nc st)
  | call fi st _ _ _ child cont =>
    obtain ⟨last,ret,_⟩ := child (.call reach fi st)
    exact cont (.pop last (by simp) ret rfl)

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
    (nr : i ≠ .ret) (st : step im s i = some t)
    (hbr : ∀ n, i = .br n → (t.pc - im.base) / 4 ∈ exits im.code pc i) :
    (t.pc-im.base)/4 ∈ exits im.code pc i ∧ t.x .x15 = s.x .x15 := by
  have valid : i.valid = true := by
    by_cases h : i.valid = true
    · exact h
    simp [step,guard,h,Option.bind_eq_some_iff] at st
  cases i <;> simp only [regular,decide_eq_true_eq,Bool.false_eq_true] at ok <;> try contradiction
  case br n =>
    simp [step, valid, guard, Option.bind_eq_some_iff] at st
    obtain ⟨_, rfl⟩ := st
    exact ⟨hbr n rfl, rfl⟩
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
    (nr : i ≠ .ret) (st : step im s i = some t)
    (hbr : ∀ n, i = .br n → (t.pc - im.base) / 4 ∈ exits im.code pc i) :
    (t.pc-im.base)/4 ∈ exits im.code pc i ∧ (t.x .x15).toNat ≤ credit p r pc s ∧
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
  obtain ⟨pos,eq⟩ := regular_step hp ((Bool.or_eq_true_iff.mp op).resolve_left hd) nr st hbr
  exact ⟨pos,by simp [eq],fun d => (hd d).elim⟩

private theorem pc_of_fetch {i} (aligned : im.base % 4 = 0) (h : fetch im s = some i) :
    s.pc = im.base + 4*((s.pc-im.base)/4) ∧ im.code[(s.pc-im.base)/4]? = some i := by
  simp [fetch,guard,Option.bind_eq_some_iff] at h
  exact ⟨by omega,h.2⟩

private def pcs (p : Arm64Policy) (code : Array Arm64Insn) :=
  List.range' p.start (limit p code - p.start)

private def calls (p : Arm64Policy) (code : Array Arm64Insn) : List String :=
  (pcs p code).filterMap fun (pc : Nat) => match (code[pc]? : Option Arm64Insn) with
    | some (.bl name) => some name
    | _ => none

/-- The stack allowances already present in the ABI serve as a proposed
    strict order. Check every BL, including unreachable sites. -/
def graph (p : Arm64Policy) (code : Array Arm64Insn) : Bool :=
  p.targets.all fun q => (calls (p.forProc q) code).all fun name =>
    p.targets.any (·.name == name) &&
    p.targets.all fun t => decide (t.name = name → t.stackBytes < q.stackBytes)

def Callee (p : Arm64Policy) (code : Array Arm64Insn) (child parent : ProcGrant) : Prop :=
  parent ∈ p.targets ∧ child ∈ p.targets ∧ child.name ∈ calls (p.forProc parent) code

theorem acyclic {p code} (ok : graph p code = true) : WellFounded (Callee p code) := by
  simp only [graph,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply Subrelation.wf _ (measure ProcGrant.stackBytes).wf
  intro child parent edge
  exact (ok parent edge.1 child.name edge.2.2).2 child edge.2.1 rfl

-- Only a proposal. Every root and helper call must land in the checked
-- set below. Unrelated procedures may contain loops and use X15 freely.
private def helpers (p : Arm64Policy) (code : Array Arm64Insn) : List String :=
  (p.targets.mergeSort (fun a b => a.stackBytes ≥ b.stackBytes)).foldl (fun names q =>
    if q.name ∈ names then calls (p.forProc q) code ++ names else names) (calls p code)

private def allowed (p : Arm64Policy) (names : List String) (depth : Nat) : Arm64Insn → Bool
  | .bl name => decide (name ∈ names ∧ ∃ q ∈ p.targets, q.name = name ∧ q.stackBytes < depth)
  | _ => false

private def checkHelpers (p : Arm64Policy) (code : Array Arm64Insn) (names : List String) :=
  p.targets.all fun q => if q.name ∈ names then
    let h := p.forProc q
    decide (q.start < limit h code) && (pcs h code).all fun pc => code[pc]?.any fun i =>
      (regular i || allowed p names q.stackBytes i) &&
      (exits code pc i).all fun dst => decide (pc < dst ∧ dst < limit h code)
    else true

private def rootCheck (p : Arm64Policy) (code : Array Arm64Insn) (r : R)
    (allow : Arm64Insn → Bool) :=
  let order := ranks p code
  let rank := fun pc => order.getD (pc-p.start) code.size
  r.code.toNat < 8 && decide (p.start < limit p code) &&
    (pcs p code).all fun pc => code[pc]?.any fun i =>
      checkAt p code r rank pc i ||
      (allow i && decide (p.start < pc ∧ pc+1 < limit p code ∧ rank pc < rank (pc+1) ∧
        rank pc < code.size ∧ code[pc+1]?.any debit ≠ true))

def moduleCheck (p : Arm64Policy) (code : Array Arm64Insn) (r : R) :=
  let names := helpers p code
  graph p code && checkHelpers p code names && rootCheck p code r (allowed p names p.stackBytes)

-- Count smaller grants, not bytes: even a very large ABI allowance
-- contributes at most one level per symbol to the step bound.
def levels (p : Arm64Policy) (depth : Nat) :=
  (p.targets.filter (fun q => q.stackBytes < depth)).length

private theorem fewer {p : Arm64Policy} {q : ProcGrant} {depth : Nat}
    (mem : q ∈ p.targets) (lt : q.stackBytes < depth) :
    levels p q.stackBytes < levels p depth := by
  let smaller := fun t : ProcGrant => decide (t.stackBytes < q.stackBytes)
  let below := p.targets.filter fun t => t.stackBytes < depth
  have eq : below.filter smaller = p.targets.filter smaller := by
    unfold below
    rw [List.filter_filter]
    congr 1
    funext t
    apply Bool.eq_iff_iff.mpr
    simp [smaller]
    omega
  change (p.targets.filter smaller).length < below.length
  rw [← eq]
  apply Nat.lt_of_le_of_ne (List.length_filter_le ..)
  intro h
  have bad := List.length_filter_eq_length_iff.mp h q (List.mem_filter.mpr ⟨mem,decide_eq_true lt⟩)
  simp [smaller] at bad

-- One local instruction pays for BL plus the entire next level.
def scale (size depth : Nat) := (size + 1) ^ depth

private theorem positive (size depth) : 0 < scale size depth :=
  Nat.pow_pos (by omega)

private theorem charge {size a b : Nat} (lt : a < b) : size * scale size a < scale size b := by
  have pos := positive size a
  have le : scale size (a+1) ≤ scale size b := Nat.pow_le_pow_right (by omega) lt
  rw [scale,Nat.pow_succ,Nat.mul_comm,Nat.succ_mul] at le
  unfold scale at *
  omega

private def CallRuns (im : Image) (root : State) (allow : Arm64Insn → Bool) (unit : Nat) : Prop :=
  ∀ {e fs s i pc}, Reachable im root (e::fs) s → fetch im s = some i →
    s.pc = im.base + 4*pc → pc < im.code.size → allow i = true →
    ∃ name t v k, i = .bl name ∧ step im s (.bl name) = some t ∧ RunToRet im t k t v ∧
      k < unit ∧ Reachable im root (e::fs) (resume v) ∧
      ((resume v).pc-im.base)/4 = pc+1 ∧ (resume v).x .x15 = s.x .x15

private theorem inPcs {p code} (lo : p.start ≤ pc) (hi : pc < limit p code) :
    pc ∈ pcs p code := by
  exact List.mem_range'.mpr ⟨pc-p.start,by omega,by omega⟩

private theorem fits {p code} (hi : pc < limit p code) : pc < code.size := by
  unfold limit at hi
  split at hi <;> omega

private theorem helper {p : Arm64Policy} {q : ProcGrant} {names : List String} {root e : State}
    {fs : List State} (safe : Safe im root) (layout : Layout im)
    (checked : checkHelpers p im.code names = true) (member : q ∈ p.targets)
    (marked : q.name ∈ names)
    (children : CallRuns im root (allowed p names q.stackBytes) (scale im.code.size (levels p q.stackBytes)))
    (entry : e.pc = im.base + 4*q.start) (reach : Reachable im root (e::fs) e) :
    ∃ u, RunToRet im e (im.code.size * scale im.code.size (levels p q.stackBytes)) e u ∧
      u.x .x15 = e.x .x15 := by
  let unit := scale im.code.size (levels p q.stackBytes)
  have pos : 0 < unit := positive ..
  have chk := List.all_eq_true.mp checked q member
  simp only [marked,ite_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at chk
  have go : ∀ k s pc, Reachable im root (e::fs) s → (s.pc-im.base)/4 = pc →
      q.start ≤ pc → pc < limit (p.forProc q) im.code → im.code.size ≤ pc+k →
      ∃ u, RunToRet im e (k*unit) s u ∧ u.x .x15 = s.x .x15 := by
    intro k
    induction k with
    | zero =>
      intro s pc _ _ _ hi bk
      have := fits hi
      omega
    | succ k ih =>
      intro s pc live atPC lo hi bk
      obtain ⟨_,_,_,_,i,fi,_,ret,progress⟩ := safe _ _ _ live
      obtain ⟨hp,word⟩ := pc_of_fetch layout.1 fi
      rw [atPC] at hp word
      have op := chk.2 pc (inPcs lo hi)
      simp only [word,Option.any_some,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at op
      rw [Nat.succ_mul]
      by_cases nr : i = .ret
      · subst i
        exact ⟨s,.ret fi (ret rfl) rfl (by omega),rfl⟩
      rcases Bool.or_eq_true_iff.mp op.1 with reg | call
      · have nc : ∀ name, i ≠ .bl name := by rintro name rfl; contradiction
        obtain ⟨t,st,hbr⟩ := progress.resolve_right (by rintro ⟨_,rfl⟩; contradiction)
        obtain ⟨edge,keep⟩ := regular_step hp reg nr st (by simpa [atPC] using hbr)
        obtain ⟨up,high⟩ := op.2 _ edge
        obtain ⟨u,run,eq⟩ := ih t _ (.next live fi nr nc st) rfl (by omega) high (by omega)
        exact ⟨u,.next fi nr nc st run (by omega),eq.trans keep⟩
      · obtain ⟨name,t,v,m,rfl,st,child,lt,back,dst,keep⟩ := children live fi hp (fits hi) call
        have high := (op.2 (pc+1) (by simp [exits])).2
        obtain ⟨u,run,eq⟩ := ih _ _ back dst (by omega) high (by omega)
        change m < unit at lt
        exact ⟨u,.call fi st child run (by omega),eq.trans keep⟩
  exact go _ _ q.start reach (by omega) (Nat.le_refl _) chk.1 (by omega)

private theorem callRuns {p : Arm64Policy} {names : List String} {root : State}
    (safe : Safe im root) (layout : Layout im) (he : Entry p im root)
    (checked : checkHelpers p im.code names = true) (depth : Nat) :
    CallRuns im root (allowed p names depth) (scale im.code.size (levels p depth)) := by
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro e fs s i pc reach fi hp hi op
    unfold allowed at op
    split at op <;> try contradiction
    rename_i name
    obtain ⟨marked,q,member,eq,lt⟩ := of_decide_eq_true op
    obtain ⟨addr,res,atEntry⟩ := he.linked q member
    rw [eq] at res
    have st : step im s (.bl name) = some (callState s addr) := by
      simp [step,Arm64Insn.valid,guard,res,callState,State.put]
    have live := ConcurrentReachable.call reach fi st
    obtain ⟨v,run,keep⟩ := helper safe layout checked member (eq ▸ marked) (ih _ lt) atEntry live
    obtain ⟨last,ret,post⟩ := run.finish live
    refine ⟨name,_,v,_,rfl,st,run,charge (fewer member lt),.pop last (by simp) ret rfl,?_,?_⟩
    · have := layout.2
      simp [resume,State.read,post.1.2.1,callState,State.put,Nat.mod_eq_of_lt (show s.pc+4 < 2^64 by omega)]
      omega
    · simpa [resume,callState,State.put] using keep

private theorem terminates {p : Arm64Policy} {r : R} {e : State} (safe : Safe im e)
    {allow : Arm64Insn → Bool} {unit : Nat} (posUnit : 0 < unit)
    (runs : CallRuns im e allow unit) (ok : rootCheck p im.code r allow = true) (layout : Layout im) (entry : e.pc = im.base + 4*p.start) :
    ReturnsWithin im e ((((e.read r).toNat + 1) * im.code.size) * unit) e := by
  let rank := fun pc => (ranks p im.code).getD (pc-p.start) im.code.size
  simp only [rootCheck,pcs,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range'] at ok
  obtain ⟨⟨_,start⟩,all⟩ := ok
  have go : ∀ k s pc, Reachable im e [e] s → (s.pc-im.base)/4 = pc →
      p.start ≤ pc → pc < limit p im.code →
      (im.code[pc]?.any debit = true → 0 < (s.x .x15).toNat) →
      credit p r pc s * im.code.size + (im.code.size - rank pc) ≤ k →
      ReturnsWithin im e (k*unit) s := by
    intro k
    induction k with
    | zero =>
      intro s pc _ _ lo hi _ budget
      have chk := all pc ⟨pc-p.start,by omega,by omega⟩
      cases eq : im.code[pc]? with
      | none => simp [eq] at chk
      | some i =>
        simp only [eq,Option.any_some,checkAt,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at chk
        have : rank pc < im.code.size := chk.elim
          (fun h => h.1.1) (fun h => h.2.2.2.2.1)
        omega
    | succ k ih =>
      intro s pc reach pos lo hi positive budget
      obtain ⟨_,_,_,_,i,fi,_,ret,progress⟩ := safe _ _ _ reach
      obtain ⟨hp,word⟩ := pc_of_fetch layout.1 fi
      rw [pos] at hp word
      have chk := all pc ⟨pc-p.start,by omega,by omega⟩
      simp only [word,Option.any_some,Bool.or_eq_true_iff] at chk
      rw [Nat.succ_mul]
      rcases chk with chk | call
      case inr =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at call
        obtain ⟨call,low,high,inc,bound,nd⟩ := call
        obtain ⟨name,t,v,m,rfl,st,child,lt,back,dst,keep⟩ := runs reach fi hp (fits hi) call
        have next : credit p r (pc+1) (resume v) * im.code.size +
            (im.code.size - rank (pc+1)) ≤ k := by
          change rank pc < rank (pc+1) at inc
          change rank pc < im.code.size at bound
          simp only [credit,ite_eq_right (Nat.ne_of_gt low),ite_eq_right (show pc+1 ≠ p.start by omega),keep] at budget ⊢
          omega
        obtain ⟨u,run⟩ := ih _ _ back dst (by omega) high (fun d => (nd d).elim) next
        exact ⟨u,.call fi st child run (by omega)⟩
      simp only [checkAt,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at chk
      obtain ⟨⟨bound,op⟩,edges⟩ := chk
      change rank pc < im.code.size at bound
      by_cases nr : i = .ret
      · subst i
        exact ⟨s,.ret fi (ret rfl) rfl (by omega)⟩
      have nc : ∀ n, i ≠ .bl n := by rintro n rfl; split at op <;> contradiction
      obtain ⟨t,st,hbr⟩ := progress.resolve_right (by rintro ⟨_,rfl⟩; split at op <;> contradiction)
      rw [word] at positive
      obtain ⟨edge,le,lt⟩ := fuel_step (p := p) (r := r) hp op positive nr st (by simpa [pos] using hbr)
      let dst := (t.pc-im.base)/4
      obtain ⟨⟨⟨low,high⟩,order⟩,guarded⟩ := edges _ edge
      suffices ReturnsWithin im e (k*unit) t by
        obtain ⟨u,run⟩ := this
        exact ⟨u,.next fi nr nc st run (by omega)⟩
      refine ih t dst (.next reach fi nr nc st) rfl (Nat.le_of_lt low) high ?_ ?_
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
      simp only [eq,Option.any_some,checkAt,Bool.or_eq_true,ite_true,Bool.and_eq_true] at chk
      have h := (chk.resolve_right (by
        intro h
        exact Nat.lt_irrefl _ (of_decide_eq_true h.2).1)).1.2
      unfold init at h
      split at h <;> simp_all only [Option.any_some,debit,Bool.false_eq_true,false_implies]
  · simp only [credit,ite_true,Nat.add_mul,Nat.one_mul]
    omega

end Fuel

/-- At module scope, safety is checked on the original bytes with the same
    ABI. The module pass checks fuel and array initialization together on
    the original policy, since the fuel move precedes the zero-fill. Only
    the independent safety and constant-time checks use this projection. -/
def safetyPolicy (p : Arm64Policy) : Arm64Policy :=
  {p with
    fuelReg := none, arrays := []
    targets := p.targets.map fun q => {q with fuelReg := none, arrays := []}}

theorem Entry.safetyPolicy {p im e} (he : Entry p im e) : Entry (Arm64.safetyPolicy p) im e := by
  refine ⟨he.pc,?_,he.stack,he.space,he.bounds,he.distinct,he.slices,he.args,he.ptrs,he.globals⟩
  intro q hq
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
  exact he.linked t ht

def checkArm64ModuleFuel (p : Arm64Policy) (code : Array Arm64Insn) :=
  match p.fuelReg with
  | none => true
  | some r => Fuel.moduleCheck p code r

def moduleStepBound (p : Arm64Policy) (size : Nat) := size * Fuel.scale size (Fuel.levels p p.stackBytes)

theorem arm64_bounded_calls_acyclic {p code r} (ok : checkArm64ModuleFuel p code = true)
    (fuel : p.fuelReg = some r) : WellFounded (Fuel.Callee p code) := by
  simp only [checkArm64ModuleFuel,fuel,Fuel.moduleCheck,Bool.and_eq_true] at ok
  exact Fuel.acyclic ok.1.1

theorem arm64_bounded_module_terminates {p : Arm64Policy} {im : Image} {e : State} {r : R}
    (safe : Safe im e) (checked : checkArm64ModuleFuel p im.code = true)
    (fuel : p.fuelReg = some r) (layout : Layout im) (he : Entry p im e) :
    ReturnsWithin im e (((e.read r).toNat + 1) * moduleStepBound p im.code.size) e := by
  simp only [checkArm64ModuleFuel,fuel,Fuel.moduleCheck,Bool.and_eq_true] at checked
  rw [moduleStepBound,← Nat.mul_assoc]
  exact Fuel.terminates safe (Fuel.positive ..)
    (Fuel.callRuns safe layout he checked.1.2 p.stackBytes) checked.2 layout he.pc

/-- Deterministic A64 execution reaches a clean RET within the stated
    instruction budget, including the prologue, epilogue and RET itself. -/
theorem arm64_bounded_fuel_terminates {p : Arm64Policy} {cert : Arm64Cert} {im : Image}
    {e : State} {r : R} (certified : arm64_certify p cert im.code = true)
    (fuel : p.fuelReg = some r) (wf : MemWF im) (layout : Layout im) (he : Entry p im e) :
    ReturnsWithin im e (((e.read r).toNat + 1) * im.code.size) e := by
  rw [← Nat.mul_one (((e.read r).toNat+1)*im.code.size)]
  refine Fuel.terminates (allow := fun _ => false) (arm64_certify_sound certified wf layout he)
    (by decide) (by intro _ _ _ _ _ _ _ _ _ h; contradiction) ?_ layout he.pc
  simp only [arm64_certify,checkProc,checkArm64Fuel,fuel,Bool.and_eq_true] at certified
  simpa [Fuel.rootCheck,Fuel.pcs,Fuel.check] using certified.1.1.1.1

end MallowCert.Arm64
