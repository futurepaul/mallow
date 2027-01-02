import MallowCert.X86.Bounds
import MallowCert.X86.Transfer

/-! Integer arithmetic, bit operations and relational facts. -/
namespace MallowCert

def aluRegIv (w : Width) : Interval :=
  match w with | .w32 => Interval.u32Any | _ => Interval.full

def aluRegTnum (op : AluOp) (w : Width) (tnDst tnSrc : Tnum) : Tnum :=
  match op with
  | .and => tnDst.andBits tnSrc w
  | .or  => tnDst.orBits tnSrc w
  | .xor => tnDst.xorBits tnSrc w
  | .add => tnDst.addBits tnSrc w
  | .sub => tnDst.subBits tnSrc w
  | _    => match w with | .w32 => Tnum.u32Any | _ => Tnum.unknown

/-- Arithmetic and conditional moves can preserve pointer bits even when
    the result no longer identifies a region. -/
def RegCap.derived (a : RegCap) (b : RegCap := .scalar) : RegCap :=
  if a == .scalar && b == .scalar then .scalar else .rawPtr

theorem derived_valid {maxRid m env val a b} :
    CapValid maxRid m env val (RegCap.derived a b) := by
  unfold RegCap.derived
  split <;> trivial

theorem derived_valsLt {a b n} : (RegCap.derived a b).valsLt n = true := by
  unfold RegCap.derived
  split <;> rfl

/-- Two simultaneous register results. Conservatively forget flags and
    retain pointer taint from either input on both outputs. -/
def AbsState.writePair (a : AbsState) (l r src : Reg) : AbsState :=
  let cap := (a.regCaps l).derived (a.regCaps src)
  (a.writeFresh l .full .unknown cap false).writeFresh r .full .unknown cap false

theorem writePair_sound {maxRid globals s abs env} (l r src : Reg) (x y : BitVec 64) (f : Flags)
    (hwf : abs.wf = true) (hs : Satisfies maxRid globals s abs env) :
    ∃ env', Satisfies maxRid globals
      { s with pc := s.pc + 1, regs := (s.regs.set l x).set r y, flags := f }
      (abs.writePair l r src) env' := by
  let cap := (abs.regCaps l).derived (abs.regCaps src)
  have step := writeFresh_sound (dst := l) (cap := cap) (keepFlags := false) (newFlags := f)
    hwf hs (Interval.full_contains x) (Tnum.unknown_contains x) derived_valid (by simp)
  have mid : Satisfies maxRid globals { s with regs := s.regs.set l x, flags := f }
      (abs.writeFresh l .full .unknown cap false) _ := { step with }
  have wf := writeFresh_preserves_wf abs l .full .unknown false hwf (cap := cap) derived_valsLt
  exact ⟨_, writeFresh_sound (dst := r) (cap := cap) (keepFlags := false) (newFlags := f)
    wf mid (Interval.full_contains y) (Tnum.unknown_contains y) derived_valid (by simp)⟩

def AbsState.writeScalars (a : AbsState) (l r : Reg) : AbsState :=
  (a.writeFresh l .full .unknown .scalar false).writeFresh r .full .unknown .scalar false

theorem writeScalars_sound {maxRid globals s abs env} (l r : Reg) (pc' : Nat) (x y : BitVec 64) (f : Flags)
    (hwf : abs.wf = true) (hs : Satisfies maxRid globals s abs env) :
    ∃ env', Satisfies maxRid globals
      { s with pc := pc', regs := (s.regs.set l x).set r y, flags := f }
      (abs.writeScalars l r) env' := by
  have step := writeFresh_sound (dst := l) (cap := .scalar) (keepFlags := false) (newFlags := f)
    hwf hs (Interval.full_contains x) (Tnum.unknown_contains x) trivial (by simp)
  have mid : Satisfies maxRid globals { s with regs := s.regs.set l x, flags := f }
      (abs.writeFresh l .full .unknown .scalar false) _ := { step with }
  have wf := writeFresh_preserves_wf abs l .full .unknown false hwf (cap := .scalar) (by simp [RegCap.valsLt])
  have step2 := writeFresh_sound (dst := r) (cap := .scalar) (keepFlags := false) (newFlags := f)
    wf mid (Interval.full_contains y) (Tnum.unknown_contains y) trivial (by simp)
  exact ⟨_, { step2 with }⟩

def AbsState.divCap (a : AbsState) (divisor : Reg) : RegCap :=
  (a.regCaps .rax).derived ((a.regCaps .rdx).derived (a.regCaps divisor))

/-- For a limit plus an offset equal to the length, either order of the
    add operands may supply the offset. The strict comparison can be transitive. -/
def addBelowSum (a : AbsState) (x y : ValId) (se : SumEq) : Bool :=
  (x == se.b && checkSlack a y se.a 1) ||
  (y == se.b && checkSlack a x se.a 1)

theorem addBelowSum_sound {maxRid globals s a env x y se}
    (hs : Satisfies maxRid globals s a env) (hm : se ∈ a.sums)
    (h : addBelowSum a x y se = true) :
    (env x + env y).toNat + 1 ≤ (env se.sum).toNat := by
  apply add_below_sum
  have := hs.sums se hm
  simp only [addBelowSum, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> have := checkSlack_sound hs h <;> omega

def addScale (a : AbsState) (x y : ValId) (p : ScaledBy) : Option ScaledBy :=
  if p.scaled == x then
    some ⟨a.nextVal, p.idx, p.stride, p.extra + (a.getInterval y).hi.toNat⟩
  else none

theorem addScale_sound {maxRid globals s a env x y p q}
    (hwf : a.wf = true) (hs : Satisfies maxRid globals s a env) (hm : p ∈ a.scaledBy)
    (h : addScale a x y p = some q) :
    q.holds (fun k => if k == a.nextVal then env x + env y else env k) := by
  unfold addScale at h
  split at h
  · rename_i eq
    cases h
    simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    have lt := (hwf.1.1.2.1.2 p hm).2
    obtain ⟨k, hk, val⟩ := hs.scaledBy p hm
    rw [eq_of_beq eq] at val
    simp only [ScaledBy.holds, beq_self_eq_true, ↓reduceIte, env_upd_old lt]
    refine ⟨k + (env y).toNat, Nat.add_le_add hk (BitVec.le_def.mp (hs.getInterval_sound y).2), ?_⟩
    rw [BitVec.toNat_add, val, Nat.mod_add_mod, Nat.add_assoc]
  · cases h

/-- Include a loop guard such as k < nw when charging the maximum
    offset against a previously established gap. -/
private def addUpper (a : AbsState) (y : ValId) : Nat :=
  match a.diffs.find? (fun e => e.lhs == y) with
  | none => (a.getInterval y).hi.toNat
  | some e => min (a.getInterval y).hi.toNat ((a.getInterval e.rhs).hi.toNat - e.offset)

private theorem addUpper_sound {maxRid globals s a env} (hs : Satisfies maxRid globals s a env)
    (y : ValId) : (env y).toNat ≤ addUpper a y := by
  have hi := BitVec.le_def.mp (hs.getInterval_sound y).2
  unfold addUpper
  split
  · exact hi
  rename_i e eq
  have edge := hs.diffs e (List.mem_of_find?_eq_some eq)
  have same := List.find?_some eq
  have eqL : e.lhs = y := eq_of_beq same
  rw [DiffEdge.holds,eqL] at edge
  have := BitVec.le_def.mp (hs.getInterval_sound e.rhs).2
  omega

private def addEdges (a : AbsState) (x y : ValId) : List DiffEdge :=
  let hi := addUpper a y
  (if (a.getInterval x).hi.toNat + hi < 2^64 then [⟨x,a.nextVal,0⟩] else []) ++
  a.diffs.filterMap fun e =>
    if e.lhs == x && hi ≤ e.offset then some ⟨a.nextVal,e.rhs,e.offset-hi⟩ else none

private theorem addEdges_sound {maxRid globals s a env x y}
    (hwf : a.wf = true) (hs : Satisfies maxRid globals s a env) (lt : x < a.nextVal)
    {d : DiffEdge} (hd : d ∈ addEdges a x y) :
    d.holds (fun k => if k == a.nextVal then env x + env y else env k) := by
  have high := addUpper_sound hs y
  rcases List.mem_append.mp hd with hd | hd
  · split at hd <;> try contradiction
    cases List.mem_singleton.mp hd
    have := BitVec.le_def.mp (hs.getInterval_sound x).2
    simp only [DiffEdge.holds,env_upd_old lt,beq_self_eq_true,↓reduceIte,BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp hd
  split at eq <;> try contradiction
  rename_i ok
  cases eq
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  have edge := hs.diffs e he
  rw [DiffEdge.holds,ok.1] at edge
  simp only [AbsState.wf,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hwf
  have l := (hwf.1.1.1.2 e he).2
  simp only [DiffEdge.holds,env_upd_old l,beq_self_eq_true,↓reduceIte,BitVec.toNat_add]
  have := Nat.mod_le ((env x).toNat + (env y).toNat) (2^64)
  omega

/-- Compute abstract post-state for an ALU reg-reg op. -/
def stepAluRegAbs (abs : AbsState) (op : AluOp) (w : Width) (dst src : Reg) : AbsState :=
  let vDst := abs.regVals dst
  let vSrc := abs.regVals src
  let tnDst := abs.getTnum vDst
  let tnSrc := abs.getTnum vSrc
  if dst == src && (op == .xor || op == .sub) && (w == .w32 || w == .w64) then
    abs.writeFresh dst (Interval.singleton 0#64) (Tnum.const 0#64) .scalar false
  else
    let tn' := aluRegTnum op w tnDst tnSrc
    let iv' := if op == .add then (abs.getInterval vDst).addBits (abs.getInterval vSrc) w else aluRegIv w
    let base := abs.writeFresh dst iv' tn' ((abs.regCaps dst).derived (abs.regCaps src)) false
    if op == .sub && w == .w64 && checkSlack abs vSrc vDst 0 then
      { base with sums := ⟨abs.nextVal, vSrc, vDst⟩ :: base.sums,
                  diffs := ⟨abs.nextVal, vDst, (abs.getInterval vSrc).lo.toNat⟩ :: base.diffs }
    else if op == .add && w == .w64 then
      let extra : List DiffEdge := abs.sums.filterMap fun se =>
        if addBelowSum abs vDst vSrc se then some ⟨abs.nextVal, se.sum, 1⟩ else none
      { base with diffs := addEdges abs vDst vSrc ++ extra ++ base.diffs
                  scaledBy := abs.scaledBy.filterMap (addScale abs vDst vSrc) ++ base.scaledBy }
    else if op == .and && w == .w64 then
      { base with diffs := ⟨abs.nextVal, vSrc, 0⟩ :: ⟨abs.nextVal, vDst, 0⟩ :: base.diffs }
    else
      base

def aluImmIv (op : AluOp) (w : Width) (ivDst : Interval) (k : BitVec 64) : Interval :=
  match op with
  | .and => ivDst.andMaskBits k w
  | .shr => ivDst.shrConstBits k w
  | .shl => ivDst.shlConstBits k w
  | .add => ivDst.addConstBits k w
  | .sub => ivDst.subConstBits k w
  | _    => match w with | .w32 => Interval.u32Any | _ => Interval.full

def aluImmTnum (op : AluOp) (w : Width) (tnDst : Tnum) (k : BitVec 64) : Tnum :=
  match op with
  | .and => tnDst.andBits (Tnum.const k) w
  | .or  => tnDst.orBits (Tnum.const k) w
  | .xor => tnDst.xorBits (Tnum.const k) w
  | .add => tnDst.addBits (Tnum.const k) w
  | .sub => tnDst.subBits (Tnum.const k) w
  | .shl => tnDst.shlConstBits k w
  | .shr => tnDst.shrConstBits k w
  | .sar => match w with | .w32 => Tnum.u32Any | _ => Tnum.unknown

/-- Only full-width products retain the relation to the original index. -/
def recordScale (a post : AbsState) (src : Reg) (stride : Nat) : AbsState :=
  { post with scaledBy := ⟨a.nextVal, a.regVals src, stride, 0⟩ :: post.scaledBy }

theorem recordScale_sound {maxRid globals s a env s' post v src stride}
    (hwf : a.wf = true) (hs : Satisfies maxRid globals s a env)
    (hp : Satisfies maxRid globals s' post (fun k => if k == a.nextVal then v else env k))
    (hm : v.toNat = (s.regs.get src).toNat * stride % 2^64) :
    Satisfies maxRid globals s' (recordScale a post src stride)
      (fun k => if k == a.nextVal then v else env k) := by
  refine { hp with scaledBy := fun p h => ?_ }
  rcases List.mem_cons.mp h with rfl | h
  · simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    have lt := (hwf.1.1.1.1.1.1 src (Reg.mem_all src)).1
    simp only [ScaledBy.holds, beq_self_eq_true, ↓reduceIte, env_upd_old lt]
    exact ⟨0, Nat.le_refl _, by simpa [hs.regVals src] using hm⟩
  · exact hp.scaledBy p h

/-- For a slice length, the capacity contract rules out overflow of
    len*stride. A lower guard on len therefore justifies byte subtraction. -/
private def productFloor (a : AbsState) (v n : Nat) : Bool :=
  a.scaledBy.any fun p => p.scaled == v && p.extra == 0 &&
    n ≤ (a.getInterval p.idx).lo.toNat * p.stride && Reg.all.any fun r =>
      match a.regCaps r with
      | .sliceRegion _ len es .. => p.idx == len && p.stride == es
      | _ => false

private theorem productFloor_sound {maxRid globals s a env v n}
    (hs : Satisfies maxRid globals s a env) (ok : productFloor a v n = true) :
    n ≤ (env v).toNat := by
  simp only [productFloor,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨p,hp,⟨⟨rfl,hz⟩,low⟩,r,_,matchCap⟩ := ok
  have cap := hs.regCaps r
  split at matchCap <;> try contradiction
  rename_i rid len es wr gd eq
  simp only [Bool.and_eq_true,beq_iff_eq] at matchCap
  rw [eq,CapValid] at cap
  obtain ⟨_,_,_,region,_,_,_,size,nowrap,_⟩ := cap
  rw [← matchCap.1,← matchCap.2] at size
  have := region.len_le_span
  obtain ⟨k,hk,val⟩ := hs.scaledBy p hp
  rw [val,Nat.mod_eq_of_lt (by omega)]
  have := Nat.mul_le_mul_right p.stride (BitVec.le_def.mp (hs.getInterval_sound p.idx).1)
  omega

/-- Compute abstract post-state for an ALU reg-imm op. -/
def stepAluImmAbs (abs : AbsState) (op : AluOp) (w : Width) (dst : Reg) (imm : Int) : AbsState :=
  let vDst := abs.regVals dst
  let ivDst := abs.getInterval vDst
  let tnDst := abs.getTnum vDst
  let k := BitVec.ofInt 64 imm
  let iv' := aluImmIv op w ivDst k
  let tn' := aluImmTnum op w tnDst k
  let base := abs.writeFresh dst iv' tn' (abs.regCaps dst).derived false
  -- Propagate difference slack across `add dst, k` (`dst + k ≤ rhs` -> `dst' + (slack - k) ≤ rhs`)!
  if op == .add && w == .w64 && imm ≥ 0 then
    let kNat := k.toNat
    let newDiffs := abs.diffs.filterMap (fun e =>
      if e.lhs == vDst && e.offset ≥ kNat then some ⟨abs.nextVal, e.rhs, e.offset - kNat⟩
      else none)
    let post := { base with diffs := newDiffs ++ base.diffs }
    if ivDst.hi.toNat + kNat < 2^64 ∨ abs.diffs.any (fun e => e.lhs == vDst && decide (kNat ≤ e.offset)) = true then
      { post with diffs := ⟨vDst, abs.nextVal, kNat⟩ :: post.diffs
                  intervals := (abs.nextVal, ⟨if ivDst.lo ≤ iv'.lo then iv'.lo else ivDst.lo, iv'.hi⟩) :: post.intervals }
    else post
  else if op == .shl && w == .w64 then
    recordScale abs base dst (2 ^ (k &&& 63#64).toNat)
  else if op == .sub && w == .w64 && (decide (k ≤ ivDst.lo) || productFloor abs vDst k.toNat) then
    { base with diffs := ⟨abs.nextVal, vDst, k.toNat⟩ :: base.diffs }
  else
    base

/-- Helper for `stepAluRegAbs` soundness. -/
theorem stepAluRegAbs_sound {maxRid globals s abs env op w dst src}
    {fl : Flags} (hwf : abs.wf = true) (hs : Satisfies maxRid globals s abs env) :
    let v' := evalAlu op w (s.regs.get dst) (s.regs.get src)
    let env' := fun k => if k == abs.nextVal then v' else env k
    Satisfies maxRid globals
      { s with pc := s.pc + 1, regs := s.regs.set dst v', flags := fl }
      (stepAluRegAbs abs op w dst src) env' := by
  intro v' env'
  unfold stepAluRegAbs
  split
  · rename_i hzero
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hzero
    rcases hzero with ⟨⟨hdst, hop⟩, hw⟩
    subst hdst
    have hv0 : v' = 0#64 := by
      dsimp only [v']
      rcases hop with rfl | rfl
      · exact evalAlu_xor_self_zero w _ hw
      · exact evalAlu_sub_self_zero w _ hw
    simp only [env', hv0]
    exact writeFresh_sound (dst := dst) (newVal := 0#64) (cap := .scalar) (keepFlags := false) (newFlags := fl)
      hwf hs (Interval.singleton_contains 0#64) (Tnum.const_contains 0#64) trivial (by intro h; cases h)
  · have htn_src := hs.getTnum_sound (abs.regVals src)
    have htn_dst := hs.getTnum_sound (abs.regVals dst)
    rw [← hs.regVals src] at htn_src
    rw [← hs.regVals dst] at htn_dst
    have hiv_sound : (if op == .add then (abs.getInterval (abs.regVals dst)).addBits (abs.getInterval (abs.regVals src)) w else aluRegIv w).contains v' := by
      split
      · rename_i hadd
        have hop : op = .add := eq_of_beq hadd
        subst hop
        have hiv_dst := hs.getInterval_sound (abs.regVals dst)
        have hiv_src := hs.getInterval_sound (abs.regVals src)
        rw [← hs.regVals dst] at hiv_dst
        rw [← hs.regVals src] at hiv_src
        exact Interval.addBits_sound w hiv_dst hiv_src
      · dsimp only [v', aluRegIv]
        cases w
        · exact Interval.full_contains _
        · exact Interval.full_contains _
        · unfold evalAlu; exact (writeBits_w32_u32Any _ _).1
        · exact Interval.full_contains _
    have htn_sound : (aluRegTnum op w (abs.getTnum (abs.regVals dst)) (abs.getTnum (abs.regVals src))).contains v' := by
      dsimp only [v', aluRegTnum]
      cases op with
      | and => exact Tnum.andBits_sound w htn_dst htn_src
      | or  => exact Tnum.orBits_sound w htn_dst htn_src
      | xor => exact Tnum.xorBits_sound w htn_dst htn_src
      | add => exact Tnum.addBits_sound w (Tnum.wf_of_contains htn_dst) (Tnum.wf_of_contains htn_src) htn_dst htn_src
      | sub => exact Tnum.subBits_sound w (Tnum.wf_of_contains htn_dst) (Tnum.wf_of_contains htn_src) htn_dst htn_src
      | shl | shr | sar =>
          cases w
          · exact Tnum.unknown_contains _
          · exact Tnum.unknown_contains _
          · unfold evalAlu; exact (writeBits_w32_u32Any _ _).2
          · exact Tnum.unknown_contains _
    have hbase := writeFresh_sound (dst := dst) (newVal := v')
      (cap := (abs.regCaps dst).derived (abs.regCaps src)) (keepFlags := false) (newFlags := fl)
      hwf hs hiv_sound htn_sound derived_valid (by intro h; cases h)
    dsimp only
    split
    · rename_i hsub
      simp only [Bool.and_eq_true, beq_iff_eq] at hsub
      rcases hsub with ⟨⟨rfl, rfl⟩, hdiff⟩
      have hle := checkSlack_sound hs hdiff
      have hsrc_lt : abs.regVals src < abs.nextVal := by
        unfold AbsState.wf at hwf; simp only [Bool.and_eq_true] at hwf
        have hr := (List.all_eq_true.mp hwf.1.1.1.1.1.1) src (Reg.mem_all src)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; exact hr.1
      have hdst_lt : abs.regVals dst < abs.nextVal := by
        unfold AbsState.wf at hwf; simp only [Bool.and_eq_true] at hwf
        have hr := (List.all_eq_true.mp hwf.1.1.1.1.1.1) dst (Reg.mem_all dst)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; exact hr.1
      have sum : (env' (abs.regVals src)).toNat + (env' abs.nextVal).toNat =
          (env' (abs.regVals dst)).toNat := by
        dsimp only [env']
        rw [env_upd_old hsrc_lt, env_upd_old hdst_lt]
        simp only [beq_self_eq_true, ↓reduceIte]
        dsimp only [v', evalAlu, writeBits]
        rw [readBits_w64, readBits_w64, hs.regVals dst, hs.regVals src,
            BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
        omega
      refine { hbase with sums := fun se hse => ?_, diffs := fun e he => ?_ }
      · rcases List.mem_cons.mp he with rfl | hmem
        · change (env' abs.nextVal).toNat + (abs.getInterval (abs.regVals src)).lo.toNat ≤
            (env' (abs.regVals dst)).toNat
          have hlo := BitVec.le_def.mp (hs.getInterval_sound (abs.regVals src)).1
          have heq : env' (abs.regVals src) = env (abs.regVals src) := env_upd_old hsrc_lt
          rw [heq] at sum
          omega
        · exact hbase.diffs e hmem
      · rcases List.mem_cons.mp hse with rfl | hmem
        · exact (Nat.add_comm _ _).trans sum
        · exact hbase.sums se hmem
    · split
      · rename_i hadd
        simp only [Bool.and_eq_true, beq_iff_eq] at hadd
        rcases hadd with ⟨rfl, rfl⟩
        refine { hbase with scaledBy := fun p hp => ?_, diffs := fun e he => ?_ }
        · rcases List.mem_append.mp he with hnew | hold
          · rcases List.mem_append.mp hnew with hd | hnew
            · have lt : abs.regVals dst < abs.nextVal := by
                simp only [AbsState.wf,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hwf
                exact (hwf.1.1.1.1.1.1 dst (Reg.mem_all dst)).1
              dsimp only [env',v',evalAlu,writeBits]
              rw [readBits_w64,readBits_w64,hs.regVals dst,hs.regVals src]
              exact addEdges_sound hwf hs lt hd
            obtain ⟨se, hm, heq⟩ := List.mem_filterMap.mp hnew
            split at heq
            · rename_i h
              cases heq
              simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
              have lt := (hwf.1.1.2.1.1 se hm).2
              simp only [DiffEdge.holds, env', beq_self_eq_true, ↓reduceIte, env_upd_old lt]
              dsimp only [v', evalAlu, writeBits]
              rw [readBits_w64, readBits_w64, hs.regVals dst, hs.regVals src]
              exact addBelowSum_sound hs hm h
            · cases heq
          · exact hbase.diffs e hold
        · rcases List.mem_append.mp hp with hnew | hold
          · obtain ⟨q, hq, eq⟩ := List.mem_filterMap.mp hnew
            dsimp only [env', v', evalAlu, writeBits]
            rw [readBits_w64, readBits_w64, hs.regVals dst, hs.regVals src]
            exact addScale_sound hwf hs hq eq
          · exact hbase.scaledBy p hold
      · split
        · rename_i h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
          have lt := fun r => (hwf.1.1.1.1.1.1 r (Reg.mem_all r)).1
          refine { hbase with diffs := fun e he => ?_ }
          rcases List.mem_cons.mp he with rfl | he
          · simp only [DiffEdge.holds, env', beq_self_eq_true, ↓reduceIte, env_upd_old (lt src),
              v', evalAlu, writeBits, readBits_w64, ← hs.regVals src, Nat.add_zero, BitVec.toNat_and]
            exact Nat.and_le_right
          rcases List.mem_cons.mp he with rfl | hold
          · simp only [DiffEdge.holds, env', beq_self_eq_true, ↓reduceIte, env_upd_old (lt dst),
              v', evalAlu, writeBits, readBits_w64, ← hs.regVals dst, Nat.add_zero, BitVec.toNat_and]
            exact Nat.and_le_left
          exact hbase.diffs e hold
        · exact hbase

/-- Helper for `stepAluImmAbs` soundness. -/
theorem stepAluImmAbs_sound {maxRid globals s abs env op w dst imm}
    {fl : Flags} (hwf : abs.wf = true) (hs : Satisfies maxRid globals s abs env) :
    let v' := evalAlu op w (s.regs.get dst) (BitVec.ofInt 64 imm)
    let env' := fun k => if k == abs.nextVal then v' else env k
    Satisfies maxRid globals
      { s with pc := s.pc + 1, regs := s.regs.set dst v', flags := fl }
      (stepAluImmAbs abs op w dst imm) env' := by
  intro v' env'
  unfold stepAluImmAbs
  have hiv_dst := hs.getInterval_sound (abs.regVals dst)
  have htn_dst := hs.getTnum_sound (abs.regVals dst)
  rw [← hs.regVals dst] at hiv_dst htn_dst
  let k := BitVec.ofInt 64 imm
  have htn_k : (Tnum.const k).contains k := Tnum.const_contains k
  have hiv_sound : (aluImmIv op w (abs.getInterval (abs.regVals dst)) k).contains v' := by
    dsimp only [v', k, aluImmIv]
    cases op with
    | and => exact Interval.andMaskBits_sound w hiv_dst
    | shr => exact Interval.shrConstBits_sound k w hiv_dst
    | shl => exact Interval.shlConstBits_sound k w hiv_dst
    | add => exact Interval.addConstBits_sound w hiv_dst
    | sub => exact Interval.subConstBits_sound w hiv_dst
    | or | xor | sar =>
        cases w
        · exact Interval.full_contains _
        · exact Interval.full_contains _
        · unfold evalAlu; exact (writeBits_w32_u32Any _ _).1
        · exact Interval.full_contains _
  have htn_sound : (aluImmTnum op w (abs.getTnum (abs.regVals dst)) k).contains v' := by
    dsimp only [v', k, aluImmTnum]
    cases op with
    | and => exact Tnum.andBits_sound w htn_dst htn_k
    | or  => exact Tnum.orBits_sound w htn_dst htn_k
    | xor => exact Tnum.xorBits_sound w htn_dst htn_k
    | add => exact Tnum.addBits_sound w (Tnum.wf_of_contains htn_dst) (Tnum.wf_of_contains htn_k) htn_dst htn_k
    | sub => exact Tnum.subBits_sound w (Tnum.wf_of_contains htn_dst) (Tnum.wf_of_contains htn_k) htn_dst htn_k
    | shl => exact Tnum.shlConstBits_sound k w htn_dst
    | shr => exact Tnum.shrConstBits_sound k w htn_dst
    | sar =>
        cases w
        · exact Tnum.unknown_contains _
        · exact Tnum.unknown_contains _
        · unfold evalAlu; exact (writeBits_w32_u32Any _ _).2
        · exact Tnum.unknown_contains _
  have hbase := writeFresh_sound (dst := dst) (newVal := v')
    (cap := (abs.regCaps dst).derived) (keepFlags := false) (newFlags := fl)
    hwf hs hiv_sound htn_sound derived_valid (by intro h; cases h)
  dsimp only
  split
  · rename_i hadd
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hadd
    rcases hadd with ⟨⟨rfl, rfl⟩, _⟩
    let post := { abs.writeFresh dst (aluImmIv .add .w64 (abs.getInterval (abs.regVals dst)) k)
        (aluImmTnum .add .w64 (abs.getTnum (abs.regVals dst)) k) (abs.regCaps dst).derived false with
      diffs := abs.diffs.filterMap (fun (e : DiffEdge) =>
        if e.lhs == abs.regVals dst && e.offset ≥ k.toNat then some (DiffEdge.mk abs.nextVal e.rhs (e.offset - k.toNat))
        else none) ++ abs.diffs }
    have hp : Satisfies maxRid globals { s with pc := s.pc + 1, regs := s.regs.set dst v', flags := fl } post env' := by
      refine { hbase with diffs := fun e he => ?_ }
      rcases List.mem_append.mp he with hnew | hold
      · rw [List.mem_filterMap] at hnew
        rcases hnew with ⟨e0, he0mem, hsome⟩
        split at hsome
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨hlhs, hoff⟩
          cases hsome
          have he0 := hs.diffs e0 he0mem
          unfold DiffEdge.holds at he0 ⊢
          have hrhs_lt : e0.rhs < abs.nextVal := by
            unfold AbsState.wf at hwf; simp only [Bool.and_eq_true] at hwf
            have hd := (List.all_eq_true.mp hwf.1.1.1.2) e0 he0mem
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.2
          dsimp only [env']
          rw [env_upd_old hrhs_lt]
          simp only [beq_self_eq_true, ↓reduceIte]
          dsimp only [v', evalAlu, writeBits]
          rw [readBits_w64, readBits_w64, hs.regVals dst]
          rw [hlhs] at he0
          have hrhs_lt64 : (env e0.rhs).toNat < 2^64 := (env e0.rhs).isLt
          dsimp only [k] at hoff ⊢
          have hadd_nat : (env (abs.regVals dst) + BitVec.ofInt 64 imm).toNat = (env (abs.regVals dst)).toNat + (BitVec.ofInt 64 imm).toNat := by
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
          omega
        · cases hsome
      · exact hbase.diffs e hold
    split
    · rename_i ok
      have fits : (env (abs.regVals dst)).toNat + k.toNat < 2^64 := by
        rcases ok with small | ok
        · have hi := BitVec.le_def.mp (hs.getInterval_sound (abs.regVals dst)).2
          dsimp only [k]
          omega
        obtain ⟨e, hm, h⟩ := List.any_eq_true.mp ok
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        have edge := hs.diffs e hm
        unfold DiffEdge.holds at edge
        rw [h.1] at edge
        have := (env e.rhs).isLt
        dsimp only [k]
        omega
      simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
      have lt := (hwf.1.1.1.1.1.1 dst (Reg.mem_all dst)).1
      have eq : v'.toNat = (env (abs.regVals dst)).toNat + k.toNat := by
        dsimp only [v', evalAlu, writeBits, k]
        rw [readBits_w64, readBits_w64, hs.regVals dst, BitVec.toNat_add, Nat.mod_eq_of_lt fits]
      refine { hp with diffs := fun d hd => ?_, intervals := fun p hp' => ?_ }
      · rcases List.mem_cons.mp hp' with rfl | hp'
        · simp only [env', beq_self_eq_true, ↓reduceIte]
          refine ⟨?_, hiv_sound.2⟩
          split
          · exact hiv_sound.1
          rw [BitVec.le_def, eq, ← hs.regVals dst]
          exact Nat.le_trans (BitVec.le_def.mp hiv_dst.1) (Nat.le_add_right _ _)
        · exact hp.intervals p hp'
      · rcases List.mem_cons.mp hd with rfl | hd
        · simp only [DiffEdge.holds, env', beq_self_eq_true, ↓reduceIte, env_upd_old lt]
          exact Nat.le_of_eq eq.symm
        · exact hp.diffs d hd
    · exact hp
  · split
    · rename_i hshl
      simp only [Bool.and_eq_true, beq_iff_eq] at hshl
      rcases hshl with ⟨rfl, rfl⟩
      apply recordScale_sound hwf hs hbase
      dsimp only [v', evalAlu, writeBits]
      rw [readBits_w64, readBits_w64, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    · split
      · rename_i hsub
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hsub
        rcases hsub with ⟨⟨rfl, rfl⟩, hle⟩
        refine { hbase with diffs := fun e he => ?_ }
        rcases List.mem_cons.mp he with rfl | hold
        · simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
          have lt := (hwf.1.1.1.1.1.1 dst (Reg.mem_all dst)).1
          simp only [DiffEdge.holds, env', beq_self_eq_true, ↓reduceIte, env_upd_old lt]
          dsimp only [v', evalAlu, writeBits]
          have hk : BitVec.ofInt 64 imm ≤ s.regs.get dst := by
            rcases hle with hle | hle
            · exact BitVec.le_trans hle hiv_dst.1
            rw [hs.regVals dst,BitVec.le_def]
            exact productFloor_sound hs hle
          rw [readBits_w64, readBits_w64, BitVec.toNat_sub_of_le hk, ← hs.regVals dst]
          have := BitVec.le_def.mp hk
          omega
        · exact hbase.diffs e hold
      · exact hbase

end MallowCert
