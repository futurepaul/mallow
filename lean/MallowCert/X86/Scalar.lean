import MallowCert.X86.Alu

/-! Scalar operands, conditional moves, extensions, division and return bounds. -/
namespace MallowCert

def movzxRegIv (abs : AbsState) (dstW srcW : Width) (src : Reg) : Interval :=
  if dstW == .w32 || dstW == .w64 then
    match srcW with
    | .w8 => Interval.u8Any | .w16 => Interval.u16Any
    | .w32 => Interval.u32Any
    | .w64 => if dstW == .w64 then abs.getInterval (abs.regVals src) else Interval.u32Any
  else Interval.full

def movzxRegTnum (abs : AbsState) (dstW srcW : Width) (src : Reg) : Tnum :=
  if dstW == .w32 || dstW == .w64 then
    match srcW with
    | .w8 => Tnum.u8Any | .w16 => Tnum.u16Any
    | .w32 => Tnum.u32Any
    | .w64 => if dstW == .w64 then abs.getTnum (abs.regVals src) else Tnum.u32Any
  else Tnum.unknown

def movzxMemIv (dstW memW : Width) : Interval :=
  if dstW == .w32 || dstW == .w64 then
    match memW with
    | .w8 => Interval.u8Any | .w16 => Interval.u16Any
    | .w32 => Interval.u32Any | .w64 => Interval.full
  else Interval.full

def movzxMemTnum (dstW memW : Width) : Tnum :=
  if dstW == .w32 || dstW == .w64 then
    match memW with
    | .w8 => Tnum.u8Any | .w16 => Tnum.u16Any
    | .w32 => Tnum.u32Any | .w64 => Tnum.unknown
  else Tnum.unknown

def checkScalar (maxRid : Nat) (globals : List GlobalSpec) (a : AbsState) : ScalarSrc → Bool
  | .reg _ r => r != .rsp
  | .mem m => checkMemAccess maxRid globals a m false

theorem readScalar_sound {maxRid globals s a env src}
    (hs : Satisfies maxRid globals s a env) (h : checkScalar maxRid globals a src = true) :
    ∃ v, readScalar s maxRid src = some v := by
  cases src with
  | reg => exact ⟨_, rfl⟩
  | mem m =>
    have hf := checkMemAccess_sound (memOp := m) (isWrite := false) hs h
    cases hr : findValidRegion s.mem (evalMemAddr s.regs s.mem m) m.width.bytes false maxRid with
    | none => simp [hr] at hf
    | some pr => simp [readScalar, hr]

def scanNonZero (a : AbsState) : ScalarSrc → Bool
  | .mem _ => false
  | .reg w r =>
    let iv := a.getInterval (a.regVals r)
    iv.fitsInBits w && decide (0#64 < iv.lo)

theorem scanNonZero_sound {maxRid globals s a env src v}
    (hs : Satisfies maxRid globals s a env) (h : scanNonZero a src = true)
    (hr : readScalar s maxRid src = some v) : v ≠ 0#64 := by
  cases src with
  | mem => cases h
  | reg w r =>
    simp only [scanNonZero, Interval.fitsInBits, Bool.and_eq_true, decide_eq_true_eq] at h
    have iv := hs.getInterval_sound (a.regVals r)
    simp only [readScalar, Option.some.injEq, hs.regVals r,
      readBits_eq_of_le_mask (BitVec.le_trans iv.2 h.1)] at hr
    rw [← hr]
    intro hz
    have hlo := iv.1
    rw [hz] at hlo
    exact (Nat.not_lt_of_le (BitVec.le_def.mp hlo)) (BitVec.lt_def.mp h.2)

theorem scalarWrite_sound (w : Width) (old x : BitVec 64) :
    (aluRegIv w).contains (writeBits w old x) ∧
    (if w == .w32 then Tnum.u32Any else Tnum.unknown).contains (writeBits w old x) := by
  cases w <;> first
    | exact writeBits_w32_u32Any _ _
    | exact ⟨Interval.full_contains _, Tnum.unknown_contains _⟩

theorem countResult_sound (op : CountOp) (w : Width) (old x : BitVec 64)
    (hw : w = .w32 ∨ w = .w64) :
    let v := writeBits w old (BitVec.ofNat 64 (countBits op w x))
    (countInterval op w).contains v ∧ Tnum.u8Any.contains v := by
  have ⟨hiv, hv⟩ := countValue_le op w x
  refine ⟨?_, (le_u8_contains w old _ hw hv).2⟩
  rcases hw with rfl | rfl
  · change (countInterval op .w32).contains (readBits .w32 _)
    rw [readBits_eq_of_le_mask (BitVec.le_trans hv (by decide : 0xff#64 ≤ Width.w32.mask64))]
    exact hiv
  · exact hiv

/-- Candidate bounds substitute the fresh result for the selected input.
    Try weak order too, since a strict comparison can become equality on
    the other arm of min/max. Only facts checked on both arms survive. -/
def cmovCandidates (a : AbsState) (v fresh : ValId) : List DiffEdge :=
  a.diffs.flatMap fun e =>
    let candidates (l r : ValId) : List DiffEdge :=
      if e.offset = 0 then [⟨l, r, 0⟩] else [⟨l, r, e.offset⟩, ⟨l, r, 0⟩]
    if e.lhs = v then candidates fresh e.rhs
    else if e.rhs = v then candidates e.lhs fresh
    else []

def cmovCheck (a : AbsState) (w : Width) (v fresh : ValId) (e : DiffEdge) : Bool :=
  let sub := fun k => if k == fresh then v else k
  let l := sub e.lhs
  let r := sub e.rhs
  (w == .w64 || (w == .w32 && (a.getInterval v).fitsInBits w)) &&
    (decide ((a.getInterval l).hi.toNat + e.offset ≤ (a.getInterval r).lo.toNat) ||
      proveDiffLe l r e.offset a.diffs)

theorem cmovCheck_sound {maxRid globals s a env w v fresh e} (old : BitVec 64)
    (hs : Satisfies maxRid globals s a env) (h : cmovCheck a w v fresh e = true) :
    e.holds (fun k => if k == fresh then writeBits w old (env v) else env k) := by
  simp only [cmovCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hv : writeBits w old (env v) = env v := by
    rcases h.1 with rfl | ⟨rfl, fits⟩
    · rfl
    · exact readBits_eq_of_le_mask (w := .w32)
        (BitVec.le_trans (hs.getInterval_sound _).2 (of_decide_eq_true fits))
  rw [hv]
  have sub (k : ValId) : (if k == fresh then env v else env k) =
      env (if k = fresh then v else k) := by by_cases hk : k = fresh <;> simp [hk]
  simp only [DiffEdge.holds, sub]
  rcases h.2 with hi | hd
  · exact Nat.le_trans (Nat.add_le_add_right (BitVec.le_def.mp (hs.getInterval_sound _).2) _)
      (Nat.le_trans hi (BitVec.le_def.mp (hs.getInterval_sound _).1))
  · exact proveDiffLe_sound env _ _ _ _ hs.diffs hd

def cmovPost (a : AbsState) (w : Width) (c : Cond) (dst src : Reg) (base : AbsState) : AbsState :=
  let t := refineCond a c true
  let f := refineCond a c false
  let x := a.regVals src
  let y := a.regVals dst
  let n := a.nextVal
  let candidates := cmovCandidates t x n ++ cmovCandidates f y n
  let common := candidates.filter fun e => cmovCheck t w x n e && cmovCheck f w y n e
  let sx := w == .w64 && a.sext32.contains x && a.sext32.contains y
  { base with
    diffs := common ++ base.diffs,
    sext32 := if sx then n :: base.sext32 else base.sext32 }

theorem cmovPost_sound {maxRid globals s a env w c dst src base}
    (hs : Satisfies maxRid globals s a env) :
    let v := writeBits w (s.regs.get dst) (if evalCond c s.flags then s.regs.get src else s.regs.get dst)
    let s' := { s with pc := s.pc+1, regs := s.regs.set dst v }
    let env' := fun k => if k == a.nextVal then v else env k
    Satisfies maxRid globals s' base env' →
    Satisfies maxRid globals s' (cmovPost a w c dst src base) env' := by
  intro v s' env' hb
  refine { hb with sext32 := ?sxProof, diffs := fun e he => ?_ }
  case sxProof =>
    intro k hk
    simp only [cmovPost] at hk
    split at hk
    · rename_i sx
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at sx
      rcases List.mem_cons.mp hk with rfl | old
      · simp only [env', beq_self_eq_true, ↓reduceIte, v, sx.1.1, writeBits, hs.regVals]
        split
        · exact hs.sext32 _ sx.1.2
        · exact hs.sext32 _ sx.2
      · exact hb.sext32 _ old
    · exact hb.sext32 _ hk
  simp only [cmovPost, List.mem_append, List.mem_filter, Bool.and_eq_true] at he
  rcases he with ⟨_, ht, hf⟩ | he
  · cases hc : evalCond c s.flags
    · simp only [env', v, hc, Bool.false_eq_true, ↓reduceIte, hs.regVals dst]
      exact cmovCheck_sound _ (refineCond_sound hs hc) hf
    · simp only [env', v, hc, ↓reduceIte, hs.regVals src]
      exact cmovCheck_sound _ (refineCond_sound hs hc) ht
  · exact hb.diffs e he

theorem trunc32_le (v : BitVec 64) : (v &&& 0xffffffff#64) ≤ v := by
  rw [BitVec.le_def, BitVec.toNat_and]
  exact Nat.and_le_left

/-- The edge points at the old source ID, even for an in-place mov. -/
def truncPost (a : AbsState) (w : Width) (src : Reg) (post : AbsState) : AbsState :=
  if w == .w32 && a.regCaps src == .scalar then
    { post with diffs := ⟨a.nextVal, a.regVals src, 0⟩ :: post.diffs }
  else post

theorem truncPost_sound {maxRid globals s a env w dst src post}
    (hwf : a.wf = true) (hs : Satisfies maxRid globals s a env) :
    let v := writeBits w (s.regs.get dst) (s.regs.get src)
    let s' := { s with pc := s.pc+1, regs := s.regs.set dst v }
    let env' := fun k => if k == a.nextVal then v else env k
    Satisfies maxRid globals s' post env' →
    Satisfies maxRid globals s' (truncPost a w src post) env' := by
  intro v s' env' hb
  unfold truncPost
  split
  · next h =>
      refine { hb with diffs := fun e he => ?_ }
      rcases List.mem_cons.mp he with rfl | he
      · simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
        have old : env' (a.regVals src) = env (a.regVals src) :=
          env_upd_old (hwf.1.1.1.1.1.1 src (Reg.mem_all src)).1
        have fresh : env' a.nextVal = v := by simp [env']
        have hw : w = .w32 := eq_of_beq (Bool.and_eq_true_iff.mp h).1
        simp only [DiffEdge.holds, fresh, old, Nat.add_zero, v, hw, hs.regVals]
        exact BitVec.le_def.mp (trunc32_le _)
      · exact hb.diffs e he
  · exact hb

def Width.wide (w : Width) : Bool := w == .w32 || w == .w64

/-- Narrow registers are only read for stores, extensions, CL counts and
    CRC inputs. Keep partial-register semantics available to diff-exec. -/
def Insn.validWidths : Insn → Bool
  | .movReg w .. | .movImm w .. | .cmovReg _ w .. | .lea w .. | .aluImm _ w ..
  | .imulReg w .. | .imulImm w .. | .incDec _ w .. | .cmpReg w .. | .cmpImm w ..
  | .testReg w .. | .cqo w | .divU w .. | .divS w .. | .bswap w .. | .bzhi w .. | .shrx w .. | .shlx w .. | .sarx w ..
  | .adcReg _ w .. | .mul w .. | .xchg w ..
  | .neg w .. | .callerStackLoad w .. | .rotateCL _ w _ | .vecToGpr _ w _ => w.wide
  | .assertFact (.ltUnsigned x y) | .assertFact (.leUnsigned x y) => x.w.wide && y.w.wide
  | .assertFact (.ltConst x _) | .assertFact (.geConst x _)
  | .assertFact (.nonZero x) | .assertFact (.aligned x _) => x.w.wide
  | .movzxReg w sw .. | .movsxReg w sw .. => w.wide && decide (sw.bits < w.bits)
  | .movzxMem w _ m | .movsxMem w _ m => w.wide && decide (m.width.bits < w.bits)
  | .arrLoad w _ m => w.wide && decide (m.width.bits ≤ w.bits)
  | .loadMem w _ m => w.wide && w == m.width
  | .storeReg w m _ | .storeImm w m _ => w == m.width
  | .aluReg op w _ src => w.wide && (match op with
    | .shl | .shr | .sar => src == .rcx
    | .add | .sub | .and | .or | .xor => true)
  | .aluMem _ _ m | .cmpMem _ m _ => m.width.wide
  | .count _ _ src => src.width.wide
  | .maskedMove wr lane _ k z m =>
      k != .k0 && (!wr || !z) && m.size == .w512 && [1,4,8].contains lane
  | .kmovFromGpr .. | .kmovToGpr .. | .maskAlu .. | .vecToMask .. => true
  | .setcc .. => true
  | .nop | .unary64 .. | .jmp .. | .jcc .. | .jmpTable .. | .stackStore .. | .stackLoad .. | .arrStore ..
  | .crc32 .. | .vecLoad .. | .vecStore .. | .vecPure | .ucomis .. | .vecPtest .. | .gprToVec .. | .stackZero .. | .adjRsp ..
  | .callSafe .. | .tailCallTable .. | .ioSubmit .. | .ioReclaim .. | .trap | .ret | .unsafeOp => true

/-- Only an exact 64-bit address copy preserves a region. Other address
    calculations may still contain bits from the global, base or index. -/
def leaCap (globals : List GlobalSpec) (abs : AbsState) (w : Width) (m : MemOp) : RegCap :=
  if w == .w64 && m.index.isNone && m.disp == 0 then
    match m.global, m.base with
    | some gid, none =>
        match globals.find? (fun g => g.rid == gid) with
        | some g => .ptrRegion gid g.size g.writable g.fields
        | none => .rawPtr
    | none, some base => abs.regCaps base
    | some _, some _ => .rawPtr
    | none, none => .scalar
  else
    let base := if m.global.isSome then .rawPtr else (m.base.map abs.regCaps).getD .scalar
    base.derived ((m.index.map abs.regCaps).getD .scalar)

/-- A sign-extended i32 has only one possible 64-bit representation for
    each low word, even after a 64-bit compare spanning several high words. -/
def AbsState.excludes (abs : AbsState) (w : Width) (r : Reg) (k : BitVec 64) : Bool :=
  let v := abs.regVals r
  let iv := abs.getInterval v
  let tn := abs.getTnum v
  excludesWord w iv tn k || (w == .w32 && abs.sext32.contains v &&
    excludesWord .w64 iv tn (signExtendBits .w32 k))

theorem excludes_sound {maxRid globals s abs env w}
    (hs : Satisfies maxRid globals s abs env) (r : Reg) (k : BitVec 64)
    (h : abs.excludes w r k = true) : readBits w (s.regs.get r) ≠ k := by
  rw [hs.regVals]
  have hi := hs.getInterval_sound (abs.regVals r)
  have ht := hs.getTnum_sound (abs.regVals r)
  simp only [AbsState.excludes, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  rcases h with h | ⟨⟨rfl, mem⟩, h⟩
  · exact excludesWord_sound hi ht h
  · intro eq
    apply excludesWord_sound hi ht h
    rw [readBits_w64, ← eq]
    have low (x : BitVec 64) : signExtendBits .w32 (readBits .w32 x) = signExtendBits .w32 x := by
      dsimp only [signExtendBits]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, readBits_toNat, Width.bits, Nat.mod_mod]
    rw [low, hs.sext32 _ mem]

def AbsState.divSignedSafe (abs : AbsState) (w : Width) (divisor : Reg) : Bool :=
  abs.rdxSignExt == some w && abs.excludes w divisor 0#64 &&
    (abs.excludes w divisor w.mask64 || abs.excludes w .rax w.signBit)

theorem divSignedSafe_sound {maxRid globals s abs env w divisor}
    (hs : Satisfies maxRid globals s abs env) (h : abs.divSignedSafe w divisor = true) :
    (execDivS w (s.regs.get .rax) (s.regs.get .rdx) (s.regs.get divisor)).isSome = true := by
  simp only [AbsState.divSignedSafe, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  have hnz := excludes_sound hs divisor _ h.1.2
  have hov : ¬(readBits w (s.regs.get .rax) = w.signBit ∧
      readBits w (s.regs.get divisor) = w.mask64) := by
    intro bad
    rcases h.2 with hd | ha
    · exact excludes_sound hs divisor _ hd bad.2
    · exact excludes_sound hs .rax _ ha bad.1
  have sign := hs.rdxSignExt
  rw [h.1.1] at sign
  cases w with
  | w8 | w16 => exact False.elim sign
  | w32 => unfold RdxSignExtHolds at sign; rw [sign]; exact divS32_no_fault _ _ hnz hov
  | w64 => unfold RdxSignExtHolds at sign; rw [sign]; exact divS64_no_fault _ _ hnz hov

theorem divSigned_result {w a d b q r} (h : execDivS w a d b = some (q, r)) :
    let iv := if w == .w32 then Interval.u32Any else Interval.full
    let tn := if w == .w32 then Tnum.u32Any else Tnum.unknown
    iv.contains q ∧ tn.contains q ∧ iv.contains r ∧ tn.contains r := by
  by_cases hw : w = .w32
  · subst w
    simp only [execDivS, show (Width.w32 == Width.w8) = false by decide,
      Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    split at h
    · cases h
    cases h
    exact ⟨(writeBits_w32_u32Any _ _).1, (writeBits_w32_u32Any _ _).2,
      (writeBits_w32_u32Any _ _).1, (writeBits_w32_u32Any _ _).2⟩
  · simp only [beq_false_of_ne hw, Bool.false_eq_true, ↓reduceIte]
    exact ⟨Interval.full_contains _, Tnum.unknown_contains _, Interval.full_contains _, Tnum.unknown_contains _⟩

def movsxRegIv (a : AbsState) (dw sw : Width) (src : Reg) : Interval :=
  let iv := a.getInterval (a.regVals src)
  if dw == .w64 && iv.lo == iv.hi then Interval.singleton (signExtendBits sw iv.lo)
  else if dw == .w32 then Interval.u32Any else Interval.full

def movsxPost (a : AbsState) (dw sw : Width) (dst src : Reg) : AbsState :=
  let tn := if dw == .w32 then Tnum.u32Any else Tnum.unknown
  let post := a.writeFresh dst (movsxRegIv a dw sw src) tn (a.regCaps src).derived true
  if dw == .w64 && sw == .w32 then { post with sext32 := a.nextVal :: a.sext32 } else post

theorem movsxRegIv_sound {maxRid globals s a env} (hs : Satisfies maxRid globals s a env)
    (dw sw : Width) (dst src : Reg) :
    (movsxRegIv a dw sw src).contains (writeBits dw (s.regs.get dst) (signExtendBits sw (s.regs.get src))) := by
  simp only [movsxRegIv, Bool.and_eq_true, beq_iff_eq]
  split
  · rename_i h
    have hi := hs.getInterval_sound (a.regVals src)
    have eq := BitVec.le_antisymm hi.1 (h.2.symm ▸ hi.2)
    rw [hs.regVals src, ← eq, h.1]
    exact Interval.singleton_contains _
  · simpa only [beq_iff_eq] using
      (writeBits_contains dw (s.regs.get dst) (signExtendBits sw (s.regs.get src))).1

def returnPost (a post : AbsState) (bound : RetBound) : AbsState :=
  match bound.fact with
  | .none => post
  | .atMost k => { post with intervals := (post.regVals .rax, ⟨0, k⟩) :: post.intervals }
  | .below r => { post with diffs := ⟨post.regVals .rax, a.regVals r, 1⟩ :: post.diffs }

theorem returnPost_sound {maxRid globals s a env t post env' bound}
    (hwf : a.wf = true) (hs : Satisfies maxRid globals s a env)
    (hp : Satisfies maxRid globals t post env') (old : ∀ v, v < a.nextVal → env' v = env v)
    (ok : RetBound.accepts s.regs (t.regs.get .rax) bound = true) :
    Satisfies maxRid globals t (returnPost a post bound) env' := by
  obtain ⟨fact,cold⟩ := bound
  cases fact with
  | none => exact hp
  | atMost k =>
    refine { hp with intervals := fun p h => ?_ }
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨by simp [BitVec.le_def], by rw [← hp.regVals]; exact of_decide_eq_true ok⟩
    · exact hp.intervals p h
  | below r =>
    refine { hp with diffs := fun d h => ?_ }
    rcases List.mem_cons.mp h with rfl | h
    · simp only [AbsState.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
      have lt := (hwf.1.1.1.1.1.1 r (Reg.mem_all r)).1
      simp only [DiffEdge.holds, old _ lt, ← hs.regVals r, ← hp.regVals]
      exact BitVec.lt_def.mp (of_decide_eq_true ok)
    · exact hp.diffs d h

def remPost (a post : AbsState) (d : Reg) : AbsState :=
  { post with diffs := ⟨post.regVals .rdx, a.regVals d, 1⟩ :: post.diffs }

theorem execDivU_rem {w x y d q r} (wide : w = Width.w32 ∨ w = .w64)
    (h : execDivU w x y d = some (q,r)) : r.toNat < d.toNat := by
  have small : (w == Width.w8) = false := by rcases wide with rfl | rfl <;> decide
  have mask : (readBits w d).toNat ≤ d.toNat := by
    rw [readBits_toNat]
    exact Nat.mod_le _ _
  have write (n : Nat) : (writeBits w y (BitVec.ofNat 64 n)).toNat ≤ n := by
    have le : writeBits w y (BitVec.ofNat 64 n) ≤ BitVec.ofNat 64 n := by
      exact wide_write_le w y _ wide
    exact Nat.le_trans (BitVec.le_def.mp le) (Nat.mod_le _ _)
  unfold execDivU at h
  simp only [small, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · rename_i nz
    simp only [beq_iff_eq] at nz
    split at h
    · cases h
    · cases h
      exact Nat.lt_of_le_of_lt (write _) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero nz)) mask)

theorem remPost_sound {maxRid globals s a env t post env' d}
    (hs : Satisfies maxRid globals s a env) (hp : Satisfies maxRid globals t post env')
    (old : env' (a.regVals d) = env (a.regVals d))
    (lt : (t.regs.get .rdx).toNat < (s.regs.get d).toNat) :
    Satisfies maxRid globals t (remPost a post d) env' := by
  refine { hp with diffs := fun e h => ?_ }
  rcases List.mem_cons.mp h with rfl | h
  · simp only [DiffEdge.holds, old, ← hs.regVals d, ← hp.regVals]
    exact lt
  · exact hp.diffs e h

end MallowCert
