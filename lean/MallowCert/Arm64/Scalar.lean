import MallowCert.Arm64.Bounds

namespace MallowCert.Arm64

variable {p : Arm64Policy} {im : Image} {e s : State} {ν : Nat → X} {a : Abs}

def width : Arm64Width → Width | .w32 => .w32 | .w64 => .w64

/-- Declared bounds of an entry register say more than guards only when they
    say anything at all. -/
def Value.range (p : Arm64Policy) (es : List SymEdge) : Value → Interval × Tnum
  | .ref i =>
      let bounds : Interval × Tnum := (⟨BitVec.ofNat 64 (min (lower es i) (2^64-1)),
        BitVec.ofNat 64 (min (upper es i) (2^64-1))⟩,.unknown)
      match i.entryReg? with
      | some r => if p.bounds r.val ≠ (.full,.unknown) then p.bounds r.val else bounds
      | none => bounds
  | .lit k => (.singleton k,.const k)
  | .bits iv tn => (iv,tn)
  | .plus i k => if upper es i + k.toNat < 2^64 then
      (⟨BitVec.ofNat 64 (lower es i + k.toNat),BitVec.ofNat 64 (upper es i + k.toNat)⟩,.unknown) else (.full,.unknown)
  | _ => (.full,.unknown)

def rangeExcludes (p : Arm64Policy) (es : List SymEdge) (v : Value) (w : Arm64Width) (k : X) : Bool :=
  let (iv,tn) := v.range p es
  (k &&& ~~~tn.mask) != clip w tn.val ||
    (iv.hi ≤ (width w).mask64 && (k < iv.lo || iv.hi < k)) ||
    (k == 0 && match v with
      -- learn omits redundant edges. A chain 0 < w < s can therefore
      -- discharge the test even when lower (direct edges only) returns 0.
      | .ref i => prove es (Sym.const 0) i 1 && (w == .w64 || upper es i < 2^32)
      | _ => false)

private theorem clip_small {w : Arm64Width} {x : X} (h : w = .w64 ∨ x.toNat < 2^32) : clip w x = x := by
  cases w
  · apply BitVec.eq_of_toNat_eq
    have lim : x.toNat < 2^32 := h.elim (by simp) id
    change (x &&& 0xffffffff#64).toNat = x.toNat
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 32).trans (Nat.mod_eq_of_lt lim)
  · rfl

theorem rangeExclude_sound (he : Entry p im e) (h : Holds im e ν a s) {v : Value} {x k w}
    (hv : v.den im (env e ν) x) (ok : rangeExcludes p a.edges v w k = true) : clip w x ≠ k := by
  have rng : (v.range p a.edges).1.contains x ∧ (v.range p a.edges).2.contains x := by
    have unk : Tnum.unknown.contains x := by
      change x &&& ~~~(BitVec.allOnes 64) = 0
      simp
    have full : Interval.full.contains x ∧ Tnum.unknown.contains x := by
      refine ⟨?_,unk⟩
      simp [Interval.full,Interval.contains,BitVec.le_def]; omega
    cases v <;> simp only [Value.den,Value.range] at hv ⊢ <;> try assumption
    · rename_i i
      subst x
      have lo := lower_sound h.edges i
      have hi := upper_sound h.edges i
      have lt := (env e ν i).isLt
      split
      · rename_i r hr
        split
        · unfold Sym.entryReg? at hr
          split at hr <;> cases hr
          exact he.bounds _ (Fin.isLt _)
        · refine ⟨⟨?_,?_⟩,unk⟩ <;> rw [BitVec.le_def,BitVec.toNat_ofNat] <;> omega
      · refine ⟨⟨?_,?_⟩,unk⟩ <;> rw [BitVec.le_def,BitVec.toNat_ofNat] <;> omega
    · subst x; simp [Interval.singleton,Interval.contains,Tnum.const,Tnum.contains]; exact BitVec.and_allOnes
    · rename_i i k
      split
      · subst x
        have lo := lower_sound h.edges i
        have hi := upper_sound h.edges i
        refine ⟨⟨?_,?_⟩,unk⟩ <;> rw [BitVec.le_def,BitVec.toNat_ofNat,BitVec.toNat_add] <;>
          repeat rw [Nat.mod_eq_of_lt (by omega)] <;> omega
      · exact full
  obtain ⟨⟨lo,hi⟩,bits⟩ := rng
  intro eq
  subst k
  simp only [rangeExcludes,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
  rcases ok with (ne | ⟨cap,out⟩) | ⟨zero,ok⟩
  · apply ne
    unfold Tnum.contains at bits
    rw [← bits]
    cases w
    · change x &&& 0xffffffff#64 &&& _ = (x &&& _) &&& 0xffffffff#64
      rw [BitVec.and_assoc,BitVec.and_assoc,BitVec.and_comm (x := 0xffffffff#64)]
    · rfl
  · have id : clip w x = x := by
      apply clip_small
      cases w
      · have lim : x.toNat ≤ 2^32 - 1 := Nat.le_trans hi cap
        omega
      · simp
    rw [id] at out
    rcases out with bad | bad
    · exact (Nat.not_lt_of_ge lo) bad
    · exact (Nat.not_lt_of_ge hi) bad
  · split at ok <;> try contradiction
    rename_i i
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ok zero
    rw [Value.den] at hv
    subst x
    have lo := prove_sound h.edges ok.1
    have hi := upper_sound h.edges i
    rw [clip_small (ok.2.imp_right fun lt => by omega)] at zero
    rw [zero] at lo
    simp at lo

/-- Reconstruct a compared X value from the low word only if it is
    sign-extended, either by construction or by its proven range. -/
private theorem signed_clip {i w} (h : Holds im e ν a s)
    (ok : w = Arm64Width.w64 ∨ i.isSxtw = true ∨ 2^64-2^31 ≤ lower a.edges i) :
    signed w (clip w (env e ν i)) = env e ν i := by
  cases w
  · have hi : (env e ν i).toNat < 2^31 ∨ 2^64-2^31 ≤ (env e ν i).toNat := by
      rcases ok with h' | hi | hi
      · contradiction
      · exact sxtw_range hi
      · exact .inr (Nat.le_trans hi (lower_sound h.edges i))
    have lim := (env e ν i).isLt
    apply BitVec.eq_of_toNat_eq
    change (((env e ν i &&& 0xffffffff#64).truncate 32).signExtend 64).toNat = _
    rw [BitVec.toNat_signExtend,BitVec.msb_eq_decide]
    have mask : (env e ν i &&& 0xffffffff#64).toNat = (env e ν i).toNat % 2^32 := by
      rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
    simp only [BitVec.toNat_setWidth,mask,
      decide_eq_true_eq]
    split <;> omega
  · rfl

/-- An interior hole (notably INT_MIN) is represented by a nonzero
    modular difference. No signed comparison is inferred from raw W bits. -/
def excludes (p : Arm64Policy) (es : List SymEdge) (v : Value) (w : Arm64Width) (k : X) : Bool :=
  rangeExcludes p es v w k || match v with
    | .ref i =>
      let x := (signed w k).toNat
      (w == .w64 || i.isSxtw || 2^64-2^31 ≤ lower es i) &&
        (x < lower es i || upper es i < x ||
         (i.canExclude && 0 < lower es (Sym.diff (Sym.const x) i)))
    | _ => false

theorem exclude_sound (he : Entry p im e) (h : Holds im e ν a s) {v : Value} {x k w}
    (hv : v.den im (env e ν) x) (ok : excludes p a.edges v w k = true) : clip w x ≠ k := by
  rcases Bool.or_eq_true_iff.mp ok with basic | more
  · exact rangeExclude_sound he h hv basic
  cases v <;> try contradiction
  rename_i i
  rw [Value.den] at hv
  subst x
  rintro rfl
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at more
  obtain ⟨valid,more⟩ := more
  rw [signed_clip h (or_assoc.mp valid)] at more
  rcases more with (lo | hi) | ⟨_,nz⟩
  · exact Nat.not_lt_of_ge (lower_sound h.edges i) lo
  · exact Nat.not_lt_of_ge (upper_sound h.edges i) hi
  · have pos := Nat.lt_of_lt_of_le nz (lower_sound h.edges _)
    rw [env_plain_diff,env_const] at pos
    simp at pos

def minInt (w : Arm64Width) : X := 1 <<< (w.bits - 1)

def DivSafe (s : State) : Arm64Insn → Prop
  | .alu .udiv w _ _ m => clip w (s.read m) ≠ 0
  | .alu .sdiv w _ n m => clip w (s.read m) ≠ 0 ∧
    (clip w (s.read n) ≠ minInt w ∨ clip w (s.read m) ≠ (width w).mask64)
  | _ => True

def divOK (p : Arm64Policy) (a : Abs) (w : Arm64Width) (n m : R) : Alu → Bool
  | .udiv => excludes p a.edges (a.reg m) w 0
  | .sdiv => excludes p a.edges (a.reg m) w 0 && (excludes p a.edges (a.reg n) w (minInt w) ||
      excludes p a.edges (a.reg m) w (width w).mask64)
  | _ => true

theorem div_sound (he : Entry p im e) (h : Holds im e ν a s)
    {op w n m} (d : R) (hn : n ≠ Arm64Reg.sp) (hm : m ≠ Arm64Reg.sp)
    (ok : divOK p a w n m op = true) :
    DivSafe s (.alu op w d n m) ∧
    (!(op == .udiv || op == .sdiv) || clip w (s.read m) != 0) = true := by
  cases op <;> simp [divOK,DivSafe] at ok ⊢
  · obtain ⟨nz,ex⟩ := ok
    have ne := exclude_sound he h (h.reg m hm) nz
    exact ⟨⟨ne,ex.imp (exclude_sound he h (h.reg n hn)) (exclude_sound he h (h.reg m hm))⟩,ne⟩
  · have ne := exclude_sound he h (h.reg m hm) ok
    exact ne

/-- v + (w << shift), where v is the base and w the index. -/
def sumVal (v w : Value) (shift : Nat) : Value :=
  match v,w with
  | .ref i,.ref l => .addr i Sym.zero l (2^shift) 0
  | .ref i,.addr low Sym.zero l 1 0 => .addr i low l (2^shift) 0
  | .ref i,.plus l k => .addr i Sym.zero l (2^shift) (k <<< shift).toNat
  | .plus i k,.ref l => .addr i Sym.zero l (2^shift) k.toNat
  | .addr b Sym.zero l m d,.ref i => if m = 2^shift then .addr b l i m d else .top
  | .lit k,.ref i => if shift = 0 then .plus i k else .top
  | .addr b l i m d,.lit k => .addr b l i m (d + (k <<< shift).toNat)
  | .ref i,.lit k => .plus i (k <<< shift)
  | .plus i k,.lit l => .plus i (k + (l <<< shift))
  | .lit k,.lit l => .lit (k + (l <<< shift))
  | .localAddr d Sym.zero 0 0,.ref i => .localAddr d i shift 0
  | .localAddr d Sym.zero 0 0,.lit k => .localAddr d (Sym.const k.toNat) shift 0
  | .dataAddr g Sym.zero 0 0,.ref i => .dataAddr g i shift 0
  | .dataAddr g Sym.zero 0 0,.lit k => .dataAddr g (Sym.const k.toNat) shift 0
  | .codeBase basePc,.ref i => if shift = 2 then .codeEntry basePc i else .top
  | .codeBase basePc,.lit k => if shift = 2 then .codeEntry basePc (Sym.const k.toNat) else .top
  | _,_ => .top

theorem sum_sound {v w : Value} {x y : X}
    (hv : v.den im (env e ν) x) (hw : w.den im (env e ν) y) (k : Nat) :
    (sumVal v w k).den im (env e ν) (x + (y <<< k)) := by
  have pow : BitVec.ofNat 64 (2^k) = BitVec.twoPow 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_twoPow]
  have shift (z : X) : z <<< k = z * BitVec.twoPow 64 k := (BitVec.mul_twoPow_eq_shiftLeft ..).symm
  have cast (d : Nat) (z : X) : BitVec.ofNat 64 (d + z.toNat) = BitVec.ofNat 64 d + z := by simp [BitVec.ofNat_add]
  unfold sumVal
  split <;> try trivial
  case h_5 =>
    split
    · rename_i hm
      subst hm
      simp only [Value.den,env_zero,pow,shift] at hv hw ⊢
      rw [hv,hw]; grind
    · trivial
  case h_6 =>
    split
    · rename_i zero
      simp only [Value.den] at hv hw ⊢
      rw [hv,hw,zero,BitVec.shiftLeft_zero,BitVec.add_comm]
    · trivial
  case h_15 =>
    split
    · rename_i hk
      subst hk
      simp only [Value.den] at hv hw ⊢
      refine ⟨?_, hv ▸ x.isLt⟩
      rw [← hv, BitVec.ofNat_toNat, BitVec.setWidth_eq, hw]
    · trivial
  case h_16 =>
    split
    · rename_i hk
      subst hk
      simp only [Value.den, env_const] at hv hw ⊢
      refine ⟨?_, hv ▸ x.isLt⟩
      rw [← hv, BitVec.ofNat_toNat, BitVec.setWidth_eq, hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · trivial
  all_goals simp only [Value.den,env_zero,env_sp,env_const,pow,shift,cast,BitVec.ofNat_toNat,BitVec.setWidth_eq] at hv hw ⊢
  all_goals first
    | (rw [hv,hw]; done)
    | (rw [hv,hw]; grind)
    | (obtain ⟨u,hu,eq⟩ := hv; exact ⟨u,hu,by rw [eq,hw]; simp⟩)

-- General layout strides are materialized in a register and used by MADD.
def maddVal (sub : Bool) (w : Arm64Width) (x y z : Value) : Value :=
  match sub,w with
  | true,.w64 => match x,y,z with
    | .derived .quotient i j,.ref m,.ref n => if i = n ∧ j = m then .derived .remainder i j else .top
    | _,_,_ => .top
  | false,.w64 => match x,y,z with
    | .ref i,.lit k,.ref b => .addr b Sym.zero i k.toNat 0
    | .plus i j,.lit k,.ref b => .addr b Sym.zero i k.toNat (j*k).toNat
    | .ref i,.lit k,.plus b d => .addr b Sym.zero i k.toNat d.toNat
    | .addr low Sym.zero i 1 0,.lit k,.ref b => .addr b low i k.toNat 0
    | .lit i,.lit k,.ref b => .plus b (i*k)
    | _,_,_ => .top
  | _,_ => .top

theorem madd_sound {v w u : Value} {x y z : X}
    (hv : v.den im (env e ν) x) (hw : w.den im (env e ν) y) (hu : u.den im (env e ν) z)
    (sub : Bool) (width : Arm64Width) :
    (maddVal sub width v w u).den im (env e ν) (clip width (if sub then z-x*y else z+x*y)) := by
  have rem (a b : X) : (a - a / b * b).toNat = a.toNat % b.toNat := by
    have h := Nat.mod_add_div a.toNat b.toNat
    rw [Nat.mul_comm b.toNat] at h
    have := a.isLt
    have eq : (a / b * b).toNat = a.toNat / b.toNat * b.toNat := by
      rw [BitVec.toNat_mul,BitVec.toNat_udiv,Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega),eq]
    omega
  cases sub <;> cases width <;> try exact True.intro
  case true.w64 =>
    change (maddVal true .w64 v w u).den im (env e ν) (z-x*y)
    simp only [maddVal]
    split
    · split
      · rename_i h
        obtain ⟨rfl,rfl⟩ := h
        simp only [Value.den,Derived.den] at hv hw hu ⊢
        rw [hv,hw,hu]; exact rem _ _
      · trivial
    · trivial
  change (maddVal false .w64 v w u).den im (env e ν) (z+x*y)
  simp only [maddVal]
  split <;> simp only [Value.den,env_zero,BitVec.ofNat_toNat,BitVec.setWidth_eq] at hv hw hu ⊢ <;>
    first | exact True.intro | (rw [hv,hw,hu]; done) | (rw [hv,hw,hu]; grind)

def subVal (a b : Value) : Value :=
  match a,b with
  | .ref hi,.ref lo => if hi.canCombine lo then .ref (Sym.diff hi lo) else .top
  | .lit x,.lit y => .lit (x-y)
  | .ref i,.lit k => .plus i (-k)
  | .plus i k,.lit l => .plus i (k-l)
  | _,_ => .top

theorem sub_sound {v w : Value} {x y : X}
    (hv : v.den im (env e ν) x) (hw : w.den im (env e ν) y) :
    (subVal v w).den im (env e ν) (x-y) := by
  unfold subVal
  split
  · split
    · simp [Value.den,env_diff] at hv hw ⊢
      rw [hv,hw]
    · trivial
  all_goals simp only [Value.den] at hv hw ⊢; try grind

/-- Unsigned range up to a constant. -/
def below (k : X) : Value := .bits ⟨0,k⟩ .unknown

theorem below_sound {x k : X} (h : x.toNat ≤ k.toNat) (ρ : Sym → X) : (below k).den im ρ x := by
  refine ⟨⟨by simp [BitVec.le_def],h⟩,?_⟩
  change x &&& ~~~(BitVec.allOnes 64) = 0
  simp

def aluVal (op : Alu) (w : Arm64Width) (x y : Value) : Value :=
  match op,w with
  | .mul,.w64 => match x,y with
    | .ref i,.lit k => if i.isComposite then .top else .ref (.scaled i k.toNat)
    | _,_ => .top
  | .add,.w64 => sumVal x y 0
  | .sub,.w64 => subVal x y
  | .udiv,.w64 => match x,y with
    | .ref i,.ref j => .derived .quotient i j
    | _,_ => .top
  | .orr,.w64 => match x,y with
    | _,.lit k | .lit k,_ => .bits ⟨k,BitVec.allOnes 64⟩ .unknown
    | _,_ => .top
  | .and,_ => match x,y with
    | _,.lit k => below (clip w k)
    | .lit k,_ => below (clip w k)
    | .ref i,.ref j => if w = .w32 then .bits .u32Any .u32Any else .derived .mask i j
    | _,_ => if w = .w32 then .bits .u32Any .u32Any else .top
  | .lsr,.w64 => match y with
    | .lit k => below ((BitVec.allOnes 64) >>> (k.toNat % 64))
    | _ => .top
  | .lsr,.w32 => match y with
    | .lit k => below ((0xffffffff : X) >>> ((clip .w32 k).toNat % 32))
    | _ => .bits .u32Any .u32Any
  | _,.w32 => .bits .u32Any .u32Any
  | _,_ => .top

private theorem clip_and (w : Arm64Width) (x y : X) :
    (clip w (clip w x &&& clip w y)).toNat ≤ (clip w y).toNat ∧ (clip w (clip w x &&& clip w y)).toNat ≤ (clip w x).toNat := by
  have cl (z : X) : (clip w z).toNat ≤ z.toNat := by
    cases w
    · change (z &&& 0xffffffff#64).toNat ≤ _
      rw [BitVec.toNat_and]; exact Nat.and_le_left
    · exact Nat.le_refl _
  constructor <;> refine Nat.le_trans (cl _) ?_ <;> rw [BitVec.toNat_and]
  · exact Nat.and_le_right
  · exact Nat.and_le_left

/-- Every write to a W register clears the upper half. -/
theorem word_sound (r : X) (ρ : Sym → X) : Value.den im ρ (clip .w32 r) (.bits .u32Any .u32Any) := by
  refine ⟨⟨Nat.zero_le _,?_⟩,?_⟩
  · change (r &&& 0xffffffff#64).toNat ≤ (0xffffffff#64).toNat
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  · change (r &&& 0xffffffff#64) &&& ~~~0xffffffff#64 = 0
    simp [BitVec.and_assoc]

theorem alu_sound {v z : Value} {x y : X}
    (hv : v.den im (env e ν) x) (hz : z.den im (env e ν) y) (op : Alu) (w : Arm64Width) :
    (aluVal op w v z).den im (env e ν) (aluResult w x y op) := by
  have mask (r : X) := word_sound (im := im) r (env e ν)
  by_cases an : op = .and
  · subst op
    simp only [aluVal]
    split
    · cases hz; exact below_sound (clip_and w x y).1 _
    · cases hv; exact below_sound (clip_and w x y).2 _
    · cases w
      · exact mask _
      · cases hv; cases hz; rfl
    · split
      · subst w; exact mask _
      · trivial
  by_cases disj : op = .orr ∧ w = .w64
  · obtain ⟨rfl,rfl⟩ := disj
    have top : (x ||| y).toNat ≤ (BitVec.allOnes 64).toNat := by
      exact Nat.le_sub_one_of_lt (x ||| y).isLt
    have unk : Tnum.unknown.contains (x ||| y) := by
      change (x ||| y) &&& ~~~(BitVec.allOnes 64) = 0
      simp
    simp only [aluVal]
    split
    · cases hz; exact ⟨⟨by rw [BitVec.le_def]; exact Nat.right_le_or,top⟩,unk⟩
    · cases hv; exact ⟨⟨by rw [BitVec.le_def]; exact Nat.left_le_or,top⟩,unk⟩
    · trivial
  by_cases div : op = .udiv ∧ w = .w64
  · obtain ⟨rfl,rfl⟩ := div
    simp only [aluVal]
    split
    · cases hv; cases hz; rfl
    · trivial
  cases w
  · by_cases shr : op = .lsr
    · subst op
      simp only [aluVal]
      split
      · cases hz
        rename_i k
        apply below_sound
        have low (z : X) : (clip .w32 z).toNat ≤ 0xffffffff := by
          change (z &&& 0xffffffff#64).toNat ≤ (0xffffffff#64).toNat
          rw [BitVec.toNat_and]; exact Nat.and_le_right
        have cut (z : X) : (clip .w32 z).toNat ≤ z.toNat := by
          change (z &&& 0xffffffff#64).toNat ≤ _
          rw [BitVec.toNat_and]; exact Nat.and_le_left
        simp only [aluResult,Arm64Width.bits]
        refine Nat.le_trans (cut _) ?_
        rw [BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
        exact Nat.div_le_div_right (low x)
      · exact mask _
    cases op <;> first | contradiction | exact mask _
  · cases op <;> try trivial
    · simpa [aluResult,clip,aluVal] using sum_sound hv hz 0
    · exact sub_sound hv hz
    · simp only [aluVal]
      split <;> try trivial
      split <;> try trivial
      cases hv
      cases hz
      simp [Value.den,env,aluResult,clip]
    · simp only [aluVal]
      split
      · cases hz
        rename_i k
        apply below_sound
        simp only [aluResult,clip,Arm64Width.bits]
        simp [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
        exact Nat.div_le_div_right (by have := x.isLt; omega)
      · trivial

def compare (x y : Value) : Option (Sym × X × Sym) :=
  match x,y with
  | .ref i,.lit k => some (i,0,Sym.const k.toNat)
  | .ref i,.ref l => some (i,0,l)
  | .plus i k,.ref l => some (i,k,l)
  | .plus i k,.lit l => some (i,k,Sym.const l.toNat)
  | .lit k,.ref l => some (Sym.const k.toNat,0,l)
  | .lit k,.lit l => some (Sym.const k.toNat,0,Sym.const l.toNat)
  | _,_ => none

theorem cmp_sound {v z : Value} {x y : X}
    (hv : v.den im (env e ν) x) (hz : z.den im (env e ν) y) :
    CmpDen (env e ν) (flags .w64 false x y) (compare v z) := by
  unfold compare
  split <;> simp_all [Value.den,CmpDen,env_const]

theorem unsigned_cmp {x y : X} {c : Arm64Cond} (hc : c = .lo ∨ c = .ls)
    (t : (flags .w64 false x y).holds c = true) :
    x.toNat + (if c = .lo then 1 else 0) ≤ y.toNat := by
  rcases hc with rfl | rfl <;> simp [flags,clip,NZCV.holds] at t ⊢
  · exact t
  · rcases t with lt | eq
    · exact Nat.le_of_lt lt
    · have : x = y := by simpa using BitVec.sub_eq_iff_eq_add.mp eq
      simp [this]

theorem unsigned_ge {x y : X} {c : Arm64Cond} (hc : c = .hs ∨ c = .hi)
    (t : (flags .w64 false x y).holds c = true) :
    y.toNat + (if c = .hi then 1 else 0) ≤ x.toNat := by
  rcases hc with rfl | rfl <;> simp [flags,clip,NZCV.holds] at t ⊢
  · exact t
  · obtain ⟨le,ne⟩ := t
    have : x.toNat ≠ y.toNat := fun eq => ne (by simp [BitVec.eq_of_toNat_eq eq])
    have : y.toNat ≤ x.toNat := le
    omega

theorem equal_cmp {x y : X} (t : (flags .w64 false x y).holds .eq = true) : x = y := by
  simp [flags,clip,NZCV.holds] at t
  simpa using BitVec.sub_eq_iff_eq_add.mp t

theorem unequal_cmp {x y : X} (t : (flags .w64 false x y).holds .ne = true) : x ≠ y := by
  rintro rfl
  simp [flags,clip,NZCV.holds] at t

private theorem sign_bit (x : X) : x.getLsbD 63 = decide (2^63 ≤ x.toNat) := by
  simpa [BitVec.msb_eq_getLsbD_last] using BitVec.msb_eq_decide x

/-- Next to a word that is not negative, the signed order is the unsigned one. -/
theorem signed_lt {x y : X} {c : Arm64Cond} (hc : c = .lt ∨ c = .le) (hx : x.toNat < 2^63)
    (t : (flags .w64 false x y).holds c = true) :
    x.toNat + (if c = .lt then 1 else 0) ≤ y.toNat ∧ y.toNat < 2^63 := by
  have lim := y.isLt
  have dist := BitVec.toNat_sub x y
  have less (n : ((x-y).getLsbD 63 != (x.getLsbD 63 != y.getLsbD 63 && x.getLsbD 63 != (x-y).getLsbD 63)) = true) :
      x.toNat + 1 ≤ y.toNat ∧ y.toNat < 2^63 := by
    simp only [sign_bit] at n
    by_cases a : 2^63 ≤ x.toNat <;> by_cases b : 2^63 ≤ y.toNat <;> simp [a,b] at n <;> omega
  rcases hc with rfl | rfl
  · exact less t
  · rcases Bool.or_eq_true_iff.mp t with z | n
    · have : x = y := by simpa [flags,clip] using BitVec.sub_eq_iff_eq_add.mp (beq_iff_eq.mp z)
      subst y; exact ⟨Nat.le_refl _,hx⟩
    · exact (less n).imp_left Nat.le_of_succ_le

theorem signed_gt {x y : X} {c : Arm64Cond} (hc : c = .gt ∨ c = .ge) (hy : y.toNat < 2^63)
    (t : (flags .w64 false x y).holds c = true) :
    y.toNat + (if c = .gt then 1 else 0) ≤ x.toNat ∧ x.toNat < 2^63 := by
  have lim := x.isLt
  have dist := BitVec.toNat_sub x y
  have least (n : ((x-y).getLsbD 63 == (x.getLsbD 63 != y.getLsbD 63 && x.getLsbD 63 != (x-y).getLsbD 63)) = true) :
      y.toNat ≤ x.toNat ∧ x.toNat < 2^63 := by
    simp only [sign_bit] at n
    by_cases a : 2^63 ≤ x.toNat <;> by_cases b : 2^63 ≤ y.toNat <;> simp [a,b] at n <;> omega
  rcases hc with rfl | rfl
  · obtain ⟨z,n⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨le,top⟩ := least n
    have ne : x.toNat ≠ y.toNat := fun eq => by
      rw [BitVec.eq_of_toNat_eq eq] at z
      simp [flags,clip] at z
    exact ⟨by simp; omega,top⟩
  · exact least t

/-- Below a negative word, signed order agrees with unsigned order.
    Strictly below zero also forces the sign bit. -/
theorem signed_negative {x y : X} {c : Arm64Cond} (hc : c = .lt ∨ c = .le)
    (hy : 2^63 ≤ y.toNat ∨ (c = .lt ∧ y.toNat = 0))
    (t : (flags .w64 false x y).holds c = true) :
    2^63 ≤ x.toNat ∧ (2^63 ≤ y.toNat → x.toNat + (if c = .lt then 1 else 0) ≤ y.toNat) := by
  have tx := x.isLt
  have ty := y.isLt
  have dist := BitVec.toNat_sub x y
  have less (n : ((x-y).getLsbD 63 != (x.getLsbD 63 != y.getLsbD 63 && x.getLsbD 63 != (x-y).getLsbD 63)) = true) :
      2^63 ≤ x.toNat ∧ (2^63 ≤ y.toNat → x.toNat + 1 ≤ y.toNat) := by
    simp only [sign_bit] at n
    by_cases a : 2^63 ≤ x.toNat <;> by_cases b : 2^63 ≤ y.toNat <;> simp [a,b] at n <;> omega
  rcases hc with rfl | rfl
  · exact less t
  · rcases Bool.or_eq_true_iff.mp t with z | n
    · have : x = y := by simpa [flags,clip] using BitVec.sub_eq_iff_eq_add.mp (beq_iff_eq.mp z)
      subst y; exact ⟨by simpa using hy, fun _ => Nat.le_refl _⟩
    · obtain ⟨neg,le⟩ := less n
      exact ⟨neg,fun h => Nat.le_of_succ_le (le h)⟩

def inverse : Arm64Cond → Arm64Cond
  | .eq => .ne | .ne => .eq | .hs => .lo | .lo => .hs | .mi => .pl | .pl => .mi | .vs => .vc | .vc => .vs
  | .hi => .ls | .ls => .hi | .ge => .lt | .lt => .ge | .gt => .le | .le => .gt

theorem inverse_holds (f : NZCV) (c : Arm64Cond) : f.holds (inverse c) = !f.holds c := by
  cases c <;> simp [inverse,NZCV.holds] <;> cases f.n <;> cases f.v <;> cases f.z <;> rfl

theorem Holds.addEdge (h : Holds im e ν a s) {d : SymEdge} (hd : d.holds (env e ν)) :
    Holds im e ν {a with edges := d :: a.edges} s :=
  {h with edges := fun _ hm => (List.mem_cons.mp hm).elim (· ▸ hd) (h.edges _)}

/-- Keep only facts that do not already follow. A lower bound of a remaining
    length hi-lo also bounds lo below hi once the difference cannot wrap. -/
def learn (a : Abs) (d : SymEdge) : Abs :=
  let a := if prove a.edges d.lhs d.rhs d.offset then a else {a with edges := d :: a.edges}
  match cval d.lhs, d.rhs with
  | some c, .diff hi lo => if hi.canCombine lo ∧ prove a.edges lo hi 0 = true then
      {a with edges := ⟨lo,hi,c+d.offset⟩ :: a.edges} else a
  | _, _ => a

theorem learn_sound (h : Holds im e ν a s) {d : SymEdge} (hd : d.holds (env e ν)) :
    Holds im e ν (learn a d) s := by
  unfold learn
  have mid : Holds im e ν (if prove a.edges d.lhs d.rhs d.offset then a else {a with edges := d :: a.edges}) s := by
    split
    · exact h
    · exact h.addEdge hd
  generalize (if prove a.edges d.lhs d.rhs d.offset then a else {a with edges := d :: a.edges}) = b at mid ⊢
  dsimp only
  split
  · rename_i c hi lo hc eq
    split
    · rename_i ok
      obtain ⟨_,ord⟩ := ok
      have le := prove_sound mid.edges ord
      apply mid.addEdge
      unfold SymEdge.holds at hd ⊢
      dsimp only
      rw [cval_sound e ν hc,eq,env_diff,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)] at hd
      omega
    · exact mid
  · exact mid

/-- A register-register W add is addition modulo 2^32 even when the
    source registers have nonzero high halves. -/
theorem alu_addW (x y : X) : aluResult .w32 x y .add = clip .w32 (x+y) := by
  have low (v : X) : (clip .w32 v).toNat = v.toNat % 2^32 := by
    change (v &&& 0xffffffff#64).toNat = _
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  apply BitVec.eq_of_toNat_eq
  simp only [aluResult,low,BitVec.toNat_add]
  omega

/-- A successful range check also gives the *untruncated* sum. -/
theorem sumId_exact (h : Holds im e ν a s) {i j : Sym}
    (small : upper a.edges i + upper a.edges j < 2^32) :
    (env e ν (Sym.sum i j)).toNat = (env e ν i).toNat + (env e ν j).toNat := by
  have := upper_sound h.edges i
  have := upper_sound h.edges j
  rw [env_sum,clip_small (.inr (by rw [BitVec.toNat_add]; omega)),
    BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]

/-- Keep the same symbol across a guard and a recomputed index. Only
    non-wrapping sums inherit the bound from the two unsigned operands. -/
def putAddW (a : Abs) (d : R) (x y : Value) : Option Abs :=
  match x,y with
  | .ref i,.ref j =>
    if i.canCombine j then
      let hi := upper a.edges i + upper a.edges j
      let b := if hi < 2^32 then learn a ⟨Sym.sum i j,Sym.const hi,0⟩ else a
      put b d (.ref (Sym.sum i j))
    else put a d (.bits .u32Any .u32Any)
  | .ref i,.lit k | .lit k,.ref i =>
    if upper a.edges i + k.toNat < 2^32 then put a d (.plus i k) else put a d (.bits .u32Any .u32Any)
  | _,_ => put a d (.bits .u32Any .u32Any)

theorem putAddW_sound (h : Holds im e ν a s) {x y : X} {v z : Value} {d b}
    (hx : v.den im (env e ν) x) (hy : z.den im (env e ν) y) (ok : putAddW a d v z = some b) :
    Holds im e ν b (s.put d (clip .w32 (x+y))) := by
  unfold putAddW at ok
  split at ok
  · rename_i i j
    split at ok
    · rw [Value.den] at hx hy
      rw [hx,hy,← env_sum e ν i j]
      dsimp only at ok
      split at ok
      · rename_i small
        refine (learn_sound h ?_).putX (v := .ref (Sym.sum i j)) rfl ok
        rw [SymEdge.holds]
        dsimp only
        rw [sumId_exact h small,env_const,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        simpa using Nat.add_le_add (upper_sound h.edges i) (upper_sound h.edges j)
      · exact h.putX (v := .ref (Sym.sum i j)) rfl ok
    · exact h.putX (word_sound _ _) ok
  · rename_i i k
    split at ok
    · rename_i small
      change x = env e ν i at hx
      change y = k at hy
      have := upper_sound h.edges i
      refine h.putX (v := .plus i k) ?_ ok
      rw [Value.den,clip_small (.inr (by rw [hx,hy,BitVec.toNat_add]; omega)),hx,hy]
    · exact h.putX (word_sound _ _) ok
  · rename_i k i
    split at ok
    · rename_i small
      change x = k at hx
      change y = env e ν i at hy
      have := upper_sound h.edges i
      refine h.putX (v := .plus i k) ?_ ok
      rw [Value.den,clip_small (.inr (by rw [hx,hy,BitVec.toNat_add]; omega)),hx,hy,BitVec.add_comm]
    · exact h.putX (word_sound _ _) ok
  · exact h.putX (word_sound _ _) ok

/-- An addition that cannot wrap: from its bound, or below a slice length. -/
def noWrap (p : Arm64Policy) (es : List SymEdge) (i : Sym) (k : X) : Bool :=
  k == 0 || upper es i + k.toNat < 2^64 ||
    (k.toNat < 2^63 && p.slices.any fun sl => prove es i sl.count.id 0)

theorem noWrap_sound (he : Entry p im e) (h : Holds im e ν a s) {i k}
    (ok : noWrap p a.edges i k = true) : (env e ν i).toNat + k.toNat < 2^64 := by
  simp only [noWrap,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.any_eq_true] at ok
  rcases ok with (rfl | up) | ⟨hk,sl,hl,le⟩
  · simp; exact (env e ν i).isLt
  · have := upper_sound h.edges i; omega
  · have b := prove_sound h.edges le
    obtain ⟨_,hs,hi,_⟩ := he.slices sl hl
    rw [env_loc e ν hs] at b
    omega

/-- A signed maximum with a nonnegative operand is bounded by the
    positive half of the source width, also after a loop join. -/
def positiveCap (es : List SymEdge) (i : Sym) : Nat :=
  if i.isFull ∧ prove es i (.sxtw i) 0 ∧ prove es (.sxtw i) i 0 then nonnegCap (.sxtw i) else nonnegCap i

theorem positiveCap_sound (h : Holds im e ν a s) {i : Sym}
    (lt : (env e ν i).toNat < 2^63) : (env e ν i).toNat ≤ positiveCap a.edges i := by
  unfold positiveCap
  split
  · rename_i ok
    have := prove_sound h.edges ok.2.1
    have := prove_sound h.edges ok.2.2
    rw [show (env e ν i).toNat = (env e ν (.sxtw i)).toNat by omega]
    exact nonnegCap_sound (by omega)
  · exact nonnegCap_sound lt

/-- Refine by a comparison known to hold. -/
def assume (p : Arm64Policy) (a : Abs) (cmp : Option (Sym × X × Sym)) (c : Arm64Cond) : Abs :=
  match cmp with
  | none => a
  | some (i,k,l) =>
    if c = .lo ∨ c = .ls then
      if noWrap p a.edges i k then learn a ⟨i,l,k.toNat + if c = .lo then 1 else 0⟩ else a
    else if k ≠ 0 then a
    else if c = .hs ∨ c = .hi then learn a ⟨l,i,if c = .hi then 1 else 0⟩
    else if c = .eq then learn (learn a ⟨l,i,0⟩) ⟨i,l,0⟩
    else if c = .ne then
      if prove a.edges i l 0 then learn a ⟨i,l,1⟩ else if prove a.edges l i 0 then learn a ⟨l,i,1⟩
      else if l.isConst ∧ i.canExclude then
        learn a ⟨Sym.const 0,Sym.diff l i,1⟩ else a
    else if c = .lt ∨ c = .le then
      if upper a.edges i < 2^63 then learn (learn a ⟨i,l,if c = .lt then 1 else 0⟩) ⟨l,Sym.const (positiveCap a.edges l),0⟩
      else if 2^63 ≤ lower a.edges l then
        learn (learn a ⟨Sym.const (negativeFloor i),i,0⟩) ⟨i,l,if c = .lt then 1 else 0⟩
      else if c = .lt ∧ upper a.edges l = 0 then learn a ⟨Sym.const (negativeFloor i),i,0⟩ else a
    else if c = .gt ∨ c = .ge then
      if upper a.edges l < 2^63 then learn (learn a ⟨l,i,if c = .gt then 1 else 0⟩) ⟨i,Sym.const (positiveCap a.edges i),0⟩ else a
    else a

theorem assume_sound (he : Entry p im e) (h : Holds im e ν a s)
    {c cmp f} (hc : CmpDen (env e ν) f cmp) (t : f.holds c = true) :
    Holds im e ν (assume p a cmp c) s := by
  unfold assume
  split
  · exact h
  rename_i i k l
  rw [CmpDen] at hc
  rw [hc] at t
  split
  · rename_i lt
    split
    · rename_i nw
      have cmp := unsigned_cmp lt t
      rw [BitVec.toNat_add,Nat.mod_eq_of_lt (noWrap_sound he h nw)] at cmp
      exact learn_sound h (by simpa [SymEdge.holds,Nat.add_assoc] using cmp)
    · exact h
  split
  · exact h
  rename_i hk
  simp only [ne_eq,Decidable.not_not] at hk
  rw [hk,show env e ν i + 0 = env e ν i by simp] at t
  split
  · rename_i ge
    exact learn_sound h (unsigned_ge ge t)
  split
  · subst c
    have eq := equal_cmp t
    exact learn_sound (learn_sound h (by simp [SymEdge.holds,eq])) (by simp [SymEdge.holds,eq])
  split
  · subst c
    have ne : (env e ν i).toNat ≠ (env e ν l).toNat := fun eq => unequal_cmp t (BitVec.eq_of_toNat_eq eq)
    split
    · rename_i le
      have := prove_sound h.edges le
      exact learn_sound h (by simp only [SymEdge.holds]; omega)
    split
    · rename_i le
      have := prove_sound h.edges le
      exact learn_sound h (by simp only [SymEdge.holds]; omega)
    split
    · apply learn_sound h
      simp only [SymEdge.holds,env_const,env_plain_diff]
      have nz : (env e ν l - env e ν i).toNat ≠ 0 := by
        intro eq
        have eq := BitVec.sub_eq_iff_eq_add.mp (show env e ν l - env e ν i = 0 from BitVec.eq_of_toNat_eq eq)
        exact ne (by simp [eq])
      simp; omega
    · exact h
  have floor (neg : 2^63 ≤ (env e ν i).toNat) :
      SymEdge.holds (env e ν) ⟨Sym.const (negativeFloor i),i,0⟩ := by
    simp only [SymEdge.holds,env_const,BitVec.toNat_ofNat,Nat.add_zero]
    exact Nat.le_trans (Nat.mod_le ..) (negativeFloor_sound neg)
  have cap {j : Sym} (hy : (env e ν j).toNat < 2^63) :
      (env e ν j).toNat + 0 ≤ (env e ν (Sym.const (positiveCap a.edges j))).toNat := by
    rw [env_const,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold positiveCap nonnegCap; split <;> split <;> omega)]
    exact positiveCap_sound h hy
  split
  · rename_i lt
    split
    · rename_i low
      obtain ⟨le,top⟩ := signed_lt lt (Nat.lt_of_le_of_lt (upper_sound h.edges i) low) t
      exact learn_sound (learn_sound h (d := ⟨i,l,_⟩) le) (cap top)
    split
    · rename_i neg
      have below := Nat.le_trans neg (lower_sound h.edges l)
      obtain ⟨sign,le⟩ := signed_negative lt (.inl below) t
      exact learn_sound (learn_sound h (floor sign)) (le below)
    split
    · rename_i zero
      have hi := upper_sound h.edges l
      exact learn_sound h (floor (signed_negative lt (.inr ⟨zero.1,by omega⟩) t).1)
    · exact h
  split
  · rename_i gt
    split
    · rename_i low
      obtain ⟨le,top⟩ := signed_gt gt (Nat.lt_of_le_of_lt (upper_sound h.edges l) low) t
      exact learn_sound (learn_sound h (d := ⟨l,i,_⟩) le) (cap top)
    · exact h
  · exact h

-- CSET captures a comparison even when a later CMP overwrites NZCV.
-- A branch on it can recover the implication after the first guard
-- of a short-circuit expression has established the no-wrap premise.
def assumeZ (p : Arm64Policy) (a : Abs) (w : Arm64Width) (n : R) (zero : Bool) : Abs :=
  match a.reg n with
  | .test cmp c => assume p a cmp (if zero then inverse c else c)
  | .ref i =>
    if zero then if w = .w64 ∨ upper a.edges i < 2^32 then learn a ⟨i,Sym.const 0,0⟩ else a
    else learn a ⟨Sym.const 0,i,1⟩
  | _ => a

theorem assumeZ_sound (he : Entry p im e) (h : Holds im e ν a s)
    {n : R} {w} (hn : n ≠ .sp) {zero : Bool} (hz : (clip w (s.read n) == 0) = zero) :
    Holds im e ν (assumeZ p a w n zero) s := by
  have val := h.reg _ hn
  unfold assumeZ
  split
  · rename_i cmp c eq
    rw [eq,Value.den] at val
    obtain ⟨f,fc,yes⟩ := val
    apply assume_sound he h fc
    cases t : f.holds c <;> rw [yes,t] at hz <;> cases w <;> simp [clip] at hz <;> subst zero <;>
      simp [inverse_holds,t]
  · rename_i i eq
    rw [eq,Value.den] at val
    rw [val] at hz
    split
    · rename_i yes
      subst zero
      split
      · rename_i small
        have up := upper_sound h.edges i
        rw [clip_small (small.imp_right fun lt => by omega)] at yes
        apply learn_sound h
        simp only [beq_iff_eq] at yes
        simp [SymEdge.holds,yes]
      · exact h
    · rename_i no
      subst zero
      apply learn_sound h
      simp only [SymEdge.holds,env_const]
      have : env e ν i ≠ 0 := by
        intro z; apply no; rw [z]; cases w <;> rfl
      have : (env e ν i).toNat ≠ 0 := fun z => this (BitVec.eq_of_toNat_eq z)
      simp; omega
  · exact h

end MallowCert.Arm64
