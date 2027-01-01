import MallowCert.Arm64.Scalar

namespace MallowCert.Arm64

variable {p : Arm64Policy} {im : Image} {e s : State} {ν : Nat → X} {a : Abs}

/-- Zero extension from 32 (kind 1), 8 (kind 2) or 16 bits (kind 3). -/
def narrow (es : List DiffEdge) (k : Nat) (v : Value) : Value :=
  match v with
  | .ref i => if upper es i ≤ (kindMask k).toNat then .ref i else
      if i%8 = 0 then .ref (i+k) else below (kindMask k)
  | .lit c => .lit (c &&& kindMask k)
  | .test cmp c => .test cmp c
  | .bits iv tn => if iv.hi ≤ kindMask k then .bits iv tn else below (kindMask k)
  | _ => below (kindMask k)

theorem narrow_sound (h : Holds im e ν a s) {x : X} {v : Value} (hv : v.den im (env e ν) x)
    {k : Nat} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    (narrow a.edges k v).den im (env e ν) (x &&& kindMask k) := by
  have any (x : X) : (below (kindMask k)).den im (env e ν) (x &&& kindMask k) := by
    apply below_sound
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  have small {x : X} (hx : x.toNat ≤ (kindMask k).toNat) : x &&& kindMask k = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    rcases hk with rfl | rfl | rfl
    · exact (Nat.and_two_pow_sub_one_eq_mod _ 32).trans (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hx))
    · exact (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hx))
    · exact (Nat.and_two_pow_sub_one_eq_mod _ 16).trans (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hx))
  unfold narrow
  split
  · rename_i i
    split
    · rename_i le
      rw [small (by rw [hv]; exact Nat.le_trans (upper_sound h.edges i) le)]
      exact hv
    split
    · rename_i hi
      rw [Value.den,env_kind e ν hi (by omega),hv]
    · exact any x
  · cases hv; rfl
  · obtain ⟨f,fc,eq⟩ := hv
    refine ⟨f,fc,?_⟩
    rw [eq]
    rcases hk with rfl | rfl | rfl <;> split <;> rfl
  · split
    · rename_i le
      rw [small (Nat.le_trans hv.1.2 le)]
      exact hv
    · exact any x
  · exact any x

/-- The low 32 bits of a value, as a W register move keeps them, never exceed
    the value. `n = u32(xs.len)` followed by `i < n` therefore bounds `i`. -/
def project (v : Value) (a : Abs) : Abs :=
  match v with
  | .ref i => if i%8 = 0 ∧ (kindMask 1).toNat < upper a.edges i then learn a ⟨i+1,i,0⟩ else a
  | _ => a

theorem project_sound (h : Holds im e ν a s) (v : Value) : Holds im e ν (project v a) s := by
  unfold project
  split
  · split
    · rename_i i hi
      apply learn_sound h
      change (env e ν (i+1)).toNat + 0 ≤ (env e ν i).toNat
      rw [env_kind e ν hi.1 (by omega),BitVec.toNat_and]
      exact Nat.and_le_left
    · exact h
  · exact h

def displace (v : Value) (k : X) : Value :=
  match v with
  | .ref i => .plus i k
  | .plus i j => .plus i (j+k)
  | .lit c => .lit (c+k)
  | .addr b l i m off => .addr b l i m (off+k.toNat)
  | .localAddr d i m off => .localAddr d i m (off+k.toNat)
  | .dataAddr g i m off => .dataAddr g i m (off+k.toNat)
  | _ => .top

theorem displace_sound {x : X} {v : Value} (hv : v.den im (env e ν) x) (k : X) :
    (displace v k).den im (env e ν) (x+k) := by
  have eq (off : Nat) : BitVec.ofNat 64 (off+k.toNat) = BitVec.ofNat 64 off + k := by
    simp [BitVec.ofNat_add]
  unfold displace
  split <;> simp [Value.den,eq,BitVec.add_assoc] at hv ⊢ <;> grind

/-- A W addition that stays below 2^32 is the X addition. -/
def displaceW (es : List DiffEdge) (v : Value) (k : X) : Value :=
  match v with
  | .ref i => if upper es i + k.toNat < 2^32 then .plus i k else .bits .u32Any .u32Any
  | .plus i j => if upper es i + j.toNat + k.toNat < 2^32 then .plus i (j+k) else .bits .u32Any .u32Any
  | .lit c => .lit (clip .w32 (c+k))
  | _ => .bits .u32Any .u32Any

private theorem clip_small {x : X} (h : x.toNat < 2^32) : clip .w32 x = x := by
  apply BitVec.eq_of_toNat_eq
  change (x &&& 0xffffffff#64).toNat = _
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 32).trans (Nat.mod_eq_of_lt h)

theorem displaceW_sound (h : Holds im e ν a s) {x : X} {v : Value} (hv : v.den im (env e ν) x) (k : X) :
    (displaceW a.edges v k).den im (env e ν) (clip .w32 (x+k)) := by
  unfold displaceW
  split
  · split
    · rename_i i small
      have top := upper_sound h.edges i
      rw [Value.den] at hv
      rw [clip_small (by rw [hv,BitVec.toNat_add]; omega),Value.den,hv]
    · exact word_sound _ _
  · split
    · rename_i i j small
      have top := upper_sound h.edges i
      rw [Value.den] at hv
      rw [clip_small (by rw [hv,BitVec.toNat_add,BitVec.toNat_add]; omega),Value.den,hv,BitVec.add_assoc]
    · exact word_sound _ _
  · rw [Value.den] at hv ⊢; rw [hv]
  · exact word_sound _ _

/-! Ghosts. A location with no symbolic value is named before use, and a value
    that differs between two paths is named where they meet. Rebinding first
    drops every dependency on the previous value of the ghost. -/
theorem upper_cap (es : List DiffEdge) (i : Nat) : upper es i ≤ 2^64-1 := by
  unfold upper
  generalize 2^64-1 = b
  induction reach es i generalizing b with
  | nil => exact Nat.le_refl _
  | cons m ms ih => exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

/-- A register alias can outlive the old ghost, for instance when swapping
    the operands of Euclid's algorithm. Keep only its unconditional bounds. -/
def forgetRef (es : List DiffEdge) : Value → Value
  | .ref i => .bits ⟨BitVec.ofNat 64 (lower es i),BitVec.ofNat 64 (upper es i)⟩ .unknown
  | _ => .top

theorem forgetRef_sound (h : Holds im e ν a s) {w : X} {v : Value}
    (hv : v.den im (env e ν) w) (ρ : Nat → X) : (forgetRef a.edges v).den im ρ w := by
  cases v <;> try exact True.intro
  case ref i =>
    rw [Value.den] at hv
    subst w
    have lo := lower_sound h.edges i
    have hi := upper_sound h.edges i
    refine ⟨⟨?_,?_⟩,by change _ &&& ~~~(BitVec.allOnes 64) = 0; simp⟩ <;> rw [BitVec.le_def,BitVec.toNat_ofNat]
    · exact Nat.le_trans (Nat.mod_le ..) lo
    · rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (upper_cap a.edges i))]
      exact hi

def scrub (g : Nat) (a : Abs) : Abs :=
  {a with
    reg := fun r => if (a.reg r).free g then a.reg r else forgetRef a.edges (a.reg r)
    cmp := if cmpFree g a.cmp then a.cmp else none
    edges := a.edges.filter fun d => !uses g d.lhs && !uses g d.rhs
    mem := a.mem.filter fun m => m.2.free g}

theorem scrub_sound (h : Holds im e ν a s) (g : Nat) (x : X) :
    Holds im e (upd ν g x) (scrub g a) s := by
  refine {h with reg := ?_, cmp := ?_, edges := ?_, mem := ?_}
  · intro r hr
    simp only [scrub]
    split
    · exact den_upd (by assumption) x (h.reg r hr)
    · exact forgetRef_sound h (h.reg r hr) _
  · simp only [scrub]
    split
    · exact cmp_upd (by assumption) x h.cmp
    · trivial
  · intro d hd
    simp only [scrub,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hd
    unfold DiffEdge.holds
    rw [env_upd e ν hd.2.1,env_upd e ν hd.2.2]
    exact h.edges d hd.1
  · intro m hm
    simp only [scrub,List.mem_filter] at hm
    exact ⟨(h.mem m hm.1).1,den_upd hm.2 x (h.mem m hm.1).2⟩

/-- Reuse the ISA-independent min, mask and modulo transfers. The modulo
    guard is supplied by a lower bound on its divisor before the binding. -/
def Derived.graph (d i j lo : Nat) : Derived → Core.DiffGraph
  | .minimum => ({} : Core.DiffGraph).stepMin d i j
  | .mask => ({} : Core.DiffGraph).stepAndMask d i j
  | .quotient => {}
  | .remainder => (({} : Core.DiffGraph).addRange j lo (2^64-1)).stepRem d i j

theorem Derived.graph_sound {op : Derived} {ρ : Core.Env} {d i j lo : Nat}
    (hv : op.den (ρ d) (ρ i) (ρ j)) (hl : lo ≤ (ρ j).toNat) :
    (op.graph d i j lo).Holds ρ := by
  have h := Core.DiffGraph.empty_holds ρ
  cases op
  · exact Core.DiffGraph.stepMin_sound h hv
  · exact Core.DiffGraph.stepAndMask_sound h hv
  · exact h
  · have hi := (ρ j).isLt
    exact Core.DiffGraph.stepRem_sound (Core.DiffGraph.addRange_sound h hl (by omega)) hv

/-- Constant bounds of a new name. -/
def span (g lo hi : Nat) : List DiffEdge :=
  (if 0 < lo then [⟨constId lo,8*g,0⟩] else []) ++ if hi < 2^64-1 then [⟨8*g,constId hi,0⟩] else []

theorem span_sound {ρ : Nat → X} {g lo hi : Nat} (const : ∀ n, ρ (constId n) = BitVec.ofNat 64 n)
    (hl : lo ≤ (ρ (8*g)).toNat) (hh : (ρ (8*g)).toNat ≤ hi) : ∀ d ∈ span g lo hi, d.holds ρ := by
  have := (ρ (8*g)).isLt
  intro d hd
  simp only [span,List.mem_append] at hd
  rcases hd with hd | hd <;> split at hd <;> simp only [List.mem_singleton,List.not_mem_nil] at hd <;>
    subst d <;> simp only [DiffEdge.holds,const,BitVec.toNat_ofNat] <;> omega

/-- Bounds a new name inherits from the value it stands for. -/
def facts (g : Nat) (v : Value) (es : List DiffEdge) : List DiffEdge :=
  match v with
  | .addr i 256 j 1 0 =>
    -- Comparing X(i+j) also bounds its zero-extended W projection.
    if i%8 < 5 ∧ j%8 < 5 ∧ j < diffBase ∧ uses g (sumId i j) = false then
      [⟨sumId i j,8*g,0⟩] else []
  | .derived op i j =>
    (if op = .minimum then span g (min (lower es i) (lower es j)) (2^64-1) else []) ++
      if uses g i || uses g j then [] else (op.graph (8*g) i j (lower es j)).diffs
  | .lit k => [⟨8*g,constId k.toNat,0⟩,⟨constId k.toNat,8*g,0⟩]
  | .bits iv _ => span g iv.lo.toNat iv.hi.toNat
  | .test _ _ => [⟨8*g,constId 1,0⟩]
  -- A later binding at the same join can retire h, so copy both bounds
  -- before relying on the equality edges (e.g. rotating Euclid operands).
  | .ref h => span g (lower es h) (upper es h) ++ if uses g h then [] else [⟨8*g,h,0⟩,⟨h,8*g,0⟩]
  | .plus h k =>
    if upper es h + k.toNat < 2^64 ∨ es.any (fun d => d.lhs == h && k.toNat ≤ d.offset) = true then
      span g (lower es h + k.toNat) (upper es h + k.toNat) ++
      (if uses g h then [] else [⟨h,8*g,k.toNat⟩]) ++
      es.filterMap (fun d => if d.lhs = h ∧ k.toNat ≤ d.offset ∧ uses g d.rhs = false then
        some ⟨8*g,d.rhs,d.offset-k.toNat⟩ else none) ++
      es.filterMap (fun d => if d.rhs = h ∧ uses g d.lhs = false then some ⟨d.lhs,8*g,d.offset+k.toNat⟩ else none)
    else if (-k).toNat ≤ lower es h then
      (if uses g h then [] else [⟨8*g,h,(-k).toNat⟩]) ++
      es.filterMap (fun d => if d.lhs = h ∧ uses g d.rhs = false then some ⟨8*g,d.rhs,d.offset+(-k).toNat⟩ else none)
    else []
  | _ => []

theorem facts_sound {es : List DiffEdge} (hes : ∀ d ∈ es, d.holds (env e ν)) {v : Value} {x : X}
    (hv : v.den im (env e ν) x) {g : Nat} (hg : ghost0 ≤ g) :
    ∀ d ∈ facts g v es, d.holds (env e (upd ν g x)) := by
  have self := env_ghost e ν hg x
  have range {lo hi : Nat} (hl : lo ≤ x.toNat) (hh : x.toNat ≤ hi) :
      ∀ d ∈ span g lo hi, d.holds (env e (upd ν g x)) :=
    span_sound (env_const e _) (by rwa [self]) (by rwa [self])
  unfold facts
  split
  · rename_i i j
    split
    · rename_i ok
      obtain ⟨hi,hj,hb,free⟩ := ok
      simp only [List.mem_singleton,forall_eq,DiffEdge.holds,self,env_upd e ν free,env_sum hi hj hb]
      simp [Value.den,env_zero] at hv
      simp only [hv,clip,beq_self_eq_true,ite_true,BitVec.toNat_and]
      exact Nat.and_le_left
    · simp
  · rename_i op i j
    intro d hd
    rcases List.mem_append.mp hd with least | old
    · split at least
      · subst op
        have li := lower_sound hes i
        have lj := lower_sound hes j
        have eq : x.toNat = min (env e ν i).toNat (env e ν j).toNat := hv
        exact range (by omega) (by have := x.isLt; omega) d least
      · contradiction
    split at old
    · contradiction
    · rename_i fr
      simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at fr
      apply (Derived.graph_sound (op := op) (ρ := env e (upd ν g x)) (d := 8*g) (i := i) (j := j)
        (lo := lower es j) ?_ ?_).diffs d old
      · rw [self,env_upd e ν fr.1,env_upd e ν fr.2]; exact hv
      · rw [env_upd e ν fr.2]; exact lower_sound hes j
  · cases hv
    rename_i k
    simp [DiffEdge.holds,self,env_const]
  · rename_i iv tn
    exact range (BitVec.le_def.mp hv.1.1) (BitVec.le_def.mp hv.1.2)
  · obtain ⟨f,_,eq⟩ := hv
    simp only [List.mem_singleton,forall_eq,DiffEdge.holds,self,env_const]
    rw [eq]; split <;> decide
  · rename_i h
    rw [Value.den] at hv
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact range (by rw [hv]; exact lower_sound hes h) (by rw [hv]; exact upper_sound hes h) d hd
    split at hd
    · contradiction
    · rename_i fr
      simp only [Bool.not_eq_true] at fr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl | rfl <;> simp only [DiffEdge.holds,self,env_upd e ν fr] <;> rw [hv] <;> exact Nat.le_refl _
  · rename_i h k
    rw [Value.den] at hv
    split
    · rename_i wrap
      have low := lower_sound hes h
      have high := upper_sound hes h
      have fits : (env e ν h).toNat + k.toNat < 2^64 := by
        simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at wrap
        rcases wrap with small | ⟨d,hd,rfl,le⟩
        · omega
        · have bound := hes d hd
          unfold DiffEdge.holds at bound
          have lim := (env e ν d.rhs).isLt
          omega
      have val : x.toNat = (env e ν h).toNat + k.toNat := by
        rw [hv,BitVec.toNat_add,Nat.mod_eq_of_lt fits]
      intro c hc
      simp only [List.mem_append,List.mem_filterMap,Option.ite_none_right_eq_some,Option.some.injEq] at hc
      rcases hc with ((hc | hc) | ⟨b,hb,⟨eq,le',fr⟩,rfl⟩) | ⟨b,hb,⟨eq,fr⟩,rfl⟩
      · exact range (by omega) (by omega) c hc
      · split at hc
        · contradiction
        · rename_i fr
          simp only [Bool.not_eq_true] at fr
          simp only [List.mem_singleton] at hc
          subst c
          simp only [DiffEdge.holds,self,env_upd e ν fr]; omega
      · have old := hes b hb
        unfold DiffEdge.holds at old ⊢
        dsimp only
        rw [eq] at old
        rw [self,env_upd e ν fr]; omega
      · have old := hes b hb
        unfold DiffEdge.holds at old ⊢
        dsimp only
        rw [eq] at old
        rw [self,env_upd e ν fr]; omega
    split
    · rename_i le
      have low := lower_sound hes h
      have val : x.toNat + (-k).toNat = (env e ν h).toNat := by
        have eq : x = env e ν h - (-k) := by rw [hv]; simp
        rw [eq,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
        omega
      intro c hc
      simp only [List.mem_append,List.mem_filterMap,Option.ite_none_right_eq_some,Option.some.injEq] at hc
      rcases hc with hc | ⟨b,hb,⟨eq,fr⟩,rfl⟩
      · split at hc
        · contradiction
        · rename_i fr
          simp only [Bool.not_eq_true] at fr
          simp only [List.mem_singleton] at hc
          subst c
          simp only [DiffEdge.holds,self,env_upd e ν fr]; omega
      · have old := hes b hb
        unfold DiffEdge.holds at old ⊢
        dsimp only
        rw [eq] at old
        rw [self,env_upd e ν fr]; omega
    · simp
  · simp

/-- Name a register, or the frame slot at a fixed SP offset. -/
def bindLoc (g : Nat) (l : Loc) (a : Abs) : Abs :=
  if g < ghost0 then a else
  match l with
  | .reg r =>
    if r = .sp ∨ r = .xzr ∨ a.reg r = .ref (8*g) then a else
    let b := scrub g a
    {b with reg := fun q => if q = r then .ref (8*g) else b.reg q, edges := facts g (a.reg r) a.edges ++ b.edges}
  | .stack o =>
    let v := (a.mem.lookup o).getD .top
    if o+8 ≤ a.locals ∧ v ≠ .ref (8*g) then
      let b := scrub g a
      {b with mem := (o,.ref (8*g)) :: b.mem.filter (fun m => m.1 != o), edges := facts g v a.edges ++ b.edges}
    else a

theorem bind_sound (h : Holds im e ν a s) (g : Nat) (l : Loc) :
    ∃ ν', Holds im e ν' (bindLoc g l a) s := by
  unfold bindLoc
  split
  · exact ⟨_,h⟩
  rename_i hg
  have hg : ghost0 ≤ g := by omega
  split
  · rename_i r
    split
    · exact ⟨_,h⟩
    rename_i hr
    simp only [not_or] at hr
    refine ⟨upd ν g (s.read r),?_⟩
    have b := scrub_sound h g (s.read r)
    refine {b with reg := ?_, edges := ?_}
    · intro q hq
      dsimp only
      split
      · subst q; exact (env_ghost e ν hg _).symm
      · exact b.reg q hq
    · intro d hd
      rcases List.mem_append.mp hd with new | old
      · exact facts_sound h.edges (h.reg r hr.1) hg d new
      · exact b.edges d old
  · rename_i o
    dsimp only
    split
    · rename_i fit
      refine ⟨upd ν g (word s.bytes (s.sp.toNat+o)),?_⟩
      have b := scrub_sound h g (word s.bytes (s.sp.toNat+o))
      refine {b with edges := ?_, mem := ?_}
      rotate_left
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | old
        · exact ⟨fit.1,(env_ghost e ν hg _).symm⟩
        · exact b.mem m (List.mem_filter.mp old).1
      · intro d hd
        rcases List.mem_append.mp hd with new | old
        · refine facts_sound (im := im) h.edges ?_ hg d new
          cases hv : a.mem.lookup o with
          | none => trivial
          | some v => exact (h.mem _ (lookup_mem hv)).2
        · exact b.edges d old
    · exact ⟨_,h⟩

def ghostAt (pc k : Nat) : Nat := ghost0 + pc*64 + k

def vague : Value → Bool
  | .top | .bits .. | .derived .minimum .. | .derived .mask .. | .derived .remainder .. => true
  | .plus _ k => k.toNat ≥ 2^63
  | _ => false

def nameReg (g : Nat) (r : R) (a : Abs) : Abs := if vague (a.reg r) then bindLoc g (.reg r) a else a

/-- A comparison also names a sum of two words, and a sum with a constant that
    may wrap. The bound it learns is then one of the word itself. -/
def unbounded (p : Arm64Policy) (a : Abs) : Value → Bool
  | .addr .. => true
  | .plus i k => !noWrap p a.edges i k
  | v => vague v

def nameSum (p : Arm64Policy) (g : Nat) (r : R) (a : Abs) : Abs :=
  if unbounded p a (a.reg r) then bindLoc g (.reg r) a else a

def nameSlot (g : Nat) (n : R) (off : Nat) (a : Abs) : Abs :=
  match frameAt a n off with
  | some o => if vague ((a.mem.lookup o).getD .top) then bindLoc g (.stack o) a else a
  | none => a

/-- A sign projection needs a full atom even for a non-wrapping sum. -/
private def needAtom (op : Ext) (v : Value) : Bool :=
  (op matches .sxtw) && match v with
    | .ref i => i%8 != 0
    | .lit _ => false
    | _ => true

/-- Operands an instruction compares, adds, copies or spills get a name. -/
def prep (p : Arm64Policy) (pc : Nat) (i : Arm64Insn) (a : Abs) : Abs :=
  let g := ghostAt pc 0
  match i with
  | .alu _ _ _ n m | .addShift _ _ n m _ | .madd _ _ _ n m _ => nameReg (g+1) m (nameReg g n a)
  | .cmp _ n m => nameSum p (g+1) m (nameSum p g n a)
  | .cmpImm _ n _ => nameSum p g n a
  | .mem op t _ (.index m _) => nameReg (g+1) m (if op matches .str .w64 then nameReg g t a else a)
  | .memF _ _ _ _ (.index m _) => nameReg g m a
  | .addImm _ _ _ n _ | .mov _ _ n | .cbz _ n _ | .cbnz _ n _
  | .mem (.str .w64) n _ _ => nameReg g n a
  | .mem (.ldr .w64) _ n (.scaled k) => nameSlot g n (k.toNat*8) a
  | .csel _ _ n m _ => nameReg (g+1) m (nameReg g n a)
  | .extend op _ n =>
    if needAtom op (a.reg n) then bindLoc g (.reg n) a else nameReg g n a
  | _ => a

theorem name_sound (h : Holds im e ν a s) (g : Nat) (r : R) : ∃ ν', Holds im e ν' (nameReg g r a) s := by
  unfold nameReg
  split <;> first | exact bind_sound h g _ | exact ⟨_,h⟩

theorem sum_name_sound (h : Holds im e ν a s) (g : Nat) (r : R) : ∃ ν', Holds im e ν' (nameSum p g r a) s := by
  unfold nameSum
  split <;> first | exact bind_sound h g _ | exact ⟨_,h⟩

theorem prep_sound (h : Holds im e ν a s) (pc : Nat) (i : Arm64Insn) : ∃ ν', Holds im e ν' (prep p pc i a) s := by
  unfold prep
  dsimp only
  split
  case h_4 n m => obtain ⟨_,h⟩ := sum_name_sound (p := p) h (ghostAt pc 0) n; exact sum_name_sound h _ _
  case h_5 => exact sum_name_sound h _ _
  case h_16 => exact ⟨_,h⟩
  case h_15 => split <;> first | exact bind_sound h _ _ | exact name_sound h _ _
  case h_14 n m _ => obtain ⟨_,h⟩ := name_sound h (ghostAt pc 0) n; exact name_sound h _ _
  case h_13 =>
    unfold nameSlot
    split
    · split
      · exact bind_sound h _ _
      · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  case h_1 n m => obtain ⟨_,h⟩ := name_sound h (ghostAt pc 0) n; exact name_sound h _ _
  case h_2 n m _ => obtain ⟨_,h⟩ := name_sound h (ghostAt pc 0) n; exact name_sound h _ _
  case h_3 n m _ => obtain ⟨_,h⟩ := name_sound h (ghostAt pc 0) n; exact name_sound h _ _
  case h_6 t _ m _ =>
    split
    · obtain ⟨_,h⟩ := name_sound h (ghostAt pc 0) t; exact name_sound h _ _
    · exact name_sound h _ _
  all_goals exact name_sound h _ _

/-- Negation or normalization of a one-bit value. -/
def oneVal (xor : Bool) : Value → Value
  | .test cmp c => .test cmp (if xor then inverse c else c)
  | _ => if xor then .top else below 1

theorem one_sound {x : X} {v : Value} (hv : v.den im (env e ν) x) (xor : Bool) :
    (oneVal xor v).den im (env e ν) (clip .w32 (if xor then x ^^^ 1 else x &&& 1)) := by
  have low : (below 1).den im (env e ν) (clip .w32 (x &&& 1)) := by
    apply below_sound
    change ((x &&& 1#64) &&& 0xffffffff#64).toNat ≤ (1#64).toNat
    rw [BitVec.and_assoc,BitVec.toNat_and]
    exact Nat.and_le_right
  cases v
  case test cmp c =>
    obtain ⟨f,fc,val⟩ := hv
    refine ⟨f,fc,?_⟩
    rw [val]
    cases xor <;> simp only [Bool.false_eq_true,ite_true,ite_false,inverse_holds] <;> cases f.holds c <;> rfl
  all_goals cases xor <;> first | exact low | trivial

/-- The identity of a word that is a name or a constant. -/
def wordId : Value → Option Nat
  | .ref i => some i
  | .lit k => some (constId k.toNat)
  | _ => none

theorem word_id {v : Value} {x : X} {i : Nat} (hv : v.den im (env e ν) x) (id : wordId v = some i) : x = env e ν i := by
  cases v <;> simp [wordId] at id <;> subst i <;> simp_all [Value.den,env_const]

/-- CSEL picks one of two words. It is their unsigned minimum or maximum only
    when NZCV still describes these exact operands, in this order, at full width. -/
def selectVal (a : Abs) (w : Arm64Width) (n m : R) (c : Arm64Cond) : Value :=
  match w, wordId (a.reg n), wordId (a.reg m) with
  | .w64, some i, some j =>
    let own := a.cmp = some (i,0,j)
    if c = .lo ∧ own then .derived .minimum i j else
    -- Next to a word that is not negative, so is the signed maximum.
    if c = .gt ∧ own ∧ upper a.edges j < 2^63 then
      .bits ⟨BitVec.ofNat 64 (lower a.edges j),
        BitVec.ofNat 64 (max (nonnegCap i) (upper a.edges j))⟩ .unknown else
    -- Signed minimum with a negative right operand. Retain its high
    -- X interval, including the tighter lower endpoint for SXTW.
    if c = .lt ∧ own ∧ 2^63 ≤ lower a.edges j then
      .bits ⟨BitVec.ofNat 64 (min (negativeFloor i) (lower a.edges j)),
        BitVec.ofNat 64 (upper a.edges j)⟩ .unknown else
    let lo := if c = .hi ∧ own then lower a.edges j else min (lower a.edges i) (lower a.edges j)
    .bits ⟨BitVec.ofNat 64 lo,BitVec.ofNat 64 (max (upper a.edges i) (upper a.edges j))⟩ .unknown
  | _,_,_ => .top

theorem select_sound (h : Holds im e ν a s) {w : Arm64Width} {n m : R} {c : Arm64Cond}
    (hn : n ≠ .sp) (hm : m ≠ .sp) :
    (selectVal a w n m c).den im (env e ν) (clip w (s.read (if s.nzcv.holds c then n else m))) := by
  cases w
  · exact True.intro
  cases hi : wordId (a.reg n) <;> simp only [selectVal,hi] <;> try exact True.intro
  cases hj : wordId (a.reg m) <;> simp only <;> try exact True.intro
  rename_i i j
  have x := word_id (h.reg n hn) hi
  have y := word_id (h.reg m hm) hj
  have cmp := h.cmp
  by_cases ok : c = .lo ∧ a.cmp = some (i,0,j)
  · rw [ite_eq_left ok]
    obtain ⟨rfl,eq⟩ := ok
    rw [eq,CmpDen,show env e ν i + 0 = env e ν i by simp] at cmp
    simp [Value.den,Derived.den,cmp,clip]
    split
    · rename_i t
      have le := unsigned_cmp (.inl rfl) t
      rw [x, Nat.min_eq_left (by omega)]
    · rename_i t
      simp [flags,clip,NZCV.holds,BitVec.lt_def] at t
      rw [y,Nat.min_eq_right t]
  · rw [ite_eq_right ok]
    have li := lower_sound h.edges i
    have lj := lower_sound h.edges j
    have ui := upper_sound h.edges i
    have uj := upper_sound h.edges j
    have ti := (env e ν i).isLt
    have tj := (env e ν j).isLt
    have cap (k : Nat) : upper a.edges k ≤ 2^64-1 := upper_cap a.edges k
    have hh := Nat.max_lt.mpr ⟨Nat.lt_succ_of_le (cap i),Nat.lt_succ_of_le (cap j)⟩
    have pick : s.read (if s.nzcv.holds c then n else m) = if s.nzcv.holds c then env e ν i else env e ν j := by
      split <;> assumption
    change Value.den im _ (s.read (if s.nzcv.holds c then n else m)) _
    rw [pick]
    by_cases top : c = .gt ∧ a.cmp = some (i,0,j) ∧ upper a.edges j < 2^63
    · rw [ite_eq_left top]
      obtain ⟨rfl,eq,low⟩ := top
      rw [eq,CmpDen,show env e ν i + 0 = env e ν i by simp] at cmp
      rw [cmp]
      have limit : max (nonnegCap i) (upper a.edges j) < 2^64 := by
        unfold nonnegCap; split <;> omega
      refine ⟨⟨?_,?_⟩,by change _ &&& ~~~(BitVec.allOnes 64) = 0; simp⟩ <;> rw [BitVec.le_def,BitVec.toNat_ofNat]
      · refine Nat.le_trans (Nat.mod_le ..) ?_
        split
        · rename_i t
          have := (signed_gt (.inl rfl) (Nat.lt_of_le_of_lt uj low) t).1
          omega
        · exact lj
      · rw [Nat.mod_eq_of_lt limit]
        split
        · rename_i t
          exact Nat.le_trans (nonnegCap_sound (signed_gt (.inl rfl) (Nat.lt_of_le_of_lt uj low) t).2) (Nat.le_max_left ..)
        · exact Nat.le_trans uj (Nat.le_max_right ..)
    rw [ite_eq_right top]
    by_cases neg : c = .lt ∧ a.cmp = some (i,0,j) ∧ 2^63 ≤ lower a.edges j
    · rw [ite_eq_left neg]
      obtain ⟨rfl,eq,low⟩ := neg
      rw [eq,CmpDen,show env e ν i + 0 = env e ν i by simp] at cmp
      rw [cmp]
      have sign := Nat.le_trans low lj
      refine ⟨⟨?_,?_⟩,by change _ &&& ~~~(BitVec.allOnes 64) = 0; simp⟩ <;> rw [BitVec.le_def,BitVec.toNat_ofNat]
      · refine Nat.le_trans (Nat.mod_le ..) ?_
        split
        · rename_i t
          exact Nat.le_trans (Nat.min_le_left ..) (negativeFloor_sound (signed_negative (.inl rfl) (.inl sign) t).1)
        · exact Nat.le_trans (Nat.min_le_right ..) lj
      · rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (cap j))]
        split
        · rename_i t
          have := (signed_negative (.inl rfl) (.inl sign) t).2 sign
          omega
        · exact uj
    rw [ite_eq_right neg]
    refine ⟨⟨?_,?_⟩,by change _ &&& ~~~(BitVec.allOnes 64) = 0; simp⟩ <;> rw [BitVec.le_def,BitVec.toNat_ofNat]
    · refine Nat.le_trans (Nat.mod_le _ _) ?_
      by_cases top : c = .hi ∧ a.cmp = some (i,0,j)
      · rw [ite_eq_left top]
        obtain ⟨rfl,eq⟩ := top
        rw [eq,CmpDen,show env e ν i + 0 = env e ν i by simp] at cmp
        rw [cmp]
        split
        · rename_i t; have := unsigned_ge (.inr rfl) t; omega
        · omega
      · rw [ite_eq_right top]; split <;> omega
    · rw [Nat.mod_eq_of_lt hh]; split <;> omega

/-- Unsupported instructions, including unresolved calls, fail closed.
    This pass handles straight-line code. Branches and RET are below. -/
def advance (p : Arm64Policy) (a : Abs) : Arm64Insn → Option Abs
  | .alu op w d n m => do
    guard (n ≠ .sp ∧ m ≠ .sp ∧ divOK p a w n m op = true)
    if op = .add ∧ w = .w32 then putAddW a d (a.reg n) (a.reg m)
    else put a d (aluVal op w (a.reg n) (a.reg m))
  | .shiftImm op w d n k => do
    guard (n ≠ .sp)
    put a d (aluVal op w (a.reg n) (.lit (k.zeroExtend 64)))
  | .addShift .w64 d n m k => do
    guard (n ≠ .sp ∧ m ≠ .sp)
    put a d (sumVal (a.reg n) (a.reg m) k.toNat)
  | .addShift .w32 d n m k => do
    guard (n ≠ .sp ∧ m ≠ .sp)
    if k.toNat = 0 then putAddW a d (a.reg n) (a.reg m) else put a d (.bits .u32Any .u32Any)
  | .addImm true .w32 d .. | .mvn .w32 d _ => do
    guard (d ≠ .sp)
    put a d (.bits .u32Any .u32Any)
  | .addImm false .w32 d n k => do
    guard (d ≠ .sp ∧ n ≠ .sp)
    put a d (displaceW a.edges (a.reg n) (k.zeroExtend 64))
  | .mvn .w64 d n => do
    guard (n ≠ .sp)
    put a d (match a.reg n with | .lit k => .lit (~~~k) | _ => .top)
  | .fromF _ d _ | .fcvtz _ _ _ d _ => do
    guard (d ≠ .sp)
    put a d .top
  | .addImm sub .w64 d n k =>
    if d = .sp ∧ n = .sp then adjust p a sub (k.zeroExtend 64).toNat
    else if n = .sp then
      if sub then none else put a d (.localAddr a.depth 256 0 k.toNat)
    else put a d (displace (a.reg n) (if sub then -(k.zeroExtend 64) else k.zeroExtend 64))
  | .adrp d name => do
    guard (∃ g ∈ p.globals, g.name = name)
    put a d (.page name)
  | .addLo12 d n name => do
    guard (n ≠ .sp ∧ a.reg n = .page name)
    put a d (.dataAddr name 256 0 0)
  | .mov .w64 d n => do
    guard (n ≠ .sp)
    put a d (a.reg n)
  | .mov .w32 d n => do
    guard (n ≠ .sp)
    put (project (a.reg n) a) d (narrow a.edges 1 (a.reg n))
  | .extend op d n => do
    guard (n ≠ .sp)
    put a d (match op with
      | .uxtb => narrow a.edges 2 (a.reg n)
      | .uxth => narrow a.edges 3 (a.reg n)
      | .sxtw => match a.reg n with
        | .ref i => if i%8 = 0 then .ref (i+7) else .top
        | .lit k => .lit (extend k .sxtw)
        | _ => .top
      | _ => match a.reg n with | .lit k => .lit (extend k op) | _ => .top)
  | .csel w d n m c => do
    guard (n ≠ .sp ∧ m ≠ .sp)
    put a d (selectVal a w n m c)
  | .cset _ d c => put a d (.test a.cmp c)
  | .bitOne xor d n => do
    guard (n ≠ .sp)
    put a d (oneVal xor (a.reg n))
  | .movz w d k hw => put a d (.lit (clip w (BitVec.ofNat 64 k.toNat <<< (hw.toNat*16))))
  | .movk w d k hw => put a d (match a.reg d with
      | .lit v => .lit (clip w ((v &&& ~~~(65535#64 <<< (hw.toNat*16))) ||| (BitVec.ofNat 64 k.toNat <<< (hw.toNat*16))))
      | _ => .top)
  | .bitop op w d _ => put a d (if op = .clz then below (BitVec.ofNat 64 w.bits) else .top)
  | .cmp .w64 n m => do
    guard (n ≠ .sp ∧ m ≠ .sp)
    return {a with cmp := compare (a.reg n) (a.reg m)}
  | .cmpImm .w64 n k => do
    guard (n ≠ .sp)
    return {a with cmp := compare (a.reg n) (.lit (k.zeroExtend 64))}
  | .mem op t n (.scaled k) => do
    guard (n ≠ .xzr)
    let pl ← place p a n (k.toNat*op.shape.1) op.shape.1 op.shape.2.1
    if op.shape.2.1 then return a.wrote pl op.shape.1 (a.reg t) else put a t (loadVal a pl op.shape.1 op.shape.2.2)
  | .mem op t n (.index m scale) => do
    guard (n ≠ .xzr)
    let pl ← placeIndex p a n m (if scale then op.shape.1 else 1) op.shape.1 op.shape.2.1
    if op.shape.2.1 then return a.wrote pl op.shape.1 (a.reg t) else put a t (loadVal a pl op.shape.1 op.shape.2.2)
  | .ldrQ t n (.scaled k) => do
    guard (n ≠ .xzr ∧ t ∉ savedV)
    let _ ← place p a n (k.toNat*16) 16 false
    return a
  | .strQ _ n (.scaled k) => do
    guard (n ≠ .xzr)
    let pl ← place p a n (k.toNat*16) 16 true
    return a.wrote pl 16 .top
  | .ldrQ t n (.index m scale) => do
    guard (n ≠ .xzr ∧ t ∉ savedV)
    let _ ← placeIndex p a n m (if scale then 16 else 1) 16 false
    return a
  | .strQ _ n (.index m scale) => do
    guard (n ≠ .xzr)
    let pl ← placeIndex p a n m (if scale then 16 else 1) 16 true
    return a.wrote pl 16 .top
  | .memF w store t n (.scaled k) => do
    let size := w.bits/8
    guard (n ≠ .xzr ∧ (store = true ∨ t ∉ savedV))
    let pl ← place p a n (k.toNat*size) size store
    return if store then a.wrote pl size .top else a
  | .memF w store t n (.index m scale) => do
    let size := w.bits/8
    guard (n ≠ .xzr ∧ (store = true ∨ t ∉ savedV))
    let pl ← placeIndex p a n m (if scale then size else 1) size store
    return if store then a.wrote pl size .top else a
  | .madd sub w d n m r => do
    guard (n ≠ .sp ∧ m ≠ .sp ∧ r ≠ .sp)
    put a d (if w = .w32 then .bits .u32Any .u32Any else maddVal sub w (a.reg n) (a.reg m) (a.reg r))
  | .fcmp .. | .tst .. | .tstByte .. | .cmp .w32 .. | .cmpImm .w32 .. => some {a with cmp := none}
  | .carry _ d .. => put {a with cmp := none} d .top
  | .crypto2 _ d .. | .crypto3 _ d .. | .fp _ d _ | .vec8 _ d _
  | .neon _ _ d .. | .extractV _ d .. | .shiftV _ d .. => if d ∈ savedV then none else some a
  | .stp u v => pushPair p a u v
  | .ldp u v => popPair a u v
  | _ => none

@[simp] theorem put_pc (s : State) (d : R) (x : X) : (s.put d x).pc = s.pc := by
  unfold State.put; split <;> try split <;> rfl
  rfl

theorem Holds.setCmp (h : Holds im e ν a s) {f c} (hc : CmpDen (env e ν) f c) :
    Holds im e ν {a with cmp := c} {s with nzcv := f} := {h with cmp := hc}

private theorem clz_below (w : Arm64Width) (x : X) : (bitResult .clz w x).toNat ≤ (BitVec.ofNat 64 w.bits).toNat := by
  cases w
  · have := BitVec.clz_le (x := (clip .w32 x).truncate 32)
    simp only [bitResult,beq_self_eq_true,ite_true,Arm64Width.bits,BitVec.zeroExtend,BitVec.toNat_setWidth]
    rw [BitVec.le_def] at this
    simp at this ⊢; omega
  · have := BitVec.clz_le (x := clip .w64 x)
    simpa [bitResult,Arm64Width.bits,BitVec.le_def] using this

set_option maxHeartbeats 1600000 in
theorem advance_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e ν a s)
    {i : Arm64Insn} {b : Abs} (valid : i.valid = true) (ok : advance p a i = some b) :
    DivSafe s i ∧ ∃ t, step im s i = some t ∧ t.pc = s.pc + 4 ∧ Holds im e ν b t := by
  have ht := h.atPc (s.pc+4)
  cases i <;> simp only [advance] at ok <;> try contradiction
  case alu op w d n m =>
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨hn,hm,div⟩,put'⟩ := ok
    obtain ⟨safe,g⟩ := div_sound he h d hn hm div
    have post : Holds im e ν b (({s with pc := s.pc+4} : State).put d (aluResult w (s.read n) (s.read m) op)) := by
      split at put'
      · rename_i eq
        obtain ⟨rfl,rfl⟩ := eq
        rw [alu_addW]
        exact putAddW_sound ht (h.reg _ hn) (h.reg _ hm) put'
      · exact ht.putX (alu_sound (h.reg _ hn) (h.reg _ hm) op w) put'
    refine ⟨safe,_,?_,?_,post⟩
    · simp only [step,guard,valid,g,ite_true]; rfl
    · simp
  case shiftImm op w d n k =>
    simp [guard,Option.bind_eq_some_iff] at ok
    simp [DivSafe,step,guard,valid]
    exact ht.putX (alu_sound (h.reg _ ok.1) (z := .lit _) rfl op w) ok.2
  case addShift w d n m k =>
    cases w <;> simp [guard,Option.bind_eq_some_iff] at ok
    · simp [DivSafe,step,guard,valid]
      obtain ⟨⟨hn,hm⟩,ok⟩ := ok
      split at ok
      · rename_i zero
        simp [zero]
        exact putAddW_sound ht (h.reg _ hn) (h.reg _ hm) ok
      · exact ht.putX (word_sound _ _) ok
    obtain ⟨⟨hn,hm⟩,ok⟩ := ok
    refine ⟨trivial,_,?_,?_, ht.putX (sum_sound (h.reg _ hn) (h.reg _ hm) k.toNat) ok⟩
    · simp [step,guard,valid,clip]
    · simp
  case addImm sub w d n k =>
    cases w
    · cases sub <;> simp [guard,Option.bind_eq_some_iff] at ok <;> simp [DivSafe,step,guard,valid]
      · exact ht.putX (displaceW_sound h (h.reg _ ok.1.2) _) ok.2
      · exact ht.putX (word_sound _ _) ok.2
    simp only at ok
    split at ok
    · rename_i pair
      obtain ⟨rfl,rfl⟩ := pair
      refine ⟨trivial,_,?_,rfl,adjust_sound he ht ok⟩
      simp [step,guard,valid,clip,State.put,State.read]
    split at ok
    · subst n
      cases sub <;> simp at ok
      simp [DivSafe,step,guard,valid,clip]
      apply ht.putX _ ok
      have depth := h.depth
      have eq : e.sp - BitVec.ofNat 64 a.depth = s.sp := by
        rw [BitVec.sub_eq_iff_eq_add]
        apply BitVec.eq_of_toNat_eq
        unfold Abs.depth
        rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
      simp [Value.den,env_zero,env_sp,eq,State.read]
    · rename_i nsp
      simp [DivSafe,step,guard,valid,clip]
      have dis := displace_sound (h.reg _ nsp) (if sub then -(k.zeroExtend 64) else k.zeroExtend 64)
      apply ht.putX _ ok
      cases sub <;> simpa [BitVec.sub_eq_add_neg] using dis
  case adrp d name =>
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨g,hg,rfl⟩,ok⟩ := ok
    obtain ⟨r,_,resolve,_⟩ := he.globals g hg
    simp [DivSafe,step,guard,valid,resolve]
    exact ht.putX (v := .page _) ⟨_,resolve,rfl⟩ ok
  case addLo12 d n name =>
    simp [guard,Option.bind_eq_some_iff] at ok
    have hv := h.reg _ ok.1.1
    rw [ok.1.2,Value.den] at hv
    obtain ⟨x,resolve,eq⟩ := hv
    simp [DivSafe,step,guard,valid,resolve]
    apply ht.putX _ ok.2
    refine ⟨_,resolve,?_⟩
    rw [eq,env_zero]
    simp
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_and,BitVec.toNat_and]
    change ((x.toNat &&& 0xfffffffffffff000) + (x.toNat &&& (2^12-1))) % 2^64 = x.toNat
    have div : (x.toNat &&& 0xfffffffffffff000) / 2^12 = x.toNat / 2^12 := by
      rw [Nat.and_div_two_pow]
      exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 52) (by omega)
    have rem : (x.toNat &&& 0xfffffffffffff000) % 2^12 = 0 := by
      rw [Nat.and_mod_two_pow]; simp
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  case extend op d n =>
    simp [guard,Option.bind_eq_some_iff] at ok
    simp [DivSafe,step,guard,valid]
    apply ht.putX _ ok.2
    cases op <;> try trivial
    · exact narrow_sound h (h.reg _ ok.1) (.inr (.inl rfl))
    · exact narrow_sound h (h.reg _ ok.1) (.inr (.inr rfl))
    case sxtw =>
      have hv := h.reg n ok.1
      cases eq : a.reg n <;> try exact True.intro
      · rw [eq,Value.den] at hv
        dsimp only
        split
        · rename_i hi
          rw [Value.den,env_sxtw e ν hi,hv]
        · trivial
      · rw [eq,Value.den] at hv
        rw [hv]; rfl
    all_goals
      have hv := h.reg n ok.1
      cases eq : a.reg n <;> try exact True.intro
      rw [eq,Value.den] at hv
      rw [hv]; rfl
  case mov w d n =>
    cases w <;> simp [guard,Option.bind_eq_some_iff] at ok
    · simp [DivSafe,step,guard,valid]
      exact (project_sound ht _).putX (narrow_sound h (h.reg _ ok.1) (.inl rfl)) ok.2
    · simp [DivSafe,step,guard,valid,clip]
      exact ht.putX (h.reg _ ok.1) ok.2
  case movz =>
    simp [DivSafe,step,guard,valid]
    exact ht.putX (v := .lit _) rfl ok
  case movk w d k hw =>
    have nsp : d ≠ .sp := by rintro rfl; simp [Arm64Insn.valid] at valid
    simp [DivSafe,step,guard,valid]
    apply ht.putX _ ok
    split
    · rename_i v eq
      have hv := h.reg d nsp
      rw [eq,Value.den] at hv
      rw [hv]; rfl
    · trivial
  case bitOne xor d n =>
    simp [guard,Option.bind_eq_some_iff] at ok
    simp only [DivSafe,step,guard,valid]
    exact ⟨trivial,_,rfl,by simp,ht.putX (one_sound (h.reg n ok.1) xor) ok.2⟩
  case cset w d c =>
    simp [DivSafe,step,guard,valid]
    apply ht.putX _ ok
    refine ⟨s.nzcv,h.cmp,?_⟩
    cases s.nzcv.holds c <;> cases w <;> rfl
  case bitop op w d n =>
    simp [DivSafe,step,guard,valid]
    apply ht.putX _ ok
    split
    · subst op; exact below_sound (clz_below w _) _
    · trivial
  case madd sub w d n m r =>
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨hn,hm,hr⟩,ok⟩ := ok
    simp [DivSafe,step,guard,valid]
    have out := madd_sound (h.reg _ hn) (h.reg _ hm) (h.reg _ hr) sub w
    refine ht.putX ?_ ok
    cases w
    · exact word_sound _ _
    · exact out
  case csel w d n m c =>
    simp [guard,Option.bind_eq_some_iff] at ok
    simp [DivSafe,step,guard,valid]
    exact ht.putX (select_sound h ok.1.1 ok.1.2) ok.2
  case mvn w d n =>
    cases w <;> simp [guard,Option.bind_eq_some_iff] at ok <;> simp [DivSafe,step,guard,valid]
    · exact ht.putX (word_sound _ _) ok.2
    · apply ht.putX _ ok.2
      have hv := h.reg n ok.1
      cases eq : a.reg n <;> try exact True.intro
      rw [eq,Value.den] at hv
      rw [hv]; rfl
  case fromF | fcvtz =>
    simp [guard,Option.bind_eq_some_iff] at ok
    simp [DivSafe,step,guard,valid]
    exact ht.putX (v := .top) trivial ok.2
  case cmp w n m =>
    cases w <;> simp [guard,Option.bind_eq_some_iff] at ok
    · subst b
      simp [DivSafe,step,guard,valid]
      exact ht.setCmp (c := none) trivial
    obtain ⟨⟨hn,hm⟩,rfl⟩ := ok
    simp [DivSafe,step,guard,valid]
    exact ht.setCmp (cmp_sound (h.reg _ hn) (h.reg _ hm))
  case cmpImm w n k =>
    cases w <;> simp [guard,Option.bind_eq_some_iff] at ok
    · subst b
      simp [DivSafe,step,guard,valid]
      exact ht.setCmp (c := none) trivial
    obtain ⟨hn,rfl⟩ := ok
    simp [DivSafe,step,guard,valid]
    exact ht.setCmp (cmp_sound (h.reg _ hn) (z := .lit _) rfl)
  case fcmp | tst | tstByte =>
    simp at ok
    subst b
    simp [DivSafe,step,guard,valid]
    exact ht.setCmp (c := none) trivial
  case stp =>
    obtain ⟨lo,post⟩ := push_sound wf he ht ok
    refine ⟨trivial,_,?_,rfl,post⟩
    simp [step,guard,valid,show im.stackLo + 16 ≤ s.sp.toNat from lo,State.read]
  case ldp =>
    obtain ⟨hi,post⟩ := pop_sound he ht ok
    refine ⟨trivial,_,?_,by simp,post⟩
    simp [step,guard,valid,show s.sp.toNat + 16 ≤ im.stackHi from hi,State.load]
  case carry =>
    simp [DivSafe,step,guard,valid]
    exact (ht.setCmp (c := none) trivial).putX (v := .top) trivial ok
  case crypto2 | crypto3 | neon | extractV | shiftV | fp | vec8 =>
    split at ok
    · contradiction
    simp at ok
    subst b
    simp [DivSafe,step,guard,valid]
    exact ⟨rfl,ht.putQ (by assumption)⟩
  case mem op t n off =>
    have size : 0 < op.shape.1 ∧ op.shape.1 ≤ 8 := by
      clear ok; cases op <;> simp [Access.shape] <;> rename_i w <;> cases w <;> decide
    have ⟨pos,pl,addr,span,ok⟩ : ∃ pos pl, address im s n off op.shape.1 op.shape.2.1 = some pos ∧
        Span im a s pos op.shape.1 op.shape.2.1 pl ∧
        (if op.shape.2.1 then some (a.wrote pl op.shape.1 (a.reg t)) else put a t (loadVal a pl op.shape.1 op.shape.2.2)) = some b := by
      cases off <;> simp only [guard,pure,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok <;> try contradiction
      · obtain ⟨_,nb,pl,good,ok⟩ := ok
        simp at nb
        have ⟨addr,span⟩ := scaled_sound wf he h nb good
        exact ⟨_,pl,addr,span,ok⟩
      · obtain ⟨_,nb,pl,good,ok⟩ := ok
        simp at nb
        have ⟨addr,span⟩ := index_sound wf he h nb size.1 good
        exact ⟨_,pl,addr,span,ok⟩
    have nt : t ≠ .sp := by rintro rfl; simp [Arm64Insn.valid] at valid
    cases isStore : op.shape.2.1 <;> rw [isStore] at addr
    · simp [isStore] at ok
      rw [isStore] at span
      simp only [step,guard,valid,ite_true,addr,pure,Option.bind_eq_bind,Option.bind_some,isStore, Bool.false_eq_true,ite_false]
      refine ⟨trivial,_,rfl,by simp,ht.putX ?_ ok⟩
      cases sx : op.shape.2.2
      · exact loadVal_sound h span size.2
      · simp only [loadVal,ite_true]; trivial
    · simp [isStore] at ok
      subst b
      rw [isStore] at span
      simp only [step,guard,valid,ite_true,addr,pure,Option.bind_eq_bind,Option.bind_some,isStore]
      refine ⟨trivial,_,rfl,rfl,ht.wrote wf he span ?_⟩
      intro _
      rw [show ((s.read t).zeroExtend 128).truncate 64 = s.read t by simp [BitVec.truncate,BitVec.zeroExtend]]
      exact h.reg t nt
  case memF w store t n off =>
    have ⟨hd,pos,pl,addr,span,eq⟩ : (store = false → t ∉ savedV) ∧ ∃ pos pl, address im s n off (w.bits/8) store = some pos ∧
        Span im a s pos (w.bits/8) store pl ∧ b = if store then a.wrote pl (w.bits/8) .top else a := by
      cases off <;> simp [guard,Option.bind_eq_some_iff] at ok
      · obtain ⟨⟨nb,hd⟩,pl,good,rfl⟩ := ok
        have ⟨addr,span⟩ := scaled_sound wf he h nb good
        exact ⟨hd,_,pl,addr,span,rfl⟩
      · obtain ⟨⟨nb,hd⟩,pl,good,rfl⟩ := ok
        have ⟨addr,span⟩ := index_sound wf he h nb (by cases w <;> decide) good
        exact ⟨hd,_,pl,addr,span,rfl⟩
    subst b
    cases store <;> simp [DivSafe,step,guard,valid,addr] at hd ⊢
    · exact ⟨rfl,ht.putQ hd⟩
    · exact ⟨rfl,ht.wrote wf he span fun _ => trivial⟩
  case ldrQ t n off =>
    cases off <;> simp [guard,Option.bind_eq_some_iff] at ok
    all_goals obtain ⟨⟨nb,hd⟩,⟨pl,good⟩,rfl⟩ := ok
    · have ⟨addr,_⟩ := scaled_sound wf he h nb good
      simp [DivSafe,step,guard,valid,addr]
      exact ⟨rfl,ht.putQ hd⟩
    · have ⟨addr,_⟩ := index_sound wf he h nb (by decide) good
      simp [DivSafe,step,guard,valid,addr]
      exact ⟨rfl,ht.putQ hd⟩
  case strQ t n off =>
    cases off <;> simp [guard,Option.bind_eq_some_iff] at ok
    all_goals obtain ⟨nb,pl,good,rfl⟩ := ok
    · have ⟨addr,span⟩ := scaled_sound wf he h nb good
      simp [DivSafe,step,guard,valid,addr]
      exact ⟨rfl,ht.wrote wf he span fun _ => trivial⟩
    · have ⟨addr,span⟩ := index_sound wf he h nb (by decide) good
      simp [DivSafe,step,guard,valid,addr]
      exact ⟨rfl,ht.wrote wf he span fun _ => trivial⟩

end MallowCert.Arm64
