import MallowCert.Ptx.Bounds

/-! Shared memory bounds and safety checks for memory operations, atomics and division. -/

namespace MallowCert.Ptx

def tidTerm := Term.low .tid

/-- Intersect the launch interval with every dominating unsigned tid test. -/
def tidUpper (m : PtxModule) : Path → Nat
  | [] => (threadsIV m).hi.toNat
  | x :: xs => match x with
    | .bin .lt (.low .tid) (.num n) => min (n-1) (tidUpper m xs)
    | _ => tidUpper m xs

theorem tid_upper_sound {m p u path} (v : Valid m p u) (h : Holds u path) :
    u.tid ≤ tidUpper m path := by
  have := v.tid
  have := v.threads
  induction path with
  | nil =>
    have hi := (input_ranges v).1.2
    rw [BitVec.le_def,BitVec.toNat_ofNat] at hi
    rw [tidUpper]
    omega
  | cons x xs ih =>
    have hx := h x (by simp)
    have htail := ih (fun _ hmem => h _ (List.mem_cons_of_mem _ hmem))
    unfold tidUpper
    split
    · simp [Term.val,Term.eval,Bin.eval] at hx
      have := test_true hx
      omega
    · exact htail

def sharedLimit (m : PtxModule) (path : Path) : Term → Option Nat
  | .bin .mul64 (.num 0) _ => some 0
  | .bin .wide (.low .cta) (.num 4) => some (blocksIV.hi.toNat * 4)
  | .bin .wide (.low .tid) (.num 4) =>
    some (tidUpper m path * 4)
  | .bin .wide (.low (.bin .shr (.low .tid) (.num 5))) (.num 4) =>
    some ((tidUpper m path / 32) * 4)
  | _ => none

theorem shared_limit_sound {m p u path x n} (v : Valid m p u) (h : Holds u path)
    (ok : sharedLimit m path x = some n) (ha : n % 4 = 0) :
    x.val u ≤ n ∧ x.val u % 4 = 0 := by
  have hi := tid_upper_sound v h
  have hc := (input_ranges v).2.1.2
  rw [BitVec.le_def,BitVec.toNat_ofNat] at hc
  have := (input_ranges v).2.2
  have := v.tid
  have := v.threads
  unfold sharedLimit at ok
  split at ok <;> try contradiction
  all_goals
    simp only [Option.some.injEq] at ok
    subst n
    simp [Term.val,Term.eval,Bin.eval,Nat.shiftRight_eq_div_pow] at *
    <;> omega

def lesser : Option Nat → Option Nat → Option Nat
  | some a,some b => some (min a b)
  | some a,none | none,some a => some a
  | none,none => none

theorem lesser_sound {v : Nat} {a b : Option Nat} (ha : ∀ n, a = some n → v ≤ n)
    (hb : ∀ n, b = some n → v ≤ n) : ∀ n, lesser a b = some n → v ≤ n := by
  intro n h
  cases a <;> cases b <;> simp_all [lesser]
  omega

/-- The best literal bound of `x` among the branch facts. -/
def factual (path : Path) (x : Term) : Option Nat :=
  path.foldl (fun best f => lesser best (match f with
    | .bin .lt y (.num n) => if y == x then some (n-1) else none
    | .bin .le y (.num n) | .bin .eq y (.num n) => if y == x then some n else none
    | _ => none)) none

theorem factual_sound {u path} (h : Holds u path) (x : Term) :
    ∀ n, factual path x = some n → x.val u ≤ n := by
  unfold factual
  suffices all : ∀ (best : Option Nat), (∀ n, best = some n → x.val u ≤ n) →
      ∀ n, path.foldl _ best = some n → x.val u ≤ n from all none (by simp)
  induction path with
  | nil => exact fun _ hb => hb
  | cons f fs ih =>
    intro best hb
    rw [List.foldl_cons]
    refine ih (fun _ m => h _ (List.mem_cons_of_mem _ m)) _ (lesser_sound hb fun n hn => ?_)
    have hf := h f (by simp)
    split at hn <;> try contradiction
    all_goals
      split at hn <;> try contradiction
      rename_i hy
      cases beq_iff_eq.mp hy
      cases Option.some.inj hn
      have := test_true hf
      simp only [Term.val,Term.eval] at this ⊢
      omega

/-- A literal upper bound of an index, from its lane, masks and shifts, and
    from the guards of enclosing branches and loops. -/
def upper (m : PtxModule) (path : Path) : Term → Option Nat
  | .num n => some n
  | .tid => some (m.threads - 1)
  | .low x => lesser (lesser (upper m path x) (some (2^32-1))) (factual path (.low x))
  | .bin op x y =>
    let a := upper m path x
    let b := upper m path y
    let both := fun f : Nat → Nat → Nat => a.bind fun i => b.map (f i)
    let bound := match op,y with
      | .add32,_ | .add64,_ | .bor,_ => both (· + ·)
      | .mul32,_ | .mul64,_ | .wide,_ => both (· * ·)
      | .band,_ | .min32,_ => lesser a b
      | .shl,.num k => a.map (· * 2^(min 32 k))
      | .shr,.num k => a.map (· / 2^(min 32 k))
      | .div32,.num k => if k < 2^32 then a.map (· / k) else none
      | .rem32,.num k => if 0 < k && k < 2^32 then lesser a (some (k-1)) else a
      | _,_ => none
    lesser bound (factual path (.bin op x y))
  | .tri .sel x y _ | .tri .sel64 x y _ => do return max (← upper m path x) (← upper m path y)
  | _ => none

theorem upper_sound {m p u path} (v : Valid m p u) (h : Holds u path) (x : Term) :
    ∀ n, upper m path x = some n → x.val u ≤ n := by
  induction x with
  | num k => intro n e; cases Option.some.inj e; exact Nat.le_refl _
  | tid =>
    intro n e
    cases Option.some.inj e
    have := v.tid
    simp only [Term.val,Term.eval]
    omega
  | low x ih =>
    refine lesser_sound (lesser_sound (fun n e => ?_) fun n e => ?_) (factual_sound h _)
    · exact Nat.le_trans (Nat.mod_le ..) (ih n e)
    · cases Option.some.inj e
      change x.val u % 2^32 ≤ _
      omega
  | bin op x y ih jh =>
    refine lesser_sound (fun n e => ?_) (factual_sound h _)
    have both {f : Nat → Nat → Nat} (e : ((upper m path x).bind fun i => (upper m path y).map (f i)) = some n) :
        ∃ i j, x.val u ≤ i ∧ y.val u ≤ j ∧ f i j = n := by
      obtain ⟨i,hi,e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨j,hj,e⟩ := Option.map_eq_some_iff.mp e
      exact ⟨i,j,ih i hi,jh j hj,e⟩
    change op.eval (x.val u) (y.val u) ≤ n
    dsimp only at e
    split at e
    · obtain ⟨i,j,hi,hj,rfl⟩ := both e
      exact Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add hi hj)
    · obtain ⟨i,j,hi,hj,rfl⟩ := both e
      exact Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add hi hj)
    · obtain ⟨i,j,hi,hj,rfl⟩ := both e
      exact or32_le hi hj
    · obtain ⟨i,j,hi,hj,rfl⟩ := both e
      exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul hi hj)
    · obtain ⟨i,j,hi,hj,rfl⟩ := both e
      exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul hi hj)
    · obtain ⟨i,j,hi,hj,rfl⟩ := both e
      exact Nat.mul_le_mul (Nat.le_trans (Nat.mod_le ..) hi) (Nat.le_trans (Nat.mod_le ..) hj)
    · refine lesser_sound (v := (x.val u &&& y.val u) % 2^32) (fun k ek => ?_) (fun k ek => ?_) n e
      · exact Nat.le_trans (Nat.mod_le ..) (Nat.le_trans Nat.and_le_left (ih k ek))
      · exact Nat.le_trans (Nat.mod_le ..) (Nat.le_trans Nat.and_le_right (jh k ek))
    · refine lesser_sound (v := min (x.val u % 2^32) (y.val u % 2^32)) (fun k ek => ?_) (fun k ek => ?_) n e
      · exact Nat.le_trans (Nat.min_le_left ..) (Nat.le_trans (Nat.mod_le ..) (ih k ek))
      · exact Nat.le_trans (Nat.min_le_right ..) (Nat.le_trans (Nat.mod_le ..) (jh k ek))
    · obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp e
      change (x.val u <<< _) % 2^32 ≤ _
      rw [Nat.shiftLeft_eq]
      exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul_right _ (ih i hi))
    · obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp e
      change (x.val u % 2^32) >>> _ ≤ _
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div_right (Nat.le_trans (Nat.mod_le ..) (ih i hi))
    · split at e <;> try contradiction
      rename_i k small
      obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp e
      change x.val u % 2^32 / (k % 2^32) ≤ _
      rw [Nat.mod_eq_of_lt small]
      exact Nat.div_le_div_right (Nat.le_trans (Nat.mod_le ..) (ih i hi))
    · rename_i k
      have le : x.val u % 2^32 % (k % 2^32) ≤ x.val u :=
        Nat.le_trans (Nat.mod_le ..) (Nat.mod_le ..)
      change x.val u % 2^32 % (k % 2^32) ≤ n
      split at e
      · rename_i hk
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hk
        refine lesser_sound (fun j ej => Nat.le_trans le (ih j ej)) (fun j ej => ?_) n e
        cases Option.some.inj ej
        have := Nat.mod_lt (x.val u % 2^32) (show 0 < k % 2^32 by omega)
        omega
      · exact Nat.le_trans le (ih n e)
    · contradiction
  | tri op x y z ih jh _ =>
    intro n e
    cases op <;> try contradiction
    all_goals
      simp only [upper,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at e
      obtain ⟨i,hi,j,hj,rfl⟩ := e
      have := ih i hi
      have := jh j hj
      simp only [Term.val,Term.eval,Tri.eval] at *
      split <;> omega
  | _ => intro n e; contradiction

/-- A word, or an aligned row of four, whose largest offset is inside. -/
def boundedOK (m : PtxModule) (path : Path) (i : Term) (width size : Nat) : Bool :=
  (upper m path i).any fun n =>
    (width == 4 && n*4 + 4 ≤ size) || (width == 16 && quad path i && n/4*16 + 16 ≤ size)

theorem bounded_sound {m p u path i width size base} (v : Valid m p u) (h : Holds u path)
    (al : base % 16 = 0) (ok : boundedOK m path i width size) :
    i.val u * 4 + 0 + width ≤ size ∧ (base + (i.val u * 4 + 0)) % width = 0 := by
  simp only [boundedOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Option.any_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨n,hn,ok⟩ := ok
  have := upper_sound v h i n hn
  rcases ok with ⟨rfl,fit⟩ | ⟨⟨rfl,ha⟩,fit⟩
  · omega
  · have := quad_sound h i ha
    omega

def sharedOK (m : PtxModule) (path : Path) (name : String) (x : Term) (width : Nat) : Bool :=
  m.shared.any fun b => b.1 == name && (
    (width == 4 && (sharedLimit m path x).any fun n => n % 4 == 0 && n + 4 ≤ b.2) ||
    (elementAt 4 x).any fun e => extentOK path e.1 (.num (b.2/4)) 4 e.2 width ||
      (e.2 == 0 && boundedOK m path e.1 width b.2))

theorem shared_sound {m p u path name x t w} (v : Valid m p u) (h : Holds u path)
    (ok : sharedOK m path name x (PtxType.bytes t)) :
    Safe m u.launch (.access .shared ((Term.bin .add64 (.shared name) x).val u) t w) := by
  simp only [sharedOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Option.any_eq_true,
    List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨name,size⟩,hb,rfl,cases⟩ := ok
  obtain ⟨al,bound⟩ := v.shared name size hb
  suffices safe : x.val u + t.bytes ≤ size ∧
      (u.launch.sharedBase name + x.val u) % t.bytes = 0 ∧ 0 < t.bytes by
    simp only [Safe,Term.val,Term.eval,Bin.eval,show (Space.shared == Space.shared) = true from rfl,↓reduceIte] at safe ⊢
    rw [Nat.mod_eq_of_lt (show u.launch.sharedBase name + x.eval u (fun _ => 0) < 2^64 by omega)]
    exact ⟨safe.2.1,by omega,name,size,hb,by omega,by omega⟩
  rcases cases with ⟨ht,n,hn,ha,hs⟩ | he
  · obtain ⟨hx,hal⟩ := shared_limit_sound v h hn ha
    rw [ht]
    omega
  · obtain ⟨⟨i,c⟩,hi,he⟩ := he
    have ⟨small,ha⟩ : i.val u * 4 + c + t.bytes ≤ size ∧
        (u.launch.sharedBase name + (i.val u * 4 + c)) % t.bytes = 0 := by
      rcases he with he | ⟨rfl,he⟩
      · obtain ⟨hle,ha⟩ := extent_sound h al he
        refine ⟨?_,ha⟩
        simp only [Term.val,Term.eval] at hle ⊢
        omega
      · exact bounded_sound v h al he
    have hle := small
    rw [← element_at_sound u hi (by omega)] at hle ha
    simp only [Term.val] at hle ha ⊢
    exact ⟨by omega,ha,by cases t <;> decide⟩

def memoryOK (m : PtxModule) (p : PtxPolicy) (path : Path) (sp : Space)
    (t : PtxType) (w : Bool) (addr : Term) : Bool :=
  addr.known && match addr with
  | .bin .add64 (.base name) x =>
    sp != .shared && globalOK p path name x t.bytes w
  | .bin .add64 (.shared name) x => sp == .shared && sharedOK m path name x t.bytes
  | _ => false

theorem memory_sound {m p u path sp t w s r d} (v : Valid m p u) (h : Holds u path)
    (hr : Models u s r) (ok : memoryOK m p path sp t w (s d)) :
    Safe m u.launch (.access sp (r d) t w) := by
  obtain ⟨k,ok⟩ := Bool.and_eq_true_iff.mp ok
  rw [hr d k]
  split at ok
  · obtain ⟨hs,hg⟩ := Bool.and_eq_true_iff.mp ok
    rename_i he
    rw [he]
    exact global_sound v h (by cases sp <;> first | rfl | contradiction) hg
  · obtain ⟨hs,hg⟩ := Bool.and_eq_true_iff.mp ok
    rename_i he
    rw [he]
    cases sp <;> try contradiction
    exact shared_sound v h hg
  · contradiction

/-- An atomic is checked exactly like an aligned four-byte global store. -/
theorem atomic_sound {m p u path s r d op x y} (v : Valid m p u) (h : Holds u path)
    (hr : Models u s r) (ok : memoryOK m p path .global .u32 true (s d)) :
    Safe m u.launch (.atomic op (r d) x y) := by
  obtain ⟨al,small,b,mem,wr,lo,hi⟩ := memory_sound v h hr ok
  exact ⟨al,small,b,mem,wr rfl,lo,hi⟩

def positive (path : Path) (step : Term) :=
  path.contains (.bin .lt (.num 0) step) || path.contains (.bin .ne step (.num 0))

theorem positive_sound {u path step} (h : Holds u path) (ok : positive path step) :
    0 < step.val u := by
  simp only [positive,Bool.or_eq_true,List.contains_iff_mem] at ok
  rcases ok with hp|hp <;> have hl := h _ hp <;>
    simp only [Term.val,Term.eval,Bin.eval] at hl ⊢ <;> have := test_true hl <;> omega

def constantDivOK (t : PtxType) : Term → Bool
  | .num y => y % t.modulus != 0 && (!t.signed || y % t.modulus != t.modulus - 1)
  | _ => false

def divOK (path : Path) (t : PtxType) (y : Term) :=
  constantDivOK t y || (t == .u32 && y.known && positive path (narrow y))

theorem div_sound {m : PtxModule} {u s r path t x y} (hr : Models u s r) (hp : Holds u path)
    (h : divOK path t (substTerm s y)) :
    Safe m u.launch (division t x (y.eval u.real r)) := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · cases e : substTerm s y <;> rw [e] at h <;> try contradiction
    rw [subst_sound hr y (by rw [e]; rfl),e]
    simp [constantDivOK,division,Safe,Term.val,Term.eval] at *
    grind
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨ht,hk⟩,hpos⟩ := h
    cases t <;> try contradiction
    have := positive_sound hp hpos
    rw [narrow_val] at this
    rw [subst_sound hr y hk]
    exact ⟨Nat.ne_of_gt this,rfl⟩

end MallowCert.Ptx
