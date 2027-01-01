import MallowCert.Ptx.State

/-! Alignment, index and byte bounds for strided buffers and their fields. -/

namespace MallowCert.Ptx

/-- OR never exceeds the sum, even for overlapping fields. Truncating
    the PTX result to 32 bits can only decrease this unsigned bound. -/
theorem or32_le {x y a b : Nat} (hx : x ≤ a) (hy : y ≤ b) :
    (x ||| y) % 2^32 ≤ a + b :=
  Nat.le_trans (Nat.mod_le ..) (Nat.le_trans Nat.or_le_add (Nat.add_le_add hx hy))

/-- A loop-carried aligned index leaves space for the next guard. -/
def IndexOK (i : Nat) := i + 4 < 2^32 ∧ i % 4 = 0

def aligned4 : Term → Bool
  | .num n => n % 4 == 0
  | .idx .. => true
  | .low x => aligned4 x
  | .bin .shl _ (.num n) => 2 ≤ n
  | .bin .mul32 _ (.num n) => n % 4 == 0
  | .bin .add32 x (.num c) => aligned4 x && c % 4 == 0
  | _ => false

theorem aligned_sound (u : Input) (x : Term) (h : aligned4 x) : x.val u % 4 = 0 := by
  induction x using aligned4.induct <;> rw [aligned4] at h <;> try contradiction
  case case4 a n =>
    have hn : 2 ≤ min 32 n := by simp at h; omega
    have hd : 4 ∣ 2 ^ min 32 n := Nat.pow_dvd_pow 2 hn
    have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_mul_left _ (a.val u)))
    simp [Term.val,Term.eval,Bin.eval,Nat.shiftLeft_eq] at this ⊢
    omega
  case case5 a n =>
    have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans
      (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)) (Nat.dvd_mul_left _ (a.val u)))
    simp [Term.val,Term.eval,Bin.eval] at this ⊢
    omega
  case case6 a c ih =>
    obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp h
    have := ih ha
    simp [Term.val,Term.eval,Bin.eval] at hc this ⊢
    omega
  all_goals simp_all [Term.val,Term.eval] <;> omega

theorem buffer_facts {m p u} (v : Valid m p u) {b} (hb : b ∈ p.buffers) :
    let a := u.launch
    let x := a.buf b.name
    x ∈ a.buffers ∧ x.valid ∧ x.stride = b.stride ∧ x.base % 16 = 0 ∧
      x.writable = b.writable ∧ (a.buf b.atLeast).count ≤ x.count ∧ x.count ≤ b.maxCount := by
  have ha := v.launch
  simp only [launchOK,Bool.and_eq_true] at ha
  have hc := List.all_eq_true.mp ha.2 b hb
  simp only [conforms,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hx,_⟩,hs⟩,hal⟩,hw⟩,hl⟩,hu⟩ := hc
  have mem := List.mem_of_elem_eq_true hx
  exact ⟨mem,of_decide_eq_true (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp ha.1.1.2 _ mem)).1,hs,hal,hw,hl,hu⟩

/-- The low two bits of an index are zero. A loop counter keeps the residue of
    its first value modulo a step that is a multiple of four. -/
def quad (path : Path) : Term → Bool
  | .num n => n % 4 == 0
  | .idx .. => true
  | .low x => quad path x || path.any fun
    | .bin .eq (.bin .rem32 y (.num n)) (.bin .rem32 first (.num k)) =>
      y == .low x && n == k && n % 4 == 0 && n < 2^32 && aligned4 first
    | _ => false
  | .bin .add32 x y | .bin .sub32 x y | .bin .bor x y => quad path x && quad path y
  | .bin .mul32 x y | .bin .band x y => quad path x || quad path y
  | .bin .shl x (.num n) => 2 ≤ n || quad path x
  | .tri .sel x y _ | .tri .sel64 x y _ => quad path x && quad path y
  | _ => false

theorem quad_sound {u path} (h : Holds u path) (x : Term) (ok : quad path x) : x.val u % 4 = 0 := by
  induction x using quad.induct
  case case12 => unfold quad at ok; split at ok <;> simp_all
  all_goals rw [quad] at ok
  case case1 n => exact beq_iff_eq.mp ok
  case case2 => simp [Term.val,Term.eval]
  case case3 x ih =>
    rcases Bool.or_eq_true_iff.mp ok with ok | ok
    · have := ih ok
      change x.val u % 2^32 % 4 = 0
      omega
    · obtain ⟨t,ht,ok⟩ := List.any_eq_true.mp ok
      split at ok <;> try contradiction
      rename_i y n first k
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨rfl,rfl⟩,four⟩,small⟩,al⟩ := ok
      have eq : x.val u % 2^32 % 2^32 % (n % 2^32) = first.val u % 2^32 % (n % 2^32) := test_true (h _ ht)
      have al := aligned_sound u first al
      have dvd : 4 ∣ n := Nat.dvd_of_mod_eq_zero four
      rw [Nat.mod_mod,Nat.mod_eq_of_lt small] at eq
      have e := congrArg (· % 4) eq
      simp only [Nat.mod_mod_of_dvd _ dvd] at e
      change x.val u % 2^32 % 4 = 0
      omega
  case case4 x y ih jh | case5 x y ih jh =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp ok
    have := ih hx
    have := jh hy
    simp only [Term.val,Term.eval,Bin.eval] at *
    omega
  case case6 x y ih jh =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp ok
    have hx := ih hx
    have hy := jh hy
    change (x.val u ||| y.val u) % 2^32 % 4 = 0
    rw [Nat.mod_mod_of_dvd _ (by decide),show 4 = 2^2 from rfl,Nat.or_mod_two_pow]
    simp only [show 2^2 = 4 from rfl,hx,hy]
    rfl
  case case7 x y ih jh =>
    change x.val u * y.val u % 2^32 % 4 = 0
    rw [Nat.mod_mod_of_dvd _ (by decide),Nat.mul_mod]
    rcases Bool.or_eq_true_iff.mp ok with ok | ok
    · simp [ih ok]
    · simp [jh ok]
  case case8 x y ih jh =>
    change (x.val u &&& y.val u) % 2^32 % 4 = 0
    rw [Nat.mod_mod_of_dvd _ (by decide),show 4 = 2^2 from rfl,Nat.and_mod_two_pow]
    simp only [show 2^2 = 4 from rfl]
    rcases Bool.or_eq_true_iff.mp ok with ok | ok
    · simp [ih ok]
    · simp [jh ok]
  case case9 x n ih =>
    change (x.val u <<< min 32 n) % 2^32 % 4 = 0
    rw [Nat.mod_mod_of_dvd _ (by decide),Nat.shiftLeft_eq,Nat.mul_mod]
    rcases Bool.or_eq_true_iff.mp ok with ok | ok
    · have : 2 ≤ min 32 n := by have := of_decide_eq_true ok; omega
      have : 4 ∣ 2 ^ min 32 n := Nat.pow_dvd_pow 2 this
      rw [Nat.mod_eq_zero_of_dvd this]
      simp
    · simp [ih ok]
  case case10 x y _ ih jh | case11 x y _ ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    have := ih a
    have := jh b
    simp only [Term.val,Term.eval,Tri.eval] at *
    split <;> omega

def below (path : Path) (a b : Term) : Bool :=
  a == b || path.contains (.bin .le a b) || match a,b with
    | .num m,.num n => m ≤ n
    | .low x,y => x == y
    | _,_ => false

theorem below_sound {u path a b} (h : Holds u path) (ok : below path a b) :
    a.val u ≤ b.val u := by
  simp only [below,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
  rcases ok with (rfl|hp)|ok
  · exact Nat.le_refl _
  · exact test_true (h _ hp)
  · split at ok <;> try contradiction
    · exact of_decide_eq_true ok
    · cases beq_iff_eq.mp ok
      exact Nat.mod_le _ _

/-- Offsets are added modulo 2^32. This can only reduce the upper bound. -/
def offsetOK (i base : Term) (w span : Nat) : Bool :=
  (i == base && w ≤ span) || match i,base with
  | .num j,.num k => j + w ≤ k + span
  | .low (.bin .add32 x (.num c)),_ => narrow x == base && c + w ≤ span
  | _,_ => false

theorem offset_sound {i base w span} (u : Input) (ok : offsetOK i base w span) :
    i.val u + w ≤ base.val u + span := by
  simp only [offsetOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  rcases ok with ⟨rfl,hle⟩ | ok
  · omega
  split at ok <;> try contradiction
  · exact of_decide_eq_true ok
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨rfl,hc⟩ := ok
  rw [narrow_val]
  simp [Term.val,Term.eval,Bin.eval]
  omega

def windowOK (i lhs : Term) (w extra : Nat) : Bool :=
  offsetOK i lhs w extra || match lhs with
  | .bin .add64 base (.num k) =>
    word base && k ≤ 2^32 && offsetOK i base w (k+extra)
  | _ => false

theorem window_sound {i lhs w extra} (u : Input) (ok : windowOK i lhs w extra) :
    i.val u + w ≤ lhs.val u + extra := by
  rcases Bool.or_eq_true_iff.mp ok with ok|ok
  · exact offset_sound u ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hw,hk⟩,ho⟩ := ok
  have hs := word_sound u hw
  have hoff := offset_sound u ho
  simp only [Term.val,Term.eval,Bin.eval] at hs hoff ⊢
  omega

def constOK (i limit : Term) (w : Nat) : Bool :=
  match i,limit with
  | .num j,.num n => j + w ≤ n
  | .low (.bin .band _ (.num mask)),.num n => mask + w ≤ n
  | _,_ => false

theorem const_sound {i limit w} (u : Input) (ok : constOK i limit w) :
    i.val u + w ≤ limit.val u := by
  unfold constOK at ok
  split at ok <;> try contradiction
  · exact of_decide_eq_true ok
  · rename_i x mask n
    have := @Nat.and_le_right (x.val u) mask
    simp [Term.val,Term.eval,Bin.eval] at *
    omega

/-- Compare the *wide* area. A truncated u32 area alone proves
    nothing unless the dimensions establish that it did not overflow. -/
def areaOK (path : Path) (rows cols limit : Term) :=
  word rows && word cols && (below path (.bin .mul64 rows cols) limit ||
    match rows,cols with
    | .num m,.num n => m*n < 2^32 &&
      (below path (.num (m*n)) limit ||
       below path (.low (.bin .mul32 rows cols)) limit)
    | _,_ => false)

theorem area_sound {u path rows cols limit} (h : Holds u path)
    (ok : areaOK path rows cols limit) : rows.val u * cols.val u ≤ limit.val u := by
  obtain ⟨hw,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp hw
  rcases Bool.or_eq_true_iff.mp ok with wide|small
  · have bound := below_sound h wide
    have sz : rows.val u * cols.val u < 2^64 := by
      change _ < 2^32 * 2^32
      exact Nat.mul_lt_mul_of_lt_of_lt (word_sound u hr) (word_sound u hc)
    change (rows.val u * cols.val u) % 2^64 ≤ limit.val u at bound
    rwa [Nat.mod_eq_of_lt sz] at bound
  · split at small <;> try contradiction
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at small
    rcases small with ⟨hn,hb|hb⟩
    all_goals
      have := below_sound h hb
      simp [Term.val,Term.eval,Bin.eval] at this ⊢
      omega

theorem rectangular_index {r c rows cols : Nat} (hr : r < rows) (hc : c < cols) :
    r * cols + c < rows * cols := by
  have := Nat.mul_le_mul_right cols hr
  rw [Nat.succ_mul] at this
  omega

theorem rectangular_no_wrap {r c rows cols : Nat} (hr : r < rows) (hc : c < cols)
    (fits : rows * cols ≤ 2^32) :
    (r * cols % 2^32 + c) % 2^32 = r * cols + c := by
  have := rectangular_index hr hc
  omega

def rowOK (path : Path) (r cols c limit : Term) :=
  word r && word c && path.contains (.bin .lt c cols) &&
    path.any fun test => match test with
    | .bin .lt j rows => j == r && areaOK path rows cols limit
    | _ => false

theorem row_sound {u path r cols c limit} (h : Holds u path) (ok : rowOK path r cols c limit) :
    r.val u * cols.val u + c.val u < limit.val u := by
  simp only [rowOK,Bool.and_eq_true,List.contains_iff_mem,List.any_eq_true] at ok
  obtain ⟨⟨_,hc⟩,t,ht,hr⟩ := ok
  split at hr <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq] at hr
  obtain ⟨rfl,area⟩ := hr
  apply Nat.lt_of_lt_of_le _ (area_sound h area)
  exact rectangular_index (test_true (h _ ht)) (test_true (h _ hc))

def rectOK (path : Path) (i limit : Term) : Bool :=
  match i with
  | .low (.bin .add32 (.bin .mul32 r n) c)
  | .low (.bin .add32 (.low (.bin .mul32 r n)) c) => rowOK path r n c limit
  | _ => false

theorem rect_sound {u path i limit} (h : Holds u path) (ok : rectOK path i limit) :
    i.val u + 1 ≤ limit.val u := by
  unfold rectOK at ok
  split at ok <;> try contradiction
  all_goals
    have := row_sound h ok
    simp [Term.val,Term.eval,Bin.eval] at this ⊢
    omega

def covers (path : Path) (i limit : Term) (w : Nat) : Bool :=
  constOK i limit w || path.any fun test => match test with
    | .bin .lt lhs rhs => below path rhs limit && windowOK i lhs w 1
    | .bin .le lhs rhs => below path rhs limit && windowOK i lhs w 0
    | _ => false

theorem covers_sound {u path i limit w} (h : Holds u path) (ok : covers path i limit w) :
    i.val u + w ≤ limit.val u := by
  rcases Bool.or_eq_true_iff.mp ok with hc | ok
  · exact const_sound u hc
  obtain ⟨test,ht,hg⟩ := List.any_eq_true.mp ok
  split at hg <;> try contradiction
  all_goals
    obtain ⟨hb,hw⟩ := Bool.and_eq_true_iff.mp hg
    have := below_sound h hb
    have := window_sound u hw
    have hh := h _ ht
    simp only [Term.val,Term.eval,Bin.eval] at *
    have := test_true hh
    omega

/-- A field lies wholly inside its element and is naturally aligned in every
    element. Layout alignment is thus checked here, not trusted. -/
def fieldOK (stride offset width : Nat) : Bool :=
  offset + width ≤ stride && stride % width == 0 && offset % width == 0 && 16 % width == 0

/-- One byte at a constant distance from an index, as in a word that is read
    byte by byte. A sum that wraps lands below the bound as well. -/
def byteOK (path : Path) (i limit : Term) : Bool :=
  match i with
  | .bin .add64 x (.num c) => covers path x limit (c+1)
  | _ => false

theorem byte_sound {u path i limit} (h : Holds u path) (ok : byteOK path i limit) :
    i.val u + 1 ≤ limit.val u := by
  unfold byteOK at ok
  split at ok <;> try contradiction
  rename_i x c
  have := covers_sound h ok
  have := Nat.mod_le (x.val u + c) (2^64)
  change (x.val u + c) % 2^64 + 1 ≤ _
  omega

/-- Element `i` plus a byte offset, with `limit` counting elements. Only
    word arrays permit one access to span four consecutive elements. -/
def extentOK (path : Path) (i limit : Term) (stride offset width : Nat) : Bool :=
  (fieldOK stride offset width && (covers path i limit 1 || rectOK path i limit)) ||
  (stride == 4 && offset == 0 && width == 16 && quad path i && covers path i limit 4) ||
  (stride == 1 && offset == 0 && width == 1 && byteOK path i limit)

theorem field_sound {i limit base stride offset width : Nat} (al : base % 16 = 0)
    (hi : i + 1 ≤ limit) (ok : fieldOK stride offset width) :
    i * stride + offset + width ≤ limit * stride ∧
      (base + (i * stride + offset)) % width = 0 := by
  simp only [fieldOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨fit,hs⟩,ho⟩,hw⟩ := ok
  have room := Nat.mul_le_mul_right stride hi
  rw [Nat.succ_mul] at room
  refine ⟨by omega,Nat.mod_eq_zero_of_dvd ?_⟩
  exact Nat.dvd_add
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hw) (Nat.dvd_of_mod_eq_zero al))
    (Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero hs) i)
      (Nat.dvd_of_mod_eq_zero ho))

theorem extent_sound {u path i limit stride offset width base} (h : Holds u path)
    (al : base % 16 = 0) (ok : extentOK path i limit stride offset width) :
    i.val u * stride + offset + width ≤ limit.val u * stride ∧
      (base + (i.val u * stride + offset)) % width = 0 := by
  simp only [extentOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with (⟨hf,hc|hr⟩|⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,ha⟩,hc⟩)|⟨⟨⟨rfl,rfl⟩,rfl⟩,hb⟩
  · exact field_sound al (covers_sound h hc) hf
  · exact field_sound al (rect_sound h hr) hf
  · have := quad_sound h _ ha
    have := covers_sound h hc
    omega
  · have := byte_sound h hb
    omega

/-- Recover an element index from the emitted, scaled byte offset.
    Literal products must fit before truncation, even if wrapping would
    put the address back inside the allocation. -/
def scaled (stride : Nat) : Term → Option Term
  | .bin .wide i (.num k) => if k == stride && k < 2^32 then some (narrow i) else none
  | .bin .mul64 (.num i) (.num k) =>
    if i*k < 2^64 && i*k % stride == 0 then some (.num (i*k/stride)) else none
  | .bin .mul64 i (.num k) => if k == stride then some i else none
  | .num n => if n % stride == 0 then some (.num (n/stride)) else none
  | _ => none

/-- A 64-bit product is exact only below 2^64. The caller discharges that
    premise from the element bound and the size of the allocation. -/
theorem scaled_sound {stride : Nat} {x i : Term} (u : Input) (ok : scaled stride x = some i)
    (fits : i.val u * stride < 2^64) : x.val u = i.val u * stride := by
  unfold scaled at ok
  split at ok <;> try contradiction
  all_goals
    split at ok <;> try contradiction
    rename_i hk
    cases Option.some.inj ok
  · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hk
    obtain ⟨rfl,hk⟩ := hk
    rw [narrow_val]
    simp [Term.val,Term.eval,Bin.eval,Nat.mod_eq_of_lt hk]
  · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hk
    simp only [Term.val,Term.eval,Bin.eval]
    rw [Nat.mod_eq_of_lt hk.1,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hk.2)]
  · cases beq_iff_eq.mp hk
    exact Nat.mod_eq_of_lt fits
  · exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hk))).symm

/-- Split `index * stride + offset`. A constant of a whole element or more is
    never a field offset, so it cannot stand in for a larger index. Bytes
    are their own index and carry no scale. -/
def elementAt (stride : Nat) (x : Term) : Option (Term × Nat) :=
  if stride == 1 then some (x,0) else match x with
  | .bin .add64 x (.num c) => if c < stride then (scaled stride x).map (·,c) else none
  | x => (scaled stride x).map (·,0)

theorem element_at_sound {stride : Nat} {x i : Term} {c : Nat} (u : Input)
    (ok : elementAt stride x = some (i,c)) (fits : i.val u * stride + c < 2^64) :
    x.val u = i.val u * stride + c := by
  unfold elementAt at ok
  split at ok
  · rename_i one
    cases Option.some.inj ok
    simp [beq_iff_eq.mp one]
  split at ok
  · split at ok <;> try contradiction
    obtain ⟨j,hj,he⟩ := Option.map_eq_some_iff.mp ok
    cases he
    have := scaled_sound u hj (by omega)
    simp only [Term.val,Term.eval,Bin.eval] at this fits ⊢
    omega
  · obtain ⟨j,hj,he⟩ := Option.map_eq_some_iff.mp ok
    cases he
    exact scaled_sound u hj (by omega)

def globalOK (p : PtxPolicy) (path : Path) (name : String) (x : Term)
    (width : Nat) (w : Bool) : Bool :=
  p.buffers.any fun b => b.name == name && (!w || b.writable) &&
    (elementAt b.stride x).any fun e =>
      extentOK path e.1 (.len b.atLeast) b.stride e.2 width ||
      extentOK path e.1 (.len b.name) b.stride e.2 width

theorem global_bounds {m p u path name x w width} (v : Valid m p u) (h : Holds u path)
    (ok : globalOK p path name x width w) :
    let b := u.launch.buf name
    b ∈ u.launch.buffers ∧ (w = true → b.writable = true) ∧
      (Term.bin .add64 (.base name) x).val u = b.base + x.val u ∧
      x.val u + width ≤ b.bytes ∧ (b.base + x.val u) % width = 0 ∧ b.base + b.bytes < 2^64 := by
  simp only [globalOK,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',beq_iff_eq,Option.any_eq_true] at ok
  obtain ⟨b,hb,⟨rfl,hw⟩,⟨i,c⟩,hi,cases⟩ := ok
  obtain ⟨mem,⟨_,_,endLt⟩,stride,al,wr,hl,_⟩ := buffer_facts v hb
  have endLt' := endLt
  rw [Buffer.bytes,stride] at endLt
  suffices bound : i.val u * b.stride + c + width ≤ (u.launch.buf b.name).count * b.stride ∧
      ((u.launch.buf b.name).base + (i.val u * b.stride + c)) % width = 0 by
    rw [← element_at_sound u hi (by omega)] at bound
    refine ⟨mem,by grind,?_,by rw [Buffer.bytes,stride]; exact bound.1,bound.2,endLt'⟩
    simp only [Term.val,Term.eval,Bin.eval] at bound ⊢
    exact Nat.mod_eq_of_lt (by omega)
  rcases cases with hp | hp
  · obtain ⟨hle,ha⟩ := extent_sound h al hp
    exact ⟨Nat.le_trans hle (Nat.mul_le_mul_right b.stride hl),ha⟩
  · exact extent_sound h al hp

theorem global_sound {m p u path name x t w sp} (v : Valid m p u) (h : Holds u path)
    (hs : (sp == Space.shared) = false)
    (ok : globalOK p path name x (PtxType.bytes t) w) :
    Safe m u.launch (.access sp ((Term.bin .add64 (.base name) x).val u) t w) := by
  obtain ⟨mem,wr,eq,fit,al,small⟩ := global_bounds v h ok
  simp only [Safe,hs,Bool.false_eq_true,↓reduceIte]
  rw [eq]
  exact ⟨al,by omega,_,mem,wr,by omega,by omega⟩

end MallowCert.Ptx
