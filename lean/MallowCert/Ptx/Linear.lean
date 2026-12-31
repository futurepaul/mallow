import MallowCert.Ptx.State

/-! Mixed-radix separation of symbolic store indices. -/

namespace MallowCert.Ptx

/-- A sum of scaled 32-bit words, standing for its residue modulo 2^32. -/
structure Lin where
  c : Nat
  xs : List (Nat × Term)

def dot (u : Input) (xs : List (Nat × Term)) : Nat :=
  (xs.map fun x => x.1 * (x.2.val u % 2^32)).sum

def Lin.val (u : Input) (l : Lin) : Nat := l.c + dot u l.xs

/-- Insert by descending scale, joining equal words. -/
def insertDigit (k : Nat) (x : Term) : List (Nat × Term) → List (Nat × Term)
  | [] => [(k,x)]
  | (j,y) :: ys => if j < k then (k,x) :: (j,y) :: ys else (j,y) :: insertDigit k x ys

theorem dot_insert (u : Input) (k x) (ys : List (Nat × Term)) :
    dot u (insertDigit k x ys) = k * (x.val u % 2^32) + dot u ys := by
  induction ys with
  | nil => simp [insertDigit,dot]
  | cons y ys ih =>
    unfold insertDigit
    split
    · simp [dot]
    · simp only [dot,List.map_cons,List.sum_cons] at ih ⊢
      omega

def sortDigits (xs : List (Nat × Term)) : List (Nat × Term) :=
  xs.foldr (fun x ys => insertDigit x.1 x.2 ys) []

theorem dot_sort (u : Input) (xs : List (Nat × Term)) : dot u (sortDigits xs) = dot u xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sortDigits,List.foldr_cons,dot_insert]
    change _ + dot u (sortDigits xs) = _
    rw [ih]
    rfl

def Lin.add (a b : Lin) : Lin := ⟨a.c + b.c,a.xs ++ b.xs⟩
def Lin.scale (n : Nat) (a : Lin) : Lin := ⟨n * a.c,a.xs.map fun x => (n * x.1,x.2)⟩

theorem dot_append (u : Input) (xs ys) : dot u (xs ++ ys) = dot u xs + dot u ys := by
  simp [dot]

theorem Lin.val_add (u : Input) (a b : Lin) : (a.add b).val u = a.val u + b.val u := by
  simp only [Lin.val,Lin.add,dot_append]
  omega

theorem Lin.val_scale (u : Input) (n) (a : Lin) : (a.scale n).val u = n * a.val u := by
  have : dot u (a.scale n).xs = n * dot u a.xs := by
    simp only [Lin.scale]
    induction a.xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [dot,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih,Nat.mul_add,Nat.mul_assoc]
  rw [Lin.val,this,Lin.val,Nat.mul_add]
  rfl

/-- Values of the terms that a check treats as numbers. -/
abbrev Known := Term → Option Nat
def Known.sound (ev : Known) (a : Launch) :=
  ∀ t n, ev t = some n → ∀ u : Input, u.launch = a → t.val u = n

def isZero (ev : Known) (t : Term) : Bool := (ev t).any (· % 2^32 == 0)

def lin (ev : Known) (t : Term) : Lin :=
  match ev t with
  | some n => ⟨n,[]⟩
  | none => match t with
    | .low x => lin ev x
    | .tri .sel x y p => match ev p with
      | some n => if n = 0 then lin ev y else lin ev x
      | none => ⟨0,[(1,t)]⟩
    | .bin .add32 x y | .bin .add64 x y => (lin ev x).add (lin ev y)
    | .bin .mul32 x y | .bin .mul64 x y | .bin .wide x y =>
      if isZero ev x || isZero ev y then ⟨0,[]⟩ else
      match ev x,ev y with
      | some n,_ => (lin ev y).scale n
      | _,some n => (lin ev x).scale n
      | _,_ => ⟨0,[(1,t)]⟩
    | .bin .shl x (.num k) => if k < 32 then (lin ev x).scale (2^k) else ⟨0,[(1,t)]⟩
    | _ => ⟨0,[(1,t)]⟩

theorem lin_atom (u : Input) (t : Term) : (⟨0,[(1,t)]⟩ : Lin).val u % 2^32 = t.val u % 2^32 := by
  simp [Lin.val,dot]

theorem mul_residue {a b c d n : Nat} (h : a % n = c % n) (k : b % n = d % n) :
    a * b % n = c * d % n := by
  rw [Nat.mul_mod,h,k,← Nat.mul_mod]

theorem isZero_sound {ev : Known} {u : Input} (hev : ev.sound u.launch) {t} (h : isZero ev t) :
    t.val u % 2^32 = 0 := by
  obtain ⟨n,hn,hz⟩ := (Option.any_eq_true ..).mp h
  rw [hev t n hn u rfl]
  exact beq_iff_eq.mp hz

/-- Both product forms of `lin` keep the residue. -/
theorem lin_product {ev : Known} {u : Input} (hev : ev.sound u.launch) {x y t : Term}
    (hx : (lin ev x).val u % 2^32 = x.val u % 2^32) (hy : (lin ev y).val u % 2^32 = y.val u % 2^32)
    (ht : t.val u % 2^32 = x.val u * y.val u % 2^32) :
    (if isZero ev x || isZero ev y then (⟨0,[]⟩ : Lin) else match ev x,ev y with
      | some n,_ => (lin ev y).scale n
      | _,some n => (lin ev x).scale n
      | _,_ => ⟨0,[(1,t)]⟩).val u % 2^32 = t.val u % 2^32 := by
  split
  · rename_i h
    rw [ht,Nat.mul_mod]
    rcases Bool.or_eq_true_iff.mp h with h|h <;> simp [isZero_sound hev h,Lin.val,dot]
  · rw [ht]
    split
    · rename_i n h
      rw [Lin.val_scale,hev x n h u rfl]
      exact mul_residue rfl hy
    · rename_i n h _
      rw [Lin.val_scale,hev y n h u rfl,Nat.mul_comm]
      exact mul_residue hx rfl
    · rw [lin_atom,ht]

theorem lin_sound {ev : Known} {u : Input} (hev : ev.sound u.launch) (t : Term) :
    (lin ev t).val u % 2^32 = t.val u % 2^32 := by
  induction t with
  | low x ih =>
    unfold lin
    split
    · rename_i n h
      simp [Lin.val,dot,hev _ n h u rfl]
    · change (lin ev x).val u % 2^32 = x.val u % 2^32 % 2^32
      rw [ih,Nat.mod_mod]
  | tri op x y p ih jh _ =>
    unfold lin
    split
    · rename_i n h
      simp [Lin.val,dot,hev _ n h u rfl]
    · cases op <;> try exact lin_atom ..
      dsimp only
      split
      · rename_i n h
        change _ = (if p.val u ≠ 0 then x.val u else y.val u) % 2^32 % 2^32
        rw [hev p n h u rfl,Nat.mod_mod]
        split <;> rename_i e <;> simp [e,ih,jh]
      · exact lin_atom ..
  | bin op x y ih jh =>
    unfold lin
    split
    · rename_i n h
      simp [Lin.val,dot,hev _ n h u rfl]
    · split
      · contradiction
      · contradiction
      · rename_i he
        cases he
        rw [Lin.val_add,Nat.add_mod,ih,jh,← Nat.add_mod]
        change _ = (x.val u + y.val u) % 2^32 % 2^32
        rw [Nat.mod_mod]
      · rename_i he
        cases he
        rw [Lin.val_add,Nat.add_mod,ih,jh,← Nat.add_mod]
        change _ = (x.val u + y.val u) % 2^64 % 2^32
        rw [Nat.mod_mod_of_dvd _ (by decide)]
      · rename_i he
        cases he
        exact lin_product hev ih jh (by
          change x.val u * y.val u % 2^32 % 2^32 = _
          rw [Nat.mod_mod])
      · rename_i he
        cases he
        exact lin_product hev ih jh (by
          change x.val u * y.val u % 2^64 % 2^32 = _
          rw [Nat.mod_mod_of_dvd _ (by decide)])
      · rename_i he
        cases he
        exact lin_product hev ih jh (by
          change (x.val u % 2^32) * (y.val u % 2^32) % 2^32 = _
          rw [← Nat.mul_mod])
      · rename_i k he
        cases he
        split
        · rename_i hk
          rw [Lin.val_scale]
          change _ = (x.val u <<< min 32 k) % 2^32 % 2^32
          rw [Nat.mod_mod,Nat.shiftLeft_eq,Nat.mul_comm (x.val u),Nat.min_eq_right (by omega)]
          exact mul_residue rfl ih
        · exact lin_atom ..
      · exact lin_atom ..
  | _ =>
    unfold lin
    split
    · rename_i n h
      simp [Lin.val,dot,hev _ n h u rfl]
    · exact lin_atom ..

/-- What the engines know besides `ev`: the group and lane counts. -/
structure Shape where
  ev : Known
  grid : Nat
  lanes : Nat

structure Shape.sound (k : Shape) (u : Input) : Prop where
  ev : k.ev.sound u.launch
  cta : u.cta < k.grid
  tid : u.tid < k.lanes
  grid : k.grid ≤ 2^31
  lanes : k.lanes ≤ 2^31

/-- The largest value of a digit without looking at any path. -/
def Shape.top (k : Shape) : Term → Nat
  | .tid => k.lanes - 1
  | .cta => k.grid - 1
  | _ => 2^32 - 1

def Shape.total (k : Shape) (xs : List (Nat × Term)) : Nat := (xs.map fun x => x.1 * k.top x.2).sum

theorem total_sound {k : Shape} {u} (s : k.sound u) (xs) : dot u xs ≤ k.total xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have : x.2.val u % 2^32 ≤ k.top x.2 := by
      have := s.tid
      have := s.cta
      have := Nat.mod_lt (x.2.val u) (show 0 < 2^32 by decide)
      unfold Shape.top
      split
      · rename_i e; simp only [e,Term.val,Term.eval]; omega
      · rename_i e; simp only [e,Term.val,Term.eval]; omega
      · omega
    have := Nat.mul_le_mul_left x.1 this
    simp only [dot,Shape.total,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- A sum of digits that cannot wrap is zero only if every digit is. -/
def Shape.zeroed (k : Shape) (x : Term) : Term → Bool
  | .bin .eq y b =>
    let l := lin k.ev y
    k.ev b == some 0 && l.xs.any (fun d => d.2 == x && 0 < d.1) && l.c + k.total l.xs < 2^32
  | _ => false

theorem dot_mem {u xs} {d : Nat × Term} (h : d ∈ xs) : d.1 * (d.2.val u % 2^32) ≤ dot u xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [dot,List.map_cons,List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem zeroed_sound {k : Shape} {u x t} (s : k.sound u) (h : t.val u ≠ 0) (ok : k.zeroed x t) :
    x.val u % 2^32 = 0 := by
  unfold Shape.zeroed at ok
  split at ok <;> try contradiction
  rename_i y b
  simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hb,d,mem,rfl,pos⟩,small⟩ := ok
  have zero : y.val u = b.val u := test_true h
  rw [s.ev _ 0 hb u rfl] at zero
  have eq := lin_sound s.ev y
  have le := total_sound s (lin k.ev y).xs
  have one := dot_mem (u := u) mem
  rw [zero,Nat.mod_eq_of_lt (by simp only [Lin.val]; omega)] at eq
  simp only [Lin.val] at eq
  have none_ : d.1 * (d.2.val u % 2^32) = 0 := by omega
  exact (Nat.mul_eq_zero.mp none_).resolve_left (by omega)

/-- The value of `x`, if an equality on the path or a unit range fixes it. -/
def Shape.pin (k : Shape) (path : Path) (x : Term) : Option Nat :=
  if (x == .tid && k.lanes == 1) || (x == .cta && k.grid == 1) || path.any (k.zeroed x) then some 0
  else path.findSome? fun
    | .bin .eq y b => if y == .low x then k.ev b else none
    | .bin .lt y b => if y == .low x && k.ev b == some 1 then some 0 else none
    | _ => none

theorem pin_sound {k : Shape} {u path x n} (s : k.sound u) (h : Holds u path)
    (ok : k.pin path x = some n) : x.val u % 2^32 = n := by
  unfold Shape.pin at ok
  split at ok
  · rename_i one
    cases Option.some.inj ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at one
    have := s.cta
    have := s.tid
    rcases one with (⟨rfl,_⟩|⟨rfl,_⟩)|one
    · simp only [Term.val,Term.eval]; omega
    · simp only [Term.val,Term.eval]; omega
    · obtain ⟨t,ht,ok⟩ := List.any_eq_true.mp one
      exact zeroed_sound s (h t ht) ok
  · obtain ⟨t,ht,ok⟩ := List.exists_of_findSome?_eq_some ok
    have hh := h t ht
    split at ok <;> try contradiction
    · split at ok <;> try contradiction
      rename_i hy
      cases beq_iff_eq.mp hy
      rw [← s.ev _ n ok u rfl]
      exact test_true hh
    · split at ok <;> try contradiction
      rename_i b hy
      simp only [Bool.and_eq_true,beq_iff_eq] at hy
      obtain ⟨rfl,hb⟩ := hy
      cases Option.some.inj ok
      have : x.val u % 2^32 < b.val u := test_true hh
      rw [s.ev _ 1 hb u rfl] at this
      omega

/-- Tighten an exclusive bound of the word `x` by the comparisons on a path. -/
def Shape.cap (k : Shape) (path : Path) (x : Term) (own : Nat) : Nat :=
  path.foldl (fun n t => match t with
    | .bin .lt y b => if y == .low x then min n ((k.ev b).getD n) else n
    | .bin .le y b => if y == .low x then min n (((k.ev b).map (· + 1)).getD n) else n
    | _ => n) own

theorem cap_sound {k : Shape} {u path x n} (s : k.sound u) (h : Holds u path)
    (own : x.val u % 2^32 < n) : x.val u % 2^32 < k.cap path x n := by
  unfold Shape.cap
  induction path generalizing n with
  | nil => exact own
  | cons t ts ih =>
    rw [List.foldl_cons]
    refine ih (fun _ m => h _ (List.mem_cons_of_mem _ m)) ?_
    have ht := h t (by simp)
    split
    · split
      · rename_i b hy
        cases beq_iff_eq.mp hy
        rw [Nat.lt_min]
        refine ⟨own,?_⟩
        cases e : k.ev b with
        | none => exact own
        | some m =>
          have : x.val u % 2^32 < b.val u := test_true ht
          rwa [s.ev _ m e u rfl] at this
      · exact own
    · split
      · rename_i b hy
        cases beq_iff_eq.mp hy
        rw [Nat.lt_min]
        refine ⟨own,?_⟩
        cases e : k.ev b with
        | none => exact own
        | some m =>
          have : x.val u % 2^32 ≤ b.val u := test_true ht
          rw [s.ev _ m e u rfl] at this
          exact Nat.lt_succ_of_le this
      · exact own
    · exact own

/-- An exclusive bound of the word `x`. -/
def Shape.bound (k : Shape) (path : Path) (x : Term) : Nat :=
  k.cap path x <| match x with
    | .tid => k.lanes
    | .cta => k.grid
    | .low y => k.bound path y
    | .bin .band _ (.num n) => n + 1
    | .bin .shr y (.num n) => (k.bound path y - 1) / 2^(min 32 n) + 1
    | .bin .div32 y m =>
      if (k.ev m).any (fun n => 0 < n && n < 2^32) then
        (k.bound path y - 1) / (k.ev m).getD 1 + 1
      else 2^32
    | _ => 2^32

theorem bound_sound {k : Shape} {u path x} (s : k.sound u) (h : Holds u path) :
    x.val u % 2^32 < k.bound path x := by
  induction x using Shape.bound.induct
  rename_i x ih
  unfold Shape.bound
  refine cap_sound s h ?_
  split
  · exact Nat.lt_of_le_of_lt (Nat.mod_le ..) s.tid
  · exact Nat.lt_of_le_of_lt (Nat.mod_le ..) s.cta
  · rename_i y
    change y.val u % 2^32 % 2^32 < _
    rw [Nat.mod_mod]
    exact ih
  · rename_i a n
    have := @Nat.and_le_right (a.val u) n
    change (a.val u &&& n) % 2^32 % 2^32 < n + 1
    omega
  · rename_i y n
    change ((y.val u % 2^32) >>> min 32 n) % 2^32 < _
    rw [Nat.shiftRight_eq_div_pow]
    change y.val u % 2^32 < k.bound path y at ih
    exact Nat.lt_succ_of_le (Nat.le_trans (Nat.mod_le ..) (Nat.div_le_div_right (by omega)))
  · rename_i y m
    split
    · rename_i hm
      obtain ⟨n,hn,hr⟩ := (Option.any_eq_true ..).mp hm
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hr
      rw [hn,Option.getD_some]
      change (y.val u % 2^32) / (m.val u % 2^32) % 2^32 < _
      rw [s.ev _ n hn u rfl,Nat.mod_eq_of_lt hr.2]
      change y.val u % 2^32 < k.bound path y at ih
      exact Nat.lt_succ_of_le (Nat.le_trans (Nat.mod_le ..) (Nat.div_le_div_right (by omega)))
    · omega
  · omega

def Shape.reach (k : Shape) (path : Path) (xs : List (Nat × Term)) : Nat :=
  (xs.map fun x => x.1 * (k.bound path x.2 - 1)).sum

theorem reach_sound {k : Shape} {u path} (s : k.sound u) (h : Holds u path) (xs) :
    dot u xs ≤ k.reach path xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [dot,Shape.reach,List.map_cons,List.sum_cons] at ih ⊢
    have := bound_sound (x := x.2) s h
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) ih

/-- Replace fixed words by numbers. A loop counter becomes its number of
    completed steps, scaled by the step, plus its value on entry. -/
def Shape.settle (k : Shape) (path : Path) (x : Term) : Lin :=
  match k.pin path x with
  | some n => ⟨n,[]⟩
  | none =>
    let steps := path.findSome? fun
      | .bin .eq (.bin .rem32 y m) (.bin .rem32 i m') =>
        if y == .low x && m == m' then do
          let n ← k.ev m
          let entry := lin k.ev i
          guard (0 < n && n < 2^32 && entry.c + k.reach path entry.xs < n)
          return ⟨entry.c,(n,.bin .div32 (.low x) m) :: entry.xs⟩
        else none
      | _ => none
    steps.getD ⟨0,[(1,x)]⟩

theorem settle_sound {k : Shape} {u path} (s : k.sound u) (h : Holds u path) (x : Term) :
    (k.settle path x).val u % 2^32 = x.val u % 2^32 := by
  unfold Shape.settle
  split
  · rename_i n hn
    simp [Lin.val,dot,← pin_sound s h hn]
  dsimp only
  cases e : List.findSome? _ path with
  | none => exact lin_atom ..
  | some l =>
    obtain ⟨t,ht,ok⟩ := List.exists_of_findSome?_eq_some e
    split at ok <;> try contradiction
    rename_i y m i m'
    split at ok <;> try contradiction
    rename_i same
    simp only [Bool.and_eq_true,beq_iff_eq] at same
    obtain ⟨rfl,rfl⟩ := same
    simp only [guard,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨n,hn,_,hg,ok⟩ := ok
    split at hg <;> try contradiction
    rename_i hg'
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hg'
    obtain ⟨⟨pos,small⟩,room⟩ := hg'
    cases Option.some.inj ok
    have hh : (x.val u % 2^32) % 2^32 % (m.val u % 2^32) = i.val u % 2^32 % (m.val u % 2^32) :=
      test_true (h _ ht)
    have hm := s.ev _ n hn u rfl
    rw [hm,Nat.mod_eq_of_lt small,Nat.mod_mod] at hh
    have entry := lin_sound s.ev i
    have le := reach_sound s h (lin k.ev i).xs
    have exact_ : (lin k.ev i).val u = i.val u % 2^32 := by
      rw [← entry]
      exact (Nat.mod_eq_of_lt (by unfold Lin.val; omega)).symm
    have lt : (lin k.ev i).val u < n := by unfold Lin.val; omega
    rw [← exact_,Nat.mod_eq_of_lt lt] at hh
    have q : (Term.bin .div32 (.low x) m).val u = (x.val u % 2^32) / n := by
      change (x.val u % 2^32) % 2^32 / (m.val u % 2^32) = _
      rw [hm,Nat.mod_eq_of_lt small,Nat.mod_mod]
    have dm := Nat.div_add_mod (x.val u % 2^32) n
    have ql : (x.val u % 2^32) / n < 2^32 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega)
    change ((lin k.ev i).c + dot u ((n,_) :: (lin k.ev i).xs)) % 2^32 = _
    simp only [Lin.val,dot,List.map_cons,List.sum_cons] at hh ⊢
    rw [q,Nat.mod_eq_of_lt ql]
    omega

/-- The digits of an element index, most significant first. -/
def Shape.form (k : Shape) (path : Path) (t : Term) : Lin :=
  let l : Lin := (lin k.ev t).xs.foldl (fun l x => l.add ((k.settle path x.2).scale x.1)) ⟨(lin k.ev t).c,[]⟩
  ⟨l.c,sortDigits (l.xs.filter (·.1 % 2^32 != 0))⟩

theorem dot_filter (u : Input) (xs : List (Nat × Term)) :
    dot u (xs.filter (·.1 % 2^32 != 0)) % 2^32 = dot u xs % 2^32 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    split
    · simp only [dot,List.map_cons,List.sum_cons] at ih ⊢
      omega
    · rename_i hz
      have hz : x.1 % 2^32 = 0 := by simpa using hz
      rw [ih]
      simp only [dot,List.map_cons,List.sum_cons]
      rw [Nat.add_mod,Nat.mul_mod,hz]
      simp

theorem form_sound {k : Shape} {u path} (s : k.sound u) (h : Holds u path) (t : Term) :
    (k.form path t).val u % 2^32 = t.val u % 2^32 := by
  rw [← lin_sound s.ev t]
  unfold Shape.form
  have step (xs : List (Nat × Term)) (l : Lin) :
      (xs.foldl (fun (l : Lin) x => l.add ((k.settle path x.2).scale x.1)) l).val u % 2^32 =
        (l.val u + dot u xs) % 2^32 := by
    induction xs generalizing l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,ih,Lin.val_add,Lin.val_scale]
      have e := mul_residue (a := x.1) (c := x.1) rfl (settle_sound s h x.2)
      have e' := mul_residue (a := x.1) (c := x.1) (n := 2^32) rfl (Nat.mod_mod (x.2.val u) (2^32))
      simp only [dot,List.map_cons,List.sum_cons]
      omega
  have := step (lin k.ev t).xs ⟨(lin k.ev t).c,[]⟩
  dsimp only
  generalize List.foldl _ _ _ = l at this ⊢
  have f := dot_filter u l.xs
  simp only [Lin.val,dot_sort] at this ⊢
  have : dot u [] = 0 := rfl
  omega

/-- Name a lane or group digit independently of the low-word casts
    introduced by register moves. Shifts and masks still name distinct digits. -/
def lane : Term → Option Term
  | .tid => some .tid
  | .cta => some .cta
  | .low x => lane x
  | .bin .shr x (.num n) => (lane x).map fun t => .bin .shr t (.num n)
  | .bin .band x (.num n) => (lane x).map fun t => .bin .band t (.num n)
  | _ => none

theorem lane_digit_sound {x t} (h : lane x = some t) (u : Input) :
    x.val u % 2^32 = t.val u % 2^32 := by
  induction x using lane.induct generalizing t <;> rw [lane] at h <;> try assumption
  · cases Option.some.inj h; rfl
  · cases Option.some.inj h; rfl
  · rename_i x ih
    change x.val u % 2^32 % 2^32 = _
    rw [Nat.mod_mod,ih h]
  · rename_i x n ih
    obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
    change ((x.val u % 2^32) >>> min 32 n) % 2^32 = _
    rw [ih hd]; rfl
  · rename_i x n ih
    obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
    change (x.val u &&& n) % 2^32 % 2^32 = (d.val u &&& n) % 2^32 % 2^32
    rw [Nat.mod_mod,Nat.mod_mod,Nat.and_mod_two_pow,Nat.and_mod_two_pow,ih hd]
  · contradiction

def laneDigits (xs : List (Nat × Term)) : List Term := xs.filterMap fun d => lane d.2

/-- Line up the digits of two indices. Each scale exceeds everything that the
    digits and the rest `r` below it can add up to, so a sum determines them. -/
def Shape.align (k : Shape) (p q : Path) : List (Nat × Term) → List (Nat × Term) → Nat → Option Nat
  | [],[],r => some r
  | (i,x) :: xs,(j,y) :: ys,r => do
    let below ← k.align p q xs ys r
    guard (i == j && lane x == lane y && below ≤ i)
    return i * (max (k.bound p x) (k.bound q y) - 1) + below
  | _,_,_ => none

theorem scaled_digits {k x y a b r : Nat} (ha : a < r) (hb : b < r) (hr : r ≤ k)
    (h : k * x + a = k * y + b) : x = y ∧ a = b := by
  have hx : (k * x + a) / k = x := by
    rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]
  have hy : (k * y + b) / k = y := by
    rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]
  have : x = y := by rw [← hx,h,hy]
  subst y
  exact ⟨rfl,by omega⟩

theorem align_sound {k : Shape} {u v p q} (su : k.sound u) (sv : k.sound v) (hu : Holds u p)
    (hv : Holds v q) {xs ys r n} (ok : k.align p q xs ys r = some n) {a b} (ha : a < r) (hb : b < r) :
    dot u xs + a < n ∧ dot v ys + b < n ∧ (dot u xs + a = dot v ys + b → a = b ∧
      ∀ t ∈ laneDigits xs, t.val u % 2^32 = t.val v % 2^32) := by
  induction xs, ys, r using Shape.align.induct generalizing n with
  | case1 r =>
    cases Option.some.inj ok
    simp [dot,ha,hb,laneDigits]
  | case2 i x xs j y ys r ih =>
    simp only [Shape.align,guard,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨m,hm,_,hg,ok⟩ := ok
    split at hg <;> try contradiction
    rename_i hg'
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hg'
    obtain ⟨⟨rfl,hl⟩,room⟩ := hg'
    cases Option.some.inj ok
    obtain ⟨la,lb,inj⟩ := ih hm ha hb
    have bx := bound_sound (x := x) su hu
    have by_ := bound_sound (x := y) sv hv
    have mx := Nat.mul_le_mul_left i (show x.val u % 2^32 ≤ max (k.bound p x) (k.bound q y) - 1 by omega)
    have my := Nat.mul_le_mul_left i (show y.val v % 2^32 ≤ max (k.bound p x) (k.bound q y) - 1 by omega)
    simp only [dot,List.map_cons,List.sum_cons] at la lb inj ⊢
    refine ⟨by omega,by omega,fun eq => ?_⟩
    rw [Nat.add_assoc,Nat.add_assoc] at eq
    obtain ⟨same,eq⟩ := scaled_digits la lb room eq
    obtain ⟨rest,lanes⟩ := inj eq
    refine ⟨rest,fun t mem => ?_⟩
    obtain ⟨d,mem,hd⟩ := List.mem_filterMap.mp mem
    rcases List.mem_cons.mp mem with rfl | mem
    · change lane x = some t at hd
      rw [← lane_digit_sound hd u,← lane_digit_sound (hl.symm.trans hd) v]
      exact same
    · exact lanes t (List.mem_filterMap.mpr ⟨d,mem,hd⟩)
  | case3 => simp [Shape.align] at ok

/-- An element of `span` words starting at the index, all inside the store. -/
structure Cells where
  form : Lin
  span : Nat

/-- A right shift and its complementary mask recover the whole word. -/
theorem split_lane {x : Term} {u v : Input} {s : Nat} (hs : s < 32)
    (hi : (Term.bin .shr x (.num s)).val u % 2^32 = (Term.bin .shr x (.num s)).val v % 2^32)
    (lo : (Term.bin .band x (.num (2^s-1))).val u % 2^32 =
      (Term.bin .band x (.num (2^s-1))).val v % 2^32) :
    x.val u % 2^32 = x.val v % 2^32 := by
  have le := Nat.le_of_lt hs
  have small (a b : Nat) : a % 2^32 / b < 2^32 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega)
  have rem (a : Nat) : a % 2^s < 2^32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.pow_le_pow_right (by decide) le)
  simp only [Term.val,Term.eval,Bin.eval,Nat.min_eq_right le,Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (small ..)] at hi
  simp only [Term.val,Term.eval,Bin.eval,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (rem _)] at lo
  have recover (a : Nat) := Nat.div_add_mod (a % 2^32) (2^s)
  simp only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le)] at recover
  exact (recover (x.val u)).symm.trans (by unfold Term.val; rw [hi,lo]; exact recover (x.val v))

/-- A coordinate is fixed by a whole digit, by both parts of a bit split,
    or by matching path conditions. -/
def Shape.separates (k : Shape) (p q : Path) (xs : List (Nat × Term)) (x : Term) : Bool :=
  let ds := laneDigits xs
  ds.contains x || (ds.any fun
    | .bin .shr y (.num s) => y == x && 0 < s && s < 32 && ds.contains (.bin .band x (.num (2^s-1)))
    | _ => false) || ((k.pin p x).isSome && k.pin p x == k.pin q x)

theorem separates_sound {k : Shape} {u v p q xs x} (su : k.sound u) (sv : k.sound v)
    (hu : Holds u p) (hv : Holds v q) (lanes : ∀ t ∈ laneDigits xs, t.val u % 2^32 = t.val v % 2^32)
    (h : k.separates p q xs x) : x.val u % 2^32 = x.val v % 2^32 := by
  simp only [Shape.separates,List.contains_iff_mem,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with (mem | ⟨t,mem,split⟩) | pinned
  · exact lanes x mem
  · split at split <;> try contradiction
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.contains_iff_mem] at split
    obtain ⟨⟨⟨rfl,_⟩,hs⟩,lo⟩ := split
    exact split_lane hs (lanes _ mem) (lanes _ lo)
  · obtain ⟨some_,same⟩ := Bool.and_eq_true_iff.mp pinned
    obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp some_
    have same := beq_iff_eq.mp same
    rw [pin_sound su hu hn,pin_sound sv hv (same ▸ hn)]

/-- When an entire coordinate is present, a lower mask or shift of it
    need not be recoverable. Count it in the remaining span as before. -/
def laneUnit (xs : List (Nat × Term)) : Nat :=
  let tid := xs.any (·.2 == .tid)
  let cta := xs.any (·.2 == .cta)
  xs.foldl (fun n d =>
    let needed := match lane d.2 with
      | some .tid | some .cta => true
      | some (.bin _ .tid _) => !tid
      | some (.bin _ .cta _) => !cta
      | _ => false
    if needed then min n d.1 else n) (2^32)

/-- Digits below the least significant lane digit only blur the position. -/
def Shape.disjoint (k : Shape) (localOnly : Bool) (p q : Path) (a b : Cells) : Bool :=
  let unit := laneUnit (a.form.xs ++ b.form.xs)
  let ah := a.form.xs.takeWhile (·.1 ≥ unit)
  let al := a.form.xs.dropWhile (·.1 ≥ unit)
  let bh := b.form.xs.takeWhile (·.1 ≥ unit)
  let bl := b.form.xs.dropWhile (·.1 ≥ unit)
  let shift := (b.form.c + 2^32 - a.form.c % 2^32) % 2^32
  let rest := max (k.reach p al + a.span) (shift + k.reach q bl + b.span)
  k.separates p q ah .tid && (localOnly || k.separates p q ah .cta) &&
    (k.align p q ah bh rest).any (· ≤ 2^32)

theorem disjoint_sound {k : Shape} {u v p q} (su : k.sound u) (sv : k.sound v) (hu : Holds u p)
    (hv : Holds v q) {a b : Cells} {localOnly : Bool} (cta : localOnly → u.cta = v.cta) (ok : k.disjoint localOnly p q a b) {i j : Nat} (hi : i < a.span)
    (hj : j < b.span) (eq : (a.form.val u + i) % 2^32 = (b.form.val v + j) % 2^32) :
    u.tid = v.tid ∧ u.cta = v.cta := by
  unfold Shape.disjoint at ok
  dsimp only at ok
  generalize laneUnit _ = unit at ok
  simp only [Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ht,hc⟩,n,hn,small⟩ := ok
  have ea := congrArg (dot u) (List.takeWhile_append_dropWhile (p := fun x : Nat × Term => decide (x.1 ≥ unit)) (l := a.form.xs))
  have eb := congrArg (dot v) (List.takeWhile_append_dropWhile (p := fun x : Nat × Term => decide (x.1 ≥ unit)) (l := b.form.xs))
  rw [dot_append] at ea eb
  have ra := reach_sound su hu (a.form.xs.dropWhile fun x => decide (x.1 ≥ unit))
  have rb := reach_sound sv hv (b.form.xs.dropWhile fun x => decide (x.1 ≥ unit))
  generalize shifted : (b.form.c + 2^32 - a.form.c % 2^32) % 2^32 = d at hn
  obtain ⟨la,lb,inj⟩ := align_sound su sv hu hv hn
    (a := dot u (a.form.xs.dropWhile fun x => decide (x.1 ≥ unit)) + i)
    (b := d + dot v (b.form.xs.dropWhile fun x => decide (x.1 ≥ unit)) + j) (by omega) (by omega)
  simp only [Lin.val] at eq
  obtain ⟨_,lanes⟩ := inj (by omega)
  have tid : u.tid % 2^32 = v.tid % 2^32 := separates_sound su sv hu hv lanes ht
  have cta : u.cta % 2^32 = v.cta % 2^32 := by
    rcases Bool.or_eq_true_iff.mp hc with h | h
    · rw [cta h]
    · exact separates_sound su sv hu hv lanes h
  have := su.tid; have := su.cta; have := su.grid; have := su.lanes
  have := sv.tid; have := sv.cta
  omega

end MallowCert.Ptx
