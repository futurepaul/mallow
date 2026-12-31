import MallowCert.Spirv.Machine

namespace MallowCert.Spirv

abbrev Path := List (Term × Term)

def Holds (p : Policy) (a : Launch) (u : Input) (path : Path) : Prop :=
  ∀ e ∈ path, e.1.eval p a u < e.2.eval p a u

def assume (path : Path) (yes : Bool) : Term → Path
  | .bin .lt x y => if yes then (x,y)::path else path
  | .bin .gt x y => if yes then (y,x)::path else path
  | .bin .ge x y => if yes then path else (x,y)::path
  | .bin .le x y => if yes then path else (y,x)::path
  | _ => path

theorem assume_sound {p a u path t} (h : Holds p a u path) :
    Holds p a u (assume path (decide (t.eval p a u ≠ 0)) t) := by
  unfold assume
  split <;> try exact h
  all_goals
    split <;> try exact h
    intro e he
    rcases List.mem_cons.mp he with rfl | mem
    · simp [Term.eval,Bin.eval] at *; assumption
    · exact h e mem

def Term.before (d : Nat) : Term → Bool
  | .unknown k => k < d
  | .bin _ x y => x.before d && y.before d
  | _ => true

theorem Term.before_eval {d t} (h : Term.before d t) (p a u i) :
    t.eval p a (u.turn d i) = t.eval p a u := by
  induction t <;> try rfl
  case unknown k => simp [Term.eval,Input.turn,show k < d by simpa [before] using h]
  case bin op x y ih jh =>
    simp [before] at h
    simp [eval,ih h.1,jh h.2]

def loopPath (path : Path) (d : Nat) (bound : Term) : Path :=
  (.unknown d,bound) :: path.filter fun (x,y) => x.before d && y.before d

theorem loopPath_sound {p a u path d i bound} (h : Holds p a u path)
    (before : Term.before d bound) (lt : i < bound.eval p a u % 2^32) :
    Holds p a (u.turn d i) (loopPath path d bound) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | mem
  · change (Term.unknown d).eval p a (u.turn d i) < bound.eval p a (u.turn d i)
    rw [Term.before_eval before]
    simp [Term.eval,Input.turn]
    omega
  · simp only [List.mem_filter,Bool.and_eq_true] at mem
    rw [Term.before_eval mem.2.1,Term.before_eval mem.2.2]
    exact h _ mem.1

def Term.uniform : Term → Bool
  | .tid | .gid | .unknown _ => false
  | .bin _ x y => x.uniform && y.uniform
  | _ => true

theorem uniform_eval {t : Term} (h : t.uniform) (p a u v) :
    t.eval p a u = t.eval p a v := by
  induction t <;> try rfl
  all_goals simp [Term.uniform] at h
  case bin op x y ih jh => simp [Term.eval,ih h.1,jh h.2]

/-- A singleton bitmask intersected with a completely unknown word. -/
def masked (k : Nat) := (Tnum.unknown.and (Tnum.const (BitVec.ofNat 64 k))).mask.toNat

theorem masked_sound (x k : Nat) (hk : k < 2^64) : x &&& k ≤ masked k := by
  have eq (v : BitVec 64) : (Tnum.unknown.and (Tnum.const v)).mask = v := by
    unfold Tnum.and Tnum.unknown Tnum.const; bv_decide
  rw [masked,eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hk]
  exact Nat.and_le_right

def refine (x : Term) (n : Nat) : Path → Nat
  | [] => n
  | (y,.num k)::xs => if x = y then min (k-1) (refine x n xs) else refine x n xs
  | _::xs => refine x n xs

theorem refine_sound {p a u path x n} (h : Holds p a u path) (le : Term.eval p a u x ≤ n) :
    x.eval p a u ≤ refine x n path := by
  induction path with
  | nil => exact le
  | cons z zs ih =>
    have h₀ := h z (by simp)
    have h₁ := ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
    obtain ⟨l,r⟩ := z
    cases r <;> simp only [refine] <;> try exact h₁
    split <;> try exact h₁
    subst x
    simp [Term.eval] at h₀
    omega

def binHi (op : Bin) (a b : Nat) (y : Term) : Nat :=
  match op with
  | .add => a+b
  | .mul => a*b
  | .band => match y with
    | .num k => if k < 2^64 then masked k else b
    | _ => min a b
  | _ => 2^32-1

def upper (p : Policy) (path : Path) : Term → Nat
  | .num n => n
  | .tid => refine .tid (p.threads-1) path
  | .bin op x y => refine (.bin op x y) (binHi op (upper p path x) (upper p path y) y) path
  | t => refine t (2^32-1) path

theorem binHi_sound {p a u x y m n} (hx : Term.eval p a u x ≤ m) (hy : Term.eval p a u y ≤ n)
    (op : Bin) : op.eval (x.eval p a u) (y.eval p a u) ≤ binHi op m n y := by
  cases op <;> simp only [binHi,Bin.eval] <;> try omega
  case mul => exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul hx hy)
  case band =>
    split
    · split
      · exact masked_sound _ _ (by assumption)
      · exact Nat.le_trans Nat.and_le_right hy
    · exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left hx,Nat.le_trans Nat.and_le_right hy⟩
  all_goals split <;> omega

theorem upper_sound {p a u path} (v : Conforms p a) (lane : u.lane < p.threads)
    (h : Holds p a u path) (x : Term) : x.eval p a u ≤ upper p path x := by
  have := v.group
  induction x with
  | num => exact Nat.le_refl _
  | bin op x y ih jh => rw [upper]; exact refine_sound h (binHi_sound ih jh op)
  | _ => simp only [upper]; apply refine_sound h; simp only [Term.eval]; omega

/-- An exact strict difference edge, or an interval contained in one. -/
def below (p : Policy) (path : Path) (x y : Term) :=
  path.any fun (l,r) => decide (r = y) &&
    (decide (x = l) || match l with
      | .num n => decide (upper p path x ≤ n)
      | _ => false)

theorem below_sound {p a u path x y} (v : Conforms p a) (lane : u.lane < p.threads)
    (h : Holds p a u path) (ok : below p path x y) :
    x.eval p a u < y.eval p a u := by
  obtain ⟨⟨l,r⟩,mem,ok⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨rfl,eq | test⟩ := ok
  · subst x; exact h _ mem
  · split at test <;> try contradiction
    exact Nat.lt_of_le_of_lt (Nat.le_trans (upper_sound v lane h x) (of_decide_eq_true test))
      (h _ mem)

def checkAccess (p : Policy) (path : Path) (m : Access) : Option String :=
  if m.shared then
    match p.shared[m.binding]? with
    | none => some "missing shared array"
    | some n => if upper p path m.index.term < n then none else some "shared array index out of bounds"
  else
    match p.buffers[m.binding]? with
    | none => some "missing storage binding"
    | some b =>
      if m.effect.writes && !b.writable then some "write to read-only storage buffer"
      else if m.offset p + 4 > b.stride then some "field exceeds ArrayStride"
      else if below p path m.index.term (.len m.binding) || below p path m.index.term (.len b.atLeast)
      then none else some s!"storage buffer {m.binding}: index not proved in bounds"

theorem element_grant {a : Launch} {r n stride i off wr write}
    (g : Core.Grant a.regions r (a.base r) (n*stride) wr)
    (hi : i < n) (hf : off+4 ≤ stride) (hw : write = true → wr = true) :
    Core.Grant a.regions r (a.base r + BitVec.ofNat 64 (i*stride+off)) 4 write := by
  have le := Nat.mul_le_mul_right stride (show i+1 ≤ n from hi)
  rw [Nat.add_mul,Nat.one_mul] at le
  apply g.part _ hw
  rw [BitVec.toNat_ofNat]; omega

theorem access_sound {p a u path m} (v : Conforms p a) (lane : u.lane < p.threads)
    (h : Holds p a u path) (ok : checkAccess p path m = none) :
    Safe p a (.access m.shared m.binding (m.index.term.eval p a u) (m.offset p)
      (m.effect.eval p a u)) := by
  simp only [Safe,Effect.eval_writes]
  unfold checkAccess at ok
  split at ok
  · rename_i sh
    simp only [sh,↓reduceIte,Access.offset]
    split at ok <;> try contradiction
    rename_i n hn
    split at ok <;> try contradiction
    have hi := Nat.lt_of_le_of_lt (upper_sound v lane h m.index.term) (by assumption : _ < n)
    exact ⟨⟨n,hn,hi⟩,by decide,element_grant (v.arrays _ _ hn) hi (by decide) (fun _ => rfl)⟩
  · rename_i sh
    simp only [Bool.not_eq_true] at sh
    split at ok <;> try contradiction
    rename_i b hb
    split at ok <;> try contradiction
    rename_i hw
    split at ok <;> try contradiction
    rename_i hoff
    split at ok <;> try contradiction
    rename_i proved
    have mode : m.effect.writes → b.writable := by simpa using hw
    obtain ⟨_,le,g⟩ := v.buffers _ _ hb
    have hi : m.index.term.eval p a u < a.lengths m.binding := by
      rcases Bool.or_eq_true_iff.mp proved with lt | lt
      · exact Nat.lt_of_lt_of_le (below_sound v lane h lt) (Nat.mod_le ..)
      · exact Nat.lt_of_lt_of_le (below_sound v lane h lt) (Nat.le_trans (Nat.mod_le ..) le)
    simp only [sh,Bool.false_eq_true,↓reduceIte,hb,Option.getD_some]
    exact ⟨⟨b,rfl,hi,mode⟩,by omega,element_grant g hi (by omega) mode⟩


def issue (p : Policy) (path : Path) : Code → Option String
  | .access _ m => checkAccess p path m
  | .seq x y => issue p path x <|> issue p path y
  | .branch _ c x y => issue p (assume path true c.term) x <|> issue p (assume path false c.term) y
  | .loop d _ hi _ body =>
    if hi.term.before d then issue p (loopPath path d hi.term) body else some "variant loop bound"
  | _ => none

theorem issue_sound {p a u path} (v : Conforms p a) (lane : u.lane < p.threads)
    (h : Holds p a u path) (code : Code) (ok : issue p path code = none) :
    ∀ e ∈ trace p a u code, Safe p a e := by
  induction code generalizing u path with
  | done | «calc» => simp [trace]
  | sync => simp [trace,Safe]
  | access d m => simpa [trace] using access_sound v lane h (m := m) ok
  | seq x y ih jh =>
    simp [issue] at ok
    exact fun e he => (List.mem_append.mp he).elim (ih lane h ok.1 e) (jh lane h ok.2 e)
  | branch d c x y ih jh =>
    simp [issue] at ok
    have fresh := assume_sound (t := c.term) h
    rw [trace]
    split
    · rename_i ne; simp [ne] at fresh; exact ih lane fresh ok.1
    · rename_i eq; simp [eq] at fresh; exact jh lane fresh ok.2
  | loop d lo hi acc body ih =>
    rw [issue] at ok
    split at ok <;> try contradiction
    rename_i before
    intro e he
    rw [trace] at he
    obtain ⟨i,mem,he⟩ := List.mem_flatMap.mp he
    simp [List.mem_range'] at mem
    exact ih (u := u.turn d i) lane (loopPath_sound h before (by omega)) ok e he

/-- A uniform condition can choose a schedule. A varying condition or trip
    count can only enclose barrier-free subtrees. Merges restore the caller's
    uniformity because the grammar forbids exits across a merge. -/
def syncOK (active : Bool) : Code → Bool
  | .sync _ => active
  | .seq x y => syncOK active x && syncOK active y
  | .branch _ c x y => syncOK (active && c.term.uniform) x && syncOK (active && c.term.uniform) y
  | .loop _ lo hi _ body => syncOK (active && lo.term.uniform && hi.term.uniform) body
  | _ => true

theorem sites_append (xs ys : List Event) : sites (xs ++ ys) = sites xs ++ sites ys := by
  simp [sites]

theorem no_sync {code} (ok : syncOK false code) (p a u) : sites (trace p a u code) = [] := by
  induction code generalizing u with
  | sync => contradiction
  | access | done | «calc» => rfl
  | seq x y ih jh =>
    simp [syncOK] at ok
    simp [trace,sites_append,ih ok.1,jh ok.2]
  | branch d c x y ih jh =>
    simp [syncOK] at ok
    rw [trace]; split
    · exact ih ok.1 u
    · exact jh ok.2 u
  | loop d lo hi acc body ih =>
    simp [syncOK] at ok
    rw [trace]
    dsimp only
    generalize List.range' _ _ = xs
    induction xs with
    | nil => rfl
    | cons i is step =>
      simp only [List.flatMap_cons,sites_append]
      rw [ih ok, step]; rfl

theorem sync_sound {code} (ok : syncOK true code) (p a u v) :
    sites (trace p a u code) = sites (trace p a v code) := by
  induction code generalizing u v with
  | sync | access | done | «calc» => rfl
  | seq x y ih jh =>
    simp [syncOK] at ok
    simp only [trace,sites_append,ih ok.1 u v,jh ok.2 u v]
  | branch d c x y ih jh =>
    simp [syncOK] at ok
    rw [trace,trace]
    cases hu : c.term.uniform
    · rw [hu] at ok
      split <;> split <;> simp [no_sync ok.1,no_sync ok.2]
    · rw [hu] at ok
      rw [uniform_eval hu p a u v]
      split
      · exact ih ok.1 u v
      · exact jh ok.2 u v
  | loop d lo hi acc body ih =>
    simp [syncOK] at ok
    by_cases hu : (lo.term.uniform && hi.term.uniform) = true
    · rw [hu] at ok
      obtain ⟨hl,hh⟩ := Bool.and_eq_true_iff.mp hu
      rw [trace,trace,uniform_eval hl p a u v,uniform_eval hh p a u v]
      dsimp only
      generalize List.range' _ _ = xs
      induction xs with
      | nil => rfl
      | cons i is step =>
        simp only [List.flatMap_cons,sites_append]
        rw [ih ok (u.turn d i) (v.turn d i),step]
    · rw [Bool.not_eq_true _ |>.mp hu] at ok
      have silent : syncOK false (.loop d lo hi acc body) := by simpa [syncOK] using ok
      rw [no_sync silent,no_sync silent]

def SafeModule (p : Policy) (m : Module) : Prop :=
  ∀ a, Conforms p a → ∀ inputs : Fin p.threads → Input, (∀ i, (inputs i).lane = i.val) →
    ∀ mem s, Reach (initial p a m.code inputs mem) s →
      Invariant p a s ∧ ((∀ i, s.pending i = []) ∨ ∃ t, Step s t) ∧
        ∀ t, Step s t → work t < work s

theorem certify_sound {p m} (pos : 0 < p.threads) (bounds : issue p [] m.code = none)
    (sync : syncOK true m.code) : SafeModule p m := by
  intro a v inputs lanes mem s reach
  have invariant : Invariant p a s := by
    induction reach with
    | initial =>
      constructor
      · intro i
        exact issue_sound v (by rw [lanes i]; exact i.isLt) (by simp [Holds]) m.code bounds
      · exact fun i j => sync_sound sync p a (inputs i) (inputs j)
    | next _ step ih => exact preserved ih step
  exact ⟨invariant,progress invariant,fun _ => decreases pos⟩

theorem SafeModule.readonly {p m} (ok : SafeModule p m) {a} (v : Conforms p a)
    {inputs : Fin p.threads → Input} (lanes : ∀ i, (inputs i).lane = i.val)
    {mem s} (reach : Reach (initial p a m.code inputs mem) s)
    {k b} (bound : p.buffers[k]? = some b) (ro : b.writable = false) :
    s.memory (region false k) = mem (region false k) := by
  induction reach with
  | initial => rfl
  | next prev step ih =>
    exact (readonly_step (ok a v inputs lanes mem _ prev).1 bound ro step).trans ih

/-- Progress plus the strictly decreasing schedule gives a finite path to
    return from every reachable state, independent of the scheduler. -/
theorem SafeModule.finish {p m} (ok : SafeModule p m) {a} (v : Conforms p a)
    {inputs : Fin p.threads → Input} (lanes : ∀ i, (inputs i).lane = i.val)
    {mem s} (reach : Reach (initial p a m.code inputs mem) s) :
    ∃ t, Reach s t ∧ ∀ i, t.pending i = [] := by
  obtain ⟨_,progress,dec⟩ := ok a v inputs lanes mem s reach
  rcases progress with done | ⟨t,st⟩
  · exact ⟨s,.initial,done⟩
  have lt := dec t st
  obtain ⟨last,steps,done⟩ := ok.finish v lanes (reach.next st)
  refine ⟨last,?_,done⟩
  clear done
  induction steps with
  | initial => exact Reach.next .initial st
  | next _ step ih => exact ih.next step
termination_by work s

end MallowCert.Spirv
