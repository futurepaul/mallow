import MallowCert.Spirv.Machine

namespace MallowCert.Spirv

abbrev Path := List (Term × Term)

def Holds (p : Policy) (a : Launch) (u : Input) (path : Path) : Prop :=
  ∀ e ∈ path, e.1.eval p a u < e.2.eval p a u

def assume (path : Path) (yes : Bool) : Term → Path
  | .bin .ne x (.num 0) | .bin .ne (.num 0) x => if yes then (.num 0,x)::path else path
  | .bin .eq x (.num 0) | .bin .eq (.num 0) x => if yes then path else (.num 0,x)::path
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
    · simp [Term.eval,Bin.eval] at * <;> first | assumption | grind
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

def binHi (op : Bin) (a b : Nat) : Nat :=
  match op with
  | .add => a+b
  | .mul => a*b
  | .xor => Core.RaceFree.xorLimit a b - 1
  | .band => min a b
  | _ => 2^32-1

def upper (p : Policy) (path : Path) : Term → Nat
  | .num n => n
  | .tid => refine .tid (p.threads-1) path
  | .bin op x y => refine (.bin op x y) (binHi op (upper p path x) (upper p path y)) path
  | t => refine t (2^32-1) path

theorem binHi_sound {p a u x y m n} (hx : Term.eval p a u x ≤ m) (hy : Term.eval p a u y ≤ n)
    (op : Bin) : op.eval (x.eval p a u) (y.eval p a u) ≤ binHi op m n := by
  cases op <;> simp only [binHi,Bin.eval] <;> try omega
  case mul => exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul hx hy)
  case xor => have := Core.RaceFree.xorLimit_sound hx hy; omega
  case band => exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left hx,Nat.le_trans Nat.and_le_right hy⟩
  all_goals split <;> omega

theorem upper_sound {p a u path} (v : Conforms p a) (lane : u.lane < p.threads)
    (h : Holds p a u path) (x : Term) : x.eval p a u ≤ upper p path x := by
  have := v.group
  induction x with
  | num => exact Nat.le_refl _
  | param i => exact refine_sound h (Nat.le_sub_one_of_lt (a.words i).toNat_lt)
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

def belowScalar (p : Policy) (path : Path) (x : Term) (binding : Nat) :=
  p.scalars.bounds.any fun (i,k) => k == binding && below p path x (.param i)

theorem belowScalar_sound {p a u path x k} (v : Conforms p a) (lane : u.lane < p.threads)
    (h : Holds p a u path) (ok : belowScalar p path x k) :
    x.eval p a u < a.lengths k := by
  obtain ⟨⟨i,j⟩,mem,test⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨rfl,lt⟩ := test
  exact Nat.lt_of_lt_of_le (below_sound v lane h lt) (v.scalars.bounds _ _ mem)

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
      else if below p path m.index.term (.len m.binding) || below p path m.index.term (.len b.atLeast) ||
          belowScalar p path m.index.term m.binding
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
      simp only [Bool.or_eq_true] at proved
      rcases proved with (lt | lt) | lt
      · exact Nat.lt_of_lt_of_le (below_sound v lane h lt) (Nat.mod_le ..)
      · exact Nat.lt_of_lt_of_le (below_sound v lane h lt) (Nat.le_trans (Nat.mod_le ..) le)
      · exact belowScalar_sound v lane h lt
    simp only [sh,Bool.false_eq_true,↓reduceIte,hb,Option.getD_some]
    exact ⟨⟨b,rfl,hi,mode⟩,by omega,element_grant g hi (by omega) mode⟩


/-- Undefined integer operations are checked even when their result is dead.
    A read or a phi contributes a fresh word, never a guessed constant. -/
def positiveLiteral : Term → Bool | .num n => n != 0 | _ => false

def calcIssue (p : Policy) (path : Path) : Calc → Option String
  | .param i t =>
    if p.scalars.fields[i]? = some t then none else some "invalid scalar parameter read"
  | .bin .udiv _ y =>
    if positiveLiteral y.term || below p path (.num 0) y.term
    then none else some "integer divisor may be zero"
  | .bin .shl _ y | .bin .shr _ y =>
    if upper p path y.term < 32 then none else some "shift requires a bounded count"
  | _ => none

def Defined (p : Policy) (a : Launch) (u : Input) : Code → Prop
  | .calc _ (.param i t) =>
    let r := region false p.buffers.length
    p.scalars.fields[i]? = some t ∧
      Core.Grant a.regions r (a.base r + BitVec.ofNat 64 (Core.GpuScalar.offset i)) 4 false
  | .calc _ (.bin .udiv _ y) => y.term.eval p a u ≠ 0
  | .calc _ (.bin .shl _ y) | .calc _ (.bin .shr _ y) => y.term.eval p a u < 32
  | .seq x y => Defined p a u x ∧ Defined p a u y
  | .branch _ c x y _ =>
    if c.term.eval p a u ≠ 0 then Defined p a u x else Defined p a u y
  | .loop d lo hi _ body =>
    ∀ i, lo.term.eval p a u % 2^32 ≤ i → i < hi.term.eval p a u % 2^32 →
      Defined p a (u.turn d i) body
  | _ => True

def issue (p : Policy) (path : Path) : Code → Option String
  | .calc _ rhs => calcIssue p path rhs
  | .access _ m => checkAccess p path m
  | .seq x y => issue p path x <|> issue p path y
  | .branch _ c x y _ => issue p (assume path true c.term) x <|> issue p (assume path false c.term) y
  | .loop d _ hi _ body =>
    if hi.term.before d then issue p (loopPath path d hi.term) body else some "variant loop bound"
  | _ => none

theorem issue_defined {p a u path} (v : Conforms p a) (lane : u.lane < p.threads)
    (h : Holds p a u path) (code : Code) (ok : issue p path code = none) :
    Defined p a u code := by
  induction code generalizing u path with
  | done | sync | access => trivial
  | «calc» d rhs =>
    cases rhs <;> try trivial
    case param i t =>
      simp only [issue,calcIssue] at ok
      split at ok <;> try contradiction
      exact ⟨by assumption,Core.GpuScalar.field_grant v.scalars (t := t) (by assumption)⟩
    case bin op x y =>
      cases op <;> try trivial
      case udiv =>
        simp only [issue,calcIssue] at ok
        split at ok <;> try contradiction
        rename_i good
        rcases Bool.or_eq_true_iff.mp good with pos|pos
        · simp only [Defined]; unfold positiveLiteral at pos; split at pos <;> try contradiction
          rename_i n e; rw [e]; exact bne_iff_ne.mp pos
        · exact Nat.ne_of_gt (show 0 < _ from below_sound (x := .num 0) v lane h pos)
      all_goals
        simp only [issue,calcIssue] at ok
        split at ok <;> try contradiction
        exact Nat.lt_of_le_of_lt (upper_sound v lane h _) (by assumption)
  | seq x y ih jh =>
    simp [issue] at ok
    exact ⟨ih lane h ok.1,jh lane h ok.2⟩
  | branch d c x y phis ih jh =>
    simp [issue] at ok
    have fresh := assume_sound (t := c.term) h
    rw [Defined]
    split
    · rename_i ne; simp [ne] at fresh; exact ih lane fresh ok.1
    · rename_i eq; simp [eq] at fresh; exact jh lane fresh ok.2
  | loop d lo hi acc body ih =>
    rw [issue] at ok
    split at ok <;> try contradiction
    rename_i before
    exact fun i _ lt => ih (u := u.turn d i) lane (loopPath_sound h before lt) ok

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
  | branch d c x y phis ih jh =>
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
  | .branch _ c x y _ => syncOK (active && c.term.uniform) x && syncOK (active && c.term.uniform) y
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
  | branch d c x y phis ih jh =>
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
  | branch d c x y phis ih jh =>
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

open Core (AccessKind AccessSpace)

/-- Only constant-index reads of immutable bindings and fetch-add by one
    can supply the extra dispatch inputs for tile and ticket indexing. -/
structure Sources where
  constants : List Nat := []
  tickets : List (Nat × Nat) := []
  writes : List Nat := []

/-- One fetch-add outside loops must be the only writer of its counter.
    Even a second atomic in a nested loop can reset the counter. -/
def Sources.ticket (src : Sources) (d : Nat) :=
  src.tickets.any fun (id,k) => id == d && src.writes.count k == 1

def Code.sources (p : Policy) : Code → Sources
  | .seq x y | .branch _ _ x y _ =>
    let a := x.sources p
    let b := y.sources p
    ⟨a.constants ++ b.constants,a.tickets ++ b.tickets,a.writes ++ b.writes⟩
  | .loop _ _ _ _ body => {writes := (body.sources p).writes}
  | .access d m =>
    if m.shared then {} else
    let writes := if m.effect.writes then [m.binding] else []
    match m.index.term,m.effect with
    | .num _,.load =>
      if p.buffers[m.binding]?.any (!·.writable) then {constants := [d]} else {}
    | .num _,.atomic .add x _ =>
      {writes, tickets := if x.term = .num 1 then [(d,m.binding)] else []}
    | _,_ => {writes}
  | _ => {}

structure Scope where
  path : Path := []
  leader : Bool := false
  single : Bool := false
  cut : Nat := 2^32

def Scope.branch (s : Scope) (yes : Bool) (t : Term) : Scope :=
  {s with path := assume s.path yes t
          leader := s.leader || (yes && decide (t = .bin .eq .tid (.num 0)))
          single := s.single || (yes && decide (t = .bin .eq .gid (.num 0)))}

def Scope.turn (s : Scope) (d : Nat) : Scope :=
  {s with cut := min d s.cut, path := s.path.filter fun (x,y) => x.before d && y.before d}

structure Scope.Valid (p : Policy) (a : Launch) (root u : Input) (s : Scope) : Prop where
  facts : Holds p a u s.path
  lane : u.lane = root.lane
  same : ∀ d < s.cut, u.word d = root.word d
  leader : s.leader → root.lane = 0
  single : s.single → (a.group*p.threads + root.lane) % 2^32 = 0

theorem Scope.Valid.branch {p a root u s} (h : Valid p a root u s) (t : Term) :
    Valid p a root u (s.branch (decide (t.eval p a u ≠ 0)) t) := by
  refine ⟨assume_sound h.facts,h.lane,h.same,?_,?_⟩
  · simp only [Scope.branch,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    rintro (yes | ⟨test,rfl⟩)
    · exact h.leader yes
    · simpa [Term.eval,Bin.eval,h.lane] using test
  · simp only [Scope.branch,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    rintro (yes | ⟨test,rfl⟩)
    · exact h.single yes
    · simpa [Term.eval,Bin.eval,h.lane] using test

theorem Scope.Valid.turn {p a root u s} (h : Valid p a root u s) (d i) :
    Valid p a root (u.turn d i) (s.turn d) := by
  refine ⟨?_,h.lane,?_,h.leader,h.single⟩
  · intro e he
    simp only [Scope.turn,List.mem_filter,Bool.and_eq_true] at he
    rw [Term.before_eval he.2.1,Term.before_eval he.2.2]
    exact h.facts _ he.1
  · intro k hk
    simp only [Scope.turn,Nat.lt_min] at hk
    simpa [Input.word,Input.turn,hk.1] using h.same k hk.2

def Scope.limit (s : Scope) (x : Term) : Option Nat :=
  s.path.findSome? fun
    | (y,.unknown d) => if x = y ∧ d < s.cut then some d else none
    | _ => none

theorem Scope.Valid.limit {p a root u s} (h : Valid p a root u s)
    {x n} (ok : s.limit x = some n) : x.eval p a u < root.word n := by
  obtain ⟨e,mem,found⟩ := List.exists_of_findSome?_eq_some ok
  split at found <;> try contradiction
  split at found <;> try contradiction
  rename_i test
  cases Option.some.inj found
  rw [test.1,← h.same _ test.2]
  exact h.facts _ mem

def Scope.tile (s : Scope) (src : Sources) (y w x k : Nat) : Option Tile := do
  guard (y < s.cut && w < s.cut && x < s.cut)
  let bottom ← s.limit (.bin .add (.unknown y) .group)
  let right ← s.limit (.bin .add (.bin .add (.unknown x) (.bin .mul (.unknown k) (.num 256))) .tid)
  guard ([y,w,x,bottom,right].all src.constants.contains)
  return ⟨y,w,x,bottom,right⟩

open Core.RaceFree (Bits coords)

/-- Lower decoded expressions to the common bit analysis. The right-shift
    rule needs a word bound since the mathematical evaluator uses Nat. -/
def Term.bits (p : Policy) (path : Path) : Term → Bits
  | .gid => Bits.source .gid (upper p path .gid + 1)
  | .tid => Bits.source .lane (upper p path .tid + 1)
  | .group => Bits.source .group (upper p path .group + 1)
  | .num n => Bits.mask Bits.unknown n
  | .bin .band x (.num m) => Bits.mask (x.bits p path) m
  | .bin .shl x (.num k) => Bits.left (x.bits p path) (k%32)
  | .bin .shr x (.num k) =>
    if upper p path x < 2^32 then Bits.right (x.bits p path) (k%32) else Bits.unknown
  | .bin .mul x (.num n) => Bits.scale (x.bits p path) n
  | .bin .bor x y => Bits.union (x.bits p path) (y.bits p path)
  | .bin .add x y => Bits.plus (x.bits p path) (y.bits p path)
  | x => Bits.bounded (upper p path x + 1)

theorem bits_sound {p a u path} (v : Conforms p a) (lane : u.lane < p.threads)
    (h : Holds p a u path) (x : Term) :
    Bits.Valid (coords a.group u.lane p.threads) (x.eval p a u) (x.bits p path) := by
  induction x using Term.bits.induct p path <;> rw [Term.bits] <;> try assumption
  · exact Bits.source_valid (axis := .gid) (Nat.lt_succ_of_le (upper_sound v lane h .gid))
  · exact Bits.source_valid (axis := .lane) (Nat.lt_succ_of_le (upper_sound v lane h .tid))
  · exact Bits.source_valid (axis := .group) (Nat.lt_succ_of_le (upper_sound v lane h .group))
  · rename_i n
    simpa only [Nat.and_self,Term.eval] using
      (Bits.opaque_valid (v := coords a.group u.lane p.threads) (x := n)).mask n
  · rename_i x m ih; exact ih.mask m
  · rename_i x k ih; exact (ih.left (k%32)).low
  · rename_i x k small ih
    rw [ite_eq_left small]
    have eq := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (upper_sound v lane h x) small)
    simpa only [eq,Term.eval,Bin.eval] using (ih.right (k%32)).low
  · rename_i small; rw [ite_eq_right small]; exact Bits.opaque_valid
  · rename_i x n ih; exact (ih.scale n).low
  · rename_i x y ih jh; exact (ih.union jh).low
  · rename_i x y ih jh; exact ih.plus jh
  · exact Bits.bounded_valid (Nat.lt_succ_of_le (Nat.le_trans (Nat.mod_le ..) (upper_sound v lane h _)))

def Scope.partition (s : Scope) (p : Policy) (idx : Term) : Owner :=
  .partition (Bits.layout (idx.bits p s.path) (upper p s.path .group + 1)
    (upper p s.path .tid + 1) (upper p s.path .gid + 1))

def Scope.owner (s : Scope) (p : Policy) (src : Sources) (idx : Term) : Owner :=
  if s.single then .single else match idx with
  | .gid => .globalId
  | .tid => .localId
  | .group => if s.leader then .groupLeader else .unknown
  | .unknown d => if d < s.cut && src.ticket d then .ticket d else .unknown
  | .bin .add (.bin .mul (.bin .add (.unknown y) .group) (.unknown w))
      (.bin .add (.bin .add (.unknown x) (.bin .mul (.unknown k) (.num 256))) .tid) =>
    match s.tile src y w x k with
    | some t => .tile t
    | none => .unknown
  | _ => s.partition p idx

theorem owner_sound {p a root u s} (h : Scope.Valid p a root u s) (src idx) :
    (s.owner p src idx).Owns p a root (idx.eval p a u) := by
  unfold Scope.owner
  split
  · exact h.single (by assumption)
  split
  · simp [Owner.Owns,Term.eval,h.lane]
  · exact h.lane
  · split
    · exact ⟨h.leader (by assumption),rfl⟩
    · trivial
  · split
    · rename_i ok
      exact h.same _ (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1)
    · trivial
  · rename_i y w x k
    split <;> try trivial
    rename_i t ok
    simp only [Scope.tile,guard,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,early,bottom,bot,right,col,_,_,ok⟩ := ok
    cases Option.some.inj ok
    split at early <;> try contradiction
    rename_i lt
    simp only [Bool.and_eq_true,decide_eq_true_eq] at lt
    have ry := h.limit bot
    have rx := h.limit col
    have word (j : Nat) : u.regs j % 2^32 = u.word j := rfl
    simp only [Term.eval,Bin.eval,word,h.same y lt.1.1,h.same w lt.1.2,h.same x lt.2,h.lane] at ry rx ⊢
    refine ⟨ry,_,rx,?_,?_⟩
    · dsimp only; omega
    · simp only [Tile.row,Nat.mod_add_mod]
  · intro v lane
    rw [← h.lane] at lane ⊢
    exact Bits.owns (bits_sound v lane h.facts idx)
      (Nat.lt_succ_of_le (upper_sound v lane h.facts .group))
      (Nat.lt_succ_of_le (upper_sound v lane h.facts .tid))
      (Nat.lt_succ_of_le (upper_sound v lane h.facts .gid))

def space (sh : Bool) (k epoch : Nat) : AccessSpace :=
  if sh then .shared (toString k) epoch else .global (toString k)

def enabled (p : Policy) (sh : Bool) (k : Nat) := sh || p.buffers[k]?.any (·.writable)

def Update.atomicOp : Update → Bool | .atomic .. => true | _ => false
def Effect.atomicOp : Effect → Bool | .atomic .. => true | _ => false

theorem Effect.atomic_eval (p a u e) : (Effect.eval p a u e).atomicOp = e.atomicOp := by
  cases e <;> rfl

structure RaceSite where
  space : AccessSpace
  kind : AccessKind
  atomic : Bool
  owner : Owner

/-- One log entry for each possible incoming epoch. Backedges take the
    last label of the previous iteration, never a fresh implicit barrier. -/
def collect (p : Policy) (src : Sources) (s : Scope) (ins : List Nat) : Code → List RaceSite
  | .access _ m =>
    if enabled p m.shared m.binding then
      ins.map fun k => ⟨space m.shared m.binding k,.ofWrite m.effect.writes,
        m.effect.atomicOp,s.owner p src m.index.term⟩
    else []
  | .seq x y => collect p src s ins x ++ collect p src s (x.ends.fromLabels ins) y
  | .branch _ c x y _ =>
    collect p src (s.branch true c.term) ins x ++ collect p src (s.branch false c.term) ins y
  | .loop d _ _ _ body => collect p src (s.turn d) (ins ++ body.ends.labels).eraseDups body
  | _ => []

def Covered (p : Policy) (a : Launch) (root : Input) (log : List RaceSite)
    (start : Nat) (es : List Event) : Prop :=
  ∀ pre sh k i off op post, es = pre ++ .access sh k i off op :: post → enabled p sh k →
    ∃ o, ⟨space sh k (phase start pre),.ofWrite op.writes,op.atomicOp,o⟩ ∈ log ∧
      o.Owns p a root i

theorem Covered.append {p a root log start xs ys}
    (left : Covered p a root log start xs) (right : Covered p a root log (phase start xs) ys) :
    Covered p a root log start (xs ++ ys) := by
  intro pre sh k i off op post eq en
  rcases List.append_eq_append_iff.mp eq with ⟨rest,rfl,h⟩ | ⟨rest,h,e⟩
  · rw [phase_append]
    exact right _ _ _ _ _ _ _ h en
  · cases rest with
    | nil => rw [List.append_nil] at h; subst xs; exact right [] sh k i off op post e.symm en
    | cons x xs =>
      simp only [List.cons_append,List.cons.injEq] at e
      rw [← e.1] at h
      exact left _ _ _ _ _ _ _ h en

theorem collect_sound {p a root u src s ins start log} (h : Scope.Valid p a root u s)
    (mem : start ∈ ins) (code : Code) (sub : collect p src s ins code ⊆ log) :
    Covered p a root log start (trace p a u code) := by
  induction code generalizing u s ins start with
  | done | «calc» => simp [Covered,trace]
  | sync pc =>
    intro pre sh k i off op post eq
    cases pre <;> simp [trace] at eq
  | access d m =>
    intro pre sh k i off op post eq en
    cases pre with
    | cons => simp [trace] at eq
    | nil =>
      simp only [trace,List.nil_append,List.cons.injEq,Event.access.injEq] at eq
      obtain ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩ := eq
      refine ⟨_,sub ?_,owner_sound h src _⟩
      rw [collect,ite_eq_left en,Effect.eval_writes,Effect.atomic_eval]
      exact List.mem_map_of_mem mem
  | seq x y ih jh =>
    rw [collect] at sub
    rw [trace]
    exact Covered.append (ih h mem (fun _ hx => sub (List.mem_append_left _ hx)))
      (jh h (phase_mem mem) (fun _ hy => sub (List.mem_append_right _ hy)))
  | branch d c x y phis ih jh =>
    rw [collect] at sub
    rw [trace]
    have test := h.branch c.term
    split
    · rename_i yes
      rw [decide_eq_true yes] at test
      exact ih test mem (fun _ hx => sub (List.mem_append_left _ hx))
    · rename_i no
      rw [decide_eq_false no] at test
      exact jh test mem (fun _ hy => sub (List.mem_append_right _ hy))
  | loop d lo hi acc body ih =>
    rw [collect] at sub
    rw [trace]
    dsimp only
    generalize List.range' _ _ = xs
    replace mem : start ∈ (ins ++ body.ends.labels).eraseDups := by simp [mem]
    induction xs generalizing start with
    | nil => simp [Covered]
    | cons i is step =>
      rw [List.flatMap_cons]
      apply Covered.append (ih (h.turn d i) mem sub)
      apply step
      rcases phase_sound p a (u.turn d i) start body with ⟨_,eq⟩ | last
      · rw [eq]; exact mem
      · simp [last]

def accessLog (p : Policy) (code : Code) := collect p (code.sources p) {} [0] code

def independent (p : Policy) (sp : AccessSpace) (s t : RaceSite) :=
  (s.atomic && t.atomic) || (s.owner == t.owner && s.owner.supported p sp)

def raceOK (p : Policy) (code : Code) := Core.RaceFree.groups RaceSite.space RaceSite.kind
  (fun sp => Core.RaceFree.pairs RaceSite.kind (independent p sp)) (accessLog p code)

def Conflict (x y : Update) : Prop :=
  (x.writes ∨ y.writes) ∧ ¬ (x.atomicOp ∧ y.atomicOp)

def Agreement (p : Policy) (code : Code) (u v : Input) : Prop :=
  ∀ s ∈ accessLog p code, s.owner.Agree u v

def stride (p : Policy) (sh : Bool) (k : Nat) :=
  if sh then 4 else (p.buffers[k]?.getD default).stride

/-- The host uses non-wrapping 32-bit global IDs. Ordinary ID-indexed
    kernels need no assumptions about read values. -/
def GlobalRaceFree (p : Policy) (code : Code) : Prop :=
  ∀ a b u v, Conforms p a → Conforms p b → FitsGrid p a u → FitsGrid p b v →
    (a.group,u.lane) ≠ (b.group,v.lane) → Agreement p code u v →
  ∀ k i j x y w z,
    .access false k i x w ∈ trace p a u code → .access false k j y z ∈ trace p b v code →
    Conflict w z →
    Core.RaceFree.Apart (i * stride p false k + x) 4 (j * stride p false k + y) 4

/-- No assumptions on loaded data are needed to separate shared accesses. -/
def SharedRaceFree (p : Policy) (code : Code) : Prop :=
  ∀ a u v, Conforms p a → FitsGrid p a u → FitsGrid p a v → u.lane ≠ v.lane →
  ∀ pre pre' post post' k i j x y w z,
    trace p a u code = pre ++ .access true k i x w :: post →
    trace p a v code = pre' ++ .access true k j y z :: post' →
    (sites pre).length = (sites pre').length → Conflict w z →
    Core.RaceFree.Apart (i * 4 + x) 4 (j * 4 + y) 4

def RaceFree (p : Policy) (m : Module) := GlobalRaceFree p m.code ∧ SharedRaceFree p m.code

theorem accessLog_sound (p a u code) :
    Covered p a u (accessLog p code) 0 (trace p a u code) :=
  collect_sound (s := {}) (src := code.sources p)
    ⟨by simp [Holds],rfl,fun _ _ => rfl,by simp,by simp⟩
    (ins := [0]) List.mem_cons_self code (List.Subset.refl _)

theorem separate_index {p code a b u v sh k i j x y w z pre pre' post post'}
    (race : raceOK p code) (ca : Conforms p a) (cb : Conforms p b)
    (hu : FitsGrid p a u) (hv : FitsGrid p b v)
    (ne : (space sh k (phase 0 pre)).distinct (a.group,u.lane) (b.group,v.lane))
    (same : space sh k (phase 0 pre) = space sh k (phase 0 pre'))
    (inputs : sh = false → Agreement p code u v)
    (left : trace p a u code = pre ++ .access sh k i x w :: post)
    (right : trace p b v code = pre' ++ .access sh k j y z :: post')
    (en : enabled p sh k) (conflict : Conflict w z) : i ≠ j := by
  intro eq
  subst j
  obtain ⟨l,ml,hl⟩ := accessLog_sound p a u code _ _ _ _ _ _ _ left en
  obtain ⟨r,mr,hr⟩ := accessLog_sound p b v code _ _ _ _ _ _ _ right en
  rw [← same] at mr
  have clash : (AccessKind.ofWrite w.writes).conflicts (.ofWrite z.writes) := by
    simpa [AccessKind.conflicts_iff,AccessKind.ofWrite] using conflict.1
  unfold raceOK at race
  have group := Core.RaceFree.groups_sound race ml mr rfl clash
  have pair := Core.RaceFree.pairs_sound group
    (List.mem_filter.mpr ⟨ml,by simp⟩) (List.mem_filter.mpr ⟨mr,by simp⟩) clash
  simp only [independent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at pair
  rcases pair with atomic | ⟨rfl,ok⟩
  · exact conflict.2 atomic
  · refine Owner.unique hu hv ca cb ne ok ?_ hl hr
    cases sh with
    | false => exact inputs rfl _ ml
    | true => cases l <;> first | trivial | contradiction

theorem race_sound {p m} (bounds : issue p [] m.code = none) (sync : syncOK true m.code)
    (race : raceOK p m.code) : RaceFree p m := by
  constructor
  · intro a b u v ca cb hu hv ne agree k i j x y w z left right conflict
    have lx := issue_sound ca hu.1 (by simp [Holds]) m.code bounds _ left
    have ly := issue_sound cb hv.1 (by simp [Holds]) m.code bounds _ right
    have en : enabled p false k := by
      rcases conflict.1 with h | h
      · obtain ⟨_,hb,_,hw⟩ := lx.1
        simp [enabled,hb,hw h]
      · obtain ⟨_,hb,_,hw⟩ := ly.1
        simp [enabled,hb,hw h]
    obtain ⟨pre,post,ex⟩ := List.append_of_mem left
    obtain ⟨pre',post',ey⟩ := List.append_of_mem right
    exact Core.RaceFree.fields_apart
      (separate_index (sh := false) (pre := pre) (pre' := pre') (k := k) race ca cb hu hv ne rfl (fun _ => agree) ex ey en conflict) lx.2.1 ly.2.1
  · intro a u v ca hu hv ne pre pre' post post' k i j x y w z left right count conflict
    have same := sync_sound sync p a u v
    rw [left,right] at same
    have label := phase_eq same count
    have lx := issue_sound ca hu.1 (by simp [Holds]) m.code bounds (.access true k i x w)
      (by rw [left]; exact List.mem_append_right _ List.mem_cons_self)
    have ly := issue_sound ca hv.1 (by simp [Holds]) m.code bounds (.access true k j y z)
      (by rw [right]; exact List.mem_append_right _ List.mem_cons_self)
    exact Core.RaceFree.fields_apart (separate_index (sh := true) (pre := pre) (pre' := pre') (k := k) race ca ca hu hv ⟨rfl,ne⟩
      (by rw [label]) (by simp) left right rfl conflict) lx.2.1 ly.2.1

/-- All three compute profiles run the same gate after decoding. -/
def checkKernel (p : Policy) (m : Module) (zero : String) : Except String Unit :=
  if p.threads = 0 then .error zero
  else if !syncOK true m.code then .error "divergent workgroup barrier"
  else match issue p [] m.code with
    | some msg => .error msg
    | none => if raceOK p m.code then .ok () else .error "conflicting storage or workgroup accesses (data race)"

theorem checkKernel_sound {p m zero} (ok : checkKernel p m zero = .ok ()) :
    SafeModule p m ∧ RaceFree p m ∧ syncOK true m.code := by
  unfold checkKernel at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i pos sync _ bounds race
  have uniform : syncOK true m.code := by simpa using sync
  exact ⟨certify_sound (by omega) bounds uniform,race_sound bounds uniform race,uniform⟩

theorem checkKernel_defined {p m zero} (ok : checkKernel p m zero = .ok ())
    {a u} (v : Conforms p a) (lane : u.lane < p.threads) : Defined p a u m.code := by
  unfold checkKernel at ok
  repeat' first | contradiction | split at ok
  exact issue_defined (path := []) v lane (by simp [Holds]) _ (by assumption)

end MallowCert.Spirv
