import MallowCert.Core.BailPurity

/-! Target-independent write footprints for a shared byte array. The slice
bounds check is separate. Reads may observe any byte, including live objects
before the window. Addresses use unbounded naturals, scratch is private, and
calls assume the declared footprint until discharged by a callee proof. -/

namespace MallowCert.Core.WriteWindow

abbrev Window := Nat × Nat
abbrev Memory := Nat → UInt8

def InWindow (w : Window) (addr len : Nat) : Prop :=
  w.1 ≤ addr ∧ addr + len ≤ w.2

def PreservesOutside (w : Window) (m₀ m₁ : Memory) : Prop :=
  ∀ i, (i < w.1 ∨ w.2 ≤ i) → m₁ i = m₀ i

def SubWindow (inner outer : Window) : Prop :=
  inner.2 ≤ inner.1 ∨ (outer.1 ≤ inner.1 ∧ inner.2 ≤ outer.2)

instance (w : Window) (addr len : Nat) : Decidable (InWindow w addr len) := by
  unfold InWindow
  infer_instance

instance (inner outer : Window) : Decidable (SubWindow inner outer) := by
  unfold SubWindow
  infer_instance

def subWindow (inner outer : Window) : Bool := decide (SubWindow inner outer)

variable {w inner outer : Window} {m₀ m₁ m₂ : Memory}

theorem PreservesOutside.trans (h : PreservesOutside w m₀ m₁)
    (k : PreservesOutside w m₁ m₂) : PreservesOutside w m₀ m₂ :=
  fun i hi => (k i hi).trans (h i hi)

theorem subWindow_preservesOutside (sub : SubWindow inner outer)
    (h : PreservesOutside inner m₀ m₁) : PreservesOutside outer m₀ m₁ := by
  unfold SubWindow at sub
  exact fun i hi => h i (by omega)

theorem emptyWindow_preservesAll (empty : w.2 ≤ w.1)
    (h : PreservesOutside w m₀ m₁) : m₁ = m₀ :=
  funext fun i => h i (by omega)

theorem readonly_subWindow (empty : inner.2 ≤ inner.1) : SubWindow inner outer :=
  .inl empty

theorem calls_compose {first second : Window}
    (a : SubWindow first outer) (b : SubWindow second outer)
    (h : PreservesOutside first m₀ m₁) (k : PreservesOutside second m₁ m₂) :
    PreservesOutside outer m₀ m₂ :=
  (subWindow_preservesOutside a h).trans (subWindow_preservesOutside b k)

/-- Every byte of a disjoint read, in either order of the windows. -/
theorem disjointWindows_nonInterfering {w₁ w₂ : Window} {addr len : Nat}
    (disjoint : w₁.2 ≤ w₂.1 ∨ w₂.2 ≤ w₁.1)
    (h : PreservesOutside w₁ m₀ m₁) (read : InWindow w₂ addr len) :
    ∀ offset < len, m₁ (addr + offset) = m₀ (addr + offset) := by
  unfold InWindow at read
  exact fun offset lt => h _ (by omega)

/-! ## Concrete operations and finite returning traces -/

abbrev Reg := Nat

structure State where
  mem : Memory
  scratch : Memory
  regs : Reg → Nat

def State.setReg (s : State) (r : Reg) (v : Nat) : State :=
  { s with regs := fun i => if i = r then v else s.regs i }

inductive Addr where
  | imm (value : Nat)
  | reg (r : Reg)

def Addr.eval (s : State) : Addr → Nat
  | .imm v => v
  | .reg r => s.regs r

inductive Op where
  | readMem (addr : Addr) (dst : Reg) (next : Nat)
  | writeScratch (next : Nat)
  | writeMem (addr : Addr) (width next : Nat)
  | call (calleeWindow : Window) (next : Nat)
  | set (r : Reg) (value next : Nat)
  | add (r : Reg) (delta next : Nat)
  | branch (r : Reg) (limit lt ge : Nat)
  | ret

abbrev CFG := List Op

def store (m : Memory) (addr width : Nat) (bytes : Memory) : Memory :=
  fun i => if addr ≤ i ∧ i < addr + width then bytes (i - addr) else m i

/-- Stores are unconditional here. Only the checker sees the caller window.
Calls may clobber every register and scratch byte. -/
inductive Step : Op → State → Nat → State → Prop where
  | read : Step (.readMem a r n) s n (s.setReg r (s.mem (a.eval s)).toNat)
  | scratch (addr width : Nat) (bytes : Memory) :
      Step (.writeScratch n) s n { s with scratch := store s.scratch addr width bytes }
  | write (bytes : Memory) :
      Step (.writeMem a width n) s n { s with mem := store s.mem (a.eval s) width bytes }
  | call (h : PreservesOutside callee s.mem t.mem) : Step (.call callee n) s n t
  | set : Step (.set r v n) s n (s.setReg r v)
  | add : Step (.add r d n) s n (s.setReg r (s.regs r + d))
  | lt (h : s.regs r < limit) : Step (.branch r limit n m) s n s
  | ge (h : limit ≤ s.regs r) : Step (.branch r limit n m) s m s

inductive Trace (g : CFG) : Nat → State → State → Prop where
  | done (h : g[pc]? = some .ret) : Trace g pc s s
  | step (h : g[pc]? = some op) (hs : Step op s n t) (tail : Trace g n t out) :
      Trace g pc s out

/-! ## Check one proposed invariant per node

One closed interval for a register suffices for a counting loop. The header
can include the one-past index, which the strict comparison excludes on the
body edge. Losing a fact can cause rejection but never authorizes a store. -/

inductive Fact where
  | unknown
  | range (r : Reg) (lo hi : Nat)

abbrev Table := List Fact

def Valid (s : State) : Fact → Prop
  | .unknown => True
  | .range r lo hi => lo ≤ s.regs r ∧ s.regs r ≤ hi

def covers : Fact → Fact → Bool
  | .unknown, _ => true
  | .range r lo hi, .range r' lo' hi' => decide (r = r' ∧ lo ≤ lo' ∧ hi' ≤ hi)
  | .range .., .unknown => false

def checkEdge (table : Table) (pc : Nat) (incoming : Fact) : Bool :=
  match table[pc]? with
  | some dst => covers dst incoming
  | none => false

def bounds (a : Fact) (r : Reg) : Option (Nat × Nat) :=
  match a with
  | .unknown => none
  | .range i lo hi => if i = r then some (lo, hi) else none

def advance (a : Fact) (r : Reg) (d : Nat) : Fact :=
  match bounds a r with
  | some (lo, hi) => .range r (lo + d) (hi + d)
  | none => .unknown

def below (a : Fact) (r : Reg) (limit : Nat) : Fact :=
  match bounds a r with
  | some (lo, hi) => .range r lo (min hi (limit - 1))
  | none => .range r 0 (limit - 1)

def checkWrite (w : Window) (a : Fact) (addr : Addr) (width : Nat) : Bool :=
  match addr with
  | .imm v => decide (InWindow w v width)
  | .reg r =>
    match bounds a r with
    | some (lo, hi) => decide (w.1 ≤ lo ∧ hi + width ≤ w.2)
    | none => false

def checkOp (w : Window) (table : Table) (a : Fact) : Op → Bool
  | .readMem _ _ n => checkEdge table n .unknown
  | .writeScratch n => checkEdge table n a
  | .writeMem addr width n => checkWrite w a addr width && checkEdge table n a
  | .call callee n => subWindow callee w && checkEdge table n .unknown
  | .set r v n => checkEdge table n (.range r v v)
  | .add r d n => checkEdge table n (advance a r d)
  | .branch r limit n m => checkEdge table n (below a r limit) && checkEdge table m a
  | .ret => true

def checkNode (w : Window) (g : CFG) (table : Table) (pc : Nat) : Bool :=
  match g[pc]?, table[pc]? with
  | some op, some a => checkOp w table a op
  | _, _ => false

def checkWriteWindow (w : Window) (g : CFG) (table : Table) : Bool :=
  table.length == g.length && checkEdge table 0 .unknown &&
    (List.range g.length).all (checkNode w g table)

/-! ## Local soundness -/

variable {entry s t out : State} {a : Fact} {r : Reg} {pc n lo hi : Nat}
  {op : Op} {g : CFG} {table : Table}

theorem covers_sound {dst : Fact} (ok : covers dst a) (ha : Valid s a) : Valid s dst := by
  cases dst <;> cases a <;> simp_all [covers, Valid]
  omega

theorem checkEdge_sound (ok : checkEdge table pc a) (ha : Valid s a) :
    ∃ b, table[pc]? = some b ∧ Valid s b := by
  unfold checkEdge at ok
  split at ok
  · exact ⟨_, by assumption, covers_sound ok ha⟩
  · contradiction

theorem bounds_sound (ha : Valid s a) (h : bounds a r = some (lo, hi)) :
    lo ≤ s.regs r ∧ s.regs r ≤ hi := by
  cases a <;> simp_all [bounds, Valid]

theorem advance_sound (ha : Valid s a) (d : Nat) :
    Valid (s.setReg r (s.regs r + d)) (advance a r d) := by
  unfold advance
  split
  · rename_i _ _ h
    have := bounds_sound ha h
    simp [Valid, State.setReg, this]
  · trivial

theorem below_sound {limit : Nat} (ha : Valid s a) (lt : s.regs r < limit) :
    Valid s (below a r limit) := by
  unfold below
  split
  · rename_i _ _ h
    have := bounds_sound ha h
    unfold Valid
    omega
  · unfold Valid
    omega

theorem checkWrite_sound {addr : Addr} {width : Nat}
    (ha : Valid s a) (ok : checkWrite w a addr width) :
    InWindow w (addr.eval s) width := by
  cases addr with
  | imm => exact of_decide_eq_true ok
  | reg r =>
    simp only [checkWrite] at ok
    split at ok
    · rename_i _ _ h
      have := bounds_sound ha h
      simp only [decide_eq_true_eq] at ok
      simp only [InWindow, Addr.eval]
      omega
    · contradiction

theorem store_preservesOutside {addr width : Nat} (h : InWindow w addr width)
    (bytes : Memory) : PreservesOutside w m₀ (store m₀ addr width bytes) := by
  unfold InWindow at h
  intro i hi
  exact ite_eq_right (by omega)

theorem step_sound (ha : Valid s a) (ok : checkOp w table a op) (hs : Step op s n t) :
    PreservesOutside w s.mem t.mem ∧ ∃ b, table[n]? = some b ∧ Valid t b := by
  cases hs with
  | read => exact ⟨fun _ _ => rfl, checkEdge_sound (a := .unknown) ok trivial⟩
  | scratch => exact ⟨fun _ _ => rfl, checkEdge_sound (a := a) ok ha⟩
  | write bytes =>
    simp only [checkOp, Bool.and_eq_true_iff] at ok
    exact ⟨store_preservesOutside (checkWrite_sound ha ok.1) bytes, checkEdge_sound ok.2 ha⟩
  | call h =>
    simp only [checkOp, subWindow, Bool.and_eq_true_iff, decide_eq_true_eq] at ok
    exact ⟨subWindow_preservesOutside ok.1 h, checkEdge_sound ok.2 trivial⟩
  | set =>
    simp only [checkOp] at ok
    exact ⟨fun _ _ => rfl, checkEdge_sound ok (by simp [Valid, State.setReg])⟩
  | add =>
    simp only [checkOp] at ok
    exact ⟨fun _ _ => rfl, checkEdge_sound ok (advance_sound ha _)⟩
  | lt h =>
    simp only [checkOp, Bool.and_eq_true_iff] at ok
    exact ⟨fun _ _ => rfl, checkEdge_sound ok.1 (below_sound ha h)⟩
  | ge =>
    simp only [checkOp, Bool.and_eq_true_iff] at ok
    exact ⟨fun _ _ => rfl, checkEdge_sound ok.2 ha⟩

/-! ## Returning executions and call composition -/

theorem trace_sound (ok : checkWriteWindow w g table) (run : Trace g pc s out)
    (atPC : table[pc]? = some a) (ha : Valid s a) : PreservesOutside w s.mem out.mem := by
  induction run generalizing a with
  | done => exact fun _ _ => rfl
  | @step pc op s n t out fetch hs _ ih =>
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp fetch
    have node := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 pc (List.mem_range.mpr lt)
    simp only [checkNode, fetch, atPC] at node
    obtain ⟨frame, b, hb, valid⟩ := step_sound ha node hs
    exact frame.trans (ih hb valid)

theorem checkWriteWindow_sound (ok : checkWriteWindow w g table)
    (run : Trace g 0 entry out) : PreservesOutside w entry.mem out.mem := by
  have edge := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  obtain ⟨a, atPC, ha⟩ := checkEdge_sound (s := entry) edge trivial
  exact trace_sound ok run atPC ha

theorem checked_call (ok : checkWriteWindow w g table) (run : Trace g 0 s t) :
    Step (.call w n) s n t :=
  .call (checkWriteWindow_sound ok run)

theorem checked_readonly (empty : w.2 ≤ w.1) (ok : checkWriteWindow w g table)
    (run : Trace g 0 entry out) : out.mem = entry.mem :=
  emptyWindow_preservesAll empty (checkWriteWindow_sound ok run)

/-- Project a result register and the same external memory into BailPurity. -/
def State.toBail (s : State) (result : Reg) : BailPurity.State :=
  ⟨s.mem, s.scratch, s.regs result⟩

/-- Given both certificates and traces with matching endpoints, a sentinel
return narrows the footprint to readonly. The caller supplies the relation
between the two CFGs, which may have different node numbering. -/
theorem onBail_compose {bg : BailPurity.CFG} {bt : BailPurity.Table} {sentinel : Nat}
    (ok : checkWriteWindow w g table) (run : Trace g 0 entry out)
    (pureOK : BailPurity.checkBailPurity (.onBail sentinel) bg bt)
    (pureRun : BailPurity.Trace BailPurity.noExemptions bg 0 (entry.toBail r) (out.toBail r)) :
    PreservesOutside (if out.regs r = sentinel then (0, 0) else w) entry.mem out.mem := by
  split
  · rename_i bail
    have eq : out.mem = entry.mem := BailPurity.onBail_preserves_external pureOK pureRun bail
    exact fun i _ => congrFun eq i
  · exact checkWriteWindow_sound ok run

end MallowCert.Core.WriteWindow
