import Std

/-!
A block denotes an open term in its incoming words and the replies to its
ordered memory operations and calls. In particular two loads of the same
address are *different* inputs. No purity or determinism assumption on calls.

A validation cut is an IR block boundary. Within a cut we follow the actual
machine PCs (including move stubs). At a cut we check simultaneous substitution
against *all* successor imports, including unchanged variables. There is no
recursion through CFG edges in the checker.
-/
namespace MallowCert.Core.CfgTv

abbrev Word := BitVec 64
abbrev Values := Nat → Word

inductive Home (R : Type) where
  | reg (r : R)
  | frameSlot (word : Nat)
  | imm (x : Word)
  deriving DecidableEq, Repr

inductive Term (O : Type) where
  | input (id : Nat)
  | reply (index : Nat)
  | lit (x : Word)
  | app (op : O) (a b c : Term O)
  deriving DecidableEq, Repr

variable {O R S A I : Type}

abbrev Algebra (O : Type) := O → Word → Word → Word → Word

def Term.eval (f : Algebra O) (v r : Values) : Term O → Word
  | .input i => v i
  | .reply i => r i
  | .lit k => k
  | .app op a b c => f op (a.eval f v r) (b.eval f v r) (c.eval f v r)

inductive Event where
  | load (bytes : Nat) (signed : Bool) (scale offset : Nat)
  | store (bytes scale offset : Nat)
  | reloc (symbol : String) (low : Bool)
  | call (callee : String)
  | tailCall (callee : String)
  deriving DecidableEq, Repr

/-- Both checks consume one SSA value and define none. Only a home check
    is metadata that may be dropped when pruning unused renames. -/
inductive ValueCheck where
  | home (pc : Nat)
  | nonzero
  deriving DecidableEq, Repr

instance : Coe Nat ValueCheck := ⟨.home⟩
instance (pc : Nat) : OfNat ValueCheck pc := ⟨.home pc⟩

inductive IrOp (O : Type) where
  | record (d : Nat) (check : ValueCheck)
  | const (d : Nat) (k : Word)
  | copy (d a : Nat)
  | unop (d : Nat) (op : O) (a : Nat)
  | cast (d : Nat) (op : O) (a : Nat)
  | binop (d : Nat) (op : O) (a b : Nat)
  | select (d : Nat) (op : O) (cond yes no : Nat)
  | load (d bytes : Nat) (signed : Bool) (base index scale offset : Nat)
  | store (bytes base index scale offset value : Nat)
  | reloc (d : Nat) (symbol : String) (low : Bool)
  | call (d : Option Nat) (name : String) (args : List Nat)
  deriving Repr

@[match_pattern] def IrOp.guard (cond : Nat) : IrOp O := .record cond .nonzero

structure Edge where
  target : Nat
  moves : List (Nat × Nat) := []
  deriving Repr

inductive Exit where
  | br (e : Edge)
  | condBr (cond : Nat) (yes no : Edge)
  | switch (idx : Nat) (default : Edge) (cases : List Edge)
  | tailCallTable (idx : Nat) (defaultCallee : String) (targets : List String) (args : List Nat)
  | ret (value : Option Nat)
  | unreachable
  deriving Repr

structure Block (O : Type) where
  params : List Nat := []
  ops : List (IrOp O)
  exit : Exit
  deriving Repr

structure CfgIrProc (O : Type) where
  params : List Nat
  blocks : Array (Block O)
  deriving Repr

abbrev Bindings (R : Type) := List (Nat × Home R)

structure Cut (R : Type) where
  pc : Nat
  live : Bindings R
  deriving Repr

structure BlockHomeCert (R : Type) where
  start : Nat
  stop : Nat
  cuts : Array (Cut R)
  homes : Array (Option (Home R)) := #[]
  deriving Repr

abbrev Terms (O : Type) := Nat → Option (Term O)

inductive PlanTarget (O : Type) where
  | jump (dest : Nat) (values : Terms O)
  | tailCall (callee : String) (args : List (Term O))

inductive Plan (O : Type) where
  | record (id pc : Nat) (value : Term O) (rest : Plan O)
  | effect (what : Event) (args : List (Term O)) (index : Nat) (rest : Plan O)
  | test (cond : Term O) (yes no : Plan O)
  | switch (idx : Term O) (default : Plan O) (cases : List (PlanTarget O))
  | jump (dest : Nat) (values : Terms O)
  | tailCall (callee : String) (args : List (Term O))
  | ret (result : Option (Term O))
  | trap

def PlanTarget.toPlan : PlanTarget O → Plan O
  | .jump dest values => .jump dest values
  | .tailCall callee args => .tailCall callee args

/-- The word operations and the representation of boolean expressions are
    parameters. For example an ISA may materialize a comparison or branch
    directly on its flags. -/
structure Language (O : Type) where
  eval : Algebra O
  apply : O → Term O → Term O → Term O → Term O
  branch : Term O → Plan O → Plan O → Plan O
  -- Decompose a source address into an explicit word expression and the
  -- remaining base/index/scale/displacement observed at the memory event.
  address : Term O → Term O → Nat → Nat → Nat → Term O × Term O × Nat × Nat
  switch : Term O → Plan O → List (PlanTarget O) → Plan O := Plan.switch

/-- Interpret a possibly short-circuiting branch or switch until its selected edge. -/
def Plan.follow (f : Algebra O) (v r : Values) : Plan O → Plan O
  | .test c yes no =>
    if c.eval f v r != 0 then yes.follow f v r else no.follow f v r
  | .switch x d cs =>
    match cs[(x.eval f v r).toNat]? with
    | some p => p.toPlan
    | none => d.follow f v r
  | p => p

@[simp] theorem Plan.follow_switch (f : Algebra O) (v r : Values) (x : Term O) (d : Plan O) (cs : List (PlanTarget O)) :
    (Plan.switch x d cs).follow f v r =
      match cs[(x.eval f v r).toNat]? with
      | some p => p.toPlan
      | none => d.follow f v r := rfl

def Language.BranchCorrect (l : Language O) : Prop :=
  ∀ v r c y n, (l.branch c y n).follow l.eval v r =
    if c.eval l.eval v r != 0 then y.follow l.eval v r else n.follow l.eval v r

theorem Language.BranchCorrect.guard {l : Language O} (ok : l.BranchCorrect)
    (v r : Values) (c : Term O) (rest : Plan O) :
    (l.branch c rest .trap).follow l.eval v r =
      if c.eval l.eval v r != 0 then rest.follow l.eval v r else .trap :=
  ok v r c rest .trap

def Language.SwitchCorrect (l : Language O) : Prop :=
  ∀ v r x d cs, cs.length ≤ 4096 →
    (l.switch x d cs).follow l.eval v r =
      match cs[(x.eval l.eval v r).toNat]? with
      | some p => p.toPlan
      | none => d.follow l.eval v r

def Edge.subst (e : Edge) (v : Terms O) : Terms O := fun d =>
  v ((e.moves.lookup d).getD d)

def summary (lang : Language O) (ir : CfgIrProc O) (b : Block O)
    (imports : Terms O) : Option (Plan O) := do
  let mut env := imports
  let mut effects : List (Plan O → Plan O) := []
  let mut i := 0
  let z := Term.lit (O := O) 0
  for op in b.ops do
    let mut dst := none
    let mut val := none
    match op with
    | .record d (.home pc) => effects := Plan.record d pc (← env d) :: effects
    | .guard cond =>
      let c ← env cond
      effects := (fun rest => lang.branch c rest .trap) :: effects
    | .const d x => dst := some d; val := some (.lit x)
    | .copy d a => dst := some d; val := env a
    | .unop d f a | .cast d f a =>
      dst := some d; val := (env a).map fun x => lang.apply f x z z
    | .binop d f a b =>
      dst := some d; val := (do return lang.apply f (← env a) (← env b) z)
    | .select d f c a b =>
      dst := some d; val := (do return lang.apply f (← env c) (← env a) (← env b))
    | .load d n sx a j scale off =>
      let (base,idx,m,k) := lang.address (← env a) (← env j) n scale off
      effects := Plan.effect (.load n sx m k) [base, idx] i :: effects
      dst := some d; val := some (.reply i); i := i+1
    | .store n a j scale off x =>
      let (base,idx,m,k) := lang.address (← env a) (← env j) n scale off
      effects := Plan.effect (.store n m k) [base, idx, ← env x] i :: effects
      i := i+1
    | .reloc d symbol low =>
      effects := Plan.effect (.reloc symbol low) [] i :: effects
      dst := some d; val := some (.reply i); i := i+1
    | .call d name args =>
      effects := Plan.effect (.call name) (← args.mapM env) i :: effects
      dst := d; val := some (.reply i); i := i+1
    if let some d := dst then env := fun j => if j == d then val else env j
  let jumpEdge := fun (e : Edge) => do
    let target ← ir.blocks[e.target]?
    guard (e.moves.map Prod.fst == target.params)
    return PlanTarget.jump e.target (e.subst env)
  let jump := fun (e : Edge) => do
    let p ← jumpEdge e
    return p.toPlan
  let tail ← match b.exit with
    | .br e => jump e
    | .condBr c t f => do pure (lang.branch (← env c) (← jump t) (← jump f))
    | .switch idx d cs => do
      guard (0 < cs.length && cs.length ≤ 4096)
      pure (lang.switch (← env idx) (← jump d) (← cs.mapM jumpEdge))
    | .tailCallTable idx d ts args => do
      guard (0 < ts.length && ts.length ≤ 4096)
      let xs ← args.mapM env
      pure (lang.switch (← env idx) (.tailCall d xs) (ts.map fun name => .tailCall name xs))
    | .ret x => do pure (.ret (← x.mapM env))
    | .unreachable => pure .trap
  return effects.foldl (fun k a => a k) tail

inductive Transfer (O A : Type) where
  | next (pc : Nat) (a : A)
  | effect (what : Event) (args : List (Term O)) (pc : Nat) (a : A)
  | test (cond : Term O) (yes no : Nat) (a : A)
  | testSplit (cond : Term O) (yes no : Nat) (yesA noA : A)
  | switch (idx : Term O) (defaultPc : Option Nat) (casePcs : List Nat) (a : A)
  | tailCall (callee : String) (args : List (Term O))
  | tailCallTable (idx : Term O) (defaultCallee : String) (targets : List String) (args : List (Term O))
  | ret
  | trap

def Plan.request : Plan O → Nat × Nat
  | .effect _ args i _ => (i,args.length)
  | .tailCall _ args => (1,args.length)
  | .switch _ (.tailCall _ args) _ => (1,args.length)
  | _ => (0,0)

/-- A machine step is a single instruction, except that a call includes
    its ABI-conforming return. 'observe' describes concrete addresses, store
    payloads and call arguments at that step. -/
structure MachineModel (O R S A I : Type) where
  lang : Language O
  abi : List Nat → Option (Bindings R)
  result : Home R
  seed : Bindings R → A
  read : A → Home R → Option (Term O)
  lift : A → Nat → I → Nat × Nat → Option (Transfer O A)
  atPC : S → Nat → Prop
  step : S → I → S → Prop
  value : S → Home R → Word
  holds : Values → Values → A → S → Prop
  silent : I → Prop
  returning : I → Prop
  observe : S → I → Event → List Word → Prop
  response : S → I → S → Word
  trapping : I → Prop := fun _ => False
  -- A trap may have no successful step, so check the instruction itself.
  decTrapping : DecidablePred trapping := by intro i; infer_instance

variable (m : MachineModel O R S A I)

def Placed (v : Values) (hs : Bindings R) (s : S) : Prop :=
  ∀ p ∈ hs, m.value s p.2 = v p.1

def Accurate (v r : Values) (s : S) (i : I) (t : S) (k : Nat) : Transfer O A → Prop
  | .next pc a => m.silent i ∧ m.atPC t pc ∧ m.holds v r a t
  | .effect e args pc a =>
    m.observe s i e (args.map (Term.eval m.lang.eval v r)) ∧ m.atPC t pc ∧
      (m.response s i t = r k → m.holds v r a t)
  | .test c yes no a => m.silent i ∧
      m.atPC t (if c.eval m.lang.eval v r != 0 then yes else no) ∧ m.holds v r a t
  | .testSplit c yes no yesA noA => m.silent i ∧
      if c.eval m.lang.eval v r != 0 then m.atPC t yes ∧ m.holds v r yesA t
      else m.atPC t no ∧ m.holds v r noA t
  | .switch idx dpc pcs a => m.silent i ∧ m.holds v r a t ∧
      match pcs[(idx.eval m.lang.eval v r).toNat]? with
      | some pc' => m.atPC t pc'
      | none => ∃ pc', dpc = some pc' ∧ m.atPC t pc'
  | .tailCall name args =>
      m.observe s i (.tailCall name) (args.map (Term.eval m.lang.eval v r))
  | .tailCallTable idx defName targets args =>
      m.observe s i (.tailCall (targets[(idx.eval m.lang.eval v r).toNat]?.getD defName))
        (args.map (Term.eval m.lang.eval v r))
  | .ret => m.returning i
  | .trap => m.trapping i

structure Sound : Prop where
  branch : m.lang.BranchCorrect
  switch : m.lang.SwitchCorrect
  seed : ∀ {v hs s r}, Placed m v hs s → m.holds v r (m.seed hs) s
  read : ∀ {v r a s h x}, m.holds v r a s → m.read a h = some x →
    m.value s h = x.eval m.lang.eval v r
  step : ∀ {v r a s t pc i req tr}, m.holds v r a s → m.atPC s pc →
    m.lift a pc i req = some tr → m.step s i t → Accurate m v r s i t req.1 tr

/-- Several SSA names may be coalesced only if *each* incoming substitution
    establishes the same word. Reading one representative is then exact. -/
def inputs (hs : Bindings R) : Terms O := fun id =>
  (hs.lookup id).bind (m.read (m.seed hs))

theorem inputs_eval (sound : Sound m) {hs v s id x}
    (placed : Placed m v hs s) (hx : inputs m hs id = some x) (r : Values) :
    x.eval m.lang.eval v r = v id := by
  obtain ⟨loc,hl,he⟩ := Option.bind_eq_some_iff.mp hx
  rw [← sound.read (sound.seed placed) he]
  apply placed (id,loc)
  obtain ⟨pre,rest,rfl,_⟩ := List.lookup_eq_some_iff.mp hl
  simp

variable [DecidableEq O]

def lands (h : BlockHomeCert R) (lower pc : Nat) (a : A) : Plan O → Bool
  | .jump dest env =>
    match h.cuts[dest]? with
    | none => false
    | some cut => lower ≤ dest && pc == cut.pc && cut.live.all fun p =>
      match env p.1 with
      | some x => decide (m.read a p.2 = some x)
      | none => false
  | _ => false

def returns (a : A) : Plan O → Bool
  | .ret none => true
  | .ret (some x) => decide (m.read a m.result = some x)
  | _ => false

def checkpoint (pc : Nat) : Plan O → Bool
  | .record _ next _ _ => pc == next
  | _ => false

def PlanTarget.eqTailCall [DecidableEq O] (name : String) (args : List (Term O)) :
    PlanTarget O → Bool
  | .tailCall f ys => decide (f = name ∧ ys = args)
  | .jump .. => false

/-- A zero-instruction fallthrough must increase the block index. Taking
    a back edge requires an actual machine transition first. -/
def walk (code : Array I) (h : BlockHomeCert R) : Nat → Nat → Nat → A → Plan O → Bool
  | 0, _, _, _, _ => false
  | fuel+1, lower, pc, a, goal =>
    if checkpoint pc goal then
      match goal with
      | .record id _ x rest =>
        match h.homes[id]?.join with
        | some loc => decide (m.read a loc = some x) && walk code h fuel lower pc a rest
        | none => false
      | _ => false
    else lands m h lower pc a goal || (pc ≥ h.start && pc < h.stop &&
      match code[pc]? with
      | none => false
      | some i =>
        match m.lift a pc i goal.request with
        | some (.next j b) => walk code h fuel 0 j b goal
        | some (.test c j k b) =>
          match goal with
          | .test x y z => decide (x = c) && walk code h fuel 0 j b y && walk code h fuel 0 k b z
          | _ => false
        | some (.testSplit c j k yesA noA) =>
          match goal with
          | .test x y z => decide (x = c) && walk code h fuel 0 j yesA y && walk code h fuel 0 k noA z
          | _ => false
        | some (.switch idx dpc pcs b) =>
          match goal with
          | .switch x defPlan caseTargets =>
            decide (x = idx) &&
            (match dpc with | some j => walk code h fuel 0 j b defPlan | none => true) &&
            pcs.length == caseTargets.length &&
            (pcs.zip caseTargets).all (fun (j, p) => walk code h fuel 0 j b p.toPlan)
          | _ => false
        | some (.effect e xs j b) =>
          match goal with
          | .effect f ys _ rest => decide (e = f ∧ xs = ys) && walk code h fuel 0 j b rest
          | _ => false
        | some (.tailCall name xs) =>
          match goal with
          | .tailCall f ys => decide (name = f ∧ xs = ys)
          | _ => false
        | some (.tailCallTable idx defName targets xs) =>
          match goal with
          | .switch x (.tailCall f ys) cs =>
            decide (x = idx ∧ defName = f ∧ xs = ys) &&
            cs.length == targets.length &&
            (targets.zip cs).all (fun (t, c) => c.eqTailCall t xs)
          | _ => false
        | some .ret => returns m a goal
        | some .trap =>
          match goal with
          | .trap => letI := m.decTrapping i; decide (m.trapping i)
          | _ => false
        | none => false)

def checkBlock (ir : CfgIrProc O) (code : Array I) (h : BlockHomeCert R) (b : Nat) : Bool :=
  match ir.blocks[b]?, h.cuts[b]? with
  | some block, some cut =>
    match summary m.lang ir block (inputs m cut.live) with
    | some goal =>
      block.params.all (fun d => (cut.live.lookup d).isSome) &&
      walk m code h (h.stop - h.start + block.ops.length + 1) (b+1) cut.pc (m.seed cut.live) goal
    | none => false
  | _, _ => false

def checkCfgTv [DecidableEq R] (ir : CfgIrProc O) (code : Array I) (h : BlockHomeCert R) : Bool :=
  (match h.cuts[0]? with
    | none => false
    | some cut => cut.pc == h.start && decide (m.abi ir.params = some cut.live)) &&
  h.stop ≤ code.size && ir.blocks.size == h.cuts.size &&
  (List.range h.cuts.size).all (checkBlock m ir code h)

/-- Concrete trace refinement, universally quantified over successful machine
    transitions. A reply environment represents the actual load/call results.
    No reply is assumed until after proving the request and its operands.
    The inductive (finite) derivation excludes infinite internal stuttering. -/
inductive Implements (code : Array I) (h : BlockHomeCert R) (v r : Values)
    (post : Nat → Values → S → Prop) : S → Plan O → Prop where
  | record {s id pc x rest loc} :
      m.atPC s pc → h.homes[id]?.join = some loc → m.value s loc = x.eval m.lang.eval v r →
      Implements code h v r post s rest → Implements code h v r post s (.record id pc x rest)
  | edge {s d env} :
      post d (fun id => ((env id).map (Term.eval m.lang.eval v r)).getD 0) s →
      Implements code h v r post s (.jump d env)
  | silent {s pc i p} :
      m.atPC s pc → code[pc]? = some i → (∀ t, m.step s i t → m.silent i) →
      (∀ t, m.step s i t → Implements code h v r post t p) →
      Implements code h v r post s p
  | effect {s pc i e xs k p} :
      m.atPC s pc → code[pc]? = some i →
      (∀ t, m.step s i t → m.observe s i e (xs.map (Term.eval m.lang.eval v r))) →
      (∀ t, m.step s i t → m.response s i t = r k → Implements code h v r post t p) →
      Implements code h v r post s (.effect e xs k p)
  | test {s pc i c y z} :
      m.atPC s pc → code[pc]? = some i → (∀ t, m.step s i t → m.silent i) →
      (∀ t, m.step s i t → Implements code h v r post t
        (if c.eval m.lang.eval v r != 0 then y else z)) →
      Implements code h v r post s (.test c y z)
  | switch {s pc i x d cs} :
      m.atPC s pc → code[pc]? = some i → (∀ t, m.step s i t → m.silent i) →
      (∀ t, m.step s i t → Implements code h v r post t
        (match cs[(x.eval m.lang.eval v r).toNat]? with | some p => p.toPlan | none => d)) →
      Implements code h v r post s (.switch x d cs)
  | tailCall {s pc i name xs} :
      m.atPC s pc → code[pc]? = some i →
      (∀ t, m.step s i t → m.observe s i (.tailCall name) (xs.map (Term.eval m.lang.eval v r))) →
      Implements code h v r post s (.tailCall name xs)
  | tailCallTable {s pc i x defName} {targets : List String} {xs} :
      m.atPC s pc → code[pc]? = some i →
      (∀ t, m.step s i t → m.observe s i
        (.tailCall (targets[(x.eval m.lang.eval v r).toNat]?.getD defName))
        (xs.map (Term.eval m.lang.eval v r))) →
      Implements code h v r post s
        (.switch x (.tailCall defName xs) (targets.map (PlanTarget.tailCall · xs)))
  | ret {s pc i x} :
      m.atPC s pc → code[pc]? = some i → (∀ t, m.step s i t → m.returning i) →
      (∀ e, x = some e → m.value s m.result = e.eval m.lang.eval v r) →
      Implements code h v r post s (.ret x)
  | trap {s pc i} :
      m.atPC s pc → code[pc]? = some i → m.trapping i →
      Implements code h v r post s .trap

def Related (h : BlockHomeCert R) (b : Nat) (v : Values) (s : S) : Prop :=
  ∃ cut, h.cuts[b]? = some cut ∧ m.atPC s cut.pc ∧ Placed m v cut.live s

def Simulates (ir : CfgIrProc O) (code : Array I) (h : BlockHomeCert R) :
    Nat → Nat → Values → S → Prop
  | 0, b, v, s => Related m h b v s
  | n+1, b, v, s => Related m h b v s ∧ (m.lang.BranchCorrect ∧ m.lang.SwitchCorrect) ∧
    ∃ block cut p, ir.blocks[b]? = some block ∧ h.cuts[b]? = some cut ∧
      summary m.lang ir block (inputs m cut.live) = some p ∧
      ∀ r, Implements m code h v r (Simulates ir code h n) s p

theorem walk_sound (sound : Sound m) {code : Array I} {h : BlockHomeCert R}
    {fuel lower pc a goal v r s} (ok : walk m code h fuel lower pc a goal = true)
    (atpc : m.atPC s pc) (ha : m.holds v r a s) {post : Nat → Values → S → Prop}
    (resume : ∀ b w t, Related m h b w t → post b w t) :
    Implements m code h v r post s goal := by
  induction fuel generalizing lower pc a goal s with
  | zero => simp [walk] at ok
  | succ fuel ih =>
    rw [walk.eq_def] at ok
    by_cases here : checkpoint pc goal = true <;> simp only [here, Bool.false_eq_true, ↓reduceIte] at ok
    · cases goal <;> simp only [checkpoint,beq_iff_eq,Bool.false_eq_true] at here
      subst pc
      dsimp only at ok
      split at ok
      · rename_i loc locEq
        obtain ⟨read,rest⟩ := Bool.and_eq_true_iff.mp ok
        exact .record atpc locEq (sound.read ha (of_decide_eq_true read)) (ih rest atpc ha)
      · contradiction
    clear here
    rw [Bool.or_eq_true] at ok
    rcases ok with land | run
    · cases goal <;> simp only [lands,Bool.false_eq_true] at land
      rename_i d env
      split at land
      · contradiction
      rename_i cut hc
      simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at land
      refine .edge (resume d _ s ⟨cut,hc,land.1.2 ▸ atpc,?_⟩)
      intro p hp
      have eq := land.2 p hp
      split at eq
      · rename_i x hx
        simpa [hx] using sound.read ha (of_decide_eq_true eq)
      · contradiction
    simp only [Bool.and_eq_true] at run
    have check := run.2
    split at check
    · contradiction
    rename_i i fetch
    split at check
    · rename_i j b tr
      have step := fun t ht => sound.step ha atpc tr (t := t) ht
      exact .silent atpc fetch (fun t ht => (step t ht).1)
        fun t ht => ih check (step t ht).2.1 (step t ht).2.2
    · rename_i c j k b tr
      cases goal <;> simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true] at check
      rename_i x y z
      obtain ⟨⟨rfl,hy⟩,hz⟩ := check
      have step := fun t ht => sound.step ha atpc tr (t := t) ht
      refine .test atpc fetch (fun t ht => (step t ht).1) ?_
      intro t ht
      obtain ⟨_,addr,hb⟩ := step t ht
      split <;> rename_i cond <;> simp only [cond, ↓reduceIte] at addr
      · exact ih hy addr hb
      · exact ih hz addr hb
    · rename_i c j k yesA noA tr
      cases goal <;> simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true] at check
      rename_i x y z
      obtain ⟨⟨rfl,hy⟩,hz⟩ := check
      have step := fun t ht => sound.step ha atpc tr (t := t) ht
      refine .test atpc fetch (fun t ht => (step t ht).1) ?_
      intro t ht
      obtain ⟨_,branch⟩ := step t ht
      split <;> rename_i cond <;> simp only [cond, ↓reduceIte] at branch
      · exact ih hy branch.1 branch.2
      · exact ih hz branch.1 branch.2
    · rename_i idx dpc pcs b tr
      cases goal <;> simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
        Bool.false_eq_true] at check
      rename_i x defPlan caseTargets
      obtain ⟨⟨⟨rfl,hdef⟩,hlen⟩,hcases⟩ := check
      have step := fun t ht => sound.step ha atpc tr (t := t) ht
      refine .switch atpc fetch (fun t ht => (step t ht).1) ?_
      intro t ht
      obtain ⟨_,hb,hbranch⟩ := step t ht
      let k := (x.eval m.lang.eval v r).toNat
      by_cases hk : k < pcs.length
      · have hpk : pcs[k]? = some pcs[k] := List.getElem?_eq_getElem hk
        have hck : caseTargets[k]? = some (caseTargets[k]'(hlen ▸ hk)) :=
          List.getElem?_eq_getElem (hlen ▸ hk)
        change match pcs[k]? with | some pc' => m.atPC t pc' | none => ∃ pc', dpc = some pc' ∧ m.atPC t pc' at hbranch
        rw [hpk] at hbranch
        change Implements m code h v r post t (match caseTargets[k]? with | some p => p.toPlan | none => defPlan)
        rw [hck]
        have hmem : (pcs[k], caseTargets[k]'(hlen ▸ hk)) ∈ pcs.zip caseTargets := by
          refine List.mem_iff_getElem.mpr ⟨k, ?_, ?_⟩
          · simp [List.length_zip, hlen]; omega
          · simp [List.getElem_zip]
        exact ih (hcases _ hmem) hbranch hb
      · have hpk : pcs[k]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hk)
        have hck : caseTargets[k]? = none := List.getElem?_eq_none (hlen ▸ Nat.le_of_not_lt hk)
        change match pcs[k]? with | some pc' => m.atPC t pc' | none => ∃ pc', dpc = some pc' ∧ m.atPC t pc' at hbranch
        rw [hpk] at hbranch
        change Implements m code h v r post t (match caseTargets[k]? with | some p => p.toPlan | none => defPlan)
        rw [hck]
        obtain ⟨pc',hdpc,hpc'⟩ := hbranch
        rw [hdpc] at hdef
        exact ih hdef hpc' hb
    · rename_i e xs j b tr
      cases goal <;> simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true] at check
      obtain ⟨⟨rfl,rfl⟩,next⟩ := check
      have step := fun t ht => sound.step ha atpc tr (t := t) ht
      exact .effect atpc fetch (fun t ht => (step t ht).1)
        fun t ht reply => ih next (step t ht).2.1 ((step t ht).2.2 reply)
    · rename_i name xs tr
      cases goal <;> simp only [decide_eq_true_eq,Bool.false_eq_true] at check
      obtain ⟨rfl,rfl⟩ := check
      exact .tailCall atpc fetch (fun t ht => sound.step ha atpc tr ht)
    · rename_i idx defName targets xs tr
      cases goal <;> try contradiction
      rename_i x defPlan cs
      cases defPlan <;> try contradiction
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at check
      obtain ⟨⟨⟨rfl,rfl,rfl⟩,hlen⟩,hcs⟩ := check
      have hmap : cs = targets.map (PlanTarget.tailCall · xs) := by
        apply List.ext_getElem (by simp [hlen])
        intro k hk1 hk2
        have hmem : (targets[k]'(by omega), cs[k]'hk1) ∈ targets.zip cs := by
          refine List.mem_iff_getElem.mpr ⟨k, ?_, ?_⟩
          · simp [List.length_zip, hlen]; omega
          · simp [List.getElem_zip]
        have heq := hcs _ hmem
        cases hck : cs[k]'hk1 <;> simp [PlanTarget.eqTailCall, hck] at heq
        simp [heq]
      rw [hmap]
      exact .tailCallTable atpc fetch (fun t ht => sound.step ha atpc tr ht)
    · rename_i tr
      cases goal <;> simp only [returns,Bool.false_eq_true] at check
      rename_i result
      refine .ret (x := result) atpc fetch (fun _ ht => sound.step ha atpc tr ht) ?_
      rintro e rfl
      exact sound.read ha (of_decide_eq_true check)
    · cases goal <;> try contradiction
      letI := m.decTrapping i
      exact .trap atpc fetch (of_decide_eq_true check)
    · contradiction

theorem cfgTv_simulation [DecidableEq R] (sound : Sound m)
    {ir : CfgIrProc O} {code : Array I} {h : BlockHomeCert R}
    (ok : checkCfgTv m ir code h = true) (n : Nat) {b v s}
    (entry : Related m h b v s) : Simulates m ir code h n b v s := by
  induction n generalizing b v s with
  | zero => exact entry
  | succ n ih =>
    refine ⟨entry,⟨sound.branch,sound.switch⟩,?_⟩
    obtain ⟨cut,hc,pc,placed⟩ := entry
    have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 b
      (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hc).choose)
    cases hb : ir.blocks[b]? with
    | none => simp [checkBlock,hb] at check
    | some block =>
      cases hp : summary m.lang ir block (inputs m cut.live) with
      | none => simp [checkBlock,hb,hc,hp] at check
      | some p =>
        simp only [checkBlock,hb,hc,hp] at check
        exact ⟨block,cut,p,rfl,hc,hp,fun _ =>
          walk_sound m sound (Bool.and_eq_true_iff.mp check).2 pc (sound.seed placed) (fun _ _ _ => ih)⟩

end MallowCert.Core.CfgTv
