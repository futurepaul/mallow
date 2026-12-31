import MallowCert.WireReader

/-! Protocols: small state machines that say, for each state, which role may
    touch a region. Affine ownership, `io_submit`/`io_reclaim`, thread hand-off
    and pool slots are all tables over this one definition.

    Trusted boundary: a trace here is a sequence of transitions and accesses.
    These theorems cover the tables and every trace over them. `ProtocolFfi.lean`
    checks the tables and traces of one compilation. The flow analysis in
    `verify/own.blood`, which maps source programs to traces, is not modelled. -/
namespace MallowCert.Protocol

/-- What a role may do to a region. -/
inductive Access where
  | none | read | readWrite
  deriving DecidableEq, Repr, Inhabited

abbrev RoleId := Nat
abbrev StateId := Nat
abbrev ProtocolId := Nat
abbrev RegionId := Nat

structure Transition where
  name : String
  actor : RoleId
  fromSt : StateId
  toSt : StateId
  deriving DecidableEq, Repr, Inhabited

def Access.canRead (a : Access) : Bool := a != .none

/-- Two different roles may both read, but a writer excludes everybody. -/
def Access.compatible : Access → Access → Bool
  | .readWrite, b => b == .none
  | a, .readWrite => a == .none
  | _, _ => true

end MallowCert.Protocol

open MallowCert.Protocol in
/-- State zero is the initial state of a fresh region. -/
structure MallowCert.Protocol where
  name : String
  states : List String
  roles : List String
  perms : StateId → RoleId → Access
  trans : List Transition
  /-- States in which a scope or proc may leave the region. -/
  terminal : List StateId

namespace MallowCert.Protocol

/-- Undeclared states and roles hold no permission, whatever `perms` returns. -/
def access (P : Protocol) (st : StateId) (r : RoleId) : Access :=
  if st < P.states.length ∧ r < P.roles.length then P.perms st r else .none

/-- Every index in the table is declared. -/
def wellFormed (P : Protocol) : Bool :=
  !P.states.isEmpty &&
  P.trans.all (fun t => decide (t.actor < P.roles.length) && decide (t.fromSt < P.states.length) &&
    decide (t.toSt < P.states.length)) &&
  P.terminal.all (fun s => decide (s < P.states.length))

/-- Single writer or many readers, in every declared state. This covers every
    reachable state without exploring any: a well-formed step stays declared. -/
def exclusive (P : Protocol) : Bool :=
  (List.range P.states.length).all fun st =>
    (List.range P.roles.length).all fun r₁ =>
      (List.range P.roles.length).all fun r₂ =>
        r₁ == r₂ || (P.perms st r₁).compatible (P.perms st r₂)

theorem Access.compatible_iff (a b : Access) :
    a.compatible b = true ↔ (a = .readWrite → b = .none) ∧ (b = .readWrite → a = .none) := by
  cases a <;> cases b <;> decide

/-- `exclusive` is exact: it accepts a table iff no two distinct roles conflict. -/
theorem exclusive_iff (P : Protocol) : P.exclusive = true ↔
    ∀ st r₁ r₂, r₁ ≠ r₂ → P.access st r₁ = .readWrite → P.access st r₂ = .none := by
  constructor
  · intro h st r₁ r₂ hne hw
    unfold access at hw ⊢
    split at hw
    · next hb =>
      split
      · next hb' =>
        simp only [exclusive, List.all_eq_true, List.mem_range] at h
        have := h st hb.1 r₁ hb.2 r₂ hb'.2
        simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at this
        exact ((Access.compatible_iff _ _).1 this).1 hw
      · rfl
    · cases hw
  · intro h
    simp only [exclusive, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
    intro st hs r₁ h₁ r₂ h₂
    by_cases hne : r₁ = r₂
    · exact .inl hne
    · refine .inr ((Access.compatible_iff _ _).2 ⟨fun hw => ?_, fun hw => ?_⟩)
      · have := h st r₁ r₂ hne
        simp only [access, hs, h₁, h₂, and_self, ite_true] at this
        exact this hw
      · have := h st r₂ r₁ (Ne.symm hne)
        simp only [access, hs, h₁, h₂, and_self, ite_true] at this
        exact this hw

/-- No two distinct roles can write together, and none can read what another writes. -/
theorem exclusive_sound {P : Protocol} (h : P.exclusive = true) {st : StateId} {r₁ r₂ : RoleId}
    (hne : r₁ ≠ r₂) (hw : P.access st r₁ = .readWrite) :
    P.access st r₂ ≠ .readWrite ∧ (P.access st r₂).canRead = false := by
  rw [(P.exclusive_iff.1 h) st r₁ r₂ hne hw]
  decide

/-! ## Traces -/

/-- The protocol instance governing a region and its current state. -/
structure RegionState where
  proto : ProtocolId
  state : StateId
  deriving DecidableEq, Repr, Inhabited

/-- Indexed by `ProtocolId`. -/
abbrev Env := List Protocol
/-- Indexed by `RegionId`. -/
abbrev Regions := List RegionState

inductive TraceStep where
  | step (actor : RoleId) (region : RegionId) (name : String)
  | read (role : RoleId) (region : RegionId)
  | write (role : RoleId) (region : RegionId)
  deriving DecidableEq, Repr

/-- What role `r` may do to region `rid` now. Unknown regions grant nothing. -/
def accessAt (Γ : Env) (σ : Regions) (rid : RegionId) (r : RoleId) : Access :=
  match σ[rid]? with
  | none => .none
  | some rs => match Γ[rs.proto]? with
    | none => .none
    | some P => P.access rs.state r

/-- One event. Transitions need their actor and source state. Accesses need permission. -/
inductive Step (Γ : Env) : Regions → TraceStep → Regions → Prop where
  | step {σ rid rs P t} (hr : σ[rid]? = some rs) (hp : Γ[rs.proto]? = some P)
      (ht : t ∈ P.trans) (hs : t.fromSt = rs.state) :
      Step Γ σ (.step t.actor rid t.name) (σ.set rid { rs with state := t.toSt })
  | read {σ rid r} (h : (accessAt Γ σ rid r).canRead = true) : Step Γ σ (.read r rid) σ
  | write {σ rid r} (h : accessAt Γ σ rid r = .readWrite) : Step Γ σ (.write r rid) σ

/-- Any interleaving of all roles over all regions. -/
inductive ValidTrace (Γ : Env) : Regions → List TraceStep → Regions → Prop where
  | nil {σ} : ValidTrace Γ σ [] σ
  | cons {σ σ₁ σ' e τ} : Step Γ σ e σ₁ → ValidTrace Γ σ₁ τ σ' → ValidTrace Γ σ (e :: τ) σ'

/-- Every region is in a state its protocol allows at scope exit. -/
def Settled (Γ : Env) (σ : Regions) : Prop :=
  ∀ (rid : RegionId) (rs : RegionState), σ[rid]? = some rs → ∃ P : Protocol, Γ[rs.proto]? = some P ∧ rs.state ∈ P.terminal

/-- A valid trace that also reaches scope exit with nothing outstanding. -/
def CompleteTrace (Γ : Env) (σ : Regions) (τ : List TraceStep) (σ' : Regions) : Prop :=
  ValidTrace Γ σ τ σ' ∧ Settled Γ σ'

/-- The access an event performs, if any, is permitted in `σ`. -/
def TraceStep.permitted (Γ : Env) (σ : Regions) : TraceStep → Prop
  | .step .. => True
  | .read r rid => (accessAt Γ σ rid r).canRead = true
  | .write r rid => accessAt Γ σ rid r = .readWrite

/-- Events other than a transition of `rid` leave it alone. -/
def TraceStep.moves (rid : RegionId) : TraceStep → Bool
  | .step _ rid' _ => rid' == rid
  | _ => false

theorem ValidTrace.split {Γ : Env} : ∀ {pre post : List TraceStep} {σ σ' : Regions},
    ValidTrace Γ σ (pre ++ post) σ' → ∃ σ₁, ValidTrace Γ σ pre σ₁ ∧ ValidTrace Γ σ₁ post σ'
  | [], _, σ, _, h => ⟨σ, .nil, h⟩
  | _ :: _, _, _, _, .cons hs ht => by
    obtain ⟨σ₁, h₁, h₂⟩ := ValidTrace.split ht
    exact ⟨σ₁, .cons hs h₁, h₂⟩

theorem ValidTrace.append {Γ : Env} {σ σ₁ σ' : Regions} {pre post : List TraceStep}
    (h₁ : ValidTrace Γ σ pre σ₁) (h₂ : ValidTrace Γ σ₁ post σ') : ValidTrace Γ σ (pre ++ post) σ' := by
  induction h₁ with
  | nil => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

theorem Step.permitted {Γ : Env} {σ σ' : Regions} {e : TraceStep} (h : Step Γ σ e σ') :
    e.permitted Γ σ := by
  cases h with
  | step => trivial
  | read h => exact h
  | write h => exact h

/-- At every moment a writer is the only role with any access to its region. -/
theorem accessAt_exclusive {Γ : Env} (hx : ∀ P ∈ Γ, P.exclusive = true) (σ : Regions)
    (rid : RegionId) {r₁ r₂ : RoleId} (hne : r₁ ≠ r₂) (hw : accessAt Γ σ rid r₁ = .readWrite) :
    accessAt Γ σ rid r₂ = .none := by
  unfold accessAt at hw ⊢
  split at hw
  · cases hw
  · split at hw
    · cases hw
    · next P hp => exact (P.exclusive_iff.1 (hx P (List.mem_of_getElem? hp))) _ r₁ r₂ hne hw

/-- Along any complete trace over exclusive protocols:
    1. every access is permitted in the state it happens in. This rules out use after
       move, use after free, write after freeze and touching an in-flight I/O buffer;
    2. no two roles ever hold conflicting permissions, on any thread;
    3. every region ends in a terminal state, so no handle or I/O buffer leaks. -/
theorem trace_soundness {Γ : Env} (hx : ∀ P ∈ Γ, P.exclusive = true)
    {σ σ' : Regions} {τ : List TraceStep} (h : CompleteTrace Γ σ τ σ') :
    (∀ pre e post, τ = pre ++ e :: post → ∃ σ₁, ValidTrace Γ σ pre σ₁ ∧ e.permitted Γ σ₁) ∧
    (∀ pre σ₁, pre <+: τ → ValidTrace Γ σ pre σ₁ → ∀ rid r₁ r₂, r₁ ≠ r₂ →
      accessAt Γ σ₁ rid r₁ = .readWrite → accessAt Γ σ₁ rid r₂ = .none) ∧
    (∀ (rid : RegionId) (rs : RegionState), σ'[rid]? = some rs → ∃ P : Protocol, Γ[rs.proto]? = some P ∧ rs.state ∈ P.terminal) := by
  refine ⟨?_, fun _ σ₁ _ _ rid _ _ hne hw => accessAt_exclusive hx σ₁ rid hne hw, h.2⟩
  rintro pre e post rfl
  obtain ⟨σ₁, h₁, h₂⟩ := h.1.split
  cases h₂ with
  | cons hs _ => exact ⟨σ₁, h₁, hs.permitted⟩

/-- At any point of a trace over exclusive tables, a writer is alone. -/
theorem trace_exclusive {Γ : Env} (hx : ∀ P ∈ Γ, P.exclusive = true) {σ σ₁ : Regions}
    {pre : List TraceStep} (_ : ValidTrace Γ σ pre σ₁) (rid : RegionId) {r₁ r₂ : RoleId}
    (hne : r₁ ≠ r₂) (hw : accessAt Γ σ₁ rid r₁ = .readWrite) : accessAt Γ σ₁ rid r₂ = .none :=
  accessAt_exclusive hx σ₁ rid hne hw

/-- Every region names a protocol of `Γ` and one of its declared states. -/
def Declared (Γ : Env) (σ : Regions) : Prop :=
  ∀ rs ∈ σ, ∃ P : Protocol, Γ[rs.proto]? = some P ∧ rs.state < P.states.length

theorem wellFormed_target {P : Protocol} (h : P.wellFormed = true) {t : Transition}
    (ht : t ∈ P.trans) : t.toSt < P.states.length := by
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact (h.1.2 t ht).2

/-- Steps over well-formed tables never leave the declared states. -/
theorem Step.declared {Γ : Env} (hw : ∀ P ∈ Γ, P.wellFormed = true) {σ σ' : Regions} {e : TraceStep}
    (h : Step Γ σ e σ') (hd : Declared Γ σ) : Declared Γ σ' := by
  cases h with
  | read => exact hd
  | write => exact hd
  | step hr hp ht hs =>
    intro rs' hm
    rcases List.mem_or_eq_of_mem_set hm with hm | rfl
    · exact hd rs' hm
    · exact ⟨_, hp, wellFormed_target (hw _ (List.mem_of_getElem? hp)) ht⟩

theorem ValidTrace.declared {Γ : Env} (hw : ∀ P ∈ Γ, P.wellFormed = true) {σ σ' : Regions}
    {τ : List TraceStep} (h : ValidTrace Γ σ τ σ') (hd : Declared Γ σ) : Declared Γ σ' := by
  induction h with
  | nil => exact hd
  | cons hs _ ih => exact ih (hs.declared hw hd)

/-- Only a transition of the region itself can change what it permits. -/
theorem ValidTrace.frame {Γ : Env} {σ σ' : Regions} {τ : List TraceStep} {rid : RegionId}
    (h : ValidTrace Γ σ τ σ') (hq : ∀ e ∈ τ, e.moves rid = false) : σ'[rid]? = σ[rid]? := by
  induction h with
  | nil => rfl
  | cons hs _ ih =>
    rw [ih fun e he => hq e (List.mem_cons_of_mem _ he)]
    cases hs with
    | step =>
      have := hq _ List.mem_cons_self
      simp only [TraceStep.moves, beq_eq_false_iff_ne] at this
      exact List.getElem?_set_ne this
    | read => rfl
    | write => rfl

/-- Data-race freedom. If one role writes a region and another role touches it
    later, a transition of that region lies between the two accesses. The reverse
    order is `race_free'`. An executor that makes transitions synchronise
    (release on send, acquire on receive) therefore orders every conflict. -/
theorem race_free {Γ : Env} (hx : ∀ P ∈ Γ, P.exclusive = true) {σ σ' : Regions}
    {mid post : List TraceStep} {rid : RegionId} {r₁ r₂ : RoleId} {b : TraceStep} (hne : r₁ ≠ r₂)
    (hb : b = .read r₂ rid ∨ b = .write r₂ rid)
    (h : ValidTrace Γ σ (.write r₁ rid :: mid ++ b :: post) σ') : ∃ e ∈ mid, e.moves rid = true := by
  apply Classical.byContradiction
  intro hno
  have hq : ∀ e ∈ mid, e.moves rid = false := fun e he => by
    cases hm : e.moves rid with
    | false => rfl
    | true => exact absurd ⟨e, he, hm⟩ hno
  cases h with
  | cons hw ht =>
    cases hw with
    | write hw =>
      obtain ⟨σ₁, h₁, h₂⟩ := ValidTrace.split ht
      have hsame : accessAt Γ σ₁ rid r₂ = accessAt Γ σ rid r₂ := by
        simp only [accessAt, h₁.frame hq]
      have hnone := accessAt_exclusive hx σ rid hne hw
      cases h₂ with
      | cons hs _ =>
        have hp := hs.permitted
        rcases hb with rfl | rfl <;> simp only [TraceStep.permitted, hsame, hnone] at hp <;>
          simp [Access.canRead] at hp

theorem race_free' {Γ : Env} (hx : ∀ P ∈ Γ, P.exclusive = true) {σ σ' : Regions}
    {mid post : List TraceStep} {rid : RegionId} {r₁ r₂ : RoleId} (hne : r₁ ≠ r₂)
    (h : ValidTrace Γ σ (.read r₂ rid :: mid ++ .write r₁ rid :: post) σ') :
    ∃ e ∈ mid, e.moves rid = true := by
  apply Classical.byContradiction
  intro hno
  have hq : ∀ e ∈ mid, e.moves rid = false := fun e he => by
    cases hm : e.moves rid with
    | false => rfl
    | true => exact absurd ⟨e, he, hm⟩ hno
  cases h with
  | cons hr ht =>
    cases hr with
    | read hr =>
      obtain ⟨σ₁, h₁, h₂⟩ := ValidTrace.split ht
      have hsame (r) : accessAt Γ σ₁ rid r = accessAt Γ σ rid r := by
        simp only [accessAt, h₁.frame hq]
      cases h₂ with
      | cons hs _ =>
        have hw : accessAt Γ σ₁ rid r₁ = .readWrite := hs.permitted
        rw [hsame] at hw
        rw [accessAt_exclusive hx σ rid hne hw] at hr
        cases hr

/-- A state without outgoing transitions is permanent. -/
theorem ValidTrace.absorbing {Γ : Env} {σ σ' : Regions} {τ : List TraceStep} {rid : RegionId}
    {rs : RegionState} {P : Protocol} (h : ValidTrace Γ σ τ σ') (hr : σ[rid]? = some rs)
    (hp : Γ[rs.proto]? = some P) (hq : ∀ t ∈ P.trans, t.fromSt ≠ rs.state) : σ'[rid]? = some rs := by
  induction h with
  | nil => exact hr
  | cons hs _ ih =>
    apply ih
    cases hs with
    | @step rid' rs' P' t hr' hp' ht hs =>
      by_cases he : rid' = rid
      · subst he
        cases hr.symm.trans hr'
        cases hp.symm.trans hp'
        exact absurd hs (hq t ht)
      · rw [List.getElem?_set_ne he]; exact hr
    | read => exact hr
    | write => exact hr

/-! ## The executable checker -/

def next? (P : Protocol) (actor : RoleId) (st : StateId) (name : String) : Option StateId :=
  (P.trans.find? fun t => t.name == name && t.actor == actor && t.fromSt == st).map (·.toSt)

def exec (Γ : Env) (σ : Regions) : TraceStep → Option Regions
  | .step a rid n => do
    let rs ← σ[rid]?
    let P ← Γ[rs.proto]?
    let s ← P.next? a rs.state n
    return σ.set rid { rs with state := s }
  | .read r rid => if (accessAt Γ σ rid r).canRead then some σ else none
  | .write r rid => if accessAt Γ σ rid r = .readWrite then some σ else none

def run (Γ : Env) (σ : Regions) : List TraceStep → Option Regions
  | [] => some σ
  | e :: τ => (exec Γ σ e).bind (run Γ · τ)

def settled (Γ : Env) (σ : Regions) : Bool :=
  σ.all fun rs => match Γ[rs.proto]? with
    | none => false
    | some P => P.terminal.contains rs.state

/-- The whole gate: exclusive tables, a permitted trace, nothing outstanding. -/
def checkTrace (Γ : Env) (σ : Regions) (τ : List TraceStep) : Bool :=
  Γ.all (·.exclusive) && (run Γ σ τ).any (settled Γ)

theorem exec_sound {Γ : Env} {σ σ' : Regions} {e : TraceStep} (h : exec Γ σ e = some σ') :
    Step Γ σ e σ' := by
  cases e with
  | step a rid n =>
    simp only [exec, next?, bind, pure, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨rs, hr, P, hp, s, ⟨t, hf, rfl⟩, rfl⟩ := h
    have hm := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨rfl, rfl⟩, hs⟩ := hm
    exact .step hr hp (List.mem_of_find?_eq_some hf) hs
  | read r rid =>
    simp only [exec] at h
    split at h
    · next hc => cases h; exact .read hc
    · cases h
  | write r rid =>
    simp only [exec] at h
    split at h
    · next hc => cases h; exact .write hc
    · cases h

theorem run_sound {Γ : Env} : ∀ {τ : List TraceStep} {σ σ' : Regions},
    run Γ σ τ = some σ' → ValidTrace Γ σ τ σ'
  | [], _, _, h => by cases h; exact .nil
  | _ :: _, _, _, h => by
    obtain ⟨_, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    exact .cons (exec_sound h₁) (run_sound h₂)

theorem settled_sound {Γ : Env} {σ : Regions} (h : settled Γ σ = true) : Settled Γ σ := by
  intro rid rs hr
  have := List.all_eq_true.1 h rs (List.mem_of_getElem? hr)
  split at this
  · cases this
  · next P hp => exact ⟨P, hp, List.contains_iff_mem.1 this⟩

/-- What the gate accepts satisfies the hypotheses of `trace_soundness`. -/
theorem checkTrace_sound {Γ : Env} {σ : Regions} {τ : List TraceStep}
    (h : checkTrace Γ σ τ = true) :
    (∀ P ∈ Γ, P.exclusive = true) ∧ ∃ σ', CompleteTrace Γ σ τ σ' := by
  simp only [checkTrace, Bool.and_eq_true, List.all_eq_true, Option.any_eq_true_iff_get] at h
  obtain ⟨hx, hsome, hs⟩ := h
  exact ⟨hx, _, run_sound (Option.some_get hsome).symm, settled_sound hs⟩

/-! ## Built-in protocols -/

/-- `io_submit` / `io_reclaim`. The kernel writes a receive buffer in flight. -/
def ioFlightProtocol : Protocol where
  name := "IoFlight"
  roles := ["Host", "Device"]
  states := ["HostOwned", "DeviceInFlight"]
  perms
    | 0, 0 => .readWrite
    | 1, 1 => .readWrite
    | _, _ => .none
  trans := [⟨"io_submit", 0, 0, 1⟩, ⟨"io_reclaim", 0, 1, 0⟩]
  terminal := [0]

/-- `own<T>`, `move`, `freeze`, `destroy` and channels of `own<T>`. `Transit` is
    the channel. It stores the handle and never touches the memory behind it. -/
def ownershipProtocol : Protocol where
  name := "Ownership"
  roles := ["Owner", "Transit", "Shared"]
  states := ["Owned", "InFlight", "Frozen", "Freed"]
  perms
    | 0, 0 => .readWrite
    | 2, 2 => .read
    | _, _ => .none
  trans := [⟨"send", 0, 0, 1⟩, ⟨"recv", 0, 1, 0⟩, ⟨"freeze", 0, 0, 2⟩, ⟨"destroy", 0, 0, 3⟩]
  terminal := [1, 2, 3]

/-- The browser's page and UI threads. One frame has one owner, or is in the channel. -/
def frameHandoffProtocol : Protocol where
  name := "FrameHandoff"
  roles := ["Page", "Ui"]
  states := ["PageOwned", "InChannel", "UiOwned", "Freed"]
  perms
    | 0, 0 => .readWrite
    | 2, 1 => .readWrite
    | _, _ => .none
  trans := [⟨"page_commit", 0, 0, 1⟩, ⟨"ui_recv", 1, 1, 2⟩, ⟨"ui_return", 1, 2, 1⟩,
    ⟨"page_recv", 0, 1, 0⟩, ⟨"ui_destroy", 1, 2, 3⟩, ⟨"page_destroy", 0, 0, 3⟩]
  terminal := [1, 3]

/-- One `pool<Option<own<T>>>` slot. The pool may touch a value it stores. After
    `pool_take` only the holder may, and the holder's handle then follows
    `ownershipProtocol`, so both slot states are allowed at scope exit. -/
def slotPoolProtocol : Protocol where
  name := "SlotPool"
  roles := ["Pool", "Holder"]
  states := ["Empty", "Occupied"]
  perms
    | 0, 1 => .readWrite
    | 1, 0 => .readWrite
    | _, _ => .none
  trans := [⟨"pool_put", 1, 0, 1⟩, ⟨"pool_take", 1, 1, 0⟩]
  terminal := [0, 1]

def builtins : Env := [ioFlightProtocol, ownershipProtocol, frameHandoffProtocol, slotPoolProtocol]

theorem ioFlight_exclusive : ioFlightProtocol.exclusive = true := by decide
theorem ownership_exclusive : ownershipProtocol.exclusive = true := by decide
theorem frameHandoff_exclusive : frameHandoffProtocol.exclusive = true := by decide
theorem slotPool_exclusive : slotPoolProtocol.exclusive = true := by decide

theorem builtins_wellFormed : ∀ P ∈ builtins, P.wellFormed = true := by decide

theorem builtins_exclusive : ∀ P ∈ builtins, P.exclusive = true := by decide

/-- The host has no access to a buffer the device may still write. -/
theorem inFlight_host_none : ioFlightProtocol.access 1 0 = .none := by decide

/-- A moved or freed region is untouchable by every role. -/
theorem moved_or_freed_none (r : RoleId) :
    ownershipProtocol.access 1 r = .none ∧ ownershipProtocol.access 3 r = .none := by
  constructor <;> simp [access, ownershipProtocol]

private theorem accessAt_eq {Γ : Env} {σ : Regions} {rid : RegionId} {p : ProtocolId} {s : StateId}
    {P : Protocol} (hr : σ[rid]? = some ⟨p, s⟩) (hp : Γ[p]? = some P) (r : RoleId) :
    accessAt Γ σ rid r = P.access s r := by
  simp only [accessAt, hr, hp]

/-- `freeze` is permanent. However the trace continues, nobody writes the region again. -/
theorem frozen_forever {Γ : Env} {σ σ' : Regions} {τ : List TraceStep} {rid : RegionId}
    {p : ProtocolId} (hp : Γ[p]? = some ownershipProtocol) (hr : σ[rid]? = some ⟨p, 2⟩)
    (h : ValidTrace Γ σ τ σ') (r : RoleId) : accessAt Γ σ' rid r ≠ .readWrite := by
  rw [accessAt_eq (h.absorbing hr hp (show ∀ t ∈ ownershipProtocol.trans, t.fromSt ≠ 2 by decide)) hp]
  unfold access
  split
  · next hb =>
    have : r < 3 := hb.2
    match r with
    | 0 | 1 | 2 => decide
    | _ + 3 => exact absurd this (Nat.not_lt.2 (Nat.le_add_left 3 _))
  · decide

/-- `destroy` is permanent, so there is no use after free and no double free. -/
theorem freed_forever {Γ : Env} {σ σ' : Regions} {τ : List TraceStep} {rid : RegionId}
    {p : ProtocolId} (hp : Γ[p]? = some ownershipProtocol) (hr : σ[rid]? = some ⟨p, 3⟩)
    (h : ValidTrace Γ σ τ σ') (r : RoleId) : accessAt Γ σ' rid r = .none := by
  rw [accessAt_eq (h.absorbing hr hp (show ∀ t ∈ ownershipProtocol.trans, t.fromSt ≠ 3 by decide)) hp]
  exact (moved_or_freed_none r).2

/-- The 113 segfaults, stated as a theorem: while the page thread can still read
    a frame, the UI thread has no access and no transition that could free it. -/
theorem page_reads_ui_cannot_free (s : StateId)
    (h : (frameHandoffProtocol.access s 0).canRead = true) :
    frameHandoffProtocol.access s 1 = .none ∧
    ∀ t ∈ frameHandoffProtocol.trans, t.actor = 1 → t.fromSt ≠ s := by
  match s with
  | 0 => decide
  | 1 | 2 | 3 => revert h; decide
  | s + 4 => simp [access, frameHandoffProtocol, Access.canRead] at h

/-! ## Bounded rings: invariants, deadlock and recovery

    A ring is `n` independent slots of one protocol. The search below is a hint.
    Soundness only uses the final closure test, so running out of fuel can reject
    a correct ring but can never accept a broken one. -/

abbrev Ring := List StateId

/-- Any slot may take any transition enabled in its state. -/
inductive RingStep (P : Protocol) : Ring → Ring → Prop where
  | fire {s : Ring} {i : Nat} {t : Transition} (hi : s[i]? = some t.fromSt) (ht : t ∈ P.trans) :
      RingStep P s (s.set i t.toSt)

inductive RingReach (P : Protocol) : Ring → Ring → Prop where
  | refl {s} : RingReach P s s
  | tail {a b c} : RingReach P a b → RingStep P b c → RingReach P a c

theorem RingReach.head {P : Protocol} {a b c : Ring} (h : RingStep P a b) (t : RingReach P b c) :
    RingReach P a c := by
  induction t with
  | refl => exact .tail .refl h
  | tail _ hs ih => exact .tail ih hs

def successors (P : Protocol) (s : Ring) : List Ring :=
  (List.range s.length).flatMap fun i =>
    (P.trans.filter fun t => s[i]? == some t.fromSt).map fun t => s.set i t.toSt

theorem mem_successors {P : Protocol} {s s' : Ring} : s' ∈ successors P s ↔ RingStep P s s' := by
  simp only [successors, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨i, _, t, ⟨ht, hi⟩, rfl⟩
    exact .fire hi ht
  · rintro ⟨hi, ht⟩
    exact ⟨_, (List.getElem?_eq_some_iff.1 hi).1, _, ⟨ht, hi⟩, rfl⟩

def explore (P : Protocol) : Nat → List Ring → List Ring → List Ring
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, s :: todo, seen =>
    let new := (successors P s).eraseDups.filter fun x => !seen.contains x
    explore P fuel (todo ++ new) (seen ++ new)

def initial (slots : Nat) : Ring := List.replicate slots 0

/-- States found from the idle ring. Each is expanded once, so `|states| ^ slots` suffices. -/
def reachable (P : Protocol) (slots : Nat) : List Ring :=
  explore P (P.states.length ^ slots) [initial slots] [initial slots]

/-- `V` holds the idle ring and every successor of its members. -/
def closed (P : Protocol) (slots : Nat) (V : List Ring) : Bool :=
  V.contains (initial slots) && V.all fun s => (successors P s).all V.contains

theorem closed_sound {P : Protocol} {slots : Nat} {V : List Ring} (h : closed P slots V = true)
    {s : Ring} (hr : RingReach P (initial slots) s) : s ∈ V := by
  simp only [closed, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  induction hr with
  | refl => exact h.1
  | tail _ hs ih => exact h.2 _ ih _ (mem_successors.2 hs)

def countIn (state : StateId) (s : Ring) : Nat := s.count state

def checkInvariant (P : Protocol) (slots : Nat) (inv : Ring → Bool) : Bool :=
  let V := reachable P slots
  closed P slots V && V.all inv

/-- Every reachable configuration has a transition that changes it. -/
def checkDeadlockFree (P : Protocol) (slots : Nat) : Bool :=
  let V := reachable P slots
  closed P slots V && V.all fun s => (successors P s).any (· != s)

/-- Members of `V` that reach `goal` in at most `fuel` steps. -/
def canReach (P : Protocol) (goal : Ring → Bool) (V : List Ring) : Nat → List Ring
  | 0 => V.filter goal
  | fuel + 1 =>
    let R := canReach P goal V fuel
    V.filter fun s => R.contains s || (successors P s).any R.contains

/-- From every reachable configuration some path still leads to `goal`. -/
def checkAlwaysCanReach (P : Protocol) (slots : Nat) (goal : Ring → Bool) : Bool :=
  let V := reachable P slots
  let R := canReach P goal V (P.states.length * slots)
  closed P slots V && V.all R.contains

theorem checkInvariant_sound {P : Protocol} {slots : Nat} {inv : Ring → Bool}
    (h : checkInvariant P slots inv = true) {s : Ring} (hr : RingReach P (initial slots) s) :
    inv s = true := by
  simp only [checkInvariant, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 s (closed_sound h.1 hr)

theorem checkDeadlockFree_sound {P : Protocol} {slots : Nat} (h : checkDeadlockFree P slots = true)
    {s : Ring} (hr : RingReach P (initial slots) s) : ∃ s', RingStep P s s' ∧ s' ≠ s := by
  simp only [checkDeadlockFree, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    bne_iff_ne] at h
  obtain ⟨s', hs, hne⟩ := h.2 s (closed_sound h.1 hr)
  exact ⟨s', mem_successors.1 hs, hne⟩

theorem canReach_sound {P : Protocol} {goal : Ring → Bool} {V : List Ring} :
    ∀ {fuel : Nat} {s : Ring}, s ∈ canReach P goal V fuel → ∃ g, RingReach P s g ∧ goal g = true
  | 0, s, h => ⟨s, .refl, (List.mem_filter.1 h).2⟩
  | fuel + 1, s, h => by
    have h := (List.mem_filter.1 h).2
    simp only [Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem] at h
    rcases h with h | ⟨s', hs, h⟩
    · exact canReach_sound h
    · obtain ⟨g, hg, hq⟩ := canReach_sound h
      exact ⟨g, .head (mem_successors.1 hs) hg, hq⟩

theorem checkAlwaysCanReach_sound {P : Protocol} {slots : Nat} {goal : Ring → Bool}
    (h : checkAlwaysCanReach P slots goal = true) {s : Ring}
    (hr : RingReach P (initial slots) s) : ∃ g, RingReach P s g ∧ goal g = true := by
  simp only [checkAlwaysCanReach, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact canReach_sound (h.2 s (closed_sound h.1 hr))

/-! ## Rendering

    The canonical text of a table. The schema fingerprint covers it, so Blood tables
    generated from an older version of this file cannot reach the checker. -/

def nameAt (names : List String) (i : Nat) : String := names[i]?.getD "?"

private def renderState (P : Protocol) (st : StateId) : String :=
  let perms := (List.range P.roles.length).filterMap fun r =>
    match P.access st r with
    | .none => none
    | .read => some s!"{nameAt P.roles r}: ro"
    | .readWrite => some s!"{nameAt P.roles r}: rw"
  if perms.isEmpty then nameAt P.states st
  else s!"{nameAt P.states st} \{ {", ".intercalate perms} }"

/-- Canonical Mallow source, byte for byte what `mallow fmt` prints. -/
def render (P : Protocol) : String :=
  let states := " | ".intercalate ((List.range P.states.length).map (renderState P))
  let trans := P.trans.map fun t =>
    s!"  transition {t.name}: {nameAt P.roles t.actor}({nameAt P.states t.fromSt} -> {nameAt P.states t.toSt});\n"
  s!"protocol {P.name} \{\n  roles: {", ".intercalate P.roles};\n  slots: 1;\n  states: {states};\n" ++
    s!"  terminal: {", ".intercalate (P.terminal.map (nameAt P.states))};\n{String.join trans}}\n"

/-! ## MWPR1

    One certificate per compilation, little endian. Strings are a u32 byte count and
    UTF-8. Lists are a u32 count and their items. There is no padding or trailing data. -/

def protocolWireMagic : UInt32 := 0x5250574d
def protocolWireVersion : UInt16 := 1

def Access.code : Access → UInt8
  | .none => 0 | .read => 1 | .readWrite => 2

def stepTag : UInt8 := 0
def readTag : UInt8 := 1
def writeTag : UInt8 := 2

def protocolWireLayout : String :=
  "MWPR1: magic:u32 version:u16 fingerprint:u64 protocols:[protocol] traces:[trace]
protocol: name:str roles:[str] states:[str] access:u8*states*roles transitions:[transition] terminal:[u32]
transition: name:str actor:u32 from:u32 to:u32
trace: label:str regions:[protocol:u32 state:u32] steps:[step]
step: 0 actor:u32 region:u32 name:str | 1 role:u32 region:u32 | 2 role:u32 region:u32
access: none=0 read=1 readWrite=2
"

/-- FNV-1a over the layout and every built-in table. -/
def protocolSchemaFingerprint : UInt64 :=
  (protocolWireLayout ++ String.join (builtins.map render)).toUTF8.data.foldl
    (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037

/-- One path through a procedure. The label only appears in messages. -/
structure TraceCert where
  label : String
  init : Regions
  steps : List TraceStep

structure ProtocolWire where
  protocols : Env
  traces : List TraceCert

open WireReader in
private def readString : WireDecode String := do
  let n := (← u32).toNat
  let r ← get
  guard (n ≤ 4096 && n ≤ r.remaining)
  set { r with pos := r.pos + n }
  let some s := String.fromUTF8? (r.bytes.extract r.pos (r.pos + n)) | failure
  return s

/-- Every item takes at least one byte, so a count cannot outrun the input. -/
private def readList (limit : Nat) (item : WireDecode α) : WireDecode (List α) := do
  let n := (← WireReader.u32).toNat
  guard (n ≤ limit && n ≤ (← get).remaining)
  let mut xs := #[]
  for _ in [:n] do xs := xs.push (← item)
  return xs.toList

private def readNat : WireDecode Nat := do return (← WireReader.u32).toNat

private def readAccess : WireDecode Access := do
  match ← WireReader.byte with
  | 0 => return .none
  | 1 => return .read
  | 2 => return .readWrite
  | _ => failure

private def readProtocol : WireDecode Protocol := do
  let name ← readString
  let roles ← readList 256 readString
  let states ← readList 1024 readString
  let width := roles.length
  let mut perms : Array Access := #[]
  for _ in [:states.length * width] do perms := perms.push (← readAccess)
  let trans ← readList 4096 do
    return Transition.mk (← readString) (← readNat) (← readNat) (← readNat)
  let terminal ← readList 1024 readNat
  return { name, states, roles, trans, terminal,
           perms := fun st r => if r < width then perms.getD (st * width + r) .none else .none }

private def readStep : WireDecode TraceStep := do
  let tag ← WireReader.byte
  let role ← readNat
  let region ← readNat
  if tag == stepTag then return .step role region (← readString)
  else if tag == readTag then return .read role region
  else if tag == writeTag then return .write role region
  else failure

private def readTrace : WireDecode TraceCert := do
  return ⟨← readString, ← readList 4096 (do return ⟨← readNat, ← readNat⟩), ← readList 65536 readStep⟩

private def readProtocolWire : WireDecode ProtocolWire := do
  guard ((← WireReader.u32) == protocolWireMagic)
  guard ((← WireReader.u16) == protocolWireVersion)
  guard ((← WireReader.u64) == protocolSchemaFingerprint)
  let w := ProtocolWire.mk (← readList 4096 readProtocol) (← readList 65536 readTrace)
  guard ((← get).remaining == 0)
  return w

def decodeProtocolWire (bytes : ByteArray) : Option ProtocolWire :=
  (readProtocolWire.run { bytes }).map Prod.fst

end MallowCert.Protocol
