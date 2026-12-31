/-! Shared information flow policy. Observations concern the architectural
    trace. This is independent of caches, speculation and wall-clock time. -/
namespace MallowCert.Core

inductive FlowLevel where
  | pub | priv
  deriving DecidableEq, Repr

instance : LE FlowLevel := ⟨fun a b => a = .pub ∨ b = .priv⟩
instance (a b : FlowLevel) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a = .pub ∨ b = .priv))

def flowJoin (a b : FlowLevel) : FlowLevel :=
  if a == .priv || b == .priv then .priv else .pub

theorem flow_refl (a : FlowLevel) : a ≤ a := by cases a <;> decide
theorem flow_trans (a b c : FlowLevel) : a ≤ b → b ≤ c → a ≤ c := by
  cases a <;> cases b <;> cases c <;> decide
theorem flow_antisymm (a b : FlowLevel) : a ≤ b → b ≤ a → a = b := by
  cases a <;> cases b <;> decide
theorem flowJoin_assoc (a b c) : flowJoin (flowJoin a b) c = flowJoin a (flowJoin b c) := by
  cases a <;> cases b <;> cases c <;> decide
theorem flowJoin_comm (a b) : flowJoin a b = flowJoin b a := by cases a <;> cases b <;> decide
theorem flowJoin_le (a b c) : flowJoin a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  cases a <;> cases b <;> cases c <;> decide
theorem flow_le_join (a b) : a ≤ flowJoin a b ∧ b ≤ flowJoin a b :=
  (flowJoin_le ..).mp (flow_refl _)
@[simp] theorem flowJoin_pub {a b} : flowJoin a b = .pub ↔ a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> decide

/-- Index by an ISA's locations. Types of values may depend on the location. -/
structure CtEnv (Loc : Type) where
  level : Loc → FlowLevel

def CtEnv.LowEquiv {L : Type} {V : L → Type} (e : CtEnv L) (s t : ∀ l, V l) : Prop :=
  ∀ l, e.level l = .pub → s l = t l

def CtEnv.declassify {L} [DecidableEq L] (e : CtEnv L) (l : L) : CtEnv L :=
  ⟨fun i => if i = l then .pub else e.level i⟩

/-- Release one named value. Subsequent non-interference is conditional on
    the two runs agreeing on precisely that additional public value. -/
theorem ct_declassify_sound {L} [DecidableEq L] {V : L → Type} {e : CtEnv L}
    {s t : ∀ l, V l} (h : e.LowEquiv s t) (l : L) :
    (e.declassify l).LowEquiv s t ↔ s l = t l := by
  constructor
  · exact fun he => he l (by simp [CtEnv.declassify])
  intro eq i hi
  by_cases hil : i = l
  · subst i; exact eq
  exact h i (by simpa [CtEnv.declassify, hil] using hi)

/-- One event per instruction, including untaken branches and the final PC.
    The ordered list preserves the interleaving of different observations. -/
structure CtEvent where
  pc : Nat
  branch : Option Bool := none
  addresses : List Nat := []
  division : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

structure CtTrace where
  events : List CtEvent := []
  deriving DecidableEq, Repr

/-- Every finite prefix of a deterministic run. No termination assumption. -/
def ctTrace {S : Type} (observe : S → CtEvent) (next : S → Option S) : Nat → S → CtTrace
  | 0, _ => {}
  | n+1, s => ⟨observe s :: (match next s with
    | none => []
    | some t => (ctTrace observe next n t).events)⟩

theorem ct_trace_eq_of_low_equiv {S : Type} {low : S → S → Prop}
    {observe : S → CtEvent} {next : S → Option S}
    (lockstep : ∀ s t, low s t → observe s = observe t ∧
      (next s = none ∧ next t = none ∨ ∃ u v, next s = some u ∧ next t = some v ∧ low u v))
    {s t} (h : low s t) (n : Nat) : ctTrace observe next n s = ctTrace observe next n t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    obtain ⟨obs, ⟨a,b⟩ | ⟨u,v,a,b,h'⟩⟩ := lockstep s t h
    · simp [ctTrace, obs, a, b]
    · simp [ctTrace, obs, a, b, ih h']

end MallowCert.Core
