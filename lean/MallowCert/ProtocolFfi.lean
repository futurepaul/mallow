import MallowCert.Protocol

/-! The in-process check of an MWPR1 certificate, and what its acceptance means.

    Trusted: that `verify/own.blood` lists every path it should, and that each step
    describes what the program does. Lean trusts nothing else in the certificate.
    The first tables must be the audited ones, and traces run over the Lean values
    of those, so theorems such as `frozen_forever` apply to them directly. -/
namespace MallowCert.Protocol

/-- The same names and transitions, and the same access for every state and role. -/
structure SameTable (P Q : Protocol) : Prop where
  name : P.name = Q.name
  states : P.states = Q.states
  roles : P.roles = Q.roles
  trans : P.trans = Q.trans
  terminal : P.terminal = Q.terminal
  access : ∀ st r, P.access st r = Q.access st r

def sameTable (P Q : Protocol) : Bool :=
  P.name == Q.name && P.states == Q.states && P.roles == Q.roles && P.trans == Q.trans &&
  P.terminal == Q.terminal &&
  (List.range P.states.length).all fun st => (List.range P.roles.length).all fun r =>
    P.perms st r == Q.perms st r

theorem sameTable_sound {P Q : Protocol} (h : sameTable P Q = true) : SameTable P Q := by
  simp only [sameTable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hn, hs⟩, hr⟩, ht⟩, hf⟩, hp⟩ := h
  refine ⟨hn, hs, hr, ht, hf, fun st r => ?_⟩
  unfold access
  rw [← hs, ← hr]
  split
  · next hb => exact hp st hb.1 r hb.2
  · rfl

/-- The certificate starts with the audited tables, in the order of `builtins`. -/
def ProtocolWire.canonical (w : ProtocolWire) : Bool :=
  builtins.length ≤ w.protocols.length && (builtins.zip w.protocols).all fun (B, P) => sameTable B P

/-- The tables that traces run over. -/
def ProtocolWire.env (w : ProtocolWire) : Env := builtins ++ w.protocols.drop builtins.length

def declared (Γ : Env) (σ : Regions) : Bool :=
  σ.all fun rs => match Γ[rs.proto]? with
    | none => false
    | some P => rs.state < P.states.length

def TraceCert.ok (Γ : Env) (t : TraceCert) : Bool :=
  declared Γ t.init && (run Γ t.init t.steps).any (settled Γ)

/-! Messages. Nothing below this line up to `check` can turn a rejection into success. -/

private def tableProblem (P : Protocol) : String :=
  if !P.wellFormed then s!"protocol '{P.name}' names an undeclared role or state" else
  let bad := (List.range P.states.length).findSome? fun st =>
    (List.range P.roles.length).findSome? fun a => (List.range P.roles.length).findSome? fun b =>
      if a != b && !(P.perms st a).compatible (P.perms st b) then some (st, a, b) else none
  match bad with
  | some (st, a, b) => s!"protocol '{P.name}' is not exclusive: state '{nameAt P.states st}' lets " ++
      s!"'{nameAt P.roles a}' and '{nameAt P.roles b}' conflict"
  | none => s!"protocol '{P.name}' is not exclusive"

private def describe (Γ : Env) (σ : Regions) (rid : RegionId) (role : Option RoleId) : String :=
  match σ[rid]? with
  | none => s!"undeclared region {rid}"
  | some rs => match Γ[rs.proto]? with
    | none => s!"region {rid} of an undeclared protocol"
    | some P => (role.elim "" fun r => s!"'{nameAt P.roles r}' on ") ++
        s!"region {rid} ({P.name}) in state '{nameAt P.states rs.state}'"

private def stepProblem (Γ : Env) : Regions → Nat → List TraceStep → String
  | σ, _, [] =>
    let bad := (List.range σ.length).find? fun rid => !settled Γ (σ[rid]?.toList)
    s!"leaves {describe Γ σ (bad.getD 0) none} at scope exit, which is not terminal"
  | σ, i, e :: τ => match exec Γ σ e with
    | some σ' => stepProblem Γ σ' (i + 1) τ
    | none =>
      let (what, r, rid) := match e with
        | .step r rid n => (s!"transition '{n}'", r, rid)
        | .read r rid => ("read", r, rid)
        | .write r rid => ("write", r, rid)
      s!"step {i}: {what} by {describe Γ σ rid (some r)} is not permitted"

private def traceProblem (Γ : Env) (t : TraceCert) : String :=
  s!"trace '{t.label}' " ++
    if declared Γ t.init then stepProblem Γ t.init 0 t.steps
    else "starts a region in an undeclared protocol or state"

def ProtocolWire.check (w : ProtocolWire) : Except String Unit :=
  match w.protocols.find? fun P => !(P.wellFormed && P.exclusive) with
  | some P => .error (tableProblem P)
  | none =>
    if w.canonical then
      match w.traces.find? fun t => !t.ok w.env with
      | some t => .error (traceProblem w.env t)
      | none => .ok ()
    else .error "the built-in protocol tables differ from lean/MallowCert/Protocol.lean"

def checkProtocolWire (bytes : ByteArray) : Except String Unit :=
  match decodeProtocolWire bytes with
  | none => .error "malformed MWPR1 or protocol schema mismatch"
  | some w => w.check

/-- 0 accepted, 1 rejected, 2 malformed. -/
@[export mw_lean_certify_protocol]
def certifyProtocol (bytes : ByteArray) : UInt32 :=
  match decodeProtocolWire bytes with
  | none => 2
  | some w => match w.check with
    | .ok () => 0
    | .error _ => 1

@[export mw_lean_explain_protocol]
def explainProtocol (bytes : ByteArray) : String :=
  match checkProtocolWire bytes with
  | .ok () => ""
  | .error e => e

/-! ## Soundness -/

/-- What an accepted table guarantees. -/
structure SafeTable (P : Protocol) : Prop where
  wellFormed : P.wellFormed = true
  exclusive : P.exclusive = true
  /-- While one role writes, no other role can write or read. -/
  noConflict : ∀ st r₁ r₂, r₁ ≠ r₂ → P.access st r₁ = .readWrite →
    P.access st r₂ ≠ .readWrite ∧ (P.access st r₂).canRead = false

/-- What an accepted trace guarantees. -/
structure SafeTrace (Γ : Env) (σ : Regions) (τ : List TraceStep) (σ' : Regions) : Prop where
  /-- Every step is legal, and every region ends in a terminal state. -/
  complete : CompleteTrace Γ σ τ σ'
  /-- Every access is permitted in the state it happens in. -/
  permitted : ∀ pre e post, τ = pre ++ e :: post → ∃ σ₁, ValidTrace Γ σ pre σ₁ ∧ e.permitted Γ σ₁
  /-- No step leads outside the declared protocols and states. -/
  declared : ∀ pre σ₁, pre <+: τ → ValidTrace Γ σ pre σ₁ → Declared Γ σ₁
  /-- At no point do two roles hold conflicting permissions. -/
  exclusive : ∀ pre σ₁, pre <+: τ → ValidTrace Γ σ pre σ₁ → ∀ rid r₁ r₂, r₁ ≠ r₂ →
    accessAt Γ σ₁ rid r₁ = .readWrite → accessAt Γ σ₁ rid r₂ = .none

structure ProtocolWire.Certified (w : ProtocolWire) : Prop where
  builtin : ∀ (i : Nat) (B : Protocol), builtins[i]? = some B → ∃ P, w.protocols[i]? = some P ∧ SameTable B P
  tables : ∀ P ∈ w.protocols, SafeTable P
  /-- The gate of `Protocol.lean` accepts each trace too. -/
  checked : ∀ t ∈ w.traces, checkTrace w.env t.init t.steps = true
  traces : ∀ t ∈ w.traces, ∃ σ', SafeTrace w.env t.init t.steps σ'

theorem declared_sound {Γ : Env} {σ : Regions} (h : declared Γ σ = true) : Declared Γ σ := by
  intro rs hm
  have := List.all_eq_true.1 h rs hm
  split at this
  · cases this
  · next P hp => exact ⟨P, hp, of_decide_eq_true this⟩

theorem ProtocolWire.canonical_sound {w : ProtocolWire} (h : w.canonical = true) (i : Nat) (B : Protocol)
    (hb : builtins[i]? = some B) : ∃ P, w.protocols[i]? = some P ∧ SameTable B P := by
  simp only [canonical, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hi : i < w.protocols.length := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hb).1 h.1
  have hp := List.getElem?_eq_getElem hi
  exact ⟨_, hp, sameTable_sound (h.2 (B, w.protocols[i])
    (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hb, hp⟩)))⟩

theorem ProtocolWire.check_sound {w : ProtocolWire} (h : w.check = .ok ()) : w.Certified := by
  unfold check at h
  split at h
  · cases h
  next ht =>
  split at h
  case isFalse => cases h
  next hc =>
  split at h
  · cases h
  next hr =>
  have good : ∀ P ∈ w.protocols, P.wellFormed = true ∧ P.exclusive = true := by
    simpa only [List.find?_eq_none, Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true] using ht
  have env (P) (hm : P ∈ w.env) : P.wellFormed = true ∧ P.exclusive = true := by
    rcases List.mem_append.1 hm with hm | hm
    · exact ⟨builtins_wellFormed P hm, builtins_exclusive P hm⟩
    · exact good P (List.mem_of_mem_drop hm)
  have ok : ∀ t ∈ w.traces, t.ok w.env = true := by
    simpa only [List.find?_eq_none, Bool.not_eq_true, Bool.not_eq_false'] using hr
  have checked (t) (hm : t ∈ w.traces) : checkTrace w.env t.init t.steps = true := by
    have h := ok t hm
    simp only [TraceCert.ok, Bool.and_eq_true] at h
    simp only [checkTrace, Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun P hP => (env P hP).2, h.2⟩
  refine ⟨canonical_sound hc, fun P hm => ⟨(good P hm).1, (good P hm).2, ?_⟩, checked, fun t hm => ?_⟩
  · exact fun st r₁ r₂ hne hw => exclusive_sound (good P hm).2 hne hw
  · obtain ⟨hx, σ', hσ⟩ := checkTrace_sound (checked t hm)
    have hd : Declared w.env t.init := by
      have h := ok t hm
      simp only [TraceCert.ok, Bool.and_eq_true] at h
      exact declared_sound h.1
    exact ⟨σ', hσ, (trace_soundness hx hσ).1,
      fun _ _ _ hv => hv.declared (fun P hP => (env P hP).1) hd,
      fun _ _ _ hv rid _ _ hne hw => trace_exclusive hx hv rid hne hw⟩

/-- Acceptance means that the bytes decode, that every table is exclusive, and that
    every trace is permitted step by step and leaves nothing outstanding. -/
theorem checkProtocolWire_sound {bytes : ByteArray} (h : checkProtocolWire bytes = .ok ()) :
    ∃ w, decodeProtocolWire bytes = some w ∧ w.Certified := by
  unfold checkProtocolWire at h
  split at h
  · cases h
  · next w hw => exact ⟨w, hw, w.check_sound h⟩

/-- The same statement for the status code that crosses the C boundary. -/
theorem certifyProtocol_sound {bytes : ByteArray} (h : certifyProtocol bytes = 0) :
    ∃ w, decodeProtocolWire bytes = some w ∧ w.Certified := by
  unfold certifyProtocol at h
  split at h
  · cases h
  · next w hw =>
    split at h
    · next hc => exact ⟨w, hw, w.check_sound hc⟩
    · cases h

/-- In an accepted certificate, a frozen handle is never written again by any role. -/
theorem certified_frozen {bytes : ByteArray} (h : certifyProtocol bytes = 0) :
    ∃ w, decodeProtocolWire bytes = some w ∧ ∀ t ∈ w.traces, ∀ pre post σ₁ σ₂ rid,
      t.steps = pre ++ post → ValidTrace w.env t.init pre σ₁ → σ₁[rid]? = some ⟨1, 2⟩ →
      ValidTrace w.env σ₁ post σ₂ → ∀ r, accessAt w.env σ₂ rid r ≠ .readWrite := by
  obtain ⟨w, hw, _⟩ := certifyProtocol_sound h
  exact ⟨w, hw, fun _ _ _ _ _ _ _ _ _ hr hv r => frozen_forever (p := 1) rfl hr hv r⟩

end MallowCert.Protocol
