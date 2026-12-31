import MallowCert.Metal.Mach

/-! Semantic projection for one-dimensional threadgroups. Reuse the compute
    machine's traces, address spaces and interleaved access/rendezvous steps.
    A weak CAS can additionally fail spuriously. This stutters at the same
    checked address. The access proof does not need fairness or floating-point
    equivalence. A retry introduces no new address or ordinary access. -/
namespace MallowCert.ShaderText
open Spirv

inductive Step {n : Nat} (s : Group n) : Group n → Prop where
  | commit {t} : Spirv.Step s t → Step s t
  | retry (i : Fin n) (k idx off old val : Nat) (rest : List Event)
      (head : s.pending i = .access false k idx off (.atomic .cas old val) :: rest)
      (equal : s.memory (region false k) idx off = old) : Step s s

inductive Reach {n} (s : Group n) : Group n → Prop where
  | initial : Reach s s
  | next {t w} : Reach s t → Step t w → Reach s w

theorem Reach.eraseRetries {n} {s t : Group n} (h : Reach s t) : Spirv.Reach s t := by
  induction h with
  | initial => exact .initial
  | next _ st ih =>
    cases st with
    | commit step => exact ih.next step
    | retry => exact ih

theorem preserved {n p a} {s t : Group n} (h : Invariant p a s) (step : Step s t) :
    Invariant p a t := by
  cases step with
  | commit st => exact Spirv.preserved h st
  | retry => exact h

theorem retry_safe {n p a} {s : Group n} (ok : Invariant p a s)
    {i k idx off old val rest}
    (head : s.pending i = .access false k idx off (.atomic .cas old val) :: rest) :
    idx < a.lengths k ∧ ∃ b, p.buffers[k]? = some b ∧ b.writable := by
  have safe := ok.1 i _ (by rw [head]; exact List.mem_cons_self)
  obtain ⟨b,bound,lt,wr⟩ := safe.1
  exact ⟨lt,b,bound,wr rfl⟩

/-- The invariant covers every pending access and equates the entire
    remaining barrier schedule across lanes, including loop iterations. -/
def SafeGroup (p : Policy) (a : Launch) (start : Group p.threads) : Prop :=
  ∀ s, Reach start s →
    Invariant p a s ∧
    (∀ k b, p.buffers[k]? = some b → b.writable = false →
      s.memory (region false k) = start.memory (region false k)) ∧
    ((∀ i, s.pending i = []) ∨ ∃ t, Step s t ∧ work t < work s) ∧
    ∀ t, Step s t → t = s ∨ work t < work s

theorem safeGroup {p m a} (safe : SafeModule p m) (launch : Conforms p a)
    {inputs : Fin p.threads → Input} (lanes : ∀ i, (inputs i).lane = i.val) (mem : Memory) :
    SafeGroup p a (initial p a m.code inputs mem) := by
  intro s reach
  have h := reach.eraseRetries
  obtain ⟨inv,live,dec⟩ := safe a launch inputs lanes mem s h
  refine ⟨inv,fun _ _ hb ro => safe.readonly launch lanes h hb ro,?_,?_⟩
  · rcases live with done | ⟨t,st⟩
    · exact .inl done
    · exact .inr ⟨t,.commit st,dec t st⟩
  · intro t step
    cases step with
    | commit st => exact .inr (dec t st)
    | retry => exact .inl rfl

end MallowCert.ShaderText

namespace MallowCert.Metal
open Spirv

/-- The host binds disjoint regions and immutable u32 length arguments,
    and dispatches full one-dimensional threadgroups of exactly N threads.
    max_total_threads_per_threadgroup alone is only an upper bound. -/
structure Dispatch where
  launch : Launch
  width : Nat
  constants : Nat → Nat

structure Conforms (p : Policy) (d : Dispatch) : Prop where
  grants : Spirv.Conforms p d.launch
  width : d.width = p.threads
  lengths : ∀ k b, p.buffers[k]? = some b →
    d.launch.lengths k = d.constants (p.buffers.length+k)

theorem length_argument {p d k b} (v : Conforms p d) (hb : p.buffers[k]? = some b) (u) :
    (Term.len k).eval p d.launch u = d.constants (p.buffers.length+k) := by
  rw [Term.eval, Nat.mod_eq_of_lt (v.grants.buffers k b hb).1, v.lengths k b hb]

def SafeKernel (p : Policy) (m : Module) : Prop :=
  ∀ d, Conforms p d → ∀ inputs : Fin p.threads → Input, (∀ i, (inputs i).lane = i.val) →
    ∀ mem, ShaderText.SafeGroup p d.launch (initial p d.launch m.code inputs mem)

end MallowCert.Metal
