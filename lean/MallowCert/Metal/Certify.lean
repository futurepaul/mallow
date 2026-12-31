import MallowCert.Metal.Machine

namespace MallowCert.ShaderText
open Spirv

/-- One safety pass for both text dialects. Each memory instruction is
    checked under its dominating unsigned guards. Branches and counted loops
    containing barriers require uniform predicates and trip counts. -/
def check (p : Policy) (m : Module) : Except String Unit :=
  if p.threads = 0 then .error "zero workgroup size"
  else if !syncOK true m.code then .error "divergent workgroup barrier"
  else match issue p [] m.code with
    | some msg => .error msg
    | none => .ok ()

theorem check_sound {p m} (ok : check p m = .ok ()) : SafeModule p m := by
  unfold check at ok
  repeat first | contradiction | split at ok
  rename_i pos sync _ bounds
  exact certify_sound (by omega) bounds (by simpa using sync)

theorem uniform_barriers {p m} (ok : check p m = .ok ()) (a u v) :
    sites (trace p a u m.code) = sites (trace p a v m.code) := by
  unfold check at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  apply sync_sound
  simpa using (by assumption : ¬ (!syncOK true m.code) = true)

end MallowCert.ShaderText

namespace MallowCert.Metal
open Spirv

def certify (p : Policy) (m : Module) : Except String Unit :=
  if 2 * p.buffers.length > 31 then .error "too many Metal buffer and length arguments"
  else if p.shared.sum > 8192 then .error "Metal threadgroup storage exceeds 32 KiB"
  else ShaderText.check p m

theorem certify_sound {p m} (ok : certify p m = .ok ()) : SafeKernel p m := by
  unfold certify at ok
  repeat first | contradiction | split at ok
  intro d v inputs lanes mem
  exact ShaderText.safeGroup (ShaderText.check_sound ok) v.grants lanes mem

/-- Every pending device access, including a retry, is below its actual
    constant length argument. A store or atomic requires write permission. -/
theorem device_access {p m d inputs mem s i k idx off op}
    (ok : SafeKernel p m) (v : Conforms p d) (lanes : ∀ i, (inputs i).lane = i.val)
    (reach : ShaderText.Reach (initial p d.launch m.code inputs mem) s)
    (event : Event.access false k idx off op ∈ s.pending i) :
    idx < d.constants (p.buffers.length+k) ∧
    ∃ b, p.buffers[k]? = some b ∧ (op.writes → b.writable) := by
  have safe := (ok d v inputs lanes mem s reach).1.1 i _ event
  obtain ⟨b,hb,lt,mode⟩ := safe.1
  rw [v.lengths _ _ hb] at lt
  exact ⟨lt,b,hb,mode⟩

theorem threadgroup_access {p m d inputs mem s i k idx off op}
    (ok : SafeKernel p m) (v : Conforms p d) (lanes : ∀ i, (inputs i).lane = i.val)
    (reach : ShaderText.Reach (initial p d.launch m.code inputs mem) s)
    (event : Event.access true k idx off op ∈ s.pending i) :
    ∃ n, p.shared[k]? = some n ∧ idx < n :=
  ((ok d v inputs lanes mem s reach).1.1 i _ event).1

end MallowCert.Metal
