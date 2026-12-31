import MallowCert.Wgsl.Machine
import MallowCert.Metal.Certify

namespace MallowCert.Wgsl
open Spirv

/-- Portable WebGPU profile. Constrain the resource interface as well as
    checking each access, mutability and the complete barrier schedule. -/
def certify (p : Policy) (m : Module) : Except String Unit :=
  if p.threads > 256 then .error "WebGPU workgroup size exceeds 256"
  else if p.buffers.length > 8 then .error "too many WebGPU storage bindings"
  else if p.shared.sum > 4096 then .error "WebGPU workgroup storage exceeds 16 KiB"
  else ShaderText.check p m

theorem certify_sound {p m} (ok : certify p m = .ok ()) : SafeShader p m := by
  unfold certify at ok
  repeat' first | contradiction | split at ok
  intro d v inputs lanes mem
  exact ShaderText.safeGroup (ShaderText.check_sound ok) v.grants lanes mem

theorem certify_races {p m} (ok : certify p m = .ok ()) : Spirv.RaceFree p m := by
  unfold certify at ok
  repeat' first | contradiction | split at ok
  exact (ShaderText.check_certified ok).2

/-- The whole four-byte field fits within the actual storage binding,
    including the case where its byte size is not a multiple of the stride. -/
theorem storage_access {p m d inputs mem s i k idx off op}
    (ok : SafeShader p m) (v : Conforms p d) (lanes : ∀ i, (inputs i).lane = i.val)
    (reach : ShaderText.Reach (initial p (d.launch p) m.code inputs mem) s)
    (event : Event.access false k idx off op ∈ s.pending i) :
    ∃ b, p.buffers[k]? = some b ∧ idx < d.length p k ∧
      idx*b.stride + off + 4 ≤ d.bindingBytes k ∧ (op.writes → b.writable) := by
  have safe := (ok d v inputs lanes mem s reach).1.1 i _ event
  obtain ⟨b,hb,lt,mode⟩ := safe.1
  refine ⟨b,hb,lt,?_,mode⟩
  have field : off + 4 ≤ b.stride := by simpa [hb] using safe.2.1
  have bound : idx + 1 ≤ d.bindingBytes k / b.stride := by
    simpa [Dispatch.launch,Dispatch.length,hb,Nat.add_one_le_iff] using lt
  have fit := Nat.le_trans (Nat.mul_le_mul_right b.stride bound) (Nat.div_mul_le_self ..)
  rw [Nat.add_mul,Nat.one_mul] at fit
  omega

theorem workgroup_access {p m d inputs mem s i k idx off op}
    (ok : SafeShader p m) (v : Conforms p d) (lanes : ∀ i, (inputs i).lane = i.val)
    (reach : ShaderText.Reach (initial p (d.launch p) m.code inputs mem) s)
    (event : Event.access true k idx off op ∈ s.pending i) :
    ∃ n, p.shared[k]? = some n ∧ idx < n :=
  ((ok d v inputs lanes mem s reach).1.1 i _ event).1

end MallowCert.Wgsl
