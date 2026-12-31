import MallowCert.Wgsl.Certify

/-! WGP1 is the independent source ABI (entry, group size, binding grants,
    field offsets/stride, length dependencies and shared arrays). WGC1 is
    the typed instruction witness. The payload grammar is shared with the
    compute decoder, but each wire and the final WGSL source are checked. -/
namespace MallowCert.Wgsl
open Spirv

def decodePolicy := ShaderText.policy "WGP1"
def decodeCert := ShaderText.witness "WGC1"

def checkWgslObject (policyBytes certBytes wgslBytes : ByteArray) : Except String Unit :=
  match decodePolicy policyBytes with
  | .error e => .error ("WGP1: " ++ e)
  | .ok p =>
    match decodeCert p certBytes with
    | .error e => .error ("WGC1: " ++ e)
    | .ok m =>
      if wgslBytes.size > 131072 then .error "WGSL source size limit"
      else match parse p m wgslBytes with
        | none => .error "WGSL source differs from WGC1"
        | some decoded => certify p decoded

theorem wgsl_checkObject_races {policy cert wgsl}
    (ok : checkWgslObject policy cert wgsl = .ok ()) :
    ∃ p m, decodePolicy policy = .ok p ∧ decodeCert p cert = .ok m ∧
      wgsl = render p m ∧ parse p m wgsl = some m ∧ SafeShader p m ∧ Spirv.RaceFree p m := by
  unfold checkWgslObject at ok
  split at ok <;> try contradiction
  rename_i p hp
  split at ok <;> try contradiction
  rename_i m hm
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i decoded parsed
  obtain ⟨rfl,exactBytes⟩ := render_parse parsed
  exact ⟨p,_,hp,hm,exactBytes,parsed,certify_sound ok,certify_races ok⟩

theorem wgsl_checkObject_defined {policy cert wgsl}
    (ok : checkWgslObject policy cert wgsl = .ok ()) :
    ∃ p m, decodePolicy policy = .ok p ∧ decodeCert p cert = .ok m ∧
      ∀ a (u : Spirv.Input), Spirv.Conforms p a → u.lane < p.threads → Spirv.Defined p a u m.code := by
  unfold checkWgslObject at ok
  split at ok <;> try contradiction
  rename_i p hp
  split at ok <;> try contradiction
  rename_i m hm
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i decoded parsed
  obtain ⟨rfl,_⟩ := render_parse parsed
  unfold certify at ok
  repeat' first | contradiction | split at ok
  exact ⟨p,_,hp,hm,fun _ _ v lane => checkKernel_defined (zero := "zero workgroup size") ok v lane⟩

theorem wgsl_checkObject_sound {policy cert wgsl}
    (ok : checkWgslObject policy cert wgsl = .ok ()) :
    ∃ p m, decodePolicy policy = .ok p ∧ decodeCert p cert = .ok m ∧
      wgsl = render p m ∧ parse p m wgsl = some m ∧ SafeShader p m := by
  obtain ⟨p,m,hp,hm,bytes,parsed,safe,_⟩ := wgsl_checkObject_races ok
  exact ⟨p,m,hp,hm,bytes,parsed,safe⟩

theorem reject_changed_object {policy cert wgsl other}
    (ok : checkWgslObject policy cert wgsl = .ok ()) (diff : other ≠ wgsl) :
    checkWgslObject policy cert other ≠ .ok () := by
  intro changed
  obtain ⟨p,m,hp,hm,eq,_⟩ := wgsl_checkObject_sound ok
  obtain ⟨q,n,hq,hn,eq',_⟩ := wgsl_checkObject_sound changed
  rw [hp] at hq
  cases hq
  rw [hm] at hn
  cases hn
  exact diff (eq'.trans eq.symm)

end MallowCert.Wgsl
