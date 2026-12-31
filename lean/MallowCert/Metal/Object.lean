import MallowCert.Metal.Certify

/-! MTP1 is the independent source ABI (entry, group size, binding grants,
    field offsets/stride, length dependencies and shared arrays). MTC1 is
    the typed instruction witness. The payload grammar is shared with the
    compute decoder, but each wire and the final Metal source are checked. -/
namespace MallowCert.Metal
open Spirv

def decodePolicy := ShaderText.policy "MTP1"
def decodeCert := ShaderText.witness "MTC1"

def checkMetalObject (policyBytes certBytes mslBytes : ByteArray) : Except String Unit :=
  match decodePolicy policyBytes with
  | .error e => .error ("MTP1: " ++ e)
  | .ok p =>
    match decodeCert p certBytes with
    | .error e => .error ("MTC1: " ++ e)
    | .ok m =>
      if mslBytes.size > 131072 then .error "Metal source size limit"
      else match parse p m mslBytes with
        | none => .error "Metal source differs from MTC1"
        | some decoded => certify p decoded

theorem metal_checkObject_races {policy cert msl}
    (ok : checkMetalObject policy cert msl = .ok ()) :
    ∃ p m, decodePolicy policy = .ok p ∧ decodeCert p cert = .ok m ∧
      msl = render p m ∧ parse p m msl = some m ∧ SafeKernel p m ∧ Spirv.RaceFree p m := by
  unfold checkMetalObject at ok
  split at ok <;> try contradiction
  rename_i p hp
  split at ok <;> try contradiction
  rename_i m hm
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i decoded parsed
  obtain ⟨rfl,exactBytes⟩ := render_parse parsed
  exact ⟨p,_,hp,hm,exactBytes,parsed,certify_sound ok,certify_races ok⟩

theorem metal_checkObject_defined {policy cert msl}
    (ok : checkMetalObject policy cert msl = .ok ()) :
    ∃ p m, decodePolicy policy = .ok p ∧ decodeCert p cert = .ok m ∧
      ∀ a (u : Spirv.Input), Spirv.Conforms p a → u.lane < p.threads → Spirv.Defined p a u m.code := by
  unfold checkMetalObject at ok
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

theorem metal_checkObject_sound {policy cert msl}
    (ok : checkMetalObject policy cert msl = .ok ()) :
    ∃ p m, decodePolicy policy = .ok p ∧ decodeCert p cert = .ok m ∧
      msl = render p m ∧ parse p m msl = some m ∧ SafeKernel p m := by
  obtain ⟨p,m,hp,hm,bytes,parsed,safe,_⟩ := metal_checkObject_races ok
  exact ⟨p,m,hp,hm,bytes,parsed,safe⟩

theorem reject_changed_object {policy cert msl other}
    (ok : checkMetalObject policy cert msl = .ok ()) (diff : other ≠ msl) :
    checkMetalObject policy cert other ≠ .ok () := by
  intro changed
  obtain ⟨p,m,hp,hm,eq,_⟩ := metal_checkObject_sound ok
  obtain ⟨q,n,hq,hn,eq',_⟩ := metal_checkObject_sound changed
  rw [hp] at hq
  cases hq
  rw [hm] at hn
  cases hn
  exact diff (eq'.trans eq.symm)

end MallowCert.Metal
