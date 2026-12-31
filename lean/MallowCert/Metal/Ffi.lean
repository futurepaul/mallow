import MallowCert.Metal.Object

namespace MallowCert.Metal
open Spirv

@[export mw_lean_check_metal_object]
def checkStatus (policy cert msl : ByteArray) : UInt32 :=
  match checkMetalObject policy cert msl with
  | .ok () => 0
  | .error e => if e.startsWith "MTP1:" || e.startsWith "MTC1:" then 2 else 1

@[export mw_lean_explain_metal_object]
def explain (policy cert msl : ByteArray) : String :=
  match checkMetalObject policy cert msl with
  | .ok () => ""
  | .error e => e

/-- Rendering alone is never a verdict. Recheck the exact returned bytes. -/
@[export mw_lean_encode_metal]
def assemble (policy cert : ByteArray) : ByteArray :=
  match decodePolicy policy with
  | .error _ => .empty
  | .ok p =>
    match decodeCert p cert with
    | .error _ => .empty
    | .ok m => render p m

theorem checkStatus_sound {policy cert msl} (ok : checkStatus policy cert msl = 0) :
    ∃ p m, decodePolicy policy = .ok p ∧ decodeCert p cert = .ok m ∧
      msl = render p m ∧ parse p m msl = some m ∧ SafeKernel p m := by
  unfold checkStatus at ok
  split at ok
  · exact metal_checkObject_sound (by assumption)
  · split at ok <;> contradiction

end MallowCert.Metal
