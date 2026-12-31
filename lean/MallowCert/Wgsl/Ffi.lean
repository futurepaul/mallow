import MallowCert.Wgsl.Object

namespace MallowCert.Wgsl
open Spirv

@[export mw_lean_check_wgsl_object]
def checkStatus (policy cert wgsl : ByteArray) : UInt32 :=
  match checkWgslObject policy cert wgsl with
  | .ok () => 0
  | .error e => if e.startsWith "WGP1:" || e.startsWith "WGC1:" then 2 else 1

@[export mw_lean_explain_wgsl_object]
def explain (policy cert wgsl : ByteArray) : String :=
  match checkWgslObject policy cert wgsl with
  | .ok () => ""
  | .error e => e

/-- Rendering alone is never a verdict. Recheck the exact returned bytes. -/
@[export mw_lean_encode_wgsl]
def assemble (policy cert : ByteArray) : ByteArray :=
  match decodePolicy policy with
  | .error _ => .empty
  | .ok p =>
    match decodeCert p cert with
    | .error _ => .empty
    | .ok m => render p m

theorem checkStatus_sound {policy cert wgsl} (ok : checkStatus policy cert wgsl = 0) :
    ∃ p m, decodePolicy policy = .ok p ∧ decodeCert p cert = .ok m ∧
      wgsl = render p m ∧ parse p m wgsl = some m ∧ SafeShader p m := by
  unfold checkStatus at ok
  split at ok
  · exact wgsl_checkObject_sound (by assumption)
  · split at ok <;> contradiction

end MallowCert.Wgsl
