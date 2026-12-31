import MallowCert.Spirv.Object

namespace MallowCert.Spirv

/-- The C service owns the public mw_cert_check_spirv_object symbol and
    marshals slices. These internal entry points consume Lean ByteArrays. -/
@[export mw_lean_check_spirv_object]
def checkStatus (policy cert spv : ByteArray) : UInt32 :=
  match checkSpirvObject policy cert spv with
  | .ok () => 0
  | .error e => if e.startsWith "SPP1:" || e.startsWith "SPC1:" then 2 else 1

@[export mw_lean_explain_spirv_object]
def explain (policy cert spv : ByteArray) : String :=
  match checkSpirvObject policy cert spv with
  | .ok () => ""
  | .error e => e

/-- Blood supplies the lowered witness and source policy. Share one encoder
    with the decoder so no SPIR-V opcode tables are duplicated in Blood. -/
@[export mw_lean_encode_spirv]
def assemble (policy cert : ByteArray) : ByteArray :=
  match decodePolicy policy with
  | .error _ => .empty
  | .ok p =>
    match decodeCert p cert with
    | .error _ => .empty
    | .ok m => encode p m

theorem checkStatus_sound {policy cert spv} (ok : checkStatus policy cert spv = 0) :
    ∃ p m, decodePolicy policy = .ok p ∧ decodeCert p cert = .ok m ∧
      spv = encode p m ∧ decodeBinary spv = some (m.bound,m.instructions p) ∧ SafeModule p m := by
  unfold checkStatus at ok
  split at ok
  · exact spirv_checkObject_sound (by assumption)
  · split at ok <;> contradiction

end MallowCert.Spirv
