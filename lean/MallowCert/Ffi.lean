import MallowCert.Parser
import MallowCert.Wire
import MallowCert.Object

namespace MallowCert

/-- Match the exit codes of `mallow-cert certify`. -/
@[export mw_lean_certify_text]
def certifyTextStatus (content : String) : UInt32 :=
  match certifyText content with
  | .ok (_, true) => 0
  | .ok (_, false) => 1
  | .error _ => 2

@[export mw_lean_certify_wire]
def certifyWireStatus (bytes : ByteArray) : UInt32 := certifyWire bytes

@[export mw_lean_certify_wire_with_policy]
def certifyWireWithPolicyStatus (policy cert : ByteArray) : UInt32 :=
  certifyWireWithPolicy policy cert

@[export mw_lean_certify_object_with_policy]
def certifyObjectWithPolicyStatus (policy wire elf : ByteArray) : UInt32 :=
  checkObjectWithPolicy policy wire elf

@[export mw_lean_schema_fingerprint]
def schemaFingerprint (_ : UInt8) : UInt64 := machSchemaFingerprint

/-- Low word is the existing ABI status. High word is the decoded count
    on success. This probe does not check control flow or invariants. -/
@[export mw_lean_decode_mach_stream]
def decodeMachStreamStatus (bytes : ByteArray) : UInt64 :=
  match decodeMachInsnStream bytes with
  | none => 2
  | some insns =>
    if insns.all MachInsn.wellFormed then insns.size.toUInt64 <<< 32 else 1

end MallowCert
