import MallowCert.Core.Requires
import MallowCert.WireReader

namespace MallowCert.PolicyWire
open Core WireReader

def x86RequiresMarker : UInt32 := 0xfffffffd
def armRequires : UInt8 := 0x10
def wasmRequires : UInt8 := 4

def ops : List ReqOp := [.eq,.ne,.ltU,.leU,.gtU,.geU,.ltS,.leS,.gtS,.geS]
def kinds : List ReqKind := [.word,.u32,.i32,.u16,.i16,.u8,.i8,.bool]
def literal : UInt8 := 255

private def operand : WireDecode ReqAtom := do
  let tag ← byte
  let stack : Bool ← WireField.read
  let bits ← u64
  if tag == literal then
    guard (!stack)
    return .lit bits.toBitVec
  let some k := kinds[tag.toNat]? | failure
  guard (bits.toNat < 2^32)
  return .arg stack bits.toNat k

/-- Same little-endian row for all three targets. Each comparison is
    one tag and two (kind, stack, payload) triples. -/
def readRequires : WireDecode (List RequiresPred) := do
  let n := (← u32).toNat
  guard (n * 21 ≤ (← get).remaining)
  let mut ps := []
  for _ in [:n] do
    let some op := ops[(← byte).toNat]? | failure
    ps := ⟨op, ← operand, ← operand⟩ :: ps
  return ps.reverse

end MallowCert.PolicyWire
