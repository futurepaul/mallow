import Lean
import MallowCert.Core.Simd

#print axioms MallowCert.Core.Simd.byte_chunks
#print axioms MallowCert.Core.Simd.lane_binary
#print axioms MallowCert.Core.Simd.lane_masked

section
open MallowCert.Core.Simd
#guard simdAdd .v128 .b8 0xff 1 == 0
#guard binary .v128 .b8 .satAddU 0xff 1 == 0xff
#guard widenBytes .v256 .d32 0xff10 == 0xff00000010
#guard masked .v512 .b8 1 false 0x55aa 0xffee == 0x55ee
#guard masked .v512 .b8 1 true 0x55aa 0xffee == 0xee
#guard movemask .v128 0x807f == 2
#guard cmpEqMask .v512 .b8 0x100 0 == 0xfffffffffffffffd
#guard product64 0 3 3 == 5
end

open Lean in
run_cmd do
  let env ← getEnv
  let modules := [`MallowCert.Core.Simd]
  let mut seen : List Name := []
  let mut total := 0
  let mut used : List Name := []
  for (name,ci) in env.constants do
    let mod := if let some i := env.getModuleIdxFor? name then
        env.header.moduleNames[i.toNat]! else env.header.mainModule
    unless modules.contains mod do continue
    if ci matches .axiomInfo _ then throwError "Unexpected integer SIMD axiom {name}"
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete integer SIMD declaration {name}"
    if ci.isTheorem then
      unless seen.contains mod do seen := mod :: seen
      total := total + 1
      for ax in ← collectAxioms name do
        unless [``propext,``Classical.choice,``Quot.sound].contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
        unless used.contains ax do used := ax :: used
  for mod in modules do
    unless seen.contains mod do throwError "{mod} missing from integer SIMD audit"
  logInfo m!"Audited {total} integer SIMD theorems, 0 native bv_decide checks, 0 forbidden axioms, 0 unexpected axioms, 0 sorry. Axioms used: {used}"
