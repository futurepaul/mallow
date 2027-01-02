import Lean
import MallowCert.Core.Simd

#print axioms MallowCert.Core.Simd.byte_chunks
#print axioms MallowCert.Core.Simd.lane_binary
#print axioms MallowCert.Core.Simd.lane_masked
#print axioms MallowCert.Core.Simd.pshufb_lane_local
#print axioms MallowCert.Core.Simd.permb_id
#print axioms MallowCert.Core.Simd.permi2b_eq_neonTbl2
#print axioms MallowCert.Core.Simd.compressb_order_preserving
#print axioms MallowCert.Core.Simd.compressb_allOnes
#print axioms MallowCert.Core.Simd.compressb_expandb_roundtrip
#print axioms MallowCert.Core.Simd.movb2m_eq_movemask
#print axioms MallowCert.Core.Simd.cmpbMask_eq_movb2m_binary
#print axioms MallowCert.Core.Simd.palignr_v128_eq_neonExt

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
#guard pshufb .v128 0x33221100 0x80020001 == 0x00220011
#guard permb .v256 0x000110 ((0xaa <<< (16 * 8)) ||| (0xbb <<< 8)) == 0xbbaa
#guard permi2b .v128 0x1100 0x1001 0x3344 == 0x4411
#guard compressb .v128 0b1010 true 0xdeadbeef 0x44332211 == 0x4422
#guard compressb .v128 0b1010 false 0xaabbccdd 0x44332211 == 0xaabb4422
#guard expandb .v128 0b1010 true 0xdeadbeef 0x4422 == 0x44002200
#guard expandb .v128 0b1010 false 0xaabbccdd 0x4422 == 0x44bb22dd
#guard compressb .v128 0b1010 true 0 (expandb .v128 0b1010 true 0 0x4422) == 0x4422
#guard movb2m .v128 0x807f == 2
#guard cmpbMask .v128 false 0x1122 0x1133 == 0xfffe
#guard cmpbMask .v128 true 0x7f80 0x0000 == 0x0002
#guard palignr .v128 0xaa 0x2211 1 == ((0xaa <<< (15 * 8)) ||| 0x22)
#guard palignr .v128 0xaa 0x2211 1 == neonExt 0xaa 0x2211 1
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
