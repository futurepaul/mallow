import Lean
import MallowCert.Core.Ieee754

open MallowCert.Core.Ieee754 FpFormat

open Lean in
run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut stated := 0
  let mut used : List Name := []
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `MallowCert.Core.Ieee754 do continue
    if ci matches .axiomInfo _ then throwError "Unexpected axiom {name}"
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete declaration {name}"
    if ci.isTheorem then
      total := total + 1
      if (← Elab.Command.liftCoreM (findDeclarationRanges? name)).isSome then stated := stated + 1
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
        unless used.contains ax do used := ax :: used
  unless stated > 0 do throwError "Missing Ieee754 theorems"
  logInfo m!"Audited {total} Ieee754 theorems ({stated} in source), 0 sorry, 0 forbidden axioms"
  logInfo m!"Axioms used {used}"

#print axioms FpFormat.pack_unpack
#print axioms FpFormat.eval_agree
#print axioms FpFormat.extremum_agree_iff
#print axioms FpFormat.min_max_agree_iff
#print axioms cinema_fma_one_ulp

#guard binary32.canonicalNaN == 0x7fc00000 && binary64.canonicalNaN == 0x7ff8000000000000
#guard binary32.isSNaN 0x7f800001 && binary64.isQNaN 0xfff8000000000001
#guard binary32.isSubnormal 0x807fffff && binary32.isNormal 0x00800000
#guard binary64.isInf 0xfff0000000000000 && !(binary64.isFinite 0x7ff8000000000000)
#guard (binary64.decode 0x8000000000000001).any fun v =>
  v.sign && v.mantissa == 1 && v.exp == -1074
#guard (binary32.decode 0x3f800000).any fun v =>
  !v.sign && v.mantissa == 2^23 && v.exp == -23
#guard binary32.add x86SseProfile .rdn 0x3f800000 0xbf800000 == 0x80000000
#guard binary32.add x86SseProfile .rne 0x3f800000 0x33800000 == 0x3f800000
#guard binary32.add x86SseProfile .rne 0x3f800001 0x33800000 == 0x3f800002
#guard binary64.sqrt arm64DefaultProfile .rne 0x4000000000000000 == 0x3ff6a09e667f3bcd
#guard binary32.fma x86SseProfile .rne 0x3f800001 0x3fc00000 0x80800000 == 0x3fc00001
#guard binary64.fma arm64DefaultProfile .rne 0x3ff0000000000001 0x3ff8000000000000
  0x8010000000000000 == 0x3ff8000000000001
#guard binary32.div ptxRnProfile .rne 0x3f800000 0x40400000 == 0x3eaaaaab
#guard binary32.mul ptxFtzProfile .rne 0x00800000 0x3f7fffff == 0
#guard binary32.mul ptxFtzProfile .rne 0x00800001 0x3f7ffffe == 0x00800000
#guard binary32.mulUnderflow arm64DefaultProfile .rne 0x00800001 0x3f7ffffe
#guard !binary32.mulUnderflow x86SseProfile .rne 0x00800001 0x3f7ffffe
#guard (binary32.round .rtz ⟨false, 1, 128⟩).overflow
#guard (binary32.round .rtz ⟨false, 1, 128⟩).bits == 0x7f7fffff
#guard (binary32.round .rup ⟨false, 1, -150⟩).bits == 1
#guard binary32.min x86SseProfile 0 0x80000000 == binary32.min arm64DefaultProfile 0 0x80000000
#guard binary32.min x86SseProfile 0 0x7f800001 == 0x7f800001
#guard binary32.min arm64MinNumProfile 0 0x7f800001 == 0x7fc00001
#guard binary32.min arm64MinNumProfile 0 0x7fc00001 == 0
#guard binary32.min wasm32Profile 0 0x7fc00001 == 0xffc00000
#guard binary32.cmpEq ptxFtzProfile 1 0 && !binary32.cmpEq ptxRnProfile 1 0
#guard f32ToF64 x86SseProfile 1 == 0x36a0000000000000
#guard f64ToF32 ptxFtzProfile .rne 0x380fffffe0000001 == 0
#guard i32ToF32 .rne 0xffffffff == 0xbf800000 && u64ToF64 .rne 0xffffffffffffffff == 0x43f0000000000000
#guard f32ToU32 x86SseProfile 0x7fc00000 == 0
#guard f64ToU32 x86SseProfile 0x41f0000000100000 == 1  -- 2^32 + 1
#guard f32ToU64 x86SseProfile 0xc0000000 == 0xfffffffffffffffe  -- -2
#guard f64ToU64 x86SseProfile 0xfff0000000000001 == 0x8000000000000000
#guard f32ToU64 x86SseProfile 0x7f800000 == 0
#guard f64ToU64 x86SseProfile 0x43efffffffffffff == 0xfffffffffffff800
#guard f64ToU64 x86SseProfile 0x43f0000000000000 == 0
#guard f64ToU32 arm64DefaultProfile 0x41f0000000100000 == 0xffffffff
#guard f64ToI64 wasm32Profile 0xfff8000000000000 == 0
#guard f64ToU64 ptxRnProfile 0x7ff8000000000000 == 0x8000000000000000
