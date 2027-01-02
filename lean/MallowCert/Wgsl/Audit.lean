import Lean
import MallowCert.Wgsl.Ffi

namespace MallowCert.Wgsl

example := @MallowCert.Core.GpuScalar.field_grant
example := @MallowCert.Spirv.scalar_readonly
example := @MallowCert.Spirv.belowScalar_sound
example := @MallowCert.Wgsl.wgsl_checkObject_defined

private def wire (ws : List Nat) : ByteArray := ⟨(ws.flatMap Spirv.pack).toArray⟩

open Lean in
run_cmd do
  let policy := wire [0x31504757,1,107,64,1,1,0,4,0,1,0,0,0]
  -- gid, array length, unsigned comparison, selection, guarded store.
  let cert := wire [0x31434757,2,0,0,3,1,0,4,2,10,0,1,7,2,5,1,0,0,0,0,0,0,0]
  let bytes := assemble policy cert
  unless checkStatus policy cert bytes == 0 do throwError "WGSL: {explain policy cert bytes}"
  for bad in [bytes.extract 0 (bytes.size-1),bytes.set! 0 0,bytes.set! 20 0,bytes ++ " ".toUTF8] do
    unless checkStatus policy cert bad == 1 do throwError "WGSL accepted a changed source"
  for ws in [[2,0,0,5,1,0,0,0,0,0], [2,0,0,2,0,0,0], [7,1,0,0,0], [2,0,1,7,0,0,0,0]] do
    let invalid := wire (0x31434757::ws)
    unless checkStatus policy invalid (assemble policy invalid) != 0 do
      throwError "WGSL accepted an unguarded store or malformed SSA"

end MallowCert.Wgsl

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut stated : Nat := 0
  let mut seen : List Name := []
  for (name, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[idx.toNat]!
      unless owner == `MallowCert.Core.RaceFree || owner == `MallowCert.Core.GpuScalar ||
          owner.toString.startsWith "MallowCert.Wgsl." do continue
      unless seen.contains owner do seen := owner :: seen
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete WGSL declaration {name}"
    if let .axiomInfo .. := ci then throwError "Unexpected WGSL axiom {name}"
    unless ci.isTheorem do continue
    count := count + 1
    if (← Elab.Command.liftCoreM (findDeclarationRanges? name)).isSome then stated := stated + 1
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on forbidden axiom {ax}"
  for owner in [`MallowCert.Core.RaceFree, `MallowCert.Core.GpuScalar,
      `MallowCert.Wgsl.Mach, `MallowCert.Wgsl.Machine, `MallowCert.Wgsl.Certify,
      `MallowCert.Wgsl.Object, `MallowCert.Wgsl.Ffi] do
    unless seen.contains owner do throwError "Missing WGSL module {owner}"
  logInfo m!"Audited {count} WGSL theorems, 0 forbidden axioms, 0 unexpected axioms, 0 sorry ({stated} stated in source, the rest generated)"
