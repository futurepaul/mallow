import Lean
import MallowCert.PtxCertify

namespace MallowCert.Ptx

/-- Small structured witnesses exercise both the instruction semantics and
    decoder. All test mutations must still be canonical PTX. -/
private def witness (code : List PtxInsn) : PtxModule :=
  ⟨"probe",[],[],128,[(.u32,[.r 0,.r 1]),(.pred,[.r 2]),(.u64,[.tmp .a0])],
    [("tile",512)],code.toArray⟩

private def probeLaunch : Launch := {blocks := 1, buffers := []}

open Lean in
run_cmd do
  let tid := PtxInsn.alu .mov .u32 (.r 0) [.special .tid_x]
  let branch := PtxInsn.bra (some (.negative (.r 2))) "$L_end"
  let cmp := PtxInsn.setp .lt .u32 (.r 2) (.reg (.r 0)) (.imm 64)
  let divergent := [tid,cmp,branch,.barrier,.label "$L_end",.ret]
  let sameCount := [tid,cmp,branch,.barrier,.ret,.label "$L_end",.barrier,.ret]
  let load := fun off => [PtxInsn.alu .mov .u64 (.tmp .a0) [.symbol "tile"],
    .alu .addOp .u64 (.tmp .a0) [.reg (.tmp .a0),.imm off],
    .mem false .shared .u32 (.tmp .a0) [.r 1],.ret]
  let cases := [
    ([tid,cmp,branch,.label "$L_end",.barrier,.ret],true),
    ([.alu .mov .u32 (.r 0) [.special .ctaid_x],cmp,branch,.barrier,.label "$L_end",.ret],true),
    ([tid,cmp,.trap (some (.negative (.r 2))),.ret],false),
    ([tid,cmp,.warp .ballot (.r 1) [.reg (.r 2)],.ret],true),
    ([tid,cmp,branch,.warp .down (.r 1) [.reg (.r 0),.imm 1,.imm 31],.label "$L_end",.ret],false),
    (divergent,false),(sameCount,false),(load 508,true),(load 512,false),(load 1,false),
    ([tid,.alu .divOp .u32 (.r 1) [.imm 10,.reg (.r 0)],.ret],false),
    ([tid,.alu .rem .u32 (.r 1) [.reg (.r 0),.imm 3],.ret],true),
    ([.alu .divOp .s32 (.r 1) [.imm 2147483648,.imm 4294967295],.ret],false),
    ([.trap none,.ret],false),([.label "$L_loop",.bra none "$L_loop"],false)]
  for (code,want) in cases do
    let m := witness code
    unless decodePtx (renderPtx m) == some m && certify m probeLaunch == want do
      throwError "PTX audit failed for {repr code}"
  logInfo m!"Passed {cases.length} PTX execution checks"

/-- Batch bridge for integration tests, prior to linking the Lean FFI.
    Each line has PATH BLOCKS followed by name:deviceAddress:count:stride:r|w.
    A malformed file is distinguished from a rejected *decoded* program. -/
private def readBuffer (s : String) : Option Buffer := do
  let [name,base,count,stride,mode] := s.splitOn ":" | none
  guard (ident name && (mode == "w" || mode == "r"))
  return ⟨name,← base.toNat?,← count.toNat?,← stride.toNat?,mode == "w"⟩

end MallowCert.Ptx

open MallowCert.Ptx

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a PTX launch manifest")
  for row in (← IO.FS.readFile file).splitOn "\n" do
    if row.isEmpty then continue
    let path :: grid :: desc := row.splitOn " " | throw (IO.userError "invalid launch")
    let some blocks := grid.toNat? | throw (IO.userError "invalid grid size")
    let some buffers := desc.mapM readBuffer | throw (IO.userError "invalid buffer arguments")
    let text ← IO.FS.readFile path
    if (certifyText text {blocks,buffers}).isSome then IO.println "accept"
    else if (decodePtx text).isSome then IO.println "reject"
    else IO.println "invalid"

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, ci) in env.constants do
    -- Select by declaring module, including generated/private declarations
    -- and the local driver, independently of namespace spelling.
    if let some idx := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[idx.toNat]!
      unless owner.toString.startsWith "MallowCert.Ptx" do continue
    if let .axiomInfo .. := ci then throwError "Unexpected PTX axiom {name}"
    unless ci.isTheorem do continue
    count := count + 1
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on forbidden axiom {ax}"
  logInfo m!"Audited {count} PTX theorems, 0 forbidden axioms"
