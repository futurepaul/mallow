import Lean
import MallowCert.PtxFfi

namespace MallowCert.Ptx

/-- Small structured witnesses exercise both the instruction semantics and
    decoder. All test mutations must still be canonical PTX. -/
private def witness (code : List PtxInsn) : PtxModule :=
  ⟨"probe",[],[],128,[(.u32,[.r 0,.r 1]),(.pred,[.r 2]),(.u64,[.tmp .a0])],
    [("tile",512)],code.toArray⟩

private def probePolicy : PtxPolicy := ⟨"probe",128,[],[]⟩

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
  let scaled := fun i k => [PtxInsn.alu .mul_lo .u64 (.tmp .a0) [.imm i,.imm k],
    .alu .addOp .u64 (.tmp .a0) [.symbol "tile",.reg (.tmp .a0)],
    .mem false .shared .u32 (.tmp .a0) [.r 1],.ret]
  let depth := [tid,cmp] ++ List.replicate 64 branch ++ [.label "$L_end",.barrier,.ret]
  let cases := [
    (depth,true),
    ([tid,cmp,branch,.label "$L_end",.barrier,.ret],true),
    ([.alu .mov .u32 (.r 0) [.special .ctaid_x],cmp,branch,.barrier,.label "$L_end",.ret],true),
    ([tid,cmp,.trap (some (.negative (.r 2))),.ret],false),
    ([tid,cmp,.warp .ballot (.r 1) [.reg (.r 2)],.ret],true),
    ([tid,cmp,branch,.warp .down (.r 1) [.reg (.r 0),.imm 1,.imm 31],.label "$L_end",.ret],false),
    (divergent,false),(sameCount,false),(load 508,true),(load 512,false),(load 1,false),
    (scaled 127 4,true),(scaled 128 4,false),(scaled 1 3,false),(scaled (2^62) 4,false),
    ([tid,.alu .divOp .u32 (.r 1) [.imm 10,.reg (.r 0)],.ret],false),
    ([tid,.alu .rem .u32 (.r 1) [.reg (.r 0),.imm 3],.ret],true),
    ([.alu .divOp .s32 (.r 1) [.imm 2147483648,.imm 4294967295],.ret],false),
    ([.trap none,.ret],false),([.label "$L_loop",.bra none "$L_loop"],false)]
  for (code,want) in cases do
    let m := witness code
    unless decodePtx (renderPtx m) == some m && certify m probePolicy == want do
      throwError "PTX audit failed for {repr code}"
  -- Only the late body can reach the latch from the header. An exit-only
  -- write and a dead predecessor of the latch must leave r1 preserved.
  let write := PtxInsn.alu .mov .u32 (.r 1) [.imm 1]
  let loop := witness [
    .label "$L_head",cmp,branch,.bra none "$L_body",
    .label "$L_step",cmp,.alu .addOp .u32 (.r 0) [.reg (.r 0),.imm 1],.bra none "$L_head",
    .label "$L_end",write,.ret,
    .label "$L_dead",write,.bra none "$L_step",
    .label "$L_body",.alu .mov .u64 (.tmp .a0) [.imm 0],.bra none "$L_step"]
  let some l := suggest loop 0 1 (fun _ => .num 0) | throwError "missed loop"
  unless l.keep == [.r 1] do throwError "incorrect preserved registers {repr l.keep}"
  unless (suggest loop 4 1 (fun _ => .num 0)).isNone do throwError "mistook step for header"
  logInfo m!"Passed {cases.length} PTX execution checks"

open Lean in
run_cmd do
  -- Both cache modes decode to a single 16-byte read of all four lanes.
  for sp in [Space.global,.global_cs] do
    let ds := [PtxReg.r 0,.r 1,.r 2,.r 3]
    let ins := PtxInsn.mem false sp .v4_u32 (.tmp .a0) ds
    let some decoded := decodeInsn ins.render | throwError "vector load decode failed"
    let u : Input := ⟨⟨1,[],fun _ => 0,fun _ => 0⟩,0,0,fun _ _ => 0⟩
    let data := fun r => ds.idxOf r + 10
    let some (.access space 4096 ty false,1,after) :=
        advance u 0 (fun _ => 4096) data (fetch (witness [decoded]) 0)
      | throwError "vector load execution failed"
    unless decoded == ins && space == sp && ty.bytes == 16 && ds.all (fun d => after d == data d) do
      throwError "incorrect vector load semantics"
  -- Exercise byte order, sign extension, the accumulator and low-word wrap.
  unless dp4a true 0x7F80FF01 0xFE0304FB 0 == 2^32 - 647 &&
         dp4a false 0x7F80FF01 0xFE0304FB 0xffffffff == 1144 do
    throwError "wrong dp4a lane arithmetic"
  for op in [Op.dp4a_s,.dp4a_u] do
    let ins := PtxInsn.alu op .s32 (.r 1) [.reg (.r 0),.imm 0xFE0304FB,.reg (.r 1)]
    let m := witness [ins,.ret]
    let regs : Regs := fun r => if r == .r 0 then 0x7F80FF01 else 1
    let u : Input := ⟨⟨1,[],fun _ => 0,fun _ => 0⟩,0,0,fun _ _ => 0⟩
    let some (_,_,after) := advance u 0 regs (fun _ => 42) (fetch m 0)
      | throwError "dp4a did not execute"
    unless after (.r 1) == (if op == .dp4a_s then 2^32 - 646 else 1146) &&
        certifyText (renderPtx m) probePolicy == some m do
      throwError "dp4a decode or execution failed"
  for line in ["    dp4a.s32.u32 %r1, %r0, %r0, %r1;",
      "    dp4a.s32.s32 %r1, %r0, %r1;", "    mul.rn.u32 %r1, %r0, %r1;"] do
    unless (decodeInsn line).isNone do throwError "accepted invalid PTX {line}"
  let f := PtxReg.r 3
  let code := [PtxInsn.alu .mov .b32 f [.reg (.r 1)],
    .setp .lt .u32 (.r 2) (.reg (.r 0)) (.imm 3),
    .alu .selp .f32 f [.reg f,.reg f,.reg (.r 2)],
    .alu .mov .b32 (.r 1) [.reg f],.ret]
  for op in [Op.mulOp,.addOp,.subOp,.mul_rn,.add_rn,.sub_rn] do
    let m := witness (.alu op .f32 f [.reg f,.reg f] :: code)
    let m := {m with regs := (.f32,[f]) :: m.regs}
    unless certifyText (renderPtx m) probePolicy == some m do
      throwError "failed to certify bit casts, select or {op.text}"

open Lean in
run_cmd do
  let p := ByteArray.mk #[80,84,80,49,5,0,0,0,112,114,111,98,101,128,0,0,0,0,0,0,0,0,0,0,0]
  let text := (renderPtx (witness [.ret])).toUTF8
  let mut c := ByteArray.mk #[80,84,67,49]
  for i in [:4] do c := c.push (text.size >>> (8*i)).toUInt8
  c := c ++ text
  unless checkPtx p c text == 0 && checkPtx p c (text.push 0) == 1 &&
      checkPtx (p.push 0) c text == 2 && checkPtx p (c.push 0) text == 2 &&
      checkPtx (p.set! 8 255) c text == 2 && checkPtx p (c.set! 0 0) text == 2 do
    throwError "PTX wire framing, UTF-8 or exact output check failed"
  for i in [:p.size] do
    unless (decodePtxPolicy (p.extract 0 i)).isNone do throwError "accepted policy prefix"
  for i in [:c.size] do
    unless (decodePtxCert (c.extract 0 i)).isNone do throwError "accepted certificate prefix"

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
    let policy ← IO.FS.readBinFile (path ++ ".policy")
    let cert ← IO.FS.readBinFile (path ++ ".cert")
    let ptx ← IO.FS.readBinFile path
    match checkPtx policy cert ptx with
    | 0 =>
      let some p := decodePtxPolicy policy | throw (IO.userError "invalid policy")
      if launchOK p ⟨blocks,buffers,fun _ => 0,fun _ => 0⟩ then IO.println "accept"
      else IO.println "reject"
    | 1 => IO.println "reject"
    | _ => IO.println "invalid"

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
