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

/-- One guarded access to a read-only `src` and a writable `dst`, addressed
    exactly as emitted. The element strides come from the policy. -/
private def memoryWitness (guarded : Bool) (body : List PtxInsn) : PtxModule :=
  let name := fun s => "param_" ++ s
  let entry : List PtxInsn := [
    .param .u64 (.ptr 0) (name "src_ptr"),.param .u64 (.len 0) (name "src_len"),
    .param .u64 (.ptr 1) (name "dst_ptr"),.param .u64 (.len 1) (name "dst_len"),
    .alu .mov .u32 (.r 0) [.special .ctaid_x],
    .cvt .plain .u64 .u32 (.tmp .t64) (.reg (.r 0)),
    .setp .lt .u64 (.r 2) (.reg (.tmp .t64)) (.reg (.len 0)),
    .setp .lt .u64 (.r 3) (.reg (.tmp .t64)) (.reg (.len 1))]
  let guards : List PtxInsn := [.bra (some (.negative (.r 2))) "$L_end",
    .bra (some (.negative (.r 3))) "$L_end"]
  let exit : List PtxInsn := [.label "$L_end",.ret]
  { name := "probe", align16 := [], threads := 128, shared := []
    params := [(.u64,name "src_ptr"),(.u64,name "src_len"),(.u64,name "dst_ptr"),(.u64,name "dst_len")]
    regs := [(.u32,[.r 0,.r 1,.r 4]),(.pred,[.r 2,.r 3]),(.f32,[.tmp .ft0]),
      (.u64,[.ptr 0,.len 0,.ptr 1,.len 1,.tmp .a0,.tmp .a1,.tmp .t64])]
    code := (entry ++ (if guarded then guards else []) ++ body ++ exit).toArray }

private def strided (stride : Nat) : PtxPolicy :=
  ⟨"probe",128,[⟨"src",false,"src",2^31,stride⟩,⟨"dst",true,"dst",2^31,stride⟩],[]⟩

private def addressed (buf : Nat) (idx : PtxReg) (scale offset : Nat) : List PtxInsn :=
  [if scale == 1 then .cvt .plain .u64 .u32 (.tmp .a1) (.reg idx)
    else .alu .mul_wide .u32 (.tmp .a1) [.reg idx,.imm scale]] ++
  (if offset == 0 then [] else [.alu .addOp .u64 (.tmp .a1) [.reg (.tmp .a1),.imm offset]]) ++
  [.alu .addOp .u64 (.tmp .a0) [.reg (.ptr buf),.reg (.tmp .a1)]]

open Lean in
run_cmd do
  let expect := fun (what : String) (m : PtxModule) (p : PtxPolicy) (want : Bool) =>
    show Elab.Command.CommandElabM Unit from do
    unless (certifyText (renderPtx m) p).isSome == want do
      throwError "PTX memory audit: {what} should be {if want then "accepted" else "rejected"}"
  let field := fun (buf scale offset : Nat) (t : PtxType) (d : PtxReg) (w : Bool) =>
    addressed buf (.r 0) scale offset ++ [.mem w .global t (.tmp .a0) [d]]
  let w32 := PtxReg.r 1
  let w64 := PtxReg.tmp .t64
  -- (stride, buffer, scale, offset, type, register, write, accepted)
  let fields : List (Nat × Nat × Nat × Nat × PtxType × PtxReg × Bool × Bool) := [
    (16,0,16,0,.u32,w32,false,true),(16,0,16,4,.u32,w32,false,true),(16,0,16,12,.u32,w32,false,true),
    (16,1,16,4,.u32,w32,true,true),(16,1,16,8,.f32,.tmp .ft0,true,true),
    (16,0,16,15,.u8,w32,false,true),(16,0,16,14,.s16,w32,false,true),(16,0,16,8,.u64,w64,false,true),
    (20,0,20,16,.u32,w32,false,true),(1,0,1,0,.u8,w32,false,true),(1,1,1,0,.s8,w32,true,true),(8,1,8,0,.s64,w64,true,true),
    -- Past the element, straddling it, or misaligned in it.
    (16,0,16,16,.u32,w32,false,false),(16,0,16,13,.u32,w32,false,false),(16,0,16,2,.u32,w32,false,false),
    (16,0,16,1,.u16,w32,false,false),(16,0,16,4,.u64,w64,false,false),(16,0,16,12,.u64,w64,false,false),
    -- An aligned offset is misaligned in every other element.
    (20,0,20,8,.u64,w64,false,false),(1,0,1,1,.u8,w32,false,false),(6,0,6,0,.u32,w32,false,false),(1,0,1,0,.u16,w32,false,false),
    -- The multiplier must be the stride of the policy.
    (16,0,4,0,.u32,w32,false,false),(16,0,32,0,.u32,w32,false,false),(4,0,16,4,.u32,w32,false,false),
    -- Permissions and register widths.
    (16,0,16,4,.u32,w32,true,false),(16,0,16,8,.u64,w32,false,false),(1,0,1,0,.u8,.r 2,false,false)]
  for (stride,buf,scale,offset,t,d,w,want) in fields do
    let m := memoryWitness true (field buf scale offset t d w)
    expect s!"field {t.text} at {offset} of {stride}" m (strided stride) want
    expect "unguarded field" (memoryWitness false (field buf scale offset t d w)) (strided stride) false
  -- A 64-bit index is exact only because its bound keeps the product in range.
  let wide := [PtxInsn.alu .mul_lo .u64 (.tmp .a1) [.reg (.tmp .t64),.imm 16],
    .alu .addOp .u64 (.tmp .a0) [.reg (.ptr 0),.reg (.tmp .a1)],.mem false .global .u32 (.tmp .a0) [w32]]
  expect "64-bit index" (memoryWitness true wide) (strided 16) true
  expect "unguarded 64-bit index" (memoryWitness false wide) (strided 16) false
  expect "uniform barrier" (memoryWitness true [.barrier]) (strided 16) true
  expect "zero stride" (memoryWitness true [.barrier]) (strided 0) false
  -- Atomics: write permission, bounds, alignment and operand registers.
  let ops := [Atom.add,.min,.max,.or,.cas]
  let atom := fun (op : Atom) (d a : PtxReg) =>
    PtxInsn.atom op d a (List.replicate op.arity (.reg (.r 0)))
  for op in ops do
    let at_ := fun buf scale offset => addressed buf (.r 0) scale offset ++ [atom op w32 (.tmp .a0)]
    let insn := atom op w32 (.tmp .a0)
    unless decodeInsn insn.render == some insn do throwError "{op.text} does not round-trip"
    expect s!"{op.text}" (memoryWitness true (at_ 1 4 0)) (strided 4) true
    expect s!"{op.text} on read-only" (memoryWitness true (at_ 0 4 0)) (strided 4) false
    expect s!"{op.text} unguarded" (memoryWitness false (at_ 1 4 0)) (strided 4) false
    expect s!"{op.text} on bytes" (memoryWitness true (at_ 1 1 0)) (strided 1) false
    expect s!"{op.text} misaligned" (memoryWitness true (at_ 1 16 2)) (strided 16) false
    expect s!"{op.text} past the element" (memoryWitness true (at_ 1 4 4)) (strided 4) false
    for (d,a) in [(PtxReg.r 2,PtxReg.tmp .a0),(.tmp .ft0,.tmp .a0),(w64,.tmp .a0),(w32,.r 0),(w32,.ptr 1)] do
      expect s!"{op.text} registers" (memoryWitness true (addressed 1 (.r 0) 4 0 ++ [atom op d a]))
        (strided 4) false
    -- The previous value is arbitrary, so it is an index only once guarded.
    let store := addressed 1 w32 4 0 ++ [.mem true .global .u32 (.tmp .a0) [.r 0]]
    let guard_ := [PtxInsn.cvt .plain .u64 .u32 (.tmp .t64) (.reg w32),
      .setp .lt .u64 (.r 2) (.reg (.tmp .t64)) (.reg (.len 1)),.bra (some (.negative (.r 2))) "$L_end"]
    expect s!"{op.text} result as index" (memoryWitness true (at_ 1 4 0 ++ guard_ ++ store)) (strided 4) true
    expect s!"{op.text} raw result as index" (memoryWitness true (at_ 1 4 0 ++ store)) (strided 4) false
    -- A guard on the old value says nothing about the value read later.
    expect s!"{op.text} stale guard" (memoryWitness true (at_ 1 4 0 ++ guard_ ++ at_ 1 4 0 ++ store))
      (strided 4) false
  for line in ["    atom.global.add.u32 %r1, [%_a0], %r0, %r0;","    atom.global.cas.b32 %r1, [%_a0], %r0;",
      "    atom.global.add.s32 %r1, [%_a0], %r0;","    atom.shared.add.u32 %r1, [%_a0], %r0;",
      "    atom.global.cas.u32 %r1, [%_a0], %r0, %r0;","    atom.global.xor.b32 %r1, [%_a0], %r0;"] do
    unless (decodeInsn line).isNone do throwError "accepted invalid PTX {line}"
  -- Execute through the decoder: the old word is returned, the new one stored.
  let word := 0xFFFFFFF0
  let runs : List (Atom × Nat × Nat × Nat) := [
    (.add,0x20,0,0x10),(.min,7,0,7),(.min,0xFFFFFFFF,0,word),(.max,7,0,word),
    (.max,0xFFFFFFFF,0,0xFFFFFFFF),(.or,0x0F,0,0xFFFFFFFF),(.cas,word,9,9),(.cas,8,9,word)]
  for (op,x,y,want) in runs do
    let args := [Arg.reg (.r 0),.reg (.r 4)].take op.arity
    let some insn := decodeInsn (PtxInsn.atom op w32 (.tmp .a0) args).render | throwError "decode"
    let u : Input := ⟨⟨1,[],fun _ => 0,fun _ => 0⟩,0,0,fun _ _ => 0⟩
    let regs : Regs := fun r => if r == .r 0 then x else if r == .r 4 then y else 4096
    let some (e,1,after) := advance u 0 regs (fun _ => word) (lower (witness []) 0 insn)
      | throwError "{op.text} did not execute"
    let s : PtxMachine 1 := ⟨fun _ => [],storeWord (fun _ => 0xAA) 4096 word,fun _ => 0⟩
    let t := s.commit e fun _ => 0
    unless after w32 == word && after (.r 0) == x && loadWord t.globalMem 4096 == want &&
        t.globalMem 4095 == 0xAA && t.globalMem 4100 == 0xAA do
      throwError "wrong {op.text} semantics"
  logInfo m!"Passed {2 * fields.length + 4} PTX field and {ops.length} atomic operation checks"

open Lean in
run_cmd do
  let str := fun (s : String) => Id.run do
    let mut out := ByteArray.empty
    for i in [:4] do out := out.push (s.utf8ByteSize >>> (8*i)).toUInt8
    return out ++ s.toUTF8
  let policy := fun (element : String) =>
    ByteArray.mk #[80,84,80,49] ++ str "probe" ++ ByteArray.mk #[128,0,0,0,1,0,0,0] ++ str element ++
      ByteArray.mk #[1] ++ str "n" ++ ByteArray.mk #[255,255,255,127,0,0,0,0,0,0,0,0]
  for (element,want) in [("n",4),("1:n",1),("16:n",16),("20:n",20)] do
    let some p := decodePtxPolicy (policy element) | throwError "rejected element {element}"
    unless p.buffers.map (fun b => (b.name,b.stride,b.atLeast)) == [("n",want,"n")] do
      throwError "wrong stride for {element}"
  for element in ["4:n","0:n","016:n","+8:n","1_6:n","-1:n",":n","16:","16:n:n","x:n","4294967296:n","16: n"] do
    unless (decodePtxPolicy (policy element)).isNone do throwError "accepted element {element}"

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
