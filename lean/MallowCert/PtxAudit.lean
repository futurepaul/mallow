import Lean
import MallowCert.PtxFfi

namespace MallowCert.Ptx

#print axioms or32_le
#print axioms upper_sound
#print axioms raceScope_sound
#print axioms ptxRaceScope_sound

/-- Small structured witnesses exercise both the instruction semantics and
    decoder. All test mutations must still be canonical PTX. -/
private def witness (code : List PtxInsn) : PtxModule :=
  ⟨"probe",[],[],128,[(.u32,[.r 0,.r 1]),(.pred,[.r 2]),(.u64,[.tmp .a0])],
    [("tile",512)],code.toArray⟩

private def probePolicy : PtxPolicy := ⟨"probe",128,[],[]⟩

/-- All lanes of a warp can take the last step at this bound. One
    extra iteration would wrap the lane with residue zero. -/
private def warpStride (bound : Nat) :=
  let i := Term.low (.sym 1 (.r 0))
  let n := Term.low (.scalar "param_n")
  strideOK probePolicy [.bin .lt i n, .bin .le n (.num bound)] i (.num 32)

#guard alu .selp .u64 [.num (2^32+7),.num 8,.num 1] ==
  some (.tri .sel64 (.num (2^32+7)) (.num 8) (.num 1))
#guard Tri.sel64.eval (2^32+7) 8 1 == 2^32+7
#guard Tri.sel64.eval 8 (2^32+9) 0 == 2^32+9
#guard warpStride (2^32 - 32)
#guard !warpStride (2^32 - 31)
#guard Packed.tile 64 4 5 64 0 == Packed.tile 64 4 5 0 4
#guard Packed.tile 64 4 8 64 0 != Packed.tile 64 4 8 0 4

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
  let some l := suggest (loopHints loop) 0 1 {base := fun _ => .num 0} | throwError "missed loop"
  unless l.keep == [.r 1] do throwError "incorrect preserved registers {repr l.keep}"
  unless (suggest (loopHints loop) 4 1 {base := fun _ => .num 0}).isNone do throwError "mistook step for header"
  logInfo m!"Passed {cases.length} PTX execution checks"

open Lean in
run_cmd do
  -- Both cache modes decode to a single 16-byte read of all four lanes.
  for sp in [Space.global,.global_cs] do
    let ds := [PtxReg.r 0,.r 1,.r 2,.r 3]
    let ins := PtxInsn.mem false sp .v4_u32 (.tmp .a0) ds
    let some decoded := decodeInsn ins.render | throwError "vector load decode failed"
    let u : Input := ⟨⟨1,[],fun _ => 0,fun _ => 0⟩,0,0,fun _ _ => 0,fun _ => 0⟩
    let data := fun r => ds.idxOf r + 10
    let some (.access space 4096 ty false,1,after) :=
        advance u 0 (fun _ => 4096) data (fetch (witness [decoded]) 0)
      | throwError "vector load execution failed"
    unless decoded == ins && space == sp && ty.bytes == 16 && ds.all (fun d => after d == data d) do
      throwError "incorrect vector load semantics"
  -- A signed destination still holds just the low 32 bits, even when
  -- the high bit is set and the discarded half is nonzero.
  for src in [PtxType.u64,.s64] do
    for dst in [PtxType.u32,.s32] do
      let ins := PtxInsn.cvt .plain dst src (.r 1) (.reg (.tmp .t64))
      let m := witness [ins,.ret]
      let u : Input := ⟨⟨1,[],fun _ => 0,fun _ => 0⟩,0,0,fun _ _ => 0,fun _ => 0⟩
      let some (_,_,after) := advance u 0 (fun _ => 0xABCDEF0180000007) (fun _ => 42) (fetch m 0)
        | throwError "integer narrowing did not execute"
      unless after (.r 1) == 0x80000007 do throwError "wrong integer narrowing for {repr ins}"
  -- Exercise byte order, sign extension, the accumulator and low-word wrap.
  unless dp4a true 0x7F80FF01 0xFE0304FB 0 == 2^32 - 647 &&
         dp4a false 0x7F80FF01 0xFE0304FB 0xffffffff == 1144 do
    throwError "wrong dp4a lane arithmetic"
  for op in [Op.dp4a_s,.dp4a_u] do
    let ins := PtxInsn.alu op .s32 (.r 1) [.reg (.r 0),.imm 0xFE0304FB,.reg (.r 1)]
    let m := witness [ins,.ret]
    let regs : Regs := fun r => if r == .r 0 then 0x7F80FF01 else 1
    let u : Input := ⟨⟨1,[],fun _ => 0,fun _ => 0⟩,0,0,fun _ _ => 0,fun _ => 0⟩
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

/-- A group of `threads` lanes that runs `code`, with the tile `sh`, a scalar
    `n` that all lanes share, and enough registers for one tensor core product. -/
private def warpWitness (threads tile : Nat) (code : List PtxInsn) : PtxModule :=
  { name := "probe", align16 := [], threads, shared := [("sh",tile)]
    params := [(.u32,"param_n")]
    regs := [(.u32,(List.range 10).map .r ++ (List.range 4).map (.v 9 ·) ++ (List.range 4).map (.v 8 ·)),
      (.pred,[.r 20,.r 21]),(.u64,[.tmp .a0,.tmp .a1])]
    code := (PtxInsn.param .u32 (.r 7) "param_n" :: .alu .mov .u32 (.r 0) [.special .tid_x] :: code).toArray }

private def warpPolicy (threads : Nat) : PtxPolicy := ⟨"probe",threads,[],[(.u32,"param_n")]⟩

open Lean in
run_cmd do
  let vs := (List.range 4).map (PtxReg.v 9 ·)
  let row := (List.range 4).map (PtxReg.v 8 ·)
  let mma32 := PtxInsn.mma .k32_s8 vs row [.r 1,.r 2] vs
  let all := [mma32,.mma .k32_u8 vs row [.r 1,.r 2] vs,.mma .k16_s8 vs [.r 1,.r 2] [.r 3] vs,
    .mma .k16_u8 vs [.r 1,.r 2] [.r 3] vs]
  -- Spelling, as in the PTX ISA. Only registers are operands.
  unless mma32.render == "    mma.sync.aligned.m16n8k32.row.col.s32.s8.s8.s32 " ++
      "{%v9_0, %v9_1, %v9_2, %v9_3}, {%v8_0, %v8_1, %v8_2, %v8_3}, {%r1, %r2}, {%v9_0, %v9_1, %v9_2, %v9_3};" &&
      (PtxInsn.ldmatrix row (.tmp .a0)).render ==
        "    ldmatrix.sync.aligned.m8n8.x4.shared.b16 {%v8_0, %v8_1, %v8_2, %v8_3}, [%_a0];" do
    throwError "wrong spelling of a warp instruction"
  for ins in PtxInsn.ldmatrix row (.tmp .a0) :: all do
    unless decodeInsn ins.render == some ins do throwError "{ins.render} does not round-trip"
    -- Every lane gets arbitrary words, and only in the destination.
    let m := warpWitness 32 512 []
    let u : Input := ⟨⟨1,[],fun _ => 0,fun _ => 0⟩,0,0,fun _ _ => 0,fun _ => 0⟩
    let ds := writes ins
    let some (e,1,after) := advance u 0 (fun _ => 4096) (fun _ => 42) (lower m 0 ins) | throwError "not executed"
    unless e.syncPC == some 0 && ds.length == 4 && ds.all (after · == 42) && after (.r 1) == 4096 do
      throwError "wrong semantics of {ins.render}"
    unless (lower {m with threads := 48} 0 ins) matches .fault do throwError "accepted a partial warp"
  let index := fun (code : List PtxInsn) => code ++ [PtxInsn.alu .mul_wide .u32 (.tmp .a1) [.reg (.r 6),.imm 4],
    .alu .mov .u64 (.tmp .a0) [.symbol "sh"],.alu .addOp .u64 (.tmp .a0) [.reg (.tmp .a0),.reg (.tmp .a1)]]
  let op2 := fun o (d a : Nat) (b : Arg) => PtxInsn.alu o (if o == .shl || o == .shr || o == .andOp then .b32 else .u32)
    (.r d) [.reg (.r a),b]
  let const := fun d n => PtxInsn.alu .mov .u32 (.r d) [.imm n]
  let single := PtxInsn.mem false .shared .v4_u32 (.tmp .a0) row
  let matrix := PtxInsn.ldmatrix row (.tmp .a0)
  let word := PtxInsn.mem false .shared .u32 (.tmp .a0) [.r 1]
  -- (index in words from tid, size of the tile in bytes, accepted)
  let rows : List (List PtxInsn × Nat × Bool) := [
    ([const 6 0],256,true),([const 6 60],256,true),([const 6 64],256,false),([const 6 1],256,false),
    ([const 6 61],256,false),([const 6 62],1024,false),
    ([op2 .shl 6 0 (.imm 2)],512,true),([op2 .shl 6 0 (.imm 2)],511,false),([op2 .shl 6 0 (.imm 2)],508,false),
    ([op2 .mul_lo 6 0 (.imm 4)],512,true),([op2 .mul_lo 6 0 (.imm 2)],1024,false),([op2 .mul_lo 6 0 (.imm 6)],1024,false),
    ([op2 .mul_lo 6 0 (.imm 4),op2 .addOp 6 6 (.imm 128)],1024,true),
    ([op2 .mul_lo 6 0 (.imm 4),op2 .addOp 6 6 (.imm 128)],1023,false),
    ([op2 .mul_lo 6 0 (.imm 4),op2 .addOp 6 6 (.imm 2)],1024,false),
    ([op2 .mul_lo 6 0 (.imm 2),op2 .addOp 6 6 (.imm 1)],1024,false),
    ([op2 .andOp 6 0 (.imm 3),op2 .shl 6 6 (.imm 2)],64,true),([op2 .andOp 6 0 (.imm 3),op2 .shl 6 6 (.imm 2)],60,false),
    ([op2 .shr 5 0 (.imm 2),op2 .andOp 4 0 (.imm 3),op2 .mul_lo 5 5 (.imm 16),op2 .shl 4 4 (.imm 2),
      op2 .addOp 6 5 (.reg (.r 4))],512,true),
    ([op2 .rem 5 0 (.imm 8),op2 .shl 6 5 (.imm 2)],128,true),
    ([op2 .andOp 6 0 (.imm 124)],512,true),([op2 .andOp 6 0 (.imm 125)],512,false),
    ([op2 .shl 6 7 (.imm 2)],2^20,false)]
  for (code,size,want) in rows do
    for ins in [single,matrix] do
      let m := warpWitness 32 size (index code ++ [ins,.ret])
      unless (certifyText (renderPtx m) (warpPolicy 32)).isSome == want do
        throwError "PTX warp audit: row of {repr code} in {size} bytes should be {want}"
  -- A word needs the same bound, yet no alignment beyond its own.
  for (code,size,want) in [([op2 .mul_lo 6 0 (.imm 2),op2 .addOp 6 6 (.imm 1)],256,true),
      ([op2 .mul_lo 6 0 (.imm 2),op2 .addOp 6 6 (.imm 1)],252,false)] do
    unless (certifyText (renderPtx (warpWitness 32 size (index code ++ [word,.ret]))) (warpPolicy 32)).isSome == want do
      throwError "PTX warp audit: word of {repr code} in {size} bytes should be {want}"
  -- Counts up in %r5 from `first`, below `limit`, by `step`.
  let loop := fun (k : Nat) (first : PtxInsn) (limit : Arg) (step : Nat) (body : List PtxInsn) =>
    let l := fun (s : String) => s!"$L_{s}{k}"
    let i := if k == 0 then 5 else 4
    [first,PtxInsn.label (l "head"),.setp .lt .u32 (.r 20) (.reg (.r i)) limit,
      .bra (some (.negative (.r 20))) (l "exit")] ++ body ++
    [op2 .addOp (8+k) i (.imm step),.alu .mov .u32 (.r i) [.reg (.r (8+k))],.bra none (l "head"),.label (l "exit")]
  let when_ := fun (test : PtxInsn) (body : List PtxInsn) (l : String) =>
    [test,PtxInsn.bra (some (.negative (.r 21))) l] ++ body ++ [.label l]
  let below := fun (r n : Nat) => PtxInsn.setp .lt .u32 (.r 21) (.reg (.r r)) (.imm n)
  -- A warp rendezvous is not a CTA memory fence. Both ordinary vector
  -- loads and matrix rows overlap another lane's word without bar.sync.
  let store := PtxInsn.mem true .shared .u32 (.tmp .a0) [.r 0]
  let own := index [.alu .mov .u32 (.r 6) [.reg (.r 0)]] ++ [store]
  let zero := index [const 6 0]
  for load in [word,single,matrix] do
    for (fence,want) in [([],false),([mma32],false),([PtxInsn.barrier],true)] do
      let m := warpWitness 32 128 (own ++ fence ++ zero ++ [load,.ret])
      unless (analyze m (warpPolicy 32)).isSome && certify m (warpPolicy 32) == want do
        throwError "PTX shared conflict: {repr load} with {repr fence}"
  -- A scalar may turn off a colliding scratch write. The launch-specific
  -- gate must distinguish that case from the racy value of the same scalar.
  let conditional := when_ (below 7 1) (zero ++ [store]) "$L_skip"
  let dynamic := warpWitness 32 128 (own ++ conditional ++ [.ret])
  for (n,want) in [(0,false),(1,true)] do
    let launch : Launch := ⟨3,[],fun _ => 0,fun _ => n⟩
    unless certify dynamic (warpPolicy 32) && certifyLaunch dynamic (warpPolicy 32) launch == want do
      throwError "PTX shared launch condition failed at {n}"
  logInfo "Passed 9 shared word/vector/matrix epoch checks and 2 scalar-dependent launches"
  let n := Arg.reg (.r 7)
  let fill := const 1 7
  let inner := loop 1 (const 4 0) (.imm 3) 1
  let flows : List (String × Nat × List PtxInsn × Bool) := [
    ("straight line",32,[mma32],true),("two warps",64,[mma32,matrix].take 1,true),
    ("partial warp",16,[mma32],false),("one and a half warps",48,[mma32],false),
    ("half a warp",32,when_ (below 0 16) [mma32] "$L_a",false),
    ("one of two warps",64,when_ (below 0 32) [mma32] "$L_a",false),
    ("uniform branch",32,when_ (below 7 16) [mma32] "$L_a",true),
    ("return of one lane",32,when_ (below 0 1) [.ret] "$L_a" ++ [mma32],false),
    ("return of all lanes",32,when_ (below 7 1) [.ret] "$L_a" ++ [mma32],true),
    ("return of one lane afterwards",32,mma32 :: when_ (below 0 1) [.ret] "$L_a",true),
    ("operands from a divergent branch",32,when_ (below 0 16) [fill] "$L_a" ++ [mma32],true),
    ("fixed loop",32,loop 0 (const 5 0) (.imm 8) 1 [mma32],true),
    ("scalar loop",32,loop 0 (const 5 0) n 1 [mma32],true),
    ("scalar loop that may wrap",32,loop 0 (const 5 0) n 8 [mma32],false),
    ("bounded scalar loop",32,when_ (below 7 4096) (loop 0 (const 5 0) n 1 [mma32]) "$L_a",true),
    ("barrier in a loop",32,loop 0 (const 5 0) (.imm 8) 1 [.barrier,mma32],true),
    ("loop from tid",32,loop 0 (op2 .addOp 5 0 (.imm 0)) (.imm 64) 1 [mma32],false),
    ("loop to tid",32,loop 0 (const 5 0) (.reg (.r 0)) 1 [mma32],false),
    ("loop without progress",32,loop 0 (const 5 0) (.imm 8) 0 [mma32],false),
    ("operands from a divergent branch in a loop",32,
      loop 0 (const 5 0) (.imm 8) 1 (when_ (below 0 16) [fill] "$L_a" ++ [mma32]),true),
    ("divergent branch in a loop",32,loop 0 (const 5 0) (.imm 8) 1 (when_ (below 0 16) [mma32] "$L_a"),false),
    ("return of one lane in a loop",32,loop 0 (const 5 0) (.imm 8) 1 (when_ (below 0 1) [.ret] "$L_a" ++ [mma32]),false),
    ("exit of one lane from a loop",32,
      loop 0 (const 5 0) (.imm 8) 1 (when_ (below 0 1) [.bra none "$L_exit0"] "$L_a" ++ [mma32]),false),
    ("exit of all lanes from a loop",32,
      loop 0 (const 5 0) (.imm 8) 1 (when_ (below 7 1) [.bra none "$L_exit0"] "$L_a" ++ [mma32]),true),
    ("first round only",32,loop 0 (const 5 0) (.imm 8) 1 (when_ (below 5 1) [mma32] "$L_a"),true),
    ("nested loops",32,loop 0 (const 5 0) (.imm 8) 1 (inner [mma32] ++ [.barrier]),true),
    ("triangular loops",32,loop 0 (const 5 0) (.imm 8) 1 (loop 1 (op2 .addOp 4 5 (.imm 0)) (.imm 8) 1 [mma32]),true),
    ("nested in a divergent loop",32,loop 0 (op2 .addOp 5 0 (.imm 0)) (.imm 64) 1 (inner [mma32]),false),
    ("divergent inner loop",32,loop 0 (const 5 0) (.imm 8) 1 (loop 1 (op2 .addOp 4 0 (.imm 0)) (.imm 64) 1 [fill] ++ [mma32]),true),
    ("loop after a divergent branch",32,when_ (below 0 16) [fill,fill] "$L_a" ++ loop 0 (const 5 0) (.imm 8) 1 [mma32],true),
    ("lanes in different loops",32,when_ (below 0 16) (loop 0 (const 5 0) (.imm 8) 1 [mma32]) "$L_a" ++
      loop 1 (const 4 0) (.imm 8) 1 [mma32],false),
    ("aligned rows by round",32,loop 0 (const 5 0) (.imm 8) 1 (index [op2 .shl 6 5 (.imm 7),
      op2 .shl 4 0 (.imm 2),op2 .addOp 6 6 (.reg (.r 4))] ++ [matrix,mma32]),true),
    ("rows by round past the tile",32,loop 0 (const 5 0) (.imm 9) 1 (index [op2 .shl 6 5 (.imm 7),
      op2 .shl 4 0 (.imm 2),op2 .addOp 6 6 (.reg (.r 4))] ++ [matrix,mma32]),false),
    ("step of four words",32,loop 0 (const 5 0) (.imm 1024) 4 (index [op2 .addOp 6 5 (.imm 0)] ++ [matrix]),true),
    ("step of two words",32,loop 0 (const 5 0) (.imm 1021) 2 (index [op2 .addOp 6 5 (.imm 0)] ++ [matrix]),false),
    ("rows behind a divergent guard",32,index [const 6 0] ++ when_ (below 0 16) [matrix] "$L_a",false),
    ("single rows behind a divergent guard",32,index [const 6 0] ++ when_ (below 0 16) [single] "$L_a",true)]
  for (what,threads,code,want) in flows do
    let m := warpWitness threads 4096 (code ++ [.ret])
    unless decodePtx (renderPtx m) == some m do throwError "PTX warp audit: {what} does not decode"
    unless (certifyText (renderPtx m) (warpPolicy threads)).isSome == want do
      throwError "PTX warp audit: {what} should be {if want then "accepted" else "rejected"}"
  -- Operand counts, register classes, qualifiers and address types.
  let base := warpWitness 32 512
  for ins in [PtxInsn.mma .k32_s8 vs row [.r 1] vs,.mma .k16_s8 vs row [.r 1] vs,.mma .k32_s8 (vs.take 3) row [.r 1,.r 2] vs,
      .mma .k32_s8 vs row [.r 1,.tmp .a0] vs,.mma .k32_s8 vs row [.r 1,.r 20] vs,.mma .k32_s8 vs row [.r 1,.r 19] vs,
      .ldmatrix (row.take 2) (.tmp .a0),.ldmatrix row (.r 1)] do
    if certify (base (index [const 6 0] ++ [ins,.ret])) (warpPolicy 32) then throwError "accepted {ins.render}"
  for line in ["    mma.sync.aligned.m16n8k32.row.col.s32.s8.u8.s32 {%r1}, {%r1}, {%r1}, {%r1};",
      "    mma.sync.aligned.m16n8k32.row.col.satfinite.s32.s8.s8.s32 {%r1}, {%r1}, {%r1}, {%r1};",
      "    mma.sync.aligned.m16n8k32.row.col.s32.s8.s8.s32 {%r1}, {%r1}, {%r1};",
      "    mma.sync.aligned.m16n8k32.row.col.s32.s8.s8.s32 {%r1}, {%r1}, {1}, {%r1};",
      "    ldmatrix.sync.aligned.m8n8.x4.b16 {%r1, %r1, %r1, %r1}, [%_a0];",
      "    ldmatrix.sync.aligned.m8n8.x4.trans.shared.b16 {%r1, %r1, %r1, %r1}, [%_a0];"] do
    unless (decodeInsn line).isNone do throwError "accepted invalid PTX {line}"
  logInfo m!"Passed {2 * rows.length} shared row and {flows.length} warp control flow checks"

/-- One guarded access to a read-only `src` and a writable `dst`, addressed
    exactly as emitted. The element strides come from the policy. -/
private def memoryWitness (guarded : Bool) (body : List PtxInsn) (perGroup := false) : PtxModule :=
  let name := fun s => "param_" ++ s
  let entry : List PtxInsn := [
    .param .u64 (.ptr 0) (name "src_ptr"),.param .u64 (.len 0) (name "src_len"),
    .param .u64 (.ptr 1) (name "dst_ptr"),.param .u64 (.len 1) (name "dst_len"),
    .alu .mul_lo .u32 (.r 0) [.special .ctaid_x,.imm 128],
    .alu .addOp .u32 (.r 0) [.reg (.r 0),if perGroup then .imm 0 else .special .tid_x],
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

/-- Both paths reach the join. Only a uniform test and immutable
    uniform-address load may choose whether the CTA reaches the barrier. -/
private def guardedSync (perGroup direct : Bool) : PtxModule :=
  memoryWitness false ([
    .alu .mov .u32 (.r 1) [.imm 0],
    .bra (some (.negative (.r 2))) "$L_join"] ++
    addressed 0 (.r 0) 4 0 ++ [
    .mem false .global .u32 (.tmp .a0) [.r 1],
    .label "$L_join",
    .setp .eq .u32 (.r 2) (if direct then .special .tid_x else .reg (.r 1)) (.imm 0),
    .bra (some (.positive (.r 2))) "$L_end",.barrier]) perGroup

private def writableInput : PtxPolicy :=
  {strided 4 with buffers := (strided 4).buffers.map fun b => {b with writable := true}}

#guard (Term.scalar (roKey "src" 0)).loaded
#guard !(Term.scalar (roKey "src" 0)).closed
#guard !(Term.ro "src" (.bin .add64 (.base "src") .cta)).const
-- A uniform immutable read is insufficient if the failure is unrelated
-- to synchronization. Here the following load lacks a bounds guard.
private def badAfterRead := memoryWitness true (addressed 0 (.r 0) 4 0 ++
  [.mem false .global .u32 (.tmp .a0) [.r 1],
   .mem false .global .u32 (.ptr 1) [.r 4]]) true

#guard (traversal badAfterRead (strided 4) false matches .error .ordinary)
#guard !needsCoherence badAfterRead (strided 4)
#guard !needsCoherence (guardedSync false false) (strided 4)
#guard !needsCoherence (guardedSync true false) writableInput
#guard needsCoherence (guardedSync true false) (strided 4)
#guard certify (guardedSync true false) (strided 4)
#guard [guardedSync true false,guardedSync false false,guardedSync true true].all fun m =>
  structureOK m (strided 4) && structureOK m writableInput

private theorem reject_of_no_report {m p} (h : (chosen m p).toOption.isNone = true) :
    certify m p = false := by
  unfold certify explore
  rw [Option.isNone_iff_eq_none.mp h]
  cases structureOK m p <;> rfl

set_option maxRecDepth 8000 in
theorem reject_mutable_sync : certify (guardedSync true false) writableInput = false := by
  apply reject_of_no_report
  decide +kernel

set_option maxRecDepth 8000 in
theorem reject_lane_load_sync : certify (guardedSync false false) (strided 4) = false := by
  apply reject_of_no_report
  decide +kernel

set_option maxRecDepth 8000 in
theorem reject_lane_sync : certify (guardedSync true true) (strided 4) = false := by
  apply reject_of_no_report
  decide +kernel

private def race00Policy : PtxPolicy :=
  ⟨"race",64,[⟨"bins",true,"bins",2^31,4⟩,⟨"x",false,"x",2^31,4⟩],[]⟩

/-- Both bounds checks from 00_race succeed when x contains all zeros,
    yet every active lane would store to bins[0]. -/
private def race00 : PtxModule :=
  let init : List PtxInsn := [
    .param .u64 (.ptr 0) "param_bins_ptr", .param .u64 (.len 0) "param_bins_len",
    .param .u64 (.ptr 1) "param_x_ptr", .param .u64 (.len 1) "param_x_len",
    .alu .mul_lo .u32 (.r 0) [.special .ctaid_x,.imm 64],
    .alu .addOp .u32 (.r 0) [.reg (.r 0),.special .tid_x]]
  let test := fun i d => [PtxInsn.cvt .plain .u64 .u32 (.tmp .t64) (.reg d),
    .setp .lt .u64 (.r 2) (.reg (.tmp .t64)) (.reg (.len i)),
    .bra (some (.negative (.r 2))) "$L_end"]
  { name := "race", align16 := [], threads := 64, shared := []
    params := [(.u64,"param_bins_ptr"),(.u64,"param_bins_len"),(.u64,"param_x_ptr"),(.u64,"param_x_len")]
    regs := [(.u32,[.r 0,.r 1]),(.pred,[.r 2]),
      (.u64,[.ptr 0,.len 0,.ptr 1,.len 1,.tmp .a0,.tmp .a1,.tmp .t64])]
    code := (init ++ test 1 (.r 0) ++ addressed 1 (.r 0) 4 0 ++
      [PtxInsn.mem false .global .u32 (.tmp .a0) [.r 1],.alu .andOp .b32 (.r 1) [.reg (.r 1),.imm 63]] ++
      test 0 (.r 1) ++ addressed 0 (.r 1) 4 0 ++
      [PtxInsn.mem true .global .u32 (.tmp .a0) [.r 0],.label "$L_end",.ret]).toArray }

#guard (analyze race00 race00Policy).isSome && (scatterIssue race00 race00Policy (tracked race00 race00Policy)).isSome

set_option maxRecDepth 8000 in
theorem reject_00_race : certify race00 race00Policy = false := by
  unfold certify explore
  cases structureOK race00 race00Policy
  · rfl
  · decide +kernel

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
  expect "uniform barrier" (memoryWitness true [.barrier] true) (strided 16) true
  expect "divergent barrier" (memoryWitness true [.barrier]) (strided 16) false
  expect "zero stride" (memoryWitness true [.barrier] true) (strided 0) false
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
    -- A bound on the old word cannot separate ordinary stores by different lanes.
    let store := addressed 1 w32 4 0 ++ [.mem true .global .u32 (.tmp .a0) [.r 0]]
    let guard_ := [PtxInsn.cvt .plain .u64 .u32 (.tmp .t64) (.reg w32),
      .setp .lt .u64 (.r 2) (.reg (.tmp .t64)) (.reg (.len 1)),.bra (some (.negative (.r 2))) "$L_end"]
    expect s!"{op.text} result as index" (memoryWitness true (at_ 1 4 0 ++ guard_ ++ store)) (strided 4) false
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
    let u : Input := ⟨⟨1,[],fun _ => 0,fun _ => 0⟩,0,0,fun _ _ => 0,fun _ => 0⟩
    let regs : Regs := fun r => if r == .r 0 then x else if r == .r 4 then y else 4096
    let some (e,1,after) := advance u 0 regs (fun _ => word) (lower (witness []) 0 insn)
      | throwError "{op.text} did not execute"
    let s : PtxMachine 1 := ⟨fun _ => [],storeWord (fun _ => 0xAA) 4096 word,fun _ => 0⟩
    let t := s.commit e fun _ => 0
    unless after w32 == word && after (.r 0) == x && loadWord t.globalMem 4096 == want &&
        t.globalMem 4095 == 0xAA && t.globalMem 4100 == 0xAA do
      throwError "wrong {op.text} semantics"
  logInfo m!"Passed {2 * fields.length + 4} PTX field and {ops.length} atomic operation checks"

/-- Bounds-checked stores into `out`, each at the index left in `%r1` by its
    code. Every store is skipped unless its condition `%r3` holds. -/
private def raceWitness (threads : Nat) (writes : List (List PtxInsn × PtxInsn × List PtxInsn))
    (tail : List PtxInsn := []) : PtxModule :=
  let scalar := fun n r => PtxInsn.param .u32 r ("param_" ++ n)
  let entry : List PtxInsn := [.param .u64 (.ptr 0) "param_out_ptr",.param .u64 (.len 0) "param_out_len",
    scalar "a" (.r 5),scalar "b" (.r 6),
    .alu .mov .u32 (.r 7) [.special .ctaid_x],.alu .mov .u32 (.r 8) [.special .tid_x],
    .alu .mul_lo .u32 (.r 0) [.reg (.r 7),.imm threads],.alu .addOp .u32 (.r 0) [.reg (.r 0),.reg (.r 8)]]
  let body := writes.zipIdx.flatMap fun ((index,cond,store),i) =>
    let next := s!"$L_next{i}"
    index ++ [cond,.bra (some (.negative (.r 3))) next,
      .cvt .plain .u64 .u32 (.tmp .t64) (.reg (.r 1)),.setp .lt .u64 (.r 2) (.reg (.tmp .t64)) (.reg (.len 0)),
      .bra (some (.negative (.r 2))) next] ++ store ++ [.label next]
  { name := "probe", align16 := [], threads, shared := []
    params := [(.u64,"param_out_ptr"),(.u64,"param_out_len"),(.u32,"param_a"),(.u32,"param_b")]
    regs := [(.u32,[.r 0,.r 1,.r 4,.r 5,.r 6,.r 7,.r 8,.r 9,.r 10]),(.pred,[.r 2,.r 3]),
      (.u64,[.ptr 0,.len 0,.tmp .a0,.tmp .a1,.tmp .t64])]
    code := (entry ++ body ++ tail ++ [PtxInsn.ret]).toArray }

private def racePolicy (threads stride : Nat) : PtxPolicy :=
  ⟨"probe",threads,[⟨"out",true,"out",2^31,stride⟩],[(.u32,"param_a"),(.u32,"param_b")]⟩

open Lean in
run_cmd do
  let p := racePolicy 128 4
  let m := witness []
  let check := fun sites => staticOn m p (2^31) sites
  let rows := Term.low (.scalar "param_a")
  let divisor := Term.low (.bin .shr rows (.num 6))
  let r : Grid.Tile := ⟨divisor,.low (.bin .shr rows (.num 2))⟩
  let nz := Term.bin .ne divisor (.num 0)
  let small := Term.bin .le rows (.num 65536)
  let tiles := Term.bin .lt (Packed.major divisor) (.num 1024)
  let store := fun (tile : Grid.Tile) path => Site.mk 0 (.global "out") .write tile.offset 16 path
  let good := store r [nz,small,tiles]
  let short := store {r with pitch := .low (.bin .shr rows (.num 3))} [nz,small,tiles]
  -- Inlining a lease drops a move. It must not change the verdict.
  let inline := {good with offset := Grid.plain good.offset}
  unless inline.offset != good.offset && check [good] && check [inline] &&
      !check [{inline with path := [nz,small]}] && !check [short] && !check [store r [small,tiles]] &&
      !check [store r [nz,small]] && !check [store r [nz,tiles]] &&
      !check [{good with width := 17}] do
    throwError "PTX quotient/remainder tile bounds"
  -- With no product bound, even a single CTA races. Both vector stores
  -- pass the token and output checks after the u32 address wraps to zero.
  let a : Launch := ⟨1,[⟨"out",4096,4,4,true⟩],fun _ => 0,fun n => if n == "param_a" then 2^30 else 5⟩
  let atWord := match r.offset with | .bin .wide i _ => i | _ => .top
  let raw := store r [nz,.bin .lt r.token (.low (.scalar "param_b")),.bin .lt atWord (.num 4294950000),
    .bin .le (.bin .add64 atWord (.num 4)) (.len "out")]
  unless launchOK p a && !check [raw] && !raceOn m p a [raw] && [0,64].all (fun tid =>
      let u : Input := {launch := a, cta := 0, tid}
      raw.offset.val u == 0 && raw.path.all fun f => f.val u != 0) do
    throwError "PTX accepted a wrapped vector store"
  let lane := Term.low .tid
  let xor := fun x c => Term.bin .xor32 x (.num c)
  let write := fun i w => Site.mk 0 (.shared "ws" 0) .write (.bin .wide (.low i) (.num 4)) w []
  let row := Term.bin .shr lane (.num 1)
  let half := Term.bin .band lane (.num 1)
  let sw := Term.bin .band (.bin .shr row (.num 2)) (.num 1)
  let base := Term.bin .add32 (.bin .shl half (.num 7)) (.bin .shl row (.num 1))
  let bank := fun b => Term.bin .shl (.bin .band (.bin .add32 base b) (.num 255)) (.num 2)
  let stores := fun c => [write (bank sw) 4,write (.bin .add32 (bank sw) (.num 1)) 4,
    write (bank (xor sw c)) 4]
  unless check (stores 1) && !check (stores 2) && check [write (xor lane 1) 4] &&
      !check [write (xor lane 1) 4,write lane 4] && !check [write (xor lane 1) 8] &&
      !check [write (xor (.bin .band lane (.num 63)) 1) 4] do
    throwError "PTX XOR swizzle changed lane ownership"

open Lean in
run_cmd do
  -- The store loop of attn_fin. Keep the loop snapshot, its stride fact
  -- and the low-word casts from the PTX moves in the static check.
  let p := racePolicy 128 4
  let store := addressed 0 (.r 1) 4 0 ++ [PtxInsn.mem true .global .u32 (.tmp .a0) [.r 8]]
  let index := fun mask limit => [
    PtxInsn.alu .shl .b32 (.r 7) [.reg (.r 7),.imm 3],
    .alu .shr .b32 (.r 1) [.reg (.r 8),.imm 4],
    .alu .addOp .u32 (.r 7) [.reg (.r 7),.reg (.r 1)],
    .alu .shl .b32 (.r 7) [.reg (.r 7),.imm 6],
    .alu .andOp .b32 (.r 8) [.reg (.r 8),.imm mask],
    .alu .mov .u32 (.r 4) [.imm 0],.label "$L_head",
    .setp .lt .u32 (.r 3) (.reg (.r 4)) (.imm limit),.bra (some (.negative (.r 3))) "$L_exit",
    .alu .shl .b32 (.r 0) [.reg (.r 8),.imm 2],
    .alu .addOp .u32 (.r 1) [.reg (.r 7),.reg (.r 0)],
    .alu .addOp .u32 (.r 1) [.reg (.r 1),.reg (.r 4)]]
  let step := [PtxInsn.alu .addOp .u32 (.r 9) [.reg (.r 4),.imm 1],
    .alu .mov .u32 (.r 4) [.reg (.r 9)],.bra none "$L_head",.label "$L_exit"]
  let always := PtxInsn.setp .eq .u32 (.r 3) (.imm 0) (.imm 0)
  for (mask,limit,want) in [(15,4,true),(7,4,false),(15,8,false)] do
    let m := raceWitness 128 [(index mask limit,always,store)] step
    let sites := tracked m p
    unless (analyze m p).isSome && !sites.isEmpty && staticOn m p 3 sites == want do
      throwError "PTX split-lane static check failed for mask {mask}, loop bound {limit}"
    -- Each group covers 512 words. One extra group wraps onto group zero.
    if want && (!staticOn m p (2^23) sites || staticOn m p (2^23+1) sites) then
      throwError "PTX split-lane wrap boundary"
  -- Select either layout with param_b. Require a positive head count so
  -- the all-zero tuple cannot witness the second layout.
  let heads := (PtxType.u32,"param_heads")
  let p := {p with scalars := p.scalars ++ [heads]}
  let select := [
    PtxInsn.alu .shl .b32 (.r 0) [.reg (.r 4),.imm 4],
    .alu .addOp .u32 (.r 0) [.reg (.r 7),.reg (.r 0)],
    .alu .addOp .u32 (.r 0) [.reg (.r 0),.reg (.r 8)],
    .setp .gt .u32 (.r 3) (.reg (.r 6)) (.imm 0),
    .alu .selp .u32 (.r 1) [.reg (.r 1),.reg (.r 0),.reg (.r 3)],
    .alu .mov .u32 (.r 1) [.reg (.r 1)],.param .u32 (.r 10) heads.2]
  let short := [PtxInsn.alu .subOp .u32 (.r 0) [.imm 0,.reg (.r 5)]]
  let wide := [PtxInsn.cvt .plain .u64 .u32 (.tmp .a0) (.reg (.r 5)),
    .alu .subOp .u64 (.tmp .a0) [.imm 0,.reg (.tmp .a0)],
    .cvt .plain .u64 .u32 (.tmp .a1) (.reg (.r 10))]
  for (offset,guard_) in [(short,PtxInsn.setp .lt .u32 (.r 3) (.reg (.r 0)) (.reg (.r 10))),
      (wide,.setp .lt .u64 (.r 3) (.reg (.tmp .a0)) (.reg (.tmp .a1)))] do
    let m := raceWitness 128 [(index 15 4 ++ select ++ offset,guard_,store)] step
    let m := {m with params := m.params ++ [heads]}
    let sites := tracked m p
    for few in [true,false] do
      let some a := (candidates m p sites).find? fun a =>
          a.scalar "param_a" == 0 && (a.scalar "param_b" > 0) == few && a.scalar heads.2 > 0
        | throwError "missing PTX offset candidate for layout {few}"
      unless sites.any (Site.feasible m a) && linear ⟨atLaunch a,a.blocks,128⟩ p sites && certifyLaunch m p a do
        throwError "PTX split-lane layout {few} did not certify"
  logInfo "Passed PTX split-lane static, wraparound and selected-layout checks"

open Lean in
run_cmd do
  let always := PtxInsn.setp .eq .u32 (.r 3) (.imm 0) (.imm 0)
  let when_ := fun r (n : Nat) => PtxInsn.setp .eq .u32 (.r 3) (.reg (.r r)) (.imm n)
  let gid := PtxReg.r 0; let a := PtxReg.r 5; let cta := PtxReg.r 7; let tid := PtxReg.r 8
  let set := fun r => [PtxInsn.alu .mov .u32 (.r 1) [.reg r]]
  let const := fun (n : Nat) => [PtxInsn.alu .mov .u32 (.r 1) [.imm n]]
  let op := fun o r (n : Nat) => [PtxInsn.alu o .u32 (.r 1) [.reg r,.imm n]]
  let shl2 := [PtxInsn.alu .shl .b32 (.r 1) [.reg gid,.imm 2]]
  let sum := fun r t => [PtxInsn.alu .addOp .u32 (.r 1) [.reg r,.reg t]]
  let times := fun r t => [PtxInsn.alu .mul_lo .u32 (.r 1) [.reg r,.reg t]]
  let plus := fun (n : Nat) => [PtxInsn.alu .addOp .u32 (.r 1) [.reg (.r 1),.imm n]]
  let plusr := fun r => [PtxInsn.alu .addOp .u32 (.r 1) [.reg (.r 1),.reg r]]
  let word := fun stride offset => addressed 0 (.r 1) stride offset ++ [PtxInsn.mem true .global .u32 (.tmp .a0) [gid]]
  let bump := addressed 0 (.r 1) 4 0 ++ [PtxInsn.atom .add (.r 4) (.tmp .a0) [.imm 1]]
  let w4 := word 4 0
  let masked := fun n => [PtxInsn.alu .andOp .b32 (.r 4) [.reg tid,.imm n]] ++ plusr (.r 4)
  let splitGroup := [PtxInsn.alu .shr .b32 (.r 1) [.reg cta,.imm 4],
    .alu .shl .b32 (.r 1) [.reg (.r 1),.imm 10],.alu .andOp .b32 (.r 4) [.reg cta,.imm 15],
    .alu .shl .b32 (.r 4) [.reg (.r 4),.imm 6]] ++ plusr (.r 4) ++ plusr tid
  -- (name, threads, stride, stores, accepted, groups for which every launch is race-free)
  let cases : List (String × Nat × Nat × List (List PtxInsn × PtxInsn × List PtxInsn) × Bool × Nat) := [
    ("out[gid]",64,4,[(set gid,always,w4)],true,2^20),
    ("out[(cta >> 4)*1024+(cta & 15)*64+tid]",64,4,[(splitGroup,always,w4)],true,2^20),
    ("out[gid*4+(tid&1)+(tid&2)]",64,4,[(op .mul_lo gid 4 ++ masked 1 ++ masked 2,always,w4)],true,2^20),
    ("out[gid*4+c]",64,4,[0,1,2,3].map fun c => (shl2 ++ plus c,always,w4),true,2^20),
    ("out[(ctaid*256+tid)*4+c]",256,4,[0,1,2,3].map fun c => (op .mul_lo gid 4 ++ plus c,always,w4),true,2^20),
    ("out[a+gid]",64,4,[(sum a gid,always,w4)],true,2^20),
    ("out[ctaid*a+tid]",64,4,[(times cta a ++ plusr tid,always,w4)],true,0),
    ("out[ctaid*a+tid*2+c]",64,4,[0,1].map fun c => (times cta a ++ plusr tid ++ plusr tid ++ plus c,always,w4),true,0),
    ("four fields of out[gid]",64,16,[0,4,8,12].map fun f => (set gid,always,word 16 f),true,2^20),
    ("tid == 0: out[ctaid]",64,4,[(set cta,when_ 8 0,w4)],true,2^20),
    ("tid == 0: out[ctaid*8+row]",64,4,[0,7].map fun c => (op .mul_lo cta 8 ++ plus c,when_ 8 0,w4),true,2^20),
    ("tid == 0: out[ctaid*a+row]",64,4,[0,1].map fun c => (times cta a ++ plus c,when_ 8 0,w4),true,0),
    ("gid == 0: out[0]",64,4,[(const 0,when_ 0 0,w4)],true,2^20),
    ("modes that exclude each other",64,4,[(times cta a ++ plusr tid,when_ 6 77,w4),(op .addOp gid 1,when_ 6 78,w4)],true,0),
    ("two planes of one group",64,4,[(set gid,when_ 7 0,w4),(op .addOp gid 64,when_ 7 0,w4)],true,0),
    ("two planes that fit together or not at all",64,4,[
      (op .addOp gid 64 ++ [.cvt .plain .u64 .u32 (.tmp .t64) (.reg (.r 1))] ++ set gid,
        .setp .lt .u64 (.r 3) (.reg (.tmp .t64)) (.reg (.len 0)),w4),
      (op .addOp gid 64,always,w4)],true,0),
    ("atomic_add(out, 0, 1)",64,4,[(const 0,always,bump)],true,2^20),
    ("out[0] = gid",64,4,[(const 0,always,w4)],false,0),
    ("out[7] = gid",64,4,[(const 7,always,w4)],false,0),
    ("out[ctaid]",64,4,[(set cta,always,w4)],false,0),
    ("out[tid] over several groups",64,4,[(set tid,when_ 7 0,w4),(set tid,when_ 7 1,w4)],false,0),
    ("out[gid & 3]",64,4,[([PtxInsn.alu .andOp .b32 (.r 1) [.reg gid,.imm 3]],always,w4)],false,0),
    ("out[gid >> 1]",64,4,[(op .shr gid 1,always,w4)],false,0),
    ("out[ctaid*32+tid]",64,4,[(op .mul_lo cta 32 ++ plusr tid,always,w4)],false,0),
    ("out[ctaid+tid]",64,4,[(sum cta tid,always,w4)],false,0),
    ("out[gid] and out[gid+1]",64,4,[(set gid,always,w4),(op .addOp gid 1,always,w4)],false,0),
    ("out[gid] and out[gid+64]",64,4,[(set gid,always,w4),(op .addOp gid 64,always,w4)],false,0),
    ("out[gid*4+c] with c = 4",64,4,[0,4].map fun c => (shl2 ++ plus c,always,w4),false,0),
    ("tid == 0: out[0]",64,4,[(const 0,when_ 8 0,w4)],false,0),
    ("ctaid == 0: out[0]",64,4,[(const 0,when_ 7 0,w4)],false,0),
    ("tid == 0: out[ctaid*8+row] with row = 8",64,4,[0,8].map fun c => (op .mul_lo cta 8 ++ plus c,when_ 8 0,w4),false,0),
    ("a race in one mode",64,4,[(set gid,when_ 6 77,w4),(const 0,when_ 6 78,w4)],false,0)]
  for (what,threads,stride,writes,want,grid) in cases do
    let m := raceWitness threads writes
    let p := racePolicy threads stride
    -- Safety holds in every case, so only the race check can reject.
    unless (analyze m p).isSome do throwError "PTX race audit: {what} is not even memory safe"
    unless certifyText (renderPtx m) p == (if want then some m else none) do
      throwError "PTX race audit: {what} should be {if want then "accepted" else "rejected"}"
    unless raceStatic m p grid || grid == 0 do throwError "PTX race audit: {what} is disjoint up to {grid} groups"
    if grid == 0 && raceStatic m p 3 then throwError "PTX race audit: {what} is not disjoint for all scalars"
    let policy := racePolicy threads stride
    if want then continue
    let at3 := fun s => candidate policy [] [] 3 (2^28) s s
    if [0,1,64,77,78].all fun s => raceOK m policy (at3 s) then
      throwError "PTX race audit: {what} has no race"
  -- One launch at a time: the stride scalar decides.
  let m := raceWitness 64 [(times cta a ++ plusr tid,always,w4)]
  let p := racePolicy 64 4
  let at_ := fun blocks a => candidate p [] [("param_a",a)] blocks (2^28) 0 0
  for (blocks,a,want) in [(3,64,true),(3,63,false),(1,0,true),(2,0,false),(1000,64,true),(2,2^32-64,true)] do
    unless launchOK p (at_ blocks a) && raceOK m p (at_ blocks a) == want do
      throwError "PTX race audit: stride {a} over {blocks} groups should be {want}"
  -- PTL1 checks the supplied grid, addresses and scalar bits. The very same
  -- certified object races at stride 63 but not 64, or with one CTA.
  let bytes := fun (n size : Nat) => Id.run do
    let mut out := ByteArray.empty
    for i in [:size] do out := out.push (n >>> (8*i)).toUInt8
    return out
  let u32 := fun n => bytes n 4
  let u64 := fun n => bytes n 8
  let str := fun (s : String) => u32 s.utf8ByteSize ++ s.toUTF8
  let policy := "PTP1".toUTF8 ++ str "probe" ++ u32 64 ++ u32 1 ++ str "out" ++
    bytes 1 1 ++ str "out" ++ u64 (2^31) ++ u32 2 ++ str "u32:param_a" ++ str "u32:param_b"
  let ptl := fun grid base count stride => "PTL1".toUTF8 ++ u32 grid ++ u32 1 ++ u64 base ++
    u64 count ++ u32 2 ++ u64 stride ++ u64 17
  let text := (renderPtx m).toUTF8
  let good := ptl 3 4096 192 64
  for (wire,want) in [(good,0),(ptl 3 4096 192 63,1),(ptl 1 4096 192 0,0),(ptl 2 4096 192 0,1),
      (ptl 3 4096 63 63,0),(ptl 0 4096 192 64,1),(ptl (2^31) 4096 192 64,1),
      (ptl 3 4097 192 64,1),(ptl 3 4096 (2^31+1) 64,1),(ptl 3 4096 192 (2^32),2),
      (good.set! 3 50,2),(good.push 0,2),(good.set! 8 0,2),(good.set! 28 1,2)] do
    unless checkPtxLaunch policy text wire == want do throwError "PTL1 verdict should be {want}"
  for i in [:good.size] do
    unless (decodePtxLaunch p (good.extract 0 i)).isNone do throwError "accepted PTL1 prefix"
  unless checkPtxLaunch policy (text.push 0) good == 2 &&
      checkPtxLaunch (policy.push 0) text good == 2 do throwError "accepted noncanonical PTX or policy"
  let indirect := addressed 0 (.r 1) 4 0 ++ [
    PtxInsn.mem false .global .u32 (.tmp .a0) [.r 1],
    .cvt .plain .u64 .u32 (.tmp .t64) (.reg (.r 1)),
    .setp .lt .u64 (.r 2) (.reg (.tmp .t64)) (.reg (.len 0)),
    .bra (some (.negative (.r 2))) "$L_next0"] ++ w4
  for body in [bump,indirect] do
    let other := raceWitness 64 [(set gid,always,body)]
    unless certify other p == (body == bump) && checkPtxLaunch policy (renderPtx other).toUTF8 good == 1 do
      throwError "PTL1 must not silently omit atomic or scattered writes"
  logInfo "Passed PTL1 concrete-launch and framing checks"
  logInfo m!"Passed {cases.length + 6} PTX write race checks"

open Lean in
run_cmd do
  -- The other integer types the emitter prints, on words that wrap.
  let u : Input := ⟨⟨1,[],fun _ => 0,fun _ => 0⟩,0,0,fun _ _ => 0,fun _ => 0⟩
  let runs : List (Op × PtxType × List Nat × Nat) := [
    (.mov,.s64,[2^64-1],2^64-1),(.addOp,.s64,[2^64-1,2],1),(.subOp,.s64,[1,3],2^64-2),
    (.mul_lo,.s64,[2^64-3,5],2^64-15),(.mul_lo,.u64,[2^63+3,6],18),
    (.addOp,.s32,[2^32-1,2],1),(.subOp,.s32,[1,3],2^32-2),(.mul_lo,.s32,[2^32-3,5],2^32-15),
    (.notOp,.pred,[0],1),(.notOp,.pred,[1],0)]
  for (op,ty,args,want) in runs do
    let d := if ty == .pred then PtxReg.r 2 else if ty.bytes == 8 then .tmp .a0 else .r 1
    let x := if ty == .pred then PtxReg.r 3 else if ty.bytes == 8 then .tmp .a1 else .r 0
    let y := if ty.bytes == 8 then PtxReg.tmp .t64 else .r 4
    let ins := PtxInsn.alu op ty d ([Arg.reg x,.reg y].take args.length)
    unless decodeInsn ins.render == some ins do throwError "{op.text}.{ty.text} does not round-trip"
    let regs : Regs := fun r => if r == x then args[0]! else (args[1]?).getD 0
    let some (_,1,after) := advance u 0 regs (fun _ => 42) (lower (witness []) 0 ins)
      | throwError "{op.text}.{ty.text} did not execute"
    unless after d == want do throwError "wrong {op.text}.{ty.text} semantics: {after d}"
  -- A little-endian word read byte by byte behind one check of its last byte.
  let bytes := fun (checked : Nat) (offsets : List Nat) =>
    [PtxInsn.alu .addOp .u64 (.tmp .a1) [.reg (.tmp .t64),.imm checked],
      .setp .le .u64 (.r 2) (.reg (.tmp .a1)) (.reg (.len 0)),.bra (some (.negative (.r 2))) "$L_end"] ++
    offsets.flatMap fun k => addressed 0 (.r 0) 1 k ++ [.mem false .global .u8 (.tmp .a0) [.r 1]]
  for (checked,offsets,want) in [(4,[0,1,2,3],true),(2,[0,1],true),(4,[0,1,2,3,4],false),(3,[0,1,2,3],false)] do
    let m := memoryWitness true (bytes checked offsets)
    unless (certifyText (renderPtx m) (strided 1)).isSome == want do
      throwError "PTX audit: bytes {offsets} after a check of {checked} should be {want}"
  logInfo m!"Passed {runs.length + 4} PTX integer and byte load checks"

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
      unless owner == `MallowCert.Core.RaceFree || owner.toString.startsWith "MallowCert.Ptx" do continue
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete PTX declaration {name}"
    if let .axiomInfo .. := ci then throwError "Unexpected PTX axiom {name}"
    unless ci.isTheorem do continue
    count := count + 1
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on forbidden axiom {ax}"
  logInfo m!"Audited {count} PTX theorems, 0 forbidden axioms, 0 unexpected axioms, 0 sorry"
