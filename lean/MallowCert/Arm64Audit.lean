import Lean
import MallowCert.Arm64Ffi
import MallowCert.Arm64.EncodeSound
import MallowCert.Arm64.CfgTvFfi

namespace MallowCert.Arm64

#print axioms Cold.concrete_d
#print axioms Cfg.Agrees.afterCold
#print axioms arm64_encode_eq_imp_step_eq
#print axioms arm64_encodeProc_sound
#print axioms checkedEncoding_sound
#print axioms Ct.heapPlace_sound
#print axioms Ct.Low.store
#print axioms arm64_const_time_sound
#print axioms arm64_checkObject_const_time_sound
#print axioms arm64_checkObject_sound
#print axioms arm64_hermetic_policy_sound

-- Clang integrated assembler, aarch64-linux-gnu.
open Lean in
run_cmd do
  let flags : List (Arm64Insn × UInt32) := [
    (.cmpSigned true .x0 .x1, 0xeb21c01f), (.cmpSigned false .x0 .x1, 0xeb81fc1f),
    (.carry .adds32 .x0 .x1 .x2, 0x2b020020), (.carry .subs32 .x0 .x1 .x2, 0x6b020020),
    (.carry .adcs32 .x0 .x1 .x2, 0x3a020020), (.carry .sbcs32 .x0 .x1 .x2, 0x7a020020),
    (.alu .smull .w64 .x0 .x1 .x2, 0x9b227c20), (.alu .umull .w64 .x0 .x1 .x2, 0x9ba27c20),
    (.alu .smulh .w64 .x0 .x1 .x2, 0x9b427c20), (.cset .w32 .x9 .vs, 0x1a9f77e9)]
  for (i, word) in flags do
    unless encodeArm64 i == word && decodeArm64Word word == some i do
      throwError "arithmetic instruction differs from Clang: {repr i}"

private def guest : Arm64Policy := { stackBytes := 0, hermetic := true }
private def closedGuest : ObjectSpec := { code := #[.bl "f", .ret], symbols := [⟨"f",true,1,0,8⟩] }
#guard checkHermetic guest closedGuest
#guard (decodeArm64Word 0xd4000001).isNone -- svc #0
#guard !checkHermetic guest {closedGuest with bss := 8}
#guard !checkHermetic guest {closedGuest with code := #[.bl "host"]}
#guard !checkHermetic guest {closedGuest with symbols := [⟨"host",true,0,0,0⟩]}
#guard !checkHermetic {guest with globals := [⟨"state",8,true⟩]} closedGuest
#print axioms arm64_requires_violated_traps
#print axioms positiveCap_sound
#print axioms sum_within
#print axioms arm64_checkObject_cfg_tv_sound
#print axioms Cfg.status_guarantees
#print axioms Cfg.sourceAddress_ok
#print axioms Cfg.apart_of_region
#print axioms Cfg.callApart_sound
#print axioms Cfg.sub_bound
#print axioms exclude_sound
#print axioms nonnegCap_sound
#print axioms select_sound
#print axioms forgetRef_sound
#print axioms alu_sound
#print axioms Cfg.sxtw_small
#print axioms Cfg.fpMem_ok
#print axioms Cfg.unpack_pack
#print axioms Cfg.lift_ok

-- A large right operand must never change the identity of the left one,
-- including when the two symbols pass through the shared graph.
#guard (let x := Sym.diff (.reg 0) (.ghost (2^32))
        let y := Sym.diff (.reg 1) (.reg 0)
        let es : List SymEdge := [⟨x,.sp,1⟩,⟨.sp,.caller 0,2⟩]
        prove es x (.caller 0) 3 && !prove es y (.caller 0) 3)
#guard Sym.caller callerLimit != Sym.ghost (ghostAt 0 0)
#guard uses 3 (.sum (.reg 0) (.sxtw (.ghost 3)))
#guard !uses 3 (.diff (.const 3) (.trunc .byte (.reg 3)))

section CfgRegression
open Core.CfgTv
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

-- No explicit read of the carried value inside the loop. Only the
-- simultaneous substitution on the back edge demands its survival.
private def carries (d : R) :=
  let ir : Cfg.Proc := ⟨[0],#[
    ⟨[],[],.br ⟨1,[(1,0)]⟩⟩,
    ⟨[1],[.call none "step" []],.br ⟨1,[(1,1)]⟩⟩]⟩
  checkArm64CfgTv ir #[.mov .w64 d .x0,.bl "step",.b (-1)]
    ⟨⟨0,3,#[⟨0,[(0,.reg .x0)]⟩,⟨1,[(1,.reg d)]⟩],#[]⟩,[],[]⟩

theorem keep_rejects_x0 : carries .x0 = false := by decide +kernel
theorem three_rejects_x8 : carries .x8 = false := by decide +kernel
example : carries .x19 = true := by decide +kernel

private def tracks (d : R) :=
  let ir : Cfg.Proc := ⟨[0,1],#[
    ⟨[],[],.br ⟨1,[(2,0),(3,1)]⟩⟩,
    ⟨[2,3],[],.br ⟨1,[(2,2),(3,3)]⟩⟩]⟩
  checkArm64CfgTv ir #[.mov .w64 .x25 .x0,.mov .w64 d .x1,.b 0]
    ⟨⟨0,3,#[⟨0,[(0,.reg .x0),(1,.reg .x1)]⟩,⟨2,[(2,.reg .x25),(3,.reg d)]⟩],#[]⟩,[],[]⟩

theorem tracks_half_rejects_x25 : tracks .x25 = false := by decide +kernel
example : tracks .x26 = true := by decide +kernel

private def updateLoop (alu : Alu) (src : R) :=
  let ir : Cfg.Proc := ⟨[0],#[
    ⟨[],[],.br ⟨1,[(1,0)]⟩⟩,
    ⟨[1],[.binop 2 (.alu .add .w64) 1 1],.br ⟨1,[(1,2)]⟩⟩]⟩
  checkArm64CfgTv ir #[.alu alu .w64 .x8 .x0 .x0,.mov .w64 .x0 src,.b (-2)]
    ⟨⟨0,3,#[⟨0,[(0,.reg .x0)]⟩,⟨0,[(1,.reg .x0)]⟩],#[]⟩,[],[]⟩

theorem rejects_dropped_copy : updateLoop .add .x0 = false := by decide +kernel
theorem rejects_bad_alu : updateLoop .sub .x8 = false := by decide +kernel
example : updateLoop .add .x8 = true := by decide +kernel

private def guarded (cc : Arm64Cond) (failure : Arm64Insn) :=
  let ir : Cfg.Proc := ⟨[0],#[⟨[],[.const 1 0,.binop 2 (.flagsOf .hi) 0 1,.guard 2],.ret (some 0)⟩]⟩
  checkArm64CfgTv ir #[.cmpImm .w64 .x0 0,.bCond cc 2,failure,.ret]
    ⟨⟨0,4,#[⟨0,[(0,.reg .x0)]⟩],#[]⟩,[],[]⟩

theorem accepts_guard : guarded .hi (.brk 1) = true := by decide +kernel
theorem rejects_guard_nop : guarded .hi (.mov .w64 .x0 .x0) = false := by decide +kernel
theorem rejects_guard_ret : guarded .hi .ret = false := by decide +kernel
theorem rejects_guard_proof_trap : guarded .hi (.brk proofTrap) = false := by decide +kernel
theorem rejects_inverted_guard : guarded .ls (.brk 1) = false := by decide +kernel

private def oneSpill : Cfg.Cert :=
  ⟨⟨0,4,#[⟨0,[(0,.reg .x0),(1,.reg .x1)]⟩],#[some (.frameSlot 0)]⟩,[],[]⟩

-- The last byte of a private word still belongs to that word. The actual
-- machine address check succeeds, but the frame condition must fail.
theorem rejects_overlapping_store :
    ¬ Cfg.privateAccess {code := #[], stackLo := 0, stackHi := 32} oneSpill
      {sp := 16, x := fun _ => 23} .strb .x1 (.scaled 0) := by
  intro h
  exact (by decide +kernel : ¬ (23 + 1 ≤ 16 + 8*0 ∨ 16 + 8*0 + 8 ≤ 23))
    (h (by decide) rfl 23 (by decide +kernel) 0 (by decide +kernel))

theorem outgoing_last_byte_overlaps : Cfg.callApart oneSpill [(7,1)] = false := by decide +kernel
theorem outgoing_next_byte_disjoint : Cfg.callApart oneSpill [(8,1)] = true := by decide +kernel

private def overwrite (d : R) :=
  let ir : Cfg.Proc := ⟨[0,1],#[⟨[],[],.ret (some 0)⟩]⟩
  checkArm64CfgTv ir #[.mem (.str .w64) .x0 .sp (.scaled 0),
    .mem (.str .w64) d .sp (.scaled 0), .mem (.ldr .w64) .x0 .sp (.scaled 0), .ret] oneSpill

theorem rejects_overwritten_spill : overwrite .x1 = false := by decide +kernel
example : overwrite .x0 = true := by decide +kernel

private def qSpill (slot : BitVec 12) :=
  let ir : Cfg.Proc := ⟨[0,1],#[⟨[],[],.ret (some 0)⟩]⟩
  checkArm64CfgTv ir #[.mem (.str .w64) .x0 .sp (.scaled 1),
    .strQ .v0 .sp (.scaled slot),.mem (.ldr .w64) .x0 .sp (.scaled 1),.ret] oneSpill

theorem q_spill_preserves_adjacent : qSpill 1 = true := by decide +kernel
theorem q_spill_invalidates_high_half : qSpill 0 = false := by decide +kernel

private def vectorTransfer (src dst : R) :=
  let ir : Cfg.Proc := ⟨[0,1],#[⟨[],[.call none (Cfg.toV .w64) [0],
    .call (some 2) (Cfg.fromV .w64) []],.ret (some 2)⟩]⟩
  checkArm64CfgTv ir #[.fp .w64 .v0 (.bits src),.neon .add .s4 .v0 .v0 .v0,
    .fromF .w64 dst .v0,.ret] oneSpill

theorem vector_reply : vectorTransfer .x0 .x0 = true := by decide +kernel
theorem rejects_vector_input : vectorTransfer .x1 .x0 = false := by decide +kernel
theorem rejects_vector_output : vectorTransfer .x0 .x1 = false := by decide +kernel

private def fpSpill (slot : BitVec 12) :=
  let ir : Cfg.Proc := ⟨[0,1],#[⟨[],[],.ret (some 0)⟩]⟩
  checkArm64CfgTv ir #[.mem (.str .w64) .x0 .sp (.scaled 0),
    .memF .w32 true .v0 .sp (.scaled slot),.mem (.ldr .w64) .x0 .sp (.scaled 0),.ret] oneSpill

theorem fp_spill_preserves_adjacent : fpSpill 2 = true := by decide +kernel
theorem fp_spill_invalidates_high_half : fpSpill 1 = false := by decide +kernel

private def fpStore (w : Arm64Width) (index : R) :=
  let ir : Cfg.Proc := ⟨[0,1],#[⟨[],[.const 2 0,.unop 3 .fpAddress 0,
    .store 8 3 1 8 0 2],.ret none⟩]⟩
  checkArm64CfgTv ir #[.memF w true .v0 .x0 (.index index true),.ret] {oneSpill with stop := 2}

theorem fp_store_address : fpStore .w64 .x1 = true := by decide +kernel
theorem fp_store_wrong_index : fpStore .w64 .x0 = false := by decide +kernel
theorem fp_store_wrong_size : fpStore .w32 .x1 = false := by decide +kernel

-- The placeholder for an opaque FP store must not match a literal GP zero.
private def zeroStore (insn : Arm64Insn) :=
  let ir : Cfg.Proc := ⟨[0,1],#[⟨[],[.const 2 0,.store 8 0 1 8 0 2],.ret none⟩]⟩
  checkArm64CfgTv ir #[insn,.ret] {oneSpill with stop := 2}

theorem gp_zero_store : zeroStore (.mem (.str .w64) .xzr .x0 (.index .x1 true)) = true := by decide +kernel
theorem fp_cannot_store_gp_zero : zeroStore (.memF .w64 true .v0 .x0 (.index .x1 true)) = false := by decide +kernel

private def fpCast (src : R) (unsigned : Bool) (op : Alu) :=
  let ir : Cfg.Proc := ⟨[0,1],#[⟨[],[.call none (Cfg.convert true .w64 .w64 false) [0],
    .call (some 2) (Cfg.convert false .w64 .w64 false) [],.binop 3 (.alu .add .w64) 2 1],.ret (some 3)⟩]⟩
  checkArm64CfgTv ir #[.fp .w64 .v0 (.int false .w64 src),.fcvtz .w64 .w64 unsigned .x0 .v0,
    .alu op .w64 .x0 .x0 .x1,.ret] oneSpill

theorem fp_cast_reply : fpCast .x0 false .add = true := by decide +kernel
theorem fp_cast_wrong_input : fpCast .x1 false .add = false := by decide +kernel
theorem fp_cast_wrong_sign : fpCast .x0 true .add = false := by decide +kernel
theorem fp_cast_wrong_sum : fpCast .x0 false .sub = false := by decide +kernel

-- An unused inline default has no transfer. A live fallback on one
-- branch must still transfer its exact bits, once, at the correct width.
private def fpDefault (w : Arm64Width) (live : Bool) (body : Array Arm64Insn) : Bool := Id.run do
  let some ops := Cfg.fpLiteral w 2 0 | return false
  let ir : Cfg.Proc := ⟨[0,1],#[⟨[],if live then ops else [],.ret none⟩]⟩
  checkArm64CfgTv ir (body.push .ret) {oneSpill with stop := body.size + 1}

theorem fp_dead_default : fpDefault .w64 false #[] = true := by decide +kernel
theorem fp_extra_default : fpDefault .w64 false #[.fp .w64 .v0 (.bits .xzr)] = false := by decide +kernel
theorem fp_live_default : fpDefault .w32 true #[.fp .w32 .v0 (.bits .xzr)] = true := by decide +kernel
theorem fp_missing_default : fpDefault .w32 true #[] = false := by decide +kernel
theorem fp_wrong_default : fpDefault .w64 true #[.fp .w64 .v0 (.bits .x0)] = false := by decide +kernel
theorem fp_wrong_width : fpDefault .w32 true #[.fp .w64 .v0 (.bits .xzr)] = false := by decide +kernel
theorem fp_high_bits : (Cfg.fpLiteral .w32 2 0x100000000).isNone := by decide +kernel

private def fpGuard (c : Arm64Cond) :=
  let ir : Cfg.Proc := ⟨[0,1],#[⟨[],[.call (some 2) (Cfg.compareFP .w32 true) [],
    .unop 3 (.fpFlagsOf .mi) 2,.select 4 .choose 3 0 1],.ret (some 4)⟩]⟩
  checkArm64CfgTv ir #[.fcmp .w32 .v0 (some .v1),.csel .w64 .x0 .x0 .x1 c,.ret] {oneSpill with stop := 3}

theorem fp_ordered_less : fpGuard .mi = true := by decide +kernel
theorem fp_rejects_unordered_less : fpGuard .lt = false := by decide +kernel

private def armJumpTable (swap : Bool) : Bool :=
  let ir : Cfg.Proc := ⟨[0],#[
    ⟨[],[],.switch 0 ⟨5,[]⟩ [⟨1,[]⟩,⟨2,[]⟩,⟨3,[]⟩,⟨4,[]⟩]⟩,
    ⟨[],[.const 1 10],.ret (some 1)⟩,
    ⟨[],[.const 2 20],.ret (some 2)⟩,
    ⟨[],[.const 3 30],.ret (some 3)⟩,
    ⟨[],[.const 4 40],.ret (some 4)⟩,
    ⟨[],[.const 5 99],.ret (some 5)⟩]⟩
  -- 0: cmpImm x0, #4
  -- 1: b.hs +16 (pc 17: default)
  -- 2: adr x16, .+12 (pc 5)
  -- 3: addShift x16, x16, x0, lsl #2
  -- 4: br x16
  -- 5..8: trampolines -> 9, 11, 13, 15 (swapping 7 & 8 if swap = true)
  -- 9..10: case 0 (movz x0, 10; ret)
  -- 11..12: case 1 (movz x0, 20; ret)
  -- 13..14: case 2 (movz x0, 30; ret)
  -- 15..16: case 3 (movz x0, 40; ret)
  -- 17..18: default (movz x0, 99; ret)
  let t2 : BitVec 26 := if swap then 8 else 6
  let t3 : BitVec 26 := if swap then 5 else 7
  let code : Array Arm64Insn := #[
    .cmpImm .w64 .x0 4, .bCond .hs 16, .adr .x16 12, .addShift .w64 .x16 .x16 .x0 2, .br .x16,
    .b 4, .b 5, .b t2, .b t3,
    .movz .w64 .x0 10 0, .ret,
    .movz .w64 .x0 20 0, .ret,
    .movz .w64 .x0 30 0, .ret,
    .movz .w64 .x0 40 0, .ret,
    .movz .w64 .x0 99 0, .ret]
  checkArm64CfgTv ir code
    ⟨⟨0,code.size,#[⟨0,[(0,.reg .x0)]⟩,⟨9,[]⟩,⟨11,[]⟩,⟨13,[]⟩,⟨15,[]⟩,⟨17,[]⟩],#[]⟩,[],[]⟩

theorem arm_accepts_jmp_table : armJumpTable false = true := by decide +kernel
theorem arm_rejects_swapped_jmp_table : armJumpTable true = false := by decide +kernel

private def armTailTable (swap : Bool) : Bool :=
  let ir : Cfg.Proc := ⟨[0, 1], #[
    ⟨[], [], .tailCallTable 0 "op_halt" ["op_add", "op_sub", "op_halt"] [0, 1]⟩]⟩
  -- 0: cmpImm x0, #3
  -- 1: b.hs +7 (pc 8: b op_halt at pc 20)
  -- 2: adr x16, .+12 (pc 5)
  -- 3: addShift x16, x16, x0, lsl #2
  -- 4: br x16
  -- 5: b +5  (pc 10: op_add)
  -- 6: b +9  (pc 15: op_sub)  -- swapped with pc 20 when swap = true
  -- 7: b +13 (pc 20: op_halt)
  -- 8: b +12 (pc 20: op_halt)
  let t1 : BitVec 26 := if swap then 14 else 9
  let t2 : BitVec 26 := if swap then 8 else 13
  let code : Array Arm64Insn := #[
    .cmpImm .w64 .x0 3, .bCond .hs 7, .adr .x16 12, .addShift .w64 .x16 .x16 .x0 2, .br .x16,
    .b 5, .b t1, .b t2, .b 12, .ret,
    .ret, .ret, .ret, .ret, .ret,
    .ret, .ret, .ret, .ret, .ret,
    .ret]
  let targets : List ProcGrant := [
    ⟨false,"op_add", false, 0, [], 0, false, none, [], [], [], [], 10, 15⟩,
    ⟨false,"op_sub", false, 0, [], 0, false, none, [], [], [], [], 15, 20⟩,
    ⟨false,"op_halt", false, 0, [], 0, false, none, [], [], [], [], 20, 21⟩]
  checkArm64CfgTv ir code
    ⟨⟨0, 9, #[⟨0, [(0, .reg .x0), (1, .reg .x1)]⟩], #[]⟩, [], targets⟩

theorem arm_accepts_tail_table : armTailTable false = true := by decide +kernel
theorem arm_rejects_swapped_tail_table : armTailTable true = false := by decide +kernel

end CfgRegression

/-- Also emitted independently by arm_fixture in arm64_obj_tests.blood. -/
def fixture : ObjectSpec where
  code := #[.stp .x29 .x30, .mov .w64 .x29 .sp, .adrp .x9 "bias", .addLo12 .x9 .x9 "bias",
    .mem (.ldr .w64) .x0 .x9 (.scaled 0), .bl "inc", .ldp .x29 .x30, .ret]
  ro := ⟨#[42,0,0,0,0,0,0,0]⟩
  bss := 16
  roAlign := 8
  bssAlign := 16
  symbols := [⟨"bias",false,2,0,8⟩, ⟨"scratch",false,3,0,16⟩,
              ⟨"answer",true,1,0,32⟩, ⟨"inc",true,0,0,0⟩]

/-- The Clang differential matrix includes boundary immediates, all
    conditions, both register widths and every supported NEON operation. -/
def matrix : ObjectSpec := Id.run do
  let mut code : Array Arm64Insn := #[
    .stp .x29 .x30, .mov .w64 .x29 .sp, .addImm true .w64 .sp .sp 4080,
    .adjustSP false .x16, .addShift .w64 .x16 .x2 .x5 3, .movz .w64 .x0 65535 3,
    .movk .w32 .x12 9 1, .cmpImm .w64 .x2 4095, .tst .w64 .x6 .x7, .tstByte .x17,
    .bitOne false .x5 .x6, .bitOne true .x5 .x6, .madd false .w64 .x9 .x1 .x2 .x3,
    .madd true .w32 .x9 .x1 .x2 .x3, .alu .sub .w32 .x1 .xzr .x2, .mvn .w64 .x1 .x2,
    .extend .sxtb .x4 .x3, .extend .sxth .x0 .x8, .extend .sxtw .x5 .x11,
    .extend .uxtb .x4 .x9, .extend .uxth .x10 .x3,
    .mem (.ldr .w64) .x1 .sp (.scaled 4095), .mem (.str .w32) .x2 .x3 (.scaled 1),
    .mem (.ldr .w64) .x4 .x3 (.unscaled (-256)), .mem (.str .w32) .x3 .x1 (.unscaled 255),
    .mem .ldrb .x8 .x5 (.index .x9 false), .mem .strb .x0 .x2 (.scaled 4095),
    .mem .ldrh .x9 .x0 (.index .x3 true), .mem .strh .x6 .x7 (.scaled 4),
    .mem .ldrsb .x9 .x0 (.scaled 0), .mem .ldrsh .x8 .x7 (.scaled 0),
    .mem .ldrsw .x9 .x17 (.scaled 0), .ldrQ .v31 .x19 (.scaled 1), .strQ .v17 .x20 (.index .x2 true),
    .memF .w32 false .v0 .sp (.index .x16 false), .memF .w32 true .v31 .sp (.scaled 3),
    .fp .w32 .v16 (.bits .xzr), .fromF .w32 .x2 .v9, .fp .w32 .v3 (.unary .mov .v2),
    .fcmp .w32 .v5 none, .fcmp .w32 .v1 (some .v3),
    .fp .w32 .v1 (.fma .v2 .v3 .v4), .fp .w32 .v19 (.unary .neg .v18),
    .fp .w32 .v0 (.unary .sqrt .v1), .fp .w32 .v9 (.int false .w64 .x10),
    .fp .w32 .v10 (.int true .w64 .x0), .fcvtz .w32 .w64 false .x2 .v4, .fcvtz .w32 .w64 true .x3 .v9,
    .neon .add .b16 .v31 .v17 .v0, .cbz .w64 .x0 81, .cbnz .w32 .x1 (-50),
    .tbnz63 .x9 79, .b (-52), .brk 1]
  for op in [Alu.add,.sub,.and,.orr,.eor,.mul,.sdiv,.udiv,.lsl,.lsr,.asr] do
    code := (code.push (.alu op .w64 .x30 .x0 .x17)).push (.alu op .w32 .x19 .x29 .x4)
  for c in [Arm64Cond.eq,.ne,.hs,.lo,.mi,.pl,.vs,.vc,.hi,.ls,.ge,.lt,.gt,.le] do
    code := code.push (.bCond c (-(BitVec.ofNat 19 code.size)))
    code := (code.push (.cset .w32 .x3 c)).push (.csel .w64 .x8 .x19 .x20 c)
  for op in [ScalarFP.fadd,.fsub,.fmul,.fdiv,.fmin,.fmax] do
    code := code.push (.fp .w32 .v17 (.binary op .v0 .v31))
  for op in [Neon.add,.fadd,.fmin,.fmax,.fmul,.fmla] do
    code := code.push (.neon op .s4 .v31 .v17 .v8)
  for op in [ScalarFP.fadd,.fsub,.fmul,.fdiv,.fmin,.fmax] do
    code := code.push (.fp .w64 .v17 (.binary op .v0 .v31))
  for w in [Arm64Width.w32,.w64] do
    for op in [FPUnary.floor,.ceil,.trunc,.mov,.sqrt,.neg] do
      code := code.push (.fp w .v31 (.unary op .v16))
    code := code ++ #[.fp w .v6 (.select .v18 .v0 .mi),.fp w .v6 (.fma .v18 .v0 .v31),
      .fp w .v16 (.bits .x9),.fromF w .x17 .v31,
      .memF w false .v16 .sp (.scaled 0),.memF w true .v31 .x0 (.scaled 0),
      .fcmp w .v17 none,.fcmp w .v17 (some .v31)]
    for iw in [Arm64Width.w32,.w64] do
      for u in [false,true] do
        code := code.push (.fp w .v2 (.int u iw .x3))
        code := code.push (.fcvtz w iw u .x3 .v2)
  code := code ++ #[.fp .w64 .v5 (.unary .convert .v3),.fp .w32 .v4 (.unary .convert .v6),
    .mem (.str .w64) .xzr .sp (.scaled 1)]
  for w in [Arm64Width.w32,.w64] do
    for op in [BitOp.rbit,.rev16,.rev,.clz] do code := code.push (.bitop op w .x30 .x9)
  code := code ++ #[.vec8 .cnt .v16 .v31,.vec8 .addv .v31 .v16,.alu .umulh .w64 .x30 .x0 .x17]
  for op in [Alu.lsl,.lsr,.asr] do
    for (w,k) in [(Arm64Width.w32,1),(.w32,31),(.w64,32),(.w64,63)] do
      code := code.push (.shiftImm op w .x19 .x29 (BitVec.ofNat 6 k))
  code := code ++ #[.mem (.ldr .w64) .x4 .x0 (.index .x5 true),.mem (.str .w32) .x2 .x0 (.index .x5 true),
    .memF .w64 false .v2 .x0 (.index .x5 true)]
  code := (code.push (.ldp .x29 .x30)).push .ret
  return { code, symbols := [⟨"probe",true,1,0,4*code.size⟩] }

-- Only the unscaled forms are outside the certified subset.
run_cmd do
  for i in matrix.code do
    let word := encodeArm64 i
    let refused := match i with
      | .mem _ _ _ off | .memF _ _ _ _ off => (off matches .unscaled _)
      | .ldrQ _ _ off | .strQ _ _ off => (off matches .unscaled _)
      | _ => false
    unless (decodeArm64Word word).isSome == !refused do throwError "unexpected decoding of {repr i}"
  unless decodeArm64Word 0xd4200020 matches some (.brk 1) do throwError "BRK #1 encoding differs from Clang"

def mutationsRejected (f : Format) (b : ByteArray) : Bool := Id.run do
  unless verifyObject f fixture b do return false
  for h : j in [:b.size] do
    if verifyObject f fixture (b.set j (b[j] ^^^ 1)) ||
       verifyObject f fixture (b.extract 0 j) then return false
  return !verifyObject f fixture (b.push 0)

open Lean in
run_cmd do
  for f in [Format.elf, .macho] do
    let some b := canonical f fixture | throwError "invalid {repr f} plan"
    unless mutationsRejected f b do throwError "failed {repr f} mutation check"
    logInfo m!"{repr f}: {b.size} byte mutations and {b.size} truncations rejected"
  let s : State := { sp := 0x1000 }
  let r : Region := ⟨0x2000, 8, false, false, true, fun _ => 0, [], 0⟩
  let im : Image := { code := #[], stackLo := 0x800, stackHi := 0x1000, regions := [r,r] }
  let accepts := fun (code : Array Arm64Insn) => (certify {im with code} 16 s).isSome
  unless accepts #[.stp .x19 .x30, .movz .w64 .x19 5 0, .ldp .x19 .x30, .ret] do
    throwError "valid frame or immutable alias rejected"
  let call : Image := { im with
    resolve := fun _ => some 16
    code := #[.stp .x29 .x30, .bl "leaf", .ldp .x29 .x30, .ret, .movz .w64 .x0 42 0, .ret] }
  unless ((certify call 6 s).map (·.x .x0)) == some 42 do throwError "call/return failed"
  if (certify {call with regions := [r,{r with writable := true}]} 6 s).isSome then
    throwError "writable alias accepted"
  for bad in [Arm64Insn.alu .udiv .w64 .x1 .x2 .x0, .alu .sdiv .w32 .x1 .x2 .x0,
      .mem .ldrb .x0 .x1 (.scaled 0), .mem (.str .w64) .x1 .sp (.unscaled 511),
      .movz .w64 .x19 1 0, .movz .w64 .x18 1 0, .addImm true .w64 .sp .sp 8,
      .stp .x19 .x20, .ldp .x19 .x20, .brk 1, .b 0] do
    if accepts #[bad, .ret] then throwError "unsafe execution accepted: {repr bad}"
  unless neonResult .add .b16 0 0xff 1 == 0 && neonResult .add .s4 0 0xffffffff 1 == 0 &&
    neonResult .fmla .s4 0x3f800000 0x40000000 0x40400000 == 0x40e00000 do
    throwError "bad NEON lanes"

open Lean in
run_cmd do
  let p : Arm64Policy := {stackBytes := 32}
  let check := arm64_certify p []
  -- A safe nonterminating loop has an inductive invariant. Clobbering
  -- a register before entering it must still be rejected.
  unless check #[.b 0] && !check #[.movz .w64 .x19 0 0,.b 0] do
    throwError "loop closure or intermediate register check failed"
  let slice : Arm64Policy := {p with slices := [⟨.reg .x0,.reg .x1,1,false,false,false⟩]}
  -- The nonzero edge must dominate subtraction. CSEL and MSUB must
  -- reference the exact operands of the earlier comparison and division.
  let access : Array Arm64Insn := #[.alu .add .w64 .x5 .x0 .x4,.mem .ldrb .x0 .x5 (.scaled 0),.ret]
  let nonempty : Array Arm64Insn := #[.cmpImm .w64 .x1 0,.bCond .hi 2,.ret]
  let last : Array Arm64Insn := #[.movz .w64 .x3 1 0,.alu .sub .w64 .x3 .x1 .x3]
  let select := fun (r : R) => #[Arm64Insn.cmp .w64 .x2 .x3,.csel .w64 .x4 .x2 r .lo]
  let mask : Array Arm64Insn := #[.alu .and .w64 .x4 .x2 .x3]
  let rem := fun (r : R) => #[Arm64Insn.alu .udiv .w64 .x3 .x2 .x1,.madd true .w64 .x4 .x3 .x1 r]
  let guarded := fun ops => arm64_certify slice [] (nonempty ++ ops ++ access)
  unless guarded (last ++ select .x3) && guarded (last ++ mask) && guarded (rem .x2) &&
      !guarded (last ++ select .x6) && !guarded (rem .x6) &&
      !arm64_certify slice [] (last ++ mask ++ access) &&
      !arm64_certify slice [] (rem .x2 ++ access) do
    throwError "ARM64 min, mask or modulo lost its guard or operand identity"
  -- A register offset needs the element bound, the scale of the slice and
  -- the permission, exactly like the address computed by a separate ADD.
  let wide : Arm64Policy := {p with slices := [⟨.reg .x0,.reg .x1,8,false,false,false⟩]}
  let indexed := fun (q : Arm64Policy) (c : Arm64Cond) (op : Access) (scale : Bool) =>
    arm64_certify q [] #[.cmp .w64 .x2 .x1,.bCond c 2,.ret,.mem op .x0 .x0 (.index .x2 scale),.ret]
  unless indexed wide .lo (.ldr .w64) true && indexed slice .lo .ldrb false && indexed slice .lo .ldrb true do
    throwError "in-bounds register offset rejected"
  if indexed wide .ls (.ldr .w64) true || indexed wide .lo (.ldr .w64) false || indexed wide .lo (.str .w64) true ||
      indexed slice .lo (.ldr .w64) false || indexed p .lo .ldrb false then
    throwError "accepted a register offset without its bound, scale or permission"
  -- `n = u32(xs.len)` never exceeds xs.len, so `i < n` bounds an index. The low
  -- half of the index, `i <= n` and the low half of another value do not.
  let short := fun (n i j : R) (c : Arm64Cond) => arm64_certify wide [] #[.mov .w32 .x3 n,.cmp .w64 i j,
      .bCond c 2,.ret,.mem (.ldr .w64) .x0 .x0 (.index .x2 true),.ret]
  unless short .x1 .x2 .x3 .lo do throwError "a truncated length lost its bound"
  if short .x2 .x3 .x1 .lo then throwError "accepted a bound of the low half as a bound of the index"
  if short .x1 .x2 .x3 .ls then throwError "accepted an index equal to the truncated length"
  if short .x4 .x2 .x3 .lo then throwError "accepted the low half of an unrelated value as the length"
  if short .x1 .x3 .x2 .lo then throwError "accepted an index above the truncated length"
  -- `xs[i + k]` with a u32 index: i < 28 and xs.len >= 32 leave room for k = 4.
  let ahead := fun (k : BitVec 12) => arm64_certify wide [] #[.cmpImm .w64 .x1 32,.bCond .hs 2,.ret,.cmpImm .w64 .x2 28,
      .bCond .lo 2,.ret,.addImm false .w32 .x3 .x2 k,.mem (.ldr .w64) .x0 .x0 (.index .x3 true),.ret]
  unless ahead 4 do throwError "a bounded W addition lost its value"
  if ahead 5 then throwError "accepted a W addition beyond the slice"
  -- A repeated W sum can use either a W or a widened X guard. Reversing
  -- that implication is unsound, as is changing either of the operands.
  let pair := fun (guard index : Arm64Width) (rhs : R) => arm64_certify wide [] #[
    .mov .w32 .x2 .x2,.mov .w32 .x3 .x3,.alu .add guard .x4 .x2 .x3,
    .cmp .w64 .x4 .x1,.bCond .lo 2,.ret,.alu .add index .x4 .x2 rhs,
    .mem (.ldr .w64) .x0 .x0 (.index .x4 true),.ret]
  unless pair .w32 .w32 .x3 && pair .w64 .w32 .x3 &&
      !pair .w32 .w64 .x3 && !pair .w32 .w32 .x5 do
    throwError "ARM64 W sum lost its guard, width or operand identity"
  -- The same in a loop, where i starts as a literal and returns as i + 1.
  let fill := fun (k : BitVec 12) => arm64_certify wide [] #[.cmpImm .w64 .x1 32,.bCond .hs 2,.ret,.movz .w64 .x8 0 0,
      .cmpImm .w64 .x8 28,.bCond .hs 5,.addImm false .w32 .x3 .x8 k,.mem (.ldr .w64) .x4 .x0 (.index .x3 true),
      .addImm false .w32 .x8 .x8 1,.b (-5),.ret]
  unless fill 3 && fill 4 && !fill 5 do throwError "a W addition in a loop has the wrong bound"
  -- i = 2^32-1 makes u32(i + 1) zero, which says nothing about i.
  let next := fun (w : Arm64Width) => arm64_certify wide [] #[.mov .w32 .x2 .x2,.addImm false w .x3 .x2 1,.cmp .w64 .x3 .x1,
      .bCond .lo 2,.ret,.mem (.ldr .w64) .x0 .x0 (.index .x2 true),.ret]
  unless next .w64 do throwError "an X addition of a u32 value lost its order"
  if next .w32 then throwError "accepted a wrapping W addition as a bound"
  -- x2 + 2^61 wraps to x2 after scaling. The machine address does not wrap.
  if arm64_certify wide [] #[.cmp .w64 .x2 .x1,.bCond .lo 2,.ret,.movz .w64 .x3 0x2000 3,
      .alu .add .w64 .x3 .x2 .x3,.mem (.ldr .w64) .x0 .x0 (.index .x3 true),.ret] then
    throwError "accepted a register offset beyond 2^64"
  -- A constant shift bounds its result, and a W addition clears the top half.
  let table : Arm64Policy := {p with globals := [⟨"t",256,false⟩]}
  let looked := fun (i : Arm64Insn) =>
    arm64_certify table [] #[i,.adrp .x9 "t",.addLo12 .x9 .x9 "t",.mem .ldrb .x0 .x9 (.index .x2 false),.ret]
  unless looked (.shiftImm .lsr .w64 .x2 .x2 56) && looked (.shiftImm .lsr .w32 .x2 .x2 24) &&
      !looked (.shiftImm .lsr .w64 .x2 .x2 55) && !looked (.shiftImm .asr .w64 .x2 .x2 56) &&
      !looked (.shiftImm .lsl .w32 .x2 .x2 24) do
    throwError "constant shift bounds are wrong"
  -- The bound 7 as ~~~(~~~7), and an index into the 24 bytes above the slot
  -- at SP. The array has to be initialized and to lie inside the frame.
  let local_ := fun (c : Arm64Cond) (stores : List (BitVec 12)) (scale : Bool) =>
    arm64_certify p [] (#[Arm64Insn.addImm true .w64 .sp .sp 32] ++
      (stores.map fun k => Arm64Insn.mem (.str .w64) .xzr .sp (.scaled k)).toArray ++
      #[.movz .w64 .x9 0xfffc 0,.movk .w64 .x9 0xffff 1,.movk .w64 .x9 0xffff 2,.movk .w64 .x9 0xffff 3,
        .mvn .w64 .x9 .x9,.cmp .w64 .x1 .x9,.bCond c 2,.b 4,.addImm false .w64 .x9 .sp 8,
        .mem (.str .w64) .x0 .x9 (.index .x1 scale),.mem (.ldr .w64) .x0 .x9 (.index .x1 scale),
        .addImm false .w64 .sp .sp 32,.ret])
  unless local_ .lo [1,2,3] true do throwError "indexed stack array rejected"
  if local_ .ls [1,2,3] true || local_ .lo [0,1,2] true || local_ .lo [1,3] true || local_ .hi [1,2,3] true then
    throwError "accepted an indexed stack access beyond the array or its initialized bytes"
  if arm64_certify slice [] #[.movz .w64 .x3 4 0,.alu .add .w64 .x4 .x2 .x3,
      .cmp .w64 .x4 .x1,.bCond .ls 2,.ret,.alu .add .w64 .x5 .x0 .x2,
      .mem (.ldr .w32) .x0 .x5 (.scaled 0),.ret] then
    throwError "accepted a wrapping index plus four without a prior bound"
  unless check #[.stp .x19 .x20, .movz .w64 .x19 42 0, .ldp .x19 .x20, .ret] do
    throwError "universal frame rejected"
  for bad in [Arm64Insn.movz .w64 .x19 5 0, .movz .w64 .x18 0 0, .movz .w64 .x30 0 0,
      .neon .add .s4 .v8 .v1 .v0, .stp .x19 .x20, .b (-1), .b 2,
      .alu .udiv .w64 .x0 .x0 .x1, .alu .sdiv .w32 .x0 .x0 .x1] do
    if check #[bad,.ret] then throwError "universal checker accepted {repr bad}"
  -- BRK ends a path without a RET, an epilogue or a successor. The state
  -- it exposes must still satisfy the frame rules.
  for good in [#[Arm64Insn.brk 1], #[.brk 0,.ret], #[.stp .x19 .x20,.movz .w64 .x19 7 0,.brk 65535],
      #[.cmpImm .w64 .x0 0,.bCond .hi 2,.brk 1,.ret]] do
    unless check good do throwError "universal checker rejected trap {repr good}"
  for bad in [#[Arm64Insn.movz .w64 .x19 5 0,.brk 1], #[.movz .w64 .x18 0 0,.brk 1],
      #[.mem .ldrb .x0 .x1 (.scaled 0),.brk 1], #[.addImm true .w64 .sp .sp 48,.brk 1],
      #[.cmpImm .w64 .x0 0,.bCond .hi 2,.brk 1], #[.brk proofTrap], #[.cmp .w64 .x0 .x1,.bCond .ls 2,.brk proofTrap,.ret]] do
    if check bad then throwError "universal checker accepted unsafe trap path {repr bad}"
  -- A slice-length precondition carries bounds from one slice to the other,
  -- but only below the branch that establishes it.
  let two : Arm64Policy := {p with slices := [⟨.reg .x0,.reg .x1,1,false,false,false⟩,⟨.reg .x2,.reg .x3,1,false,false,false⟩]}
  let paired := fun (c : Arm64Cond) => arm64_certify two [] #[.cmp .w64 .x1 .x3,.bCond c 2,.brk 1,
    .cmp .w64 .x4 .x1,.bCond .lo 2,.ret,.alu .add .w64 .x5 .x2 .x4,.mem .ldrb .x0 .x5 (.scaled 0),.ret]
  unless paired .eq && paired .ls && !paired .hs && !paired .ne do
    throwError "slice-length precondition refinement is wrong"
  if check #[.stp .x19 .x20, .mem (.str .w64) .x1 .sp (.scaled 0), .ldp .x19 .x20, .ret] then
    throwError "accepted saved-register corruption"
  if check #[.cmp .w64 .x0 .x1, .bCond .eq 2, .ret, .mem .ldrb .x0 .x1 (.scaled 0), .ret] then
    throwError "accepted unsafe alternate branch"
  let chain := fun (c : Arm64Cond) (w : Arm64Width) => check #[
    .cmpImm .w64 .x1 0,.bCond c 5,.cmp .w64 .x2 .x1,.bCond .le 3,
    .alu .sdiv w .x0 .x0 .x2,.ret,.ret]
  -- A signed-positive X register can still have a zero low word.
  unless chain .le .w64 && !chain .ge .w64 && !chain .le .w32 do
    throwError "transitive signed division guard or width refinement is wrong"
  let sign := fun (c : Arm64Cond) => check #[
    .extend .sxtw .x1 .x1,.cmpImm .w64 .x1 0,.bCond c 2,.alu .sdiv .w32 .x0 .x0 .x1,.ret]
  let pick := fun (c : Arm64Cond) => check #[
    .extend .sxtw .x1 .x1,.movz .w64 .x2 1 0,.cmp .w64 .x1 .x2,
    .csel .w64 .x1 .x1 .x2 c,.alu .sdiv .w32 .x0 .x0 .x1,.ret]
  let odd := fun (op : Alu) => check #[
    .movz .w64 .x2 1 0,.alu op .w64 .x1 .x1 .x2,.alu .udiv .w64 .x0 .x0 .x1,.ret]
  unless sign .le && !sign .lt && !sign .ge && pick .gt && !pick .lt && odd .orr && !odd .eor do
    throwError "signed word, conditional maximum or nonzero OR division guard is wrong"
  for w in [Arm64Width.w32,.w64] do
    let div : Array Arm64Insn := #[.alu .sdiv w .x0 .x0 .x1,.ret]
    let bounded := fun (iv : Interval) (tn : Tnum) =>
      arm64_certify {p with bounds := fun i => if i == 1 then (iv,tn) else (.full,.unknown)} [] div
    unless bounded (.range 1 127) .unknown && bounded .full ⟨1,0xfffffffc⟩ do
      throwError "scalar division bounds rejected"
    if bounded (.singleton (width w).mask64) .unknown ||
        bounded (.singleton (if w == .w32 then 0x100000000 else 0)) .unknown then
      throwError "accepted possible signed division fault"
  logInfo "Universal branch, frame, division and register checks passed"

-- Bit operations on zero, one, the sign bits and asymmetric byte patterns.
run_cmd do
  for (w,x,rev,rev16,rbit,clz) in ([
      (.w32,0,0,0,0,32),(.w32,1,0x01000000,0x100,0x80000000,31),(.w32,0x80000000,0x80,0x00800000,1,0),
      (.w32,0x01020304,0x04030201,0x02010403,0x20c04080,7),(.w32,0xffffffff01020304,0x04030201,0x02010403,0x20c04080,7),
      (.w64,0,0,0,0,64),(.w64,1,0x0100000000000000,0x100,0x8000000000000000,63),(.w64,0x80000000,0x8000000000,0x00800000,0x100000000,32),
      (.w64,0x0102030405060708,0x0807060504030201,0x0201040306050807,0x10e060a020c04080,7),
      (.w64,0xffffffffffffffff,0xffffffffffffffff,0xffffffffffffffff,0xffffffffffffffff,0)] :
      List (Arm64Width × X × X × X × X × X)) do
    unless bitResult .rev w x == rev && bitResult .rev16 w x == rev16 && bitResult .rbit w x == rbit &&
        bitResult .clz w x == clz do throwError "bit operation semantics differ at {x}"
  for (x,n) in ([(0,0),(1,1),(0x80000000,1),(0x0102030405060708,13),(0xffffffffffffffff,64)] : List (X × Nat)) do
    unless vec8Result .addv (vec8Result .cnt (x.zeroExtend 128)) == BitVec.ofNat 128 n do
      throwError "population count semantics differ at {x}"

-- A slice whose base and count arrive on the caller stack, in x9 and x10.
open Lean in
run_cmd do
  let p : Arm64Policy := {stackBytes := 32, args := [(0,8),(8,8)], slices := [⟨.stack 0,.stack 8,4,false,false,false⟩]}
  let rw : Arm64Policy := {p with slices := [⟨.stack 0,.stack 8,4,true,false,false⟩]}
  let load := fun (r : Arm64Reg) (k : BitVec 12) => Arm64Insn.mem (.ldr .w64) r .sp (.scaled k)
  let use := fun (c : Arm64Cond) (op : Access) => #[Arm64Insn.cmp .w64 .x2 .x10,.bCond c 2,.b 3,
    .addShift .w64 .x16 .x9 .x2 2,.mem op .x0 .x16 (.scaled 0)]
  let direct := fun (q : Arm64Policy) (c : Arm64Cond) (op : Access) =>
    arm64_certify q [] (#[load .x9 0,load .x10 1] ++ use c op ++ #[.ret])
  unless direct p .lo (.ldr .w32) && direct rw .lo (.str .w32) do throwError "stack slice rejected"
  if direct p .ls (.ldr .w32) || direct rw .hi (.ldr .w32) then throwError "accepted an out-of-bounds stack slice"
  if direct p .lo (.str .w32) then throwError "accepted a write through a read-only stack slice"
  if direct p .lo (.ldr .w64) then throwError "accepted an access past the last stack slice element"
  if arm64_certify p [] (#[load .x9 0,load .x10 0] ++ use .lo (.ldr .w32) ++ #[.ret]) then
    throwError "accepted a stack slice pointer as its count"
  if arm64_certify {p with args := [(0,8)]} [] (#[load .x9 0,load .x10 1] ++ use .lo (.ldr .w32) ++ #[.ret]) then
    throwError "accepted a load past the caller arguments"
  -- Spill both words, clobber the registers, damage the frame and reload.
  let spilled := fun (q : Arm64Policy) (op : Access) (damage : Array Arm64Insn) (from_ : BitVec 12) =>
    let down : Arm64Insn := .addImm true .w64 .sp .sp 32
    let up : Arm64Insn := .addImm false .w64 .sp .sp 32
    arm64_certify q [] (#[down,load .x9 4,load .x10 5,.mem (.str .w64) .x9 .sp (.scaled 0),.mem (.str .w64) .x10 .sp (.scaled 1),
      .movz .w64 .x9 0 0,.movz .w64 .x10 0 0] ++ damage ++ #[load .x9 from_,load .x10 1] ++ use .lo op ++ #[up,.ret])
  unless spilled p (.ldr .w32) #[] 0 && spilled rw (.str .w32) #[] 0 &&
      spilled p (.ldr .w32) #[.mem .strb .x3 .sp (.scaled 16)] 0 do throwError "spilled stack slice rejected"
  if spilled p (.str .w32) #[] 0 then throwError "accepted a write through a spilled read-only slice"
  for damage in [Arm64Insn.mem (.str .w64) .x3 .sp (.scaled 0),.mem .strb .x3 .sp (.scaled 7),
      .mem (.str .w32) .x3 .sp (.scaled 3),.mem .strh .xzr .sp (.scaled 4)] do
    if spilled p (.ldr .w32) #[damage] 0 then throwError "accepted a damaged spill slot: {repr damage}"
  if spilled p (.ldr .w32) #[] 2 then throwError "accepted an uninitialized spill slot"
  -- Apple packs two u32 arguments into one word. AAPCS64 slots do not overlap it.
  let packed : Arm64Policy := {stackBytes := 0, args := [(0,4),(4,4),(8,1),(9,1),(10,2)]}
  for (good,i) in ([(true,.mem (.ldr .w32) .x0 .sp (.scaled 1)),(true,.mem .ldrsw .x0 .sp (.scaled 1)),
      (true,.mem .ldrb .x0 .sp (.scaled 9)),(true,.mem .ldrsb .x0 .sp (.scaled 9)),(true,.mem .ldrh .x0 .sp (.scaled 5)),
      (false,.mem (.ldr .w32) .x0 .sp (.scaled 2)),(false,.mem (.ldr .w64) .x0 .sp (.scaled 0)),
      (false,.mem .ldrh .x0 .sp (.scaled 4)),(false,.mem .ldrb .x0 .sp (.scaled 12)),
      (false,.mem (.str .w32) .x0 .sp (.scaled 1))] : List (Bool × Arm64Insn)) do
    unless arm64_certify packed [] #[i,.ret] == good do throwError "packed caller argument: {repr i}"
  logInfo "Caller stack slices, spill slots and packed arguments passed"

-- A call grants the callee at most what the caller holds. The callee is then
-- checked against its own parameters, so a write still needs its own `mut`.
open Lean in
run_cmd do
  let read : Arm64Insn := .mem (.ldr .w32) .x4 .x0 (.scaled 0)
  let write : Arm64Insn := .mem (.str .w32) .xzr .x0 (.scaled 0)
  let certify := fun (own : List Slice × List PtrGrant) (asks : List Slice × List PtrGrant) (args : List Arm64Insn) (op : Arm64Insn) =>
    let caller := #[Arm64Insn.stp .x29 .x30] ++ args.toArray ++ #[.bl "g",.ldp .x29 .x30,.ret]
    let body := #[Arm64Insn.cmpImm .w64 .x1 0,.bCond .hi 2,.ret,op,.ret]
    let g : ProcGrant := {
      name := "g", exported := false, stackBytes := 0, slices := asks.1, ptrs := asks.2,
      start := caller.size, stop := caller.size+body.size}
    arm64_certify {name := "f", stackBytes := 16, slices := own.1, ptrs := own.2, stop := caller.size, targets := [g]} [] (caller ++ body)
  let slice := fun (w : Bool) => ([Slice.mk (.reg .x0) (.reg .x1) 4 w false false],([] : List PtrGrant))
  let ptr := fun (w : Bool) => (([] : List Slice),[PtrGrant.mk (.reg .x0) 4 w false])
  for (kind,grant) in [("slice",slice),("ptr",ptr)] do
    for (own,asks,op,good) in [(false,false,read,true),(true,false,read,true),(true,true,read,true),(true,true,write,true),
        (false,true,read,false),(false,true,write,false),(true,false,write,false),(false,false,write,false)] do
      unless certify (grant own) (grant asks) [] op == good do
        throwError "{kind}: caller mut {own}, callee mut {asks}, {repr op}: expected {good}"
  -- Stride and extent stay exact, and only equal words forward a grant.
  if certify (slice true) ([⟨.reg .x0,.reg .x1,8,false,false,false⟩],[]) [] read || certify (ptr true) ([],[⟨.reg .x0,8,false,false⟩]) [] read ||
      certify (slice true) (slice false) [.addImm false .w64 .x1 .x1 1] read then
    throwError "a downgraded grant changed its extent"
  -- One writable slice may serve two readers, but not a reader and a writer.
  let twice := fun (v w : Bool) => certify (slice true) ([⟨.reg .x0,.reg .x1,4,v,false,false⟩,⟨.reg .x2,.reg .x3,4,w,false,false⟩],[])
    [.mov .w64 .x2 .x0,.mov .w64 .x3 .x1] read
  unless twice false false && !twice true false && !twice false true && !twice true true do
    throwError "aliased arguments of a call"
  logInfo "Call grants: a read-only parameter takes a writable argument, never the other way round"

-- What a guard, a select or a second name teaches about a word. Every accepted
-- body stands next to the smallest change that makes it unsafe.
open Lean in
run_cmd do
  let bytes : List Slice := [⟨.reg .x0,.reg .x1,1,false,false,false⟩]
  let four : List PtrGrant := [⟨.reg .x0,4,false,false⟩]
  let load := fun (m : R) => Arm64Insn.mem .ldrb .x9 .x0 (.index m false)
  -- The body goes on only when the condition holds. Otherwise it returns.
  let needs := fun (c : Arm64Cond) => [Arm64Insn.bCond c 2,.ret]
  let small := fun (m : R) => [Arm64Insn.cmpImm .w64 m 4] ++ needs .lo
  let certify := fun (slices : List Slice) (ptrs : List PtrGrant) (body : List Arm64Insn) =>
    arm64_certify {name := "f", stackBytes := 0, slices, ptrs} [] (body ++ [Arm64Insn.ret]).toArray
  let sum : Arm64Insn := .addShift .w64 .x8 .x2 .x3 0
  let next : Arm64Insn := .addImm false .w64 .x8 .x2 1
  let one : Arm64Insn := .movz .w64 .x3 1 0
  let pick := fun (c : Arm64Cond) (n m : R) (op : Alu) =>
    [one,.cmp .w64 .x1 .x3,.csel .w64 .x4 n m c,.alu op .w64 .x0 .x0 .x4]
  let checks : List (String × Bool × Bool) := [
    ("sum below a constant",certify [] four ([sum,.cmpImm .w64 .x8 4] ++ needs .lo ++ [load .x8]),true),
    ("sum up to a constant",certify [] four ([sum,.cmpImm .w64 .x8 4] ++ needs .ls ++ [load .x8]),false),
    ("possibly wrapped index",certify bytes [] ([next,.cmp .w64 .x8 .x1] ++ needs .lo ++ [load .x8]),true),
    ("operand of a wrapped index",certify bytes [] ([next,.cmp .w64 .x8 .x1] ++ needs .lo ++ [load .x2]),false),
    ("divide by a positive word",certify [] [] ([.cmpImm .w64 .x1 0] ++ needs .gt ++ [.alu .sdiv .w64 .x0 .x0 .x1]),true),
    ("divide by a positive W word",certify [] [] ([.mov .w32 .x1 .x1,.cmpImm .w64 .x1 0] ++ needs .gt ++
      [.alu .sdiv .w64 .x0 .x0 .x1]),true),
    ("divide by zero or more",certify [] [] ([.cmpImm .w64 .x1 0] ++ needs .ge ++ [.alu .sdiv .w64 .x0 .x0 .x1]),false),
    ("divide by a negative word",certify [] [] ([.cmpImm .w64 .x1 0] ++ needs .lt ++ [.alu .sdiv .w64 .x0 .x0 .x1]),false),
    ("divide by an unsigned maximum",certify [] [] (pick .hi .x1 .x3 .udiv),true),
    ("unsigned maximum of the other order",certify [] [] (pick .hi .x3 .x1 .udiv),false),
    ("divide by an unsigned minimum",certify [] [] (pick .lo .x1 .x3 .udiv),false),
    ("minus one is an unsigned maximum",certify [] [] (pick .hi .x1 .x3 .sdiv),false),
    ("signed divide by a signed maximum",certify [] [] (pick .gt .x1 .x3 .sdiv),true),
    ("signed divide by a signed minimum",certify [] [] (pick .lt .x1 .x3 .sdiv),false),
    ("divide by a bounded sum",certify [] [] ([.cmpImm .w64 .x1 455] ++ needs .ls ++
      [.addImm false .w64 .x2 .x1 38,.alu .udiv .w64 .x0 .x0 .x2]),true),
    ("divide by a sum that may wrap",certify [] [] [.addImm false .w64 .x2 .x1 38,.alu .udiv .w64 .x0 .x0 .x2],false),
    ("W divide by a nonzero W word",certify [] [] [.madd true .w32 .x2 .x1 .x1 .x0,.cbnz .w64 .x2 2,.ret,
      .alu .udiv .w32 .x0 .x0 .x2],true),
    ("W divide by a nonzero X word",certify [] [] [.madd true .w64 .x2 .x1 .x1 .x0,.cbnz .w64 .x2 2,.ret,
      .alu .udiv .w32 .x0 .x0 .x2],false),
    ("two bounded parts of an index",certify bytes [] (small .x2 ++ small .x3 ++ [.cmpImm .w64 .x1 7] ++ needs .hs ++
      [sum,load .x8]),true),
    ("two bounded parts past the end",certify bytes [] (small .x2 ++ small .x3 ++ [.cmpImm .w64 .x1 6] ++ needs .hs ++
      [sum,load .x8]),false),
    ("sum computed again after its guard",certify bytes [] (small .x2 ++ small .x3 ++ [sum,.cmp .w64 .x8 .x1] ++ needs .lo ++
      [.addShift .w64 .x7 .x2 .x3 0,load .x7]),true),
    ("another sum after that guard",certify bytes [] (small .x2 ++ small .x3 ++ [sum,.cmp .w64 .x8 .x1] ++ needs .lo ++
      [.addShift .w64 .x7 .x2 .x2 0,load .x7]),false)]
  for (name,got,good) in checks do
    unless got == good do throwError m!"{name}: expected {good}"
  -- Only a floor strictly above a ceiling rules a state out.
  let g := Sym.ghost (ghostAt 0 0)
  let between := fun (lo hi : Nat) => infeasible [⟨.const lo,g,0⟩,⟨g,.const hi,0⟩]
  unless between 2 1 && !between 1 1 && !between 0 1 && !infeasible [] do throwError "infeasible states"
  logInfo m!"Bounds of guards, selects and sums: {checks.length} bodies decided as expected"

example := @arm64_const_time_sound
example := @arm64_checkObject_const_time_sound
example := @checkArm64ObjectStatus_const_time
example := @decode_crypto2
example := @decode_crypto3
example := @decode_carry
example := @decode_q_scaled
example := @decode_q_index
example := @decode_neon
example := @decode_extractV
#print axioms decode_shiftV

-- A one-byte change in the extent or a permission downgrade must be
-- visible to the machine checker, independently of source diagnostics.
private def qAccess (write mutable : Bool) (size : Nat) (index : Bool) :=
  let policy : Arm64Policy := {stackBytes := 0, ptrs := [⟨.reg .x0,size,mutable,false⟩]}
  let off := if index then Offset.index .x1 false else Offset.scaled 1
  arm64_certify policy [] #[.movz .w64 .x1 16 0,
    if write then .strQ .v0 .x0 off else .ldrQ .v0 .x0 off, .ret]

theorem q_bounds_and_permission :
    ∀ idx, qAccess false false 32 idx = true ∧ qAccess true true 32 idx = true ∧
      qAccess false false 31 idx = false ∧ qAccess true true 31 idx = false ∧
      qAccess true false 32 idx = false := by decide +kernel

#guard neonResult .tbl2 .b16 0 0x42 0x20100f00 0x53 == 0x42424242424242424242424200530042
#guard neonResult .sqrdmulh .h8 0 0x8000 0x8000 == 0x7fff
#guard neonResult .usdot .b16 1 0xff 0xff == 0xffffff02
#guard neonResult .umlsl .b8 0 0x01 0x02 == 0xfffe
#guard neonResult .smlal .h4 0 0xffff 0x02 == 0xfffffffe
#guard shiftVResult .sqrshrun 0 0x7fff0040ffff 9 == 0xff0100
#guard shiftVResult .sqrshrun2 0xabcd 0x0040 9 == (1 <<< 64) + 0xabcd
#guard shiftVResult .uxtl 0 0xff80 8 == 0xff0080
#guard shiftVResult (.lane .shl false) 0 0xffff00000000000080ff 9 == 0xfe
#guard shiftVResult (.lane .ushr true) 0 0xffffffffffffffff 64 == 0
#guard shiftVResult (.lane .sshr true) 0 0x80007fff 16 == 0xffff0000
#guard shiftVResult (.lane .sli true) 0x12345678 0xdeadbeef 44 == 0xdbeef678
#guard shiftVResult (.lane .sri true) 0x12345678 0xdeadbeef 44 == 0x12345dea
-- ChaCha20 ROTL12 combines the high 20 bits of SHL with the low 12 of SRI.
#guard (let x : Q := 0x12345678deadbeef
        let d := shiftVResult (.lane .shl true) 0 x 44
        shiftVResult (.lane .sri true) d x 44) == 0x45678123dbeefdea
#guard !((VShift.lane .shl false).valid 64)
#guard !((VShift.lane .ushr true).valid 7)
#guard extractResult true (1 <<< 120) 2 15 == 0x201

private def secret : Arm64Policy := {stackBytes := 32, privMask := 1}
private def selectSecret : Array Arm64Insn :=
  #[.cmpImm .w64 .x0 0,.csel .w64 .x2 .x0 .x1 .eq,.ret]
private def spillSecret (wipe : Array Arm64Insn) : Array Arm64Insn :=
  #[.addImm true .w64 .sp .sp 16,.mem (.str .w64) .x0 .sp (.scaled 0)] ++ wipe ++
    #[.addImm false .w64 .sp .sp 16,.ret]

#guard arm64_certify secret [] selectSecret
#guard arm64_certify secret [] (spillSecret #[.mem (.str .w64) .xzr .sp (.scaled 0)])
#guard arm64_certify secret [] (spillSecret #[.movz .w64 .x2 0 0,.mem (.str .w64) .x2 .sp (.scaled 0)])
#guard !checkArm64ConstTime secret (spillSecret #[.movz .w64 .x2 0 0,.mov .w64 .x2 .x1,
  .mem (.str .w64) .x2 .sp (.scaled 0)])
#guard !checkArm64ConstTime secret (spillSecret #[])
#guard !checkArm64ConstTime secret (spillSecret #[.mem (.str .w32) .xzr .sp (.scaled 0)])
#guard !checkArm64ConstTime secret (spillSecret #[.mem (.str .w64) .x2 .sp (.scaled 0)])
#guard !checkArm64ConstTime secret (spillSecret #[.mem (.ldr .w64) .x2 .sp (.scaled 0),
  .mem (.str .w64) .xzr .sp (.scaled 0),.cbnz .w64 .x2 1])
#guard !checkArm64ConstTime secret (spillSecret #[.cbz .w64 .x1 2,.mem (.str .w64) .xzr .sp (.scaled 0)])
#guard !checkArm64ConstTime secret #[.stp .x0 .x1,.ldp .x2 .x3,.ret]
#guard !checkArm64ConstTime secret #[.cmp .w64 .x0 .x1,.bCond .eq 1,.ret]
#guard !checkArm64ConstTime secret #[.cbz .w64 .x0 1,.ret]
#guard !checkArm64ConstTime secret #[.cbnz .w32 .x0 1,.ret]
#guard !checkArm64ConstTime secret #[.mem .ldrb .x2 .x1 (.index .x0 false),.ret]
#guard !checkArm64ConstTime secret #[.mem .strb .x1 .x0 (.scaled 0),.ret]
#guard !checkArm64ConstTime secret #[.alu .udiv .w64 .x2 .x0 .x1,.ret]
#guard !checkArm64ConstTime secret #[.alu .sdiv .w32 .x2 .x1 .x0,.ret]
#guard !checkArm64ConstTime secret #[.carry .adds .x3 .x0 .x1,.carry .adcs .x4 .x1 .x2,.bCond .hs 1,.ret]
#guard !checkArm64ConstTime secret #[.cmpImm .w64 .x0 0,.csel .w64 .x3 .x1 .x2 .eq,.cbz .w64 .x3 1,.ret]
#guard !checkArm64ConstTime secret #[.mov .w64 .x30 .x0,.ret]
#guard !checkArm64ConstTime {secret with privMask := 2^32}
  #[.crypto2 .aese .v0 .v1,.fromF .w64 .x2 .v0,.cbz .w64 .x2 1,.ret]
#guard checkArm64ConstTime {secret with privMask := 2^32}
  #[.crypto3 .pmull .v0 .v1 .v2,.fromF .w64 .x2 .v0,.cbz .w64 .x2 1,.ret]
#guard !checkArm64ConstTime {secret with privMask := 2^33}
  #[.crypto3 .pmull2 .v0 .v1 .v2,.fromF .w64 .x2 .v0,.cbz .w64 .x2 1,.ret]
#guard !checkArm64ConstTime {secret with ptrs := [⟨.reg .x0,16,false,false⟩]}
  #[.ldrQ .v1 .x0 (.scaled 0),.fromF .w64 .x2 .v1,.cbz .w64 .x2 1,.ret]
#guard checkArm64ConstTime secret #[.alu .udiv .w64 .x0 .x1 .x2,.cbz .w64 .x0 1,.ret]
#guard checkArm64ConstTime secret #[.cbnz .w64 .x1 0,.ret]
#guard !checkArm64ConstTime secret #[.cbz .w64 .x1 2,.mov .w64 .x1 .x0,.b (-2)]
#guard checkArm64ConstTime secret (spillSecret #[.cbnz .w64 .x1 (-1),.mem (.str .w64) .xzr .sp (.scaled 0)])
#guard !checkArm64ConstTime secret #[.bl "unsummarized",.ret]

-- Both slice bases are public. Only a public index can address either
-- secret grant. The same rule applies when the grant is a fixed-size pointer.
private def secretSlices : Arm64Policy :=
  {secret with privMask := 5, slices := [⟨.reg .x0,.reg .x1,1,false,false,false⟩,⟨.reg .x2,.reg .x3,1,true,false,false⟩]}
private def copyByte (off : Offset) : Array Arm64Insn :=
  #[.cbz .w64 .x1 5,.cbz .w64 .x3 4,.movz .w64 .x4 0 0,
    .mem .ldrb .x5 .x0 off,.mem .strb .x5 .x2 off,.ret]
#guard arm64_certify secretSlices [] (copyByte (.scaled 0))
#guard arm64_certify secretSlices [] (copyByte (.index .x4 false))
private def secretBuffer : Arm64Policy :=
  {secret with privMask := 3, ptrs := [⟨.reg .x0,256,true,false⟩]}
private def indexedStore : Array Arm64Insn :=
  #[.extend .uxtb .x3 .x1,.mem .ldrb .x4 .x0 (.scaled 0),.mem .strb .x4 .x0 (.index .x3 false),.ret]
#guard arm64_certify {secretBuffer with privMask := 1} [] indexedStore
#guard !arm64_certify secretBuffer [] indexedStore
#guard !arm64_certify secretBuffer [] #[.mem .ldrb .x4 .x0 (.scaled 0),.cbnz .w64 .x4 1,.ret]
#guard !arm64_certify secretBuffer [] #[.movz .w64 .x3 7 0,.alu .udiv .w64 .x2 .x1 .x3,.ret]
#guard !arm64_certify secret [] (spillSecret #[])
-- Writing through a copy of SP cannot hide a private spill as heap output.
#guard !arm64_certify secret [] #[.addImm true .w64 .sp .sp 16,.addImm false .w64 .x1 .sp 0,
  .mem (.str .w64) .x0 .x1 (.scaled 0),.addImm false .w64 .sp .sp 16,.ret]

private def ctWire (tag : UInt8) (mask : List UInt8) : ByteArray :=
  "A6P1".toUTF8 ++ ⟨(tag :: [1,0,102,0,0,0,0,0,0] ++ mask).toArray⟩

open Lean in
run_cmd do
  let add := Arm64Insn.addImm false .w64 .x1 .x0 0
  let lo := Arm64Insn.addLo12 .x1 .x0 "data"
  unless encodeArm64 add == encodeArm64 lo && relocation add != relocation lo &&
      checkedEncoding add && checkedEncoding lo && checkedEncoding (.adrp .x0 "data") do
    throwError "ADD and its relocated spelling must be distinguished by metadata"
  unless encodeArm64 (.bl "f") == encodeArm64 (.bl "g") && relocation (.bl "f") != relocation (.bl "g") &&
      checkedEncoding (.bl "f") && checkedEncoding (.bl "g") do
    throwError "call target missing from encoding check"
  if checkedEncoding (.carry .subs .xzr .x0 .x1) then throwError "noncanonical CMP alias"
  unless decodeArm64Word (encodeArm64 (.cmp .w64 .x0 .x1)) matches some (.cmp .w64 .x0 .x1) do
    throwError "SUBS XZR must keep the CMP bounds refinement"
  for nz in [false,true] do
    for bit in [:64] do
      let i := Arm64Insn.tb nz .x0 (BitVec.ofNat 6 bit) 1
      let some j := decodeArm64Word (encodeArm64 i) | throwError "missing test-bit branch"
      if checkArm64ConstTime secret #[j,.ret] || !checkArm64ConstTime {secret with privMask := 2} #[j,.ret] then
        throwError "test-bit branch flow mismatch"
  for tag in [(0 : UInt8),1] do
    let some (f,legacy) := decodeArm64Policy (ctWire tag []) | throwError "legacy wire"
    let some (_,ct) := decodeArm64Policy (ctWire (tag+128) [1,0,0,0,0,0,0,0]) | throwError "CT wire"
    if legacy.requiresCT || ct.privMask != 1 || !ct.requiresCT then throwError "policy opt-in"
    if (decodeArm64Policy (ctWire (tag+128) [])).isSome then throwError "missing bitmap accepted"
    for (code,expect) in [(selectSecret,true),(#[.cbz .w64 .x0 1,.ret],false)] do
      let o : ObjectSpec := {code,symbols := [⟨"f",true,1,0,4*code.size⟩]}
      let some bytes := canonical f o | throwError "invalid CT object"
      unless arm64_checkObject f legacy [] o bytes && arm64_checkObject f ct [] o bytes == expect do
        throwError "CT policy did not reach {repr f}"
  logInfo "Constant-time branches, addresses, divisions, spills and object policy checks passed"

#print axioms arm64_bounded_fuel_terminates
#print axioms arm64_bounded_module_terminates
#print axioms arm64_bounded_calls_acyclic
#print axioms arm64_bounded_object_acyclic
#print axioms arm64_bounded_export_terminates
#print axioms arm64_export_safe_concurrent
#print axioms checkArm64ObjectStatus_guarantees
#print axioms Arm64ConcurrentSafe.no_fault

open Lean in
run_cmd do
  let grant := fun (name : String) (stackBytes : Nat) (exported : Bool) =>
    ({name,stackBytes,exported,slices := [],ptrs := [],
      fuelReg := if exported then some .x0 else none} : ProcGrant)
  let p : Arm64Policy := {stackBytes := 32,targets :=
    [grant "root" 32 true,grant "leaf" 0 false,grant "middle" 16 false]}
  let code : Array Arm64Insn := #[.mov .w64 .x15 .x0,.stp .x29 .x30,.bl "middle",.ldp .x29 .x30,.ret,
    .stp .x29 .x30,.bl "leaf",.ldp .x29 .x30,.ret,.mov .w64 .x1 .x0,.ret]
  let obj : ObjectSpec := {code,symbols := [⟨"middle",false,1,20,16⟩,⟨"leaf",false,1,36,8⟩,⟨"root",true,1,0,20⟩]}
  let some root := (policies p obj).head? | throwError "missing bounded root"
  -- An unreachable backward edge is still forbidden in a helper. A
  -- procedure outside the bounded closure may loop and use X15.
  let back := (code.set! 9 .ret).set! 10 (.b (-1))
  if checkArm64ModuleFuel root back then throwError "accepted backward branch after RET"
  let unrelated := ((code.set! 2 (.bl "leaf")).set! 5 (.mov .w64 .x15 .x1)).set! 6 (.b 0)
  unless checkArm64ModuleFuel root unrelated do throwError "meter leaked to unrelated code"
  if checkArm64ModuleFuel root (unrelated.set! 6 (.bl "middle")) then
    throwError "accepted a cycle outside the bounded closure"
  let array : Arm64Policy := {stackBytes := 16,stop := 5,fuelReg := some .x0,arrays := [(0,8)]}
  let fill : Array Arm64Insn := #[.mov .w64 .x15 .x0,.addImm true .w64 .sp .sp 16,
    .mem (.str .w64) .xzr .sp (.scaled 0),.addImm false .w64 .sp .sp 16,.ret]
  unless checkModuleProc array [] fill && !checkModuleProc array [] (fill.set! 2 (.mov .w64 .x1 .x0)) do
    throwError "bounded zero initialization must follow the initial fuel move"
  for f in [Format.elf,.macho] do
    for target in ["leaf","middle"] do
      let o := {obj with code := code.set! 2 (.bl target)}
      let some bytes := canonical f o | throwError "invalid bounded object"
      unless arm64_checkObject f p [] o bytes do throwError "rejected bounded call to {target}"
    for (pc,bad) in ([(9,.b 0),(9,.b (-1)),(9,.brk 1),(9,.mov .w32 .x15 .x0),
        (9,.bl "middle"),(6,.bl "middle"),(6,.bl "root"),(6,.bl "external")] : List (Nat × Arm64Insn)) do
      let symbols := if bad = .bl "external" then obj.symbols ++ [⟨"external",true,0,0,0⟩] else obj.symbols
      let o := {obj with symbols,code := code.set! pc bad}
      if checkArm64ModuleFuel root o.code then throwError "accepted bounded call mutation {repr bad}"
      let some bytes := canonical f o | throwError "invalid {repr f} fixture for {repr bad}"
      if arm64_checkObject f p [] o bytes then throwError "accepted bad {repr f} call"
    logInfo m!"{repr f}: bounded direct and chained calls passed, loop/backedge/trap/X15/cycles/external rejected"
  -- Indirect calls, invalid BR XZR and UDF remain outside the certified subset.
  -- Unguarded BR X0 is decoded but rejected by the safety checker.
  for word in [0xd63f0000,0xd61f03e0,0] do
    if (decodeArm64Word word).isSome then throwError "accepted BLR, BR XZR or UDF"
  unless decodeArm64Word (encodeArm64 (.adr .x16 12)) == some (.adr .x16 12) &&
      decodeArm64Word (encodeArm64 (.br .x16)) == some (.br .x16) &&
      encodeArm64 (.adr .x16 12) == 0x10000070 &&
      encodeArm64 (.br .x16) == 0xd61f0200 do
    throwError "ADR/BR encoding mismatch"
  let jtCode : Array Arm64Insn := #[
    .cmpImm .w64 .x0 4, .bCond .hs 16, .adr .x16 12, .addShift .w64 .x16 .x16 .x0 2, .br .x16,
    .b 4, .b 5, .b 6, .b 7,
    .movz .w64 .x0 10 0, .ret,
    .movz .w64 .x0 20 0, .ret,
    .movz .w64 .x0 30 0, .ret,
    .movz .w64 .x0 40 0, .ret,
    .movz .w64 .x0 99 0, .ret]
  let jtPol : Arm64Policy := {stackBytes := 0, stop := jtCode.size}
  unless arm64_certify jtPol [] jtCode &&
      !arm64_certify jtPol [] #[.br .x0, .ret] &&
      !arm64_certify jtPol [] (jtCode.set! 1 (.bCond .hi 16)) &&
      checkArm64ConstTime {jtPol with privMask := 2} jtCode &&
      !checkArm64ConstTime {jtPol with privMask := 1} jtCode do
    throwError "ARM64 jump table safety or CT check failed"
  let jtFuel : Array Arm64Insn := #[
    .mov .w64 .x15 .x1,
    .cmpImm .w64 .x0 4, .bCond .hs 16, .adr .x16 12, .addShift .w64 .x16 .x16 .x0 2, .br .x16,
    .b 4, .b 5, .b 6, .b 7,
    .movz .w64 .x0 10 0, .ret,
    .movz .w64 .x0 20 0, .ret,
    .movz .w64 .x0 30 0, .ret,
    .movz .w64 .x0 40 0, .ret,
    .movz .w64 .x0 99 0, .ret]
  unless arm64_certify {stackBytes := 0, stop := jtFuel.size, fuelReg := some .x1} [] jtFuel do
    throwError "ARM64 jump table fuel check failed"
  logInfo "ARM64 jump table (ADR/BR safety, fuel, CT, CFG-TV) and BLR/BR XZR/UDF rejection passed"

private def fuelLoop : Array Arm64Insn :=
  #[.mov .w64 .x15 .x2,.cbz .w64 .x15 4,.addImm true .w64 .x15 .x15 1,
    .mov .w64 .x3 .x2,.b (-3),.movz .w64 .x0 0 0,.ret]

private def sharedWire (flags : UInt8) (extra : List UInt8) :=
  "A6P1".toUTF8 ++ ⟨(flags :: [1,0,102,0,0,0,0,1,0,1,8,0,0] ++ extra).toArray⟩

open Lean in
run_cmd do
  for tag in [(0 : UInt8),1] do
    let some (f,p) := decodeArm64Policy (ctWire (tag+64) [2]) | throwError "fuel register"
    let some (_,legacy) := decodeArm64Policy (ctWire tag []) | throwError "legacy policy"
    for extra in [[],[8],[255],[2,0]] do
      if (decodeArm64Policy (ctWire (tag+64) extra)).isSome then throwError "invalid fuel tag"
    let check := fun (code : Array Arm64Insn) => Id.run do
      let some decoded := code.mapM (fun i => decodeArm64Word (encodeArm64 i)) | return false
      let o : ObjectSpec := {code := decoded,symbols := [⟨"f",true,1,0,4*code.size⟩]}
      let some bytes := canonical f o | return false
      return arm64_checkObject f p [] o bytes
    unless check fuelLoop && arm64_certify legacy [] #[.b 0] do throwError "bounded opt-in"
    for (pc,bad) in ([(0,.mov .w64 .x15 .x3),(1,.cbz .w32 .x15 4),
        (1,.cbz .w64 .x15 1),(2,.mov .w64 .x3 .x3),(2,.addImm false .w64 .x15 .x15 1),
        (3,.mov .w32 .x15 .x2),(3,.brk 1),(4,.b (-2)),(4,.b (-4)),(4,.b 0),
        (5,.movz .w64 .x0 1 0)] : List (Nat × Arm64Insn)) do
      if check (fuelLoop.set! pc bad) then throwError "accepted fuel mutation at {pc}: {repr bad}"
    if checkArm64Fuel p (fuelLoop.set! 3 (.bl "f")) ||
       checkArm64Fuel p (fuelLoop.set! 3 (.ldp .x4 .x15)) ||
       checkArm64Fuel p (fuelLoop.set! 3 (.mem (.ldr .w32) .x15 .x4 (.scaled 0))) then
      throwError "accepted call or implicit fuel clobber"
    let some (_,v) := decodeArm64Policy (sharedWire (tag+32) [1]) | throwError "volatile grant"
    for extra in [[],[0],[2],[1,0]] do
      if (decodeArm64Policy (sharedWire (tag+32) extra)).isSome then throwError "invalid volatile flag"
    let some (_,both) := decodeArm64Policy (sharedWire (tag+224) [2,1,4,0,0,0,0,0,0,0])
      | throwError "combined policy"
    unless both.requiresCT && both.privMask == 4 && both.fuelReg == some .x2 &&
        both.slices == v.slices do throwError "policy extensions interfered"
    if (decodeArm64Policy (sharedWire (tag+96) [1,1])).isSome then throwError "slice length as fuel"
    let e : State := {sp := 4096, x := fun r => if r == .x0 then 8192 else 1}
    let changed := (e.refresh (v.shared e) (fun _ => 7)).refresh (v.shared e) (fun _ => 9)
    unless changed.bytes 8192 == 9 && changed.bytes 8199 == 9 && changed.bytes 8200 == 0 &&
        changed.bytes 4095 == 0 && changed.x .x0 == 8192 do throwError "volatile byte extent"
    let loads : Array Arm64Insn := #[.cbz .w64 .x1 3,.mem (.ldr .w64) .x3 .x0 (.scaled 0),
      .mem (.ldr .w64) .x4 .x0 (.scaled 0),.ret]
    unless arm64_certify v [] loads && !arm64_certify v [] (loads.set! 2 (.mem .strb .x4 .x0 (.scaled 0))) do
      throwError "volatile read-only permission"
    -- Two consecutive loads can observe different bytes. A bound checked
    -- on the first value cannot justify indexing with the reloaded value.
    let r : Region := ⟨8192,8,false,false,true,fun _ => 0,[],0⟩
    let im : Image := {code := loads,stackLo := 2048,stackHi := 4096,regions := [r]}
    let .next a := ConcurrentStep im (v.shared e) {e with pc := 4} (fun _ => 7)
      | throwError "first shared load"
    let .next b := ConcurrentStep im (v.shared e) a (fun _ => 9)
      | throwError "second shared load"
    unless b.x .x3 == 0x0707070707070707 && b.x .x4 == 0x0909090909090909 do
      throwError "consecutive loads did not observe independent bytes"
    let stale : Array Arm64Insn := #[.cbz .w64 .x1 6,.mem (.ldr .w64) .x3 .x0 (.scaled 0),
      .cmp .w64 .x3 .x1,.bCond .hs 3,.mem (.ldr .w64) .x3 .x0 (.scaled 0),
      .mem (.ldr .w64) .x4 .x0 (.index .x3 true),.ret]
    unless !arm64_certify v [] stale && arm64_certify v [] (stale.set! 4 (.mov .w64 .x3 .x3)) do
      throwError "reused a stale volatile bound"
  logInfo "ARM64 bounded loops, volatile bytes, permissions and malformed A6P1 policies passed"

-- `guarded_u32` MMU guard-page slice contract (positive, negative, borrow, hermetic & A6P1 wire).
open Lean in
run_cmd do
  let mkGuarded := fun (stride : Nat) (wr gd : Bool) =>
    ({ stackBytes := 16, slices := [⟨.reg .x0, .reg .x1, stride, wr, false, gd⟩] } : Arm64Policy)
  -- Zero bounds checks (no cmp, no b.hs): w-reg zero-extension suffices for load & store!
  let loadU32 : Array Arm64Insn := #[.mov .w32 .x2 .x2, .mem (.ldr .w64) .x0 .x0 (.index .x2 true), .ret]
  let storeU32 : Array Arm64Insn := #[.mov .w32 .x2 .x2, .mem (.str .w64) .x3 .x0 (.index .x2 true), .ret]
  let addLoadU32 : Array Arm64Insn := #[.mov .w32 .x2 .x2, .addShift .w64 .x4 .x0 .x2 3, .mem (.ldr .w64) .x0 .x4 (.scaled 0), .ret]
  unless arm64_certify (mkGuarded 8 false true) [] loadU32 &&
      arm64_certify (mkGuarded 8 true true) [] storeU32 &&
      arm64_certify (mkGuarded 8 false true) [] addLoadU32 do
    throwError "guarded_u32 u32-indexed ARM64 load/store rejected"
  -- Negative: unbounded u64 index MUST be rejected!
  let loadU64 : Array Arm64Insn := #[.mem (.ldr .w64) .x0 .x0 (.index .x2 true), .ret]
  if arm64_certify (mkGuarded 8 false true) [] loadU64 then
    throwError "accepted unbounded u64 index into guarded_u32 slice"
  -- Negative: non-guarded slice with u32 index still requires bounds check!
  if arm64_certify (mkGuarded 8 false false) [] loadU32 then
    throwError "accepted u32 index without bounds check on non-guarded slice"
  -- Negative: write to read-only guarded_u32 slice MUST be rejected!
  if arm64_certify (mkGuarded 8 false true) [] storeU32 then
    throwError "accepted write to read-only guarded_u32 slice"
  -- Negative: negative unscaled offset could underflow below base!
  let negDisp : Array Arm64Insn := #[.mov .w32 .x2 .x2, .addShift .w64 .x4 .x0 .x2 3, .mem (.ldr .w64) .x0 .x4 (.unscaled (-8)), .ret]
  if arm64_certify (mkGuarded 8 false true) [] negDisp then
    throwError "accepted negative displacement on guarded_u32 slice"
  -- Negative: over-stride access past 2^32 * stride MUST be rejected!
  let overStride : Array Arm64Insn := #[.mov .w32 .x2 .x2, .addShift .w64 .x4 .x0 .x2 3, .mem (.ldr .w64) .x0 .x4 (.scaled 1), .ret]
  let overByte : Array Arm64Insn := #[.mov .w32 .x2 .x2, .mem (.ldr .w64) .x0 .x0 (.index .x2 false), .ret]
  if arm64_certify (mkGuarded 8 false true) [] overStride ||
      arm64_certify (mkGuarded 1 false true) [] overByte then
    throwError "accepted over-stride access past guarded_u32 zone"
  -- Negative: unguarded caller cannot satisfy guarded_u32 callee!
  let callGuarded := fun (callerGd calleeGd : Bool) =>
    let caller : Array Arm64Insn := #[.stp .x29 .x30, .bl "g", .ldp .x29 .x30, .ret]
    let g : ProcGrant := {
      name := "g", exported := false, stackBytes := 0,
      slices := [⟨.reg .x0, .reg .x1, 8, false, false, calleeGd⟩], ptrs := [],
      start := caller.size, stop := caller.size + loadU32.size }
    let f : Arm64Policy := {
      name := "f", stackBytes := 16,
      slices := [⟨.reg .x0, .reg .x1, 8, false, false, callerGd⟩],
      stop := caller.size, targets := [g] }
    arm64_certify f [] (caller ++ loadU32)
  unless callGuarded true true && !callGuarded false true do
    throwError "guarded_u32 borrow check wrong"
  -- Negative: hermetic policy rejects guarded_u32 slices.
  if checkHermetic { guest with slices := [⟨.reg .x0, .reg .x1, 8, false, false, true⟩] } closedGuest then
    throwError "hermetic policy accepted guarded_u32 slice"
  -- A6P1 wire decode: perm 2/3 valid on power-of-2 slices (1,2,4,8), rejected on bad stride or ptrs.
  let leafGuarded := fun (stride perm : UInt8) =>
    ByteArray.mk #[0x41,0x36,0x50,0x31, 0, 1,0, 0x66, 16,0,0,0, 1, 0,1, stride, perm, 0]
  unless (decodeArm64Policy (leafGuarded 8 2)).isSome && (decodeArm64Policy (leafGuarded 8 3)).isSome &&
      (decodeArm64Policy (leafGuarded 1 2)).isSome && (decodeArm64Policy (leafGuarded 4 3)).isSome &&
      (decodeArm64Policy (leafGuarded 3 2)).isNone && (decodeArm64Policy (leafGuarded 16 2)).isNone &&
      (decodeArm64Policy (leafGuarded 8 4)).isNone do
    throwError "A6P1 guarded_u32 wire validation failed"
  logInfo "ARM64 guarded_u32 positive, negative, borrow, hermetic and A6P1 wire checks passed"

/-! NIST AES Core128 block 1 through MixColumns, SHA256 abc through t=3.
    Little-endian memory is the low lane first. -/
private def aesFirst := crypto2Result .aese 0x2a179373117e3de9969f402ee2bec16b 0x3c4fcf098815f7aba6d2ae2816157e2b
#guard aesFirst == 0xeee308da04624a2cbf6a746f477f2809
#guard crypto2Result .aesmc 0 aesFirst == 0x59261aba54ae1ae0ca158697c2169f52
#guard crypto3Result .pmull 0 0x8000000000000001 3 == 0x18000000000000003
#guard crypto3Result .pmull2 0 (7 <<< 64) (3 <<< 64) == 9
private def abcd : Q := 0xa54ff53a3c6ef372bb67ae856a09e667
private def efgh : Q := 0x5be0cd191f83d9ab9b05688c510e527f
private def wk : Q := 0xe9b5dba5b5c0fbcf71374491a3ec9318
#guard crypto3Result .sha256h abcd efgh wk == 0x5d6aebcd5a6ad9adc8c347a7d550f666
#guard crypto3Result .sha256h2 efgh abcd wk == 0xfa2a462278ce7989f92939eb24e00850
#guard crypto3Result .sha256su1 (crypto2Result .sha256su0 0x61626380 0) 0 (24 <<< 96) ==
  0x600003c67da86405000f000061626380
#guard (carryResult .adds (-1) 1 false).2.c && (carryResult .adcs (-1) 0 true).1 == 0
#guard !(carryResult .subs 0 1 true).2.c && (carryResult .sbcs 0 0 false).1 == -1

/-- The M4 differential harness consumes exactly these checked objects.
    x0 is a bounded output pointer. x1 points to secret input bytes. -/
private def limbCode (sub : Bool) : Array Arm64Insn := Id.run do
  let mut code := #[]
  for j in [:4] do
    let op := if sub then (if j == 0 then Carry.subs else .sbcs) else (if j == 0 then .adds else .adcs)
    code := code ++ #[Arm64Insn.mem (.ldr .w64) .x2 .x1 (.scaled (BitVec.ofNat 12 j)),
      .mem (.ldr .w64) .x3 .x1 (.scaled (BitVec.ofNat 12 (j+4))),.carry op .x4 .x2 .x3,
      .mem (.str .w64) .x4 .x0 (.scaled (BitVec.ofNat 12 j))]
  return code.push .ret

private def kernels : List (String × Nat × Nat × Array Arm64Insn) :=
  [("mw_aes",32,16,#[.ldrQ .v0 .x1 (.scaled 0),.ldrQ .v1 .x1 (.scaled 1),
     .crypto2 .aese .v0 .v1,.crypto2 .aesmc .v0 .v0,.strQ .v0 .x0 (.scaled 0),.ret]),
   ("mw_mul",48,64,#[.ldrQ .v0 .x1 (.scaled 0),.ldrQ .v1 .x1 (.scaled 1),.ldrQ .v2 .x1 (.scaled 2),
     .crypto3 .pmull .v3 .v0 .v1,.crypto3 .pmull2 .v4 .v0 .v1,
     .crypto3 .pmull .v5 .v0 .v2,.crypto3 .pmull2 .v6 .v0 .v2,
     .strQ .v3 .x0 (.scaled 0),.strQ .v4 .x0 (.scaled 1),.strQ .v5 .x0 (.scaled 2),
     .strQ .v6 .x0 (.scaled 3),.ret]),
   ("mw_schedule",64,16,#[.ldrQ .v0 .x1 (.scaled 0),.ldrQ .v1 .x1 (.scaled 1),.ldrQ .v2 .x1 (.scaled 2),
     .ldrQ .v3 .x1 (.scaled 3),.crypto2 .sha256su0 .v0 .v1,.crypto3 .sha256su1 .v0 .v2 .v3,
     .strQ .v0 .x0 (.scaled 0),.ret]),
   ("mw_rounds",48,32,#[.ldrQ .v0 .x1 (.scaled 0),.ldrQ .v1 .x1 (.scaled 1),.ldrQ .v2 .x1 (.scaled 2),
     .ldrQ .v3 .x1 (.scaled 0),.crypto3 .sha256h .v0 .v1 .v2,.crypto3 .sha256h2 .v1 .v3 .v2,
     .strQ .v0 .x0 (.scaled 0),.strQ .v1 .x0 (.scaled 1),.ret]),
   ("mw_add",64,32,limbCode false), ("mw_sub",64,32,limbCode true)]

private def checkedKernel (fmt : Format) (name : String) (src dst : Nat) (code : Array Arm64Insn) :
    Option ByteArray := do
  let p : Arm64Policy := {
    name, stackBytes := 0, privMask := 2
    ptrs := [⟨.reg .x0,dst,true,false⟩,⟨.reg .x1,src,false,false⟩]}
  let decoded ← code.mapM fun i => decodeArm64Word (encodeArm64 i)
  let o : ObjectSpec := {code := decoded,symbols := [⟨name,true,1,0,4*code.size⟩]}
  let bytes ← canonical fmt o
  guard (arm64_checkObject fmt p [] o bytes)
  return bytes

run_cmd do
  for (name,src,dst,code) in kernels do
    for fmt in [Format.elf,.macho] do
      unless (checkedKernel fmt name src dst code).isSome do
        throwError "failed to certify {name} on {repr fmt}"

private def writeKernels (dir : String) : IO Unit := do
  for (name,src,dst,code) in kernels do
    let some bytes := checkedKernel .macho name src dst code | throw (IO.userError s!"rejected {name}")
    IO.FS.writeBinFile s!"{dir}/{name}.o" bytes

private def checkWires (dir : String) : IO Unit := do
  for name in ["find_byte","paeth","sum_window","read_word","neon_loop","unbounded","readonly","imbalance"] do
    let cert ← IO.FS.readBinFile s!"{dir}/{name}.cert"
    let some (o,_) := decodeArm64Cert cert | throw (IO.userError s!"invalid certificate for {name}")
    for ext in ["elf","macho"] do
      let policy ← IO.FS.readBinFile s!"{dir}/{name}.{ext}.policy"
      let file ← IO.FS.readBinFile s!"{dir}/{name}.{ext}"
      let some (f,p) := decodeArm64Policy policy | throw (IO.userError s!"invalid policy for {name}")
      unless entrySymbol p o && verifyObject f o file do
        throw (IO.userError s!"object mismatch for {name}.{ext}")
      let expected : UInt32 := if ["unbounded","readonly","imbalance"].contains name then 1 else 0
      let status := checkArm64ObjectStatus policy cert file
      unless status == expected do
        IO.eprintln (explainArm64Object policy cert file)
        throw (IO.userError s!"{name}.{ext}: expected {expected}, got {status}")
      if expected == 0 then
        let some parsed := parse f file | throw (IO.userError "invalid format")
        for offset in [0,parsed.text,file.size-1] do
          unless checkArm64ObjectStatus policy cert (file.set! offset (file[offset]! ^^^ 1)) == 1 do
            throw (IO.userError s!"accepted mutation at {offset}")
        unless checkArm64ObjectStatus (policy.push 0) cert file == 2 &&
            checkArm64ObjectStatus policy (cert.push 0) file == 2 &&
            checkArm64ObjectStatus policy (cert.extract 0 (cert.size-1)) file == 2 &&
            checkArm64ObjectStatus policy (cert.set! 8 (cert[8]! ^^^ 1)) file == 2 &&
            checkArm64ObjectStatus (policy.extract 0 (policy.size-1)) cert file == 2 do
          throw (IO.userError "accepted malformed wire")
    IO.println s!"{name}: ELF64 + Mach-O checks passed"

end MallowCert.Arm64

-- Test entry point. Pass the actual Blood objects to the Lean verifier.
open MallowCert.Arm64 in
def main (args : List String) : IO Unit := do
  if let ["--hardware",dir] := args then return ← writeKernels dir
  if let ["--cert",dir] := args then return ← checkWires dir
  let [dir] := args | throw (IO.userError "expected object test directory")
  for (f, name, words) in [(Format.elf, "arm.o", "words.o"), (.macho, "mac.o", "words-mac.o")] do
    unless mutationsRejected f (← IO.FS.readBinFile s!"{dir}/{name}") do
      throw (IO.userError s!"object verification failed for {name}")
    unless verifyObject f matrix (← IO.FS.readBinFile s!"{dir}/{words}") do
      throw (IO.userError s!"instruction verification failed for {words}")

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, ci) in env.constants do
    unless (`MallowCert.Arm64).isPrefixOf (privateToUserName name) do continue
    if let .axiomInfo _ := ci then throwError "unexpected ARM64 axiom {name}"
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "incomplete ARM64 declaration {name}"
    if ci.isTheorem then
      count := count + 1
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
  logInfo m!"Audited {count} ARM64 theorems, 0 forbidden axioms, 0 sorry"
#print axioms MallowCert.Arm64.Cfg.checked_fp
#print axioms MallowCert.Arm64.Cfg.checked_fp_result
