import MallowCert.X86.Requires
import MallowCert.PolicyWire
import MallowCert.Wire
import MallowCert.X86.EncodeSound
import MallowCert.X86.Policy
import MallowCert.X86.Concurrent
import MallowCert.X86.CtSound

/-! Canonical relocatable x86-64 objects. Check the file before linking.
    The correspondence is to the existing Mach projection and its safety
    semantics. Linker relocation, CPU execution and the loader remain trusted. -/

namespace MallowCert
namespace X86

open Mach

def le (b : ByteArray) (n : Nat) (v : UInt64) : ByteArray := Id.run do
  let mut out := b
  for i in [:n] do out := out.push (v >>> (8*i).toUInt64).toUInt8
  return out

def zeroBytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

private def gpr : Reg → UInt8
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3
  | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

private def vr := VecOperand.number

private def cc : Cond → UInt8
  | .ltU => 2 | .geU => 3 | .eq => 4 | .ne => 5 | .leU => 6 | .gtU => 7
  | .overflow => 0 | .noOverflow => 1
  | .sign => 8 | .notSign => 9 | .ltS => 12 | .geS => 13 | .leS => 14 | .gtS => 15

private def literal (xs : Array UInt8) : Encoding := { bytes := ⟨xs⟩ }

private def imm (e : Encoding) (w : Width) (n : Int64) : Encoding :=
  { e with bytes := le e.bytes (min 4 w.bytes) n.toUInt64 }

private inductive RM where
  | reg (code : UInt8)
  | mem (a : Address)

private def rm (r : Reg) := RM.reg (gpr r)
private def stack (d : Int64) (i : Option Reg := none) (s : UInt8 := 1) : RM :=
  .mem ⟨some .rsp, i, s, d, none⟩

private def rxb (r : UInt8) (m : RM) : UInt8 :=
  let hi := (r >>> 3) <<< 2
  match m with
  | .reg v => hi ||| (v >>> 3)
  | .mem a => hi ||| (((a.index.map gpr).getD 0 >>> 3) <<< 1) ||| ((a.base.map gpr).getD 0 >>> 3)

private def modrm (b : ByteArray) (r : UInt8) (m : RM) (tupleBytes : Int64 := 1) : Encoding := Id.run do
  let field := (r &&& 7) <<< 3
  match m with
  | .reg v => return { bytes := b.push (0xc0 ||| field ||| (v &&& 7)) }
  | .mem a =>
    if let some id := a.globalRid then
      let start := b.push (field ||| 5)
      return ⟨le start 4 0, some ⟨start.size, .global id.toNat, a.disp.toInt⟩, none, none⟩
    let ss : UInt8 := if a.scale == 1 then 0 else if a.scale == 2 then 1 else if a.scale == 4 then 2 else 3
    let index := (a.index.map gpr).getD 4 &&& 7
    let base := (a.base.map gpr).getD 5 &&& 7
    let sib := base == 4 || a.index.isSome || a.base.isNone
    let scaled := a.disp / tupleBytes
    let mode : UInt8 := if a.base.isNone || (a.disp == 0 && base != 5) then 0
      else if a.disp % tupleBytes == 0 && scaled >= -128 && scaled <= 127 then 1 else 2
    let out := b.push ((mode <<< 6) ||| field ||| (if sib then 4 else base))
    let out := if sib then out.push ((ss <<< 6) ||| (index <<< 3) ||| base) else out
    let out := if mode == 1 then out.push scaled.toUInt64.toUInt8 else out
    let out := if mode == 2 || a.base.isNone then le out 4 a.disp.toUInt64 else out
    return { bytes := out }

private def rex (w : Width) (bits : UInt8) (force := false) (pre : ByteArray := .empty) : ByteArray :=
  let b := if w == .w16 then pre.push 0x66 else pre
  if force || bits != 0 || w == .w64 then b.push ((if w == .w64 then 0x48 else 0x40) ||| bits) else b

private def legacy (w : Width) (op : UInt32) (r : UInt8) (m : RM)
    (byteRM := false) (byteReg := false) (pre : ByteArray := .empty) : Encoding :=
  let force := (byteReg && r >= 4) || (byteRM && match m with
    | .reg v => v >= 4
    | .mem _a => false)
  let b := rex w (rxb r m) force pre
  let b := if op > 0xffff then b.push (op >>> 16).toUInt8 else b
  let b := if op > 0xff then b.push (op >>> 8).toUInt8 else b
  modrm (b.push op.toUInt8) r m

/-- Raw assembler forms using a single byte r/m field (e.g. setcc).
    Register/register pairs use the ordinary pair encoder. -/
private def rawLegacy (w : Width) (op : UInt32) (r : UInt8) (m : RM) : Encoding :=
  legacy w op r m (w == .w8)

private def pair (w : Width) (op : UInt32) (r : UInt8) (m : RM) (group := false) : Encoding :=
  let byte := w == .w8
  legacy w (if byte then op else op+1) r m byte (byte && !group)

private def extend (signed : Bool) (w src : Width) (d : Reg) (m : RM) : Encoding :=
  let op := if src == .w32 then 0x63 else if signed then 0x0fbe else 0x0fb6
  legacy w (op + if src == .w16 then 1 else 0) (gpr d) m (src == .w8)

private def scalar (op : ScalarOp) (w : Width) (d : Reg) (m : RM) : Encoding :=
  let emit := fun code pre => legacy w code (gpr d) m (w == .w8) false pre
  match op with
  | .crc32 => emit (if w == .w8 then 0x0f38f0 else 0x0f38f1) ⟨#[0xf2]⟩
  | .popcnt => emit 0x0fb8 ⟨#[0xf3]⟩
  | .tzcnt => emit 0x0fbc ⟨#[0xf3]⟩ | .bsf => emit 0x0fbc .empty
  | .lzcnt => emit 0x0fbd ⟨#[0xf3]⟩ | .bsr => emit 0x0fbd .empty

private def digit : AluOp → UInt8
  | .add => 0 | .or => 1 | .and | .shl => 4 | .sub | .shr => 5 | .xor => 6 | .sar => 7

private def vex (op : UInt16) (pp : UInt8) (w long : Bool) (r v : UInt8) (m : RM)
    (compact := false) : Encoding :=
  let map := ((7 ^^^ rxb r m) <<< 5) ||| (op >>> 8).toUInt8
  let flags := (if w then 128 else 0 : UInt8) ||| (if long then 4 else 0 : UInt8) ||| ((15 ^^^ v) <<< 3) ||| pp
  -- Register VEX2 carries R, but neither B, W nor an opcode map selector.
  -- Keep the established three-byte encoding for memory operands.
  if compact && !w && op >>> 8 == 1 && (match m with | .reg i => i < 8 | .mem _ => false) then
    modrm ⟨#[0xc5, (map &&& 128) ||| flags, op.toUInt8]⟩ r m
  else modrm ⟨#[0xc4, map, flags, op.toUInt8]⟩ r m

/-- EVEX. X extends register r/m to five bits or selects the high
    SIB index bank. Full tuples use 64, broadcasts use the scalar size. -/
private def evex (op : UInt16) (pp : UInt8) (w : Bool) (r v : UInt8) (m : RM)
    (tupleBytes : Int64 := 64) (mask : UInt8 := 0) (zeroing := false) (ll : UInt8 := 0x40) : Encoding :=
  let extensions : UInt8 := (rxb (r &&& 15) m <<< 5) ||| (r &&& 16)
  let p0 : UInt8 := (extensions ^^^ (0xf0 : UInt8)) ||| (op >>> 8).toUInt8
  let p1 : UInt8 := (if w then 0x84 else 4 : UInt8) ||| (((v ^^^ 15) &&& 15) <<< 3) ||| pp
  let p2 : UInt8 := (((v ^^^ 16) &&& 16) >>> 1) ||| ll ||| mask ||| (if zeroing then 0x80 else 0)
  modrm ⟨#[0x62, p0, p1, p2, op.toUInt8]⟩ r m tupleBytes

private def vector (op : UInt16) (pp : UInt8) (d : VecOperand) (v : UInt8) (m : RM)
    (w := false) (tupleBytes : Int64 := 64) (compact := false) : Encoding :=
  let high := match m with | .reg i => decide (i ≥ 16) | .mem _ => false
  let ll : UInt8 := if d.w == .w512 then 0x40 else if d.w == .w256 then 0x20 else 0
  if d.w == .w512 || vr d ≥ 16 || v ≥ 16 || high || op == 0x250 || op == 0x28d || op == 0x275 then
    evex op pp w (vr d) v m tupleBytes 0 false (ll ||| if op == 0x250 && tupleBytes == 4 then 16 else 0)
  else vex op pp false (d.w == .w256) (vr d) v m compact

private def bmi (w : Width) (pp : UInt8) (d s c : Reg) : Encoding :=
  vex 0x2f7 pp (w == .w64) false (gpr d) (gpr c) (rm s)

private def transfer (avx store q : Bool) (v : VecOperand) (m : RM) : Encoding :=
  if avx then vex (if store then 0x17e else 0x16e) 1 q false (vr v) 0 m
  else legacy (if q then .w64 else .w32) (if store then 0x0f7e else 0x0f6e) (vr v) m false false ⟨#[0x66]⟩

private def scalarFloat (dbl : Bool) (w : Width) (op : UInt32) (r : UInt8) (m : RM) : Encoding :=
  legacy w op r m false false ⟨#[if dbl then 0xf2 else 0xf3]⟩

private def sse (op : SseOp) (d s : VecOperand) : Encoding :=
  let m := RM.reg (vr s)
  let code : UInt32 := match op with
    | .movaps => 0x0f28
    | .movss | .movsd => 0x0f10
    | .addss | .addsd => 0x0f58
    | .subss | .subsd => 0x0f5c
    | .mulss | .mulsd => 0x0f59
    | .divss | .divsd => 0x0f5e
    | .minss | .minsd => 0x0f5d
    | .maxss | .maxsd => 0x0f5f
    | .sqrtss | .sqrtsd => 0x0f51
    | .cvtss2sd | .cvtsd2ss => 0x0f5a
    | .ucomiss | .ucomisd => 0x0f2e
  match op with
  | .movaps | .ucomiss => legacy .w32 code (vr d) m
  | .ucomisd => legacy .w32 code (vr d) m false false ⟨#[0x66]⟩
  | .movsd | .addsd | .subsd | .mulsd | .divsd | .minsd | .maxsd | .sqrtsd | .cvtsd2ss =>
    scalarFloat true .w32 code (vr d) m
  | _ => scalarFloat false .w32 code (vr d) m

private def vecLoad (op : VecLoadOp) (d : VecOperand) (m : RM) : Encoding :=
  let tupleBytes : Int64 := match op with
    | .vpbroadcastb => 1 | .vbroadcastss | .vpbroadcastd => 4
    | .vpmovsxbd | .vpmovzxbd => (d.w.bytes / 4).toUInt64.toInt64
    | .vpmovsxbw | .vpmovzxbw | .vcvtph2ps => (d.w.bytes / 2).toUInt64.toInt64
    | _ => d.w.bytes.toUInt64.toInt64
  let load := fun code pp => vector code pp d 0 m (op == .vmovdqa64 || op == .vmovdqu64) tupleBytes
  match op with
  | .movss | .movsd => scalarFloat (op == .movsd) .w32 0x0f10 (vr d) m
  | .vbroadcasti128 => load 0x25a 1
  | .vmovsd => load 0x110 3
  | .vmovss => load 0x110 2 | .vmovups => load 0x110 0
  | .vmovaps => load 0x128 0 | .vbroadcastss => load 0x218 1
  | .vmovdqa | .vmovdqa32 | .vmovdqa64 => load 0x16f 1
  | .vmovdqu | .vmovdqu32 | .vmovdqu64 => load 0x16f 2
  | .vmovdqu8 => load 0x16f 3
  | .vpmovsxbd => load 0x221 1 | .vpmovsxbw => load 0x220 1 | .vcvtph2ps => load 0x213 1
  | .vcvtdq2ps => load 0x15b 0 | .vcvtps2dq => load 0x15b 1 | .vsqrtps => load 0x151 0
  | .vpmovzxbd => load 0x231 1 | .vpmovzxbw => load 0x230 1
  | .vpbroadcastb => load 0x278 1 | .vpbroadcastw => load 0x279 1
  | .vpbroadcastd => load 0x258 1 | .vpbroadcastq => load 0x259 1
  | .vmovd | .vmovq | .movd | .movq =>
    transfer (op == .vmovd || op == .vmovq) false (op == .vmovq || op == .movq) d m

private def rrr : VecRRROp → UInt16
  | .vpdpbusd => 0x250 | .vpsignb => 0x208 | .vdivps => 0x15e
  | .vpackssdw => 0x16b | .vpacksswb => 0x163 | .vpermd => 0x236
  | .vmovss | .vmovsd => 0x110 | .vdivss => 0x15e
  | .vaddss | .vaddps => 0x158 | .vsubss | .vsubps => 0x15c
  | .vmulss | .vmulps => 0x159 | .vminss | .vminps => 0x15d
  | .vmaxss | .vmaxps => 0x15f | .vfmadd231ps => 0x2b8
  | .vpand | .vpandd => 0x1db | .vpandn => 0x1df | .vpor | .vpord => 0x1eb | .vpxor | .vpxord => 0x1ef
  | .vpcmpeqb => 0x174 | .vpcmpeqw => 0x175 | .vpcmpeqd => 0x176 | .vpcmpeqq => 0x229
  | .vpaddb => 0x1fc | .vpaddw => 0x1fd | .vpaddd => 0x1fe | .vpaddq => 0x1d4
  | .vpsubb => 0x1f8 | .vpsubw => 0x1f9 | .vpsubd => 0x1fa | .vpsubq => 0x1fb
  | .vpmulld => 0x240 | .vpmaddubsw => 0x204 | .vpmaddwd => 0x1f5 | .vpsadbw => 0x1f6
  | .vpshufb => 0x200 | .vpunpcklbw => 0x160 | .vpunpckhbw => 0x168
  | .vpslld => 0x1f2 | .vpsrld => 0x1d2 | .vpsrad => 0x1e2
  | .vpminub => 0x1da | .vpmaxub => 0x1de | .vpminsd => 0x239 | .vpmaxsd => 0x23d
  | .vpminsw => 0x1ea | .vpmaxsw => 0x1ee | .vpcmpgtw => 0x165
  | .vpsllw => 0x1f1 | .vpsrlw => 0x1d1 | .vpmullw => 0x1d5 | .vpackuswb => 0x167
  | .vpcmpgtb => 0x164 | .vpcmpgtd => 0x166 | .vaddpd => 0x158
  | .vpunpcklwd => 0x161 | .vpunpckhwd => 0x169 | .vpunpckldq => 0x162 | .vpunpckhdq => 0x16a
  | .vpunpcklqdq => 0x16c | .vpunpckhqdq => 0x16d | .vpackusdw => 0x22b | .vpmulhrsw => 0x20b
  | .vpmulhuw => 0x1e4 | .vpmulhw => 0x1e5 | .vpmuludq => 0x1f4 | .vpavgb => 0x1e0
  | .vpaddsw => 0x1ed | .vpaddusb => 0x1dc | .vpsubsw => 0x1e9 | .vpsubusb => 0x1d8
  | .vpmaxsb => 0x23c | .vpminsb => 0x238 | .vpminuw => 0x23a | .vphaddd => 0x202
  | .vpsignw => 0x209 | .vpsllvd => 0x247 | .vpsravd => 0x246 | .vpsrlvd => 0x245
  | .vpsraw => 0x1e1
  | .vaesenc => 0x2dc | .vaesenclast => 0x2dd
  | .vpermb => 0x28d | .vpermi2b => 0x275

private def rrrPrefix : VecRRROp → UInt8
  | .vmovsd => 3
  | .vmovss | .vdivss | .vaddss | .vsubss | .vmulss | .vminss | .vmaxss => 2
  | .vaddps | .vsubps | .vmulps | .vminps | .vmaxps | .vdivps => 0
  | _ => 1 -- 66, including FMA3

private def pureVec : VecPureOp → Encoding
  | .sha op d s =>
    let code := match op with
      | .sha256rnds2 => 0x0f38cb | .sha256msg1 => 0x0f38cc | .sha256msg2 => 0x0f38cd
    legacy .w32 code (vr d) (.reg (vr s))
  | .sse op d s => sse op d s
  | .vzeroupper => literal #[0xc5,0xf8,0x77]
  | .rr op d s =>
    let code := match op with
      | .vmovaps => 0x128 | .vmovups => 0x110 | .vbroadcastss => 0x218
      | .vmovdqa | .vmovdqu | .vmovdqu8 | .vmovdqu32 | .vmovdqu64 | .vmovdqa32 | .vmovdqa64 => 0x16f | .vmovq => 0x17e
      | .vpbroadcastb => 0x278 | .vpbroadcastw => 0x279
      | .vpbroadcastd => 0x258 | .vpbroadcastq => 0x259
      | .vpmovsxwd => 0x223 | .vpmovzxwd => 0x233
      | .vpmovsxbd => 0x221 | .vpmovsxbw => 0x220 | .vcvtph2ps => 0x213
      | .vcvtdq2ps | .vcvtps2dq => 0x15b | .vsqrtps => 0x151 | .vpabsb => 0x21c | .vpmovdb => 0x231
      | .vpmovzxbd => 0x231 | .vpmovzxbw => 0x230 | .vptest => 0x217 | .vpabsw => 0x21d
    let pp := if op == .vmovaps || op == .vmovups || op == .vcvtdq2ps || op == .vsqrtps then 0 else if op == .vmovdqu8 then 3
      else if op == .vmovdqu || op == .vmovdqu32 || op == .vmovdqu64 || op == .vmovq then 2 else 1
    if op == .vpmovdb then evex code 2 false (vr s) 0 (.reg (vr d)) else
    vector code pp d 0 (.reg (vr s)) (op == .vmovdqa64 || op == .vmovdqu64)
  | .rrr op d l r => vector (rrr op) (rrrPrefix op) d (vr l) (.reg (vr r)) (compact := op.compactVex)
  | .rrri op d l r n =>
    let code := match op with
      | .vpalignr => 0x30f | .vpblendd => 0x302 | .vpblendw => 0x30e
      | .vperm2i128 => 0x346 | .vinserti128 => 0x338 | .vpclmulqdq => 0x344
    let e := vex code 1 false (d.w == .w256) (vr d) (vr l) (.reg (vr r))
    { e with bytes := e.bytes.push n }
  | .vpblendvb d l r mask =>
    let e := vex 0x34c 1 false (d.w == .w256) (vr d) (vr l) (.reg (vr r))
    { e with bytes := e.bytes.push (vr mask <<< 4) }
  | .maskRR op d s k z =>
    let ll : UInt8 := if d.w == .w512 then 0x40 else if d.w == .w256 then 0x20 else 0
    match op with
    | .vpcompressb => evex 0x263 1 false (vr s) 0 (.reg (vr d)) 64 k.index.val.toUInt8 z ll
    | .vpexpandb => evex 0x262 1 false (vr d) 0 (.reg (vr s)) 64 k.index.val.toUInt8 z ll
  | .rri op d s n =>
    let shift := fun code digit =>
      if d.vex && s.vex then vex code 1 false (s.w == .w256) digit (vr d) (.reg (vr s)) (code == 0x173)
      else evex code 1 false digit (vr d) (.reg (vr s)) 64 0 false
        (if d.w == .w512 then 0x40 else if d.w == .w256 then 0x20 else 0)
    let e := match op with
      | .vaeskeygenassist => vex 0x3df 1 false false (vr d) 0 (.reg (vr s))
      | .vextracti64x4 => evex 0x33b 1 true (vr s) 0 (.reg (vr d))
      | .vextracti128 => vex 0x339 1 false true (vr s) 0 (.reg (vr d))
      | .vpermq => vex 0x300 1 true true (vr d) 0 (.reg (vr s))
      | .vpshuflw => vector 0x170 3 d 0 (.reg (vr s)) (compact := true)
      | .vpslldq => shift 0x173 7 | .vpsrldq => shift 0x173 3 | .vpsrlq => shift 0x173 2
      | .vpshufd => vector 0x170 1 d 0 (.reg (vr s))
      | .vpslld => shift 0x172 6 | .vpsrld => shift 0x172 2 | .vpsrad => shift 0x172 4
      | .vpsllw => shift 0x171 6 | .vpsrlw => shift 0x171 2 | .vpsraw => shift 0x171 4
    { e with bytes := e.bytes.push n }

/-- Descending qword stores in the fixed R11 loop. The counter is decremented
before each store and the final iteration writes at SP. -/
def clearWords (sp : Int) : Nat → (Int → UInt8) → (Int → Bool) → (Int → UInt8) × (Int → Bool)
  | 0, bytes, init => (bytes, init)
  | k+1, bytes, init =>
    let off := sp + (k*8 : Nat)
    clearWords sp k (stackWrite bytes off 8 0) (markBytes init off 8)

/-- The canonical loop has precisely the byte and initialization effects of
stackZero, including unchanged bytes outside the initialized prefix. -/
private theorem clearWords_spec (sp : Int) (n : Nat) (bytes : Int → UInt8) (init : Int → Bool) (i : Int) :
    (clearWords sp n bytes init).1 i = stackWrite bytes sp (n*8) 0 i ∧
    (clearWords sp n bytes init).2 i = markBytes init sp (n*8) i := by
  induction n generalizing bytes init with
  | zero => simp [clearWords, stackWrite, markBytes, show ¬ (sp ≤ i ∧ i < sp) by omega]
  | succ n ih =>
    simp only [clearWords]
    rw [(ih _ _).1, (ih _ _).2]
    constructor
    · simp [stackWrite]
      repeat' first | rfl | split | omega
    · apply Bool.eq_iff_iff.mpr
      simp [markBytes]
      by_cases h : init i = true <;> simp [h] <;> omega

theorem stackZero_loop_sound (sp : Int) (n : Nat) (aligned : n % 8 = 0)
    (bytes : Int → UInt8) (init : Int → Bool) :
    clearWords sp (n/8) bytes init = (stackWrite bytes sp n 0, markBytes init sp n) := by
  have h := clearWords_spec sp (n/8) bytes init
  rw [show n/8*8 = n by omega] at h
  exact Prod.ext (funext fun i => (h i).1) (funext fun i => (h i).2)

/-- Encoding constraints shared by the compiler and checker. Unlike the
    full Mach well-formedness predicate these allow physical RSP operands
    in typed instructions embedded in unsafe assembly. -/
private def encodable : MachInsn → Bool
  | .movImm w _ n => w == .w64 || immOK w n
  | .movzxReg w v .. => w.bytes > v.bytes && v != .w32
  | .movsxReg w v .. => w.bytes > v.bytes
  | .movzxMem w _ m => w.bytes > m.width.bytes && m.width != .w32
  | .movsxMem w _ m => w.bytes > m.width.bytes
  | .lea w .. | .cmovReg _ w .. | .imulReg w .. => w != .w8
  | .loadMem w _ m | .storeReg w m _ => w == m.width
  | .storeImm w m i => w == m.width && immOK w i
  | .aluReg op _ _ s => !isShift op || s == .rcx
  | .aluImm op w _ n => if isShift op then n >= 0 && n <= 255 else immOK w n
  | .aluMem op .. => !isShift op
  | .imulImm w _ _ i => w != .w8 && immOK w i
  | .cmpImm w _ i => immOK w i
  | .scalarReg op w .. => w.wide || op == .crc32
  | .scalarMem op _ m => m.width.wide || op == .crc32
  | .adcReg _ w .. | .bzhi w .. | .bswap w .. | .cqo w | .callerStackLoad w .. | .shrx w .. | .shlx w .. | .sarx w .. => w.wide
  | .stackStore _ d push | .stackLoad _ d push => !push || d == 0
  | .adjRsp i => dispOK i && i != -2147483648
  | .stackZero n => n > 0 && n <= 4096 && n % 8 == 0
  | .jmpTable idx scratch base _ ts =>
    idx != .rsp && scratch != .rsp && base != .rsp &&
    idx != scratch && idx != base && scratch != base &&
    ts.size > 0 && ts.size <= 4096
  | .tailCallTable idx scratch base _ ts _ args =>
    idx != .rsp && scratch != .rsp && base != .rsp &&
    idx != scratch && idx != base && scratch != base &&
    (scratch == .rax || scratch == .r10 || scratch == .r11) &&
    (base == .rax || base == .r10 || base == .r11) &&
    ts.size > 0 && ts.size <= 4096 && args.size <= 6
  | .vecLoad op a d m => (d.w == .w512 || d.vex || op.evexOK) && op.valid a d.w m.bytes
  | .vecStore op a s m => (s.w == .w512 || s.vex || op == .vmovups || op == .vmovaps) && op.valid a s.w m.bytes
  | .vecLoadMasked op v k _ m => k != .k0 && v.w == .w512 && m.bytes == 64 && op.maskLane > 0
  | .vecStoreMasked op v k m => k != .k0 && v.w == .w512 && m.bytes == 64 && op.maskLane > 0
  | .maskAlu op _ _ l r => op != .knot || l == r
  | .vecCmpMask _ _ l r => l.w == r.w
  | .gprToVec op d _ w => d.vex && d.w == .w128 && match op with
    | .cvtsi2ss | .cvtsi2sd => w.wide
    | .movd | .vmovd => w == .w32
    | .movq | .vmovq => w == .w64
  | .vecToGpr op _ s w o => s.vex && op.valid s.w w o
  | .vecPure op => op.valid
  | .vecAluMem op d l m => d.w == l.w && op.rrr.widthOK d.w &&
      (m.bytes == d.w.bytes || (op == .vpdpbusd && d.w == .w512 && m.bytes == 4)) &&
      (d.w == .w512 || op.rrr.evexOK || (d.vex && l.vex))
  | .vecPtestMem v m => v.vex && v.w.bytes == m.bytes
  | _ => true

private def addressFits (a : Address) : Bool :=
  dispOK a.disp && scaleOK a.scale && a.index != some .rsp &&
    (a.index.isSome || a.scale == 1) && (a.globalRid.isNone || (a.index.isNone && a.base.isNone))

/-- The first pass emits fixed-length local branches. Only their last
    four bytes are patched. The caller supplies the certified SP delta. -/
def encodeMachInsnBytes (sp : Int) (ins : MachInsn) : Option Encoding := do
  guard (encodable ins)
  match ins with
  | .nop => return literal #[0x90]
  | .trap => return literal #[0x0f,0x0b]
  | .ret => return literal #[0xc3]
  | .fence op => return literal #[0x0f,0xae, match op with
      | .lfence => 0xe8 | .sfence => 0xf8 | .mfence => 0xf0]
  | .prefetcht0 a => return legacy .w32 0x0f18 1 (.mem a)
  | .movReg w d s => return pair w 0x88 (gpr s) (rm d)
  | .movImm w d n =>
    if w == .w64 && dispOK n then return imm (pair w 0xc6 0 (rm d) true) w n
    let r := gpr d
    let b := rex w (r >>> 3) (w == .w8 && r >= 4)
    let op : UInt8 := if w == .w8 then 0xb0 else 0xb8
    return { bytes := le (b.push (op ||| (r &&& 7))) w.bytes n.toUInt64 }
  | .movzxReg w v d s => return extend false w v d (rm s)
  | .movsxReg w v d s => return extend true w v d (rm s)
  | .cmovReg c w d s => return legacy w (0x0f40 ||| (cc c).toUInt32) (gpr d) (rm s)
  | .xchg w l r => return pair w 0x86 (gpr r) (rm l)
  | .movzxMem w d m => return extend false w m.width d (.mem m.addr)
  | .movsxMem w d m => return extend true w m.width d (.mem m.addr)
  | .loadMem w d m => return pair w 0x8a (gpr d) (.mem m.addr)
  | .storeReg w m s => return pair w 0x88 (gpr s) (.mem m.addr)
  | .storeImm w m n => return imm (pair w 0xc6 0 (.mem m.addr) true) w n
  | .lea w d m => return legacy w 0x8d (gpr d) (.mem m.addr)
  | .aluReg op w d s =>
    if isShift op then return pair w 0xd2 (digit op) (rm d) true
    return pair w ((digit op).toUInt32 <<< 3) (gpr s) (rm d)
  | .aluImm op w d n =>
    if !isShift op then return imm (pair w 0x80 (digit op) (rm d) true) w n
    if n == 1 then return pair w 0xd0 (digit op) (rm d) true
    return imm (pair w 0xc0 (digit op) (rm d) true) .w8 n
  | .aluMem op d m => return pair m.width (((digit op).toUInt32 <<< 3) ||| 2) (gpr d) (.mem m.addr)
  | .incDec inc w d => return pair w 0xfe (if inc then 0 else 1) (rm d) true
  | .unaryNot d => return pair .w64 0xf6 2 (rm d) true
  | .neg w d => return pair w 0xf6 3 (rm d) true
  | .bswap w d => return { bytes := ((rex w (gpr d >>> 3)).push 0x0f).push (0xc8 ||| (gpr d &&& 7)) }
  | .scalarReg op w d s => return scalar op w d (rm s)
  | .scalarMem op d m => return scalar op m.width d (.mem m.addr)
  | .rotateCL right w d => return pair w 0xd2 (if right then 1 else 0) (rm d) true
  | .bzhi w d s c => return vex 0x2f5 0 (w == .w64) false (gpr d) (gpr c) (rm s)
  | .kmovFromGpr w k r =>
    if w != .w64 && gpr r < 8 then
      return modrm ⟨#[0xc5, if w == .w16 then 0xf8 else 0xfb, 0x92]⟩ k.index.val.toUInt8 (rm r)
    return vex 0x192 (if w == .w16 then 0 else 3) (w == .w64) false k.index.val.toUInt8 0 (rm r)
  | .kmovToGpr w d k =>
    return vex 0x193 (if w == .w16 then 0 else 3) (w == .w64) false (gpr d) 0 (.reg k.index.val.toUInt8) true
  | .maskAlu op w d l r =>
    let code : UInt16 := match op with
      | .kand => 0x141 | .kor => 0x145 | .kxor => 0x147 | .knot => 0x144
    let pp : UInt8 := if w == .w32 then 1 else 0
    let v : UInt8 := if op == .knot then 0 else l.index.val.toUInt8
    let m : UInt8 := if op == .knot then l.index.val.toUInt8 else r.index.val.toUInt8
    return vex code pp (w != .w16) (op != .knot) d.index.val.toUInt8 v (.reg m) true
  | .vecToMask d s =>
    let ll : UInt8 := if s.w == .w512 then 0x40 else if s.w == .w256 then 0x20 else 0
    return evex 0x229 2 false d.index.val.toUInt8 0 (.reg (vr s)) 64 0 false ll
  | .vecCmpMask gt d l r =>
    let ll : UInt8 := if l.w == .w512 then 0x40 else if l.w == .w256 then 0x20 else 0
    return evex (if gt then 0x164 else 0x174) 1 false d.index.val.toUInt8 (vr l) (.reg (vr r)) 64 0 false ll
  | .vecLoadMasked op v k z m =>
    return evex (if op == .vmovups then 0x110 else 0x16f)
      (if op == .vmovups then 0 else if op == .vmovdqu8 then 3 else 2)
      (op == .vmovdqu64) (vr v) 0 (.mem m.addr) 64 k.index.val.toUInt8 z
  | .vecStoreMasked op v k m =>
    return evex (if op == .vmovups then 0x111 else 0x17f)
      (if op == .vmovups then 0 else if op == .vmovdqu8 then 3 else 2)
      (op == .vmovdqu64) (vr v) 0 (.mem m.addr) 64 k.index.val.toUInt8
  | .shlx w d s c => return bmi w 1 d s c
  | .shrx w d s c => return bmi w 3 d s c
  | .sarx w d s c => return bmi w 2 d s c
  | .setcc d c =>
    return { bytes := (rawLegacy .w8 (0x0f90 ||| (cc c).toUInt32) 0 (rm d)).bytes ++
      (extend false .w32 .w8 d (rm d)).bytes }
  | .adcReg sub w d s => return pair w (if sub then 0x18 else 0x10) (gpr s) (rm d)
  | .imulReg w d s => return legacy w 0x0faf (gpr d) (rm s)
  | .imulImm w d s n => return imm (legacy w 0x69 (gpr d) (rm s)) w n
  | .cqo w => return { bytes := (rex w 0).push 0x99 }
  | .divU w r => return pair w 0xf6 6 (rm r) true
  | .divS w r => return pair w 0xf6 7 (rm r) true
  | .mul w r => return pair w 0xf6 4 (rm r) true
  | .cmpReg w l r => return pair w 0x38 (gpr r) (rm l)
  | .cmpImm w r n => return imm (pair w 0x80 7 (rm r) true) w n
  | .cmpMem r m rev => return pair m.width (if rev then 0x38 else 0x3a) (gpr r) (.mem m.addr)
  | .testReg w l r => return pair w 0x84 (gpr r) (rm l)
  | .jmp t => return ⟨⟨#[0xe9,0,0,0,0]⟩, none, some t.toNat, none⟩
  | .jcc c t => return ⟨⟨#[0x0f,0x80 ||| cc c,0,0,0,0]⟩, none, some t.toNat, none⟩
  | .jmpTable idx scratch base d ts =>
    let n : UInt32 := ts.size.toUInt32
    let loadSize : UInt32 := if base == .rbp || base == .r13 then 5 else 4
    let jmpSize : UInt32 := if gpr base >= 8 then 3 else 2
    let disp : UInt32 := loadSize + 3 + jmpSize
    let tblOff : UInt32 := 20 + disp
    return ⟨(imm (pair .w64 0x80 7 (rm idx) true) .w64 n.toUInt64.toInt64).bytes ++
      ⟨#[0x0f, 0x83, 0, 0, 0, 0]⟩ ++
      le ⟨#[(0x48 : UInt8) ||| ((gpr base >>> 3) <<< 2), 0x8d, ((gpr base &&& 7) <<< 3) ||| 5]⟩ 4 disp.toUInt64 ++
      (extend true .w64 .w32 scratch (.mem ⟨some base, some idx, 4, 0, none⟩)).bytes ++
      (pair .w64 0x00 (gpr scratch) (rm base)).bytes ++
      ((rex .w32 (gpr base >>> 3)).push 0xff).push (0xe0 ||| (gpr base &&& 7)) ++
      zeroBytes (4 * ts.size),
      none, none, some ⟨13, tblOff.toNat, d.toNat, ts.map UInt32.toNat, false⟩⟩
  | .tailCallTable idx scratch base d ts _ _ =>
    let n : UInt32 := ts.size.toUInt32
    let loadSize : UInt32 := if base == .rbp || base == .r13 then 5 else 4
    let jmpSize : UInt32 := if gpr base >= 8 then 3 else 2
    let disp : UInt32 := loadSize + 3 + jmpSize
    let tblOff : UInt32 := 20 + disp
    return ⟨(imm (pair .w64 0x80 7 (rm idx) true) .w64 n.toUInt64.toInt64).bytes ++
      ⟨#[0x0f, 0x83, 0, 0, 0, 0]⟩ ++
      le ⟨#[(0x48 : UInt8) ||| ((gpr base >>> 3) <<< 2), 0x8d, ((gpr base &&& 7) <<< 3) ||| 5]⟩ 4 disp.toUInt64 ++
      (extend true .w64 .w32 scratch (.mem ⟨some base, some idx, 4, 0, none⟩)).bytes ++
      (pair .w64 0x00 (gpr scratch) (rm base)).bytes ++
      ((rex .w32 (gpr base >>> 3)).push 0xff).push (0xe0 ||| (gpr base &&& 7)) ++
      zeroBytes (4 * ts.size),
      none, none, some ⟨13, tblOff.toNat, d.toNat, ts.map UInt32.toNat, true⟩⟩
  | .stackStore r d push =>
    if push then return { bytes := (rex .w32 (gpr r >>> 3)).push (0x50 ||| (gpr r &&& 7)) }
    return pair .w64 0x88 (gpr r) (stack d)
  | .stackLoad r d pop =>
    if pop then return { bytes := (rex .w32 (gpr r >>> 3)).push (0x58 ||| (gpr r &&& 7)) }
    return pair .w64 0x8a (gpr r) (stack d)
  | .stackArrLoad w d b i s =>
    if w.wide then return pair w 0x8a (gpr d) (stack b (some i) s)
    return extend false .w64 w d (stack b (some i) s)
  | .stackArrStore w b i s r => return pair w 0x88 (gpr r) (stack b (some i) s)
  | .callerStackLoad w d off =>
    let disp := (8 + off.toNat : Int) - sp
    guard (0 ≤ disp && disp ≤ 2147483647)
    return pair w 0x8a (gpr d) (stack disp.toInt64)
  | .stackZero n =>
    -- mov r11d,n/8; 1: dec r11d; mov qword [rsp+r11*8],0; jnz 1b
    let count := le ⟨#[0x41,0xbb]⟩ 4 (n / 8).toUInt64
    return { bytes := count ++ ⟨#[0x41,0xff,0xcb,0x4a,0xc7,0x04,0xdc,0,0,0,0,0x75,0xf3]⟩ }
  | .adjRsp n => return imm (pair .w64 0x80 (if n < 0 then 5 else 0) (rm .rsp) true) .w64 n.abs
  | .callSafe id _ _ tail =>
    return ⟨⟨#[if tail then 0xe9 else 0xe8,0,0,0,0]⟩, some ⟨1, .callee id.toNat, 0⟩, none, none⟩
  | .assertOrder .. | .ioSubmit .. | .ioReclaim .. => return literal #[]
  | .vecAluMem op d l m =>
    return vector (rrr op.rrr) (rrrPrefix op.rrr) d (vr l) (.mem m.addr) false m.bytes.toUInt64.toInt64
  | .vecLoad op _ d m => return vecLoad op d (.mem m.addr)
  | .vecStore op _ s m =>
    match op with
    | .vpmovdb => return evex 0x231 2 false (vr s) 0 (.mem m.addr) 16
    | .movss | .movsd => return scalarFloat (op == .movsd) .w32 0x0f11 (vr s) (.mem m.addr)
    | .vmovsd => return vector 0x111 3 s 0 (.mem m.addr)
    | .vmovss | .vmovups | .vmovaps =>
      return vector (if op == .vmovaps then 0x129 else 0x111) (if op == .vmovss then 2 else 0)
        s 0 (.mem m.addr) false m.bytes.toUInt64.toInt64
    | .vmovdqa | .vmovdqu | .vmovdqu8 | .vmovdqu32 | .vmovdqu64 | .vmovdqa32 | .vmovdqa64 =>
      let pp := if op == .vmovdqu8 then 3 else if op == .vmovdqu || op == .vmovdqu32 || op == .vmovdqu64 then 2 else 1
      return vector 0x17f pp s 0 (.mem m.addr) (op == .vmovdqa64 || op == .vmovdqu64)
    | .vmovd | .vmovq | .movd | .movq =>
      return transfer (op == .vmovd || op == .vmovq) true (op == .vmovq || op == .movq) s (.mem m.addr)
  | .gprToVec op d s w =>
    if op == .cvtsi2ss || op == .cvtsi2sd then
      return scalarFloat (op == .cvtsi2sd) w 0x0f2a (vr d) (rm s)
    return transfer (op == .vmovd || op == .vmovq) false (w == .w64) d (rm s)
  | .vecToGpr op d s w _out =>
    match op with
    | .vmovd | .vmovq | .movd | .movq =>
      return transfer (op == .vmovd || op == .vmovq) true (w == .w64) s (rm d)
    | .cvttss2si | .cvttsd2si => return scalarFloat (op == .cvttsd2si) w 0x0f2c (gpr d) (.reg (vr s))
    | .vpmovmskb => return vex 0x1d7 1 false (s.w == .w256) (gpr d) 0 (.reg (vr s))
    | .vmovmskpd | .vmovmskps =>
      return vex 0x150 (if op == .vmovmskpd then 1 else 0) false (s.w == .w256) (gpr d) 0 (.reg (vr s))
  | .vecPure op => return pureVec op
  | .vecPtestMem l m => return vex 0x217 1 false (l.w == .w256) (vr l) 0 (.mem m.addr)

/-! A left inverse for the seven register-only crypto encodings. Recover
the operands from ModRM, REX.R/B and inverted VEX.R/B/vvvv. Re-encoding the
candidate rejects noncanonical prefixes, memory forms and trailing bytes. -/
private def readXmm (n : UInt8) : Option VecOperand := do
  let (r, _) ← vecRegWire.asField.read.run ⟨⟨#[n]⟩, 0⟩
  return ⟨r, .w128⟩

private def readPair (ext m : UInt8) : Option (VecOperand × VecOperand) := do
  let d ← readXmm (((ext &&& 4) <<< 1) ||| ((m >>> 3) &&& 7))
  let r ← readXmm (((ext &&& 1) <<< 3) ||| (m &&& 7))
  return (d, r)

private def readVexCrypto (map flags code m : UInt8) (imm8 : Option UInt8) : Option VecPureOp := do
  let (d, r) ← readPair ((map >>> 5) ^^^ 7) m
  let l ← readXmm (((flags >>> 3) &&& 15) ^^^ 15)
  match code, imm8 with
  | 0xdc, none => return .rrr .vaesenc d l r
  | 0xdd, none => return .rrr .vaesenclast d l r
  | 0xdf, some n => return .rri .vaeskeygenassist d r n
  | 0x44, some n => return .rrri .vpclmulqdq d l r n
  | _, _ => none

private def readSha (ext code m : UInt8) : Option VecPureOp := do
  let (d, r) ← readPair ext m
  match code with
  | 0xcb => return .sha .sha256rnds2 d r
  | 0xcc => return .sha .sha256msg1 d r
  | 0xcd => return .sha .sha256msg2 d r
  | _ => none

private def readCrypto : List UInt8 → Option VecPureOp
  | [_, _, code, m] => readSha 0 code m
  | [ext, map, flags, code, m] =>
    if code == 0xdc || code == 0xdd then readVexCrypto map flags code m none
    else readSha ext code m
  | [_, map, flags, code, m, n] => readVexCrypto map flags code m (some n)
  | _ => none

def decodeCrypto (b : ByteArray) : Option MachInsn := do
  let op ← readCrypto b.data.toList
  guard ((pureVec op).bytes == b)
  return .vecPure op

private theorem xmm_inverse (d : VecOperand) (hw : d.w = .w128) : readXmm (vr d) = some d := by
  obtain ⟨r, w⟩ := d
  cases hw
  cases r <;> rfl

-- Reduce prefix and ModRM identities to the eight bit positions of a byte.
private theorem byte_eq {x y : UInt8} : x = y ↔
    ∀ i ∈ [0, 1, 2, 3, 4, 5, 6, 7], x.toBitVec.getLsbD i = y.toBitVec.getLsbD i := by
  constructor
  · rintro rfl i _; rfl
  · intro h
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact h i (by simp; omega)

private theorem high_zero {x bound : UInt8} (h : x < bound) (i : Nat)
    (hi : bound.toNat ≤ 2^i) (hi' : i < 8) : x.toBitVec[i] = false := by
  rw [← BitVec.getLsbD_eq_getElem]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h hi)

private theorem pair_inverse (d r : VecOperand) (hd : vr d < 16) (hr : vr r < 16)
    (dw : d.w = .w128) (rw : r.w = .w128) (ext : UInt8)
    (he : ext &&& 5 = rxb (vr d) (.reg (vr r))) :
    readPair ext ((0xc0 : UInt8) ||| ((vr d &&& 7) <<< 3) ||| (vr r &&& 7)) = some (d, r) := by
  unfold rxb at he
  unfold readPair
  let m := (0xc0 : UInt8) ||| ((vr d &&& 7) <<< 3) ||| (vr r &&& 7)
  have a : ((ext &&& 4) <<< 1) ||| ((m >>> 3) &&& 7) = vr d := by
    have high := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 2) he
    simp (disch := decide) [high_zero hr] at high
    simp (disch := decide) [byte_eq, m, high_zero hd, high]
  have b : ((ext &&& 1) <<< 3) ||| (m &&& 7) = vr r := by
    have high := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 0) he
    simp at high
    simp (disch := decide) [byte_eq, m, high_zero hr, high]
  unfold m at a b
  rw [a, b, xmm_inverse d dw, xmm_inverse r rw]
  rfl

private theorem vex_pair_inverse (d r : VecOperand) (hd : vr d < 16) (hr : vr r < 16)
    (dw : d.w = .w128) (rw : r.w = .w128) (map : UInt8) (hm : map < 32) :
    readPair ((((((7 : UInt8) ^^^ rxb (vr d) (.reg (vr r))) <<< 5) ||| map) >>> 5) ^^^ 7)
      ((0xc0 : UInt8) ||| ((vr d &&& 7) <<< 3) ||| (vr r &&& 7)) = some (d, r) := by
  apply pair_inverse d r hd hr dw rw
  simp (disch := decide) [byte_eq, rxb, high_zero hd, high_zero hr, high_zero hm]

private theorem vex_lhs_inverse (l : VecOperand) (hl : vr l < 16) (lw : l.w = .w128) :
    readXmm (((((((15 : UInt8) ^^^ vr l) <<< 3) ||| 1) >>> 3) &&& 15) ^^^ 15) = some l := by
  rw [← xmm_inverse l lw]
  congr 1
  simp (disch := decide) [byte_eq, high_zero hl]

private theorem readCrypto_inverse {op : VecPureOp} (hc : Crypto op) (h : op.valid = true) :
    readCrypto (pureVec op).bytes.data.toList = some op := by
  cases hc with
  | enc d l r | last d l r | clmul d l r _ =>
    obtain ⟨hd,hl,hr,dw,lw,rw⟩ : vr d < 16 ∧ vr l < 16 ∧ vr r < 16 ∧
        d.w = .w128 ∧ l.w = .w128 ∧ r.w = .w128 := by
      simp [VecPureOp.valid, VecRRROp.widthOK, VecRRROp.evexOK, VecRRROp.countShift, VecOperand.vex] at h
      unfold vr; grind
    simp [pureVec, vector, rrr, rrrPrefix, VecRRROp.compactVex, dw, hd, hl, hr,
      UInt8.not_le.mpr, vex, modrm, readCrypto, readVexCrypto, vex_lhs_inverse l hl lw,
      vex_pair_inverse d r hd hr dw rw 2 (by decide), vex_pair_inverse d r hd hr dw rw 3 (by decide)] <;> rfl
  | assist d r n =>
    simp [VecPureOp.valid, VecOperand.vex] at h
    obtain ⟨⟨⟨⟨hd,_⟩,hr,_⟩,dw⟩,rw⟩ := h
    simp [pureVec, vex, modrm, readCrypto, readVexCrypto, vex_pair_inverse d r hd hr dw rw 3 (by decide)]
    rfl
  | sha op d r =>
    simp [VecPureOp.valid, VecOperand.vex] at h
    obtain ⟨⟨⟨⟨hd,_⟩,hr,_⟩,dw⟩,rw⟩ := h
    have pair := pair_inverse d r hd hr dw rw
    by_cases he : rxb (vr d) (.reg (vr r)) = 0
    · have inv := pair 0 (by rw [he]; rfl)
      cases op <;> simp [pureVec, legacy, rex, he, modrm, readCrypto, readSha, inv] <;> rfl
    · have inv := pair (0x40 ||| rxb (vr d) (.reg (vr r))) (by
        change vr d < 16 at hd
        change vr r < 16 at hr
        simp (disch := decide) [byte_eq, rxb, high_zero hd, high_zero hr])
      cases op <;> simp [pureVec, legacy, rex, he, modrm, readCrypto, readSha, inv] <;> rfl

theorem crypto_roundtrip {op : VecPureOp} (hc : Crypto op) (h : op.valid = true) (sp : Int) :
    (encodeMachInsnBytes sp (.vecPure op)).bind (fun e => decodeCrypto e.bytes) =
      some (.vecPure op) := by
  have enc : encodeMachInsnBytes sp (.vecPure op) = some (pureVec op) := by
    simp [encodeMachInsnBytes, encodable, h, guard]
  simp [enc, decodeCrypto, readCrypto_inverse hc h, guard]


structure Layout where
  bytes : ByteArray
  offsets : Array Nat
  fixups : Array Fixup

private def inverseIndex := Inverse.buildIndex encodeMachInsnBytes

def decodeMachInsn := Inverse.decode encodeMachInsnBytes inverseIndex

def checkedEncode := checked encodeMachInsnBytes inverseIndex

/-- Collision safety of every instruction that can enter a procedure.
    Local branch targets are still symbolic in this first pass. -/
theorem encode_eq_imp_step_eq {sp₁ sp₂ i₁ i₂ e₁ e₂}
    (h₁ : checkedEncode sp₁ i₁ = some e₁) (h₂ : checkedEncode sp₂ i₂ = some e₂)
    (bytes : e₁.bytes = e₂.bytes) (fixup : e₁.fixup = e₂.fixup)
    (target : e₁.branch = e₂.branch) (table : e₁.table = e₂.table)
    (annotations : annotation sp₁ i₁ = annotation sp₂ i₂) :
    ∀ s n name, stepInsn i₁ s n name = stepInsn i₂ s n name :=
  checked_collision h₁ h₂ bytes fixup target table annotations

private def frame (p : WireMachProc) (pc : Nat) : Option Encoding := do
  let ins ← p.insns[pc]?
  let inv ← p.cert.invs[pc]?
  let e ← checkedEncode inv.spDelta ins
  guard (e.bytes.size ≤ match ins with
    | .stackZero .. => 19
    | .jmpTable _ _ _ _ ts => 36 + 4 * ts.size
    | .tailCallTable _ _ _ _ ts _ _ => 36 + 4 * ts.size
    | _ => 15)
  return e

def assemble (frames : List Encoding) : Option Layout := do
  let mut bytes := ByteArray.empty
  let mut offsets := #[0]
  let mut branches := #[]
  let mut tables := #[]
  let mut fixups := #[]
  for e in frames do
    let start := bytes.size
    guard (start + e.bytes.size ≤ 2147483647)
    bytes := bytes ++ e.bytes
    offsets := offsets.push bytes.size
    if let some t := e.branch then branches := branches.push (bytes.size, t)
    if let some tf := e.table then
      if tf.isCallee then
        guard (tf.jaeOffset ≥ 4 && tf.jaeOffset ≤ e.bytes.size)
        fixups := fixups.push ⟨start + tf.jaeOffset - 4, .tableCallee tf.defaultPc, -4⟩
        for target in tf.targets, k in [:tf.targets.size] do
          guard (tf.tblOffset + 4 * (k + 1) ≤ e.bytes.size)
          fixups := fixups.push ⟨start + tf.tblOffset + 4 * k, .tableCallee target, (4 * k : Nat)⟩
      else
        branches := branches.push (start + tf.jaeOffset, tf.defaultPc)
        tables := tables.push (start + tf.tblOffset, tf.targets)
    if let some f := e.fixup then
      -- ELF P is the displacement field. RIP includes trailing immediates.
      guard (f.offset + 4 ≤ e.bytes.size)
      fixups := fixups.push { f with
        offset := start + f.offset
        addend := f.addend - (e.bytes.size - f.offset : Nat) }
  for (stop, target) in branches do
    let dest ← offsets[target]?
    guard (dest < bytes.size && stop ≥ 4 && stop ≤ bytes.size)
    let delta := ((dest : Int) - stop).toInt64.toUInt64
    for j in [:4] do
      let i := stop - 4 + j
      if h : i < bytes.size then bytes := bytes.set i (delta >>> (8*j).toUInt64).toUInt8
      else failure
  for (tblStart, targets) in tables do
    for target in targets, k in [:targets.size] do
      let dest ← offsets[target]?
      guard (dest < bytes.size && tblStart + 4 * (k + 1) ≤ bytes.size)
      let delta := ((dest : Int) - tblStart).toInt64.toUInt64
      for j in [:4] do
        let i := tblStart + 4 * k + j
        if h : i < bytes.size then bytes := bytes.set i (delta >>> (8*j).toUInt64).toUInt8
        else failure
  return ⟨bytes, offsets, fixups⟩

def encodeProc (p : WireMachProc) : Option Layout :=
  ((List.range p.insns.size).mapM (frame p)).bind assemble

private theorem frame_at {f : Nat → Option Encoding} {pcs es} {pc k : Nat}
    (h : List.mapM f pcs = some es) (atPC : pcs[k]? = some pc) :
    ∃ e, es[k]? = some e ∧ f pc = some e := by
  induction pcs generalizing es k with
  | nil => simp at atPC
  | cons a xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at h
    obtain ⟨b,hb,bs,hbs,h⟩ := h
    cases Option.some.inj h
    cases k with
    | zero => cases Option.some.inj atPC; exact ⟨_,rfl,hb⟩
    | succ k => exact ih (es := bs) (k := k) hbs atPC

/-- These are the actual frames passed to layout and branch patching.
    Recover an equivalent instruction for every PC in the wire body. -/
theorem encodeProc_sound {p : WireMachProc} {layout} (ok : encodeProc p = some layout) :
    ∃ frames, assemble frames = some layout ∧
      ∀ (pc : Nat) i, p.insns[pc]? = some i →
        ∃ (inv : AbsState) (e : Encoding) (j : MachInsn), p.cert.invs[pc]? = some inv ∧ frames[pc]? = some e ∧
          checkedEncode inv.spDelta i = some e ∧ encodeMachInsnBytes inv.spDelta i = some e ∧
          decodeMachInsn (annotation inv.spDelta i) e = some j ∧ aliases i j ∧
          ∀ s n name, stepInsn i s n name = stepInsn j s n name := by
  obtain ⟨frames,got,layout⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨frames,layout,fun pc i hi => ?_⟩
  have lt := (Array.getElem?_eq_some_iff.mp hi).choose
  obtain ⟨e,he,frameOk⟩ := frame_at (k := pc) (pc := pc) got (by simp [lt])
  simp only [frame,hi,bind,Option.bind_eq_some_iff,Option.some.injEq] at frameOk
  obtain ⟨_,rfl,inv,hv,e',check,_,_,eq⟩ := frameOk
  cases Option.some.inj eq
  obtain ⟨raw,j,invj,alias,step⟩ := checked_sound check
  exact ⟨inv,e,j,hv,he,check,raw,invj,alias,step⟩

end X86

namespace Elf
open X86

def limit : Nat := 128 * 1024 * 1024

private def align (pos a : Nat) := (pos + a - 1) / a * a

private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

-- Every byte of the ELF header and the null section is fixed, including
-- e_shoff=64, e_shentsize=64, e_shnum=9 and e_shstrndx=7.
def header : ByteArray :=
  ByteArray.mk #[127,69,76,70,2,1,1] ++ zeros 9 ++
  ByteArray.mk #[1,0,62,0,1,0,0,0] ++ zeros 16 ++ le .empty 8 64 ++ zeros 4 ++
  ByteArray.mk #[64,0,0,0,0,0,64,0,9,0,7,0] ++ zeros 64

def sectionNames : ByteArray :=
  "\x00.text\x00.rodata\x00.bss\x00.rela.text\x00.symtab\x00.strtab\x00.shstrtab\x00.note.GNU-stack\x00".toUTF8

structure Section where
  name : Nat
  kind : Nat
  flags : Nat
  offset : Nat
  size : Nat
  link : Nat
  info : Nat
  alignment : Nat
  stride : Nat
  deriving BEq, ReflBEq, LawfulBEq

private def readSection : WireDecode Section := do
  let name ← WireReader.u32
  let kind ← WireReader.u32
  let flags ← WireReader.u64
  guard ((← WireReader.u64) == 0)
  return ⟨name.toNat, kind.toNat, flags.toNat, (← WireReader.u64).toNat,
    (← WireReader.u64).toNat, (← WireReader.u32).toNat, (← WireReader.u32).toNat,
    (← WireReader.u64).toNat, (← WireReader.u64).toNat⟩

/-- Parse only the eight non-null headers. Nat arithmetic never wraps.
    Check canonical order and zero gaps before extracting any payload.
    NOBITS occupies no file space, even when aligned beyond EOF. -/
def parse (elf : ByteArray) : Option (Array Section) := do
  guard (640 ≤ elf.size && elf.size ≤ limit && elf.extract 0 128 == header)
  let mut sections := #[]
  let mut pos := 640
  for i in [1:9] do
    let (s, _) ← readSection.run ⟨elf, 64 + i * 64⟩
    guard (s.alignment > 0 && s.offset == align pos s.alignment)
    if i != 3 then
      guard (s.offset + s.size ≤ elf.size)
      guard (elf.extract pos s.offset == zeros (s.offset - pos))
      pos := s.offset + s.size
    sections := sections.push s
  guard (pos == elf.size)
  return sections

structure Symbol where
  name : String
  exported : Bool
  shndx : Nat
  value : Nat
  size : Nat

def Symbol.record (s : Symbol) (nameOffset : Nat) : ByteArray :=
  let info : UInt8 := if s.shndx == 0 then 0 else if s.shndx == 1 then 2 else 1
  let b := le .empty 4 nameOffset.toUInt64
  let b := le ((b.push (if s.exported then info + 16 else info)).push 0) 2 s.shndx.toUInt64
  le (le b 8 s.value.toUInt64) 8 s.size.toUInt64

structure SymbolLocation where
  index : Nat
  nameOffset : Nat

structure Table where
  indices : Std.HashMap String SymbolLocation := {}
  strings : ByteArray := ⟨#[0]⟩
  entries : ByteArray := zeros 24

/-- Construct exact records instead of accepting alternate string offsets,
    suffix aliases or unused bytes. The zero symbol and string are implicit. -/
private def Table.add (t : Table) (s : Symbol) : Option Table := do
  guard (!s.name.isEmpty && !s.name.contains '\x00' && !t.indices.contains s.name)
  guard (t.strings.size + s.name.utf8ByteSize + 1 ≤ limit)
  let loc : SymbolLocation := ⟨t.entries.size / 24, t.strings.size⟩
  return ⟨t.indices.insert s.name loc, (t.strings ++ s.name.toUTF8).push 0,
    t.entries ++ s.record loc.nameOffset⟩

structure Position where
  text : Nat
  rela : Nat
  relaSize : Nat

structure Plan where
  globals : Std.HashMap Nat String
  positions : Std.HashMap String Position
  table : Table
  firstGlobal : Nat
  textSize : Nat
  relaSize : Nat
  rodata : ByteArray
  roAlign : Nat
  bssSize : Nat
  bssAlign : Nat

abbrev Part := WireMachProc × Option Layout

def parts (m : WireMachModule) : List Part := m.procs.map fun b => (b, encodeProc b)

/-- Definitions are in source order within each binding class. Undefined
    symbols follow in first-use order and must be authorized imports. -/
def plan (p : PublicPolicy) (m : WireMachModule) (ps : List Part) : Option Plan := do
  guard (p.publicGlobals == m.publicGlobals && p.publicGlobals.length == p.objects.length)
  let mut globals : Std.HashMap Nat String := {}
  let mut defs : Array Symbol := #[]
  let mut ro := ByteArray.empty
  let mut ra := 1
  let mut bss := 0
  let mut ba := 1
  for g in p.publicGlobals.reverse, (name, data) in p.objects.reverse do
    guard (!globals.contains g.rid && g.align > 0 && (g.align &&& (g.align - 1)) == 0)
    globals := globals.insert g.rid name
    let off := align (if g.writable then bss else ro.size) g.align
    guard (off + g.size ≤ 2147483647)
    if g.writable then
      guard (data.size == 0)
      ba := max ba g.align
      bss := off + g.size
    else
      guard (data.size == g.size && off + g.size ≤ limit)
      ra := max ra g.align
      ro := ro ++ zeros (off - ro.size) ++ data
    defs := defs.push ⟨name, g.linkVisible, if g.writable then 3 else 2, off, g.size⟩
  let mut positions : Std.HashMap String Position := {}
  let mut text := 0
  let mut rela := 0
  for (b, code) in ps do
    let e ← code
    guard (b.exported == p.exports.any (·.name == b.name))
    defs := defs.push ⟨b.name, b.exported, 1, text, e.bytes.size⟩
    positions := positions.insert b.name ⟨text, 0, 0⟩
    text := text + e.bytes.size
    guard (text ≤ 2147483647)
  let mut tab : Table := {}
  for s in defs do
    if !s.exported then tab ← tab.add s
  let first := tab.entries.size / 24
  for s in defs do
    if s.exported then tab ← tab.add s
  -- All .text positions are known now, even for forward calls.
  for (b, code) in ps do
    let e ← code
    let pos ← positions[b.name]?
    let start := rela
    for f in e.fixups do
      if let .tableCallee id := f.target then
        let name ← m.names[id]?
        guard (positions.contains name)
        continue
      if let .callee id := f.target then
        let name ← m.names[id]?
        if positions.contains name then continue
        if let some loc := tab.indices[name]? then
          -- Only previously introduced imports can follow all definitions.
          guard (loc.index > defs.size)
        else
          let imp ← m.imports.find? (·.1 == name)
          guard (ImportPolicy.mk name imp.2 ∈ p.imports)
          tab ← tab.add ⟨name, true, 0, 0, 0⟩
      rela := rela + 24
    positions := positions.insert b.name ⟨pos.text, start, rela - start⟩
  return ⟨globals, positions, tab, first, text, rela, ro, ra, bss, ba⟩

def Plan.roOffset (t : Plan) := align (640 + t.textSize) t.roAlign
def Plan.relaOffset (t : Plan) := align (t.roOffset + t.rodata.size) 8
def Plan.symOffset (t : Plan) := t.relaOffset + t.relaSize
def Plan.strOffset (t : Plan) := t.symOffset + t.table.entries.size
def Plan.namesOffset (t : Plan) := t.strOffset + t.table.strings.size
def Plan.fileSize (t : Plan) := t.namesOffset + sectionNames.size

def Plan.sections (t : Plan) : Array Section := #[
  ⟨1, 1, 6, 640, t.textSize, 0, 0, 16, 0⟩,
  ⟨7, 1, 2, t.roOffset, t.rodata.size, 0, 0, t.roAlign, 0⟩,
  ⟨15, 8, 3, align (t.roOffset + t.rodata.size) t.bssAlign, t.bssSize, 0, 0, t.bssAlign, 0⟩,
  ⟨20, 4, 64, t.relaOffset, t.relaSize, 5, 1, 8, 24⟩,
  ⟨31, 2, 0, t.symOffset, t.table.entries.size, 6, t.firstGlobal, 8, 24⟩,
  ⟨39, 3, 0, t.strOffset, t.table.strings.size, 0, 0, 1, 0⟩,
  ⟨47, 3, 0, t.namesOffset, sectionNames.size, 0, 0, 1, 0⟩,
  ⟨57, 1, 0, t.fileSize, 0, 0, 0, 1, 0⟩]

/-- Canonical .text and .rela.text slices. Within this section S + A - P
    is final. A CallSafe fixup has A = -4, also for a tail jump. -/
def partBytes (m : WireMachModule) (t : Plan) (pos : Position) (e : Layout) :
    Option (ByteArray × ByteArray) := do
  let mut bytes := e.bytes
  let mut out := ByteArray.empty
  let mut next := 0
  for f in e.fixups do
    guard (next ≤ f.offset && f.offset + 4 ≤ e.bytes.size)
    next := f.offset + 4
    if let .tableCallee id := f.target then
      let name ← m.names[id]?
      let dest ← t.positions[name]?
      let delta := (dest.text : Int) + f.addend - (pos.text + f.offset)
      guard (-2147483648 ≤ delta && delta ≤ 2147483647)
      for j in [:4] do
        if h : f.offset + j < bytes.size then
          bytes := bytes.set (f.offset + j) (delta.toInt64.toUInt64 >>> (8*j).toUInt64).toUInt8
        else failure
      continue
    let (name, kind) ← match f.target with
      | .global id => do pure (← t.globals[id]?, 2)
      | .callee id => do pure (← m.names[id]?, 4)
      | .tableCallee _ => failure
    if let .callee _ := f.target then
      if let some dest := t.positions[name]? then
        let delta := (dest.text : Int) + f.addend - (pos.text + f.offset)
        guard (-2147483648 ≤ delta && delta ≤ 2147483647)
        for j in [:4] do
          if h : f.offset + j < bytes.size then
            bytes := bytes.set (f.offset + j) (delta.toInt64.toUInt64 >>> (8*j).toUInt64).toUInt8
          else failure
        continue
    let idx ← t.table.indices[name]?
    out := le out 8 (pos.text + f.offset).toUInt64
    out := le (le out 4 kind) 4 idx.index.toUInt64
    out := le out 8 f.addend.toInt64.toUInt64
  return (bytes, out)

def functionSymbol (b : WireMachProc) (pos : Position) (e : Layout) : Symbol :=
  ⟨b.name, b.exported, 1, pos.text, e.bytes.size⟩

def matchesPart (m : WireMachModule) (elf : ByteArray) (t : Plan) (part : Part) : Bool :=
  match part.2, t.positions[part.1.name]?, t.table.indices[part.1.name]? with
  | some e, some pos, some loc =>
    let sym := t.symOffset + loc.index * 24
    let str := t.strOffset + loc.nameOffset
    (!part.1.result.cold || X86.Cold.verified (X86.Cold.saved part.1.insns (part.1.toBundle m).prog) part.1.insns part.1.cert) &&
    part.1.insns.all MachInsn.wellFormed &&
    elf.extract sym (sym + 24) == (functionSymbol part.1 pos e).record loc.nameOffset &&
    elf.extract str (str + part.1.name.utf8ByteSize + 1) == part.1.name.toUTF8.push 0 &&
    partBytes m t pos e == some (elf.extract (640 + pos.text) (640 + pos.text + e.bytes.size),
      elf.extract (t.relaOffset + pos.rela) (t.relaOffset + pos.rela + pos.relaSize))
  | none, _, _ | some _, none, _ | some _, some _, none => false

def matchesFile (m : WireMachModule) (elf : ByteArray) (ss : Array Section) (t : Plan)
    (ps : List Part) : Bool :=
  ss == t.sections && elf.size == t.fileSize &&
  elf.extract t.roOffset (t.roOffset + t.rodata.size) == t.rodata &&
  elf.extract t.symOffset t.strOffset == t.table.entries &&
  elf.extract t.strOffset t.namesOffset == t.table.strings &&
  elf.extract t.namesOffset t.fileSize == sectionNames &&
  ps.all (matchesPart m elf t)

end Elf
open Elf

private def inspectObject (p : PublicPolicy) (m : WireMachModule) (elf : ByteArray) : Option Bool := do
  let ss ← parse elf
  let ps := parts m
  match plan p m ps with
  | none => return false
  | some t => return matchesFile m elf ss t ps

def validateElfAgainstModule (p : PublicPolicy) (m : WireMachModule) (elf : ByteArray) : Bool :=
  (inspectObject p m elf).getD false

def checkCT (p : X86Policy) (m : WireMachModule) : Bool :=
  p.attributes.all fun row =>
    match row.mask with
    | none => true
    | some mask => m.procs.any fun b => b.name == row.name && b.exported &&
        checkX86ConstTime (b.toBundle m).prog (X86.Ct.hints b) mask

/-- Check fuel on the same resolved projection as the module linker.
    A raw instruction stream has neither callee names nor return summaries. -/
def checkX86Sandbox (p : ModulePolicy) (m : WireMachModule) : Bool :=
  (!p.hermetic || checkHermetic p m.toProgramModule) && p.procs.all fun x =>
    match x.fuelReg with
    | none => true
    | some r => m.procs.any fun b => b.name == x.name &&
        checkFuelModule m.toProgramModule (b.toBundle m) r

def checkX86Requires (p : X86Policy) (m : WireMachModule) : Bool :=
  p.attributes.all fun row => m.procs.all fun b =>
    b.name != row.name || X86.Guards.check (b.toBundle m).prog row.predicates

def checkX86Module (p : X86Policy) (m : WireMachModule) : Bool :=
  checkModuleWithPolicy p.base.toPublicPolicy m.toProgramModule && checkX86Sandbox p.base m &&
    checkCT p m && checkX86Requires p m

def certifyX86WireWithPolicy (policy wire : ByteArray) : UInt32 :=
  match decodeX86Policy policy, decodeWireMachModule wire with
  | some p, some m => if checkX86Module p m then 0 else 1
  | _, _ => 2

def checkObjectWithPolicy (policyBytes wireBytes elfBytes : ByteArray) : UInt32 :=
  match decodeX86Policy policyBytes, decodeWireMachModule wireBytes with
  | some p, some m =>
    match inspectObject p.base.toPublicPolicy m elfBytes with
    | none => 2
    | some valid => if valid && checkX86Module p m then 0 else 1
  | none, _ | some _, none => 2

/-- Each certified body has an exact byte slice and an exact contiguous
    stream of RELA records, including the case of no fixups. -/
def ProcCorrespondence (m : WireMachModule) (elf : ByteArray) (t : Plan) (b : WireMachProc) : Prop :=
  (∀ i ∈ b.insns, i.wellFormed = true) ∧
  ∃ e pos loc, X86.encodeProc b = some e ∧ t.positions[b.name]? = some pos ∧
    t.table.indices[b.name]? = some loc ∧
    (b.result.cold = true → X86.Cold.verified (X86.Cold.saved b.insns (b.toBundle m).prog) b.insns b.cert = true) ∧
    elf.extract (t.symOffset + loc.index * 24) (t.symOffset + loc.index * 24 + 24) =
      (functionSymbol b pos e).record loc.nameOffset ∧
    elf.extract (t.strOffset + loc.nameOffset) (t.strOffset + loc.nameOffset + b.name.utf8ByteSize + 1) =
      b.name.toUTF8.push 0 ∧
    partBytes m t pos e = some (elf.extract (640 + pos.text) (640 + pos.text + e.bytes.size),
      elf.extract (t.relaOffset + pos.rela) (t.relaOffset + pos.rela + pos.relaSize))

/-- Specialize the inverse check to the first-pass bytes at any
    certified PC, so the collision theorem applies to corresponding ELF bodies. -/
theorem ProcCorrespondence.checked {m elf t b} (ok : ProcCorrespondence m elf t b)
    {pc : Nat} {i : MachInsn} {inv : AbsState} {e : X86.Encoding}
    (hi : b.insns[pc]? = some i) (hinv : b.cert.invs[pc]? = some inv)
    (raw : X86.encodeMachInsnBytes inv.spDelta i = some e) : X86.checkedEncode inv.spDelta i = some e := by
  obtain ⟨_,_,_,h,_⟩ := ok.2
  obtain ⟨_,_,frames⟩ := X86.encodeProc_sound h
  obtain ⟨_,_,_,hi',_,chk,raw',_⟩ := frames pc i hi
  rw [hinv] at hi'
  cases Option.some.inj hi'
  rw [raw] at raw'
  cases Option.some.inj raw'
  exact chk

/-- The section table is exactly the canonical one. The plan fixes every
    symbol, including local-first order, binding, visibility, size and name.
    The procedure slices partition the text and relocation payloads by the
    running offsets and sizes in that same plan. -/
def ObjectCorrespondence (p : PublicPolicy) (m : WireMachModule) (elf : ByteArray) : Prop :=
  ∃ t, plan p m (parts m) = some t ∧ parse elf = some t.sections ∧
    elf.size = t.fileSize ∧
    elf.extract t.roOffset (t.roOffset + t.rodata.size) = t.rodata ∧
    elf.extract t.symOffset t.strOffset = t.table.entries ∧
    elf.extract t.strOffset t.namesOffset = t.table.strings ∧
    elf.extract t.namesOffset t.fileSize = sectionNames ∧
    ((∀ b ∈ m.procs, ProcCorrespondence m elf t b) ∧ checkModuleWithPolicy p m.toProgramModule = true) ∧
    ModulePolicySound p m.toProgramModule

theorem checkObjectWithPolicy_sound {p : PublicPolicy} {wm : WireMachModule} {elf : ByteArray}
    (valid : validateElfAgainstModule p wm elf = true)
    (safe : checkModuleWithPolicy p wm.toProgramModule = true) :
    ObjectCorrespondence p wm elf := by
  unfold validateElfAgainstModule inspectObject at valid
  cases hs : parse elf with
  | none => simp [hs] at valid
  | some ss =>
    cases ht : plan p wm (parts wm) with
    | none => simp [hs, ht] at valid
    | some t =>
      simp only [hs, Option.bind_eq_bind, Option.bind_some, pure, Option.getD, ht, matchesFile, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at valid
      obtain ⟨⟨⟨⟨⟨⟨eq, size⟩, ro⟩, syms⟩, strs⟩, names⟩, all⟩ := valid
      refine ⟨t, ht, eq ▸ hs, size, ro, syms, strs, names, ⟨?_,safe⟩, checkModuleWithPolicy_sound safe⟩
      intro b hb
      have h := all (b, X86.encodeProc b) (List.mem_map.mpr ⟨b, hb, rfl⟩)
      cases he : X86.encodeProc b <;> cases hp : t.positions[b.name]? <;>
        cases hl : t.table.indices[b.name]? <;>
        simp only [matchesPart, he, hp, hl, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true,
          Bool.false_eq_true] at h
      obtain ⟨⟨⟨⟨cold,wf⟩, sym⟩, name⟩, bytes⟩ := h
      refine ⟨?_, _, _, _, he, hp, hl, by intro flag; simpa [flag] using cold, sym, name, bytes⟩
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hi
      exact wf j hj

/-- All checks use one decoded policy, machine projection and ELF witness. -/
theorem checkObject_extended {pb wb elf : ByteArray}
    (ok : checkObjectWithPolicy pb wb elf = 0) :
    ∃ p wm, decodeX86Policy pb = some p ∧ decodeWireMachModule wb = some wm ∧
      ObjectCorrespondence p.base.toPublicPolicy wm elf ∧ checkX86Sandbox p.base wm = true ∧
      checkModuleWithPolicy p.base.toPublicPolicy wm.toProgramModule = true ∧
      checkCT p wm = true ∧ checkX86Requires p wm = true := by
  unfold checkObjectWithPolicy at ok
  split at ok
  · rename_i p wm hp hm
    cases hv : inspectObject p.base.toPublicPolicy wm elf with
    | none => simp [hv] at ok
    | some valid =>
      simp only [hv] at ok
      split at ok
      · rename_i both
        simp only [checkX86Module,Bool.and_eq_true] at both
        obtain ⟨hv',⟨⟨⟨safe,sandbox⟩,ct⟩,guards⟩⟩ := both
        exact ⟨p, wm, hp, hm, checkObjectWithPolicy_sound
          (by simp [validateElfAgainstModule, hv, hv']) safe, sandbox, safe, ct, guards⟩
      · contradiction
  · contradiction
  · contradiction

theorem checkObject_sandbox {pb wb elf : ByteArray}
    (ok : checkObjectWithPolicy pb wb elf = 0) :
    ∃ p wm, (decodeX86Policy pb).map X86Policy.base = some p ∧ decodeWireMachModule wb = some wm ∧
      ObjectCorrespondence p.toPublicPolicy wm elf ∧ checkX86Sandbox p wm = true ∧
      checkModuleWithPolicy p.toPublicPolicy wm.toProgramModule = true := by
  obtain ⟨p, wm, hp, hm, corr, sandbox, safe, _⟩ := checkObject_extended ok
  exact ⟨p.base,wm,by simp [hp],hm,corr,sandbox,safe⟩

/-- A successful FFI result carries both decoding witnesses. Legacy public
    policies retain their original interpretation (including TV proofs). -/
theorem checkObjectWithPolicy_status_sound {pb wb elf : ByteArray}
    (ok : checkObjectWithPolicy pb wb elf = 0) :
    ∃ p wm, (decodePublicPolicy pb <|> (decodeX86Policy pb).map (·.base.toPublicPolicy)) = some p ∧
      decodeWireMachModule wb = some wm ∧ ObjectCorrespondence p wm elf := by
  obtain ⟨p, wm, hp, hm, corr, _⟩ := checkObject_extended ok
  refine ⟨p.base.toPublicPolicy, wm, ?_, hm, corr⟩
  cases old : decodeModulePolicy pb with
  | none => simp [decodePublicPolicy,old,hp]
  | some base =>
    simp [decodeX86Policy,old] at hp
    subst p
    simp [decodePublicPolicy,old]

/-- A rejected fuel graph cannot be bypassed by a different ELF encoding
    or by supplying a valid ordinary safety certificate. -/
theorem checkObjectWithPolicy_rejects_bad_fuel {pb wb elf : ByteArray} {p : ModulePolicy}
    (policy : (decodeX86Policy pb).map X86Policy.base = some p)
    {m : WireMachModule} (wire : decodeWireMachModule wb = some m)
    {name : String} {r : Reg} (fuel : ProcPolicy.mk name (some r) ∈ p.procs)
    (bad : ∀ b ∈ m.procs, b.name = name → checkFuelModule m.toProgramModule (b.toBundle m) r = false) :
    checkObjectWithPolicy pb wb elf ≠ 0 := by
  intro ok
  obtain ⟨_, _, hp, hm, _, sandbox, _⟩ := checkObject_sandbox ok
  rw [policy] at hp
  rw [wire] at hm
  cases hp
  cases hm
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp sandbox).2 _ fuel
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨b, hb, eq, check⟩ := h
  simp [bad b hb eq] at check

/-- Includes the actual internal CALLs and RETs, with arbitrary initial
    stack bytes for callees and no use of an external return oracle. -/
theorem bounded_object_terminates {pb wb elf : ByteArray} {p : ModulePolicy}
    (policy : (decodeX86Policy pb).map X86Policy.base = some p) (ok : checkObjectWithPolicy pb wb elf = 0)
    {x : ProcPolicy} (member : x ∈ p.procs) {r : Reg} (fuel : x.fuelReg = some r) :
    ∃ m b, decodeWireMachModule wb = some m ∧ ObjectCorrespondence p.toPublicPolicy m elf ∧
      b ∈ m.procs ∧ b.name = x.name ∧
      ∀ bytes (s : MachineState), s.pc = 0 →
        (∃ a env, b.cert.invs[0]? = some a ∧ Satisfies b.cert.maxRid b.cert.globals s a env) →
        ModuleReturnsWithin m.toProgramModule bytes
          (((s.regs.get r).toNat + 1) * moduleStepBound m.toProgramModule (b.toBundle m))
          ⟨b.toBundle m, s, [], none⟩ := by
  obtain ⟨p', m, hp, hm, corr, sandbox, base⟩ := checkObject_sandbox ok
  rw [policy] at hp
  cases hp
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp sandbox).2 x member
  simp only [fuel, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨b, hb, name, check⟩ := h
  have mem : b.toBundle m ∈ m.toProgramModule.procs := by
    rw [m.toProgramModule_eq]
    exact List.mem_map_of_mem hb
  exact ⟨m, b, hm, corr, hb, name, bounded_module_terminates
    (Bool.and_eq_true_iff.mp base).2 mem check⟩

/-- The body to which the entry theorem applies is the projection of the
    same concrete array whose text and relocations were checked. -/
theorem ObjectCorrespondence.export_safe {p : PublicPolicy} {m : WireMachModule} {elf : ByteArray}
    (ok : ObjectCorrespondence p m elf) {x : ExportPolicy} (hx : x ∈ p.exports) :
    ∃ t b, plan p m (parts m) = some t ∧ b ∈ m.procs ∧ b.name = x.name ∧ b.exported = true ∧
      ProcCorrespondence m elf t b ∧
      ∀ s words, PolicyEntry p x b.cert.maxRid s words →
        let entry := WireMachProc.toBundle m b
        (∀ n, callStackSafe m.toProgramModule entry s n { cur := entry, active := s }) ∧
        (∀ n, moduleSafe m.toProgramModule n entry s) ∧
        (∀ depth, StackUse m.toProgramModule entry s depth →
          depth ≤ b.totalStackBound ∧ b.totalStackBound ≤ m.stackBound) := by
  obtain ⟨t, ht, _, _, _, _, _, _, code, safe⟩ := ok
  obtain ⟨entry, mem, ex, name, _, _, _, run⟩ := safe.2.2.2.2 x hx
  have bound : m.toProgramModule.stackBound = m.stackBound := by rw [m.toProgramModule_eq]
  rw [bound] at run
  rw [m.toProgramModule_eq] at mem
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp mem
  exact ⟨t, b, ht, hb, name, ex, code.1 b hb, run⟩

/-- The source policy, the exact ELF text and the successful-path guard
    scan all refer to the same exported body. No entry invariant is assumed. -/
theorem x86_requires_violated_traps {pb wb elf : ByteArray}
    (ok : checkObjectWithPolicy pb wb elf = 0) {p : X86Policy} (policy : decodeX86Policy pb = some p)
    {row : X86Attributes} (member : row ∈ p.attributes)
    {x : ExportPolicy} (hx : x ∈ p.base.exports) (nm : x.name = row.name) :
    ∃ m t b, decodeWireMachModule wb = some m ∧ plan p.base.toPublicPolicy m (parts m) = some t ∧
      b ∈ m.procs ∧ b.name = x.name ∧ b.exported = true ∧ ProcCorrespondence m elf t b ∧
      ∀ s words, PolicyEntry p.base.toPublicPolicy x b.cert.maxRid s words →
        Core.evalRequires (fun a => (X86.Guards.value s a).toNat) row.predicates = false →
        X86.Guards.Traps (b.toBundle m).prog b.cert.maxRid s := by
  obtain ⟨p',m,hp,hm,corr,_,_,_,guards⟩ := checkObject_extended ok
  rw [policy] at hp; cases hp
  obtain ⟨t,b,ht,hb,name,ex,code,run⟩ := corr.export_safe hx
  have check := List.all_eq_true.mp (List.all_eq_true.mp guards row member) b hb
  simp only [name,nm,bne_self_eq_false,Bool.false_or] at check
  refine ⟨m,t,b,hm,ht,hb,name,ex,code,fun s words abi bad => ?_⟩
  apply X86.Guards.checked check _ abi.pc bad
  intro n
  cases n with
  | zero => trivial
  | succ n => exact ((run s words abi).2.1 (n+1)).1

namespace Elf
open X86

private def mismatch (elf : ByteArray) (start : Nat) (expected : ByteArray) : Option Nat := Id.run do
  for i in [:expected.size] do
    if elf[start+i]? != expected[i]? then return some i
  return none

private def sectionBytes (s : Section) : ByteArray := Id.run do
  let mut b := le (le .empty 4 s.name.toUInt64) 4 s.kind.toUInt64
  for v in [s.flags, 0, s.offset, s.size] do b := le b 8 v.toUInt64
  b := le (le b 4 s.link.toUInt64) 4 s.info.toUInt64
  return le (le b 8 s.alignment.toUInt64) 8 s.stride.toUInt64

/-- Compare against the trusted plan even when a malformed section header
    prevented parsing. Never follow an offset from the rejected file. -/
def explain (p : PublicPolicy) (m : WireMachModule) (elf : ByteArray) : String := Id.run do
  if let some i := mismatch elf 0 header then return s!"ELF header byte {i}"
  let ps := parts m
  for (b,e) in ps do
    if e.isNone then
      for i in [:b.insns.size] do
        if let some ins := b.insns[i]? then
          if let some inv := b.cert.invs[i]? then
            if (checkedEncode inv.spDelta ins).isNone then
              return s!"proc '{b.name}', PC {i}: instruction has no canonical encoding"
      return s!"proc '{b.name}': invalid branch or instruction layout"
  let some t := plan p m ps | return "symbol, global or relocation plan conflicts with policy"
  let labels := [".text", ".rodata", ".bss", ".rela.text", ".symtab", ".strtab", ".shstrtab", ".note.GNU-stack"]
  let mut pos := 640
  for s in t.sections, label in labels, k in [:8] do
    if let some i := mismatch elf (128 + 64*k) (sectionBytes s) then
      return s!"{label} section header byte {i} (file byte {128 + 64*k + i})"
    if k != 2 then
      for j in [pos:s.offset] do
        if elf[j]? != some 0 then return s!"padding before {label} at file byte {j}"
      pos := s.offset + s.size
  for (b,layout) in ps do
    let some e := layout | return s!"missing encoding for '{b.name}'"
    let some loc := t.positions[b.name]? | return s!"missing position for '{b.name}'"
    let some (bytes, rel) := partBytes m t loc e | return s!"invalid fixup in '{b.name}'"
    if let some i := mismatch elf (640 + loc.text) bytes then
      let pc := (e.offsets.findIdx (· > i)) - 1
      return s!".text proc '{b.name}', PC {pc}, byte +{i} (file byte {640 + loc.text + i})"
    if let some i := mismatch elf (t.relaOffset + loc.rela) rel then
      return s!".rela.text proc '{b.name}', byte +{i} (file byte {t.relaOffset + loc.rela + i})"
  if let some i := mismatch elf t.roOffset t.rodata then return s!".rodata byte +{i}"
  for (label,start,data) in [(".symtab",t.symOffset,t.table.entries),(".strtab",t.strOffset,t.table.strings)] do
    if let some i := mismatch elf start data then
      for (name,loc) in t.table.indices do
        let base := if label == ".symtab" then loc.index*24 else loc.nameOffset
        let len := if label == ".symtab" then 24 else name.utf8ByteSize+1
        if base ≤ i && i < base+len then return s!"{label} symbol '{name}', byte +{i-base} (file byte {start+i})"
      return s!"{label} byte +{i}"
  if let some i := mismatch elf t.namesOffset sectionNames then return s!".shstrtab byte +{i}"
  return s!"file size {elf.size}, expected {t.fileSize} bytes"

end Elf

/-- The entire concrete write is authorized by a writable incoming argument.
    Even if the host maps a constant writable, its ID cannot be selected. -/
def GuestWrite (m : ProgramModule) (b : ProcBundle) (entry : AbsState)
    (s : MachineState) (addr : BitVec 64) (n : Nat) : Prop :=
  ∃ rid r, findValidRegion s.mem addr n true b.cert.maxRid = some (rid, r) ∧
    rid ∈ writableArgs b entry ∧ (∀ g ∈ m.publicGlobals, g.rid ≠ rid) ∧
    s.mem.canAccess rid addr n true = true

private theorem guestWrite_of_access {m : ProgramModule} {b : ProcBundle} {entry s a env rid addr n}
    (sat : Satisfies b.cert.maxRid b.cert.globals s a env)
    (noGlobal : ∀ g ∈ m.publicGlobals, g.rid ∉ writableArgs b entry)
    (allowed : rid ∈ writableArgs b entry)
    (pos : 0 < n) (lt : rid < b.cert.maxRid) (ok : s.mem.canAccess rid addr n true = true) :
    GuestWrite m b entry s addr n := by
  obtain ⟨⟨i, r⟩, found⟩ := Option.isSome_iff_exists.mp (findValidRegion_isSome lt ok)
  have eq : i = rid := by
    by_cases eq : i = rid
    · exact eq
    have ne : i ≠ rid := eq
    have isolated := (rawStore_isolated (0#64) sat.memWf found).2.2
    cases hr : s.mem.regions rid with
    | none => simp [Mem.canAccess, hr] at ok
    | some other =>
      simp only [Mem.canAccess, hr, Bool.and_eq_true, decide_eq_true_eq] at ok
      have := isolated rid other lt ne.symm hr (addr.toNat - other.base.toNat) (by omega)
      omega
  subst i
  exact ⟨rid, r, found, allowed, fun g hg eq => noGlobal g hg (eq.symm ▸ allowed), ok⟩

private theorem guest_store {m : ProgramModule} {b : ProcBundle} {entry s a env op n}
    (sat : Satisfies b.cert.maxRid b.cert.globals s a env)
    (noGlobal : ∀ g ∈ m.publicGlobals, g.rid ∉ writableArgs b entry)
    (pos : 0 < n)
    (check : ((accessRegion a op).any ((writableArgs b entry).contains ·) &&
      checkAccessBytes b.cert.maxRid b.cert.globals a op true n) = true) :
    GuestWrite m b entry s (evalMemAddr s.regs s.mem op) n := by
  obtain ⟨perm, access⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨rid, hr, lt, ok⟩ := checkAccessBytes_region sat access
  exact guestWrite_of_access sat noGlobal (by simpa [hr] using perm) pos lt ok

/-- The same capability identity proof for each active masked lane.
    Masked-off lanes do not touch memory, including on the last iteration. -/
private theorem guest_lane {mod : ProgramModule} {b : ProcBundle} {entry s a env lane k} {m : VecMem} {j}
    (hs : Satisfies b.cert.maxRid b.cert.globals s a env)
    (noGlobal : ∀ g ∈ mod.publicGlobals, g.rid ∉ writableArgs b entry)
    (arg : (accessRegion a m.addr).any ((writableArgs b entry).contains ·) = true)
    (h : checkMasked a true lane k m = true)
    (hj : j < m.size.bytes / lane) (onBit : (s.kregs k.index).getLsbD j = true) :
    let start := (evalMemAddr s.regs s.mem m.addr).toNat + j*lane
    GuestWrite mod b entry s (BitVec.ofNat 64 start) lane := by
  intro start
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨hk,bits⟩,h⟩ := h
  have mask := hs.maskPrefixes p hp
  simp only [MaskPrefixFact.holds, hk, Option.map, Option.getD] at mask
  have hc := (mask j (Nat.lt_of_lt_of_le hj bits)).mp onBit
  rcases h with hz | ⟨⟨hg,hd⟩,h⟩
  · have hi := (hs.getInterval_sound p.count).2
    rw [hz] at hi
    have := BitVec.le_def.mp hi
    change (env p.count).toNat ≤ 0 at this
    omega
  cases hb : m.addr.base with
  | none => simp [hb] at h
  | some b =>
    rw [hb] at h
    have cap := hs.regCaps b
    cases he : a.regCaps b <;> simp only [he, Bool.false_eq_true] at h
    case sliceRegion rid len es writable _ =>
      rw [he] at cap
      obtain ⟨lt,_,eslt,r,hr,alive,base,hlen,nw,perm,fields,_⟩ := cap
      have hsp : r.len ≤ r.span := r.len_le_span
      simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨⟨⟨live,hw⟩,rfl⟩,scale⟩,fit⟩ := h
      obtain ⟨_,r',hr',_,nf,_⟩ := hs.liveRegs rid live
      rw [hr] at hr'; cases hr'
      let idx := (m.addr.index.map s.regs.get).getD 0
      have bound : idx.toNat + (j+1) ≤ (env len).toNat := prefixFits_sound hs hj hc fit
      have mul := Nat.mul_le_mul_right lane bound
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, ← hlen] at mul
      have ea : evalMemAddr s.regs s.mem m.addr = r.base + idx * BitVec.ofNat 64 lane := by
        unfold evalMemAddr
        rcases scale with hn | hscl
        · simp [idx, hg, hb, base, hd, hn]
        · cases hx : m.addr.index <;> simp [idx, hg, hb, base, hd, hx, hscl]
      have addr : start = r.base.toNat + idx.toNat * lane + j*lane := by
        unfold start
        rw [ea, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt eslt,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have ha : accessRegion a m.addr = some rid := by simp [accessRegion, hg, hb, he, regionOf]
      apply guestWrite_of_access hs noGlobal (rid := rid) (by simpa [ha] using arg) (by omega) lt
      have hw' : (!true || r.writable) = true := by
        simp at hw; simp [perm hw]
      simp only [Mem.canAccess, hr, alive, nf, hw', Bool.not_false, Bool.true_and,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show start < 2^64 by omega), fields, rawWriteOK,
        List.all_nil, Bool.or_true, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      omega


/-- Concrete write footprints, including scalar spills, push, local arrays,
    SIMD, and each active masked lane. Calls must resolve inside the module. -/
def GuestEffect (m : ProgramModule) (b : ProcBundle) (entry : AbsState) (s : MachineState) :
    Insn → Prop
  | .ioSubmit .. | .ioReclaim .. | .unsafeOp => False
  | .callSafe name io .. => io = false ∧ ∃ c ∈ m.procs, c.name = name
  | .tailCallTable _ _ _ d ts io _ =>
    io = false ∧ ∀ name ∈ d :: ts.toList, ∃ c ∈ m.procs, c.name = name
  | .storeReg _ op _ | .storeImm _ op _ =>
    GuestWrite m b entry s (evalMemAddr s.regs s.mem op) op.width.bytes
  | .stackStore _ d push =>
    let sp := if push then s.mem.spDelta - 8 else s.mem.spDelta
    (-4096 ≤ sp ∧ 0 ≤ d ∧ sp + d + 8 ≤ 0)
  | .stackZero n => s.mem.spDelta + n ≤ 0
  | .arrStore op .. => op.inFrame s = true
  | .vecStore _ v => if v.stack then v.inFrame s.mem.spDelta = true
    else GuestWrite m b entry s (evalMemAddr s.regs s.mem v.addr) v.size.bytes
  | .maskedMove true lane _ k _ v =>
    ∀ j, j < v.size.bytes / lane → (s.kregs k.index).getLsbD j = true →
      GuestWrite m b entry s
        (BitVec.ofNat 64 ((evalMemAddr s.regs s.mem v.addr).toNat + j * lane)) lane
  | _ => True

private theorem guest_effect {m : ProgramModule} {b : ProcBundle} {entry s a env i}
    (sat : Satisfies b.cert.maxRid b.cert.globals s a env)
    (noGlobal : ∀ g ∈ m.publicGlobals, g.rid ∉ writableArgs b entry)
    (check : guestInsn m b a (writableArgs b entry) i = true) :
    GuestEffect m b entry s i := by
  have width : ∀ w : Width, 0 < w.bytes := by intro w; cases w <;> decide
  have vec : ∀ w : VecWidth, 0 < w.bytes := by
    intro w; cases w <;> first | exact width _ | decide
  cases i <;> try exact True.intro
  case ioSubmit | ioReclaim | unsafeOp => cases check
  case callSafe name io =>
    have ⟨pureCall, internal⟩ := Bool.and_eq_true_iff.mp check
    refine ⟨by simpa using pureCall, ?_⟩
    unfold guestCall at internal
    split at internal
    · contradiction
    · rename_i c hc
      exact ⟨c, List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc⟩
  case tailCallTable idx scratch base d ts io args =>
    simp only [guestInsn, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at check
    refine ⟨check.1, fun name hmem => ?_⟩
    have internal := check.2 name hmem
    unfold guestCall at internal
    split at internal
    · contradiction
    · rename_i c hc
      exact ⟨c, List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc⟩
  case storeReg | storeImm => exact guest_store sat noGlobal (width _) check
  case stackStore | stackZero =>
    simp only [guestInsn, decide_eq_true_eq] at check
    simp only [GuestEffect, sat.spDelta]
    exact check
  case arrStore => exact (checkArray_sound sat check).1
  case vecStore _ v =>
    simp only [guestInsn] at check
    simp only [GuestEffect, sat.spDelta]
    split <;> rename_i h
    · rwa [ite_eq_left h] at check
    rw [ite_eq_right h] at check
    exact guest_store sat noGlobal (vec _) check
  case maskedMove wr _ _ _ _ _ =>
    cases wr
    · trivial
    obtain ⟨arg, mask⟩ := Bool.and_eq_true_iff.mp check
    exact fun _ lt onBit => guest_lane sat noGlobal arg mask lt onBit

/-- All finite prefixes, including nested invocations with arbitrary fresh
    frame bytes and continuations after actual clean callee returns. For each
    call the callee's writable arguments map back to writable caller arguments. -/
def GuestRuns (m : ProgramModule) : Nat → ProcBundle → MachineState → Prop
  | 0, _, _ => True
  | n+1, b, s =>
    (-4096 ≤ s.mem.spDelta ∧ s.mem.spDelta ≤ 0) ∧
    ∃ e i, b.cert.invs[0]? = some e ∧ b.prog[s.pc]? = some i ∧ GuestEffect m b e s i ∧
    (∀ t, stepConcrete b.prog s b.cert.maxRid = .next t → GuestRuns m n b t) ∧
    ∀ name io args tailCall result, i = .callSafe name io args tailCall result →
      ∃ c a ce, m.procs.find? (·.name == name) = some c ∧
        b.cert.invs[s.pc]? = some a ∧ c.cert.invs[0]? = some ce ∧
        let ρ := regionMap a ce c
        (∀ id ∈ writableArgs c ce, ∃ j ∈ writableArgs b e, ρ.get id = some j) ∧
        (∀ bytes, GuestRuns m n c (invoke s (buildCalleeMem ρ s.mem) bytes)) ∧
        (∀ t, t.entry = s.regs → MemEffect (buildCalleeMem ρ s.mem) t.mem →
          returnsCleanly c t → GuestRuns m n b (resume b s ρ t))

private theorem guest_runs {m : ProgramModule} (safe : certifyModule m = true)
    (checked : ∀ b ∈ m.procs, hermeticProc m b = true) (n : Nat) :
    ∀ b ∈ m.procs, ∀ s, AtInvariant b s → GuestRuns m n b s := by
  simp only [certifyModule, Bool.and_eq_true, List.all_eq_true] at safe
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro b hb s inv
    obtain ⟨hp, a, env, ha, sat⟩ := inv
    have ⟨⟨cert, _⟩, links⟩ := safe.2 b hb
    have pureProc := checked b hb
    cases he : b.cert.invs[0]? with
    | none => simp [hermeticProc, he] at pureProc
    | some e =>
      simp only [hermeticProc, he, Bool.and_eq_true, List.all_eq_true] at pureProc
      have guardAt := pureProc.2.2 _ (List.mem_range.mpr hp)
      have hi := Array.getElem?_eq_getElem hp
      rw [hi, ha] at guardAt
      have hc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).2 _ (List.mem_range.mpr hp)
      rw [hi, ha] at hc
      refine ⟨by rw [sat.spDelta]; exact of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1,
        e, _, he, hi, guest_effect sat (by simpa using pureProc.2.1) guardAt, ?_, ?_⟩
      · intro t hn
        have step := step_preserves_certified _ _ cert s hp env ⟨a, ha, sat⟩
        rw [hn] at step
        exact ih b hb t step
      intro name io args tailCall result call
      have ins := hi.trans (congrArg some call)
      rw [call] at guardAt
      have internal := (Bool.and_eq_true_iff.mp guardAt).2
      unfold guestCall at internal
      cases find : m.procs.find? (·.name == name) with
      | none => simp [find] at internal
      | some c =>
        have member := List.mem_of_find?_eq_some find
        obtain ⟨⟨pos, shape⟩, _⟩ := safe.2 c member
        cases hce : c.cert.invs[0]? with
        | none => simp [checkEntry, hce] at shape
        | some ce =>
          simp only [find, hce, List.all_eq_true] at internal
          simp only [checkEntry, hce, Bool.and_eq_true] at shape
          simp only [certifyProgram, Bool.and_eq_true, decide_eq_true_eq] at pos
          have link := links _ (List.mem_range.mpr hp)
          simp only [checkLink, ins, ha, he, linked, find, Bool.and_eq_true] at link
          have target := link.1.2
          have agrees := of_decide_eq_true link.2
          simp only [ProgramModule.resultOf, find] at agrees
          refine ⟨c, a, ce, rfl, ha, hce, ?_, ?_, ?_⟩
          · intro id hid
            have perm := internal id hid
            cases hr : (regionMap a ce c).get id with
            | none => simp [hr] at perm
            | some j => exact ⟨j, by simpa [hr] using perm, rfl⟩
          · intro bytes
            have view := buildCalleeMem_frameView sat hce target
            simp only [checkTarget, hce, Bool.and_eq_true] at target
            obtain ⟨⟨⟨⟨⟨⟨_, _⟩, req⟩, sep⟩, avail⟩, _⟩, _⟩ := target
            exact ih c member _ ⟨pos.1.1, ce, _, hce, transferEntry (s := s) shape.1
              (checkRequires_sound sat sep req) (globalsAvailable_sound (b := b) sat avail) view⟩
          · intro t entry eff clean
            exact ih b hb _ (writeBack_preserves cert hp ha sat ins hce target agrees entry clean eff)

/-- Discharge the abstract entry precondition using just the public ABI. -/
private theorem policyEntry_invariant {p : PublicPolicy} {m : ProgramModule}
    (ok : checkModuleWithPolicy p m = true) {x : ExportPolicy} (hx : x ∈ p.exports) :
    ∃ b ∈ m.procs, b.name = x.name ∧ b.exported = true ∧
      ∀ s words, PolicyEntry p x b.cert.maxRid s words → AtInvariant b s := by
  obtain ⟨pol, safe⟩ := Bool.and_eq_true_iff.mp ok
  simp only [policyMatches, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at pol
  obtain ⟨b, hb, hit⟩ := pol.2 x hx
  have subset := (pol.1.2 b hb).1
  simp only [certifyModule, Bool.and_eq_true, List.all_eq_true] at safe
  obtain ⟨⟨pos, shape⟩, _⟩ := safe.2 b hb
  cases he : b.cert.invs[0]? with
  | none => simp [matchesExport, he] at hit
  | some e =>
    simp only [matchesExport, he, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hit
    obtain ⟨⟨⟨⟨⟨⟨⟨ex, name⟩, _⟩, args⟩, _⟩, _⟩, _⟩, ⟨⟨caps, lt⟩, live⟩, _⟩ := hit
    refine ⟨b, hb, name, ex, ?_⟩
    intro s words entry
    have sat := exportedEntry (s := s) (words := words) shape ex he
      (entry.mem.restrict subset) entry.sp entry.saved
      (fun r => by rw [caps r (Reg.mem_all r)]; exact entry.caps r)
      (fun id hid => ⟨lt id (live id hid), entry.live id (live id hid)⟩)
      (by rw [args]; exact entry.args)
    have hp : s.pc < b.prog.size := by
      rw [entry.pc]
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pos).1).1
    exact ⟨hp, e, _, by rw [entry.pc, he], sat⟩

private theorem uniqueProcName {xs : List ProcBundle} {a b : ProcBundle}
    (distinct : (xs.map ProcBundle.name).Nodup) (ha : a ∈ xs) (hb : b ∈ xs)
    (same : a.name = b.name) : a = b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (distinct.1 (List.mem_map.mpr ⟨b, hb', same.symm⟩))
    · exact False.elim (distinct.1 (List.mem_map.mpr ⟨a, ha', same⟩))
    · exact ih distinct.2 ha' hb'

/-- A caller of a bounded export need only satisfy the source ABI. This
    identifies the bounded body with the actual exported ELF symbol. -/
theorem bounded_module_export_terminates {pb wb elf : ByteArray} {p : ModulePolicy}
    (policy : (decodeX86Policy pb).map X86Policy.base = some p) (ok : checkObjectWithPolicy pb wb elf = 0)
    {x : ExportPolicy} (hx : x ∈ p.exports) {r : Reg}
    (fuel : ProcPolicy.mk x.name (some r) ∈ p.procs) :
    ∃ m t b, decodeWireMachModule wb = some m ∧
      plan p.toPublicPolicy m (parts m) = some t ∧ b ∈ m.procs ∧ b.name = x.name ∧
      b.exported = true ∧ ProcCorrespondence m elf t b ∧
      ∀ bytes s words, PolicyEntry p.toPublicPolicy x b.cert.maxRid s words →
        ModuleReturnsWithin m.toProgramModule bytes
          (((s.regs.get r).toNat + 1) * moduleStepBound m.toProgramModule (b.toBundle m))
          ⟨b.toBundle m, s, [], none⟩ := by
  obtain ⟨m, b, hm, corr, hb, name, run⟩ := bounded_object_terminates policy ok fuel rfl
  obtain ⟨p', m', hp, hm', _, _, base⟩ := checkObject_sandbox ok
  rw [policy] at hp
  rw [hm] at hm'
  cases hp
  cases hm'
  obtain ⟨t, planOk, _, _, _, _, _, _, code, _⟩ := corr
  obtain ⟨entry, he, ename, ex, valid⟩ := policyEntry_invariant base hx
  have mem : b.toBundle m ∈ m.toProgramModule.procs := by
    rw [m.toProgramModule_eq]
    exact List.mem_map_of_mem hb
  have distinct := (Bool.and_eq_true_iff.mp base).2
  simp only [certifyModule, Bool.and_eq_true, decide_eq_true_eq] at distinct
  have eq := uniqueProcName distinct.1.1.1 mem he (name.trans ename.symm)
  subst entry
  refine ⟨m, t, b, hm, planOk, hb, name, ex, code.1 b hb, ?_⟩
  intro bytes s words abi
  have inv := (valid s words abi).2
  rw [abi.pc] at inv
  exact run bytes s abi.pc inv

/-- The original MWP1 policy entry point, including leaf exports. -/
theorem bounded_export_terminates {pb wb elf : ByteArray} {p : ModulePolicy}
    (policy : decodeModulePolicy pb = some p) (ok : checkObjectWithPolicy pb wb elf = 0)
    {x : ExportPolicy} (hx : x ∈ p.exports) {r : Reg}
    (fuel : ProcPolicy.mk x.name (some r) ∈ p.procs) :
    ∃ m t b, decodeWireMachModule wb = some m ∧
      plan p.toPublicPolicy m (parts m) = some t ∧ b ∈ m.procs ∧ b.name = x.name ∧
      b.exported = true ∧ ProcCorrespondence m elf t b ∧
      ∀ bytes s words, PolicyEntry p.toPublicPolicy x b.cert.maxRid s words →
        ModuleReturnsWithin m.toProgramModule bytes
          (((s.regs.get r).toNat + 1) * moduleStepBound m.toProgramModule (b.toBundle m))
          ⟨b.toBundle m, s, [], none⟩ := by
  exact bounded_module_export_terminates (by rw [decodeX86Policy_legacy policy]; rfl) ok hx fuel

/-- The environment can replace every plain shared region before each
    machine instruction. The proof is uniform in the entry grants, including
    read-only ones. It follows the actual module stack through nested calls. -/
theorem ObjectCorrespondence.export_safe_concurrent {p : PublicPolicy} {m : WireMachModule} {elf : ByteArray}
    (ok : ObjectCorrespondence p m elf) {x : ExportPolicy} (hx : x ∈ p.exports) :
    ∃ t b, plan p m (parts m) = some t ∧ b ∈ m.procs ∧ b.name = x.name ∧ b.exported = true ∧
      ProcCorrespondence m elf t b ∧
      ∀ s words, PolicyEntry p x b.cert.maxRid s words →
        let entry := b.toBundle m
        (∀ specs n, ConcurrentSafe m.toProgramModule entry s (sharedRegion specs s.mem) n
          {cur := entry, active := s}) ∧
        (∀ depth, StackUse m.toProgramModule entry s depth →
          depth ≤ b.totalStackBound ∧ b.totalStackBound ≤ m.stackBound) := by
  obtain ⟨t,ht,_,_,_,_,_,_,⟨code,base⟩,_⟩ := ok
  obtain ⟨entry,mem,name,ex,inv⟩ := policyEntry_invariant base hx
  have cert := (Bool.and_eq_true_iff.mp base).2
  have orig := mem
  rw [m.toProgramModule_eq] at mem
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
  refine ⟨t,b,ht,hb,name,ex,code b hb,?_⟩
  intro s words abi
  have h := inv s words abi
  refine ⟨fun _ n => Concurrent.safe cert orig h abi.pc _ n,fun depth use => ?_⟩
  have bound := certifyModule_stack cert use orig h.1 h.2
  rw [show m.toProgramModule.stackBound = m.stackBound by rw [m.toProgramModule_eq]] at bound
  exact bound

theorem checkObjectWithPolicy_concurrent_sound {pb wb elf : ByteArray}
    (ok : checkObjectWithPolicy pb wb elf = 0) {p : X86Policy} (policy : decodeX86Policy pb = some p)
    {x : ExportPolicy} (hx : x ∈ p.base.exports) :
    ∃ m t b, decodeWireMachModule wb = some m ∧ plan p.base.toPublicPolicy m (parts m) = some t ∧
      b ∈ m.procs ∧ b.name = x.name ∧ b.exported = true ∧ ProcCorrespondence m elf t b ∧
      ∀ s words, PolicyEntry p.base.toPublicPolicy x b.cert.maxRid s words →
        let entry := b.toBundle m
        ∀ n, ConcurrentSafe m.toProgramModule entry s (sharedRegion (p.regions x.name) s.mem) n
          {cur := entry, active := s} := by
  obtain ⟨p',m,hp,hm,corr,_⟩ := checkObject_extended ok
  rw [policy] at hp; cases hp
  obtain ⟨t,b,ht,hb,name,ex,code,run⟩ := corr.export_safe_concurrent hx
  exact ⟨m,t,b,hm,ht,hb,name,ex,code,fun s words abi => (run s words abi).1 _⟩

/-- Bind the CT graph and operand metadata to the very same instruction
    array whose encoding, relocations, public ABI and safety were checked. -/
theorem checkObjectWithPolicy_const_time_sound {pb wb elf : ByteArray}
    (ok : checkObjectWithPolicy pb wb elf = 0) {p : X86Policy} (policy : decodeX86Policy pb = some p)
    {row : X86Attributes} (member : row ∈ p.attributes) {mask : Nat} (bits : row.mask = some mask)
    {x : ExportPolicy} (hx : x ∈ p.base.exports) (nm : x.name = row.name) :
    ∃ m t b, decodeWireMachModule wb = some m ∧ plan p.base.toPublicPolicy m (parts m) = some t ∧
      b ∈ m.procs ∧ b.name = x.name ∧ b.exported = true ∧ ProcCorrespondence m elf t b ∧
      ∀ s u words words', PolicyEntry p.base.toPublicPolicy x b.cert.maxRid s words →
        PolicyEntry p.base.toPublicPolicy x b.cert.maxRid u words' → X86.Ct.PublicInputs mask s u →
        X86.Ct.Noninterference (b.toBundle m) (X86.Ct.hints b) mask s u := by
  obtain ⟨p',m,hp,hm,corr,_,base,ct,_⟩ := checkObject_extended ok
  rw [policy] at hp; cases hp
  obtain ⟨t,ht,_,_,_,_,_,_,⟨code,_⟩,_⟩ := corr
  have check := List.all_eq_true.mp ct row member
  simp only [bits,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at check
  obtain ⟨b,hb,⟨name,ex⟩,checked⟩ := check
  obtain ⟨entry,he,ename,_,valid⟩ := policyEntry_invariant base hx
  have mem : b.toBundle m ∈ m.toProgramModule.procs := by
    rw [m.toProgramModule_eq]; exact List.mem_map_of_mem hb
  have safe := (Bool.and_eq_true_iff.mp base).2
  simp only [certifyModule,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at safe
  have eq := uniqueProcName safe.1.1.1 mem he ((name.trans nm.symm).trans ename.symm)
  subst entry
  refine ⟨m,t,b,hm,ht,hb,name.trans nm.symm,ex,code b hb,?_⟩
  intro s u words words' left right agree
  exact x86_const_time_sound (safe.2 _ mem).1.1 checked
    (valid s words left) (valid u words' right) left.pc right.pc agree

/-- A hermetic ELF has only read-only statics, no imports and no I/O bodies.
    From every valid source ABI entry, every finite execution prefix is
    confined to writable argument regions and local stack frames. This also
    applies to private bodies and to the return continuations of nested calls. -/
theorem hermetic_policy_sound {pb wb elf : ByteArray} {p : ModulePolicy}
    (policy : decodeModulePolicy pb = some p) (hermetic : p.hermetic = true)
    (ok : checkObjectWithPolicy pb wb elf = 0) :
    ∃ wm, decodeWireMachModule wb = some wm ∧ ObjectCorrespondence p.toPublicPolicy wm elf ∧
      p.hasUnsafe = false ∧ p.imports = [] ∧ (∀ g ∈ p.publicGlobals, g.writable = false) ∧
      (∀ x ∈ p.exports, x.io = false) ∧
      let m := wm.toProgramModule
      m.imports = [] ∧ (∀ b ∈ m.procs, b.io = false ∧
        ∀ s, AtInvariant b s → ∀ n, GuestRuns m n b s) ∧
      ∀ x ∈ p.exports, ∃ b ∈ m.procs, b.name = x.name ∧ b.exported = true ∧
        ∀ s words, PolicyEntry p.toPublicPolicy x b.cert.maxRid s words →
          ∀ n, GuestRuns m n b s := by
  obtain ⟨p', wm, hp, hm, corr, sandbox, base⟩ := checkObject_sandbox ok
  simp only [decodeX86Policy,policy,Option.map_some] at hp
  cases hp
  have safe := (Bool.and_eq_true_iff.mp base).2
  have h := (Bool.and_eq_true_iff.mp sandbox).1
  simp only [hermetic, Bool.not_true, Bool.false_or, checkHermetic, Bool.and_eq_true,
    Bool.not_eq_true', List.all_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨unsafeFree, imports⟩, globals⟩, exports⟩, closed⟩, checked⟩ := h
  refine ⟨wm, hm, corr, unsafeFree, imports, globals, fun x hx => (exports x hx).1, closed, ?_, ?_⟩
  · intro b hb
    exact ⟨by simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked b hb)).1).1).1,
      fun s inv n => guest_runs safe checked n b hb s inv⟩
  intro x hx
  obtain ⟨b, hb, name, ex, valid⟩ := policyEntry_invariant base hx
  exact ⟨b, hb, name, ex, fun s words entry n => guest_runs safe checked n b hb s (valid s words entry)⟩

end MallowCert
