import MallowCert.Core.ScalarFp
import MallowCert.Certify
import MallowCert.WireReader

/-! Concrete MWM1 operands. Symbol references are numeric IDs resolved by the
module, branches are instruction PCs. No assembly spelling crosses the wire.
Physical vector indices and the widths of *each* register are closed types. -/
namespace MallowCert

namespace Mach

inductive VecReg where
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9 | v10 | v11 | v12 | v13 | v14 | v15
  | v16 | v17 | v18 | v19 | v20 | v21 | v22 | v23 | v24 | v25 | v26 | v27 | v28 | v29 | v30 | v31
  deriving BEq, Repr

inductive VecWidth where
  | w128 | w256
  | w512
  deriving BEq, ReflBEq, LawfulBEq, Repr

inductive ScalarOp where
  | crc32 | popcnt | tzcnt | lzcnt | bsf | bsr
  deriving BEq, Repr

inductive VecLoadOp where
  | vmovdqa | vmovdqu | vmovd | vmovq | vpmovzxbd | vpmovzxbw | vpbroadcastb | vpbroadcastw
  | vpbroadcastd | vpbroadcastq | movd | movq
  | vmovss | vmovups | vmovaps | vbroadcastss
  | vmovdqu8 | vmovdqu32 | vmovdqu64 | vmovdqa32 | vmovdqa64
  | movss | movsd | vmovsd
  | vpmovsxbd | vpmovsxbw | vcvtph2ps | vcvtdq2ps | vcvtps2dq | vsqrtps
  | vbroadcasti128
  deriving BEq, Repr

inductive VecStoreOp where
  | vmovdqa | vmovdqu | vmovd | vmovq | movd | movq
  | vmovss | vmovups | vmovaps
  | vmovdqu8 | vmovdqu32 | vmovdqu64 | vmovdqa32 | vmovdqa64
  | movss | movsd | vmovsd
  | vpmovdb
  deriving BEq, Repr

inductive GprToVecOp where
  | vmovd | vmovq | movd | movq
  | cvtsi2ss | cvtsi2sd
  deriving BEq, Repr

inductive VecToGprOp where
  | vmovd | vmovq | movd | movq | vpmovmskb | vmovmskpd | vmovmskps
  | cvttss2si | cvttsd2si
  deriving BEq, Repr

inductive VecRROp where
  | vmovdqa | vmovdqu | vmovq | vpbroadcastb | vpbroadcastw | vpbroadcastd | vpbroadcastq
  | vpmovzxbd | vpmovzxbw | vptest | vpabsw
  | vmovups | vmovaps | vbroadcastss
  | vmovdqu8 | vmovdqu32 | vmovdqu64 | vmovdqa32 | vmovdqa64
  | vpmovsxbd | vpmovsxbw | vcvtph2ps | vcvtdq2ps | vcvtps2dq | vsqrtps | vpabsb | vpmovdb
  | vpmovsxwd | vpmovzxwd
  deriving BEq, Repr

inductive VecRRROp where
  | vpand | vpandn | vpor | vpxor | vpcmpeqb | vpcmpeqw | vpcmpeqd | vpcmpeqq | vpaddb | vpaddw
  | vpaddd | vpaddq | vpsubb | vpsubw | vpsubd | vpsubq | vpmulld | vpmaddubsw | vpmaddwd
  | vpsadbw | vpshufb | vpunpcklbw | vpunpckhbw | vpslld | vpsrld | vpsrad | vpminub | vpmaxub
  | vpminsd | vpmaxsd | vpminsw | vpmaxsw | vpcmpgtw
  | vaddss | vsubss | vmulss | vminss | vmaxss
  | vaddps | vsubps | vmulps | vminps | vmaxps
  | vfmadd231ps
  | vpandd | vpord | vpxord
  | vdivss | vmovss | vmovsd
  | vpdpbusd | vpsignb | vdivps | vpackssdw | vpacksswb | vpermd
  | vpsllw | vpsrlw | vpmullw | vpackuswb | vpcmpgtb | vpcmpgtd | vaddpd
  | vpunpcklwd | vpunpckhwd | vpunpckldq | vpunpckhdq | vpunpcklqdq | vpunpckhqdq
  | vpackusdw | vpmulhrsw | vpmulhuw | vpmulhw | vpmuludq | vpavgb
  | vpaddsw | vpaddusb | vpsubsw | vpsubusb | vpmaxsb | vpminsb
  | vpminuw | vphaddd | vpsignw | vpsllvd | vpsravd | vpsrlvd
  | vpsraw | vaesenc | vaesenclast
  | vpermb | vpermi2b
  deriving BEq, Repr

inductive VecMaskRROp where
  | vpcompressb | vpexpandb
  deriving BEq, Repr

/-- Unaligned reads with a register left operand, including VNNI m32bcst. -/
inductive VecMemAluOp where
  | vpaddb | vpaddw | vpaddd | vpsubb | vpsubw | vpsubd | vpand | vpor | vpxor
  | vpmaddwd | vpmaddubsw | vpmaxsd | vpminsd | vpminsw | vpmaxsw | vpcmpgtw
  | vaddps | vsubps | vmulps | vminps | vmaxps
  | vfmadd231ps
  | vpandd | vpord | vpxord
  | vpdpbusd | vpmulld | vpshufb | vdivps
  | vpmullw | vpackuswb | vpcmpgtb | vpcmpgtd | vaddpd
  deriving BEq, ReflBEq, LawfulBEq, Repr

inductive VecRRIOp where
  | vpshufd | vextracti128 | vpslld | vpsrld | vpsrad | vpsllw | vpsrlw | vpsraw
  | vextracti64x4
  | vpermq | vpshuflw | vpslldq | vpsrldq | vpsrlq | vaeskeygenassist
  deriving BEq, Repr

inductive VecRRRIOp where
  | vpalignr | vpblendd | vpblendw | vperm2i128 | vinserti128 | vpclmulqdq
  deriving BEq, Repr

inductive FenceOp where
  | lfence | sfence | mfence
  deriving BEq, Repr

structure VecOperand where
  reg : VecReg
  w : VecWidth
  deriving BEq, Repr

structure Address where
  base : Option Reg
  index : Option Reg
  scale : UInt8
  disp : Int64
  globalRid : Option UInt32
  deriving BEq, Repr

structure Mem where
  addr : Address
  width : Width
  deriving BEq, Repr

structure VecMem where
  addr : Address
  bytes : UInt8
  deriving BEq, Repr

/-- Legacy SSE/SSE2 scalar register instructions. Arithmetic is destructive
and leaves the upper lanes untouched. -/
inductive SseOp where
  | movss | movsd | addss | addsd | subss | subsd | mulss | mulsd | divss | divsd
  | minss | minsd | maxss | maxsd | sqrtss | sqrtsd | cvtss2sd | cvtsd2ss | ucomiss | ucomisd | movaps
  deriving BEq, Repr

/-- Legacy SHA-NI reads the old destination and preserves its upper lanes.
    SHA256RNDS2 also reads XMM0. Neither the implicit register nor an
    alternate width can be selected by a wire operand. -/
inductive ShaOp where
  | sha256rnds2 | sha256msg1 | sha256msg2
  deriving BEq, Repr

inductive VecPureOp where
  | sha (op : ShaOp) (dst src : VecOperand)
  | sse (op : SseOp) (dst src : VecOperand)
  | vzeroupper
  | rr (op : VecRROp) (dst src : VecOperand)
  | rrr (op : VecRRROp) (dst lhs rhs : VecOperand)
  | rri (op : VecRRIOp) (dst src : VecOperand) (imm : UInt8)
  | rrri (op : VecRRRIOp) (dst lhs rhs : VecOperand) (imm : UInt8)
  | vpblendvb (dst lhs rhs mask : VecOperand)
  | maskRR (op : VecMaskRROp) (dst src : VecOperand) (mask : MaskReg) (zeroing : Bool)
  deriving BEq, Repr

inductive CallArg where
  | scalar
  | ptr (reg : Reg) (minBytes : UInt32) (writable : Bool)
  | slice (ptrReg lenReg : Reg) (elemSize : UInt32) (writable : Bool)
  deriving BEq, Repr

end Mach

open Mach (VecMemAluOp VecOperand VecPureOp VecLoadOp VecStoreOp VecToGprOp GprToVecOp ScalarOp FenceOp CallArg)

inductive MachInsn where
  | nop
  | trap
  | ret
  | fence (op : FenceOp)
  /-- A cache hint. The CPU suppresses every fault, so the address is not an access. -/
  | prefetcht0 (addr : Mach.Address)
  | movReg (w : Width) (dst src : Reg)
  | movImm (w : Width) (dst : Reg) (imm : Int64)
  | movzxReg (dstW srcW : Width) (dst src : Reg)
  | movsxReg (dstW srcW : Width) (dst src : Reg)
  | cmovReg (cond : Cond) (w : Width) (dst src : Reg)
  | xchg (w : Width) (lhs rhs : Reg)
  | movzxMem (dstW : Width) (dst : Reg) (mem : Mach.Mem)
  | movsxMem (dstW : Width) (dst : Reg) (mem : Mach.Mem)
  | loadMem (w : Width) (dst : Reg) (mem : Mach.Mem)
  | storeReg (w : Width) (mem : Mach.Mem) (src : Reg)
  | storeImm (w : Width) (mem : Mach.Mem) (imm : Int64)
  | lea (w : Width) (dst : Reg) (mem : Mach.Mem)
  | aluReg (op : AluOp) (w : Width) (dst src : Reg)
  | aluImm (op : AluOp) (w : Width) (dst : Reg) (imm : Int64)
  | aluMem (op : AluOp) (dst : Reg) (mem : Mach.Mem)
  | incDec (isInc : Bool) (w : Width) (dst : Reg)
  | unaryNot (dst : Reg)
  | neg (w : Width) (dst : Reg)
  | bswap (w : Width) (dst : Reg)
  | scalarReg (op : ScalarOp) (w : Width) (dst src : Reg)
  | scalarMem (op : ScalarOp) (dst : Reg) (mem : Mach.Mem)
  | rotateCL (right : Bool) (w : Width) (dst : Reg)
  | shlx (w : Width) (dst src count : Reg)
  | bzhi (w : Width) (dst src count : Reg)
  | kmovFromGpr (w : MaskWidth) (dst : MaskReg) (src : Reg)
  | kmovToGpr (w : MaskWidth) (dst : Reg) (src : MaskReg)
  | maskAlu (op : MaskAluOp) (w : MaskWidth) (dst lhs rhs : MaskReg)
  | shrx (w : Width) (dst src count : Reg)
  | sarx (w : Width) (dst src count : Reg)
  | imulReg (w : Width) (dst src : Reg)
  | imulImm (w : Width) (dst src : Reg) (imm : Int64)
  | cqo (w : Width)
  | divU (w : Width) (divisor : Reg)
  | divS (w : Width) (divisor : Reg)
  | mul (w : Width) (src : Reg)
  | cmpReg (w : Width) (lhs rhs : Reg)
  | cmpImm (w : Width) (lhs : Reg) (imm : Int64)
  | cmpMem (lhs : Reg) (mem : Mach.Mem) (reverse : Bool)
  | testReg (w : Width) (lhs rhs : Reg)
  | jmp (targetPc : UInt32)
  | jcc (cond : Cond) (targetPc : UInt32)
  | jmpTable (idx scratch base : Reg) (defaultPc : UInt32) (targets : Array UInt32)
  | stackStore (reg : Reg) (disp : Int64) (isPush : Bool)
  | stackLoad (reg : Reg) (disp : Int64) (isPop : Bool)
  | stackArrLoad (w : Width) (dst : Reg) (baseDisp : Int64) (index : Reg) (scale : UInt8)
  | stackArrStore (w : Width) (baseDisp : Int64) (index : Reg) (scale : UInt8) (src : Reg)
  | callerStackLoad (w : Width) (dst : Reg) (callerOff : UInt32)
  | stackZero (bytes : UInt32)
  | adjRsp (delta : Int64)
  | callSafe (callee : UInt32) (io : Bool) (args : Array CallArg) (tailCall : Bool)
  | tailCallTable (idx scratch base : Reg) (defaultCallee : UInt32) (targets : Array UInt32)
      (io : Bool) (args : Array CallArg)
  | assertOrder (lhs rhs : Reg) (strict : Bool)
  | ioSubmit (reg : Reg)
  | ioReclaim (reg : Reg)
  | vecLoadMasked (op : VecLoadOp) (dst : VecOperand) (mask : MaskReg) (zeroing : Bool) (mem : Mach.VecMem)
  | vecStoreMasked (op : VecStoreOp) (src : VecOperand) (mask : MaskReg) (mem : Mach.VecMem)
  | vecToMask (dst : MaskReg) (src : VecOperand)
  | vecCmpMask (signedGt : Bool) (dst : MaskReg) (lhs rhs : VecOperand)
  | vecLoad (op : VecLoadOp) (aligned : Bool) (dst : VecOperand) (mem : Mach.VecMem)
  | vecStore (op : VecStoreOp) (aligned : Bool) (src : VecOperand) (mem : Mach.VecMem)
  | gprToVec (op : GprToVecOp) (dst : VecOperand) (src : Reg) (w : Width)
  | vecToGpr (op : VecToGprOp) (dst : Reg) (src : VecOperand) (w outW : Width)
  | vecPure (op : VecPureOp)
  | vecPtestMem (lhs : VecOperand) (mem : Mach.VecMem)
  | setcc (dst : Reg) (cond : Cond)
  | adcReg (sub : Bool) (w : Width) (dst src : Reg)
  | vecAluMem (op : VecMemAluOp) (dst lhs : VecOperand) (mem : Mach.VecMem)
  deriving BEq, Repr

/-! Permanent wire numbers. Never recycle a retired tag. The kind selects
    an untagged record, a one-byte discriminant or a UInt16 instruction tag.
    Field types are inferred from the constructors by wireType%. -/
namespace Mach

def regWire := wireType% Reg byte [
  0:rax(), 1:rbx(), 2:rcx(), 3:rdx(), 4:rsi(), 5:rdi(), 6:rbp(), 7:rsp(), 8:r8(), 9:r9(), 10:r10(),
  11:r11(), 12:r12(), 13:r13(), 14:r14(), 15:r15()]
instance : WireField Reg := regWire.asField

def maskRegWire := wireType% MaskReg byte [
  0:k0(), 1:k1(), 2:k2(), 3:k3(), 4:k4(), 5:k5(), 6:k6(), 7:k7()]
instance : WireField MaskReg := maskRegWire.asField

def maskWidthWire := wireType% MaskWidth byte [0:w16(), 1:w32(), 2:w64()]
instance : WireField MaskWidth := maskWidthWire.asField

def maskAluOpWire := wireType% MaskAluOp byte [0:kand(), 1:kor(), 2:kxor(), 3:knot()]
instance : WireField MaskAluOp := maskAluOpWire.asField

def widthWire := wireType% Width byte [
  0:w8(), 1:w16(), 2:w32(), 3:w64()]
instance : WireField Width := widthWire.asField

def aluOpWire := wireType% AluOp byte [
  0:add(), 1:sub(), 2:and(), 3:or(), 4:xor(), 5:shl(), 6:shr(), 7:sar()]
instance : WireField AluOp := aluOpWire.asField

def condWire := wireType% Cond byte [
  0:sign(), 1:notSign(), 2:eq(), 3:ne(), 4:ltU(), 5:geU(), 6:gtU(), 7:leU(), 8:ltS(), 9:geS(),
  10:gtS(), 11:leS(), 12:overflow(), 13:noOverflow()]
instance : WireField Cond := condWire.asField

def vecRegWire := wireType% VecReg byte [
  0:v0(), 1:v1(), 2:v2(), 3:v3(), 4:v4(), 5:v5(), 6:v6(), 7:v7(), 8:v8(), 9:v9(), 10:v10(),
  11:v11(), 12:v12(), 13:v13(), 14:v14(), 15:v15(),
  16:v16(), 17:v17(), 18:v18(), 19:v19(), 20:v20(), 21:v21(), 22:v22(), 23:v23(),
  24:v24(), 25:v25(), 26:v26(), 27:v27(), 28:v28(), 29:v29(), 30:v30(), 31:v31()]
instance : WireField VecReg := vecRegWire.asField

def vecWidthWire := wireType% VecWidth byte [
  0:w128(), 1:w256(),
  2:w512()]
instance : WireField VecWidth := vecWidthWire.asField

def scalarOpWire := wireType% ScalarOp byte [
  0:crc32(), 1:popcnt(), 2:tzcnt(), 3:lzcnt(), 4:bsf(), 5:bsr()]
instance : WireField ScalarOp := scalarOpWire.asField

def vecLoadOpWire := wireType% VecLoadOp byte [
  0:vmovdqa(), 1:vmovdqu(), 2:vmovd(), 3:vmovq(), 4:vpmovzxbd(), 5:vpmovzxbw(), 6:vpbroadcastb(),
  7:vpbroadcastw(), 8:vpbroadcastd(), 9:vpbroadcastq(), 10:movd(), 11:movq(),
  12:vmovss(), 13:vmovups(), 14:vmovaps(), 15:vbroadcastss(),
  16:vmovdqu8(), 17:vmovdqu32(), 18:vmovdqu64(), 19:vmovdqa32(), 20:vmovdqa64(),
  21:movss(), 22:movsd(), 23:vmovsd(),
  24:vpmovsxbd(), 25:vpmovsxbw(), 26:vcvtph2ps(), 27:vcvtdq2ps(), 28:vcvtps2dq(), 29:vsqrtps(),
  30:vbroadcasti128()]
instance : WireField VecLoadOp := vecLoadOpWire.asField

def vecStoreOpWire := wireType% VecStoreOp byte [
  0:vmovdqa(), 1:vmovdqu(), 2:vmovd(), 3:vmovq(), 4:movd(), 5:movq(),
  6:vmovss(), 7:vmovups(), 8:vmovaps(),
  9:vmovdqu8(), 10:vmovdqu32(), 11:vmovdqu64(), 12:vmovdqa32(), 13:vmovdqa64(),
  14:movss(), 15:movsd(), 16:vmovsd(),
  17:vpmovdb()]
instance : WireField VecStoreOp := vecStoreOpWire.asField

def gprToVecOpWire := wireType% GprToVecOp byte [
  0:vmovd(), 1:vmovq(), 2:movd(), 3:movq(),
  4:cvtsi2ss(), 5:cvtsi2sd()]
instance : WireField GprToVecOp := gprToVecOpWire.asField

def vecToGprOpWire := wireType% VecToGprOp byte [
  0:vmovd(), 1:vmovq(), 2:movd(), 3:movq(), 4:vpmovmskb(), 5:vmovmskpd(), 6:vmovmskps(),
  7:cvttss2si(), 8:cvttsd2si()]
instance : WireField VecToGprOp := vecToGprOpWire.asField

def vecRROpWire := wireType% VecRROp byte [
  0:vmovdqa(), 1:vmovdqu(), 2:vmovq(), 3:vpbroadcastb(), 4:vpbroadcastw(), 5:vpbroadcastd(),
  6:vpbroadcastq(), 7:vpmovzxbd(), 8:vpmovzxbw(), 9:vptest(), 10:vpabsw(),
  11:vmovups(), 12:vmovaps(), 13:vbroadcastss(),
  14:vmovdqu8(), 15:vmovdqu32(), 16:vmovdqu64(), 17:vmovdqa32(), 18:vmovdqa64(),
  19:vpmovsxbd(), 20:vpmovsxbw(), 21:vcvtph2ps(), 22:vcvtdq2ps(), 23:vcvtps2dq(), 24:vsqrtps(), 25:vpabsb(), 26:vpmovdb(),
  27:vpmovsxwd(), 28:vpmovzxwd()]
instance : WireField VecRROp := vecRROpWire.asField

def vecRRROpWire := wireType% VecRRROp byte [
  0:vpand(), 1:vpandn(), 2:vpor(), 3:vpxor(), 4:vpcmpeqb(), 5:vpcmpeqw(), 6:vpcmpeqd(),
  7:vpcmpeqq(), 8:vpaddb(), 9:vpaddw(), 10:vpaddd(), 11:vpaddq(), 12:vpsubb(), 13:vpsubw(),
  14:vpsubd(), 15:vpsubq(), 16:vpmulld(), 17:vpmaddubsw(), 18:vpmaddwd(), 19:vpsadbw(),
  20:vpshufb(), 21:vpunpcklbw(), 22:vpunpckhbw(), 23:vpslld(), 24:vpsrld(), 25:vpsrad(),
  26:vpminub(), 27:vpmaxub(), 28:vpminsd(), 29:vpmaxsd(), 30:vpminsw(), 31:vpmaxsw(), 32:vpcmpgtw(),
  33:vaddss(), 34:vsubss(), 35:vmulss(), 36:vminss(), 37:vmaxss(),
  38:vaddps(), 39:vsubps(), 40:vmulps(), 41:vminps(), 42:vmaxps(),
  43:vfmadd231ps(),
  44:vpandd(), 45:vpord(), 46:vpxord(),
  47:vdivss(), 48:vmovss(), 49:vmovsd(),
  50:vpdpbusd(), 51:vpsignb(), 52:vdivps(), 53:vpackssdw(), 54:vpacksswb(), 55:vpermd(),
  56:vpsllw(), 57:vpsrlw(), 58:vpmullw(), 59:vpackuswb(), 60:vpcmpgtb(), 61:vpcmpgtd(), 62:vaddpd(),
  63:vpunpcklwd(), 64:vpunpckhwd(), 65:vpunpckldq(), 66:vpunpckhdq(), 67:vpunpcklqdq(),
  68:vpunpckhqdq(), 69:vpackusdw(), 70:vpmulhrsw(), 71:vpmulhuw(), 72:vpmulhw(),
  73:vpmuludq(), 74:vpavgb(), 75:vpaddsw(), 76:vpaddusb(), 77:vpsubsw(),
  78:vpsubusb(), 79:vpmaxsb(), 80:vpminsb(), 81:vpminuw(), 82:vphaddd(),
  83:vpsignw(), 84:vpsllvd(), 85:vpsravd(), 86:vpsrlvd(), 87:vpsraw(),
  88:vaesenc(), 89:vaesenclast(), 90:vpermb(), 91:vpermi2b()]
instance : WireField VecRRROp := vecRRROpWire.asField

def vecMaskRROpWire := wireType% VecMaskRROp byte [0:vpcompressb(), 1:vpexpandb()]
instance : WireField VecMaskRROp := vecMaskRROpWire.asField

def vecRRIOpWire := wireType% VecRRIOp byte [
  0:vpshufd(), 1:vextracti128(), 2:vpslld(), 3:vpsrld(), 4:vpsrad(), 5:vpsllw(), 6:vpsrlw(), 7:vpsraw(),
  8:vextracti64x4(), 9:vpermq(), 10:vpshuflw(), 11:vpslldq(), 12:vpsrldq(), 13:vpsrlq(),
  14:vaeskeygenassist()]
instance : WireField VecRRIOp := vecRRIOpWire.asField

def vecRRRIOpWire := wireType% VecRRRIOp byte [
  0:vpalignr(), 1:vpblendd(), 2:vpblendw(), 3:vperm2i128(), 4:vinserti128(), 5:vpclmulqdq()]
instance : WireField VecRRRIOp := vecRRRIOpWire.asField

def vecMemAluOpWire := wireType% VecMemAluOp byte [
  0:vpaddb(), 1:vpaddw(), 2:vpaddd(), 3:vpsubb(), 4:vpsubw(), 5:vpsubd(), 6:vpand(),
  7:vpor(), 8:vpxor(), 9:vpmaddwd(), 10:vpmaddubsw(), 11:vpmaxsd(), 12:vpminsd(),
  13:vpminsw(), 14:vpmaxsw(), 15:vpcmpgtw(),
  16:vaddps(), 17:vsubps(), 18:vmulps(), 19:vminps(), 20:vmaxps(),
  21:vfmadd231ps(),
  22:vpandd(), 23:vpord(), 24:vpxord(),
  25:vpdpbusd(), 26:vpmulld(), 27:vpshufb(), 28:vdivps(),
  29:vpmullw(), 30:vpackuswb(), 31:vpcmpgtb(), 32:vpcmpgtd(), 33:vaddpd()]
instance : WireField VecMemAluOp := vecMemAluOpWire.asField

def fenceOpWire := wireType% FenceOp byte [
  0:lfence(), 1:sfence(), 2:mfence()]
instance : WireField FenceOp := fenceOpWire.asField

def vecOperandWire := wireType% VecOperand record [
  0:mk(reg, w)]
instance : WireField VecOperand := vecOperandWire.asField

def addressWire := wireType% Address record [
  0:mk(base, index, scale, disp, globalRid)]
instance : WireField Address := addressWire.asField

def memWire := wireType% Mem record [
  0:mk(addr, width)]
instance : WireField Mem := memWire.asField

def vecMemWire := wireType% VecMem record [
  0:mk(addr, bytes)]
instance : WireField VecMem := vecMemWire.asField

def sseOpWire := wireType% SseOp byte [
  0:movss(), 1:movsd(), 2:addss(), 3:addsd(),
  4:subss(), 5:subsd(), 6:mulss(), 7:mulsd(),
  8:divss(), 9:divsd(), 10:minss(), 11:minsd(),
  12:maxss(), 13:maxsd(), 14:sqrtss(), 15:sqrtsd(),
  16:cvtss2sd(), 17:cvtsd2ss(), 18:ucomiss(), 19:ucomisd(), 20:movaps()]
instance : WireField SseOp := sseOpWire.asField

def shaOpWire := wireType% ShaOp byte [
  0:sha256rnds2(), 1:sha256msg1(), 2:sha256msg2()]
instance : WireField ShaOp := shaOpWire.asField

def vecPureOpWire := wireType% VecPureOp byte [
  0:vzeroupper(),
  1:rr(op, dst, src),
  2:rrr(op, dst, lhs, rhs),
  3:rri(op, dst, src, imm), 4:sse(op, dst, src),
  5:rrri(op, dst, lhs, rhs, imm), 6:vpblendvb(dst, lhs, rhs, mask),
  7:sha(op, dst, src), 8:maskRR(op, dst, src, mask, zeroing)]
instance : WireField VecPureOp := vecPureOpWire.asField

/-- Single-byte opcode tags emitted by the schema must decode back to the
    same typed operation, consuming exactly one byte. -/
def tagRoundtrip {α : Type} (t : WireType α) (op : α) : Prop :=
  let b := ByteArray.mk #[(t.tagOf op).toUInt8]
  t.asField.read.run ⟨b, 0⟩ = some (op, ⟨b, 1⟩)

theorem ShaOp.tag_roundtrip (op : ShaOp) : tagRoundtrip shaOpWire op := by
  cases op <;> rfl

theorem VecRRRIOp.tag_roundtrip (op : VecRRRIOp) : tagRoundtrip vecRRRIOpWire op := by
  cases op <;> rfl

theorem VecRRIOp.tag_roundtrip (op : VecRRIOp) : tagRoundtrip vecRRIOpWire op := by
  cases op <;> rfl

theorem VecRROp.tag_roundtrip (op : VecRROp) : tagRoundtrip vecRROpWire op := by
  cases op <;> rfl

theorem VecLoadOp.tag_roundtrip (op : VecLoadOp) : tagRoundtrip vecLoadOpWire op := by
  cases op <;> rfl

theorem VecMaskRROp.tag_roundtrip (op : VecMaskRROp) : tagRoundtrip vecMaskRROpWire op := by
  cases op <;> rfl

theorem MaskAluOp.tag_roundtrip (op : MaskAluOp) : tagRoundtrip maskAluOpWire op := by
  cases op <;> rfl

set_option maxHeartbeats 2000000 in
theorem VecRRROp.tag_roundtrip (op : VecRRROp) : tagRoundtrip vecRRROpWire op := by
  cases op <;> rfl

/-- Exercise both four-operand wire layouts, including the XMM view
    and every possible immediate or mask register. -/
theorem VecPureOp.rrri_roundtrip (op : VecRRRIOp) (imm : UInt8) :
    let w := if op == .vpclmulqdq then VecWidth.w128 else .w256
    let rhs : VecOperand := ⟨.v11, if op == .vinserti128 then .w128 else w⟩
    let ins := VecPureOp.rrri op ⟨.v9, w⟩ ⟨.v10, w⟩ rhs imm
    let b := ByteArray.mk #[(vecPureOpWire.tagOf ins).toUInt8, (vecRRRIOpWire.tagOf op).toUInt8,
      9, (vecWidthWire.tagOf w).toUInt8, 10, (vecWidthWire.tagOf w).toUInt8, 11, (vecWidthWire.tagOf rhs.w).toUInt8, imm]
    vecPureOpWire.asField.read.run ⟨b, 0⟩ = some (ins, ⟨b, 9⟩) := by
  cases op <;> rfl

theorem VecPureOp.vpblendvb_roundtrip (mask : VecReg) :
    let ins := VecPureOp.vpblendvb ⟨.v9, .w256⟩ ⟨.v10, .w256⟩ ⟨.v11, .w256⟩ ⟨mask, .w256⟩
    let b := ByteArray.mk #[(vecPureOpWire.tagOf ins).toUInt8, 9, 1, 10, 1, 11, 1,
      (vecRegWire.tagOf mask).toUInt8, 1]
    vecPureOpWire.asField.read.run ⟨b, 0⟩ = some (ins, ⟨b, 9⟩) := by
  cases mask <;> rfl

def callArgWire := wireType% CallArg byte [
  0:scalar(),
  1:ptr(reg, minBytes, writable),
  2:slice(ptrReg, lenReg, elemSize, writable)]
instance : WireField CallArg := callArgWire.asField

def machInsnWire := wireType% MachInsn word [
  0x0001:nop(),
  0x0002:trap(),
  0x0003:ret(),
  0x0004:fence(op),
  0x0005:prefetcht0(addr),
  0x0010:movReg(w, dst, src),
  0x0011:movImm(w, dst, imm),
  0x0012:movzxReg(dstW, srcW, dst, src),
  0x0013:movsxReg(dstW, srcW, dst, src),
  0x0014:cmovReg(cond, w, dst, src),
  0x0015:xchg(w, lhs, rhs),
  0x0020:movzxMem(dstW, dst, mem),
  0x0021:movsxMem(dstW, dst, mem),
  0x0022:loadMem(w, dst, mem),
  0x0023:storeReg(w, mem, src),
  0x0024:storeImm(w, mem, imm),
  0x0025:lea(w, dst, mem),
  0x0030:aluReg(op, w, dst, src),
  0x0031:aluImm(op, w, dst, imm),
  0x0032:aluMem(op, dst, mem),
  0x0033:incDec(isInc, w, dst),
  0x0034:unaryNot(dst),
  0x0035:neg(w, dst),
  0x0036:bswap(w, dst),
  0x0037:scalarReg(op, w, dst, src),
  0x0038:scalarMem(op, dst, mem),
  0x0040:rotateCL(right, w, dst),
  0x0041:shlx(w, dst, src, count),
  0x0042:shrx(w, dst, src, count),
  0x0043:sarx(w, dst, src, count),
  0x0044:bzhi(w, dst, src, count),
  0x0045:kmovFromGpr(w, dst, src),
  0x0046:kmovToGpr(w, dst, src),
  0x0047:maskAlu(op, w, dst, lhs, rhs),
  0x0050:imulReg(w, dst, src),
  0x0051:imulImm(w, dst, src, imm),
  0x0052:cqo(w),
  0x0053:divU(w, divisor),
  0x0054:divS(w, divisor),
  0x0055:mul(w, src),
  0x0060:cmpReg(w, lhs, rhs),
  0x0061:cmpImm(w, lhs, imm),
  0x0062:cmpMem(lhs, mem, reverse),
  0x0063:testReg(w, lhs, rhs),
  0x0064:jmp(targetPc),
  0x0065:jcc(cond, targetPc),
  0x0066:jmpTable(idx, scratch, base, defaultPc, targets),
  0x0070:stackStore(reg, disp, isPush),
  0x0071:stackLoad(reg, disp, isPop),
  0x0072:stackArrLoad(w, dst, baseDisp, index, scale),
  0x0073:stackArrStore(w, baseDisp, index, scale, src),
  0x0074:callerStackLoad(w, dst, callerOff),
  0x0075:adjRsp(delta), 0x0076:stackZero(bytes),
  0x0080:callSafe(callee, io, args, tailCall),
  0x0081:ioSubmit(reg),
  0x0082:ioReclaim(reg),
  0x0083:assertOrder(lhs, rhs, strict),
  0x0084:tailCallTable(idx, scratch, base, defaultCallee, targets, io, args),
  0x0090:vecLoad(op, aligned, dst, mem),
  0x0091:vecStore(op, aligned, src, mem),
  0x0092:gprToVec(op, dst, src, w),
  0x0093:vecToGpr(op, dst, src, w, outW),
  0x0094:vecPure(op),
  0x0095:vecPtestMem(lhs, mem),
  0x0096:vecAluMem(op, dst, lhs, mem),
  0x0097:vecLoadMasked(op, dst, mask, zeroing, mem),
  0x0098:vecStoreMasked(op, src, mask, mem),
  0x0099:vecToMask(dst, src),
  0x009a:vecCmpMask(signedGt, dst, lhs, rhs),
  0x009b:setcc(dst, cond), 0x009c:adcReg(sub, w, dst, src)]
instance : WireField MachInsn := machInsnWire.asField

end Mach

open Mach in
def machSchema : List WireSchema := [
  maskRegWire.schema, maskWidthWire.schema, maskAluOpWire.schema, regWire.schema, widthWire.schema, aluOpWire.schema, condWire.schema, vecRegWire.schema,
  vecWidthWire.schema, scalarOpWire.schema, vecLoadOpWire.schema, vecStoreOpWire.schema,
  gprToVecOpWire.schema, vecToGprOpWire.schema, vecRROpWire.schema, vecRRROpWire.schema,
  vecMaskRROpWire.schema, vecRRIOpWire.schema, vecRRRIOpWire.schema, vecMemAluOpWire.schema, fenceOpWire.schema, vecOperandWire.schema, addressWire.schema,
  memWire.schema, vecMemWire.schema, sseOpWire.schema, shaOpWire.schema, vecPureOpWire.schema, callArgWire.schema, machInsnWire.schema]

def machWireMagic : UInt32 := 0x314d574d -- "MWM1", little endian
def machWireVersion : UInt16 := 1

#guard machSchema.all fun t =>
  let tags := t.cases.map (·.tag)
  tags.eraseDups == tags && match t.kind with
  | .record => tags == [0]
  | .byte => tags.all (· < 256)
  | .word => !tags.isEmpty

/-- FNV-1a over the UTF-8 schema, including all nested discriminants.
    Field names distinguish swaps of operands with identical types. -/
def machSchemaFingerprint : UInt64 :=
  let table := machSchema.map fun t =>
    let kind := match t.kind with
      | .record => "record" | .byte => "u8" | .word => "u16"
    let rows := t.cases.map fun c =>
      let fields := c.fields.map fun (n, ty) => n ++ ":" ++ ty
      s!"{c.tag}:{c.name}({String.intercalate "," fields})"
    s!"{t.name}:{kind}[{String.intercalate ";" rows}]"
  (String.intercalate "\n" table).toUTF8.data.foldl
    (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037

namespace Mach

def Address.toMem (a : Address) (width : Width) : MemOp :=
  ⟨a.base, a.index, a.scale.toNat, a.disp.toInt, a.globalRid.map UInt32.toNat, width⟩

def Mem.toMem (m : Mem) : MemOp := m.addr.toMem m.width

/-- Narrow local slots use the same one-element array semantics as parseInsn.
    Only these scalar forms may use an unindexed RSP-relative address. -/
def Mem.narrowSlot (m : Mem) : Bool :=
  m.addr.base == some .rsp && m.addr.index.isNone && m.addr.globalRid.isNone &&
  m.addr.scale == 1 && m.addr.disp >= 0 && m.addr.disp <= 2147483647 && m.width != .w64

def VecMem.toMem (m : VecMem) : MallowCert.VecMem :=
  let size : MallowCert.VecWidth := match m.bytes with
    | 1 => .narrow .w8 | 2 => .narrow .w16 | 4 => .narrow .w32 | 8 => .narrow .w64
    | 16 => .w128 | 32 => .w256 | _ => .w512 -- wellFormed permits only 64 here
  ⟨m.addr.toMem .w64, size⟩

def arrayMem (w : Width) (d : Int64) (i : Reg) (s : UInt8) : MemOp :=
  ⟨some .rsp, some i, s.toNat, d.toInt, none, w⟩

def CallArg.toCheck : CallArg → CallArgCheck
  | .scalar => .scalar
  | .ptr r n wr => .ptrRegion r n.toNat wr []
  | .slice p l n wr => .sliceRegion p l n.toNat wr

def VecOperand.number (v : VecOperand) := (vecRegWire.tagOf v.reg).toUInt8

def VecOperand.index (v : VecOperand) : Fin 32 := ⟨v.number.toNat % 32, Nat.mod_lt _ (by decide)⟩

def VecLoadOp.maskLane : VecLoadOp → Nat
  | .vmovdqu8 => 1 | .vmovdqu32 | .vmovups => 4 | .vmovdqu64 => 8 | _ => 0

def VecStoreOp.maskLane : VecStoreOp → Nat
  | .vmovdqu8 => 1 | .vmovdqu32 | .vmovups => 4 | .vmovdqu64 => 8 | _ => 0

def ScalarOp.project (op : ScalarOp) (d : Reg) (src : ScalarSrc) : Insn :=
  match op with
  | .crc32 => .crc32 d src
  | .popcnt => .count .popcnt d src
  | .tzcnt => .count .tzcnt d src
  | .lzcnt => .count .lzcnt d src
  | .bsf => .count .bsf d src
  | .bsr => .count .bsr d src

end Mach

/-- Projection for well-formed instructions. The safety semantics quantifies
    over vector results, but PTEST must also invalidate the modeled flags.
    MWC1 supplies the resolved name. Structural checks ignore the name. -/
def MachInsn.toInsn (ins : MachInsn) (calleeName : String := "") (names : Array String := #[]) : Insn :=
  match ins with
  | .nop | .fence _ | .prefetcht0 _ => .nop
  | .trap => .trap
  | .ret => .ret
  | .movReg w d s => .movReg w d s
  | .movImm w d i => .movImm w d i.toInt
  | .movzxReg w v d s => .movzxReg w v d s
  | .movsxReg w v d s => .movsxReg w v d s
  | .cmovReg c w d s => .cmovReg c w d s
  | .xchg w l r => .xchg w l r
  | .movzxMem w d m => if m.narrowSlot then .arrLoad w d m.toMem else .movzxMem w d m.toMem
  | .movsxMem w d m => .movsxMem w d m.toMem
  | .loadMem w d m => if m.narrowSlot then .arrLoad w d m.toMem else .loadMem w d m.toMem
  | .storeReg w m s => if m.narrowSlot then .arrStore m.toMem (some s) 0 else .storeReg w m.toMem s
  | .storeImm w m i => .storeImm w m.toMem i.toInt
  | .lea w d m => .lea w d m.toMem
  | .aluReg op w d s => .aluReg op w d s
  | .aluImm op w d i => .aluImm op w d i.toInt
  | .aluMem op d m => .aluMem op d m.toMem
  | .incDec b w d => .incDec b w d
  | .unaryNot d => .unary64 d none
  | .neg w d => .neg w d
  | .bswap w d => .bswap w d
  | .scalarReg op w d s => op.project d (.reg w s)
  | .scalarMem op d m => op.project d (.mem m.toMem)
  | .rotateCL b w d => .rotateCL b w d
  | .shlx w d s c => .shlx w d s c
  | .bzhi w d s c => .bzhi w d s c
  | .kmovFromGpr w k r => .kmovFromGpr w k r
  | .kmovToGpr w d k => .kmovToGpr w d k
  | .maskAlu op w d l r => .maskAlu op w d l r
  | .vecToMask k _ | .vecCmpMask _ k _ _ => .vecToMask k
  | .vecLoadMasked op d k z m => .maskedMove false op.maskLane d.index k z m.toMem
  | .vecStoreMasked op s k m => .maskedMove true op.maskLane s.index k false m.toMem
  | .shrx w d s c => .shrx w d s c
  | .sarx w d s c => .sarx w d s c
  | .setcc d c => .setcc d c
  | .adcReg sub w d s => .adcReg sub w d s
  | .imulReg w d s => .imulReg w d s
  | .imulImm w d s i => .imulImm w d s i.toInt
  | .cqo w => .cqo w
  | .divU w r => .divU w r
  | .divS w r => .divS w r
  | .mul w s => .mul w s
  | .cmpReg w l r => .cmpReg w l r
  | .cmpImm w r i => .cmpImm w r i.toInt
  | .cmpMem r m rev => .cmpMem r m.toMem rev
  | .testReg w l r => .testReg w l r
  | .jmp p => .jmp p.toNat
  | .jcc c p => .jcc c p.toNat
  | .jmpTable idx scratch base d ts => .jmpTable idx scratch base d.toNat (ts.map UInt32.toNat)
  | .stackStore r d push => .stackStore r d.toInt push
  | .stackLoad r d pop => .stackLoad r d.toInt pop
  | .stackArrLoad w d b i s =>
    .arrLoad (if w.wide then w else .w64) d (Mach.arrayMem w b i s)
  | .stackArrStore w b i s r => .arrStore (Mach.arrayMem w b i s) (some r) 0
  | .callerStackLoad w d off => .callerStackLoad w d off
  | .stackZero n => .stackZero n.toNat
  | .adjRsp d => .adjRsp d.toInt
  | .callSafe _ io args tail => .callSafe calleeName io (args.toList.map CallArg.toCheck) tail
  | .tailCallTable idx scratch base d ts io args =>
    .tailCallTable idx scratch base (names.getD d.toNat "")
      (ts.map fun id => names.getD id.toNat "") io (args.toList.map CallArg.toCheck)
  | .assertOrder x y strict =>
    let l := FactReg.mk .w64 x
    let r := FactReg.mk .w64 y
    .assertFact (if strict then .ltUnsigned l r else .leUnsigned l r)
  | .ioSubmit r => .ioSubmit r
  | .ioReclaim r => .ioReclaim r
  | .vecLoad _ a _ m => .vecLoad a m.toMem
  | .vecAluMem _ _ _ m => .vecLoad false m.toMem
  | .vecStore _ a _ m => .vecStore a m.toMem
  | .gprToVec _ _ s _ => .gprToVec s
  | .vecToGpr _ d _ w out => .vecToGpr d w out
  | .vecPure (.sse op d s) =>
    if op == .ucomiss || op == .ucomisd then .ucomis (op == .ucomisd) d.index s.index else .vecPure
  | .vecPure (.rr op _ _) => if op == .vptest then .vecPtest false none else .vecPure
  | .vecPure (.sha ..) | .vecPure .vzeroupper | .vecPure (.rrr ..) | .vecPure (.rri ..)
  | .vecPure (.rrri ..) | .vecPure (.vpblendvb ..) | .vecPure (.maskRR ..) => .vecPure
  | .vecPtestMem _ m => .vecPtest false (some m.toMem)

namespace Mach

def scaleOK (s : UInt8) := s == 1 || s == 2 || s == 4 || s == 8

def dispOK (d : Int64) := d >= -2147483648 && d <= 2147483647

def Address.valid (a : Address) : Bool :=
  scaleOK a.scale && dispOK a.disp && a.index != some .rsp && a.base != some .rsp &&
  (a.index.isSome || a.scale == 1) &&
  if a.globalRid.isSome then a.base.isNone && a.index.isNone else a.base.isSome

/-- Only direct, aligned qwords are admitted for private MOVSD saves.
    The certificate reader additionally checks the entire save sequence. -/
def Address.scalarSlot (a : Address) : Bool :=
  a.base == some .rsp && a.index.isNone && a.scale == 1 && a.globalRid.isNone &&
    a.disp ≥ 0 && a.disp < 4096 && a.disp % 8 == 0

def VecWidth.bytes : VecWidth → UInt8
  | .w128 => 16 | .w256 => 32 | .w512 => 64

def VecMemAluOp.rrr : VecMemAluOp → VecRRROp
  | .vpdpbusd => .vpdpbusd | .vpmulld => .vpmulld | .vpshufb => .vpshufb | .vdivps => .vdivps
  | .vaddps => .vaddps | .vsubps => .vsubps | .vmulps => .vmulps
  | .vminps => .vminps | .vmaxps => .vmaxps | .vfmadd231ps => .vfmadd231ps
  | .vpaddb => .vpaddb | .vpaddw => .vpaddw | .vpaddd => .vpaddd
  | .vpsubb => .vpsubb | .vpsubw => .vpsubw | .vpsubd => .vpsubd
  | .vpand => .vpand | .vpor => .vpor | .vpxor => .vpxor
  | .vpmaddwd => .vpmaddwd | .vpmaddubsw => .vpmaddubsw
  | .vpmaxsd => .vpmaxsd | .vpminsd => .vpminsd
  | .vpminsw => .vpminsw | .vpmaxsw => .vpmaxsw | .vpcmpgtw => .vpcmpgtw
  | .vpandd => .vpandd | .vpord => .vpord | .vpxord => .vpxord
  | .vpmullw => .vpmullw | .vpackuswb => .vpackuswb | .vaddpd => .vaddpd
  | .vpcmpgtb => .vpcmpgtb | .vpcmpgtd => .vpcmpgtd

def VecOperand.vex (v : VecOperand) := v.number < 16 && v.w != .w512

/-- Shifts by a register read the low 64 bits of an XMM count, even
    when the data operands are YMM or ZMM. -/
def VecRRROp.countShift : VecRRROp → Bool
  | .vpslld | .vpsrld | .vpsrad | .vpsllw | .vpsrlw | .vpsraw => true
  | _ => false

/-- Keep the established VEX3 bytes for older kernels. These packed video
    operations opt in to the short prefix where the register bank permits. -/
def VecRRROp.compactVex : VecRRROp → Bool
  | .vpunpcklwd | .vpunpckhwd | .vpunpckldq | .vpunpckhdq | .vpunpcklqdq | .vpunpckhqdq
  | .vpmulhuw | .vpmulhw | .vpmuludq | .vpavgb | .vpaddsw | .vpaddusb | .vpsubsw | .vpsubusb
  | .vpsllw | .vpsrlw | .vpsraw | .vpmullw | .vpackuswb | .vpcmpgtb | .vpcmpgtd => true
  | _ => false

/-- Operations whose three-register form also exists in EVEX.VL. -/
def VecRRROp.evexOK : VecRRROp → Bool
  | .vpaddb | .vpaddw | .vpaddd | .vpsubb | .vpsubd | .vpmaddwd | .vpmaxsd | .vpminsd
  | .vaddps | .vsubps | .vmulps | .vminps | .vmaxps | .vfmadd231ps
  | .vpdpbusd | .vpmulld | .vpmaddubsw | .vpshufb | .vdivps | .vpermd
  | .vpackssdw | .vpslld | .vpsrld | .vpsrad | .vpsllw | .vpsrlw | .vpsraw
  | .vpermb | .vpermi2b => true
  | _ => false

def VecRRROp.widthOK (op : VecRRROp) (w : VecWidth) : Bool :=
  match op with
  | .vpandd | .vpord | .vpxord => w == .w512
  | .vaesenc | .vaesenclast => w == .w128
  | .vpermd => w != .w128
  | _ => w != .w512 || op.evexOK

def VecLoadOp.valid (op : VecLoadOp) (a : Bool) (w : VecWidth) (n : UInt8) : Bool :=
  a == (op == .vmovdqa || op == .vmovaps || op == .vmovdqa32 || op == .vmovdqa64) && match op with
  | .vmovdqu8 | .vmovdqu32 | .vmovdqu64 | .vmovdqa32 | .vmovdqa64 => w == .w512 && n == 64
  | .vmovaps | .vmovups => n == w.bytes
  | .vmovdqa | .vmovdqu => w != .w512 && n == w.bytes
  | .movss | .vmovss | .movd | .vmovd => w == .w128 && n == 4
  | .movsd | .vmovsd | .movq | .vmovq => w == .w128 && n == 8
  | .vpmovzxbd | .vpmovsxbd => n == w.bytes / 4
  | .vpmovzxbw | .vpmovsxbw | .vcvtph2ps => n == w.bytes / 2
  | .vcvtdq2ps | .vcvtps2dq | .vsqrtps => n == w.bytes
  | .vbroadcasti128 => w == .w256 && n == 16
  | .vpbroadcastb => n == 1
  | .vpbroadcastw => w != .w512 && n == 2
  | .vbroadcastss | .vpbroadcastd => n == 4
  | .vpbroadcastq => w != .w512 && n == 8

def VecLoadOp.evexOK : VecLoadOp → Bool
  | .vmovups | .vmovaps | .vpmovzxbd | .vpmovsxbd | .vpmovzxbw | .vpmovsxbw | .vcvtph2ps
  | .vcvtdq2ps | .vcvtps2dq | .vsqrtps | .vpbroadcastd | .vpbroadcastb | .vbroadcastss => true
  | _ => false

def VecStoreOp.valid (op : VecStoreOp) (a : Bool) (w : VecWidth) (n : UInt8) : Bool :=
  a == (op == .vmovdqa || op == .vmovaps || op == .vmovdqa32 || op == .vmovdqa64) && match op with
  | .vpmovdb => w == .w512 && n == 16
  | .vmovdqu8 | .vmovdqu32 | .vmovdqu64 | .vmovdqa32 | .vmovdqa64 => w == .w512 && n == 64
  | .vmovaps | .vmovups => n == w.bytes
  | .vmovdqa | .vmovdqu => w != .w512 && n == w.bytes
  | .movss | .vmovss | .movd | .vmovd => w == .w128 && n == 4
  | .movsd | .vmovsd | .movq | .vmovq => w == .w128 && n == 8

def VecToGprOp.valid (op : VecToGprOp) (v : VecWidth) (w out : Width) : Bool :=
  match op with
  | .movd | .vmovd => v == .w128 && w == .w32 && out == .w32
  | .movq | .vmovq => v == .w128 && w == .w64 && out == .w64
  | .cvttss2si | .cvttsd2si => v == .w128 && w.wide && w == out
  | .vpmovmskb => w == .w32 && out == (if v == .w128 then .w16 else .w32)
  | .vmovmskpd | .vmovmskps => w == .w32 && out == .w8

def VecPureOp.valid : VecPureOp → Bool
  | .sha _ d s | .sse _ d s => d.vex && s.vex && d.w == .w128 && s.w == .w128
  | .vzeroupper => true
  | .rr op d s =>
    match op with
    | .vpmovdb => d.w == .w128 && s.w == .w512
    | .vpmovsxwd | .vpmovzxwd => d.vex && s.vex && s.w == .w128
    | .vpabsb => d.vex && s.vex && d.w == s.w
    | .vcvtdq2ps | .vcvtps2dq | .vsqrtps => d.w == s.w
    | .vpmovsxbd | .vpmovzxbd => s.w == .w128
    | .vpmovsxbw | .vpmovzxbw | .vcvtph2ps => s.w == (if d.w == .w512 then .w256 else .w128)
    | .vmovdqu8 | .vmovdqu32 | .vmovdqu64 | .vmovdqa32 | .vmovdqa64 => d.w == .w512 && s.w == .w512
    | .vmovaps | .vmovups => d.w == s.w
    | .vmovdqa | .vmovdqu | .vptest | .vpabsw => d.vex && s.vex && d.w == s.w
    | .vmovq => d.vex && s.vex && d.w == .w128 && s.w == .w128
    | .vbroadcastss | .vpbroadcastb | .vpbroadcastd => s.w == .w128
    | .vpbroadcastw | .vpbroadcastq => d.vex && s.vex && s.w == .w128
  | .rrr op d l r =>
    let scalar := op == .vmovss || op == .vmovsd || op == .vdivss || op == .vaddss || op == .vsubss || op == .vmulss || op == .vminss || op == .vmaxss
    op.widthOK d.w && (d.w == .w512 || op.evexOK || (d.vex && l.vex && r.vex)) &&
    (!scalar || d.w == .w128) && d.w == l.w && r.w == (if op.countShift then .w128 else d.w)
  | .rri op d s n =>
    match op with
    | .vaeskeygenassist => d.vex && s.vex && d.w == .w128 && s.w == .w128
    | .vextracti64x4 => d.w == .w256 && s.w == .w512 && n <= 1
    | .vextracti128 => d.vex && s.vex && d.w == .w128 && s.w == .w256
    | .vpermq => d.vex && s.vex && d.w == .w256 && s.w == .w256
    | .vpshuflw | .vpslldq | .vpsrldq | .vpsrlq => d.vex && s.vex && d.w == s.w
    | .vpshufd | .vpslld | .vpsrld | .vpsrad | .vpsllw | .vpsrlw | .vpsraw => d.w == s.w
  | .rrri op d l r _ =>
    d.vex && l.vex && r.vex && d.w == l.w && match op with
    | .vpclmulqdq => d.w == .w128 && r.w == .w128
    | .vinserti128 => d.w == .w256 && r.w == .w128
    | .vperm2i128 => d.w == .w256 && r.w == .w256
    | .vpalignr | .vpblendd | .vpblendw => d.w == r.w
  | .vpblendvb d l r m =>
    d.vex && l.vex && r.vex && m.vex && d.w == l.w && d.w == r.w && d.w == m.w
  | .maskRR _ d s k _ => k != .k0 && d.w == s.w

def CallArg.valid : CallArg → Bool
  | .scalar => true
  | .ptr r _ _ => r != .rsp
  | .slice p l n _ => p != .rsp && l != .rsp && n != 0

def isShift : AluOp → Bool
  | .shl | .shr | .sar => true
  | .add | .sub | .and | .or | .xor => false

def immOK (w : Width) (i : Int64) : Bool :=
  match w with
  | .w8 => i >= -128 && i <= 255
  | .w16 => i >= -32768 && i <= 65535
  | .w32 => i >= -2147483648 && i <= 4294967295
  | .w64 => dispOK i -- sign-extended imm32

end Mach

/-- GPR and vector indices are bounded by construction. Reuse the certified
    width and stack-source checks, then check encoding-specific constraints,
    including destinations and every addressing mode. -/
def MachInsn.wellFormed (ins : MachInsn) : Bool :=
  let i := ins.toInsn
  i.validWidths && i.stackSafe && match ins with
  | .nop | .trap | .ret | .fence _ | .cqo _ | .jmp _ | .jcc .. | .divS .. | .divU ..
  | .mul .. | .cmpReg .. | .testReg .. => true
  | .jmpTable idx scratch base _ ts =>
    idx != .rsp && scratch != .rsp && base != .rsp &&
    idx != scratch && idx != base && scratch != base &&
    ts.size > 0 && ts.size ≤ 4096
  | .xchg _ l r => l != r -- exclude the special 0x90 NOP encoding
  | .movImm w d n => d != .rsp && (w == .w64 || Mach.immOK w n)
  | .vecLoadMasked _ v k _ m | .vecStoreMasked _ v k m =>
    k != .k0 && v.w == .w512 && m.bytes == 64 && m.addr.valid
  | .kmovFromGpr .. | .vecToMask .. => true
  | .kmovToGpr _ d _ => d != .rsp
  | .maskAlu op _ _ l r => op != .knot || l == r
  | .vecCmpMask _ _ l r => l.w == r.w
  | .assertOrder x y _ => x != .rsp && y != .rsp
  | .movReg _ d _ | .movsxReg _ _ d _ | .cmovReg _ _ d _ | .aluReg _ _ d _
  | .incDec _ _ d | .unaryNot d | .neg _ d | .bswap _ d | .scalarReg _ _ d _
  | .bzhi _ d .. | .rotateCL _ _ d | .shlx _ d .. | .shrx _ d .. | .sarx _ d .. | .imulReg _ d _
  | .setcc d _ | .adcReg _ _ d _ | .ioSubmit d | .ioReclaim d => d != .rsp
  | .movzxReg _ v d _ => d != .rsp && v != .w32
  | .movzxMem _ d m => d != .rsp && (m.addr.valid || m.narrowSlot) && m.width != .w32
  | .loadMem w d m => d != .rsp && w == m.width && (m.addr.valid || m.narrowSlot)
  | .storeReg w m _ => w == m.width && (m.addr.valid || m.narrowSlot)
  | .movsxMem _ d m | .lea _ d m | .scalarMem _ d m => d != .rsp && m.addr.valid
  | .cmpMem _ m _ => m.addr.valid
  | .prefetcht0 a => a.valid
  | .storeImm w m n => m.addr.valid && Mach.immOK w n
  | .aluMem op d m => d != .rsp && m.addr.valid && !Mach.isShift op
  | .aluImm op w d n => d != .rsp &&
      if Mach.isShift op then n >= 0 && n <= 255 else Mach.immOK w n
  | .imulImm w d _ n => d != .rsp && Mach.immOK w n
  | .cmpImm w _ n => Mach.immOK w n
  | .stackStore r d b | .stackLoad r d b =>
    r != .rsp && Mach.dispOK d && d >= 0 && d % 8 == 0 && (!b || d == 0)
  | .stackArrLoad _ d b _ s => d != .rsp && Mach.dispOK b && Mach.scaleOK s
  | .stackArrStore _ b _ s _ => Mach.dispOK b && Mach.scaleOK s
  | .callerStackLoad _ d off => d != .rsp && off % 8 == 0 && off < 0x7ffffff8
  | .stackZero n => n > 0 && n ≤ 4096 && n % 8 == 0
  | .adjRsp d => Mach.dispOK d && d != -2147483648 && d % 8 == 0
  | .callSafe _ _ args _ => args.size ≤ 6 && args.all CallArg.valid
  | .tailCallTable idx scratch base _ ts _ args =>
    idx != .rsp && scratch != .rsp && base != .rsp &&
    idx != scratch && idx != base && scratch != base &&
    (scratch == .rax || scratch == .r10 || scratch == .r11) &&
    (base == .rax || base == .r10 || base == .r11) &&
    ts.size > 0 && ts.size ≤ 4096 &&
    args.size ≤ 6 && args.all CallArg.valid
  | .vecLoad op a d m => (m.addr.valid || (op == .movsd && m.addr.scalarSlot)) && (d.w == .w512 || d.vex || op.evexOK) && op.valid a d.w m.bytes
  | .vecStore op a s m => (m.addr.valid || (op == .movsd && m.addr.scalarSlot)) && (s.w == .w512 || s.vex || op == .vmovups || op == .vmovaps) && op.valid a s.w m.bytes
  | .gprToVec op d _ w => d.vex && d.w == .w128 && match op with
    | .cvtsi2ss | .cvtsi2sd => w.wide
    | .movd | .vmovd => w == .w32
    | .movq | .vmovq => w == .w64
  | .vecToGpr op d s w out => d != .rsp && s.vex && op.valid s.w w out
  | .vecPure op => op.valid
  | .vecAluMem op d l m => m.addr.valid && d.w == l.w &&
      (m.bytes == d.w.bytes || (op == .vpdpbusd && d.w == .w512 && m.bytes == 4)) &&
      op.rrr.widthOK d.w && (d.w == .w512 || op.rrr.evexOK || (d.vex && l.vex))
  | .vecPtestMem v m => v.vex && m.addr.valid && v.w.bytes == m.bytes

/-- The hardware crypto subset has no memory forms, flag writes or GPR
    operands. The scalar safety proof quantifies over all vector results. -/
inductive Mach.Crypto : VecPureOp → Prop where
  | enc (d l r) : Crypto (.rrr .vaesenc d l r)
  | last (d l r) : Crypto (.rrr .vaesenclast d l r)
  | assist (d s n) : Crypto (.rri .vaeskeygenassist d s n)
  | clmul (d l r n) : Crypto (.rrri .vpclmulqdq d l r n)
  | sha (op d s) : Crypto (.sha op d s)

theorem Mach.Crypto.step {op : VecPureOp} (hc : Mach.Crypto op)
    {maxRid globals s a env} {prog : Array MachInsn}
    (hs : Satisfies maxRid globals s a env) (h : prog[s.pc]? = some (.vecPure op)) :
    stepConcrete (prog.map (·.toInsn)) s maxRid = .next s.vecStep ∧
    Satisfies maxRid globals s.vecStep a env := by
  apply vecPure_sound hs
  cases hc <;> simp [h, MachInsn.toInsn]

/-- A valid broadcast always projects to a 16-byte read, regardless of any
    size or alignment claimed by the wire producer. -/
theorem MachInsn.vbroadcasti128_projection {a d m}
    (h : (MachInsn.vecLoad .vbroadcasti128 a d m).wellFormed = true) (name : String) :
    (MachInsn.vecLoad .vbroadcasti128 a d m).toInsn name =
      .vecLoad false ⟨m.addr.toMem .w64, .w128⟩ := by
  simp only [MachInsn.wellFormed, Bool.and_eq_true] at h
  have hv := h.2.2
  simp [Mach.VecLoadOp.valid] at hv
  obtain ⟨ha, _, hn⟩ := hv
  change a = false at ha
  simp [MachInsn.toInsn, Mach.VecMem.toMem, ha, hn]

theorem Mach.VecLoadOp.vpmovsxbd_size {a w n} (h : Mach.VecLoadOp.vpmovsxbd.valid a w n = true) :
    n = w.bytes / 4 := by simp [Mach.VecLoadOp.valid] at h; exact h.2

theorem Mach.VecLoadOp.vpmovsxbw_size {a w n} (h : Mach.VecLoadOp.vpmovsxbw.valid a w n = true) :
    n = w.bytes / 2 := by simp [Mach.VecLoadOp.valid] at h; exact h.2

theorem Mach.VecLoadOp.vpmovzxbd_size {a w n} (h : Mach.VecLoadOp.vpmovzxbd.valid a w n = true) :
    n = w.bytes / 4 := by simp [Mach.VecLoadOp.valid] at h; exact h.2

theorem Mach.VecLoadOp.vpmovzxbw_size {a w n} (h : Mach.VecLoadOp.vpmovzxbw.valid a w n = true) :
    n = w.bytes / 2 := by simp [Mach.VecLoadOp.valid] at h; exact h.2

theorem Mach.VecLoadOp.vcvtph2ps_size {a w n} (h : Mach.VecLoadOp.vcvtph2ps.valid a w n = true) :
    n = w.bytes / 2 := by simp [Mach.VecLoadOp.valid] at h; exact h.2

theorem Mach.VecStoreOp.vpmovdb_size {a w n} (h : Mach.VecStoreOp.vpmovdb.valid a w n = true) :
    n = 16 := by simp [Mach.VecStoreOp.valid] at h; exact h.2.2

theorem Mach.VecLoadOp.movsd_size {a w n} (h : Mach.VecLoadOp.movsd.valid a w n = true) :
    n = 8 := by simp [Mach.VecLoadOp.valid] at h; exact h.2.2

theorem Mach.VecStoreOp.movsd_size {a w n} (h : Mach.VecStoreOp.movsd.valid a w n = true) :
    n = 8 := by simp [Mach.VecStoreOp.valid] at h; exact h.2.2

theorem Mach.VecLoadOp.vmovsd_size {a w n} (h : Mach.VecLoadOp.vmovsd.valid a w n = true) :
    n = 8 := by simp [Mach.VecLoadOp.valid] at h; exact h.2.2

theorem Mach.VecStoreOp.vmovsd_size {a w n} (h : Mach.VecStoreOp.vmovsd.valid a w n = true) :
    n = 8 := by simp [Mach.VecStoreOp.valid] at h; exact h.2.2

/-- A register count is exactly an XMM operand at every data width. -/
theorem Mach.VecPureOp.shift_count_xmm {op d l r} (h : (Mach.VecPureOp.rrr op d l r).valid = true)
    (shift : op.countShift = true) : r.w = .w128 := by
  simp only [Mach.VecPureOp.valid, Bool.and_eq_true, beq_iff_eq] at h
  simpa [shift] using h.2

/-- `{1to16}` is checked as a four-byte load, not as a 64-byte one. -/
theorem MachInsn.broadcast_projection (d l : Mach.VecOperand) (a : Mach.Address) (name : String) :
    (MachInsn.vecAluMem .vpdpbusd d l ⟨a, 4⟩).toInsn name = .vecLoad false ⟨a.toMem .w64, .narrow .w32⟩ := rfl

/-- Only VNNI accepts a memory operand narrower than its vector. -/
theorem MachInsn.vecAluMem_bytes {op d l m} (h : (MachInsn.vecAluMem op d l m).wellFormed = true) :
    m.bytes = d.w.bytes ∨ (op = .vpdpbusd ∧ d.w = .w512 ∧ m.bytes = 4) := by
  simp only [MachInsn.wellFormed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.2.1.1.2 with full | bcst
  · exact .inl full
  · exact .inr ⟨bcst.1.1, bcst.1.2, bcst.2⟩

/-- A prefetch steps from every state, whatever its address evaluates to,
    and changes nothing but the program counter. -/
theorem MachInsn.prefetcht0_step {prog : Array MachInsn} {s : MachineState} {a : Mach.Address} (maxRid : Nat)
    (h : prog[s.pc]? = some (.prefetcht0 a)) :
    stepConcrete (prog.map (·.toInsn)) s maxRid = .next { s with pc := s.pc + 1 } := by
  simp [stepConcrete, h, MachInsn.toInsn, Insn.stackSafe]

namespace Mach
open Core.Simd

/-- View before the safety projection erases SIMD values. Scalar requests
(address, GPR source or reply) are checked by the ordinary CFG walker.
A zero operand width denotes an immediate, never a register. -/
inductive Form where
  | pure | load | store | input | output
  deriving DecidableEq, Repr

structure SimdRow where
  form : Form
  name : String
  args : List (Nat × Nat)
  mask : Fin 8 := 0
  zeroing : Bool := false
  deriving DecidableEq, Repr

def VecOperand.arg (v : VecOperand) := (v.index.val,v.w.bytes.toNat)

private def spelling (t : WireType α) (op : α) :=
  ((t.ctors.find? (·.spec.tag == t.tagOf op)).map (·.spec.name)).getD ""

def VecPureOp.row : VecPureOp → SimdRow
  | .vzeroupper => ⟨.pure,"vzeroupper",[],0,false⟩
  | .rr o d a => ⟨.pure,spelling vecRROpWire o,[d.arg,a.arg],0,false⟩
  | .rrr o d a b => ⟨.pure,spelling vecRRROpWire o,[d.arg,a.arg,b.arg],0,false⟩
  | .rri o d a k => ⟨.pure,spelling vecRRIOpWire o,[d.arg,a.arg,(k.toNat,0)],0,false⟩
  | .rrri o d a b k => ⟨.pure,spelling vecRRRIOpWire o,[d.arg,a.arg,b.arg,(k.toNat,0)],0,false⟩
  | .vpblendvb d a b k => ⟨.pure,"vpblendvb",[d.arg,a.arg,b.arg,k.arg],0,false⟩
  | .maskRR o d s k z => ⟨.pure,spelling vecMaskRROpWire o,[d.arg,s.arg],k.index,z⟩
  | .sha o d a => ⟨.pure,spelling shaOpWire o,[d.arg,a.arg] ++
      (if o == .sha256rnds2 then [(0,16)] else []),0,false⟩
  | .sse o d a => ⟨.pure,spelling sseOpWire o,[d.arg,a.arg],0,false⟩

def SimdRow.bin : String → Option (LaneWidth × Bin)
  | "vpaddusb" => some (.b8,.satAddU) | "vpsubusb" => some (.b8,.satSubU)
  | "vpaddb" => some (.b8,.add) | "vpaddw" => some (.w16,.add)
  | "vpaddd" => some (.d32,.add) | "vpaddq" => some (.q64,.add)
  | "vpsubb" => some (.b8,.sub) | "vpsubw" => some (.w16,.sub)
  | "vpsubd" => some (.d32,.sub) | "vpsubq" => some (.q64,.sub)
  | "vpand" | "vpandd" => some (.b8,.and) | "vpandn" => some (.b8,.andn)
  | "vpor" | "vpord" => some (.b8,.or) | "vpxor" | "vpxord" => some (.b8,.xor)
  | "vpcmpeqb" => some (.b8,.cmpeq) | "vpcmpeqw" => some (.w16,.cmpeq)
  | "vpcmpeqd" => some (.d32,.cmpeq) | "vpcmpeqq" => some (.q64,.cmpeq)
  | "vpcmpgtb" => some (.b8,.cmpgtS) | "vpcmpgtw" => some (.w16,.cmpgtS)
  | "vpcmpgtd" => some (.d32,.cmpgtS)
  | "vpminub" => some (.b8,.minU) | "vpmaxub" => some (.b8,.maxU)
  | "vpminuw" => some (.w16,.minU)
  | "vpminsb" => some (.b8,.minS) | "vpmaxsb" => some (.b8,.maxS)
  | "vpminsw" => some (.w16,.minS) | "vpmaxsw" => some (.w16,.maxS)
  | "vpminsd" => some (.d32,.minS) | "vpmaxsd" => some (.d32,.maxS)
  | "vpmullw" => some (.w16,.mulLo) | "vpmulld" => some (.d32,.mulLo)
  | _ => none

def SimdRow.width : Nat → SimdWidth
  | 16 => .v128 | 32 => .v256 | _ => .v512

def SimdRow.moveLane : String → Option LaneWidth
  | "vmovdqu" | "vmovdqa" | "vmovdqu8" => some .b8
  | "vmovdqu32" | "vmovdqa32" | "vmovups" | "vmovaps" => some .d32
  | "vmovdqu64" | "vmovdqa64" => some .q64
  | _ => none

def SimdRow.unary (w : SimdWidth) (name : String) (a : V) : Option V :=
  match name with
  | "vpmovzxbd" => some (widenBytes w .d32 a)
  | "vpmovzxbw" => some (widenBytes w .w16 a)
  | "vpbroadcastb" => some (broadcast w .b8 a)
  | "vpbroadcastw" => some (broadcast w .w16 a)
  | "vpbroadcastd" => some (broadcast w .d32 a)
  | "vpbroadcastq" => some (broadcast w .q64 a)
  | "vmovd" => some (zeroExtend (a.truncate 32))
  | "vmovq" => some (zeroExtend (a.truncate 64))
  | _ => if moveLane name |>.isSome then some (zeroExtend (a.truncate w.bits)) else none

def SimdRow.immediate (w : SimdWidth) (name : String) (a : V) (k : Nat) : Option V :=
  match name with
  | "vextracti128" => some (zeroExtend (a.extractLsb' (128*(k%2)) 128))
  | "vextracti64x4" => some (zeroExtend (a.extractLsb' (256*(k%2)) 256))
  | "vpshufd" => some (shuffle32 w k a)
  | "vpslld" => some (shift w .d32 false true k a)
  | "vpsrld" => some (shift w .d32 false false k a)
  | "vpsrad" => some (shift w .d32 true false k a)
  | "vpsllw" => some (shift w .w16 false true k a)
  | "vpsrlw" => some (shift w .w16 false false k a)
  | "vpsraw" => some (shift w .w16 true false k a)
  | "vpsrlq" => some (shift w .q64 false false k a)
  | _ => none

/-- Open vector operation. The memory argument supplies the bytes at this
particular request, or the old bytes for a masked store. None is an opaque
operation: its identity and operands still participate in validation. -/
def SimdRow.eval (row : SimdRow) (bank : VecBank) (masks : MaskBank) (mem : V)
    (scalar : BitVec 64) : Option VecResult := do
  let reg := fun (i : Nat) => bank ⟨i%32,Nat.mod_lt _ (by decide)⟩
  let put := fun (d : Nat) (x : V) => VecResult.mk (fun r => if r.val == d then x else bank r) 0 {}
  match row.form,row.args with
  | .pure,[] =>
    guard (row.name == "vzeroupper")
    return {bank := fun r => if r.val < 16 then zeroExtend ((bank r).truncate 128) else bank r}
  | .pure,[(d,n),(a,_),(b,_),(k,0)] =>
    if row.name == "vpclmulqdq" then return put d (product64 k (reg a) (reg b))
    guard (row.name == "vpalignr")
    return put d (palignr (width n) (reg a) (reg b) k)
  | .pure,[(d,n),(a,_),(b,bw)] =>
    if bw == 0 then return put d (← immediate (width n) row.name (reg a) b)
    match bin row.name with
    | some (l,op) => return put d (binary (width n) l op (reg a) (reg b))
    | none =>
      if row.name == "vpshufb" then return put d (pshufb (width n) (reg a) (reg b))
      if row.name == "vpermb" then return put d (permb (width n) (reg a) (reg b))
      guard (row.name == "vpermi2b")
      -- Intel SDM VPERMI2B (66 0F 38 75): d = indices (overwritten), a = table1, b = table2.
      return put d (permi2b (width n) (reg a) (reg d) (reg b))
  | .pure,[(d,n),(a,_)] =>
    if row.name == "vpcompressb" then
      return put d (compressb (width n) (masks row.mask) row.zeroing (reg d) (reg a))
    if row.name == "vpexpandb" then
      return put d (expandb (width n) (masks row.mask) row.zeroing (reg d) (reg a))
    if row.name == "vpcmpeqb" then
      return {bank,data := zeroExtend (cmpbMask (width n) false (reg d) (reg a))}
    if row.name == "vpcmpgtb" then
      return {bank,data := zeroExtend (cmpbMask (width n) true (reg d) (reg a))}
    return put d (← unary (width n) row.name (reg a))
  | .pure,[(a,n)] =>
    guard (row.name == "vpmovb2m")
    return {bank,data := zeroExtend (movb2m (width n) (reg a))}
  | .load,[(d,n),(a,_)] =>
    let (l,op) ← bin row.name
    return put d (binary (width n) l op (reg a) mem)
  | .load,[(d,n)] =>
    let val ← unary (width n) row.name mem
    if row.mask == 0 then return put d val
    return put d (masked (width n) (← moveLane row.name) (masks row.mask) row.zeroing (reg d) val)
  | .store,[(a,n)] =>
    if row.name == "vmovd" then return {bank,data := zeroExtend ((reg a).truncate 32)}
    if row.name == "vmovq" then return {bank,data := zeroExtend ((reg a).truncate 64)}
    let l ← moveLane row.name
    let val := zeroExtend ((reg a).truncate (8*n))
    return {bank,data := if row.mask == 0 then val else masked (width n) l (masks row.mask) false mem val}
  | .input,[(d,_)] =>
    guard (["vmovd","vmovq","movd","movq"].contains row.name)
    let hi := if row.name.startsWith "v" then 0 else reg d &&& ~~~(0xffffffffffffffffffffffffffffffff#512)
    return put d (hi ||| zeroExtend (scalar.truncate (if row.name.endsWith "d" then 32 else 64)))
  | .output,[(a,n)] =>
    if row.name == "vpmovmskb" then return {bank,data := zeroExtend (movemask (width n) (reg a))}
    guard (["vmovd","vmovq","movd","movq"].contains row.name)
    return {bank,data := zeroExtend ((reg a).truncate (if row.name.endsWith "d" then 32 else 64))}
  | _,_ => none

end Mach

def MachInsn.simdRow : MachInsn → Option Mach.SimdRow
  | .vecPure op => some op.row
  | .vecAluMem o d a _ => some ⟨.load,Mach.spelling Mach.vecMemAluOpWire o,[d.arg,a.arg],0,false⟩
  | .vecLoad o _ d _ => some ⟨.load,Mach.spelling Mach.vecLoadOpWire o,[d.arg],0,false⟩
  | .vecStore o _ a _ => some ⟨.store,Mach.spelling Mach.vecStoreOpWire o,[a.arg],0,false⟩
  | .vecLoadMasked o d k z _ => some ⟨.load,Mach.spelling Mach.vecLoadOpWire o,[d.arg],k.index,z⟩
  | .vecStoreMasked o a k _ => some ⟨.store,Mach.spelling Mach.vecStoreOpWire o,[a.arg],k.index,false⟩
  | .gprToVec o d _ _ => some ⟨.input,Mach.spelling Mach.gprToVecOpWire o,[d.arg],0,false⟩
  | .vecToGpr o _ a .. => some ⟨.output,Mach.spelling Mach.vecToGprOpWire o,[a.arg],0,false⟩
  | .vecToMask k s => some ⟨.pure,"vpmovb2m",[s.arg],k.index,false⟩
  | .vecCmpMask gt k l r => some ⟨.pure,if gt then "vpcmpgtb" else "vpcmpeqb",[l.arg,r.arg],k.index,false⟩
  | .maskAlu op w d l r =>
    let sfx := match w with | .w16 => "w" | .w32 => "d" | .w64 => "q"
    let bits := w.width.bits
    let args := if op == .knot then [(l.index.val,bits)] else [(l.index.val,bits),(r.index.val,bits)]
    some ⟨.pure,Mach.spelling Mach.maskAluOpWire op ++ sfx,args,d.index,false⟩
  | _ => none

/-- Masked moves use maskedLanes in the safety machine, which checks
each enabled address independently. Never read a disabled lane here. -/
def Mach.SimdRow.resolve (row : Mach.SimdRow) (ins : MachInsn) (s : MachineState)
    (maxRid : Nat) : Option VecResult := do
  guard (row.form == .pure || row.mask == 0)
  let mem ← match ins with
    | .vecLoad _ _ _ m | .vecAluMem _ _ _ m => s.vectorRead m.toMem maxRid
    | _ => some 0
  let x := match ins with | .gprToVec _ _ r _ => s.regs.get r | _ => 0
  row.eval s.vregs s.kregs mem x

def MachInsn.integerResult (ins : MachInsn) (s : MachineState) (maxRid : Nat) : Option VecResult :=
  ins.simdRow.bind (·.resolve ins s maxRid)

/-! Executable scalar instance of the vector oracle. The checker proves
safety for *every* vector result, including this one. Arithmetic uses the
shared x86 SSE profile under the default masked, round-to-nearest MXCSR.
Only the scalar lane is replaced in legacy register operations. -/
namespace Mach

private def scalarLane (bank : VecBank) (dst : VecOperand) (upper : BitVec 512)
    (dbl : Bool) (bits : UInt64) : VecResult :=
  let mask : BitVec 512 := if dbl then 0xffffffffffffffff else 0xffffffff
  let lane := (upper &&& ~~~mask) ||| (bits.toBitVec.zeroExtend 512 &&& mask)
  { bank := fun i => if i == dst.index then lane else bank i }

private def sseTransfer (bank : VecBank) (op : SseOp) (d l r : VecOperand) (avx : Bool) : Option VecResult := do
  let lhs := bank l.index
  let rhs := bank r.index
  let upper := if avx then (lhs.truncate 128).zeroExtend 512 else lhs
  match op with
  | .movaps =>
    let lane := (lhs &&& ~~~(0xffffffffffffffffffffffffffffffff#512)) ||| (rhs.truncate 128).zeroExtend 512
    return { bank := fun i => if i == d.index then lane else bank i }
  | .movss | .movsd => return scalarLane bank d upper (op == .movsd) rhs.toNat.toUInt64
  | .ucomiss | .ucomisd => return { bank, flags := ucomisFlags (op == .ucomisd) lhs rhs }
  | _ => failure

private def scalarVex : VecRRROp → Option SseOp
  | .vaddss => some .addss | .vsubss => some .subss
  | .vmulss => some .mulss | .vdivss => some .divss
  | .vminss => some .minss | .vmaxss => some .maxss
  | .vmovss => some .movss | .vmovsd => some .movsd
  | _ => none

def sseRow (d l r : VecOperand) : SseOp → Option Core.ScalarFp.Row
  | .addss => some ⟨.add,false,d.index,l.index,r.index,0⟩
  | .addsd => some ⟨.add,true,d.index,l.index,r.index,0⟩
  | .subss => some ⟨.sub,false,d.index,l.index,r.index,0⟩
  | .subsd => some ⟨.sub,true,d.index,l.index,r.index,0⟩
  | .mulss => some ⟨.mul,false,d.index,l.index,r.index,0⟩
  | .mulsd => some ⟨.mul,true,d.index,l.index,r.index,0⟩
  | .divss => some ⟨.div,false,d.index,l.index,r.index,0⟩
  | .divsd => some ⟨.div,true,d.index,l.index,r.index,0⟩
  | .minss => some ⟨.min,false,d.index,l.index,r.index,0⟩
  | .minsd => some ⟨.min,true,d.index,l.index,r.index,0⟩
  | .maxss => some ⟨.max,false,d.index,l.index,r.index,0⟩
  | .maxsd => some ⟨.max,true,d.index,l.index,r.index,0⟩
  | .sqrtss => some ⟨.sqrt,false,d.index,r.index,0,0⟩
  | .sqrtsd => some ⟨.sqrt,true,d.index,r.index,0,0⟩
  | .cvtss2sd => some ⟨.convert,true,d.index,r.index,0,0⟩
  | .cvtsd2ss => some ⟨.convert,false,d.index,r.index,0,0⟩
  | _ => none

def fpRow : MachInsn → Option Core.ScalarFp.Row
  | .vecPure (.sse op d r) => sseRow d d r op
  | .vecPure (.rrr op d l r) => (scalarVex op).bind (sseRow d l r)
  | _ => none

/-- Evaluate the same row that the source checker compares. SSE keeps
the other lanes, VEX copies bits 127:32 from the left operand. -/
def fpResult (bank : VecBank) (i : MachInsn) (r : Core.ScalarFp.Row) : VecResult :=
  let get := fun n => bank (Fin.ofNat 32 n)
  let upper := match i with
    | .vecPure (.rrr ..) => ((get r.x).truncate 128).zeroExtend 512
    | _ => get r.dst
  let low := r.eval Core.Ieee754.x86SseProfile (fun n => (get n).truncate 64)
  let mask : BitVec 512 := if r.dbl then 0xffffffffffffffff else 0xffffffff
  let lane := (upper &&& ~~~mask) ||| (low.zeroExtend 512 &&& mask)
  {bank := fun j => if j.val == r.dst then lane else bank j}

end Mach

def MachInsn.scalarResult (ins : MachInsn) (s : MachineState) (maxRid : Nat) : Option VecResult := do
  let bank := s.vregs
  if let some r := Mach.fpRow ins then return Mach.fpResult bank ins r
  match ins with
  | .vecPure (.sse op d r) => Mach.sseTransfer bank op d d r false
  | .vecPure (.rrr op d l r) => Mach.sseTransfer bank (← Mach.scalarVex op) d l r true
  | .vecLoad op _ d m =>
    guard (op == .movss || op == .movsd || op == .vmovss || op == .vmovsd)
    let bits ← if m.toMem.stack then
        s.slots (s.mem.spDelta + m.toMem.addr.disp)
      else do
        let addr := evalMemAddr s.regs s.mem m.toMem.addr
        let (_, region) ← findValidRegion s.mem addr m.bytes.toNat false maxRid
        pure (loadBytesFromRegion region (addr.toNat - region.base.toNat) m.bytes.toNat)
    let upper := if op == .movss || op == .movsd then bank d.index &&& ~~~(0xffffffffffffffffffffffffffffffff#512) else 0
    return Mach.scalarLane bank d upper (m.bytes == 8) bits.toNat.toUInt64
  | .vecStore op _ r _ =>
    guard (op == .movss || op == .movsd || op == .vmovss || op == .vmovsd)
    return { bank, data := bank r.index }
  | .gprToVec op d r w =>
    let bits := (readBits w (s.regs.get r)).toNat.toUInt64
    let signed := (signExtendBits w (s.regs.get r)).toInt
    match op with
    | .cvtsi2sd => return Mach.scalarLane bank d (bank d.index) true (Core.Ieee754.FpFormat.binary64.fromInt .rne signed).toNat.toUInt64
    | .cvtsi2ss => return Mach.scalarLane bank d (bank d.index) false (Core.Ieee754.FpFormat.binary32.fromInt .rne signed).toNat.toUInt64
    | .movq | .movd | .vmovq | .vmovd =>
      let upper := if op == .movq || op == .movd then bank d.index &&& ~~~(0xffffffffffffffffffffffffffffffff#512) else 0
      return Mach.scalarLane bank d upper (w == .w64) bits
  | .vecToGpr op _ r w _ =>
    let bits := (bank r.index).toNat.toUInt64
    let v ← match op with
      | .movq | .movd | .vmovq | .vmovd => some bits
      | .cvttsd2si => some (Core.Ieee754.FpFormat.binary64.trunc Core.Ieee754.x86SseProfile w.bits true bits.toBitVec).toNat.toUInt64
      | .cvttss2si => some (Core.Ieee754.FpFormat.binary32.trunc Core.Ieee754.x86SseProfile w.bits true bits.toUInt32.toBitVec).toNat.toUInt64
      | _ => none
    return { bank, data := v.toBitVec.zeroExtend 512 }
  | _ => none

/-- A vector oracle supplies the arithmetic payload, never the unrelated
    registers. This also confines an opaque or unresolved operation. -/
def MachInsn.vectorDst : MachInsn → Option (Fin 32)
  | .vecPure (.sse .ucomiss ..) | .vecPure (.sse .ucomisd ..)
  | .vecPure (.rr .vptest ..) => none
  | .vecPure (.sse _ d _) | .vecPure (.sha _ d _) | .vecPure (.rr _ d _)
  | .vecPure (.rrr _ d ..) | .vecPure (.rri _ d ..) | .vecPure (.rrri _ d ..)
  | .vecPure (.vpblendvb d ..) | .vecPure (.maskRR _ d ..) | .vecLoad _ _ d _
  | .vecAluMem _ d .. | .gprToVec _ d .. | .vecLoadMasked _ d .. => some d.index
  | _ => none

def MachInsn.commitVector (i : MachInsn) (bank : VecBank) (result : VecResult) : VecResult :=
  {result with bank := (fun r =>
    if i.vectorDst == some r then result.bank r
    else if i == .vecPure .vzeroupper && r.val < 16 then ((bank r).truncate 128).zeroExtend 512
    else bank r)}

/-- Resolve only the current oracle entry. The projected step still checks
capabilities, alignment, stack discipline and exact access width. -/
def scalarOracle (prog : Array MachInsn) (s : MachineState) (maxRid : Nat) : MachineState :=
  { s with vecOracle := fun n =>
      if n == s.vecCount then
        match prog[s.pc]? with
        | some i => i.commitVector s.vregs ((i.integerResult s maxRid <|> i.scalarResult s maxRid).getD (s.vecOracle n))
        | none => s.vecOracle n
      else s.vecOracle n }

def stepScalar (prog : Array MachInsn) (s : MachineState) (maxRid : Nat) : StepResult :=
  stepConcrete (prog.map (·.toInsn)) (scalarOracle prog s maxRid) maxRid

theorem stepScalar_preserves_certified (prog : Array MachInsn) (cert : Certificate)
    (hcert : certifyProgram (prog.map (·.toInsn)) cert = true)
    (s : MachineState) (hpc : s.pc < prog.size) (env : ValId → BitVec 64)
    (hinv : ∃ a, cert.invs[s.pc]? = some a ∧ Satisfies cert.maxRid cert.globals s a env) :
    match stepScalar prog s cert.maxRid with
    | .fault => False
    | .halted | .trap => True
    | .next t => t.pc < prog.size ∧
        ∃ a e, cert.invs[t.pc]? = some a ∧ Satisfies cert.maxRid cert.globals t a e := by
  obtain ⟨a, ha, hs⟩ := hinv
  let t := scalarOracle prog s cert.maxRid
  have ht : Satisfies cert.maxRid cert.globals t a env := { hs with }
  have hp : t.pc < (prog.map (·.toInsn)).size := by rw [Array.size_map]; exact hpc
  have h := step_preserves_certified _ cert hcert t hp env ⟨a, ha, ht⟩
  rw [Array.size_map] at h
  exact h

private def scalarExample (op : Mach.SseOp) (x y : BitVec 512) : BitVec 512 :=
  let s : MachineState := {
    pc := 0, flags := {}, regs := ⟨fun _ => 0⟩, mem := { regions := fun _ => none }
    vregs := fun i => if i == 0 then x else y }
  let ins := MachInsn.vecPure (.sse op ⟨.v0,.w128⟩ ⟨.v1,.w128⟩)
  match stepScalar #[ins] s 0 with
  | .next t => t.vregs 0
  | _ => 0

#guard scalarExample .divsd 0x12343ff0000000000000 0 == 0x12347ff0000000000000
#guard scalarExample .minsd 0 0x8000000000000000 == 0x8000000000000000
#guard scalarExample .movsd 0 0x7ff8000000001234 == 0x7ff8000000001234
#guard scalarExample .sqrtss 0x123400000000 0x40800000 == 0x123440000000

-- Exercise the width-sensitive projections on a nonempty frame. The upper
-- half of the caller word deliberately differs from the 32-bit result.
private def projectedStep (ins : MachInsn) (check : MachineState → Bool) : Bool :=
  let state : MachineState := {
    pc := 0, flags := {}, mem := { regions := fun _ => none, spDelta := -32 }
    regs := ⟨fun r => if r == .rax then 0xffffffffffffffff else 2⟩
    slots := fun off => if off == 16 then some 0x1122334455667788 else none }
  ins.wellFormed && match stepConcrete #[ins.toInsn] state with
  | .next s => check s
  | .fault | .trap | .halted => false

#guard projectedStep (.callerStackLoad .w32 .rax 8) fun s => s.regs.get .rax == 0x55667788
#guard projectedStep (.callerStackLoad .w64 .rax 8) fun s => s.regs.get .rax == 0x1122334455667788
#guard projectedStep (.neg .w32 .rax) fun s => s.regs.get .rax == 1 && s.flags.cf
#guard projectedStep (.mul .w64 .rbx) fun s =>
  s.regs.get .rax == 0xfffffffffffffffe && s.regs.get .rdx == 1 && s.flags.of
#guard projectedStep (.xchg .w32 .rax .rbx) fun s =>
  s.regs.get .rax == 2 && s.regs.get .rbx == 0xffffffff

-- A sparse, non-prefix mask exercises execution independently of the
-- abstract checker. The middle dword is a protected pointer field.
private def sparseMove (wr z : Bool) (mask : BitVec 64) : Option MachineState :=
  let r : Region := { base := 4096, len := 12, writable := true, inFlight := false,
                      alive := true, bytes := fun i => i.toUInt8, fields := [(4,8)] }
  let s : MachineState := {
    pc := 0, flags := {}, regs := ⟨fun _ => 4096⟩, mem := { regions := fun _ => some r }
    kregs := fun _ => mask, vregs := fun _ => ~~~0 }
  maskedLanes 1 wr 4 31 .k7 z ⟨{ base := some .rdi }, .w512⟩ 16 s

#guard (sparseMove false true 5).any fun t => t.vregs 31 == 0x0b0a09080000000003020100
#guard (sparseMove false false 5).any fun t =>
  (t.vregs 31).truncate 96 == 0x0b0a0908ffffffff03020100
#guard (sparseMove true false 5).any fun t =>
  (t.mem.regions 0).any fun r => (List.range 12).all fun i =>
    r.bytes i == (if 4 ≤ i && i < 8 then i.toUInt8 else 255)
#guard (sparseMove true false 7).isNone
#guard (sparseMove false true 8).isNone
#guard (sparseMove true false 0xffff0000).isSome

end MallowCert
