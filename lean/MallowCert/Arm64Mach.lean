/- Fixed-width A64 instructions. Branch displacements count instructions from
   the current PC. Linker-owned immediates are zero in relocatable text. -/
import MallowCert.Domain

namespace MallowCert.Arm64

inductive Arm64Reg where
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7
  | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15
  | x16 | x17 | x18 | x19 | x20 | x21 | x22 | x23
  | x24 | x25 | x26 | x27 | x28 | x29 | x30 | sp
  | xzr
  deriving DecidableEq, Repr

def Arm64Reg.code : Arm64Reg → UInt32
  | .x0 => 0 | .x1 => 1 | .x2 => 2 | .x3 => 3
  | .x4 => 4 | .x5 => 5 | .x6 => 6 | .x7 => 7
  | .x8 => 8 | .x9 => 9 | .x10 => 10 | .x11 => 11
  | .x12 => 12 | .x13 => 13 | .x14 => 14 | .x15 => 15
  | .x16 => 16 | .x17 => 17 | .x18 => 18 | .x19 => 19
  | .x20 => 20 | .x21 => 21 | .x22 => 22 | .x23 => 23
  | .x24 => 24 | .x25 => 25 | .x26 => 26 | .x27 => 27
  | .x28 => 28 | .x29 => 29 | .x30 => 30 | .sp => 31
  | .xzr => 31

inductive Arm64VReg where
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7
  | v8 | v9 | v10 | v11 | v12 | v13 | v14 | v15
  | v16 | v17 | v18 | v19 | v20 | v21 | v22 | v23
  | v24 | v25 | v26 | v27 | v28 | v29 | v30 | v31
  deriving DecidableEq, Repr

def Arm64VReg.code : Arm64VReg → UInt32
  | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3
  | .v4 => 4 | .v5 => 5 | .v6 => 6 | .v7 => 7
  | .v8 => 8 | .v9 => 9 | .v10 => 10 | .v11 => 11
  | .v12 => 12 | .v13 => 13 | .v14 => 14 | .v15 => 15
  | .v16 => 16 | .v17 => 17 | .v18 => 18 | .v19 => 19
  | .v20 => 20 | .v21 => 21 | .v22 => 22 | .v23 => 23
  | .v24 => 24 | .v25 => 25 | .v26 => 26 | .v27 => 27
  | .v28 => 28 | .v29 => 29 | .v30 => 30 | .v31 => 31

inductive Arm64Cond where
  | eq | ne | hs | lo | mi | pl | vs | vc
  | hi | ls | ge | lt | gt | le
  deriving DecidableEq, Repr

def Arm64Cond.code : Arm64Cond → UInt32
  | .eq => 0 | .ne => 1 | .hs => 2 | .lo => 3
  | .mi => 4 | .pl => 5 | .vs => 6 | .vc => 7
  | .hi => 8 | .ls => 9 | .ge => 10 | .lt => 11
  | .gt => 12 | .le => 13

inductive Arm64Width where
  | w32 | w64
  deriving DecidableEq, Repr

def Arm64Width.sf : Arm64Width → UInt32
  | .w32 => 0 | .w64 => 0x80000000

def Arm64Width.bits : Arm64Width → Nat
  | .w32 => 32 | .w64 => 64

inductive Alu where
  | add | sub | and | orr | eor | mul | umulh | sdiv | udiv | lsl | lsr | asr | smulh | smull | umull
  deriving DecidableEq, Repr

def Alu.opcode : Alu → UInt32
  | .add => 0x0b000000 | .sub => 0x4b000000
  | .and => 0x0a000000 | .orr => 0x2a000000 | .eor => 0x4a000000
  | .mul => 0x1b007c00 | .umulh => 0x1bc07c00 | .sdiv => 0x1ac00c00 | .udiv => 0x1ac00800
  | .smulh => 0x1b407c00 | .smull => 0x1b207c00 | .umull => 0x1ba07c00
  | .lsl => 0x1ac02000 | .lsr => 0x1ac02400 | .asr => 0x1ac02800

/-- UBFM and SBFM fields of a shift by a constant below the width. The left
    shift rotates right by `bits - k` and keeps `bits - k` bits. -/
def Alu.shift (op : Alu) (bits k : UInt32) : UInt32 :=
  match op with
  | .lsl => (0x53000000 : UInt32) ||| (((bits - k) &&& (bits - 1)) <<< 16) ||| ((bits - 1 - k) <<< 10)
  | .asr => (0x13000000 : UInt32) ||| (k <<< 16) ||| ((bits - 1) <<< 10)
  | _ => (0x53000000 : UInt32) ||| (k <<< 16) ||| ((bits - 1) <<< 10)

inductive Ext where
  | uxtb | uxth | sxtb | sxth | sxtw
  deriving BEq, Repr

def Ext.opcode : Ext → UInt32
  | .uxtb => 0x53001c00 | .uxth => 0x53003c00
  | .sxtb => 0x93401c00 | .sxth => 0x93403c00 | .sxtw => 0x93407c00

/-- Arrangement of the last source. Widening instructions use Q to select
    the source half. The other operations use Q for the vector length. -/
inductive Lanes where
  | b8 | h4 | s2 | b16 | h8 | s4 | d2
  deriving DecidableEq, Repr

def Lanes.all : List Lanes := [Lanes.b8,.h4,.s2,.b16,.h8,.s4,.d2]

def Lanes.bits : Lanes → Nat
  | .b8 | .b16 => 8 | .h4 | .h8 => 16 | .s2 | .s4 => 32 | .d2 => 64

def Lanes.full : Lanes → Bool
  | .b8 | .h4 | .s2 => false | _ => true

def Lanes.encode : Lanes → UInt32
  | .b8 => 0 | .h4 => 0x400000 | .s2 => 0x800000
  | .b16 => 0x40000000 | .h8 => 0x40400000 | .s4 => 0x40800000 | .d2 => 0x40c00000

inductive Neon where
  | add | sub | cmeq | eor | orr | and | fadd | fmin | fmax | fmul | fmla
  | tbl | tbl2 | zip1 | zip2 | uzp1 | uzp2 | trn1 | trn2
  | umull | umull2 | umlal | umlsl | smlal | sqrdmulh
  | urhadd | uqadd | uqsub | uabd | umin | umax | cmhi | bsl | udot | usdot
  deriving DecidableEq, Repr

def Neon.all : List Neon := [Neon.add,.sub,.cmeq,.eor,.orr,.and,.fadd,.fmin,.fmax,.fmul,.fmla,
    .tbl,.tbl2,.zip1,.zip2,.uzp1,.uzp2,.trn1,.trn2,.umull,.umull2,.umlal,.umlsl,.smlal,
    .sqrdmulh,.urhadd,.uqadd,.uqsub,.uabd,.umin,.umax,.cmhi,.bsl,.udot,.usdot]

def Neon.opcode : Neon → UInt32
  | .add => 0x0e208400 | .sub => 0x2e208400 | .cmeq => 0x2e208c00
  | .eor => 0x2e201c00 | .orr => 0x0ea01c00 | .and => 0x0e201c00
  | .fadd => 0x0e20d400 | .fmin => 0x0ea0f400 | .fmax => 0x0e20f400
  | .fmul => 0x2e20dc00 | .fmla => 0x0e20cc00
  | .tbl => 0x0e000000 | .tbl2 => 0x0e002000
  | .zip1 => 0x0e003800 | .zip2 => 0x0e007800
  | .uzp1 => 0x0e001800 | .uzp2 => 0x0e005800
  | .trn1 => 0x0e002800 | .trn2 => 0x0e006800
  | .umull | .umull2 => 0x2e20c000
  | .umlal => 0x2e208000 | .umlsl => 0x2e20a000 | .smlal => 0x0e208000
  | .sqrdmulh => 0x2e20b400 | .urhadd => 0x2e201400
  | .uqadd => 0x2e200c00 | .uqsub => 0x2e202c00 | .uabd => 0x2e207400
  | .umin => 0x2e206c00 | .umax => 0x2e206400 | .cmhi => 0x2e203400
  | .bsl => 0x2e601c00 | .udot => 0x2e809400 | .usdot => 0x0e809c00

def Neon.valid (op : Neon) (a : Lanes) : Bool :=
  match op with
  | .eor | .orr | .and | .tbl | .tbl2 | .bsl | .udot | .usdot => a.bits == 8
  | .fadd | .fmin | .fmax | .fmul | .fmla => a == .s4
  | .umull | .umlal | .umlsl | .smlal => !a.full
  | .umull2 => a.full && a != .d2
  | .sqrdmulh => a.bits == 16 || a.bits == 32
  | .urhadd | .uabd | .umin | .umax => a != .d2
  | _ => true

def Neon.tagBits (op : Neon) (a : Lanes) : UInt32 :=
  op.opcode ||| (if [Neon.fadd,.fmin,.fmax,.fmul,.fmla].contains op then (0x40000000 : UInt32) else a.encode)

def Neon.readsDst : Neon → Bool
  | .fmla | .umlal | .umlsl | .smlal | .bsl | .udot | .usdot => true
  | _ => false

inductive LaneShift where
  | shl | ushr | sshr | sli | sri
  deriving DecidableEq, Repr

def LaneShift.opcode : LaneShift → UInt32
  | .shl => 0x0f005400 | .ushr => 0x2f000400 | .sshr => 0x0f000400
  | .sli => 0x2f005400 | .sri => 0x2f004400

def LaneShift.all : List LaneShift := [.shl,.ushr,.sshr,.sli,.sri]

/-- immh:immb encodes w+k for left shifts and 2*w-k for right shifts.
    UXTL is USHLL with a zero left shift. Only Q=1 admits 64-bit lanes. -/
inductive VShift where
  | sqrshrun | sqrshrun2 | uxtl
  | lane (kind : LaneShift) (full : Bool)
  deriving DecidableEq, Repr

def VShift.all : List VShift :=
  [.uxtl,.sqrshrun,.sqrshrun2] ++ LaneShift.all.flatMap fun k => [.lane k false,.lane k true]

def VShift.opcode : VShift → UInt32
  | .sqrshrun => 0x2f008c00 | .sqrshrun2 => 0x6f008c00 | .uxtl => 0x2f00a400
  | .lane kind full => kind.opcode ||| (if full then (0x40000000 : UInt32) else 0)

def VShift.valid (op : VShift) (imm : BitVec 7) : Bool :=
  match op with
  | .uxtl => imm.toNat == 8 || imm.toNat == 16 || imm.toNat == 32
  | .lane _ full => 7 < imm.toNat && (full || imm.toNat < 64)
  | _ => 7 < imm.toNat && imm.toNat < 64

def VShift.left : VShift → Bool
  | .lane .shl _ | .lane .sli _ | .uxtl => true
  | _ => false

def VShift.readsDst : VShift → Bool
  | .lane .sli _ | .lane .sri _ | .sqrshrun2 => true
  | _ => false

def shiftWidth (imm : Nat) : Nat :=
  if imm < 16 then 8 else if imm < 32 then 16 else if imm < 64 then 32 else 64

/-- One-source bit operations on a general register. REV16 swaps the bytes
    of each halfword. TZCNT is RBIT followed by CLZ. -/
inductive BitOp where
  | rbit | rev16 | rev | clz
  deriving DecidableEq, Repr

def BitOp.opcode (w : Arm64Width) : BitOp → UInt32
  | .rbit => 0x5ac00000 | .rev16 => 0x5ac00400
  | .rev => if w == .w64 then (0x5ac00c00 : UInt32) else 0x5ac00800
  | .clz => 0x5ac01000

/-- Byte population count and the horizontal byte sum of its result. -/
inductive Vec8 where
  | cnt | addv
  deriving DecidableEq, Repr

def Vec8.opcode : Vec8 → UInt32
  | .cnt => 0x0e205800 | .addv => 0x0e31b800

inductive Offset where
  | scaled (units : BitVec 12)
  | unscaled (bytes : BitVec 9)
  | index (reg : Arm64Reg) (scaled : Bool)
  deriving Repr

def Offset.encode : Offset → UInt32
  | .scaled u => (0x01000000 : UInt32) ||| (u.toNat.toUInt32 <<< 10)
  | .unscaled b => b.toNat.toUInt32 <<< 12
  | .index m scale => (0x00206800 : UInt32) ||| (m.code <<< 16) ||| (if scale then (0x1000 : UInt32) else 0)

inductive Access where
  | ldr (w : Arm64Width) | str (w : Arm64Width)
  | ldrb | strb | ldrh | strh | ldrsb | ldrsh | ldrsw
  deriving Repr

def Access.opcode : Access → UInt32
  | .ldr .w64 => (0xf8400000 : UInt32) | .str .w64 => (0xf8000000 : UInt32)
  | .ldr .w32 => (0xb8400000 : UInt32) | .str .w32 => (0xb8000000 : UInt32)
  | .ldrb => (0x38400000 : UInt32) | .strb => (0x38000000 : UInt32)
  | .ldrh => (0x78400000 : UInt32) | .strh => (0x78000000 : UInt32)
  | .ldrsb => (0x38800000 : UInt32) | .ldrsh => (0x78800000 : UInt32) | .ldrsw => (0xb8800000 : UInt32)

inductive ScalarFP where
  | fadd | fsub | fmul | fdiv | fmin | fmax
  deriving Repr

def ScalarFP.opcode : ScalarFP → UInt32
  | .fadd => 0x1e202800 | .fsub => 0x1e203800
  | .fmul => 0x1e200800 | .fdiv => 0x1e201800
  | .fmin => 0x1e205800 | .fmax => 0x1e204800

def Arm64Width.ft (w : Arm64Width) : UInt32 := if w == .w64 then 0x400000 else 0

inductive FPUnary where
  | mov | neg | sqrt | floor | ceil | trunc | convert
  deriving Repr

def FPUnary.opcode : FPUnary → UInt32
  | .mov => 0x1e204000 | .neg => 0x1e214000 | .sqrt => 0x1e21c000
  | .floor => 0x1e254000 | .ceil => 0x1e24c000 | .trunc => 0x1e25c000
  | .convert => 0x1e22c000 -- FCVT D,S (destination width handled separately)

inductive FPExpr where
  | unary (op : FPUnary) (n : Arm64VReg)
  | binary (op : ScalarFP) (n m : Arm64VReg)
  | fma (n m a : Arm64VReg)
  | select (n m : Arm64VReg) (c : Arm64Cond)
  | bits (n : Arm64Reg)
  | int (unsigned : Bool) (iw : Arm64Width) (n : Arm64Reg)
  deriving Repr

def FPExpr.encode (w : Arm64Width) : FPExpr → UInt32
  | .unary .convert n => (if w == .w64 then (0x1e22c000 : UInt32) else 0x1e624000) ||| (n.code <<< 5)
  | .unary op n => op.opcode ||| w.ft ||| (n.code <<< 5)
  | .binary op n m => op.opcode ||| w.ft ||| (n.code <<< 5) ||| (m.code <<< 16)
  | .fma n m a => (0x1f000000 : UInt32) ||| w.ft ||| (n.code <<< 5) ||| (m.code <<< 16) ||| (a.code <<< 10)
  | .select n m c => (0x1e200c00 : UInt32) ||| w.ft ||| (n.code <<< 5) ||| (m.code <<< 16) ||| (c.code <<< 12)
  | .bits n => (0x1e270000 : UInt32) ||| w.ft ||| w.sf ||| (n.code <<< 5)
  | .int u iw n => (if u then (0x1e230000 : UInt32) else 0x1e220000) ||| w.ft ||| iw.sf ||| (n.code <<< 5)

inductive Crypto2 where
  | aese | aesmc | sha256su0
  deriving DecidableEq, Repr

def Crypto2.all : List Crypto2 := [Crypto2.aese,.aesmc,.sha256su0]

def Crypto2.opcode : Crypto2 → UInt32
  | .aese => 0x4e284800 | .aesmc => 0x4e286800 | .sha256su0 => 0x5e282800

inductive Crypto3 where
  | pmull | pmull2 | sha256h | sha256h2 | sha256su1
  deriving DecidableEq, Repr

def Crypto3.all : List Crypto3 := [Crypto3.pmull,.pmull2,.sha256h,.sha256h2,.sha256su1]

def Crypto3.opcode : Crypto3 → UInt32
  | .pmull => 0x0ee0e000 | .pmull2 => 0x4ee0e000
  | .sha256h => 0x5e004000 | .sha256h2 => 0x5e005000 | .sha256su1 => 0x5e006000

def Lanes.suffix : Lanes → String
  | .b8 => "8b" | .h4 => "4h" | .s2 => "2s" | .b16 => "16b"
  | .h8 => "8h" | .s4 => "4s" | .d2 => "2d"

def Lanes.widen : Lanes → Lanes
  | .b8 | .b16 => .h8 | .h4 | .h8 => .s4 | _ => .d2

def Neon.dst (op : Neon) (a : Lanes) : Lanes :=
  match op with
  | .umull | .umull2 | .umlal | .umlsl | .smlal => a.widen
  | .udot | .usdot => if a.full then .s4 else .s2
  | _ => a

def shiftLanes (w : Nat) (full : Bool) : Lanes :=
  if w == 8 then (if full then .b16 else .b8)
  else if w == 16 then (if full then .h8 else .h4)
  else if w == 32 then (if full then .s4 else .s2)
  else .d2

def VShift.dst (op : VShift) (w : Nat) : Lanes :=
  match op with
  | .lane _ full => shiftLanes w full
  | .uxtl => (shiftLanes w false).widen
  | _ => shiftLanes w (op == .sqrshrun2)

def VShift.src (op : VShift) (w : Nat) : Lanes :=
  match op with
  | .lane _ full => shiftLanes w full
  | .uxtl => shiftLanes w false
  | _ => (shiftLanes w false).widen

def Crypto2.readsDst (op : Crypto2) := op != .aesmc
def Crypto3.readsDst (op : Crypto3) := op != .pmull && op != .pmull2

/-- One entry per legal assembly form. Empty suffixes denote Q registers,
    # denotes an immediate and TBL's register list is flattened. -/
inductive VectorOp where
  | neon (op : Neon) (arr : Lanes)
  | moveV (arr : Lanes)
  | extract (full : Bool)
  | shift (op : VShift) (bits : Nat)
  | crypto2 (op : Crypto2)
  | crypto3 (op : Crypto3)
  | vec8 (op : Vec8)
  deriving Repr

structure VectorForm where
  name : String
  lanes : List String
  op : VectorOp
  readsDst : Bool := false
  feature : String := ""

-- Nullary constructors use their architectural spelling.
private def mnemonic [Repr α] (op : α) : String :=
  (reprStr op).splitOn "." |>.getLast!

def Crypto2.lanes : Crypto2 → String
  | .sha256su0 => "4s" | _ => "16b"

def Crypto3.lanes : Crypto3 → List String
  | .pmull => ["1q","1d","1d"] | .pmull2 => ["1q","2d","2d"]
  | .sha256h | .sha256h2 => ["","","4s"]
  | .sha256su1 => ["4s","4s","4s"]

def vectorForms : List VectorForm :=
  let neon := Neon.all.flatMap fun op => (Lanes.all.filter op.valid).map fun a =>
    let src := a.suffix
    let lanes := match op with
      | .tbl => [src,"16b",src]
      | .tbl2 => [src,"16b","16b",src]
      | _ => [(op.dst a).suffix,src,src]
    let feature := match op with | .udot => "dotprod" | .usdot => "i8mm" | _ => ""
    VectorForm.mk (if op == .tbl2 then "tbl" else mnemonic op) lanes (.neon op a) op.readsDst feature
  let shifts := VShift.all.flatMap fun op =>
    let name := match op with | .lane k _ => mnemonic k | _ => mnemonic op
    [8,16,32,64].filterMap fun w => do
      guard (op.valid (BitVec.ofNat 7 w))
      let args := [(op.dst w).suffix,(op.src w).suffix] ++ if op == .uxtl then [] else ["#"]
      return VectorForm.mk name args (.shift op w) op.readsDst ""
  let crypto2 := Crypto2.all.map fun op =>
    VectorForm.mk (mnemonic op) [op.lanes,op.lanes] (.crypto2 op) op.readsDst
      (if op == .sha256su0 then "sha2" else "aes")
  let crypto3 := Crypto3.all.map fun op =>
    VectorForm.mk (mnemonic op) op.lanes (.crypto3 op) op.readsDst
      (if op == .pmull || op == .pmull2 then "pmull" else "sha2")
  let aliases := [Lanes.b8,.b16].flatMap fun a =>
    let s := a.suffix
    [VectorForm.mk "mov" [s,s] (.moveV a) false "", VectorForm.mk "ext" [s,s,s,"#"] (.extract a.full) false ""]
  neon ++ shifts ++ crypto2 ++ crypto3 ++ aliases ++
    [{name := "cnt", lanes := ["8b","8b"], op := .vec8 .cnt},
     {name := "addv", lanes := ["b","8b"], op := .vec8 .addv}]

inductive Carry where
  | adds | adcs | subs | sbcs | adds32 | adcs32 | subs32 | sbcs32
  deriving DecidableEq, Repr

def Carry.opcode : Carry → UInt32
  | .adds32 => 0x2b000000 | .adcs32 => 0x3a000000 | .subs32 => 0x6b000000 | .sbcs32 => 0x7a000000
  | .adds => 0xab000000 | .adcs => 0xba000000 | .subs => 0xeb000000 | .sbcs => 0xfa000000

inductive Arm64Insn where
  | crypto2 (op : Crypto2) (d n : Arm64VReg)
  | crypto3 (op : Crypto3) (d n m : Arm64VReg)
  | carry (op : Carry) (d n m : Arm64Reg)
  | tb (nonzero : Bool) (n : Arm64Reg) (bit : BitVec 6) (delta : BitVec 14)
  | alu (op : Alu) (w : Arm64Width) (d n m : Arm64Reg)
  | shiftImm (op : Alu) (w : Arm64Width) (d n : Arm64Reg) (k : BitVec 6)
  | addShift (w : Arm64Width) (d n m : Arm64Reg) (shift : BitVec 6)
  | adjustSP (sub : Bool) (m : Arm64Reg)
  | mvn (w : Arm64Width) (d n : Arm64Reg)
  | bitOne (xor : Bool) (d n : Arm64Reg)
  | addImm (sub : Bool) (w : Arm64Width) (d n : Arm64Reg) (k : BitVec 12)
  | madd (sub : Bool) (w : Arm64Width) (d n m a : Arm64Reg)
  | mov (w : Arm64Width) (d n : Arm64Reg)
  | movz (w : Arm64Width) (d : Arm64Reg) (k : UInt16) (hw : BitVec 2)
  | movk (w : Arm64Width) (d : Arm64Reg) (k : UInt16) (hw : BitVec 2)
  | cmp (w : Arm64Width) (n m : Arm64Reg)
  | cmpImm (w : Arm64Width) (n : Arm64Reg) (k : BitVec 12)
  | tst (w : Arm64Width) (n m : Arm64Reg)
  | tstByte (n : Arm64Reg)
  | cset (w : Arm64Width) (d : Arm64Reg) (c : Arm64Cond)
  | csel (w : Arm64Width) (d n m : Arm64Reg) (c : Arm64Cond)
  | extend (e : Ext) (d n : Arm64Reg)
  | mem (op : Access) (t n : Arm64Reg) (off : Offset)
  | ldrQ (t : Arm64VReg) (n : Arm64Reg) (off : Offset)
  | strQ (t : Arm64VReg) (n : Arm64Reg) (off : Offset)
  | stp (a b : Arm64Reg) -- [sp, #-16]!
  | ldp (a b : Arm64Reg) -- [sp], #16
  | b (delta : BitVec 26)
  | bCond (c : Arm64Cond) (delta : BitVec 19)
  | cbz (w : Arm64Width) (n : Arm64Reg) (delta : BitVec 19)
  | cbnz (w : Arm64Width) (n : Arm64Reg) (delta : BitVec 19)
  | tbnz63 (n : Arm64Reg) (delta : BitVec 14)
  | bl (symbol : String)
  | ret
  | adrp (d : Arm64Reg) (symbol : String)
  | addLo12 (d n : Arm64Reg) (symbol : String)
  | adr (d : Arm64Reg) (delta : BitVec 21)
  | br (n : Arm64Reg)
  | brk (k : UInt16) -- terminal debug trap
  | memF (w : Arm64Width) (store : Bool) (t : Arm64VReg) (n : Arm64Reg) (off : Offset)
  | fp (w : Arm64Width) (d : Arm64VReg) (expr : FPExpr)
  | fcmp (w : Arm64Width) (n : Arm64VReg) (m : Option Arm64VReg)
  | fromF (w : Arm64Width) (d : Arm64Reg) (n : Arm64VReg)
  | fcvtz (w iw : Arm64Width) (unsigned : Bool) (d : Arm64Reg) (n : Arm64VReg)
  | neon (op : Neon) (arr : Lanes) (d n m : Arm64VReg)
  | extractV (full : Bool) (d n m : Arm64VReg) (k : BitVec 4)
  | shiftV (op : VShift) (d n : Arm64VReg) (imm : BitVec 7)
  | bitop (op : BitOp) (w : Arm64Width) (d n : Arm64Reg)
  | vec8 (op : Vec8) (d n : Arm64VReg)
  /-- Compare against Wm,SXTW or Xm,ASR #63. -/
  | cmpSigned (sxtw : Bool) (n m : Arm64Reg)
  deriving Repr

/-- BRK immediate that marks a proof obligation. The compiler places it below
    a view separation check that Lean must discharge statically. The certifier
    rejects a path that reaches it. Any other BRK is a permitted runtime trap. -/
def proofTrap : UInt16 := 2

def r3 (d n m : Arm64Reg) : UInt32 := d.code ||| (n.code <<< 5) ||| (m.code <<< 16)
def wide (w : Arm64Width) (d : Arm64Reg) (k : UInt16) (hw : BitVec 2) : UInt32 :=
  w.sf ||| d.code ||| (k.toUInt32 <<< 5) ||| (hw.toNat.toUInt32 <<< 21)

def encodeArm64 : Arm64Insn → UInt32
  | .crypto2 op d n => op.opcode ||| d.code ||| (n.code <<< 5)
  | .crypto3 op d n m => op.opcode ||| d.code ||| (n.code <<< 5) ||| (m.code <<< 16)
  | .carry op d n m => op.opcode ||| r3 d n m
  | .tb nz n bit k => (if nz then (0x37000000 : UInt32) else 0x36000000) ||| n.code |||
      (k.toNat.toUInt32 <<< 5) ||| ((bit.toNat.toUInt32 &&& 31) <<< 19) |||
      ((bit.toNat.toUInt32 &&& 32) <<< 26)
  | .alu op w d n m => w.sf ||| op.opcode ||| r3 d n m
  | .shiftImm op w d n k => w.sf ||| w.ft ||| Alu.shift op w.bits.toUInt32 k.toNat.toUInt32 |||
      d.code ||| (n.code <<< 5)
  | .addShift w d n m k => w.sf ||| (0x0b000000 : UInt32) ||| r3 d n m ||| (k.toNat.toUInt32 <<< 10)
  | .adjustSP sub m => (if sub then (0xcb2063ff : UInt32) else 0x8b2063ff) ||| (m.code <<< 16)
  | .mvn w d n => w.sf ||| (0x2a2003e0 : UInt32) ||| d.code ||| (n.code <<< 16)
  | .bitOne xor d n => (if xor then (0x52000000 : UInt32) else 0x12000000) ||| d.code ||| (n.code <<< 5)
  | .addImm sub w d n k => w.sf ||| (if sub then (0x51000000 : UInt32) else (0x11000000 : UInt32)) |||
      d.code ||| (n.code <<< 5) ||| (k.toNat.toUInt32 <<< 10)
  | .madd sub w d n m a => w.sf ||| (if sub then (0x1b008000 : UInt32) else (0x1b000000 : UInt32)) |||
      r3 d n m ||| (a.code <<< 10)
  | .mov w d n => w.sf ||| d.code ||| (if d == .sp || n == .sp then
      (0x11000000 : UInt32) ||| (n.code <<< 5) else (0x2a0003e0 : UInt32) ||| (n.code <<< 16))
  | .movz w d k hw => (0x52800000 : UInt32) ||| wide w d k hw
  | .movk w d k hw => (0x72800000 : UInt32) ||| wide w d k hw
  | .cmpSigned sxtw n m => (if sxtw then (0xeb20c000 : UInt32) else 0xeb80fc00) ||| r3 .xzr n m
  | .cmp w n m => w.sf ||| (0x6b000000 : UInt32) ||| r3 .xzr n m
  | .cmpImm w n k => w.sf ||| (0x7100001f : UInt32) ||| (n.code <<< 5) ||| (k.toNat.toUInt32 <<< 10)
  | .tst w n m => w.sf ||| (0x6a000000 : UInt32) ||| r3 .xzr n m
  | .tstByte n => (0x72001c1f : UInt32) ||| (n.code <<< 5)
  | .cset w d c => w.sf ||| (0x1a9f07e0 : UInt32) ||| d.code ||| ((c.code ^^^ 1) <<< 12)
  | .csel w d n m c => w.sf ||| (0x1a800000 : UInt32) ||| r3 d n m ||| (c.code <<< 12)
  | .extend e d n => e.opcode ||| d.code ||| (n.code <<< 5)
  | .mem op t n off => op.opcode ||| t.code ||| (n.code <<< 5) ||| off.encode
  | .ldrQ t n off => (0x3cc00000 : UInt32) ||| t.code ||| (n.code <<< 5) ||| off.encode
  | .strQ t n off => (0x3c800000 : UInt32) ||| t.code ||| (n.code <<< 5) ||| off.encode
  | .stp a b => (0xa9bf03e0 : UInt32) ||| a.code ||| (b.code <<< 10)
  | .ldp a b => (0xa8c103e0 : UInt32) ||| a.code ||| (b.code <<< 10)
  | .b k => (0x14000000 : UInt32) ||| k.toNat.toUInt32
  | .bCond c k => (0x54000000 : UInt32) ||| c.code ||| (k.toNat.toUInt32 <<< 5)
  | .cbz w n k => w.sf ||| (0x34000000 : UInt32) ||| n.code ||| (k.toNat.toUInt32 <<< 5)
  | .cbnz w n k => w.sf ||| (0x35000000 : UInt32) ||| n.code ||| (k.toNat.toUInt32 <<< 5)
  | .tbnz63 n k => (0xb7f80000 : UInt32) ||| n.code ||| (k.toNat.toUInt32 <<< 5)
  | .bl _symbol => (0x94000000 : UInt32)
  | .ret => (0xd65f03c0 : UInt32)
  | .adrp d _symbol => (0x90000000 : UInt32) ||| d.code
  | .addLo12 d n _symbol => (0x91000000 : UInt32) ||| d.code ||| (n.code <<< 5)
  | .adr d k => (0x10000000 : UInt32) ||| ((k.toNat.toUInt32 &&& 3) <<< 29) |||
      (((k.toNat.toUInt32 >>> 2) &&& 0x7ffff) <<< 5) ||| d.code
  | .br n => (0xd61f0000 : UInt32) ||| (n.code <<< 5)
  | .brk k => (0xd4200000 : UInt32) ||| (k.toUInt32 <<< 5)
  | .memF w store t n off => (if store then (0xbc000000 : UInt32) else 0xbc400000) |||
      (if w == .w64 then (0x40000000 : UInt32) else 0) ||| t.code ||| (n.code <<< 5) ||| off.encode
  | .fp w d expr => expr.encode w ||| d.code
  | .fcmp w n m => (0x1e202000 : UInt32) ||| w.ft ||| (n.code <<< 5) |||
      (match m with | none => 8 | some v => v.code <<< 16)
  | .fromF w d n => (0x1e260000 : UInt32) ||| w.ft ||| w.sf ||| d.code ||| (n.code <<< 5)
  | .fcvtz w iw u d n => (if u then (0x1e390000 : UInt32) else 0x1e380000) |||
      w.ft ||| iw.sf ||| d.code ||| (n.code <<< 5)
  | .neon op arr d n m => op.tagBits arr ||| d.code ||| (n.code <<< 5) ||| (m.code <<< 16)
  | .extractV full d n m k => (if full then (0x6e000000 : UInt32) else 0x2e000000) |||
      (k.toNat.toUInt32 <<< 11) ||| d.code ||| (n.code <<< 5) ||| (m.code <<< 16)
  | .shiftV op d n imm => op.opcode ||| (imm.toNat.toUInt32 <<< 16) ||| d.code ||| (n.code <<< 5)
  | .bitop op w d n => w.sf ||| BitOp.opcode w op ||| d.code ||| (n.code <<< 5)
  | .vec8 op d n => op.opcode ||| d.code ||| (n.code <<< 5)

def Offset.valid : Offset → Bool
  | .index m _ => m != .sp
  | .scaled _ | .unscaled _ => true

/-- Register 31 has a context-dependent meaning. Reject aliases that would
    give the instruction and the encoded word different semantics. -/
def Arm64Insn.valid : Arm64Insn → Bool
  | .alu op w d n m => ![d,n,m].contains .sp && (![Alu.umulh,.smulh,.smull,.umull].contains op || w == .w64)
  | .shiftImm op w d n k => [Alu.lsl,.lsr,.asr].contains op && d != .sp && n != .sp && k.toNat < w.bits
  | .crypto2 .. | .crypto3 .. => true
  | .tb _ n _ _ => n != .sp
  | .carry _ d n m | .csel _ d n m _ => ![d,n,m].contains .sp
  | .addShift w d n m k => ![d,n,m].contains .sp && k.toNat < w.bits
  | .adjustSP _ m | .tstByte m | .cset _ m _ | .cbz _ m _ | .cbnz _ m _
  | .tbnz63 m _ | .adrp m _ | .adr m _ | .fromF _ m _ | .fcvtz _ _ _ m _
  | .fp _ _ (.bits m) | .fp _ _ (.int _ _ m) => m != .sp
  | .br n => n != .sp && n != .xzr
  | .cmpSigned sxtw n m => n != .sp && m != .sp && (!sxtw || n != .xzr)
  | .mvn _ d n | .bitOne _ d n | .bitop _ _ d n | .cmp _ d n | .tst _ d n | .extend _ d n
  | .stp d n => d != .sp && n != .sp
  | .ldp a other => a != .sp && other != .sp && a != other
  | .addImm _ _ d n _ | .addLo12 d n _ => d != .xzr && n != .xzr
  | .madd _ _ d n m a => ![d,n,m,a].contains .sp
  | .mov _ d n => !([d,n].contains .sp && [d,n].contains .xzr)
  | .movz w d _ hw | .movk w d _ hw => d != .sp && hw.toNat * 16 < w.bits
  | .cmpImm _ n _ => n != .xzr
  | .mem _ t n off => t != .sp && n != .xzr && off.valid
  | .ldrQ _ n off | .strQ _ n off | .memF _ _ _ n off => n != .xzr && off.valid
  | .neon op arr .. => op.valid arr
  | .extractV full _ _ _ k => full || k.toNat < 8
  | .shiftV op _ _ imm => op.valid imm
  | .b _ | .bCond .. | .bl _ | .ret | .brk _ | .fp .. | .fcmp .. | .vec8 .. => true

/-- FNV-1a of the Blood types, encoder and validity checks derived from the
    definitions above. ExportArm64Blood.lean recomputes it and refuses to
    build when they change without this value. -/
def arm64SchemaFingerprint : UInt64 := 18255416587769000436


def vecRegs : List Arm64VReg :=
  [.v0,.v1,.v2,.v3,.v4,.v5,.v6,.v7,.v8,.v9,.v10,.v11,.v12,.v13,.v14,.v15,
   .v16,.v17,.v18,.v19,.v20,.v21,.v22,.v23,.v24,.v25,.v26,.v27,.v28,.v29,.v30,.v31]


private def xr : List Arm64Reg :=
  [.x0,.x1,.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,
   .x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.xzr]

private def tag (x : UInt32) := x.toNat &&& 0xffe0fc00
private def field (k : Nat) (x : UInt32) := (x.toNat >>> k) &&& 31
private def vrAt (k : Nat) := vecRegs[k]?.getD .v0
private def xrAt (k : Nat) := xr[k]?.getD .xzr

private inductive VideoTag where
  | lanes (op : Neon) (arr : Lanes)
  | extract (full : Bool) (k : BitVec 4)
  | shift (op : VShift)
  deriving DecidableEq

private def videoTag (key : Nat) : Option VideoTag := do
  if key &&& 0xbfff87ff == 0x2e000000 then
    return .extract (key >>> 30 == 1) (BitVec.ofNat 4 (key >>> 11))
  if let some op := VShift.all.find? (·.opcode.toNat == key &&& 0xff9fffff) then
    return .shift op
  -- Filter by the fixed bits first, then compare the complete encoding.
  Neon.all.findSome? fun op => do
    guard (op.opcode.toNat &&& 0xbf3fffff == key &&& 0xbf3fffff)
    let a ← Lanes.all.find? fun a =>
      op.valid a && (op.tagBits a).toNat == key
    return .lanes op a

private def imm7 (x : UInt32) := BitVec.ofNat 7 (x.toNat >>> 16)

private def extCandidate (w : UInt32) : Option Arm64Insn := do
  let d := field 0 w
  let n := field 5 w
  let m := field 16 w
  let key := tag w
  if let some op := Crypto2.all.find? (tag ·.opcode == key) then
    return .crypto2 op (vrAt d) (vrAt n)
  if let some op := Crypto3.all.find? (tag ·.opcode == key) then
    return .crypto3 op (vrAt d) (vrAt n) (vrAt m)
  if let some op := [Carry.adds,.adcs,.subs,.sbcs,.adds32,.adcs32,.subs32,.sbcs32].find? (tag ·.opcode == key) then
    return .carry op (xrAt d) (xrAt n) (xrAt m)
  match ← videoTag key with
  | .lanes op arr => return .neon op arr (vrAt d) (vrAt n) (vrAt m)
  | .extract full k => return .extractV full (vrAt d) (vrAt n) (vrAt m) k
  | .shift op => return .shiftV op (vrAt d) (vrAt n) (imm7 w)

private def baseAt (n : Nat) := if n = 31 then Arm64Reg.sp else xrAt n

private def qCandidate (w : UInt32) : Arm64Insn :=
  let t := vrAt (field 0 w)
  let n := baseAt (field 5 w)
  let off := if w.toNat >>> 24 = 0x3d then Offset.scaled (BitVec.ofNat 12 (w.toNat >>> 10))
    else .index (xrAt (field 16 w)) (w.toNat &&& 0x1000 != 0)
  if (w.toNat >>> 22) % 2 == 1 then .ldrQ t n off else .strQ t n off

private def candidate (w : UInt32) : Option Arm64Insn :=
  if w.toNat >>> 24 = 0xd4 then none
  else if w.toNat >>> 24 = 0x3c ∨ w.toNat >>> 24 = 0x3d then some (qCandidate w)
  else extCandidate w

/-- Two-source instructions have fixed bits at Rm. Always check the full
    word, including that field. BRK belongs to the base decoder. -/
def decodeExtension (w : UInt32) : Option Arm64Insn :=
  (candidate w).filter
    fun i => encodeArm64 i == w && i.valid

private theorem tag_or (x y : UInt32) : tag (x ||| y) = tag x ||| tag y := by
  simp [tag, Nat.and_or_distrib_right]
private theorem field_or (k : Nat) (x y : UInt32) :
    field k (x ||| y) = field k x ||| field k y := by
  simp [field, Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]

private theorem vFields (r : Arm64VReg) :
    tag r.code = 0 ∧
    (r.code.toNat >>> 24) = 0 ∧
    vrAt (field 0 r.code) = r ∧
    field 5 r.code = 0 ∧
    field 16 r.code = 0 ∧
    tag (r.code <<< 5) = 0 ∧
    ((r.code <<< 5).toNat >>> 24) = 0 ∧
    field 0 (r.code <<< 5) = 0 ∧
    vrAt (field 5 (r.code <<< 5)) = r ∧
    field 16 (r.code <<< 5) = 0 ∧
    tag (r.code <<< 16) = 0 ∧
    ((r.code <<< 16).toNat >>> 24) = 0 ∧
    field 0 (r.code <<< 16) = 0 ∧
    field 5 (r.code <<< 16) = 0 ∧
    vrAt (field 16 (r.code <<< 16)) = r := by
  cases r <;> decide

private theorem xFields (r : Arm64Reg) (h : r ≠ .sp) :
    tag r.code = 0 ∧
    (r.code.toNat >>> 24) = 0 ∧
    xrAt (field 0 r.code) = r ∧
    field 5 r.code = 0 ∧
    field 16 r.code = 0 ∧
    tag (r.code <<< 5) = 0 ∧
    ((r.code <<< 5).toNat >>> 24) = 0 ∧
    field 0 (r.code <<< 5) = 0 ∧
    xrAt (field 5 (r.code <<< 5)) = r ∧
    field 16 (r.code <<< 5) = 0 ∧
    tag (r.code <<< 16) = 0 ∧
    ((r.code <<< 16).toNat >>> 24) = 0 ∧
    field 0 (r.code <<< 16) = 0 ∧
    field 5 (r.code <<< 16) = 0 ∧
    xrAt (field 16 (r.code <<< 16)) = r := by
  cases r <;> first | contradiction | decide

private theorem crypto2Fields (op : Crypto2) :
    op.opcode.toNat >>> 24 ≠ 0xd4 ∧ field 0 op.opcode = 0 ∧ field 5 op.opcode = 0 := by
  cases op <;> decide

theorem crypto2_roundtrip (op : Crypto2) (d n : Arm64VReg) :
    decodeExtension (encodeArm64 (.crypto2 op d n)) = some (.crypto2 op d n) := by
  apply Option.filter_eq_some_iff.mpr
  refine ⟨?_, by simp [Arm64Insn.valid]⟩
  simp only [candidate,extCandidate, encodeArm64, UInt32.toNat_or, Nat.shiftRight_or_distrib,
    tag_or, field_or, crypto2Fields, vFields, Nat.zero_or, Nat.or_zero, ite_false]
  cases op <;> rfl

private theorem crypto3Fields (op : Crypto3) :
    op.opcode.toNat >>> 24 ≠ 0xd4 ∧ field 0 op.opcode = 0 ∧ field 5 op.opcode = 0 ∧ field 16 op.opcode = 0 := by
  cases op <;> decide

theorem crypto3_roundtrip (op : Crypto3) (d n m : Arm64VReg) :
    decodeExtension (encodeArm64 (.crypto3 op d n m)) = some (.crypto3 op d n m) := by
  apply Option.filter_eq_some_iff.mpr
  refine ⟨?_, by simp [Arm64Insn.valid]⟩
  simp only [candidate,extCandidate, encodeArm64, UInt32.toNat_or, Nat.shiftRight_or_distrib,
    tag_or, field_or, crypto3Fields, vFields, Nat.zero_or, Nat.or_zero, ite_false]
  cases op <;> rfl

private theorem carryFields (op : Carry) :
    op.opcode.toNat >>> 24 ≠ 0xd4 ∧ field 0 op.opcode = 0 ∧ field 5 op.opcode = 0 ∧ field 16 op.opcode = 0 := by
  cases op <;> decide

theorem carry_roundtrip (op : Carry) (d n m : Arm64Reg)
    (hd : d ≠ .sp) (hn : n ≠ .sp) (hm : m ≠ .sp) :
    decodeExtension (encodeArm64 (.carry op d n m)) = some (.carry op d n m) := by
  apply Option.filter_eq_some_iff.mpr
  refine ⟨?_, by simp [Arm64Insn.valid,Ne.symm hd,Ne.symm hn,Ne.symm hm]⟩
  simp only [candidate,extCandidate, encodeArm64, r3, UInt32.toNat_or, Nat.shiftRight_or_distrib,
    tag_or, field_or, carryFields, xFields d hd, xFields n hn, xFields m hm, Nat.zero_or, Nat.or_zero, ite_false]
  cases op <;> rfl

/-- Prove uniqueness only on the fixed tag bits. The register fields
    below are independent, including destructive and overlapping operands. -/
private def videoFields (x : UInt32) (v : VideoTag) : Prop :=
  x.toNat >>> 24 ≠ 0xd4 ∧ ¬ (x.toNat >>> 24 = 0x3c ∨ x.toNat >>> 24 = 0x3d) ∧ field 0 x = 0 ∧ field 5 x = 0 ∧
  Crypto2.all.find? (tag ·.opcode == tag x) = none ∧
  Crypto3.all.find? (tag ·.opcode == tag x) = none ∧
  [Carry.adds,.adcs,.subs,.sbcs,.adds32,.adcs32,.subs32,.sbcs32].find? (tag ·.opcode == tag x) = none ∧
  videoTag (tag x) = some v

private instance (x v) : Decidable (videoFields x v) := by unfold videoFields; infer_instance

private theorem neonFields (op : Neon) (a : Lanes) (h : op.valid a = true) :
    videoFields (op.tagBits a) (.lanes op a) ∧ field 16 (op.tagBits a) = 0 := by
  revert h
  cases op <;> cases a <;> decide +kernel

theorem neon_roundtrip (op : Neon) (a : Lanes) (d n m : Arm64VReg) (h : op.valid a = true) :
    decodeExtension (encodeArm64 (.neon op a d n m)) = some (.neon op a d n m) := by
  apply Option.filter_eq_some_iff.mpr
  refine ⟨?_, by simp [Arm64Insn.valid,h]⟩
  obtain ⟨⟨ht,hq,h0,h5,h2,h3,hc,hv⟩,h16⟩ := neonFields op a h
  simp only [candidate,extCandidate, encodeArm64, UInt32.toNat_or, Nat.shiftRight_or_distrib,
    tag_or, field_or, vFields, Nat.zero_or, Nat.or_zero, ht,hq,h0,h5,h16,h2,h3,hc,hv,ite_false]
  rfl

private theorem extractFields (full : Bool) (k : BitVec 4) :
    let x := (if full then (0x6e000000 : UInt32) else 0x2e000000) ||| (k.toNat.toUInt32 <<< 11)
    videoFields x (.extract full k) ∧ field 16 x = 0 := by
  revert k; cases full <;> decide +kernel

theorem extract_roundtrip (full : Bool) (d n m : Arm64VReg) (k : BitVec 4)
    (h : (full || k.toNat < 8) = true) :
    decodeExtension (encodeArm64 (.extractV full d n m k)) = some (.extractV full d n m k) := by
  apply Option.filter_eq_some_iff.mpr
  refine ⟨?_, by simp only [Arm64Insn.valid,h,beq_self_eq_true,Bool.and_self]⟩
  suffices ∀ x, videoFields x (.extract full k) ∧ field 16 x = 0 →
      candidate (x ||| d.code ||| (n.code <<< 5) ||| (m.code <<< 16)) = some (.extractV full d n m k) from
    this _ (extractFields full k)
  rintro x ⟨⟨ht,hq,h0,h5,h2,h3,hc,hv⟩,h16⟩
  simp only [candidate,extCandidate, UInt32.toNat_or, Nat.shiftRight_or_distrib,
    tag_or, field_or, vFields, Nat.zero_or, Nat.or_zero, ht,hq,h0,h5,h16,h2,h3,hc,hv,ite_false]
  rfl

private theorem shiftFields (op : VShift) (i : BitVec 7) :
    let x := op.opcode ||| (i.toNat.toUInt32 <<< 16)
    videoFields x (.shift op) ∧ imm7 x = i := by
  revert i; cases op with
  | lane kind full => cases kind <;> cases full <;> decide +kernel
  | _ => decide +kernel

private theorem imm7_regs (x : UInt32) (d n : Arm64VReg) :
    imm7 (x ||| d.code ||| (n.code <<< 5)) = imm7 x := by
  have lo (r : Arm64VReg) : r.code.toNat >>> 16 = 0 ∧ (r.code <<< 5).toNat >>> 16 = 0 := by
    cases r <;> decide
  simp only [imm7,UInt32.toNat_or,Nat.shiftRight_or_distrib,lo,Nat.or_zero]

theorem shiftV_roundtrip (op : VShift) (d n : Arm64VReg) (i : BitVec 7)
    (h : op.valid i = true) :
    decodeExtension (encodeArm64 (.shiftV op d n i)) = some (.shiftV op d n i) := by
  apply Option.filter_eq_some_iff.mpr
  refine ⟨?_, by simp only [Arm64Insn.valid,h,beq_self_eq_true,Bool.and_self]⟩
  suffices ∀ x, videoFields x (.shift op) ∧ imm7 x = i →
      candidate (x ||| d.code ||| (n.code <<< 5)) = some (.shiftV op d n i) from
    this _ (shiftFields op i)
  rintro x ⟨⟨ht,hq,h0,h5,h2,h3,hc,hv⟩,hi⟩
  simp only [candidate,extCandidate, UInt32.toNat_or, Nat.shiftRight_or_distrib,
    tag_or, field_or, vFields, Nat.zero_or, Nat.or_zero, ht,hq,h0,h5,h2,h3,hc,hv,imm7_regs,hi,ite_false]
  rfl

theorem decodeExtension_brk {w : UInt32} (h : w.toNat >>> 24 = 0xd4) :
    decodeExtension w = none := by simp [decodeExtension,candidate,h]

private theorem qBase (n : Arm64Reg) (h : n ≠ .xzr) :
    let x := n.code <<< 5
    field 0 x = 0 ∧ baseAt (field 5 x) = n ∧ field 16 x = 0 ∧
    x.toNat >>> 24 = 0 ∧ x.toNat >>> 22 = 0 ∧ x.toNat >>> 10 = 0 ∧ x.toNat &&& 4096 = 0 := by
  cases n <;> first | contradiction | decide

private theorem qReg (t : Arm64VReg) :
    t.code.toNat >>> 22 = 0 ∧ t.code.toNat >>> 10 = 0 ∧ t.code.toNat &&& 4096 = 0 := by
  cases t <;> decide

private theorem qIndex (m : Arm64Reg) (h : m ≠ .sp) (b : Bool) :
    let x := (Offset.index m b).encode
    field 0 x = 0 ∧ field 5 x = 0 ∧ xrAt (field 16 x) = m ∧
    x.toNat >>> 24 = 0 ∧ x.toNat >>> 22 = 0 ∧
    x.toNat &&& 4096 = (if b then 4096 else 0) := by
  cases m <;> cases b <;> first | contradiction | decide

private theorem qScaled (k : BitVec 12) :
    let x := (Offset.scaled k).encode
    field 0 x = 0 ∧ field 5 x = 0 ∧ x.toNat >>> 24 = 1 ∧ x.toNat >>> 22 = 4 ∧
    x.toNat >>> 10 = 16384 + k.toNat := by
  have lim := k.isLt
  have h : (k.toNat.toUInt32 <<< 10).toNat = k.toNat * 1024 := by
    simp [Nat.shiftLeft_eq]; omega
  have f (j : Nat) : field j (k.toNat.toUInt32 <<< 10) = (k.toNat * 1024 / 2^j) % 32 := by
    rw [field,h,Nat.shiftRight_eq_div_pow]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
  simp only [Offset.encode,field_or,f,UInt32.toNat_or,Nat.shiftRight_or_distrib,h,
    show field 0 0x01000000 = 0 by decide,show field 5 0x01000000 = 0 by decide,Nat.zero_or]
  have hj : (k.toNat * 1024) >>> 10 = k.toNat := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [show (k.toNat * 1024) >>> 24 = 0 by rw [Nat.shiftRight_eq_div_pow]; omega,
      show (k.toNat * 1024) >>> 22 = 0 by rw [Nat.shiftRight_eq_div_pow]; omega,hj]
  refine ⟨by omega,by omega,by decide,by decide,?_⟩
  change 16384 ||| k.toNat = _
  exact (Nat.two_pow_add_eq_or_of_lt (show k.toNat < 2^14 by omega) 1).symm

private theorem qCode (x : UInt32) (h : x = 0x3cc00000 ∨ x = 0x3c800000) :
    field 0 x = 0 ∧ field 5 x = 0 ∧ field 16 x = 0 ∧ x.toNat >>> 24 = 60 ∧
    x.toNat >>> 10 % 4096 = 0 ∧ x.toNat &&& 4096 = 0 := by
  rcases h with rfl|rfl <;> decide

theorem q_index_roundtrip (t : Arm64VReg) (n m : Arm64Reg) (b : Bool) (hn : n ≠ .xzr) (hm : m ≠ .sp) :
    let off := Offset.index m b
    decodeExtension (encodeArm64 (.ldrQ t n off)) = some (.ldrQ t n off) ∧
    decodeExtension (encodeArm64 (.strQ t n off)) = some (.strQ t n off) := by
  constructor <;> apply Option.filter_eq_some_iff.mpr <;>
    refine ⟨?_, by simp [Arm64Insn.valid,Offset.valid,hn,hm]⟩
  all_goals
    simp only [candidate,qCandidate,encodeArm64,field_or,UInt32.toNat_or,Nat.shiftRight_or_distrib,
      Nat.and_or_distrib_right,vFields,qReg,qBase n hn,qIndex m hm b,
      qCode _ (.inl (rfl : (0x3cc00000 : UInt32) = _)),qCode _ (.inr (rfl : (0x3c800000 : UInt32) = _)),
      Nat.or_zero,Nat.zero_or]
    cases b <;> rfl

theorem q_scaled_roundtrip (t : Arm64VReg) (n : Arm64Reg) (k : BitVec 12) (hn : n ≠ .xzr) :
    let off := Offset.scaled k
    decodeExtension (encodeArm64 (.ldrQ t n off)) = some (.ldrQ t n off) ∧
    decodeExtension (encodeArm64 (.strQ t n off)) = some (.strQ t n off) := by
  have low (x : Nat) (h : x % 4096 = 0) : BitVec.ofNat 12 (x ||| (16384 + k.toNat)) = k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,Nat.or_mod_two_pow,h,Nat.zero_or]
    have := k.isLt
    omega
  constructor <;> apply Option.filter_eq_some_iff.mpr <;>
    refine ⟨?_, by simp [Arm64Insn.valid,Offset.valid,hn]⟩
  all_goals
    simp only [candidate,qCandidate,encodeArm64,field_or,UInt32.toNat_or,Nat.shiftRight_or_distrib,
      vFields,qReg,qBase n hn,qScaled k,Nat.or_zero,Nat.zero_or,
      qCode _ (.inl (rfl : (0x3cc00000 : UInt32) = _)),qCode _ (.inr (rfl : (0x3c800000 : UInt32) = _)),
      low ((0x3cc00000 : UInt32).toNat >>> 10) (by decide),low ((0x3c800000 : UInt32).toNat >>> 10) (by decide)]
    rfl

end MallowCert.Arm64
