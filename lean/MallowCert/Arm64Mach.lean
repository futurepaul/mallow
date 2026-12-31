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
  | add | sub | and | orr | eor | mul | umulh | sdiv | udiv | lsl | lsr | asr
  deriving DecidableEq, Repr

def Alu.opcode : Alu → UInt32
  | .add => 0x0b000000 | .sub => 0x4b000000
  | .and => 0x0a000000 | .orr => 0x2a000000 | .eor => 0x4a000000
  | .mul => 0x1b007c00 | .umulh => 0x1bc07c00 | .sdiv => 0x1ac00c00 | .udiv => 0x1ac00800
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

inductive Neon where
  | add16b | add4s | fadd4s | fmin4s | fmax4s | fmul4s | fmla4s
  deriving BEq, Repr

def Neon.opcode : Neon → UInt32
  | .add16b => 0x4e208400 | .add4s => 0x4ea08400
  | .fadd4s => 0x4e20d400 | .fmin4s => 0x4ea0f400
  | .fmax4s => 0x4e20f400 | .fmul4s => 0x6e20dc00 | .fmla4s => 0x4e20cc00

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

inductive Arm64Insn where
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
  | brk (k : UInt16) -- terminal debug trap
  | memF (w : Arm64Width) (store : Bool) (t : Arm64VReg) (n : Arm64Reg) (off : Offset)
  | fp (w : Arm64Width) (d : Arm64VReg) (expr : FPExpr)
  | fcmp (w : Arm64Width) (n : Arm64VReg) (m : Option Arm64VReg)
  | fromF (w : Arm64Width) (d : Arm64Reg) (n : Arm64VReg)
  | fcvtz (w iw : Arm64Width) (unsigned : Bool) (d : Arm64Reg) (n : Arm64VReg)
  | neon (op : Neon) (d n m : Arm64VReg)
  | bitop (op : BitOp) (w : Arm64Width) (d n : Arm64Reg)
  | vec8 (op : Vec8) (d n : Arm64VReg)
  deriving Repr

/-- BRK immediate that marks a proof obligation. The compiler places it below
    a view separation check that Lean must discharge statically. The certifier
    rejects a path that reaches it. Any other BRK is a permitted runtime trap. -/
def proofTrap : UInt16 := 2

def r3 (d n m : Arm64Reg) : UInt32 := d.code ||| (n.code <<< 5) ||| (m.code <<< 16)
def wide (w : Arm64Width) (d : Arm64Reg) (k : UInt16) (hw : BitVec 2) : UInt32 :=
  w.sf ||| d.code ||| (k.toUInt32 <<< 5) ||| (hw.toNat.toUInt32 <<< 21)

def encodeArm64 : Arm64Insn → UInt32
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
  | .brk k => (0xd4200000 : UInt32) ||| (k.toUInt32 <<< 5)
  | .memF w store t n off => (if store then (0xbc000000 : UInt32) else 0xbc400000) |||
      (if w == .w64 then (0x40000000 : UInt32) else 0) ||| t.code ||| (n.code <<< 5) ||| off.encode
  | .fp w d expr => expr.encode w ||| d.code
  | .fcmp w n m => (0x1e202000 : UInt32) ||| w.ft ||| (n.code <<< 5) |||
      (match m with | none => 8 | some v => v.code <<< 16)
  | .fromF w d n => (0x1e260000 : UInt32) ||| w.ft ||| w.sf ||| d.code ||| (n.code <<< 5)
  | .fcvtz w iw u d n => (if u then (0x1e390000 : UInt32) else 0x1e380000) |||
      w.ft ||| iw.sf ||| d.code ||| (n.code <<< 5)
  | .neon op d n m => op.opcode ||| d.code ||| (n.code <<< 5) ||| (m.code <<< 16)
  | .bitop op w d n => w.sf ||| BitOp.opcode w op ||| d.code ||| (n.code <<< 5)
  | .vec8 op d n => op.opcode ||| d.code ||| (n.code <<< 5)

def Offset.valid : Offset → Bool
  | .index m _ => m != .sp
  | .scaled _ | .unscaled _ => true

/-- Register 31 has a context-dependent meaning. Reject aliases that would
    give the instruction and the encoded word different semantics. -/
def Arm64Insn.valid : Arm64Insn → Bool
  | .alu op w d n m => ![d,n,m].contains .sp && (op != .umulh || w == .w64)
  | .shiftImm op w d n k => [Alu.lsl,.lsr,.asr].contains op && d != .sp && n != .sp && k.toNat < w.bits
  | .csel _ d n m _ => ![d,n,m].contains .sp
  | .addShift w d n m k => ![d,n,m].contains .sp && k.toNat < w.bits
  | .adjustSP _ m | .tstByte m | .cset _ m _ | .cbz _ m _ | .cbnz _ m _
  | .tbnz63 m _ | .adrp m _ | .fromF _ m _ | .fcvtz _ _ _ m _
  | .fp _ _ (.bits m) | .fp _ _ (.int _ _ m) => m != .sp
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
  | .b _ | .bCond .. | .bl _ | .ret | .brk _ | .fp .. | .fcmp .. | .neon .. | .vec8 .. => true

/-- FNV-1a of the Blood types, encoder and validity checks derived from the
    definitions above. ExportArm64Blood.lean recomputes it and refuses to
    build when they change without this value. -/
def arm64SchemaFingerprint : UInt64 := 10288236305595473607

end MallowCert.Arm64
