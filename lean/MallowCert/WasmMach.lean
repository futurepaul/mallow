import Std

namespace MallowCert.Wasm

inductive WasmValType where
  | i32 | i64 | f32 | f64 | v128
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq

inductive Word where
  | w32 | w64
  deriving Repr, DecidableEq, BEq

def Word.ty : Word → WasmValType
  | .w32 => .i32
  | .w64 => .i64

def Word.bits : Word → Nat
  | .w32 => 32
  | .w64 => 64

inductive Bin where
  | add | sub | mul | and | or | xor | shl | shrS | shrU | rotl
  deriving Repr, DecidableEq, BEq

inductive DivOp where
  | divS | divU | remS | remU
  deriving Repr, DecidableEq, BEq

inductive Cmp where
  | eq | ne | ltS | ltU | gtS | gtU | leS | leU | geS | geU
  deriving Repr, DecidableEq, BEq

inductive FBin where
  | add | sub | mul | div | min | max | eq | ne | lt | gt | le | ge
  deriving Repr, DecidableEq, BEq

def Word.fty : Word → WasmValType
  | .w32 => .f32
  | .w64 => .f64

def FBin.result (w : Word) : FBin → WasmValType
  | .add | .sub | .mul | .div | .min | .max => w.fty
  | .eq | .ne | .lt | .gt | .le | .ge => .i32

inductive FUnary where
  | neg | sqrt | ceil | floor | trunc
  deriving Repr, DecidableEq, BEq

/-- Total on zero: `clz` and `ctz` then return the width. -/
inductive BitCount where
  | clz | ctz | popcnt
  deriving Repr, DecidableEq, BEq

inductive Unary where
  | eqz (w : Word) | wrap | extend (signed : Bool)
  | convert (dst src : Word) (signed : Bool)
  | sat (dst src : Word) (signed : Bool)
  | reinterpret (w : Word) (toFloat : Bool)
  | promote | demote
  | fp (w : Word) (op : FUnary)
  | count (w : Word) (op : BitCount)
  deriving Repr, DecidableEq, BEq

def Unary.types : Unary → WasmValType × WasmValType
  | .eqz w => (w.ty, .i32)
  | .wrap => (.i64, .i32)
  | .extend _ => (.i32, .i64)
  | .convert d s _ => (s.ty, d.fty)
  | .sat d s _ => (s.fty, d.ty)
  | .reinterpret w true => (w.ty, w.fty)
  | .reinterpret w false => (w.fty, w.ty)
  | .promote => (.f32, .f64)
  | .demote => (.f64, .f32)
  | .fp w _ => (w.fty, w.fty)
  | .count w _ => (w.ty, w.ty)

inductive VecBin where
  | and | or | xor | add32 | sub32 | mul32 | addF | subF | mulF | divF
  deriving Repr, DecidableEq, BEq

inductive MemOp where
  | load8S | load8U | load16S | load16U | load32 | load64 | loadF | loadD | loadV
  | store8 | store16 | store32 | store64 | storeF | storeD | storeV
  deriving Repr, DecidableEq, BEq

def MemOp.align : MemOp → Nat
  | .load8S | .load8U | .store8 => 0
  | .load16S | .load16U | .store16 => 1
  | .load32 | .loadF | .store32 | .storeF => 2
  | .load64 | .store64 | .loadD | .storeD => 3
  | .loadV | .storeV => 4

def MemOp.bytes (o : MemOp) := 2 ^ o.align

def MemOp.ty : MemOp → WasmValType
  | .load8S | .load8U | .load16S | .load16U | .load32 | .store8 | .store16 | .store32 => .i32
  | .load64 | .store64 => .i64
  | .loadF | .storeF => .f32
  | .loadD | .storeD => .f64
  | .loadV | .storeV => .v128

def MemOp.write : MemOp → Bool
  | .load8S | .load8U | .load16S | .load16U | .load32 | .load64 | .loadF | .loadD | .loadV => false
  | .store8 | .store16 | .store32 | .store64 | .storeF | .storeD | .storeV => true

/-- Slice and pool lengths are element counts. Pointers carry a fixed byte extent. -/
inductive Region where
  | slice (base len stride : Nat)
  | ptr (base size : Nat)
  | frame (size : Nat)
  | static (addr size : Nat)
  deriving Repr, DecidableEq, BEq

structure Grant where
  region : Region
  writable : Bool
  deriving Repr, DecidableEq, BEq

/-- Guarded operations are indivisible straight-line sequences with only a
    private, void trap-if. The binary codec checks the entire expansion. -/
inductive WasmInsn where
  | unreachable | block | loop | ifThen | otherwise | «end» | br (depth : Nat)
  | brIf (depth : Nat) | brTable (depths : List Nat) (fallback : Nat) | ret | call (idx : Nat) | drop | select
  | get (i : Nat) | set (i : Nat) | tee (i : Nat) | globalGet | globalSet
  | iconst (w : Word) (n : Int) | fconst (bits : UInt32) | dconst (bits : UInt64)
  | unary (op : Unary) | bin (w : Word) (op : Bin) | cmp (w : Word) (op : Cmp)
  | quot (w : Word) (op : DivOp) (guarded : Bool)
  | divConst (w : Word) (op : DivOp) (k : Int)
  | float (w : Word) (op : FBin) | vector (op : VecBin)
  | views (len : Nat)
  | mem (op : MemOp) (offset : Nat) (bound : Option (Region × Nat))
  | enter (size floor : Nat) | zeroFrame (size : Nat) | leave (size : Nat)
  | returnCallIndirect (typeIdx : Nat)
  deriving Repr, DecidableEq, BEq

structure Signature where
  args : List WasmValType
  result : Option WasmValType
  deriving Repr, DecidableEq, BEq

structure Func where
  sig : Signature
  locals : List WasmValType
  code : List WasmInsn
  deriving Repr, DecidableEq, BEq

structure Segment where
  addr : Nat
  bytes : List UInt8
  deriving Repr, DecidableEq, BEq

structure WasmModule where
  pages : Nat
  funcs : List Func
  exports : List (String × Nat)
  segments : List Segment
  table : List Nat := []
  deriving Repr, DecidableEq, BEq

structure Contract where
  sig : Signature
  grants : List Grant := []
  frame : Nat := 0
  deriving Repr, DecidableEq, BEq

structure Policy where
  funcs : List Contract
  exports : List (String × Nat)
  pages : Nat := 16
  floor : Nat := 65536
  segments : List Segment := []
  table : List Nat := []
  deriving Repr, DecidableEq, BEq

/-- Scratch locals follow the frame pointer. No vector local is needed
    unless a vector store actually occurs. -/
def Func.fp (f : Func) :=
  f.sig.args.length + f.locals.length - (if f.locals.getLast? == some .v128 then 10 else 9)

def scratch (fp : Nat) : WasmValType → Nat
  | .i32 => fp + 2
  | .i64 => fp + 3
  | .f32 => fp + 4
  | .f64 => fp + 6
  | .v128 => fp + 9

def lhsScratch (fp : Nat) : Word → Nat
  | .w32 => fp + 1
  | .w64 => fp + 5

/-! Binary format shared by the object codec and the generated Blood emitter.
    Prefixed instructions keep their subopcode separate from the prefix.
    SIMD arithmetic subopcodes are unsigned LEBs, not single bytes. -/

abbrev Bytes := List UInt8

def Section.type : UInt8 := 0x01
def Section.function : UInt8 := 0x03
def Section.table : UInt8 := 0x04
def Section.memory : UInt8 := 0x05
def Section.global : UInt8 := 0x06
def Section.export : UInt8 := 0x07
def Section.element : UInt8 := 0x09
def Section.code : UInt8 := 0x0a
def Section.data : UInt8 := 0x0b

def funcType : UInt8 := 0x60
def funcref : UInt8 := 0x70
def emptyBlock : UInt8 := 0x40

def WasmValType.encoding : WasmValType → UInt8
  | .i32 => 0x7f
  | .i64 => 0x7e
  | .f32 => 0x7d
  | .f64 => 0x7c
  | .v128 => 0x7b

def Op.unreachable : UInt8 := 0x00
def Op.nop : UInt8 := 0x01
def Op.block : UInt8 := 0x02
def Op.loop : UInt8 := 0x03
def Op.ifThen : UInt8 := 0x04
def Op.otherwise : UInt8 := 0x05
def Op.endBlock : UInt8 := 0x0b
def Op.br : UInt8 := 0x0c
def Op.brIf : UInt8 := 0x0d
def Op.brTable : UInt8 := 0x0e
def Op.ret : UInt8 := 0x0f
def Op.call : UInt8 := 0x10
def Op.returnCallIndirect : UInt8 := 0x13
def Op.drop : UInt8 := 0x1a
def Op.select : UInt8 := 0x1b
def Op.localGet : UInt8 := 0x20
def Op.localSet : UInt8 := 0x21
def Op.localTee : UInt8 := 0x22
def Op.globalGet : UInt8 := 0x23
def Op.globalSet : UInt8 := 0x24
def Op.i32Const : UInt8 := 0x41
def Op.i64Const : UInt8 := 0x42
def Op.f32Const : UInt8 := 0x43
def Op.f64Const : UInt8 := 0x44
def Op.misc : UInt8 := 0xfc
def Op.simd : UInt8 := 0xfd
def Op.memoryFill : UInt8 := 0x0b

private def iop (w : Word) (b : UInt8) : UInt8 := if w == .w32 then b else b+0x12

private def binCode : Bin → UInt8
  | .add => 0x6a | .sub => 0x6b | .mul => 0x6c
  | .and => 0x71 | .or => 0x72 | .xor => 0x73
  | .shl => 0x74 | .shrS => 0x75 | .shrU => 0x76 | .rotl => 0x77

private def cmpCode : Cmp → UInt8
  | .eq => 0x46 | .ne => 0x47 | .ltS => 0x48 | .ltU => 0x49
  | .gtS => 0x4a | .gtU => 0x4b | .leS => 0x4c | .leU => 0x4d
  | .geS => 0x4e | .geU => 0x4f

def Unary.opcode : Unary → UInt8
  | .eqz .w32 => 0x45 | .eqz .w64 => 0x50
  | .wrap => 0xa7
  | .extend s => if s then 0xac else 0xad
  | .fp w op =>
    let code : UInt8 := match op with
      | .neg => 0x8c | .sqrt => 0x91 | .ceil => 0x8d | .floor => 0x8e | .trunc => 0x8f
    if w == .w32 then code else code+14
  | .convert d w sign =>
    (if d == .w32 then 0xb2 else 0xb7) + (if w == .w32 then 0 else 2) + (if sign then 0 else 1)
  | .sat d w sign =>
    (if d == .w32 then 0 else 4) + (if w == .w32 then 0 else 2) + (if sign then 0 else 1)
  | .count w op => iop w (match op with | .clz => 0x67 | .ctz => 0x68 | .popcnt => 0x69)
  | .promote => 0xbb
  | .demote => 0xb6
  | .reinterpret w toFloat => (if toFloat then 0xbe else 0xbc) + (if w == .w32 then 0 else 1)

private def fop : FBin → UInt8
  | .add => 0x92 | .sub => 0x93 | .mul => 0x94 | .div => 0x95
  | .min => 0x96 | .max => 0x97 | .eq => 0x5b | .ne => 0x5c
  | .lt => 0x5d | .gt => 0x5e | .le => 0x5f | .ge => 0x60

def VecBin.opcode : VecBin → Nat
  | .and => 78 | .or => 80 | .xor => 81 | .add32 => 174 | .sub32 => 177
  | .mul32 => 181 | .addF => 228 | .subF => 229 | .mulF => 230 | .divF => 231

def MemOp.opcode : MemOp → UInt8
  | .load8S => 0x2c | .load8U => 0x2d | .load16S => 0x2e | .load16U => 0x2f
  | .load32 => 0x28 | .load64 => 0x29 | .loadF => 0x2a | .loadV => 0
  | .store8 => 0x3a | .store16 => 0x3b | .store32 => 0x36 | .store64 => 0x37
  | .loadD => 0x2b | .storeD => 0x39
  | .storeF => 0x38 | .storeV => 11

private def divCode : DivOp → UInt8
  | .divS => 0x6d | .divU => 0x6e | .remS => 0x6f | .remU => 0x70


def Bin.opcode (w : Word) (op : Bin) := iop w (binCode op)
def DivOp.opcode (w : Word) (op : DivOp) := iop w (divCode op)
def Cmp.opcode (w : Word) (op : Cmp) := cmpCode op + (if w == .w32 then 0 else 11)
def FBin.opcode (w : Word) (op : FBin) :=
  let b := fop op
  if w == .w32 then b else b + (if b < 0x80 then 6 else 14)

def unaryCode (op : Unary) : Bytes :=
  match op with
  | .sat .. => [Op.misc, op.opcode]
  | _ => [op.opcode]

def memCode (op : MemOp) : Bytes :=
  match op with
  | .loadV | .storeV => [Op.simd, op.opcode]
  | _ => [op.opcode]

end MallowCert.Wasm
