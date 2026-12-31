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
  | brIf (depth : Nat) | ret | call (idx : Nat) | drop | select
  | get (i : Nat) | set (i : Nat) | tee (i : Nat) | globalGet | globalSet
  | iconst (w : Word) (n : Int) | fconst (bits : UInt32) | dconst (bits : UInt64)
  | unary (op : Unary) | bin (w : Word) (op : Bin) | cmp (w : Word) (op : Cmp)
  | quot (w : Word) (op : DivOp) (guarded : Bool)
  | divConst (w : Word) (op : DivOp) (k : Int)
  | float (w : Word) (op : FBin) | vector (op : VecBin)
  | views (len : Nat)
  | mem (op : MemOp) (offset : Nat) (bound : Option (Region × Nat))
  | enter (size floor : Nat) | zeroFrame (size : Nat) | leave (size : Nat)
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

end MallowCert.Wasm
