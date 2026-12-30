import Std

namespace MallowCert.Wasm

inductive WasmValType where
  | i32 | i64 | f32 | v128
  deriving Repr, DecidableEq, BEq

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
  | add | sub | mul | and | or | xor | shl | shrS | shrU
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

def FBin.result : FBin → WasmValType
  | .add | .sub | .mul | .div | .min | .max => .f32
  | .eq | .ne | .lt | .gt | .le | .ge => .i32

inductive Unary where
  | eqz (w : Word) | wrap | extend (signed : Bool)
  | convert (w : Word) (signed : Bool) | trunc (w : Word) (signed : Bool)
  | neg | sqrt
  deriving Repr, DecidableEq, BEq

def Unary.types : Unary → WasmValType × WasmValType
  | .eqz w => (w.ty, .i32)
  | .wrap => (.i64, .i32)
  | .extend _ => (.i32, .i64)
  | .convert w _ => (w.ty, .f32)
  | .trunc w _ => (.f32, w.ty)
  | .neg | .sqrt => (.f32, .f32)

inductive VecBin where
  | and | or | xor | add32 | sub32 | mul32 | addF | subF | mulF | divF
  deriving Repr, DecidableEq, BEq

inductive MemOp where
  | load8S | load8U | load16S | load16U | load32 | load64 | loadF | loadV
  | store8 | store16 | store32 | store64 | storeF | storeV
  deriving Repr, DecidableEq, BEq

def MemOp.align : MemOp → Nat
  | .load8S | .load8U | .store8 => 0
  | .load16S | .load16U | .store16 => 1
  | .load32 | .loadF | .store32 | .storeF => 2
  | .load64 | .store64 => 3
  | .loadV | .storeV => 4

def MemOp.bytes (o : MemOp) := 2 ^ o.align

def MemOp.ty : MemOp → WasmValType
  | .load8S | .load8U | .load16S | .load16U | .load32 | .store8 | .store16 | .store32 => .i32
  | .load64 | .store64 => .i64
  | .loadF | .storeF => .f32
  | .loadV | .storeV => .v128

def MemOp.write : MemOp → Bool
  | .load8S | .load8U | .load16S | .load16U | .load32 | .load64 | .loadF | .loadV => false
  | .store8 | .store16 | .store32 | .store64 | .storeF | .storeV => true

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
  | iconst (w : Word) (n : Int) | fconst (bits : UInt32)
  | unary (op : Unary) | bin (w : Word) (op : Bin) | cmp (w : Word) (op : Cmp)
  | quot (w : Word) (op : DivOp) (guarded : Bool)
  | checkedTrunc (w : Word) (sign : Bool)
  | divConst (w : Word) (op : DivOp) (k : Int)
  | float (op : FBin) | vector (op : VecBin)
  | mem (op : MemOp) (offset : Nat) (bound : Option (Region × Nat))
  | enter (size floor : Nat) | leave (size : Nat)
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
  f.sig.args.length + f.locals.length - (if f.locals.getLast? == some .v128 then 7 else 6)

def scratch (fp : Nat) : WasmValType → Nat
  | .i32 => fp + 2
  | .i64 => fp + 3
  | .f32 => fp + 4
  | .v128 => fp + 6

def lhsScratch (fp : Nat) : Word → Nat
  | .w32 => fp + 1
  | .w64 => fp + 5

end MallowCert.Wasm
