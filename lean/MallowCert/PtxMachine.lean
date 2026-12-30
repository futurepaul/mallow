/- Safety projection of PTX. Inputs include arbitrary results for every load,
   floating operation and shuffle, independently at every dynamic instruction.
   The register machine executes actual branches and modular integer arithmetic.
   Neither floating accuracy nor freedom from data races is claimed. -/
import MallowCert.PtxMach
import MallowCert.Domain

namespace MallowCert.Ptx

structure Buffer where
  name : String
  base : Nat
  count : Nat
  stride : Nat
  writable : Bool
  deriving DecidableEq, Repr

def Buffer.bytes (b : Buffer) := b.count * b.stride

structure Launch where
  blocks : Nat
  buffers : List Buffer
  sharedBase : String → Nat

def Launch.buf (a : Launch) (name : String) : Buffer :=
  (a.buffers.find? (·.name == name)).getD ⟨name,0,0,0,false⟩

def PtxType.bytes : PtxType → Nat
  | .pred | .u8 | .s8 => 1
  | .u16 | .s16 | .b16 | .f16 => 2
  | .u32 | .s32 | .b32 | .f32 => 4
  | .u64 | .s64 | .b64 => 8
  | .v4_u32 | .v4_f32 => 16

def PtxType.modulus (t : PtxType) := if t == .pred then 2 else 2 ^ (8 * t.bytes)
def PtxType.signed (t : PtxType) := [.s8,.s16,.s32,.s64].contains t
def PtxType.floating (t : PtxType) := [.f16,.f32,.v4_f32].contains t

structure Input where
  launch : Launch
  cta : Nat
  tid : Nat
  /-- Only used to interpret an abstract loop header. -/
  idx : Nat := 0

abbrev Regs := PtxReg → Nat
abbrev Oracle := Nat → Regs

inductive Bin where
  | add32 | add64 | mul32 | wide | mul64 | band | shl | shr | lt | le | eq
  deriving DecidableEq, Repr

def Bin.eval (op : Bin) (x y : Nat) : Nat :=
  match op with
  | .add32 => (x + y) % 2^32
  | .add64 => (x + y) % 2^64
  | .mul32 => (x * y) % 2^32
  | .wide => (x % 2^32) * (y % 2^32)
  | .mul64 => (x * y) % 2^64
  | .band => (x &&& y) % 2^32
  | .shl => (x <<< min 32 y) % 2^32
  | .shr => (x % 2^32) >>> min 32 y
  | .lt => if x < y then 1 else 0
  | .le => if x ≤ y then 1 else 0
  | .eq => if x = y then 1 else 0

/-- The same syntax describes an instruction RHS and a symbolic value.
    idx and top never occur in decoded instructions. -/
inductive Term where
  | num (n : Nat)
  | tid | cta | idx | top
  | base (name : String)
  | len (name : String)
  | shared (name : String)
  | reg (r : PtxReg)
  | low (x : Term)
  | bin (op : Bin) (x y : Term)
  deriving DecidableEq, Repr

def Term.eval (u : Input) (r : Regs) : Term → Nat
  | .num n => n
  | .tid => u.tid
  | .cta => u.cta
  | .idx => u.idx
  | .base s => (u.launch.buf s).base
  | .len s => (u.launch.buf s).count
  | .shared s => u.launch.sharedBase s
  | .reg d => r d
  | .low x => x.eval u r % 2^32
  | .bin op x y => op.eval (x.eval u r) (y.eval u r)
  | .top => 0

inductive Act where
  | assign (d : PtxReg) (rhs : Term)
  | forget (ds : List PtxReg)
  | jump (pc : Nat)
  | branch (p : PtxReg) (yes no : Nat)
  | sync (ds : List PtxReg)
  | mem (write : Bool) (sp : Space) (t : PtxType) (addr : PtxReg) (ds : List PtxReg)
  | divide (t : PtxType) (d : PtxReg) (x y : Term)
  | ret | fault
  deriving Repr

def arg (m : PtxModule) : Arg → Option Term
  | .reg r => some (.reg r)
  | .imm n => some (.num n)
  | .symbol name => some (.shared name)
  | .floatBits .. => none
  | .special .tid_x => some .tid
  | .special .ctaid_x => some .cta
  | .special .ntid_x => some (.num m.threads)
  | .special .ntid_y | .special .ntid_z => some (.num 1)
  | .special _ => some (.num 0)

def alu (op : Op) (t : PtxType) (xs : List Term) : Option Term :=
  match op,t,xs with
  | .mov,.u64,[x] | .mov,.b64,[x] => some x
  | .mov,.u32,[x] | .mov,.b32,[x] => some (.low x)
  | .addOp,.u32,[x,y] => some (.bin .add32 x y)
  | .addOp,.u64,[x,y] => some (.bin .add64 x y)
  | .mul_wide,.u32,[x,y] => some (.bin .wide x y)
  | .mul_lo,.u64,[x,y] => some (.bin .mul64 x y)
  | .mad_lo,.u32,[x,y,z] => some (.bin .add32 (.bin .mul32 x y) z)
  | .andOp,.b32,[x,y] => some (.bin .band x y)
  | .shl,.b32,[x,y] => some (.bin .shl x y)
  | .shr,.b32,[x,y] => some (.bin .shr x y)
  | _,_,_ => none

def assign (d : PtxReg) : Option Term → Act
  | none => .forget [d]
  | some e => .assign d e

def lower (m : PtxModule) (pc : Nat) : PtxInsn → Act
  | .ret => .ret
  | .trap .. => .fault
  | .label .. => .jump (pc+1)
  | .barrier => .sync []
  | .warp _ d _ => if m.threads % 32 == 0 then .sync [d] else .fault
  | .unpack lo hi _ => .forget [lo,hi]
  | .bra p target =>
    match m.code.findIdx? (· == .label target) with
    | none => .fault
    | some to =>
      match p with
      | none => .jump to
      | some (.positive r) => .branch r to (pc+1)
      | some (.negative r) => .branch r (pc+1) to
  | .mem w s t a ds => .mem w s t a (if w then [] else ds)
  | .param .u64 d name =>
    let n := ((name.drop 6).dropEnd 4).toString
    if name == "param_" ++ n ++ "_ptr" then .assign d (.base n)
    else if name == "param_" ++ n ++ "_len" then .assign d (.len n)
    else .fault
  | .param _ d _ => .forget [d]
  | .cvt .plain .u32 .u64 d x | .cvt .plain .u64 .u32 d x =>
    assign d ((arg m x).map Term.low)
  | .cvt _ _ _ d _ => .forget [d]
  | .setp c t d x y => assign d do
    let b ← match c with
      | .eq => some Bin.eq
      | .le => some Bin.le
      | .lt => some Bin.lt
      | _ => none
    let narrow ← match t with
      | .u32 => some Term.low
      | .u64 => some id
      | _ => none
    return .bin b (narrow (← arg m x)) (narrow (← arg m y))
  | .alu op t d args =>
    if (op == .divOp || op == .rem) && !t.floating then
      match args.mapM (arg m) with
      | some [x,y] => .divide t d x y
      | _ => .fault
    else assign d ((args.mapM (arg m)).bind (alu op t))

def fetch (m : PtxModule) (pc : Nat) : Act :=
  ((m.code[pc]?).map (lower m pc)).getD .fault

inductive Event where
  | access (sp : Space) (addr : Nat) (t : PtxType) (write : Bool)
  | divide (divisor : Nat) (overflow : Bool)
  | sync (pc : Nat)
  | localOp
  deriving Repr

def Event.syncPC : Event → Option Nat
  | .sync pc => some pc
  | _ => none

def syncs (es : List Event) := es.filterMap Event.syncPC

def put {α} (r : PtxReg → α) (d : PtxReg) (x : α) := fun i => if i = d then x else r i

def overwrite {α} (r : PtxReg → α) (ds : List PtxReg) (data : PtxReg → α) :=
  fun i => if ds.contains i then data i else r i

def division (t : PtxType) (x y : Nat) : Event :=
  .divide (y % t.modulus) (t.signed && y % t.modulus == t.modulus - 1 &&
    x % t.modulus == t.modulus / 2)

/-- Oracle time advances on every instruction, even on a backedge. -/
def advance (u : Input) (pc : Nat) (r data : Regs) : Act → Option (Event × Nat × Regs)
  | .ret | .fault => none
  | .assign d x => some (.localOp,pc+1,put r d (x.eval {u with idx := 0} r))
  | .forget ds => some (.localOp,pc+1,overwrite r ds data)
  | .jump to => some (.localOp,to,r)
  | .branch p yes no => some (.localOp,if r p ≠ 0 then yes else no,r)
  | .sync ds => some (.sync pc,pc+1,overwrite r ds data)
  | .mem w sp t a ds => some (.access sp (r a) t w,pc+1,overwrite r ds data)
  | .divide t d x y => some (division t (x.eval {u with idx := 0} r) (y.eval {u with idx := 0} r),pc+1,overwrite r [d] data)

inductive Executes (m : PtxModule) (u : Input) (data : Oracle) :
    Nat → Nat → Regs → List Event → Prop where
  | ret {k pc r} (h : fetch m pc = .ret) : Executes m u data k pc r []
  | next {k pc r e dest s es}
      (h : advance u pc r (data k) (fetch m pc) = some (e,dest,s))
      (rest : Executes m u data (k+1) dest s es) :
      Executes m u data k pc r (e :: es)

structure PtxMachine (n : Nat) where
  remaining : Fin n → List Event
  globalMem : Nat → UInt8
  sharedMem : Nat → UInt8

def PtxMachine.active {n} (s : PtxMachine n) (i : Fin n) := !(s.remaining i).isEmpty

def PtxMachine.commit {n} (s : PtxMachine n) (e : Event) (data : Nat → UInt8) : PtxMachine n :=
  match e with
  | .access sp start t w =>
    let update := fun (old : Nat → UInt8) (p : Nat) =>
      if w && start ≤ p && p < start + t.bytes then data (p - start) else old p
    if sp == .shared then {s with sharedMem := update s.sharedMem}
    else {s with globalMem := update s.globalMem}
  | _ => s

/-- Arbitrary interleavings between rendezvous. No lane can cross a barrier
    alone, including when another lane has already returned. -/
inductive Step {n : Nat} (s : PtxMachine n) : PtxMachine n → Prop where
  | localStep (i : Fin n) (e : Event) (tail : List Event) (data : Nat → UInt8)
      (head : s.remaining i = e :: tail) (localOnly : e.syncPC = none) :
      Step s {s.commit e data with remaining := fun j => if j = i then tail else s.remaining j}
  | rendezvous (pc : Nat) (tails : Fin n → List Event)
      (all : ∀ i, s.remaining i = .sync pc :: tails i) :
      Step s {s with remaining := tails}

end MallowCert.Ptx
