/- Safety projection of PTX. Inputs include arbitrary results for every load,
   floating operation and shuffle, independently at every dynamic instruction.
   The register machine executes actual branches and modular integer arithmetic.
   Floating accuracy is not claimed. Commit order between lanes is arbitrary, so
   nothing here depends on the order of racing stores. PtxCertify proves which
   non-atomic global stores of one dispatch are disjoint. -/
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
  scalar : String → Nat := fun _ => 0

def Launch.buf (a : Launch) (name : String) : Buffer :=
  (a.buffers.find? (·.name == name)).getD ⟨name,0,0,0,false⟩

/-- The launch scalar map is total. Its reserved, non-identifier keys
    represent the host's immutable input image, indexed by byte offset.
    No bits of this image come from a trial launch. -/
def roKey (name : String) (off : Nat) := s!"ro:{name}:{off}"
def Launch.roMem (a : Launch) (name : String) (off : Nat) := a.scalar (roKey name off)

def PtxType.bytes : PtxType → Nat
  | .pred | .u8 | .s8 => 1
  | .u16 | .s16 | .b16 | .f16 => 2
  | .u32 | .s32 | .b32 | .f32 => 4
  | .u64 | .s64 | .b64 => 8
  | .v4_u32 | .v4_f32 => 16

def PtxType.modulus (t : PtxType) := if t == .pred then 2 else 2 ^ (8 * t.bytes)
def PtxType.signed (t : PtxType) := [.s8,.s16,.s32,.s64].contains t
def PtxType.floating (t : PtxType) := [.f16,.f32,.v4_f32].contains t

abbrev Regs := PtxReg → Nat
abbrev Oracle := Nat → Regs

structure Input where
  launch : Launch
  cta : Nat
  tid : Nat
  /-- Ghost snapshots for the verifier only. The machine always runs with these erased. -/
  ghosts : Oracle := fun _ _ => 0
  /-- Counters of the loops that all lanes turn together, by header. Ghosts too,
      but equal in every lane. -/
  rounds : Nat → Nat := fun _ => 0

def Input.real (u : Input) : Input := { u with ghosts := fun _ _ => 0, rounds := fun _ => 0 }

def byteLane (signed : Bool) (word lane : Nat) : Int :=
  let byte := (word >>> (8*lane)) % 256
  if signed && byte ≥ 128 then (byte : Int) - 256 else byte

/-- Lane 0 is the low byte. PTX sign-extends the second operand in both
    variants. Signed and unsigned accumulator interpretations agree mod 2^32. -/
def dp4a (signed : Bool) (a b acc : Nat) : Nat :=
  let product := fun i => byteLane signed a i * byteLane true b i
  (((acc : Int) + product 0 + product 1 + product 2 + product 3) % (2^32)).toNat

/-- The value an atomic leaves in memory. The instruction returns `old`. -/
def Atom.eval (op : Atom) (old x y : Nat) : Nat :=
  match op with
  | .add => (old + x) % 2^32
  | .min => Nat.min old (x % 2^32)
  | .max => Nat.max old (x % 2^32)
  | .or => (old ||| x) % 2^32
  | .cas => if old = x % 2^32 then y % 2^32 else old

inductive Tri where
  | sel | sel64 | dotS | dotU
  deriving DecidableEq, Repr

def Tri.eval : Tri → Nat → Nat → Nat → Nat
  | .sel, x,y,p => (if p ≠ 0 then x else y) % 2^32
  | .sel64, x,y,p => (if p ≠ 0 then x else y) % 2^64
  | .dotS, a,b,c => dp4a true a b c
  | .dotU, a,b,c => dp4a false a b c

inductive Bin where
  | sub32 | sub64 | xor32 | xor64 | min32 | max32 | bor | div32 | rem32 | ne | add32 | add64 | mul32 | wide | mul64 | band | shl | shr | lt | le | eq
  deriving DecidableEq, Repr

def Bin.eval (op : Bin) (x y : Nat) : Nat :=
  match op with
  | .sub64 => (x % 2^64 + 2^64 - y % 2^64) % 2^64
  | .xor64 => (x ^^^ y) % 2^64
  | .xor32 => (x ^^^ y) % 2^32
  | .sub32 => (x % 2^32 + 2^32 - y % 2^32) % 2^32
  | .min32 => min (x % 2^32) (y % 2^32)
  | .max32 => max (x % 2^32) (y % 2^32)
  | .bor => (x ||| y) % 2^32
  | .div32 => (x % 2^32) / (y % 2^32)
  | .rem32 => (x % 2^32) % (y % 2^32)
  | .ne => if x ≠ y then 1 else 0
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
    sym, load, idx, round and top never occur in decoded instructions. sym and
    load are both ghost snapshots. load marks a word that came out of memory.
    round is the counter that every lane has at the loop header `pc`. -/
inductive Term where
  | num (n : Nat)
  | tid | cta | grid | top
  | scalar (name : String)
  | sym (id : Nat) (r : PtxReg)
  | load (id : Nat) (r : PtxReg)
  /-- A verifier expression for one immutable global word. The decoded
      machine still takes its value from the per-instruction oracle. -/
  | ro (name : String) (address : Term)
  | idx (id : Nat) (r : PtxReg)
  | round (pc : Nat)
  | tri (op : Tri) (x y z : Term)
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
  | .grid => u.launch.blocks
  | .scalar s => u.launch.scalar s
  | .ro name addr => u.launch.roMem name (addr.eval u r - (u.launch.buf name).base)
  | .sym id d | .load id d => u.ghosts id d
  | .idx id d => ((u.ghosts id d % (2^32-4)) / 4) * 4
  | .round pc => u.rounds pc
  | .tri op x y z => op.eval (x.eval u r) (y.eval u r) (z.eval u r)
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
  | gather (a : PtxReg) (ds : List PtxReg)
  | mem (write : Bool) (sp : Space) (t : PtxType) (addr : PtxReg) (ds : List PtxReg)
  | atomic (op : Atom) (d addr : PtxReg) (x y : Term)
  | divide (t : PtxType) (d : PtxReg) (x y : Term) (rem : Bool)
  | ret | fault
  deriving Repr

def arg (m : PtxModule) : Arg → Option Term
  | .reg r => some (.reg r)
  | .imm n => some (.num n)
  | .symbol name => some (.shared name)
  | .floatBits .. => none
  | .special .tid_x => some .tid
  | .special .ctaid_x => some .cta
  | .special .nctaid_x => some .grid
  | .special .ntid_x => some (.num m.threads)
  | .special .ntid_y | .special .ntid_z => some (.num 1)
  | .special _ => some (.num 0)

def alu (op : Op) (t : PtxType) (xs : List Term) : Option Term :=
  match op,t,xs with
  | .mov,.u64,[x] | .mov,.b64,[x] => some x
  | .mov,.u32,[x] | .mov,.b32,[x] => some (.low x)
  | .dp4a_s,.s32,[x,y,z] => some (.tri .dotS x y z)
  | .dp4a_u,.s32,[x,y,z] => some (.tri .dotU x y z)
  | .selp,.u64,[x,y,z] => some (.tri .sel64 x y z)
  | .selp,.f32,[x,y,z] | .selp,.u32,[x,y,z] | .selp,.b32,[x,y,z] => some (.tri .sel x y z)
  | .mov,.s32,[x] => some (.low x)
  | .mov,.s64,[x] => some x
  -- Two's complement sums, differences and low products ignore the sign.
  | .addOp,.s32,[x,y] => some (.bin .add32 x y)
  | .subOp,.s32,[x,y] => some (.bin .sub32 x y)
  | .mul_lo,.s32,[x,y] => some (.bin .mul32 x y)
  | .addOp,.s64,[x,y] => some (.bin .add64 x y)
  | .subOp,.s64,[x,y] => some (.bin .sub64 x y)
  | .mul_lo,.s64,[x,y] => some (.bin .mul64 x y)
  | .notOp,.pred,[x] => some (.bin .eq x (.num 0))
  | .mov,.pred,[x] => some x
  | .subOp,.u64,[x,y] => some (.bin .sub64 x y)
  | .xorOp,.b32,[x,y] => some (.bin .xor32 x y)
  | .subOp,.u32,[x,y] => some (.bin .sub32 x y)
  | .minOp,.u32,[x,y] => some (.bin .min32 x y)
  | .maxOp,.u32,[x,y] => some (.bin .max32 x y)
  | .orOp,.b32,[x,y] => some (.bin .bor x y)
  | .andOp,.pred,[x,y] => some (.bin .band x y)
  | .orOp,.pred,[x,y] => some (.bin .bor x y)
  | .mul_lo,.u32,[x,y] => some (.bin .mul32 x y)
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
  -- The products are not claimed: each lane receives arbitrary words.
  | .mma _ d _ _ _ => if m.threads % 32 == 0 then .sync d else .fault
  | .ldmatrix ds a => if m.threads % 32 == 0 then .gather a ds else .fault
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
  | .atom op d a args =>
    match op,args.mapM (arg m) with
    | .cas,some [x,y] => .atomic .cas d a x y
    | .cas,_ => .fault
    | op,some [x] => .atomic op d a x (.num 0)
    | _,_ => .fault
  | .param .u64 d name =>
    let n := ((name.drop 6).dropEnd 4).toString
    if name == "param_" ++ n ++ "_ptr" then .assign d (.base n)
    else if name == "param_" ++ n ++ "_len" then .assign d (.len n)
    else .assign d (.scalar name)
  | .param .u32 d name | .param .s32 d name => .assign d (.low (.scalar name))
  | .param _ d _ => .forget [d]
  | .cvt .plain .s64 .s32 d x =>
    assign d do
      let sign := Term.num (2^31)
      return .bin .sub64 (.bin .xor32 (← arg m x) sign) sign
  -- Non-saturating integer narrowing keeps the low word regardless of
  -- signedness. In particular i32 literals arrive as cvt.s32.u64.
  | .cvt .plain .s32 .u64 d x | .cvt .plain .s32 .s64 d x
  | .cvt .plain .u32 .u64 d x | .cvt .plain .u32 .s64 d x
  | .cvt .plain .u64 .u32 d x =>
    assign d ((arg m x).map Term.low)
  | .cvt _ _ _ d _ => .forget [d]
  | .setp c t d x y => assign d do
    let b ← match c with
      | .eq => some Bin.eq
      | .ne => some Bin.ne
      | .ge | .le => some Bin.le
      | .gt | .lt => some Bin.lt
      | _ => none
    let narrow ← match t with
      | .u32 => some Term.low
      | .s32 => some (fun x => Term.bin .xor32 x (.num 2147483648))
      | .s64 => some (fun x => Term.bin .xor64 x (.num (2^63)))
      | .u64 => some id
      | _ => none
    let l := narrow (← arg m x)
    let r := narrow (← arg m y)
    return if c == .gt || c == .ge then .bin b r l else .bin b l r
  | .alu op t d args =>
    if (op == .divOp || op == .rem) && !t.floating then
      match args.mapM (arg m) with
      | some [x,y] => .divide t d x y (op == .rem)
      | _ => .fault
    else assign d ((args.mapM (arg m)).bind (alu op t))

def fetch (m : PtxModule) (pc : Nat) : Act :=
  ((m.code[pc]?).map (lower m pc)).getD .fault

inductive Event where
  | access (sp : Space) (addr : Nat) (t : PtxType) (write : Bool)
  | atomic (op : Atom) (addr x y : Nat)
  | divide (divisor : Nat) (overflow : Bool)
  | sync (pc : Nat)
  /-- A rendezvous at which the lane also has its 16-byte shared row read. -/
  | gather (pc addr : Nat)
  | localOp
  deriving Repr

def Event.syncPC : Event → Option Nat
  | .sync pc | .gather pc _ => some pc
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
  | .assign d x => some (.localOp,pc+1,put r d (x.eval u.real r))
  | .forget ds => some (.localOp,pc+1,overwrite r ds data)
  | .jump to => some (.localOp,to,r)
  | .branch p yes no => some (.localOp,if r p ≠ 0 then yes else no,r)
  | .sync ds => some (.sync pc,pc+1,overwrite r ds data)
  -- The words come from the rows of other lanes, so they are opaque.
  | .gather a ds => some (.gather pc (r a),pc+1,overwrite r ds data)
  | .mem w sp t a ds => some (.access sp (r a) t w,pc+1,overwrite r ds data)
  -- The word read is opaque: other lanes and groups may have updated it.
  | .atomic op d a x y =>
    some (.atomic op (r a) (x.eval u.real r) (y.eval u.real r),pc+1,overwrite r [d] data)
  | .divide t d x y rem =>
    let result := if t == .u32 then
        put r d ((if rem then Bin.rem32 else Bin.div32).eval (x.eval u.real r) (y.eval u.real r))
      else overwrite r [d] data
    some (division t (x.eval u.real r) (y.eval u.real r),pc+1,result)

inductive Executes (m : PtxModule) (u : Input) (data : Oracle) :
    Nat → Nat → Regs → List Event → Prop where
  | ret {k pc r} (h : fetch m pc = .ret) : Executes m u data k pc r []
  | next {k pc r e dest s es}
      (h : advance u pc r (data k) (fetch m pc) = some (e,dest,s))
      (rest : Executes m u data (k+1) dest s es) :
      Executes m u data k pc r (e :: es)

/-- Little-endian 32-bit word of a byte-addressed memory. -/
def loadWord (mem : Nat → UInt8) (p : Nat) : Nat :=
  (mem p).toNat + 2^8 * (mem (p+1)).toNat + 2^16 * (mem (p+2)).toNat + 2^24 * (mem (p+3)).toNat

def storeWord (mem : Nat → UInt8) (p v : Nat) : Nat → UInt8 := fun q =>
  if p ≤ q ∧ q < p + 4 then UInt8.ofNat (v / 2^(8*(q-p))) else mem q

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
  | .atomic op p x y =>
    {s with globalMem := storeWord s.globalMem p (op.eval (loadWord s.globalMem p) x y)}
  | _ => s

theorem loadWord_lt (mem : Nat → UInt8) (p : Nat) : loadWord mem p < 2^32 := by
  have := (mem p).toNat_lt
  have := (mem (p+1)).toNat_lt
  have := (mem (p+2)).toNat_lt
  have := (mem (p+3)).toNat_lt
  unfold loadWord
  omega

theorem load_store (mem : Nat → UInt8) (p v : Nat) :
    loadWord (storeWord mem p v) p = v % 2^32 := by
  simp [loadWord,storeWord,show ∀ k, p + k - p = k by omega]
  omega

theorem Atom.eval_lt (op : Atom) {old : Nat} (x y : Nat) (h : old < 2^32) :
    op.eval old x y < 2^32 := by
  cases op <;> simp only [Atom.eval,Nat.min_def,Nat.max_def] <;> (try split) <;> omega

/-- An atomic replaces exactly its own word, by one indivisible step. -/
theorem commit_atomic_word {n} (s : PtxMachine n) (op : Atom) (p x y : Nat) (data : Nat → UInt8) :
    loadWord (s.commit (.atomic op p x y) data).globalMem p =
      op.eval (loadWord s.globalMem p) x y :=
  (load_store ..).trans (Nat.mod_eq_of_lt (op.eval_lt x y (loadWord_lt ..)))

theorem commit_atomic_frame {n} (s : PtxMachine n) (op : Atom) (p x y : Nat) (data : Nat → UInt8) :
    (s.commit (.atomic op p x y) data).sharedMem = s.sharedMem ∧
      ∀ q, q < p ∨ p + 4 ≤ q →
        (s.commit (.atomic op p x y) data).globalMem q = s.globalMem q := by
  refine ⟨rfl,fun q hq => ?_⟩
  change storeWord _ _ _ q = _
  rw [storeWord,ite_eq_right_of_eq_false]
  simp only [eq_iff_iff,iff_false]
  omega

/-- Arbitrary interleavings between rendezvous. No lane can cross a barrier
    alone, including when another lane has already returned. -/
inductive Step {n : Nat} (s : PtxMachine n) : PtxMachine n → Prop where
  | localStep (i : Fin n) (e : Event) (tail : List Event) (data : Nat → UInt8)
      (head : s.remaining i = e :: tail) (localOnly : e.syncPC = none) :
      Step s {s.commit e data with remaining := fun j => if j = i then tail else s.remaining j}
  | rendezvous (pc : Nat) (heads : Fin n → Event) (tails : Fin n → List Event)
      (all : ∀ i, s.remaining i = heads i :: tails i) (same : ∀ i, (heads i).syncPC = some pc) :
      Step s {s with remaining := tails}

end MallowCert.Ptx
