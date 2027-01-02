import MallowCert.Core.CfgTv
import MallowCert.Arm64Object
import MallowCert.Arm64.ColdSound

namespace MallowCert.Arm64
open Core.CfgTv
namespace Cfg

deriving instance DecidableEq for Ext

/-- Scalar algebra for ARM64 register words. Immediate arithmetic has its
    own node because the ISA clips after the operation. -/
inductive Op where
  | carryIn (sub : Bool)
  | carry (op : Carry) (cond : Option Arm64Cond)
  | alu (op : Alu) (w : Arm64Width)
  | bitop (op : BitOp) (w : Arm64Width)
  | lanes (op : Vec8)
  | addShift (k : Nat)
  | imm (sub : Bool) (w : Arm64Width)
  | ext (op : Ext)
  | narrow
  | bit (xor : Bool)
  | inv (w : Arm64Width)
  | cmp (c : Arm64Cond)
  | flagsOf (c : Arm64Cond)
  | fpTest (c : Arm64Cond)
  | fpFlagsOf (c : Arm64Cond)
  | fpCondition
  | fpAddress
  | minmax (c : Arm64Cond)
  | toBool
  | minus (w : Arm64Width)
  | tst (c : Arm64Cond)
  | choose
  | combine (sub : Bool) (w : Arm64Width)
  | andThen | orElse | neg
  deriving DecidableEq, Repr

abbrev E := Term Op
abbrev H := Home R

/-- The source ABI supplies the stack widths and offsets, independently of
    the proposed homes. A6P1 lists each target's stack arguments in reverse. -/
structure Cert extends BlockHomeCert R where
  incoming : List (Nat × Nat) := []
  targets : List ProcGrant := []

def outgoing (targets : List ProcGrant) (name : String) : List (Nat × Nat) :=
  ((targets.find? (·.name == name)).map (·.args.reverse)).getD []

/-- Encode byte ranges in the shared frame-slot namespace. Unlike a spill
    word, two adjacent Darwin parameters can share the same aligned word. -/
def slotId (off size : Nat) := wordBytes * off + (wordBytes - size)
def slotOff (j : Nat) := j / wordBytes
def slotSize (j : Nat) := wordBytes - j % wordBytes

def stackValue (s : State) (j : Nat) :=
  (s.load (s.sp.toNat + slotOff j) (slotSize j)).truncate 64

def disjoint (off size j : Nat) : Bool :=
  off + size ≤ slotOff j || slotOff j + slotSize j ≤ off

def passed (stack : List (Nat × Nat)) (n : Nat) : List H :=
  ((regs.take (min 8 n)).map Home.reg) ++ stack.map fun (off,size) => .frameSlot (slotId off size)

def callApart (cert : Cert) (stack : List (Nat × Nat)) : Bool :=
  stack.all fun (off,size) => cert.homes.all fun
    | some (.frameSlot j) => disjoint off size j
    | _ => true

abbrev Proc := CfgIrProc Op

/-- A comparison reply carries all four architectural bits, including
    unordered. Consumers must still test the exact condition code. -/
def packFlags (f : NZCV) : X :=
  (if f.n then 8 else 0) + (if f.z then 4 else 0) +
  (if f.c then 2 else 0) + (if f.v then 1 else 0)

def unpackFlags (x : X) : NZCV := ⟨x[3], x[2], x[1], x[0]⟩

theorem unpack_pack (f : NZCV) : unpackFlags (packFlags f) = f := by
  obtain ⟨n,z,c,v⟩ := f
  cases n <;> cases z <;> cases c <;> cases v <;> rfl

def eval : Op → X → X → X → X
  | .carryIn sub, x,_,_ => if (if sub then x == 0 else x != 0) then 1 else 0
  | .carry op cond, x,y,z =>
    let p := carryResult op x y (z != 0)
    match cond with
    | none => p.1
    | some c => if p.2.holds c then 1 else 0
  | .alu op w, x,y,_ => aluResult w x y op
  | .bitop op w, x,_,_ => bitResult op w x
  | .lanes op, x,_,_ => (vec8Result op (x.zeroExtend 128)).truncate 64
  | .addShift k, x,y,_ => x + (y <<< k)
  | .imm sub w, x,y,_ => clip w (if sub then x-y else x+y)
  | .ext e, x,_,_ => extend x e
  | .narrow, x,_,_ => clip .w32 x
  | .bit xor, x,_,_ => clip .w32 (if xor then x ^^^ 1 else x &&& 1)
  | .inv w, x,_,_ => clip w (~~~x)
  | .toBool, x,_,_ => if x != 0 then 1 else 0
  | .minus w, x,_,_ => aluResult w 0 x .sub
  | .flagsOf c, x,y,_ | .cmp c, x,y,_ => if (flags .w64 false x y).holds c then 1 else 0
  | .fpFlagsOf c, x,_,_ | .fpTest c, x,_,_ => if (unpackFlags x).holds c then 1 else 0
  | .fpCondition, x,_,_ => if x != 0 then 1 else 0
  | .fpAddress, x,_,_ => x
  | .minmax c, x,y,_ => if (flags .w64 false x y).holds c then x else y
  | .tst c, x,_,_ => if (flags .w32 true x 255).holds c then 1 else 0
  | .choose, x,y,z => if x != 0 then y else z
  | .combine sub w, x,y,z => clip w (if sub then z-x*y else z+x*y)
  | .andThen, x,y,_ => if x != 0 && y != 0 then 1 else 0
  | .orElse, x,y,_ => if x != 0 || y != 0 then 1 else 0
  | .neg, x,_,_ => if x == 0 then 1 else 0

def zero : E := .lit 0

/-- Retain computed register expressions even when all operands happen to be
    literals. Only literal conversions can be rematerialized at a later use.
    In particular a shifted constant is still compared in register order. -/
def foldable : Op → Bool
  | .ext _ | .narrow | .bit false | .inv _ | .tst _ | .toBool | .minus _ => true
  | _ => false

/-- UXTB, UXTH and AND #1 clear bit 31 and the entire high word. -/
theorem sxtw_small {x : X} (small : x.toNat < 2^31) : extend x .sxtw = x := by
  have lo : (x.truncate 32).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
  have msb : (x.truncate 32).msb = false := by
    rw [BitVec.msb_eq_decide,lo]
    simp [show ¬2^(32-1) ≤ x.toNat by omega]
  change (x.truncate 32).signExtend 64 = x
  rw [BitVec.signExtend_eq_setWidth_of_msb_false msb]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,lo,Nat.mod_eq_of_lt x.isLt]

def smallMask : E → Bool
  | .app (.ext .uxtb) .. | .app (.ext .uxth) .. | .app (.bit false) .. => true
  | _ => false

theorem smallMask_ok {x : E} (v r : Values) (h : smallMask x) :
    (x.eval eval v r).toNat < 2^31 := by
  unfold smallMask at h
  split at h <;> try contradiction
  all_goals simp only [Term.eval,eval,extend,clip,beq_self_eq_true,↓reduceIte,BitVec.toNat_and]
  all_goals first
    | exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    | exact Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))

def mk (o : Op) (x y z : E) : E :=
  -- CBZ compares against zero on the right, including when both source
  -- operands are literals and the left one is zero.
  if o == .cmp .eq && x == zero then .app o y x z else
  if o == .ext .sxtw && smallMask x then x else
  match x,y,z with
  | .lit a,.lit b,.lit c => if foldable o then .lit (eval o a b c) else .app o x y z
  | _,_,_ => .app o x y z

@[simp] theorem mk_eval (v r : Values) (o x y z) :
    (mk o x y z).eval eval v r = eval o (x.eval eval v r) (y.eval eval v r) (z.eval eval v r) := by
  unfold mk
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := by simpa only [Bool.and_eq_true,beq_iff_eq] using h
    simp [Term.eval,zero,eval,flags,clip,NZCV.holds]
  split
  · rename_i h
    obtain ⟨rfl,sm⟩ := by simpa only [Bool.and_eq_true,beq_iff_eq] using h
    exact (sxtw_small (smallMask_ok v r sm)).symm
  split <;> try split
  all_goals rfl

def un (o : Op) (x : E) := mk o x zero zero
def bin (o : Op) (x y : E) := mk o x y zero

/-- CSEL can read raw stack booleans after CMP and normalize just the
    selected byte, avoiding a flag clobber between the two instructions. -/
def boolByte (x : E) : E :=
  match x with
  | .app (.tst _) .. | .app (.cmp _) .. => x
  | _ => un (.tst .ne) x

theorem boolByte_eval (v r : Values) (x : E) :
    (boolByte x).eval eval v r = eval (.tst .ne) (x.eval eval v r) 0 0 := by
  unfold boolByte
  split
  · simp only [Term.eval,eval]; split <;> rfl
  · simp only [Term.eval,eval]; split <;> rfl
  · simp [un,zero,Term.eval]

def testByte (c : Arm64Cond) (x : E) : E :=
  match c,x with
  | .ne,.app .choose b y n => mk .choose b (boolByte y) (boolByte n)
  | _,_ => un (.tst c) x

theorem testByte_eval (v r : Values) (c x) :
    (testByte c x).eval eval v r = eval (.tst c) (x.eval eval v r) 0 0 := by
  unfold testByte
  split
  · simp only [mk_eval,boolByte_eval,Term.eval,eval]; split <;> rfl
  · simp [un,zero,Term.eval]

/-- Complementary condition codes share one test node with swapped exits. -/
def positive : Arm64Cond → Arm64Cond × Bool
  | .ne => (.eq,false) | .hs => (.lo,false) | .ls => (.hi,false)
  | .ge => (.lt,false) | .le => (.gt,false) | .pl => (.mi,false)
  | .vc => (.vs,false) | c => (c,true)

theorem positive_ok (c : Arm64Cond) (f : NZCV) :
    f.holds c = (f.holds (positive c).1 == (positive c).2) := by
  cases c <;> simp [positive,NZCV.holds] <;> cases f <;> simp_all <;> grind

def branchPlan (x : E) (y n : Plan Op) : Plan Op :=
  match x with
  | .app .andThen a b _ => branchPlan a (branchPlan b y n) n
  | .app .orElse a b _ => branchPlan a y (branchPlan b y n)
  | .app .neg a _ _ => branchPlan a n y
  | .app (.flagsOf c) a b _ =>
    let p := positive c
    let t := bin (.cmp p.1) a b
    if p.2 then .test t y n else .test t n y
  | .app (.fpFlagsOf c) a _ _ =>
    let p := positive c
    let t := un (.fpTest p.1) a
    if p.2 then .test t y n else .test t n y
  | _ => .test (bin (.cmp .eq) x zero) n y

def switchPlan (x : E) (d : Plan Op) (cs : List (PlanTarget Op)) : Plan Op :=
  .test (bin (.cmp .lo) x (.lit (BitVec.ofNat 64 cs.length))) (.switch x d cs) d

def mirror : Arm64Cond → Arm64Cond
  | .lt => .gt | .gt => .lt | .ge => .le | .le => .ge
  | .lo => .hi | .hi => .lo | .hs => .ls | .ls => .hs
  | c => c

/-- IR word operations expressed in the target algebra, independently of
    which instruction or register the compiler chose. -/
def materialize : E → E
  | .app .andThen a b _ => bin (.alu .and .w64)
      (bin (.cmp .ne) (materialize a) zero) (bin (.cmp .ne) (materialize b) zero)
  | .app .orElse a b _ => bin (.alu .orr .w64)
      (bin (.cmp .ne) (materialize a) zero) (bin (.cmp .ne) (materialize b) zero)
  | .app .neg a _ _ => bin (.cmp .eq) (materialize a) zero
  | x => x

def condition : E → E
  | .app (.flagsOf c) a b _ => bin (.cmp c) a b
  | .app (.fpFlagsOf c) a _ _ => un (.fpTest c) a
  | x => bin (.cmp .ne) (materialize x) zero

def source (o : Op) (x y z : E) : E := Id.run do
  match o with
  -- CMP XZR,input for SBCS, CMP input,#1 for ADCS. Do not swap
  -- a literal zero to the right as for an ordinary IR comparison.
  | .carryIn sub => return if sub then bin (.cmp .hs) zero x else bin (.cmp .hs) x (.lit 1)
  | .alu op w =>
    -- ORR with the zero register as first operand decodes as MOV.
    if op == .orr && x == zero then return if w == .w32 then un .narrow y else y
    let (a,b) := if (op == .add || op == .and || op == .eor) && (x matches .lit _) &&
        !(y matches .lit _) then (y,x) else (x,y)
    if let .lit k := b then
      let word := clip w k
      let delta := (signed w word).toInt
      if (op == .add || op == .sub) && delta.natAbs ≤ 4095 then
        return bin (.imm ((op == .sub) != (delta < 0)) w) a (.lit (BitVec.ofNat 64 delta.natAbs))
      if op == .and then
        if word == 1 then return un (.bit false) a
        if word == 255 then return un (.ext .uxtb) a
        if word == 65535 then return un (.ext .uxth) a
        if word == 0xffffffff then return un .narrow a
      if op == .eor && word == 1 && w == .w32 then return un (.bit true) a
      if op == .lsl || op == .lsr || op == .asr then
        let shift := word.toNat % w.bits
        -- LSL #0 and LSR #0 have the very same UBFM encoding.
        let f := if op == .lsl && shift == 0 then Op.alu .lsr w else o
        return bin f a (.lit (BitVec.ofNat 64 shift))
    return bin o x y
  | .minmax c => return mk .choose (bin (.cmp c) x y) x y
  | .flagsOf c | .cmp c =>
    -- CMP takes a twelve-bit immediate on the right. A literal may also
    -- have a register home, e.g. if it was used as a store operand.
    let small := fun (t : E) => match t with
      | .lit k => decide (k.toNat ≤ 4095)
      | _ => false
    if small x && !small y then
      let cmp := if o matches .flagsOf _ then Op.flagsOf else Op.cmp
      return bin (cmp (mirror c)) y x
    return bin o x y
  | .minus w =>
    if x matches .lit _ then return un o x
    return bin (.alu .sub w) zero x
  | .toBool =>
    if x matches .lit _ then return un o x
    return bin (.cmp .ne) x zero
  | .choose => return mk .choose (condition x) y z
  | .fpCondition => return condition x
  | _ => return mk o x y z

/-- Compute the source address before checking the actual memory operation.
    Small literal indices combine with the field displacement. A residual
    unaligned or out-of-range displacement needs an explicit addition. -/
def decompose (base idx : E) (size stride off : Nat) : E × E × Nat × Nat :=
  match idx with
  | .lit k =>
    if k.toNat * stride < 0x1000000 then displaced base size (k.toNat * stride + off)
    else moving base idx size stride off
  | _ => moving base idx size stride off
where
  displaced (a : E) (size disp : Nat) : E × E × Nat × Nat :=
    if disp % size == 0 && disp / size ≤ 4095 then (a,zero,1,disp)
    else
      let op := if disp ≤ 4095 then Op.imm false .w64 else Op.alu .add .w64
      (bin op a (.lit (BitVec.ofNat 64 disp)),zero,1,0)
  indexedBase (a i : E) (step : Nat) : E :=
    if step == 1 then bin (.alu .add .w64) a i
    else if step == 2^step.log2 then bin (.addShift step.log2) a i
    else mk (.combine false .w64) i (.lit (BitVec.ofNat 64 step)) a
  moving (a i : E) (size stride off : Nat) : E × E × Nat × Nat :=
    if off == 0 && (stride == 1 || stride == size) then (a,i,stride,0)
    else displaced (indexedBase a i stride) size off

/-- These address decompositions preserve the effective 64-bit address
    for all valuations, independently of the allocation and machine code. -/
theorem decompose_ok (v r : Values) (a i : E) (size stride off : Nat) :
    let (b,j,m,k) := decompose a i size stride off
    b.eval eval v r + j.eval eval v r * BitVec.ofNat 64 m + BitVec.ofNat 64 k =
      a.eval eval v r + i.eval eval v r * BitVec.ofNat 64 stride + BitVec.ofNat 64 off := by
  let addr := fun (p : E × E × Nat × Nat) =>
    p.1.eval eval v r + p.2.1.eval eval v r * BitVec.ofNat 64 p.2.2.1 + BitVec.ofNat 64 p.2.2.2
  have disp (b : E) (k : Nat) : addr (decompose.displaced b size k) =
      b.eval eval v r + BitVec.ofNat 64 k := by
    unfold decompose.displaced
    split
    · simp [addr,zero,Term.eval]
    split <;> simp [addr,bin,mk_eval,zero,Term.eval,eval,aluResult,clip]
  have mov : addr (decompose.moving a i size stride off) =
      a.eval eval v r + i.eval eval v r * BitVec.ofNat 64 stride + BitVec.ofNat 64 off := by
    unfold decompose.moving
    split
    · rename_i h
      rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1]
    rw [disp]
    unfold decompose.indexedBase
    split
    · rename_i h
      simp [bin,eval,aluResult,clip,beq_iff_eq.mp h]
    split
    · rename_i h
      have pow : BitVec.twoPow 64 stride.log2 = BitVec.ofNat 64 stride := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_twoPow,BitVec.toNat_ofNat,← beq_iff_eq.mp h]
      simp [bin,eval,BitVec.shiftLeft_eq_mul_twoPow,pow]
    · simp [mk_eval,Term.eval,eval,clip]
  change addr (decompose a i size stride off) = _
  unfold decompose
  split
  · split
    · rw [disp,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_assoc]
      simp [Term.eval]
    · exact mov
  · exact mov

/-- Distinguish FP accesses from same-width integer ones. In particular
    an opaque store cannot discharge an integer store of literal zero. -/
def sourceAddress (a i : E) (size stride off : Nat) : E × E × Nat × Nat :=
  match a with
  | .app .fpAddress base _ _ =>
    let (b,j,m,k) := decompose base i size stride off
    (un .fpAddress b,j,m,k)
  | _ => decompose a i size stride off

theorem sourceAddress_ok (v r : Values) (a i : E) (size stride off : Nat) :
    let (b,j,m,k) := sourceAddress a i size stride off
    b.eval eval v r + j.eval eval v r * BitVec.ofNat 64 m + BitVec.ofNat 64 k =
      a.eval eval v r + i.eval eval v r * BitVec.ofNat 64 stride + BitVec.ofNat 64 off := by
  let addr := fun (p : E × E × Nat × Nat) =>
    p.1.eval eval v r + p.2.1.eval eval v r * BitVec.ofNat 64 p.2.2.1 + BitVec.ofNat 64 p.2.2.2
  change addr (sourceAddress a i size stride off) = _
  unfold sourceAddress
  split
  · simp only [addr,un,mk_eval,Term.eval,eval]
    exact decompose_ok v r _ i size stride off
  · exact decompose_ok v r _ i size stride off

structure Sym where
  reg : R → Option E := fun _ => none
  slot : Nat → Option E := fun _ => none
  cc : Option (Arm64Cond → E) := none
  -- Low word of the caller-clobbered scratch vector used for scalar popcnt.
  vec : Option E := none
  tbl : R → Option (Nat × Option E) := fun _ => none
  bound : Option (E × Nat) := none

def Sym.get (a : Sym) (n : R) : Option E :=
  if n == .xzr then some zero else if n == .sp then none else a.reg n

def Sym.read (a : Sym) : H → Option E
  | .reg n => a.get n
  | .frameSlot i => a.slot i
  | .imm x => some (.lit x)

def Sym.put (a : Sym) (d : R) (x : Option E) : Sym :=
  {a with reg := fun n => if n == d then x else a.reg n,
          tbl := fun n => if n == d then none else a.tbl n}

def Sym.putTbl (a : Sym) (d : R) (t : Nat × Option E) : Sym :=
  {a with reg := fun n => if n == d then none else a.reg n,
          tbl := fun n => if n == d then some t else a.tbl n}

def Sym.reset (a : Sym) : Sym := {a with slot := fun _ => none, vec := none}

/-- Rebase every surviving interval when the prologue lowers SP. The newly
    allocated bytes contain no known values (including STP save pairs). -/
def Sym.push (a : Sym) (size : Nat) : Sym :=
  {a with slot := fun j => if size ≤ slotOff j then a.slot (j - wordBytes * size) else none}

def Sym.store (a : Sym) (off size : Nat) (val : Option E) : Sym :=
  {a with slot := fun j =>
    if j == slotId off size then val else if disjoint off size j then a.slot j else none}

/-- Low bits actually written by a scalar STR. The source call applies the
    identical conversion to packed arguments before constructing its event. -/
def lowOp : Nat → Option Op
  | 1 => some (.ext .uxtb)
  | 2 => some (.ext .uxth)
  | 4 => some .narrow
  | _ => none

def low (size : Nat) (x : E) := ((lowOp size).map (un · x)).getD x

def loaded (op : Access) (x : E) : E :=
  match op with
  | .ldrsb => un (.ext .sxtb) x
  | .ldrsh => un (.ext .sxth) x
  | .ldrsw => un (.ext .sxtw) x
  | _ => x

/-- A cut may establish both a location and a literal for the same ID.
    Placed requires both, so a later use can read either representation. -/
def imported (hs : Bindings R) (id : Nat) : E :=
  match hs.lookup id with
  | some (.imm k) => .lit k
  | _ => .input id

def seed (hs : Bindings R) : Sym :=
  let lookup := fun (loc : H) => (hs.find? (·.2 == loc)).map (fun p => imported hs p.1)
  {reg := fun n => lookup (.reg n), slot := fun i => lookup (.frameSlot i)}

def value (s : State) : H → X
  | .reg n => s.read n
  | .frameSlot i => stackValue s i
  | .imm x => x

structure Agrees (base : Nat) (v r : Values) (a : Sym) (s : State) : Prop where
  get : ∀ {n x}, a.get n = some x → s.read n = x.eval eval v r
  slot : ∀ {i x}, a.slot i = some x → stackValue s i = x.eval eval v r
  flags : ∀ {f}, a.cc = some f → ∀ c, (f c).eval eval v r = if s.nzcv.holds c then 1 else 0
  vec : ∀ {x}, a.vec = some x → (s.v .v16).truncate 64 = x.eval eval v r
  tbl : ∀ {n basePc idx}, n ≠ .sp → n ≠ .xzr → a.tbl n = some (basePc, idx) →
    match idx with
    | none => (s.read n).toNat = base + 4 * basePc
    | some x => s.read n = BitVec.ofNat 64 (base + 4 * basePc) + (x.eval eval v r <<< 2) ∧
                base + 4 * basePc < 2^64
  bound : ∀ {x lim}, a.bound = some (x, lim) → (x.eval eval v r).toNat < lim

def jump (pc : Nat) (k : Int) : Option Nat :=
  if 0 ≤ (pc : Int)+k then some ((pc : Int)+k).toNat else none

abbrev Out := Transfer Op Sym

def write (a : Sym) (pc : Nat) (d : R) (x : E) : Option Out :=
  if d == .sp then none else some (.next (pc+1) (a.put d (some x)))

def withFlags (a : Sym) (pc : Nat) (f : Arm64Cond → E) : Out :=
  .next (pc+1) {a with cc := some f}

def fork (a : Sym) (pc : Nat) (c : Arm64Cond) (k : Int) (f : Arm64Cond → E) : Option Out := do
  let j ← jump pc k
  let p := positive c
  let cond := f p.1
  let yesPc := if p.2 then j else pc+1
  let noPc := if p.2 then pc+1 else j
  match cond with
  | .app (.cmp .lo) x (.lit lim) _ =>
    if lim.toNat ≤ 4096 then
      return .testSplit cond yesPc noPc {a with bound := some (x, lim.toNat)} a
    else return .test cond yesPc noPc a
  | _ => return .test cond yesPc noPc a

/-- Only spill and retained incoming argument homes survive calls. -/
def spill (cert : Cert) (j : Nat) : Bool :=
  cert.homes.contains (some (.frameSlot j))

def afterCall (cert : Cert) (a : Sym) (k : Nat) (name : String) : Sym :=
  {reg := fun d => if d == .x0 then some (.reply k) else if d ∈ abiX (coldTarget cert.targets name) then a.reg d else none,
   slot := fun j => if spill cert j then a.slot j else none}

def memArgs (a : Sym) (off : Offset) (bytes : Nat) : Option (E × Nat × Nat) := do
  match off with
  | .scaled k => return (zero,1,k.toNat*bytes)
  | .index n scale => return (← a.get n,if scale then bytes else 1,0)
  | _ => failure

/-- Only private spills survive an ordinary external store. An actual
    SP-relative write still replaces the slot, including a corrupt write. -/
def afterStore (cert : Cert) (a : Sym) : Sym :=
  {a with slot := fun j => if spill cert j then a.slot j else none}

def memStep (cert : Cert) (a : Sym) (pc k : Nat) (op : Access) (d n : R) (off : Offset) : Option Out := do
  guard (d ≠ .sp)
  if n == .sp then
    let .scaled i := off | failure
    let size := op.shape.1
    let pos := i.toNat * size
    if op.shape.2.1 then
      return .next (pc+1) (a.store pos size ((a.get d).map (low size)))
    return .next (pc+1) (a.put d ((a.slot (slotId pos size)).map (loaded op)))
  else
    let base ← a.get n
    let (idx,scale,disp) ← memArgs a off op.shape.1
    if op.shape.2.1 then
      return .effect (.store op.shape.1 scale disp) [base,idx,← a.get d] (pc+1) (afterStore cert a)
    else
      return .effect (.load op.shape.1 op.shape.2.2 scale disp) [base,idx] (pc+1)
        (a.put d (some (.reply k)))

/-- S/D/Q spills invalidate every overlapping scalar interval. For
    external stores zero stands for the opaque payload only. -/
def bankStep (cert : Cert) (a : Sym) (pc size : Nat) (store : Bool) (n : R) (off : Offset)
    (mark : E → E) : Option Out := do
  let loaded := {a with vec := none}
  if n == .sp then
    let .scaled i := off | failure
    if store then
      return .next (pc+1) (a.store (i.toNat * size) size none)
    return .next (pc+1) loaded
  let base ← a.get n
  let (idx,scale,disp) ← memArgs a off size
  if store then
    return .effect (.store size scale disp) [mark base,idx,zero] (pc+1) (afterStore cert a)
  return .effect (.load size false scale disp) [mark base,idx] (pc+1) loaded

-- Source names cannot contain NUL. These effects never use the call ABI.
def toV (w : Arm64Width) := s!"\x00toV{w.bits}"
def fromV (w : Arm64Width) := s!"\x00fromV{w.bits}"

/-- A live FP literal must cross the GP/FP boundary exactly once. The
    payload is the raw encoding, including the sign bit of negative zero.
    Reject high bits that a W-register transfer would silently discard. -/
def fpLiteral (w : Arm64Width) (d : Nat) (k : X) : Option (List (IrOp Op)) := do
  guard (clip w k == k)
  return [.const d k, .call none (toV w) [d]]

-- Keep scalar operation and width in the trace without assigning a
-- value to the result. Register copies and private spills stay silent.
def unaryFP (w : Arm64Width) (op : FPUnary) := s!"\x00unary{w.bits}:{op.opcode}"
def binaryFP (w : Arm64Width) (op : ScalarFP) := s!"\x00binary{w.bits}:{op.opcode}"
def fmaFP (w : Arm64Width) := s!"\x00fma{w.bits}"
def convert (toFP : Bool) (w iw : Arm64Width) (u : Bool) :=
  s!"\x00convert{toFP}:{w.bits}:{iw.bits}:{u}"
def compareFP (w : Arm64Width) (reg : Bool) := s!"\x00fcmp{w.bits}:{reg}"
def selectFP (w : Arm64Width) := s!"\x00fcsel{w.bits}"

def carryInput (a : Sym) (op : Carry) : Option E := do
  if op.withInput then return (← a.cc) .hs
  return zero

def lift (cert : Cert) (a : Sym) (pc : Nat) (i : Arm64Insn) (req : Nat × Nat) : Option Out := do
  match i with
  | .carry op d n m =>
    let x ← a.get n
    let y ← a.get m
    let z ← carryInput a op
    let b := {a with cc := some fun c => mk (.carry op (some c)) x y z}
    write b pc d (mk (.carry op none) x y z)
  | .alu op w d n m => write a pc d (bin (.alu op w) (← a.get n) (← a.get m))
  | .bitop op w d n => write a pc d (un (.bitop op w) (← a.get n))
  | .neon .. | .extractV .. | .shiftV .. | .crypto2 .. | .crypto3 .. =>
    return .next (pc+1) {a with vec := none}
  | .ldrQ _ n off => bankStep cert a pc 16 false n off id
  | .strQ _ n off => bankStep cert a pc 16 true n off id
  | .memF w store _ n off => bankStep cert a pc (w.bits / bitsPerByte) store n off (un .fpAddress)
  | .fp w _ (.int u iw n) =>
    return .effect (.call (convert true w iw u)) [← a.get n] (pc+1) {a with vec := none}
  | .fcvtz w iw u d _ =>
    guard (d ≠ .sp ∧ d ≠ .xzr)
    return .effect (.call (convert false w iw u)) [] (pc+1) (a.put d (some (.reply req.1)))
  | .fcmp w _ m =>
    return .effect (.call (compareFP w m.isSome)) [] (pc+1)
      {a with cc := some (fun c => un (.fpTest c) (.reply req.1))}
  | .fp w _ (.select _ _ c) =>
    return .effect (.call (selectFP w)) [(← a.cc) c] (pc+1) {a with vec := none}
  | .fp w d (.bits n) =>
    let x ← a.get n
    let val := if w == .w32 then un .narrow x else x
    return .effect (.call (toV w)) [x] (pc+1) {a with vec := if d == .v16 then some val else none}
  | .fp _ _ (.unary .mov _) => return .next (pc+1) {a with vec := none}
  | .fp w _ (.unary op _) =>
    return .effect (.call (unaryFP w op)) [] (pc+1) {a with vec := none}
  | .fp w _ (.binary op ..) =>
    return .effect (.call (binaryFP w op)) [] (pc+1) {a with vec := none}
  | .fp w _ (.fma ..) =>
    return .effect (.call (fmaFP w)) [] (pc+1) {a with vec := none}
  | .vec8 op d n =>
    let val := if d == .v16 && n == .v16 then a.vec.map (un (.lanes op)) else none
    return .next (pc+1) {a with vec := val}
  | .fromF w d n =>
    -- Retain the exact scalar popcnt computation through its scratch V16.
    if n == .v16 && w == .w32 then
      if let some x := a.vec then return ← write a pc d (un .narrow x)
    guard (d ≠ .sp ∧ d ≠ .xzr)
    return .effect (.call (fromV w)) [] (pc+1) (a.put d (some (.reply req.1)))
  | .addShift .w64 d n m k =>
    if k == 2 then
      if let some (basePc, none) := a.tbl n then
        guard (n ≠ .sp ∧ n ≠ .xzr ∧ d ≠ .sp ∧ d ≠ .xzr)
        let x ← a.get m
        return .next (pc + 1) (a.putTbl d (basePc, some x))
    write a pc d (bin (.addShift k.toNat) (← a.get n) (← a.get m))
  | .adr d delta =>
    guard (d ≠ .sp ∧ d ≠ .xzr ∧ delta.toInt % 4 == 0 && 0 ≤ (pc : Int) + delta.toInt / 4)
    return .next (pc + 1) (a.putTbl d (((pc : Int) + delta.toInt / 4).toNat, none))
  | .br n =>
    guard (n ≠ .sp ∧ n ≠ .xzr)
    let some (basePc, some x) := a.tbl n | failure
    let some (bx, lim) := a.bound | failure
    guard (bx == x && 0 < lim && lim ≤ 4096 && basePc + lim ≤ cert.stop)
    return .switch x none (List.range' basePc lim) a
  | .adrp d name =>
    guard (d ≠ .sp)
    return .effect (.reloc name false) [] (pc+1) (a.put d (some (.reply req.1)))
  | .addLo12 d n name =>
    guard (d ≠ .sp)
    let x ← a.get n
    return .effect (.reloc name true) [] (pc+1)
      (a.put d (some (bin (.alu .add .w64) x (.reply req.1))))
  | .shiftImm op w d n k => write a pc d (bin (.alu op w) (← a.get n) (.lit (k.zeroExtend 64)))
  | .mvn w d n => write a pc d (un (.inv w) (← a.get n))
  | .bitOne xor d n => write a pc d (un (.bit xor) (← a.get n))
  | .extend e d n => write a pc d (un (.ext e) (← a.get n))
  | .madd sub w d n m b => write a pc d (mk (.combine sub w) (← a.get n) (← a.get m) (← a.get b))
  | .addImm sub w d n k =>
    if d == .sp && n == .sp then
      return .next (pc+1) (if sub && w == .w64 then a.push k.toNat else a.reset)
    -- MOV X29,SP is the ADD-immediate alias in the byte decoder.
    if n == .sp && d == .x29 then return .next (pc+1) (a.put d none)
    write a pc d (bin (.imm sub w) (← a.get n) (.lit (k.zeroExtend 64)))
  | .mov w d n =>
    if n == .sp && d == .x29 then return .next (pc+1) (a.put d none)
    let x ← a.get n
    write a pc d (if w == .w32 then un .narrow x else x)
  | .movz w d k hw => write a pc d (.lit (clip w (BitVec.ofNat 64 k.toNat <<< (hw.toNat*16))))
  | .movk w d k hw =>
    let .lit x ← a.get d | failure
    let j := hw.toNat*16
    write a pc d (.lit (clip w ((x &&& ~~~(65535#64 <<< j)) ||| (BitVec.ofNat 64 k.toNat <<< j))))
  | .cmpSigned sxtw n m =>
    let x ← a.get n
    let y ← a.get m
    let rhs := if sxtw then un (.ext .sxtw) y else bin (.alu .asr .w64) y (.lit 63)
    return withFlags a pc (fun c => bin (.cmp c) x rhs)
  | .cmp .w64 n m =>
    let x ← a.get n
    let y ← a.get m
    return withFlags a pc (fun c => bin (.cmp c) x y)
  | .cmpImm .w64 n k =>
    let x ← a.get n
    return withFlags a pc (fun c => bin (.cmp c) x (.lit (k.zeroExtend 64)))
  | .tstByte n =>
    let x ← a.get n
    return withFlags a pc (fun c => testByte c x)
  | .cset _ d c =>
    let f ← a.cc
    write a pc d (f c)
  | .csel .w64 d n m c =>
    let f ← a.cc
    write a pc d (mk .choose (f c) (← a.get n) (← a.get m))
  | .bCond c k => fork a pc c k.toInt (← a.cc)
  | .cbz .w64 n k | .cbnz .w64 n k =>
    let x ← a.get n
    let j ← jump pc k.toInt
    let z := if let .cbz .. := i then true else false
    return .test (bin (.cmp .eq) x zero) (if z then j else pc+1) (if z then pc+1 else j) a
  | .b k =>
    let dst ← jump pc k.toInt
    if req.1 == 1 then
      let name ← (cert.targets.find? (·.start == dst)).map (·.name)
      let hs := passed [] req.2
      guard (req.2 ≤ 8 && hs.length == req.2)
      return .tailCall name (← hs.mapM a.read)
    return .next dst a
  | .bl name =>
    let slots := outgoing cert.targets name
    let hs := passed slots req.2
    guard (hs.length == req.2 && callApart cert slots)
    return .effect (.call name) (← hs.mapM a.read) (pc+1) (afterCall cert a req.1 name)
  | .mem op d n off => memStep cert a pc req.1 op d n off
  | .stp .. => return .next (pc+1) (a.push 16)
  | .ldp d n =>
    guard (d ≠ .sp ∧ n ≠ .sp)
    return .next (pc+1) ((a.reset.put d none).put n none)
  | .brk k => guard (k = 1); return .trap
  | .ret => return .ret
  | _ => failure

/-- The ABI reserves the spill words for this activation. Express the
    store condition in bytes, not as an assumption about the resulting
    values. Even a one-byte overlap violates it. -/
def Apart (cert : Cert) (s : State) (p size : Nat) : Prop :=
  ∀ j, spill cert j = true →
    p + size ≤ s.sp.toNat + slotOff j ∨ s.sp.toNat + slotOff j + slotSize j ≤ p

/-- Every observed call argument misses every preserved home, down to
    the last byte of a packed argument. -/
theorem callApart_sound {cert : Cert} {slots : List (Nat × Nat)} {arg}
    (ok : callApart cert slots) (ha : arg ∈ slots) (s : State) :
    Apart cert s (s.sp.toNat + arg.1) arg.2 := by
  intro j hj
  have mem : some (Home.frameSlot j) ∈ cert.homes := by simpa [spill] using hj
  obtain ⟨i,hi,eq⟩ := Array.getElem_of_mem mem
  have sep := Array.all_eq_true.mp (List.all_eq_true.mp ok arg ha) i hi
  rw [eq] at sep
  change disjoint arg.1 arg.2 j = true at sep
  simp only [disjoint,Bool.or_eq_true,decide_eq_true_eq] at sep
  omega

/-- The safety checker's frame bound rules out a wrapping SUB SP. -/
theorem sub_bound {p : Arm64Policy} {im : Image} {entry s : State} {ν a n b}
    (he : Entry p im entry) (h : Holds im entry ν a s)
    (ok : adjust p a true n = some b) : n ≤ s.sp.toNat := by
  simp [adjust,guard,Option.bind_eq_some_iff] at ok
  have := he.space
  have := h.depth
  omega

/-- The safety checker's region span suffices when the private slots,
    including retained caller arguments, fit in the stack. -/
theorem apart_of_span {cert : Cert} {im : Image} {entry s : State} {ν a p size}
    (h : Holds im entry ν a s) (top : stackOK im entry)
    (slots : ∀ j, spill cert j = true → s.sp.toNat + slotOff j + slotSize j ≤ im.stackHi)
    (span : Span im a s p size true .region) : Apart cert s p size := by
  intro j hj
  have := slots j hj
  have := h.depth
  have := top.2.1
  have region := span.2.2.2
  unfold Place.spans at region
  omega

/-- Discharge the separation condition directly for a certified writable
    region in a well-formed image. -/
theorem apart_of_region {cert : Cert} {im : Image} {entry s : State} {ν a p size}
    {r : Region} (wf : MemWF im) (h : Holds im entry ν a s) (top : stackOK im entry)
    (slots : ∀ j, spill cert j = true → s.sp.toNat + slotOff j + slotSize j ≤ im.stackHi)
    (hr : r ∈ im.regions) (live : r.alive = true) (free : r.inFlight = false)
    (writable : r.writable = true ∧ r.fields = [])
    (lo : r.base.toNat ≤ p) (hi : p + size ≤ r.base.toNat + r.len) :
    Apart cert s p size :=
  apart_of_span h top slots (fixed_span wf h hr live free (fun _ => writable) lo hi)

/-- The same private-frame convention as BL, specialized to the address
    computed by the actual non-SP store. -/
def privateAccess (im : Image) (cert : Cert) (s : State) (op : Access) (n : R) (off : Offset) : Prop :=
  n ≠ .sp → op.shape.2.1 = true → ∀ p,
    address im s n off op.shape.1 true = some p → Apart cert s p op.shape.1

/-- Call summaries quantify over arbitrary clobbers. Only AAPCS64 nonvolatiles
    and the caller's private frame survive. BL itself must actually step. -/
def transitions (im : Image) (cert : Cert) (s : State) (i : Arm64Insn) (t : State) : Prop :=
  match i with
  | .mem op _ n off => step im s i = some t ∧ privateAccess im cert s op n off
  | .memF w true _ n off => step im s i = some t ∧
      (n ≠ .sp → ∀ p, address im s n off (w.bits / bitsPerByte) true = some p → Apart cert s p (w.bits / bitsPerByte))
  | .strQ _ n off => step im s i = some t ∧
      (n ≠ .sp → ∀ p, address im s n off 16 true = some p → Apart cert s p 16)
  | .addImm sub w d n k => step im s i = some t ∧
      (sub = true → w = .w64 → d = .sp → n = .sp → k.toNat ≤ s.sp.toNat)
  | .bl name => (∃ u, step im s i = some u) ∧ t.pc = s.pc+4 ∧ t.sp = s.sp ∧
      (∀ d ∈ abiX (coldTarget cert.targets name), t.read d = s.read d) ∧
      ∀ j, spill cert j = true → stackValue t j = stackValue s j
  | .br _ => step im s i = some t ∧ im.base + 4 * cert.stop < 2^64
  | _ => step im s i = some t

def silent : Arm64Insn → Prop
  | .bl _ | .brk _ | .ret | .adrp .. | .addLo12 .. => False
  | .mem _ _ n _ | .ldrQ _ n _ | .strQ _ n _ | .memF _ _ _ n _ => n = .sp
  | .fp _ _ (.unary .mov _) => True
  | .fp .. | .fcvtz .. | .fcmp .. => False
  | _ => True

def observe (im : Image) (cert : Cert) (s : State) (i : Arm64Insn) (event : Event) (args : List X) : Prop :=
  match i,event,args with
  | .fp w _ (.bits n), .call f, [x] => f = toV w ∧ s.read n = x
  | .fromF w .., .call f, [] => f = fromV w
  | .fp w _ (.unary op _), .call f, [] => f = unaryFP w op
  | .fp w _ (.binary op ..), .call f, [] => f = binaryFP w op
  | .fp w _ (.fma ..), .call f, [] => f = fmaFP w
  | .fp w _ (.int u iw n), .call f, [x] => f = convert true w iw u ∧ s.read n = x
  | .fcvtz w iw u .., .call f, [] => f = convert false w iw u
  | .fcmp w _ m, .call f, [] => f = compareFP w m.isSome
  | .fp w _ (.select _ _ c), .call f, [x] =>
    f = selectFP w ∧ x = (if s.nzcv.holds c then 1 else 0)
  | .memF w false _ n off, .load size false scale disp, [base,idx] =>
    size = w.bits / bitsPerByte ∧ n ≠ .sp ∧ address im s n off size false = some (base.toNat + idx.toNat*scale + disp)
  | .memF w true _ n off, .store size scale disp, [base,idx,placeholder] =>
    size = w.bits / bitsPerByte ∧ placeholder = 0 ∧ n ≠ .sp ∧
      address im s n off size true = some (base.toNat + idx.toNat*scale + disp)
  | .ldrQ _ n off, .load 16 false scale disp, [base,idx] =>
    n ≠ .sp ∧ address im s n off 16 false = some (base.toNat + idx.toNat*scale + disp)
  | .strQ _ n off, .store 16 scale disp, [base,idx,placeholder] =>
    placeholder = 0 ∧ n ≠ .sp ∧ address im s n off 16 true = some (base.toNat + idx.toNat*scale + disp)
  | .adrp _ sym, .reloc f false, [] | .addLo12 _ _ sym, .reloc f true, [] => sym = f
  | .bl name, .call f, xs => name = f ∧ callApart cert (outgoing cert.targets name) ∧
      xs = (passed (outgoing cert.targets name) xs.length).map (value s)
  | .b k, .tailCall f, xs =>
      ∃ pc dst, s.pc = im.base + 4 * pc ∧ jump pc k.toInt = some dst ∧
        (cert.targets.find? (·.start == dst)).map (·.name) = some f ∧
        xs.length ≤ 8 ∧ xs = (passed [] xs.length).map (value s)
  | .mem op _ n off, .load size sx scale disp, [base,idx] =>
    op.shape = (size,false,sx) ∧ n ≠ .sp ∧
      address im s n off size false = some (base.toNat + idx.toNat*scale + disp)
  | .mem op d n off, .store size scale disp, [base,idx,x] =>
    op.shape.1 = size ∧ op.shape.2.1 = true ∧ n ≠ .sp ∧ s.read d = x ∧
      address im s n off size true = some (base.toNat + idx.toNat*scale + disp)
  | _,_,_ => False

def response (im : Image) (s : State) (i : Arm64Insn) (t : State) : X :=
  match i with
  | .fcmp .. => packFlags t.nzcv
  | .fcvtz _ _ _ d _ | .fromF _ d _ => t.read d
  | .adrp _ sym => (im.resolve sym).getD 0 &&& 0xfffffffffffff000
  | .addLo12 _ _ sym => (im.resolve sym).getD 0 &&& 4095
  | .mem op _ n off =>
    let size := op.shape.1
    let val := s.load ((address im s n off size false).getD 0) size
    if op.shape.2.2 then (val.truncate (size*8)).signExtend 64 else val.truncate 64
  | _ => t.read .x0

def model (im : Image) (cert : Cert) : MachineModel Op R State Sym Arm64Insn where
  lang := ⟨eval,source,branchPlan,sourceAddress,switchPlan⟩
  abi := fun ids =>
    let hs := passed cert.incoming ids.length
    if hs.length == ids.length then some (ids.zip hs) else none
  result := .reg .x0
  seed := seed
  read := Sym.read
  lift := lift cert
  atPC := fun s pc => s.pc = im.base + 4 * pc
  step := transitions im cert
  value := value
  holds := Agrees im.base
  silent := silent
  returning := fun i => i matches .ret
  trapping := fun i => i matches .brk 1
  decTrapping := fun _ => inferInstance
  observe := observe im cert
  response := response im

variable {base : Nat} {v r : Values} {a : Sym} {s t : State} {im : Image} {pc : Nat} {cert : Cert}

theorem seed_ok {hs} (h : Placed (model im cert) v hs s) : Agrees im.base v r (seed hs) s := by
  have found (loc : H) {x : E}
      (hx : (hs.find? (·.2 == loc)).map (fun p => imported hs p.1) = some x) :
      value s loc = x.eval eval v r := by
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hx
    have eq := List.find?_some hp
    change (p.2 == loc) = true at eq
    rw [← beq_iff_eq.mp eq]
    refine (h p (List.mem_of_find?_eq_some hp)).trans ?_
    unfold imported
    split
    · rename_i k hk
      apply Eq.symm
      apply h (p.1,.imm k)
      obtain ⟨pre,rest,eq,_⟩ := List.lookup_eq_some_iff.mp hk
      rw [eq]; simp
    · rfl
  constructor
  · intro n x hx
    by_cases z : n = .xzr
    · simp [Sym.get,z] at hx; subst x; subst n; rfl
    by_cases sp : n = .sp
    · simp [Sym.get,sp] at hx
    apply found (.reg n)
    simpa [Sym.get,z,sp,seed] using hx
  · exact fun {j x} hx => found (.frameSlot j) hx
  · simp [seed]
  · simp [seed]
  · simp [seed]
  · simp [seed]

theorem Agrees.advance (h : Agrees base v r a s) (p : Nat) : Agrees base v r a {s with pc := p} :=
  ⟨h.get,h.slot,h.flags,h.vec,h.tbl,h.bound⟩

theorem Agrees.stack (h : Agrees base v r a s) {t : State}
    (regs : t.x = s.x) (cc : t.nzcv = s.nzcv) : Agrees base v r a.reset t := by
  constructor
  · intro n x hx
    by_cases sp : n = .sp
    · simp [Sym.get,sp] at hx
    rw [show t.read n = s.read n by simp [State.read,sp,regs]]
    exact h.get hx
  · simp [Sym.reset]
  · rw [cc]; exact h.flags
  · simp [Sym.reset]
  · intro n basePc idx hsp hzr htbl
    rw [show t.read n = s.read n by simp [State.read,hsp,regs]]
    exact h.tbl hsp hzr htbl
  · exact h.bound

theorem Agrees.put (h : Agrees base v r a s) {d : R} (hd : d ≠ .sp) {x : Option E} {val : X}
    (eq : ∀ e, x = some e → val = e.eval eval v r) : Agrees base v r (a.put d x) (s.put d val) := by
  constructor
  · intro n e he
    by_cases z : n = .xzr
    · simp [Sym.get,z] at he; subst e; simp [State.read,z,zero,Term.eval]
    by_cases sp : n = .sp
    · simp [Sym.get,sp] at he
    by_cases same : n = d
    · subst n
      simp [Sym.get,Sym.put,z,sp] at he
      simpa [State.read,State.put,hd,z] using eq e he
    have old := h.get (n := n) (x := e) (by simpa [Sym.put,Sym.get,z,sp,same] using he)
    simp [State.read,State.put,hd,z,sp] at old ⊢
    split <;> simp [same,old]
  · simp [State.put,hd]; split <;> exact h.slot
  · simp [State.put,hd]; split <;> exact h.flags
  · simp [State.put,hd]; split <;> exact h.vec
  · intro n basePc idx hsp hzr htbl
    by_cases same : n = d
    · subst n; simp [Sym.put] at htbl
    · have old := h.tbl hsp hzr (by simpa [Sym.put,same] using htbl)
      have rd : (s.put d val).read n = s.read n := by
        simp [State.read,State.put,hd,hsp,hzr]; split <;> simp [same]
      simpa [rd] using old
  · exact h.bound

theorem Agrees.putTbl (h : Agrees base v r a s) {d : R} (hd : d ≠ .sp) (hz : d ≠ .xzr)
    {tp : Nat × Option E} {val : X}
    (ht : match tp.2 with
      | none => val.toNat = base + 4 * tp.1
      | some x => val = BitVec.ofNat 64 (base + 4 * tp.1) + (x.eval eval v r <<< 2) ∧
                  base + 4 * tp.1 < 2^64) :
    Agrees base v r (a.putTbl d tp) (s.put d val) := by
  constructor
  · intro n e he
    by_cases z : n = .xzr
    · simp [Sym.get,z] at he; subst e; simp [State.read,z,zero,Term.eval]
    by_cases sp : n = .sp
    · simp [Sym.get,sp] at he
    by_cases same : n = d
    · subst n; simp [Sym.get,Sym.putTbl,z,sp] at he
    have old := h.get (n := n) (x := e) (by simpa [Sym.putTbl,Sym.get,z,sp,same] using he)
    simp [State.read,State.put,hd,hz,z,sp,same] at old ⊢
    exact old
  · simp [State.put,hd,hz]; exact h.slot
  · simp [State.put,hd,hz]; exact h.flags
  · simp [State.put,hd,hz]; exact h.vec
  · intro n basePc idx hsp hzr htbl
    by_cases same : n = d
    · subst n
      simp [Sym.putTbl] at htbl
      have hread : (s.put d val).read d = val := by simp [State.read,State.put,hd,hz]
      rw [hread]
      cases tp with
      | mk bp ix =>
        cases htbl
        exact ht
    · have old := h.tbl hsp hzr (by simpa [Sym.putTbl,same] using htbl)
      have rd : (s.put d val).read n = s.read n := by
        simp [State.read,State.put,hd,hz,hsp,hzr,same]
      simpa [rd] using old
  · exact h.bound

theorem Agrees.write (h : Agrees base v r a s) {d : R} (hd : d ≠ .sp) {x : E} {val : X}
    (eq : val = x.eval eval v r) : Agrees base v r (a.put d (some x)) (s.put d val) :=
  h.put hd (by intro _ hh; cases hh; exact eq)

theorem Agrees.setFlags (h : Agrees base v r a s) {f : Arm64Cond → E} {cc : NZCV}
    (eq : ∀ c, (f c).eval eval v r = if cc.holds c then 1 else 0) :
    Agrees base v r {a with cc := some f} {s with nzcv := cc} :=
  ⟨h.get,h.slot,(by intro _ hh; cases hh; exact eq),h.vec,h.tbl,h.bound⟩

theorem Agrees.setVec (h : Agrees base v r a s) {x : E} {q : Q}
    (eq : q.truncate 64 = x.eval eval v r) :
    Agrees base v r {a with vec := some x} (s.putV .v16 q) := by
  refine ⟨h.get,h.slot,h.flags,?_ ,h.tbl,h.bound⟩
  intro y hy
  cases hy
  simpa [State.putV] using eq

theorem lanes_low (op : Vec8) (q : Q) :
    vec8Result op ((q.truncate 64).zeroExtend 128) = vec8Result op q := by
  unfold vec8Result
  simp

theorem Agrees.read (h : Agrees base v r a s) {loc x} (ok : a.read loc = some x) :
    value s loc = x.eval eval v r := by
  cases loc
  · exact h.get ok
  · exact h.slot ok
  · cases ok; rfl

theorem Agrees.args (h : Agrees base v r a s) {ns xs} (ok : List.mapM a.read ns = some xs) :
    xs.map (Term.eval eval v r) = ns.map (value s) := by
  induction ns generalizing xs with
  | nil => simp at ok; simp [ok]
  | cons n ns ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,ys,hy,rfl⟩ := ok
    simp [ih hy,h.read hx]

theorem Agrees.after (h : Agrees im.base v r a s) {name k}
    (run : transitions im cert s (.bl name) t) (reply : t.read .x0 = r k) :
    Agrees im.base v r (afterCall cert a k name) t := by
  obtain ⟨_,_,_,keep,frame⟩ := run
  constructor
  · intro n x hx
    by_cases z : n = .xzr
    · simp [Sym.get,z] at hx; subst x; subst n; rfl
    by_cases d : n = .x0
    · simp [Sym.get,d,afterCall] at hx; subst x; exact d ▸ reply
    by_cases ns : n ∈ abiX (coldTarget cert.targets name)
    · rw [keep n ns]
      apply h.get
      simpa [Sym.get,afterCall,z,d,ns] using hx
    simp [Sym.get,afterCall,d,z,ns] at hx
  · intro i x hx
    simp only [afterCall] at hx
    split at hx
    · rename_i privateSlot
      rw [frame i privateSlot]
      exact h.slot hx
    · contradiction
  · simp [afterCall]
  · simp [afterCall]
  · simp [afterCall]
  · simp [afterCall]

def coldBank (s : State) : Core.ColdFrame.Bank :=
  fun j => (s.v (Cold.registers.getD j .v0)).truncate 64

/-- A BL to a checked private procedure preserves both the symbolic
    word homes and the extra scalar homes indexed by Cold.lanes. -/
theorem Agrees.afterCold (h : Agrees im.base v r a s) {name k}
    (run : transitions im cert s (.bl name) t) (reply : t.read .x0 = r k)
    {p : Arm64Policy} {q : ProcGrant} {cuts child last n}
    (linked : q ∈ cert.targets) (target : q.name = name) (privateProc : q.exported = false)
    (cold : q.cold = true) (wf : MemWF im) (image : Layout im)
    (checked : checkProc (p.forProc q) cuts im.code = true)
    (targets : ∀ x ∈ p.targets, checkProc (p.forProc x) cuts im.code = true)
    (bl : step im s (.bl name) = some child) (entry : Entry (p.forProc q) im child)
    (native : RunToRet im child n child last) (back : t = resume last) :
    Agrees im.base v r (afterCall cert a k name) t ∧
    coldTarget cert.targets name = true ∧
    ∀ d : Arm64VReg, 0 < d.code.toNat → (t.v d).truncate 64 = (s.v d).truncate 64 := by
  refine ⟨h.after run reply,List.any_eq_true.mpr ⟨q,linked,by simp [target,cold,privateProc]⟩,?_⟩
  have saved := Cold.concrete_d wf image entry checked cold targets native
  simp [Arm64.step,guard,Option.bind_eq_some_iff] at bl
  obtain ⟨_,_,_,rfl⟩ := bl
  subst t
  exact saved

theorem jump_ok {k j} (base : s.pc = im.base + 4*pc) (ok : jump pc k = some j)
    {take} (go : branch s take k = some t) :
    t.pc = im.base + 4*(if take then j else pc+1) ∧ ∀ {a v r}, Agrees im.base v r a s → Agrees im.base v r a t := by
  simp [jump] at ok
  simp [branch,guard,Option.bind_eq_some_iff] at go
  obtain ⟨_,rfl⟩ := go
  refine ⟨?_,fun h => h.advance _⟩
  cases take <;> simp <;> omega

theorem stackValue_eq (s : State) (off size : Nat) (hs : 0 < size ∧ size ≤ 8) :
    stackValue s (slotId off size) = (s.load (s.sp.toNat+off) size).truncate 64 := by
  rw [stackValue,show slotOff (slotId off size) = off by unfold slotOff slotId; omega,
    show slotSize (slotId off size) = size by unfold slotSize slotId; omega]

theorem stackValue_same {s t : State} {i j : Nat}
    (pos : t.sp.toNat + slotOff j = s.sp.toNat + slotOff i) (width : slotSize j = slotSize i)
    (same : ∀ k < slotSize i, t.bytes (s.sp.toNat+slotOff i+k) = s.bytes (s.sp.toNat+slotOff i+k)) :
    stackValue t j = stackValue s i := by
  unfold stackValue State.load
  rw [pos,width]
  have le : slotSize i ≤ 8 := Nat.sub_le _ _
  rw [load_mask le same,load_mask le (g := s.bytes) (fun _ _ => rfl)]

theorem Agrees.push (h : Agrees base v r a s) {t : State} {size : Nat}
    (regs : t.x = s.x) (cc : t.nzcv = s.nzcv) (vec : t.v = s.v)
    (pos : t.sp.toNat + size = s.sp.toNat)
    (keep : ∀ p, s.sp.toNat ≤ p → t.bytes p = s.bytes p) :
    Agrees base v r (a.push size) t := by
  refine ⟨(h.stack regs cc).get,?_,(h.stack regs cc).flags,?_,(h.stack regs cc).tbl,h.bound⟩
  · intro j x hx
    simp only [Sym.push] at hx
    split at hx <;> try contradiction
    rename_i le
    refine (stackValue_same (s := s) (i := j - wordBytes * size) ?_ ?_ (fun k _ => keep _ (by omega))).trans (h.slot hx)
    · unfold slotOff at *; omega
    · unfold slotOff at le; unfold slotSize; omega
  · rw [vec]; exact h.vec

theorem agree_store (h : Agrees base v r a s) (off size : Nat) (val : Option E) (q : Q)
    (written : ∀ x, val = some x →
      stackValue (s.store (s.sp.toNat+off) size q) (slotId off size) = x.eval eval v r) :
    Agrees base v r (a.store off size val) (s.store (s.sp.toNat+off) size q) := by
  refine ⟨h.get,?_,h.flags,h.vec,h.tbl,h.bound⟩
  intro j x hx
  simp only [Sym.store] at hx
  split at hx
  · rename_i same; rw [beq_iff_eq.mp same]; exact written _ hx
  split at hx <;> try contradiction
  rename_i sep
  simp only [disjoint,Bool.or_eq_true,decide_eq_true_eq] at sep
  refine (stackValue_same (s := s) (t := s.store (s.sp.toNat+off) size q) (i := j) rfl rfl ?_).trans (h.slot hx)
  intro k hk
  simp only [State.store]
  split <;> first | omega | rfl

theorem agree_external (h : Agrees base v r a s) {p size x} (apart : Apart cert s p size) :
    Agrees base v r (afterStore cert a) (s.store p size x) := by
  refine ⟨h.get,?_,h.flags,h.vec,h.tbl,h.bound⟩
  intro j y hy
  simp only [afterStore] at hy
  split at hy <;> try contradiction
  rename_i hj
  have sep := apart j hj
  refine (stackValue_same (s := s) (t := s.store p size x) (i := j) rfl rfl ?_).trans (h.slot hy)
  intro k hk
  simp only [State.store]
  split <;> first | omega | rfl

theorem low_store {size : Nat} (hs : [1,2,4,8].contains size) (off : Nat) {d x}
    (h : Agrees base v r a s) (hx : a.get d = some x) :
    stackValue (s.store (s.sp.toNat+off) size ((s.read d).zeroExtend 128)) (slotId off size) =
      (low size x).eval eval v r := by
  simp at hs
  have sz : 0 < size ∧ size ≤ 8 := by omega
  rw [stackValue_eq _ _ _ sz]
  let q := (s.read d).zeroExtend 128
  let p := s.sp.toNat + off
  have same : ∀ i < size, (s.store p size q).bytes (p+i) = (s.store p 8 q).bytes (p+i) := by
    intro i hi
    simp [State.store,hi,show i < 8 by omega]
  change (loadBytes (s.store p size q).bytes p size).truncate 64 = _
  rw [load_mask sz.2 same,word_store]
  rw [show q.truncate 64 = s.read d by simp [q],h.get hx]
  rcases hs with rfl|rfl|rfl|rfl <;> simp [low,lowOp,un,eval,extend,clip]
  all_goals first | rfl | exact BitVec.and_allOnes

theorem loaded_ok (op : Access) (q : Q) {x : E} (hx : q.truncate 64 = x.eval eval v r) :
    (if op.shape.2.2 then (q.truncate (op.shape.1*8)).signExtend 64 else q.truncate 64) =
      (loaded op x).eval eval v r := by
  cases op <;> try rename_i w; cases w
  all_goals simp [loaded,Access.shape,un,eval,extend,signed,← hx,BitVec.truncate]

theorem addr_ok {n x off sz wr p idx scale disp} (h : Agrees base v r a s)
    (hx : a.get n = some x) (args : memArgs a off sz = some (idx,scale,disp))
    (ok : address im s n off sz wr = some p) :
    p = (x.eval eval v r).toNat + (idx.eval eval v r).toNat * scale + disp := by
  cases off <;> simp [memArgs,Option.bind_eq_some_iff] at args
  · obtain ⟨rfl,rfl,rfl⟩ := args
    simp [address,guard,Option.bind_eq_some_iff,h.get hx] at ok
    simp [zero,Term.eval,← ok.2.2]
  · obtain ⟨j,hj,rfl,rfl,rfl⟩ := args
    simp [address,guard,Option.bind_eq_some_iff,h.get hx,h.get hj] at ok
    simpa using ok.2.2.2.symm

theorem access_width (op : Access) : [1,2,4,8].contains op.shape.1 := by
  cases op <;> try rfl
  case ldr w | str w => cases w <;> rfl

set_option maxHeartbeats 1000000 in
theorem mem_ok {op d n off k tr} (h : Agrees im.base v r a s) (base : s.pc = im.base + 4*pc)
    (ok : memStep cert a pc k op d n off = some tr)
    (run : transitions im cert s (.mem op d n off) t) :
    Accurate (model im cert) v r s (.mem op d n off) t k tr := by
  obtain ⟨run,access⟩ := run
  simp [step,guard,Option.bind_eq_some_iff] at run
  obtain ⟨_,p,hp,result⟩ := run
  have inc : s.pc + 4 = im.base + 4*(pc+1) := by omega
  by_cases sp : n = .sp
  · subst n
    cases off <;> simp [memStep,guard,Option.bind_eq_some_iff] at ok
    rename_i i
    simp [address,guard,Option.bind_eq_some_iff,State.read] at hp
    obtain ⟨_,rfl⟩ := hp
    have widths := access_width op
    cases store : op.shape.2.1 <;> simp [store] at ok result
    · obtain ⟨hd,rfl⟩ := ok
      subst t
      refine ⟨rfl,?_,(h.advance _).put hd ?_⟩
      · simp [model,State.put,hd]; split <;> exact inc
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hx
      have eq := h.slot hy
      rw [stackValue_eq _ _ _ (by simp at widths; omega)] at eq
      exact loaded_ok op _ eq
    · obtain ⟨_,rfl⟩ := ok
      subst t
      refine ⟨rfl,inc,agree_store (h.advance _) _ _ _ _ ?_⟩
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hx
      exact low_store widths _ (h.advance _) hy
  simp [memStep,guard,sp,Option.bind_eq_some_iff] at ok
  obtain ⟨hd,x,hx,idx,scale,disp,args,ok⟩ := ok
  have pos := addr_ok h hx args hp
  cases store : op.shape.2.1 <;> simp [store,Option.bind_eq_some_iff] at ok result hp
  · subst tr; subst t
    refine ⟨?_,?_,?_⟩
    · simp [model,observe,sp,hp,pos]
      rw [← store]
    · simp [model,State.put,hd]; split <;> exact inc
    · intro reply
      apply (h.advance _).write hd
      simpa [model,response,hp,Term.eval] using reply
  · obtain ⟨val,hv,rfl⟩ := ok
    subst t
    exact ⟨by simp [model,observe,sp,store,hp,pos,h.get hv],inc,fun _ => agree_external (h.advance _) (access sp store p hp)⟩

theorem Agrees.vector (h : Agrees base v r a s) (d q) :
    Agrees base v r {a with vec := none} (s.putV d q) :=
  ⟨h.get,h.slot,h.flags,by simp,h.tbl,h.bound⟩

theorem qLoad_ok {d n off k tr} (h : Agrees im.base v r a s) (base : s.pc = im.base + 4*pc)
    (ok : bankStep cert a pc 16 false n off id = some tr)
    (run : transitions im cert s (.ldrQ d n off) t) :
    Accurate (model im cert) v r s (.ldrQ d n off) t k tr := by
  simp [transitions,step,guard,Option.bind_eq_some_iff] at run
  obtain ⟨_,p,hp,rfl⟩ := run
  have inc : s.pc + 4 = im.base + 4*(pc+1) := by omega
  by_cases sp : n = .sp
  · subst n
    cases off <;> simp [bankStep,Option.bind_eq_some_iff] at ok
    subst tr
    exact ⟨rfl,inc,(h.advance _).vector _ _⟩
  simp [bankStep,sp,Option.bind_eq_some_iff] at ok
  obtain ⟨x,hx,j,u,o,args,rfl⟩ := ok
  exact ⟨⟨sp,by rw [hp,addr_ok h hx args hp]; rfl⟩,inc,fun _ => (h.advance _).vector _ _⟩

theorem qStore_ok {d n off k tr} (h : Agrees im.base v r a s) (base : s.pc = im.base + 4*pc)
    (ok : bankStep cert a pc 16 true n off id = some tr)
    (run : transitions im cert s (.strQ d n off) t) :
    Accurate (model im cert) v r s (.strQ d n off) t k tr := by
  obtain ⟨run,access⟩ := run
  simp [step,guard,Option.bind_eq_some_iff] at run
  obtain ⟨_,p,hp,rfl⟩ := run
  have inc : s.pc + 4 = im.base + 4*(pc+1) := by omega
  by_cases sp : n = .sp
  · subst n
    cases off <;> simp [bankStep,Option.bind_eq_some_iff] at ok
    subst tr
    simp [address,guard,Option.bind_eq_some_iff,State.read] at hp
    obtain ⟨_,rfl⟩ := hp
    exact ⟨rfl,inc,agree_store (h.advance _) _ _ _ _ (by simp)⟩
  simp [bankStep,sp,Option.bind_eq_some_iff] at ok
  obtain ⟨x,hx,j,u,o,args,rfl⟩ := ok
  exact ⟨⟨rfl,sp,by rw [hp,addr_ok h hx args hp]; rfl⟩,inc,
    fun _ => agree_external (h.advance _) (access sp p hp)⟩

theorem fpMem_ok {w : Arm64Width} {store d n off k tr} (h : Agrees im.base v r a s) (base : s.pc = im.base + 4*pc)
    (ok : bankStep cert a pc (w.bits / bitsPerByte) store n off (un .fpAddress) = some tr)
    (run : transitions im cert s (.memF w store d n off) t) :
    Accurate (model im cert) v r s (.memF w store d n off) t k tr := by
  have inc : s.pc + 4 = im.base + 4*(pc+1) := by omega
  cases store
  · simp [transitions,step,guard,Option.bind_eq_some_iff] at run
    obtain ⟨_,p,hp,rfl⟩ := run
    by_cases sp : n = .sp
    · subst n
      cases off <;> simp [bankStep,Option.bind_eq_some_iff] at ok
      subst tr
      exact ⟨rfl,inc,(h.advance _).vector _ _⟩
    simp [bankStep,sp,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,j,u,o,args,rfl⟩ := ok
    refine ⟨⟨rfl,sp,?_⟩,inc,fun _ => (h.advance _).vector _ _⟩
    simp only [model,hp,addr_ok h hx args hp,un,mk_eval,eval]
  · obtain ⟨run,access⟩ := run
    simp [step,guard,Option.bind_eq_some_iff] at run
    obtain ⟨_,p,hp,rfl⟩ := run
    by_cases sp : n = .sp
    · subst n
      cases off <;> simp [bankStep,Option.bind_eq_some_iff] at ok
      subst tr
      simp [address,guard,Option.bind_eq_some_iff,State.read] at hp
      obtain ⟨_,rfl⟩ := hp
      exact ⟨rfl,inc,agree_store (h.advance _) _ _ _ _ (by simp)⟩
    simp [bankStep,sp,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,j,u,o,args,rfl⟩ := ok
    refine ⟨⟨rfl,rfl,sp,?_⟩,inc,fun _ => agree_external (h.advance _) (access sp p hp)⟩
    simp only [model,hp,addr_ok h hx args hp,un,mk_eval,eval]

theorem write_ok {d x tr val i k}
    (h : Agrees im.base v r a s) (base : s.pc = im.base + 4*pc)
    (quiet : silent i) (ok : write a pc d x = some tr)
    (eq : val = x.eval eval v r) :
    Accurate (model im cert) v r s i (({s with pc := s.pc+4} : State).put d val) k tr := by
  simp [write] at ok
  obtain ⟨hd,rfl⟩ := ok
  refine ⟨quiet,?_,(h.advance _).write hd eq⟩
  simp [model,State.put,hd]; split <;> simp <;> omega

theorem carryInput_ok (h : Agrees base v r a s) {op z} (ok : carryInput a op = some z) (x y : X) :
    carryResult op x y (z.eval eval v r != 0) = carryResult op x y s.nzcv.c := by
  by_cases hi : op.withInput = true
  · simp [carryInput,hi,Option.bind_eq_some_iff] at ok
    obtain ⟨f,hf,rfl⟩ := ok
    rw [h.flags hf]
    cases hc : s.nzcv.c <;> simp [NZCV.holds,hc]
  simp [carryResult,hi]

theorem clip_bool (w : Arm64Width) (p : Bool) :
    clip w (if p then 1 else 0) = (if p then 1 else 0) := by
  cases w <;> cases p <;> rfl

theorem cmp_zero (x : X) : ((eval (.cmp .eq) x 0 0) != 0) = (x == 0) := by
  simp [eval,flags,clip,NZCV.holds]; split <;> simp_all

theorem branch_ok : (Language.mk eval source branchPlan sourceAddress switchPlan).BranchCorrect := by
  intro v r c y n
  change (branchPlan c y n).follow eval v r =
    if c.eval eval v r != 0 then y.follow eval v r else n.follow eval v r
  have fallback (x : E) (yes no : Plan Op) :
      (Plan.test (bin (.cmp .eq) x zero) no yes).follow eval v r =
        if x.eval eval v r != 0 then yes.follow eval v r else no.follow eval v r := by
    simp only [Plan.follow,bin,mk_eval,zero,Term.eval,cmp_zero]
    by_cases h : x.eval eval v r = 0 <;> simp [h]
  induction c generalizing y n with
  | app o a b z ha hb hz =>
    cases o <;> try exact fallback _ _ _
    case andThen =>
      rw [branchPlan,ha,hb]
      cases x : (a.eval eval v r != 0) <;> cases t : (b.eval eval v r != 0) <;>
        simp only [Term.eval,eval,x,t] <;> rfl
    case orElse =>
      rw [branchPlan,ha,hb]
      cases x : (a.eval eval v r != 0) <;> cases t : (b.eval eval v r != 0) <;>
        simp only [Term.eval,eval,x,t] <;> rfl
    case neg =>
      rw [branchPlan,ha]
      by_cases x : a.eval eval v r = 0 <;> simp [Term.eval,eval,x]
    case fpFlagsOf code =>
      rw [branchPlan]
      dsimp only
      have eq := positive_ok code (unpackFlags (a.eval eval v r))
      cases pol : (positive code).2 <;>
        simp only [Bool.false_eq_true,↓reduceIte,Plan.follow,un,mk_eval,Term.eval,eval,eq,pol] <;>
        cases (unpackFlags (a.eval eval v r)).holds (positive code).1 <;> rfl
    case flagsOf code =>
      rw [branchPlan]
      dsimp only
      have eq := positive_ok code (flags .w64 false (a.eval eval v r) (b.eval eval v r))
      cases pol : (positive code).2 <;>
        simp only [Bool.false_eq_true,↓reduceIte,Plan.follow,bin,mk_eval,Term.eval,eval,eq,pol] <;>
        cases (flags .w64 false (a.eval eval v r) (b.eval eval v r)).holds (positive code).1 <;> rfl
  | _ => exact fallback _ _ _

theorem switch_ok :
    (Language.mk eval source branchPlan sourceAddress switchPlan).SwitchCorrect := by
  intro v r x d cs hlen
  have hlt64 : cs.length < 2^64 := by omega
  simp only [switchPlan, Plan.follow, bin, mk_eval, Term.eval, eval, flags, clip,
    NZCV.holds]
  by_cases hk : (x.eval eval v r).toNat < cs.length
  · simp [BitVec.le_def, Nat.mod_eq_of_lt hlt64, hk, show ¬(cs.length ≤ (x.eval eval v r).toNat) by omega]
  · simp [BitVec.le_def, Nat.mod_eq_of_lt hlt64, hk, show cs.length ≤ (x.eval eval v r).toNat by omega]

set_option maxHeartbeats 4000000 in
theorem lift_ok {i req tr}
    (h : Agrees im.base v r a s) (base : s.pc = im.base + 4*pc)
    (ok : lift cert a pc i req = some tr) (run : transitions im cert s i t) :
    Accurate (model im cert) v r s i t req.1 tr := by
  have inc : s.pc + 4 = im.base + 4*(pc+1) := by omega
  cases i <;> try exact mem_ok h base ok run
  case memF => exact fpMem_ok h base ok run
  case ldrQ => exact qLoad_ok h base ok run
  case strQ => exact qStore_ok h base ok run
  all_goals try solve | simp [lift] at ok
  case bl name =>
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨hn,sep⟩,args,ha,rfl⟩ := ok
    exact ⟨by simp [model,observe,h.args ha,hn,sep],run.2.1.trans inc,fun hx => h.after run hx⟩
  case brk k =>
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨rfl,rfl⟩ := ok
    rfl
  case ret => simp [lift] at ok; subst tr; rfl
  all_goals simp [transitions,step,guard,Option.bind_eq_some_iff] at run
  case bitop =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,hw⟩ := ok
    obtain ⟨_,rfl⟩ := run
    refine write_ok h base ?_ hw ?_
    · trivial
    simp only [un,mk_eval,h.get hx]
    rfl
  case neon | extractV | shiftV | crypto2 | crypto3 =>
    simp [lift] at ok
    subst tr
    obtain ⟨_,rfl⟩ := run
    exact ⟨trivial,inc,(h.advance _).vector _ _⟩
  case fcmp w n m =>
    simp [lift] at ok
    subst tr
    obtain ⟨_,rfl⟩ := run
    refine ⟨rfl,inc,fun reply => (h.advance (s.pc+4)).setFlags
      (cc := fpFlags s w n m) (f := fun c => un (.fpTest c) (.reply req.1)) ?_⟩
    simp only [model,response] at reply
    intro c
    simp only [un,mk_eval,eval,Term.eval,← reply,unpack_pack]
  case fcvtz =>
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨hd,z⟩,rfl⟩ := ok
    obtain ⟨_,rfl⟩ := run
    refine ⟨rfl,?_,fun reply => (h.advance _).write hd ?_⟩
    · simp [model,State.put,hd]; split <;> exact inc
    simpa [model,response,State.read,State.put,hd,z,Term.eval] using reply
  case fp w d expr =>
    cases expr <;> simp [lift,Option.bind_eq_some_iff] at ok
    case unary op n =>
      cases op <;> simp at ok <;> subst tr <;> obtain ⟨_,rfl⟩ := run
      · exact ⟨trivial,inc,(h.advance _).vector _ _⟩
      all_goals exact ⟨rfl,inc,fun _ => (h.advance _).vector _ _⟩
    case binary | fma =>
      subst tr
      obtain ⟨_,rfl⟩ := run
      exact ⟨rfl,inc,fun _ => (h.advance _).vector _ _⟩
    case int =>
      obtain ⟨x,hx,rfl⟩ := ok
      obtain ⟨_,rfl⟩ := run
      exact ⟨⟨rfl,h.get hx⟩,inc,fun _ => (h.advance _).vector _ _⟩
    case select =>
      obtain ⟨f,hf,rfl⟩ := ok
      obtain ⟨_,rfl⟩ := run
      exact ⟨⟨rfl,h.flags hf _⟩,inc,fun _ => (h.advance _).vector _ _⟩
    obtain ⟨x,hx,rfl⟩ := ok
    obtain ⟨_,rfl⟩ := run
    refine ⟨⟨rfl,h.get hx⟩,inc,fun _ => ?_⟩
    split
    · rename_i hd
      subst d
      apply (h.advance _).setVec
      cases w <;> simp [evalFP,un,eval,clip,h.get hx]
    · exact (h.advance _).vector _ _
  case vec8 op d n =>
    simp [lift] at ok
    subst tr
    obtain ⟨_,rfl⟩ := run
    refine ⟨trivial,inc,?_⟩
    split
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := eq
      cases hv : a.vec with
      | none => exact (h.advance _).vector _ _
      | some x =>
        apply (h.advance _).setVec
        simp only [un,mk_eval,eval,← h.vec hv,lanes_low]
    · exact (h.advance _).vector _ _
  case fromF w d n =>
    obtain ⟨_,rfl⟩ := run
    have fromReply (hd : d ≠ .sp ∧ d ≠ .xzr)
        (eq : tr = .effect (.call (fromV w)) [] (pc+1) (a.put d (some (.reply req.1)))) :
        Accurate (model im cert) v r s (.fromF w d n)
          (({s with pc := s.pc+4} : State).put d (clip w ((s.v n).truncate 64))) req.1 tr := by
      subst tr
      obtain ⟨hd,z⟩ := hd
      refine ⟨rfl,?_,fun reply => (h.advance _).write hd ?_⟩
      · simp [model,State.put,hd]; split <;> exact inc
      simpa [model,response,State.read,State.put,hd,z,Term.eval] using reply
    simp [lift,guard] at ok
    split at ok
    · rename_i same
      obtain ⟨rfl,rfl⟩ := same
      split at ok
      · rename_i x hx
        refine write_ok h base ?_ ok ?_
        · trivial
        simp only [un,mk_eval,h.vec hx]
        rfl
      · simp [Option.bind_eq_some_iff] at ok; exact fromReply ok.1 ok.2.symm
    · simp [Option.bind_eq_some_iff] at ok; exact fromReply ok.1 ok.2.symm
  case adrp d sym =>
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hd,rfl⟩ := ok
    obtain ⟨_,p,hp,rfl⟩ := run
    refine ⟨rfl,?_,?_⟩
    · simp [model,State.put,hd]; split <;> exact inc
    · intro reply
      apply (h.advance _).write hd
      simpa [model,response,hp,Term.eval] using reply
  case addLo12 d n sym =>
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hd,x,hx,rfl⟩ := ok
    obtain ⟨_,p,hp,rfl⟩ := run
    refine ⟨rfl,?_,?_⟩
    · simp [model,State.put,hd]; split <;> exact inc
    · intro reply
      apply (h.advance _).write hd
      simp [model,response,hp] at reply
      simp only [bin,mk_eval,Term.eval,h.get hx,← reply]
      rfl
  case addShift w d n m k =>
    cases w <;> simp only [lift] at ok
    · contradiction
    obtain ⟨_,rfl⟩ := run
    split at ok
    · rename_i hk
      cases htbl : a.tbl n with
      | some tp =>
        rcases tp with ⟨basePc, idx⟩
        cases idx with
        | none =>
          simp only [htbl, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
          obtain ⟨_, hguard, x, hx, hret⟩ := ok
          simp only [guard, pure, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not] at hguard
          obtain ⟨hnsp, hnzr, hdsp, hdzr⟩ := hguard
          cases hret
          have hbase := h.tbl hnsp hnzr htbl
          dsimp only at hbase
          have hsh : k.toNat = 2 := by
            have := beq_iff_eq.mp hk
            simp [this]
          refine ⟨trivial, by simp [model, State.put, hdsp, hdzr, inc], ?_⟩
          refine (h.advance (s.pc + 4)).putTbl hdsp hdzr (tp := (basePc, some x)) ?_
          refine ⟨?_, hbase ▸ (s.read n).isLt⟩
          simp only [clip, hsh, h.get hx]
          rw [← hbase, BitVec.ofNat_toNat, BitVec.setWidth_eq]
          rfl
        | some _ =>
          simp only [htbl, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
          obtain ⟨x, hx, y, hy, hw⟩ := ok
          refine write_ok h base trivial hw ?_
          simp only [bin, mk_eval, h.get hx, h.get hy]; rfl
      | none =>
        simp only [htbl, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
        obtain ⟨x, hx, y, hy, hw⟩ := ok
        refine write_ok h base trivial hw ?_
        simp only [bin, mk_eval, h.get hx, h.get hy]; rfl
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
      obtain ⟨x, hx, y, hy, hw⟩ := ok
      refine write_ok h base trivial hw ?_
      simp only [bin, mk_eval, h.get hx, h.get hy]; rfl
  case adr d delta =>
    simp [lift, guard, Option.bind_eq_some_iff] at ok
    obtain ⟨⟨hdsp, hdzr, hmod, hlo⟩, rfl⟩ := ok
    obtain ⟨_, ⟨hlo', hhi'⟩, rfl⟩ := run
    let targetPc := ((pc : Int) + delta.toInt / 4).toNat
    have haddr : Int.ofNat s.pc + delta.toInt = Int.ofNat (im.base + 4 * targetPc) := by
      simp only [Int.ofNat_eq_natCast, targetPc]; omega
    have hlt : im.base + 4 * targetPc < 2^64 := by dsimp only [targetPc]; omega
    refine ⟨trivial, by simp [model, State.put, hdsp, hdzr, inc], ?_⟩
    refine (h.advance (s.pc + 4)).putTbl hdsp hdzr (tp := (targetPc, none)) ?_
    simp only [BitVec.toNat_ofNat]
    have : (↑s.pc + delta.toInt).toNat = im.base + 4 * targetPc := by omega
    rw [this, Nat.mod_eq_of_lt hlt]
  case br n =>
    simp [lift, guard, Option.bind_eq_some_iff] at ok
    obtain ⟨⟨hnsp, hnzr⟩, hrest⟩ := ok
    cases htbl : a.tbl n <;> simp [htbl] at hrest
    rename_i tp
    rcases tp with ⟨basePc, idx⟩
    cases idx <;> simp at hrest
    rename_i x
    cases hbd : a.bound <;> simp [hbd] at hrest
    rename_i bd
    rcases bd with ⟨bx, lim⟩
    simp [Option.bind_eq_some_iff] at hrest
    obtain ⟨⟨⟨⟨rfl, hpos⟩, hlim⟩, hstop⟩, rfl⟩ := hrest
    obtain ⟨⟨_, ⟨_, _, _⟩, rfl⟩, hbaseStop⟩ := run
    have hreg := h.tbl hnsp hnzr htbl
    have hlt : (x.eval eval v r).toNat < lim := h.bound hbd
    have hshift : (x.eval eval v r <<< 2).toNat = 4 * (x.eval eval v r).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      omega
    have htarget : (s.read n).toNat = im.base + 4 * (basePc + (x.eval eval v r).toNat) := by
      rw [hreg.1, BitVec.toNat_add, BitVec.toNat_ofNat, hshift,
        Nat.mod_eq_of_lt hreg.2, Nat.mod_eq_of_lt (by omega)]
      omega
    refine ⟨trivial, h.advance _, ?_⟩
    have hidx : (List.range' basePc lim)[(x.eval eval v r).toNat]? = some (basePc + (x.eval eval v r).toNat) := by
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_range']
      simp
    simp only [model, hidx]
    exact htarget
  case carry op d n m =>
    simp [lift,write,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,y,hy,z,hz,hd,rfl⟩ := ok
    obtain ⟨_,rfl⟩ := run
    refine ⟨trivial,?_,((h.advance (s.pc+4)).setFlags
      (f := fun c => mk (.carry op (some c)) x y z)
      (cc := (carryResult op (s.read n) (s.read m) s.nzcv.c).2) ?_).write hd
      (x := mk (.carry op none) x y z) (val := (carryResult op (s.read n) (s.read m) s.nzcv.c).1) ?_⟩
    · simp [model,State.put,hd]; split <;> exact inc
    · intro c; simp only [mk_eval,eval,h.get hx,h.get hy,carryInput_ok h hz]
    simp only [mk_eval,eval,h.get hx,h.get hy,carryInput_ok h hz]
  case alu =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,y,hy,hw⟩ := ok
    obtain ⟨_,_,rfl⟩ := run
    refine write_ok h base ?_ hw ?_
    · trivial
    simp only [bin,mk_eval,h.get hx,h.get hy]; rfl
  case shiftImm | mvn | bitOne | extend =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,hw⟩ := ok
    obtain ⟨_,rfl⟩ := run
    refine write_ok h base ?_ hw ?_
    · trivial
    simp only [bin,un,mk_eval,h.get hx]; rfl
  case madd =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,y,hy,z,hz,hw⟩ := ok
    obtain ⟨_,rfl⟩ := run
    refine write_ok h base ?_ hw ?_
    · trivial
    simp only [mk_eval,h.get hx,h.get hy,h.get hz]; rfl
  case addImm sub w d n k =>
    obtain ⟨⟨_,rfl⟩,bound⟩ := run
    by_cases sp : d = .sp ∧ n = .sp
    · obtain ⟨rfl,rfl⟩ := sp
      simp [lift] at ok; subst tr
      refine ⟨trivial,by simp [model,State.put,inc],?_⟩
      split
      · rename_i hs
        obtain ⟨rfl,rfl⟩ := hs
        have := bound rfl rfl rfl rfl
        apply h.push (by simp [State.put]) (by simp [State.put]) (by simp [State.put]) _ (by simp [State.put])
        simp [State.put,State.read,clip,BitVec.toNat_sub]
        omega
      · exact h.stack (by simp [State.put]) (by simp [State.put])
    by_cases fp : n = .sp ∧ d = .x29
    · obtain ⟨rfl,rfl⟩ := fp
      simp [lift] at ok; subst tr
      exact ⟨trivial,inc,(h.advance _).put (by decide) (by simp)⟩
    simp [lift,sp,fp,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,hw⟩ := ok
    refine write_ok h base ?_ hw ?_
    · trivial
    simp only [bin,mk_eval,h.get hx]; rfl
  case mov w d n =>
    obtain ⟨_,rfl⟩ := run
    by_cases fp : n = .sp ∧ d = .x29
    · obtain ⟨rfl,rfl⟩ := fp
      simp [lift] at ok; subst tr
      exact ⟨trivial,inc,(h.advance _).put (by decide) (by simp)⟩
    simp [lift,fp,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,hw⟩ := ok
    refine write_ok h base ?_ hw ?_
    · trivial
    cases w <;> simp [un,h.get hx,eval,clip]
  case movz =>
    obtain ⟨_,rfl⟩ := run
    refine write_ok h base ?_ ok ?_
    · trivial
    simp [Term.eval]
  case movk d =>
    obtain ⟨_,rfl⟩ := run
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,hw⟩ := ok
    cases x <;> try contradiction
    refine write_ok h base ?_ hw ?_
    · trivial
    rw [h.get hx]; rfl
  case cmpSigned sx _ _ =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,y,hy,rfl⟩ := ok
    obtain ⟨_,rfl⟩ := run
    refine ⟨trivial,inc,(h.advance (s.pc+4)).setFlags ?_⟩
    intro c
    cases sx <;> simp only [bin,un,mk_eval,h.get hx,h.get hy, Bool.false_eq_true, ↓reduceIte] <;> rfl
  case cmp w _ _ =>
    cases w <;> simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,y,hy,rfl⟩ := ok
    obtain ⟨_,rfl⟩ := run
    refine ⟨trivial,inc,(h.advance (s.pc+4)).setFlags ?_⟩
    intro c; simp only [bin,mk_eval,h.get hx,h.get hy]; rfl
  case cmpImm w _ _ =>
    cases w <;> simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,rfl⟩ := ok
    obtain ⟨_,rfl⟩ := run
    refine ⟨trivial,inc,(h.advance (s.pc+4)).setFlags ?_⟩
    intro c; simp only [bin,mk_eval,h.get hx]; rfl
  case tstByte =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,rfl⟩ := ok
    obtain ⟨_,rfl⟩ := run
    refine ⟨trivial,inc,(h.advance (s.pc+4)).setFlags ?_⟩
    intro c; simp only [testByte_eval,h.get hx]; rfl
  case cset =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨f,hf,hw⟩ := ok
    obtain ⟨_,rfl⟩ := run
    refine write_ok h base ?_ hw ?_
    · trivial
    rw [h.flags hf]; exact clip_bool _ _
  case csel w d n m c =>
    cases w <;> simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨f,hf,x,hx,y,hy,hw⟩ := ok
    obtain ⟨_,rfl⟩ := run
    refine write_ok h base ?_ hw ?_
    · trivial
    rw [mk_eval,h.flags hf]; cases s.nzcv.holds c <;> simp [clip,eval,h.get hx,h.get hy]
  case stp =>
    simp [lift] at ok; subst tr
    obtain ⟨_,room,rfl⟩ := run
    refine ⟨trivial,inc,h.push rfl rfl rfl ?_ ?_⟩
    · simp [State.store,BitVec.toNat_sub]; omega
    · intro p hp; simp [State.store]; omega
  case ldp d n =>
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨hd,hn⟩,rfl⟩ := ok
    obtain ⟨_,_,rfl⟩ := run
    refine ⟨trivial,?_,?_⟩
    · simp [model,State.put,hd,hn,inc]
    · let q := s.load s.sp.toNat 16
      have h1 := (h.advance (s.pc+4)).put hd (x := none) (val := q.truncate 64) (by simp)
      have h2 := h1.put hn (x := none) (val := (q >>> 64).truncate 64) (by simp)
      exact h2.stack rfl rfl
  case b k =>
    simp [lift, Option.bind_eq_some_iff] at ok
    obtain ⟨j, hj, htr⟩ := ok
    split at htr
    · simp [guard, Option.bind_eq_some_iff] at htr
      obtain ⟨nm, hnm, ⟨hn8, hlen⟩, xs, hxs, rfl⟩ := htr
      have hxl : xs.length = req.2 := by
        have h1 := congrArg List.length (h.args hxs)
        simp only [List.length_map, hlen] at h1
        exact h1
      refine ⟨pc, j, base, hj, Option.map_eq_some_iff.mpr hnm, by rw [List.length_map, hxl]; exact hn8, ?_⟩
      simp only [model, List.length_map, hxl]
      exact h.args hxs
    · cases htr
      obtain ⟨addr, keep⟩ := jump_ok base hj run.2
      exact ⟨trivial, addr, keep h⟩
  case bCond c k =>
    simp [lift,fork,Option.bind_eq_some_iff] at ok
    obtain ⟨f,hf,j,hj,htr⟩ := ok
    obtain ⟨addr,keep⟩ := jump_ok base hj run.2
    have hcond : (f (positive c).1).eval eval v r = if s.nzcv.holds (positive c).1 then 1 else 0 :=
      h.flags hf (positive c).1
    have hpc :
        if (f (positive c).1).eval eval v r != 0 then
          t.pc = im.base + 4 * (if (positive c).2 then j else pc + 1)
        else
          t.pc = im.base + 4 * (if (positive c).2 then pc + 1 else j) := by
      rw [hcond, addr, positive_ok c]
      cases (positive c).2 <;> cases s.nzcv.holds (positive c).1 <;> rfl
    split at htr
    · rename_i x lim z heq
      split at htr
      · cases htr
        refine ⟨trivial, ?_⟩
        simp only [model]
        by_cases hnz : (f (positive c).1).eval eval v r != 0
        · simp only [hnz, ite_true] at hpc ⊢
          refine ⟨hpc, ?_⟩
          have hlt : (x.eval eval v r).toNat < lim.toNat := by
            rw [heq] at hnz
            simp only [Term.eval, eval, flags, clip, NZCV.holds, bne_iff_ne] at hnz
            by_cases hge : x.eval eval v r ≥ lim
            · simp [hge] at hnz
            · simp only [BitVec.le_def, ge_iff_le] at hge; omega
          have ht := keep h
          refine ⟨ht.get, ht.slot, ht.flags, ht.vec, ht.tbl, ?_⟩
          intro x' lim' hb
          cases hb
          exact hlt
        · simp only [hnz] at hpc ⊢
          exact ⟨hpc, keep h⟩
      · cases htr
        refine ⟨trivial, ?_, keep h⟩
        by_cases hnz : (f (positive c).1).eval eval v r != 0 <;> simp_all [model]
    · cases htr
      refine ⟨trivial, ?_, keep h⟩
      by_cases hnz : (f (positive c).1).eval eval v r != 0 <;> simp_all [model]
  case cbz w n k | cbnz w n k =>
    cases w <;> simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,j,hj,rfl⟩ := ok
    obtain ⟨addr,keep⟩ := jump_ok base hj run.2
    refine ⟨trivial,?_,keep h⟩
    simp only [model,bin,mk_eval,zero,Term.eval,cmp_zero,← h.get hx]
    rw [addr]
    simp [clip]
    try split <;> simp_all

theorem sound (im : Image) (cert : Cert) : Sound (model im cert) where
  branch := branch_ok
  switch := switch_ok
  seed := seed_ok
  read := fun h ok => Agrees.read h ok
  step := lift_ok

def emptyImage : Image := {code := #[], stackLo := 0, stackHi := 0}

theorem walk_image (im : Image) (code : Array Arm64Insn) (h : Cert) (fuel lower pc : Nat) (a : Sym) (p : Plan Op) :
    walk (model im h) code h.toBlockHomeCert fuel lower pc a p = walk (model emptyImage h) code h.toBlockHomeCert fuel lower pc a p := by
  induction fuel generalizing lower pc a p with
  | zero => rfl
  | succ n ih =>
    rw [walk.eq_def,walk.eq_def]
    simp only [ih]
    rfl

theorem check_image (im : Image) (ir : Proc) (code : Array Arm64Insn) (h : Cert) :
    checkCfgTv (model im h) ir code h.toBlockHomeCert = checkCfgTv (model emptyImage h) ir code h.toBlockHomeCert := by
  have eq : checkBlock (model im h) ir code h.toBlockHomeCert = checkBlock (model emptyImage h) ir code h.toBlockHomeCert := by
    funext b
    simp only [checkBlock,walk_image im]
    rfl
  rw [checkCfgTv,checkCfgTv,eq]
  rfl

/-- The Q-register side of a native IR operation. Scalar addressing is
checked separately by the ordinary load and store requests. -/
inductive VectorAction where
  | neon (op : Neon) (arr : Lanes) (d n m : Arm64VReg)
  | load (d : Arm64VReg)
  | store (a : Arm64VReg)
  | extract (full : Bool) (d n m : Arm64VReg) (k : BitVec 4)
  | shift (op : VShift) (d n : Arm64VReg) (imm : BitVec 7)
  | crypto2 (op : Crypto2) (d n : Arm64VReg)
  | crypto3 (op : Crypto3) (d n m : Arm64VReg)
  | vec8 (op : Vec8) (d n : Arm64VReg)
  deriving DecidableEq, Repr

def vectorView : Arm64Insn → Option VectorAction
  | .neon op arr d n m => some (.neon op arr d n m)
  | .ldrQ d .. => some (.load d)
  | .strQ a .. => some (.store a)
  | .extractV full d n m k => some (.extract full d n m k)
  | .shiftV op d n k => some (.shift op d n k)
  | .crypto2 op d n => some (.crypto2 op d n)
  | .crypto3 op d n m => some (.crypto3 op d n m)
  | .vec8 op d n => some (.vec8 op d n)
  | _ => none

-- ORR with identical sources is also the allocator's Q move. Stack
-- transfers and the scalar popcount scratch sequence have separate rules.
def packed : Arm64Insn → Bool
  | .neon .orr .b16 _ a b => a != b
  | .neon .. | .extractV .. | .shiftV .. | .crypto2 .. | .crypto3 .. => true
  | .ldrQ _ n _ | .strQ _ n _ => n != .sp
  | _ => false

def fpView : Arm64Insn → Option Core.ScalarFp.Row
  | .fp w d e => e.row w d
  | _ => none

def checkFp (code : Array Arm64Insn) (lo hi : Nat) (rows : Core.ScalarFp.Rows) :=
  Core.ScalarFp.check fpView code lo hi rows

theorem checked_fp {code lo hi rows} (ok : checkFp code lo hi rows = true)
    {pc row} (h : (pc,row) ∈ rows) :
    ∃ i, code[pc]? = some i ∧ fpView i = some row ∧
      ∀ bank, (fpView i).map (·.eval Core.Ieee754.arm64DefaultProfile bank) =
        some (row.eval Core.Ieee754.arm64DefaultProfile bank) := by
  obtain ⟨i,hi,eq⟩ := Core.ScalarFp.checked ok h
  exact ⟨i,hi,eq,fun _ => by rw [eq]; rfl⟩

/-- At a checked instruction the updated destination holds the IEEE
result for the actual incoming register contents, even under aliasing. -/
theorem checked_fp_result {code lo hi rows} (ok : checkFp code lo hi rows = true)
    {pc row} (h : (pc,row) ∈ rows) {im s t i} (hi : code[pc]? = some i)
    (run : step im s i = some t) (bank : Core.ScalarFp.Bank)
    (inputs : ∀ n : Arm64VReg, bank n.code.toNat = (s.v n).truncate 64) :
    ∃ d : Arm64VReg, d.code.toNat = row.dst ∧
      (t.v d).truncate 64 = row.eval Core.Ieee754.arm64DefaultProfile bank := by
  obtain ⟨j,hj,eq⟩ := Core.ScalarFp.checked ok h
  rw [hi] at hj
  cases hj
  cases i <;> simp only [fpView] at eq <;> try contradiction
  case fp w d e =>
    cases hv : (Arm64Insn.fp w d e).valid <;> simp [step,hv,guard] at run
    · contradiction
    subst t
    refine ⟨d,?_⟩
    simp only [State.putV]
    cases e <;> try (simp [FPExpr.row] at eq; done)
    case' unary op n => cases op
    case' binary op n m => cases op
    all_goals simp [FPExpr.row] at eq
    all_goals subst row
    all_goals simp [Core.ScalarFp.Row.eval,inputs,evalFP,fpFormat]
    all_goals cases w <;> rfl

abbrev LaneRows := List (Nat × VectorAction)
def checkLanes (code : Array Arm64Insn) (cert : Cert) (rows : LaneRows) :=
  Core.Simd.checkRows vectorView packed code cert.start cert.stop rows

theorem checked_neon {code cert rows} (ok : checkLanes code cert rows = true)
    {pc op arr d n m} (h : (pc,VectorAction.neon op arr d n m) ∈ rows) :
    code[pc]? = some (.neon op arr d n m) ∧
    ∀ im s t, step im s (.neon op arr d n m) = some t →
      t.v d = neonResult op arr (s.v d) (s.v n) (s.v m) (s.v (tableNext op n)) := by
  obtain ⟨i,hi,eq⟩ := Core.Simd.checkRows_at ok h
  constructor
  · cases i <;> simp [vectorView] at eq
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq
    exact hi
  intro im s t run
  cases hv : (Arm64Insn.neon op arr d n m).valid <;> simp [step,hv,guard] at run
  · contradiction
  subst t
  simp [State.putV]


end Cfg

def checkArm64CfgTv (ir : Cfg.Proc) (code : Array Arm64Insn) (h : Cfg.Cert) : Bool :=
  checkCfgTv (Cfg.model Cfg.emptyImage h) ir code h.toBlockHomeCert

/-- The same certificate array is checked against the final object by
    WordMatch. The simulation covers any number of block visits, starting
    from the actual registers and incoming stack bytes. Calls include the
    relocated symbol, argument words and an arbitrary ABI-conforming reply. -/
theorem arm64_checkObject_cfg_tv_sound {f p cert o bytes ir h}
    (file : arm64_checkObject f p cert o bytes = true)
    (tv : checkArm64CfgTv ir o.code h = true) :
    canonical f o = some bytes ∧
    (∃ parsed, parse f bytes = some parsed ∧ WordMatch bytes parsed o) ∧
    ∀ (im : Image), im.code = o.code → ∀ n v s,
      s.pc = im.base + 4*h.start →
      (∀ arg ∈ ir.params.zip (Cfg.passed h.incoming ir.params.length), Cfg.value s arg.2 = v arg.1) →
      Simulates (Cfg.model im h) ir im.code h.toBlockHomeCert n 0 v s := by
  obtain ⟨_,canon,⟨parsed,parseOK,_,_,words⟩,_⟩ := arm64_checkObject_sound file
  refine ⟨canon,⟨parsed,parseOK,words⟩,?_⟩
  intro im code n v s pc inputs
  rw [code]
  apply cfgTv_simulation _ (Cfg.sound im h) ((Cfg.check_image im ir o.code h).trans tv)
  unfold checkArm64CfgTv checkCfgTv at tv
  have entry := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp tv).1).1).1
  split at entry
  · contradiction
  rename_i cut hc
  simp [Cfg.model] at entry
  obtain ⟨start,_,live⟩ := entry
  refine ⟨cut,hc,by rw [start]; exact pc,?_⟩
  intro arg ha
  rw [← live] at ha
  exact inputs arg ha

end MallowCert.Arm64
