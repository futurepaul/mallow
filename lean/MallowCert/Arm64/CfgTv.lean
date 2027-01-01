import MallowCert.Core.CfgTv
import MallowCert.Arm64Object

namespace MallowCert.Arm64
open Core.CfgTv
namespace Cfg

deriving instance DecidableEq for Ext

/-- Scalar algebra for ARM64 register words. Immediate arithmetic has its
    own node because the ISA clips after the operation. -/
inductive Op where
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
abbrev Cert := BlockHomeCert R
abbrev Proc := CfgIrProc Op

def eval : Op → X → X → X → X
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
  if o == .ext .sxtw && smallMask x then x else
  match x,y,z with
  | .lit a,.lit b,.lit c => if foldable o then .lit (eval o a b c) else .app o x y z
  | _,_,_ => .app o x y z

@[simp] theorem mk_eval (v r : Values) (o x y z) :
    (mk o x y z).eval eval v r = eval o (x.eval eval v r) (y.eval eval v r) (z.eval eval v r) := by
  unfold mk
  split
  · rename_i h
    obtain ⟨rfl,sm⟩ := by simpa only [Bool.and_eq_true,beq_iff_eq] using h
    exact (sxtw_small (smallMask_ok v r sm)).symm
  split <;> try split
  all_goals rfl

def un (o : Op) (x : E) := mk o x zero zero
def bin (o : Op) (x y : E) := mk o x y zero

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
  | _ => .test (bin (.cmp .eq) x zero) n y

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

def source (o : Op) (x y z : E) : E := Id.run do
  match o with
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
  | .choose =>
    if let .app (.flagsOf c) a b _ := x then return mk .choose (bin (.cmp c) a b) y z
    return mk .choose (bin (.cmp .ne) (materialize x) zero) y z
  | _ => return mk o x y z

/-- Compute the source address before checking the actual memory operation.
    Small literal indices combine with the field displacement. A residual
    unaligned or out-of-range displacement needs an explicit addition. -/
def sourceAddress (base idx : E) (size stride off : Nat) : E × E × Nat × Nat :=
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
theorem sourceAddress_ok (v r : Values) (a i : E) (size stride off : Nat) :
    let (b,j,m,k) := sourceAddress a i size stride off
    b.eval eval v r + j.eval eval v r * BitVec.ofNat 64 m + BitVec.ofNat 64 k =
      a.eval eval v r + i.eval eval v r * BitVec.ofNat 64 stride + BitVec.ofNat 64 off := by
  let addr := fun (p : E × E × Nat × Nat) =>
    p.1.eval eval v r + p.2.1.eval eval v r * BitVec.ofNat 64 p.2.2.1 + BitVec.ofNat 64 p.2.2.2
  have disp (b : E) (k : Nat) : addr (sourceAddress.displaced b size k) =
      b.eval eval v r + BitVec.ofNat 64 k := by
    unfold sourceAddress.displaced
    split
    · simp [addr,zero,Term.eval]
    split <;> simp [addr,bin,mk_eval,zero,Term.eval,eval,aluResult,clip]
  have mov : addr (sourceAddress.moving a i size stride off) =
      a.eval eval v r + i.eval eval v r * BitVec.ofNat 64 stride + BitVec.ofNat 64 off := by
    unfold sourceAddress.moving
    split
    · rename_i h
      rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1]
    rw [disp]
    unfold sourceAddress.indexedBase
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
  change addr (sourceAddress a i size stride off) = _
  unfold sourceAddress
  split
  · split
    · rw [disp,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_assoc]
      simp [Term.eval]
    · exact mov
  · exact mov

structure Sym where
  reg : R → Option E := fun _ => none
  slot : Nat → Option E := fun _ => none
  cc : Option (Arm64Cond → E) := none
  -- Low word of the caller-clobbered scratch vector used for scalar popcnt.
  vec : Option E := none

def Sym.get (a : Sym) (n : R) : Option E :=
  if n == .xzr then some zero else if n == .sp then none else a.reg n

def Sym.read (a : Sym) : H → Option E
  | .reg n => a.get n
  | .frameSlot i => a.slot i
  | .imm x => some (.lit x)

def Sym.put (a : Sym) (d : R) (x : Option E) : Sym :=
  {a with reg := fun n => if n == d then x else a.reg n}

def Sym.reset (a : Sym) : Sym := {a with slot := fun _ => none, vec := none}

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
  | .frameSlot i => word s.bytes (s.sp.toNat + 8*i)
  | .imm x => x

structure Agrees (v r : Values) (a : Sym) (s : State) : Prop where
  get : ∀ {n x}, a.get n = some x → s.read n = x.eval eval v r
  slot : ∀ {i x}, a.slot i = some x → word s.bytes (s.sp.toNat + 8*i) = x.eval eval v r
  flags : ∀ {f}, a.cc = some f → ∀ c, (f c).eval eval v r = if s.nzcv.holds c then 1 else 0
  vec : ∀ {x}, a.vec = some x → (s.v .v16).truncate 64 = x.eval eval v r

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
  return .test (f p.1) (if p.2 then j else pc+1) (if p.2 then pc+1 else j) a

def passed (n : Nat) := regs.take n

/-- Only words used as spill homes need to be private across calls. -/
def spill (cert : Cert) (j : Nat) : Bool :=
  cert.homes.contains (some (.frameSlot j))

def afterCall (cert : Cert) (a : Sym) (k : Nat) : Sym :=
  {reg := fun d => if d == .x0 then some (.reply k) else if d ∈ savedX then a.reg d else none,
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
    match op with
    | .ldr .w64 => return .next (pc+1) (a.put d (a.slot i.toNat))
    | .str .w64 =>
      return .next (pc+1) {a with slot := fun j => if j == i.toNat then a.get d else a.slot j}
    | _ => failure
  else
    let base ← a.get n
    let (idx,scale,disp) ← memArgs a off op.shape.1
    if op.shape.2.1 then
      return .effect (.store op.shape.1 scale disp) [base,idx,← a.get d] (pc+1) (afterStore cert a)
    else
      return .effect (.load op.shape.1 op.shape.2.2 scale disp) [base,idx] (pc+1)
        (a.put d (some (.reply k)))

/-- Q spills are internal. Invalidate both overlapping scalar words on a
    store. For external stores the zero payload is a placeholder for the
    opaque vector, never an assertion about the bytes written. -/
def qStep (cert : Cert) (a : Sym) (pc : Nat) (store : Bool) (n : R) (off : Offset) : Option Out := do
  let loaded := {a with vec := none}
  if n == .sp then
    let .scaled i := off | failure
    if store then
      return .next (pc+1) {a with slot := fun j =>
        if j / 2 == i.toNat then none else a.slot j}
    return .next (pc+1) loaded
  let base ← a.get n
  let (idx,scale,disp) ← memArgs a off 16
  if store then
    return .effect (.store 16 scale disp) [base,idx,zero] (pc+1) (afterStore cert a)
  return .effect (.load 16 false scale disp) [base,idx] (pc+1) loaded

-- Source names cannot contain NUL. These effects never use the call ABI.
def toV (w : Arm64Width) := s!"\x00toV{w.bits}"
def fromV (w : Arm64Width) := s!"\x00fromV{w.bits}"

def lift (cert : Cert) (a : Sym) (pc : Nat) (i : Arm64Insn) (req : Nat × Nat) : Option Out := do
  match i with
  | .alu op w d n m => write a pc d (bin (.alu op w) (← a.get n) (← a.get m))
  | .bitop op w d n => write a pc d (un (.bitop op w) (← a.get n))
  | .neon .. | .extractV .. | .shiftV .. | .crypto2 .. | .crypto3 .. =>
    return .next (pc+1) {a with vec := none}
  | .ldrQ _ n off => qStep cert a pc false n off
  | .strQ _ n off => qStep cert a pc true n off
  | .fp w d (.bits n) =>
    let x ← a.get n
    let val := if w == .w32 then un .narrow x else x
    return .effect (.call (toV w)) [x] (pc+1) {a with vec := if d == .v16 then some val else none}
  | .fp _ _ (.unary ..) | .fp _ _ (.binary ..) | .fp _ _ (.fma ..) | .fp _ _ (.select ..) =>
    return .next (pc+1) {a with vec := none}
  | .vec8 op d n =>
    let val := if d == .v16 && n == .v16 then a.vec.map (un (.lanes op)) else none
    return .next (pc+1) {a with vec := val}
  | .fromF w d n =>
    -- Retain the exact scalar popcnt computation through its scratch V16.
    if n == .v16 && w == .w32 then
      if let some x := a.vec then return ← write a pc d (un .narrow x)
    guard (d ≠ .sp ∧ d ≠ .xzr)
    return .effect (.call (fromV w)) [] (pc+1) (a.put d (some (.reply req.1)))
  | .addShift .w64 d n m k => write a pc d (bin (.addShift k.toNat) (← a.get n) (← a.get m))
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
    if d == .sp && n == .sp then return .next (pc+1) a.reset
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
  | .cmp .w64 n m =>
    let x ← a.get n
    let y ← a.get m
    return withFlags a pc (fun c => bin (.cmp c) x y)
  | .cmpImm .w64 n k =>
    let x ← a.get n
    return withFlags a pc (fun c => bin (.cmp c) x (.lit (k.zeroExtend 64)))
  | .tstByte n =>
    let x ← a.get n
    return withFlags a pc (fun c => un (.tst c) x)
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
  | .b k => return .next (← jump pc k.toInt) a
  | .bl name =>
    guard (req.2 ≤ 8)
    return .effect (.call name) (← (passed req.2).mapM a.get) (pc+1) (afterCall cert a req.1)
  | .mem op d n off => memStep cert a pc req.1 op d n off
  | .stp .. => return .next (pc+1) a.reset
  | .ldp d n =>
    guard (d ≠ .sp ∧ n ≠ .sp)
    return .next (pc+1) ((a.reset.put d none).put n none)
  | .ret => return .ret
  | _ => failure

/-- The ABI reserves the spill words for this activation. Express the
    store condition in bytes, not as an assumption about the resulting
    values. Even a one-byte overlap violates it. -/
def Apart (cert : Cert) (s : State) (p size : Nat) : Prop :=
  ∀ j, spill cert j = true →
    p + size ≤ s.sp.toNat + 8*j ∨ s.sp.toNat + 8*j + 8 ≤ p

/-- The safety checker's region span suffices when the reserved words
    fit in the current frame. No assumption about the payload is needed. -/
theorem apart_of_span {cert : Cert} {im : Image} {entry s : State} {ν a p size}
    (h : Holds im entry ν a s) (top : stackOK im entry)
    (slots : ∀ j, spill cert j = true → 8*j + 8 ≤ a.locals)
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
    (slots : ∀ j, spill cert j = true → 8*j + 8 ≤ a.locals)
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
  | .strQ _ n off => step im s i = some t ∧
      (n ≠ .sp → ∀ p, address im s n off 16 true = some p → Apart cert s p 16)
  | .bl _ => (∃ u, step im s i = some u) ∧ t.pc = s.pc+4 ∧ t.sp = s.sp ∧
      (∀ d ∈ savedX, t.read d = s.read d) ∧
      ∀ j, spill cert j = true → word t.bytes (s.sp.toNat + 8*j) = word s.bytes (s.sp.toNat + 8*j)
  | _ => step im s i = some t

def silent : Arm64Insn → Prop
  | .bl _ | .ret | .adrp .. | .addLo12 .. => False
  | .mem _ _ n _ | .ldrQ _ n _ | .strQ _ n _ => n = .sp
  | .fp _ _ (.bits _) => False
  | _ => True

def observe (im : Image) (s : State) (i : Arm64Insn) (event : Event) (args : List X) : Prop :=
  match i,event,args with
  | .fp w _ (.bits n), .call f, [x] => f = toV w ∧ s.read n = x
  | .fromF w .., .call f, [] => f = fromV w
  | .ldrQ _ n off, .load 16 false scale disp, [base,idx] =>
    n ≠ .sp ∧ address im s n off 16 false = some (base.toNat + idx.toNat*scale + disp)
  | .strQ _ n off, .store 16 scale disp, [base,idx,placeholder] =>
    placeholder = 0 ∧ n ≠ .sp ∧ address im s n off 16 true = some (base.toNat + idx.toNat*scale + disp)
  | .adrp _ sym, .reloc f false, [] | .addLo12 _ _ sym, .reloc f true, [] => sym = f
  | .bl name, .call f, xs => name = f ∧ xs.length ≤ 8 ∧ xs = (passed xs.length).map s.read
  | .mem op _ n off, .load size sx scale disp, [base,idx] =>
    op.shape = (size,false,sx) ∧ n ≠ .sp ∧
      address im s n off size false = some (base.toNat + idx.toNat*scale + disp)
  | .mem op d n off, .store size scale disp, [base,idx,x] =>
    op.shape.1 = size ∧ op.shape.2.1 = true ∧ n ≠ .sp ∧ s.read d = x ∧
      address im s n off size true = some (base.toNat + idx.toNat*scale + disp)
  | _,_,_ => False

def response (im : Image) (s : State) (i : Arm64Insn) (t : State) : X :=
  match i with
  | .fromF _ d _ => t.read d
  | .adrp _ sym => (im.resolve sym).getD 0 &&& 0xfffffffffffff000
  | .addLo12 _ _ sym => (im.resolve sym).getD 0 &&& 4095
  | .mem op _ n off =>
    let size := op.shape.1
    let val := s.load ((address im s n off size false).getD 0) size
    if op.shape.2.2 then (val.truncate (size*8)).signExtend 64 else val.truncate 64
  | _ => t.read .x0

def model (im : Image) (cert : Cert) : MachineModel Op R State Sym Arm64Insn where
  lang := ⟨eval,source,branchPlan,sourceAddress⟩
  abi := fun ids => if ids.length ≤ 8 then some (ids.zip ((passed ids.length).map Home.reg)) else none
  result := .reg .x0
  seed := seed
  read := Sym.read
  lift := lift cert
  atPC := fun s pc => s.pc = im.base + 4 * pc
  step := transitions im cert
  value := value
  holds := Agrees
  silent := silent
  returning := fun i => i matches .ret
  observe := observe im
  response := response im

variable {v r : Values} {a : Sym} {s t : State} {im : Image} {pc : Nat} {cert : Cert}

theorem seed_ok {hs} (h : Placed (model im cert) v hs s) : Agrees v r (seed hs) s := by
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

theorem Agrees.advance (h : Agrees v r a s) (p : Nat) : Agrees v r a {s with pc := p} :=
  ⟨h.get,h.slot,h.flags,h.vec⟩

theorem Agrees.stack (h : Agrees v r a s) {t : State}
    (regs : t.x = s.x) (cc : t.nzcv = s.nzcv) : Agrees v r a.reset t := by
  constructor
  · intro n x hx
    by_cases sp : n = .sp
    · simp [Sym.get,sp] at hx
    rw [show t.read n = s.read n by simp [State.read,sp,regs]]
    exact h.get hx
  · simp [Sym.reset]
  · rw [cc]; exact h.flags
  · simp [Sym.reset]

theorem Agrees.put (h : Agrees v r a s) {d : R} (hd : d ≠ .sp) {x : Option E} {val : X}
    (eq : ∀ e, x = some e → val = e.eval eval v r) : Agrees v r (a.put d x) (s.put d val) := by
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

theorem Agrees.write (h : Agrees v r a s) {d : R} (hd : d ≠ .sp) {x : E} {val : X}
    (eq : val = x.eval eval v r) : Agrees v r (a.put d (some x)) (s.put d val) :=
  h.put hd (by intro _ hh; cases hh; exact eq)

theorem Agrees.setFlags (h : Agrees v r a s) {f : Arm64Cond → E} {cc : NZCV}
    (eq : ∀ c, (f c).eval eval v r = if cc.holds c then 1 else 0) :
    Agrees v r {a with cc := some f} {s with nzcv := cc} :=
  ⟨h.get,h.slot,(by intro _ hh; cases hh; exact eq),h.vec⟩

theorem Agrees.setVec (h : Agrees v r a s) {x : E} {q : Q}
    (eq : q.truncate 64 = x.eval eval v r) :
    Agrees v r {a with vec := some x} (s.putV .v16 q) := by
  refine ⟨h.get,h.slot,h.flags,?_⟩
  intro y hy
  cases hy
  simpa [State.putV] using eq

theorem lanes_low (op : Vec8) (q : Q) :
    vec8Result op ((q.truncate 64).zeroExtend 128) = vec8Result op q := by
  unfold vec8Result
  simp

theorem Agrees.args (h : Agrees v r a s) {ns xs} (ok : List.mapM a.get ns = some xs) :
    xs.map (Term.eval eval v r) = ns.map s.read := by
  induction ns generalizing xs with
  | nil => simp at ok; simp [ok]
  | cons n ns ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,ys,hy,rfl⟩ := ok
    simp [ih hy,h.get hx]

theorem Agrees.after (h : Agrees v r a s) {name k}
    (run : transitions im cert s (.bl name) t) (reply : t.read .x0 = r k) :
    Agrees v r (afterCall cert a k) t := by
  obtain ⟨_,_,sp,keep,frame⟩ := run
  constructor
  · intro n x hx
    by_cases z : n = .xzr
    · simp [Sym.get,z] at hx; subst x; subst n; rfl
    by_cases d : n = .x0
    · simp [Sym.get,d,afterCall] at hx; subst x; exact d ▸ reply
    by_cases ns : n ∈ savedX
    · rw [keep n ns]
      apply h.get
      simpa [Sym.get,afterCall,z,d,ns] using hx
    simp [Sym.get,afterCall,d,z,ns] at hx
  · intro i x hx
    simp only [afterCall] at hx
    split at hx
    · rename_i privateSlot
      rw [sp,frame i privateSlot]
      exact h.slot hx
    · contradiction
  · simp [afterCall]
  · simp [afterCall]

theorem jump_ok {k j} (base : s.pc = im.base + 4*pc) (ok : jump pc k = some j)
    {take} (go : branch s take k = some t) :
    t.pc = im.base + 4*(if take then j else pc+1) ∧ ∀ {a v r}, Agrees v r a s → Agrees v r a t := by
  simp [jump] at ok
  simp [branch,guard,Option.bind_eq_some_iff] at go
  obtain ⟨_,rfl⟩ := go
  refine ⟨?_,fun h => h.advance _⟩
  cases take <;> simp <;> omega

theorem agree_store (h : Agrees v r a s) (d : R) (i : Nat) :
    Agrees v r {a with slot := fun j => if j == i then a.get d else a.slot j}
      (s.store (s.sp.toNat+8*i) 8 ((s.read d).zeroExtend 128)) := by
  refine ⟨h.get,?_,h.flags,h.vec⟩
  intro j x hx
  change word _ (s.sp.toNat + 8*j) = _
  by_cases e : j = i
  · subst j
    rw [word_store,show ((s.read d).zeroExtend 128).truncate 64 = s.read d by simp]
    exact h.get (by simpa using hx)
  rw [word_same (f := s.bytes) (by
    intro k hk
    simp only [State.store]
    split <;> first | omega | rfl)]
  exact h.slot (by simpa [e] using hx)

theorem agree_external (h : Agrees v r a s) {p size x} (apart : Apart cert s p size) :
    Agrees v r (afterStore cert a) (s.store p size x) := by
  refine ⟨h.get,?_,h.flags,h.vec⟩
  intro j y hy
  simp only [afterStore] at hy
  split at hy
  · rename_i hj
    have sep := apart j hj
    change word _ (s.sp.toNat + 8*j) = _
    rw [word_same (f := s.bytes) (by
      intro k hk
      simp only [State.store]
      split <;> first | omega | rfl)]
    exact h.slot hy
  · contradiction

theorem addr_ok {n x off sz wr p idx scale disp} (h : Agrees v r a s)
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

set_option maxHeartbeats 1000000 in
theorem mem_ok {op d n off k tr} (h : Agrees v r a s) (base : s.pc = im.base + 4*pc)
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
    cases op <;> try contradiction
    all_goals rename_i w; cases w <;> simp at ok
    all_goals
      obtain ⟨hd,rfl⟩ := ok
      simp [address,guard,Option.bind_eq_some_iff,State.read,Access.shape,Arm64Width.bits] at hp
      obtain ⟨_,rfl⟩ := hp
      simp [Access.shape] at result
      subst t
    · refine ⟨rfl,?_,(h.advance _).put hd ?_⟩
      · simp [model,State.put,hd]; split <;> exact inc
      · intro x hx; rw [Nat.mul_comm]; exact h.slot hx
    · refine ⟨rfl,inc,?_⟩
      rw [Nat.mul_comm]
      rename_i units _
      simpa [model,State.read,Arm64Width.bits] using agree_store (h.advance (s.pc+4)) d units.toNat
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

theorem Agrees.vector (h : Agrees v r a s) (d q) :
    Agrees v r {a with vec := none} (s.putV d q) :=
  ⟨h.get,h.slot,h.flags,by simp⟩

theorem qLoad_ok {d n off k tr} (h : Agrees v r a s) (base : s.pc = im.base + 4*pc)
    (ok : qStep cert a pc false n off = some tr)
    (run : transitions im cert s (.ldrQ d n off) t) :
    Accurate (model im cert) v r s (.ldrQ d n off) t k tr := by
  simp [transitions,step,guard,Option.bind_eq_some_iff] at run
  obtain ⟨_,p,hp,rfl⟩ := run
  have inc : s.pc + 4 = im.base + 4*(pc+1) := by omega
  by_cases sp : n = .sp
  · subst n
    cases off <;> simp [qStep,Option.bind_eq_some_iff] at ok
    subst tr
    exact ⟨rfl,inc,(h.advance _).vector _ _⟩
  simp [qStep,sp,Option.bind_eq_some_iff] at ok
  obtain ⟨x,hx,j,u,o,args,rfl⟩ := ok
  exact ⟨⟨sp,by rw [hp,addr_ok h hx args hp]; rfl⟩,inc,fun _ => (h.advance _).vector _ _⟩

theorem qStore_ok {d n off k tr} (h : Agrees v r a s) (base : s.pc = im.base + 4*pc)
    (ok : qStep cert a pc true n off = some tr)
    (run : transitions im cert s (.strQ d n off) t) :
    Accurate (model im cert) v r s (.strQ d n off) t k tr := by
  obtain ⟨run,access⟩ := run
  simp [step,guard,Option.bind_eq_some_iff] at run
  obtain ⟨_,p,hp,rfl⟩ := run
  have inc : s.pc + 4 = im.base + 4*(pc+1) := by omega
  by_cases sp : n = .sp
  · subst n
    cases off <;> simp [qStep,Option.bind_eq_some_iff] at ok
    subst tr
    simp [address,guard,Option.bind_eq_some_iff,State.read] at hp
    obtain ⟨_,rfl⟩ := hp
    refine ⟨rfl,inc,h.get,?_,h.flags,h.vec⟩
    intro j x hx
    dsimp only at hx
    split at hx
    · contradiction
    rename_i ne
    change word _ (s.sp.toNat + 8*j) = _
    rw [word_same (f := s.bytes) (by
      intro k hk
      simp only [State.store]
      split <;> first | omega | rfl)]
    exact h.slot hx
  simp [qStep,sp,Option.bind_eq_some_iff] at ok
  obtain ⟨x,hx,j,u,o,args,rfl⟩ := ok
  exact ⟨⟨rfl,sp,by rw [hp,addr_ok h hx args hp]; rfl⟩,inc,
    fun _ => agree_external (h.advance _) (access sp p hp)⟩

theorem write_ok {d x tr val i k}
    (h : Agrees v r a s) (base : s.pc = im.base + 4*pc)
    (quiet : silent i) (ok : write a pc d x = some tr)
    (eq : val = x.eval eval v r) :
    Accurate (model im cert) v r s i (({s with pc := s.pc+4} : State).put d val) k tr := by
  simp [write] at ok
  obtain ⟨hd,rfl⟩ := ok
  refine ⟨quiet,?_,(h.advance _).write hd eq⟩
  simp [model,State.put,hd]; split <;> simp <;> omega

theorem clip_bool (w : Arm64Width) (p : Bool) :
    clip w (if p then 1 else 0) = (if p then 1 else 0) := by
  cases w <;> cases p <;> rfl

theorem cmp_zero (x : X) : ((eval (.cmp .eq) x 0 0) != 0) = (x == 0) := by
  simp [eval,flags,clip,NZCV.holds]; split <;> simp_all

theorem branch_ok : (Language.mk eval source branchPlan sourceAddress).BranchCorrect := by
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
    case flagsOf code =>
      rw [branchPlan]
      dsimp only
      have eq := positive_ok code (flags .w64 false (a.eval eval v r) (b.eval eval v r))
      cases pol : (positive code).2 <;>
        simp only [Bool.false_eq_true,↓reduceIte,Plan.follow,bin,mk_eval,Term.eval,eval,eq,pol] <;>
        cases (flags .w64 false (a.eval eval v r) (b.eval eval v r)).holds (positive code).1 <;> rfl
  | _ => exact fallback _ _ _

set_option maxHeartbeats 4000000 in
theorem lift_ok {i req tr}
    (h : Agrees v r a s) (base : s.pc = im.base + 4*pc)
    (ok : lift cert a pc i req = some tr) (run : transitions im cert s i t) :
    Accurate (model im cert) v r s i t req.1 tr := by
  have inc : s.pc + 4 = im.base + 4*(pc+1) := by omega
  cases i <;> try exact mem_ok h base ok run
  case ldrQ => exact qLoad_ok h base ok run
  case strQ => exact qStore_ok h base ok run
  all_goals try solve | simp [lift] at ok
  case bl name =>
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hn,args,ha,rfl⟩ := ok
    have len : (passed req.2).length = req.2 := by
      rw [passed,List.length_take,show regs.length = 33 by rfl]; omega
    exact ⟨by simp [model,observe,h.args ha,len,hn],run.2.1.trans inc,fun hx => h.after run hx⟩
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
  case fp w d expr =>
    cases expr <;> simp [lift,Option.bind_eq_some_iff] at ok
    all_goals try solve
      | subst tr; obtain ⟨_,rfl⟩ := run; exact ⟨trivial,inc,(h.advance _).vector _ _⟩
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
    cases w <;> simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,y,hy,hw⟩ := ok
    obtain ⟨_,rfl⟩ := run
    refine write_ok h base ?_ hw ?_
    · trivial
    simp only [bin,mk_eval,h.get hx,h.get hy]
    rfl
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
    obtain ⟨_,rfl⟩ := run
    by_cases sp : d = .sp ∧ n = .sp
    · obtain ⟨rfl,rfl⟩ := sp
      simp [lift] at ok; subst tr
      exact ⟨trivial,by simp [model,State.put,inc],h.stack (by simp [State.put]) (by simp [State.put])⟩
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
    intro c; simp only [un,mk_eval,h.get hx]; rfl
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
    obtain ⟨_,_,rfl⟩ := run
    exact ⟨trivial,inc,h.stack rfl rfl⟩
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
  case b =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨j,hj,rfl⟩ := ok
    obtain ⟨addr,keep⟩ := jump_ok base hj run.2
    exact ⟨trivial,addr,keep h⟩
  case bCond c k =>
    simp [lift,fork,Option.bind_eq_some_iff] at ok
    obtain ⟨f,hf,j,hj,rfl⟩ := ok
    obtain ⟨addr,keep⟩ := jump_ok base hj run.2
    refine ⟨trivial,?_,keep h⟩
    simp only [model,h.flags hf]
    rw [addr,positive_ok c]
    cases (positive c).2 <;> cases s.nzcv.holds (positive c).1 <;> rfl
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
  seed := seed_ok
  read := by
    intro v r a s h x ha ok
    change Agrees v r a s at ha
    cases h
    · exact ha.get ok
    · exact ha.slot ok
    · cases ok; rfl
  step := lift_ok

def emptyImage : Image := {code := #[], stackLo := 0, stackHi := 0}

theorem walk_image (im : Image) (code : Array Arm64Insn) (h : Cert) (fuel lower pc : Nat) (a : Sym) (p : Plan Op) :
    walk (model im h) code h fuel lower pc a p = walk (model emptyImage h) code h fuel lower pc a p := by
  induction fuel generalizing lower pc a p with
  | zero => rfl
  | succ n ih =>
    rw [walk.eq_def,walk.eq_def]
    simp only [ih]
    rfl

theorem check_image (im : Image) (ir : Proc) (code : Array Arm64Insn) (h : Cert) :
    checkCfgTv (model im h) ir code h = checkCfgTv (model emptyImage h) ir code h := by
  have eq : checkBlock (model im h) ir code h = checkBlock (model emptyImage h) ir code h := by
    funext b
    simp only [checkBlock,walk_image im]
    rfl
  rw [checkCfgTv,checkCfgTv,eq]
  rfl

end Cfg

def checkArm64CfgTv (ir : Cfg.Proc) (code : Array Arm64Insn) (h : Cfg.Cert) : Bool :=
  checkCfgTv (Cfg.model Cfg.emptyImage h) ir code h

/-- The same certificate array is checked against the final object by
    WordMatch. The simulation covers any number of block visits, starting
    from the actual argument registers. Call effects include the relocated
    symbol, argument words and an arbitrary ABI-conforming reply. -/
theorem arm64_checkObject_cfg_tv_sound {f p cert o bytes ir h}
    (file : arm64_checkObject f p cert o bytes = true)
    (tv : checkArm64CfgTv ir o.code h = true) :
    canonical f o = some bytes ∧
    (∃ parsed, parse f bytes = some parsed ∧ WordMatch bytes parsed o) ∧
    ∀ (im : Image), im.code = o.code → ∀ n v s,
      s.pc = im.base + 4*h.start →
      (∀ arg ∈ ir.params.zip (Cfg.passed ir.params.length), s.read arg.2 = v arg.1) →
      Simulates (Cfg.model im h) ir im.code h n 0 v s := by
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
  rw [← live,List.zip_map_right] at ha
  obtain ⟨⟨id,d⟩,hd,rfl⟩ := List.mem_map.mp ha
  exact inputs (id,d) hd

end MallowCert.Arm64
