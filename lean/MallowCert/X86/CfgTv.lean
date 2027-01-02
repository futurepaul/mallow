import MallowCert.Core.CfgTv
import MallowCert.Object
import MallowCert.X86.ColdSound

/-! Validate the decoded, symbol-resolved SysV program used by the safety
checker. A cut is before a block's first instruction, including the entire
prologue at entry. Branch targets and fallthroughs are instruction indices. -/
namespace MallowCert
open Core.CfgTv
namespace X86.Cfg

deriving instance Ord for Width, Cond, AluOp, CountOp, Term

inductive Op where
  | alu (o : AluOp) (w : Width)
  | mul (w : Width)
  | high
  | lowU (w : Width)
  | flaggedSub (w : Width)
  | aluCC (op : AluOp) (w : Width) (c : Cond)
  | mulCC (signed : Bool) (w : Width) (c : Cond)
  | adc (sub : Bool) (w : Width) (c : Option Cond)
  | bzhi (w : Width)
  | sign (w : Width)
  | divide (signed rem : Bool) (w : Width)
  | minus (w : Width)
  | inv
  | zx (w : Width)
  | sx (w : Width)
  | swap (w : Width)
  | count (o : CountOp) (w : Width)
  | cmp (c : Cond) (w : Width)
  | fpCond (c : Cond)
  | sib (constant : Bool)
  | choose (w : Width)
  | flagsOf (c : Cond)
  | select (w : Width)
  | minmax (c : Cond)
  | boolOf (c : Cond) (w : Width)
  | andThen | orElse | neg
  deriving DecidableEq, Repr, Ord

abbrev E := Term Op
abbrev H := Home Reg
abbrev Cert := BlockHomeCert Reg
abbrev Proc := CfgIrProc Op

def signWord (w : Width) (x : Word) : Word :=
  match w with
  | .w32 => if (x &&& 0x80000000) != 0 then 0xffffffff else 0
  | _ => if (x &&& 0x8000000000000000) != 0 then 0xffffffffffffffff else 0

def divide (signed : Bool) := if signed then execDivS else execDivU

/-- The opaque comparison reply carries both flags. In particular unordered
    is distinct from equal, and multiple consumers see the same reply. -/
def packCC (f : Flags) : Word :=
  if f.cf then (if f.zf then 3 else 2) else (if f.zf then 1 else 0)

def unpackCC (x : Word) : Flags := {zf := x == 1 || x == 3, cf := x == 2 || x == 3}

theorem unpack_ucomis (dbl x y) :
    unpackCC (packCC (ucomisFlags dbl x y)) = ucomisFlags dbl x y := by
  have round (z c : Bool) : unpackCC (packCC {zf := z, cf := c}) = {zf := z, cf := c} := by
    cases z <;> cases c <;> rfl
  unfold ucomisFlags
  dsimp only
  repeat' first | apply round | split

def eval : Algebra Op
  | .alu o w,x,y,_ => evalAlu o w x y
  | .bzhi w,x,y,_ => bzhiBits w x y
  | .mul w,x,y,_ => writeBits w 0 (readBits w x * readBits w y)
  | .lowU w,x,y,_ => writeBits w 0 (BitVec.ofNat 64 ((readBits w x).toNat * (readBits w y).toNat))
  | .flaggedSub w,x,y,_ => evalAlu .sub w x y
  | .aluCC op w c,x,y,_ => if evalCond c (aluFlags op w x y {}) then 1 else 0
  | .mulCC signed w c,x,y,_ => if evalCond c (productFlags signed w x y) then 1 else 0
  | .adc sub w c,x,y,z =>
    let p := arithResult sub w x y (z != 0)
    match c with
    | none => p.1
    | some k => if evalCond k p.2 then 1 else 0
  | .high,x,y,_ => BitVec.ofNat 64 ((x.toNat * y.toNat) >>> 64)
  | .sign w,x,_,_ => signWord w x
  | .divide signed rem w,x,y,z =>
    let p := (divide signed w x y z).getD (0,0)
    if rem then p.2 else p.1
  | .minus w,x,_,_ => writeBits w x (0-x)
  | .inv,x,_,_ => ~~~x
  | .zx w,x,_,_ => readBits w x
  | .sx w,x,_,_ => signExtendBits w x
  | .swap w,x,_,_ => writeBits w 0 (swapBytes w x)
  | .count o w,x,_,_ => writeBits w 0 (BitVec.ofNat 64 (countBits o w (readBits w x)))
  | .cmp c w,x,y,_ => if evalCond c (cmpFlags w x y) then 1 else 0
  | .sib constant,x,_,_ => if constant then 0 else x
  | .fpCond c,x,_,_ => if evalCond c (unpackCC x) then 1 else 0
  | .choose w,x,y,z => writeBits w 0 (if x != 0 then y else z)
  | .flagsOf c,x,y,_ => if evalCond c (cmpFlags .w64 x y) then 1 else 0
  | .select w,x,y,z => writeBits w 0 (if x != 0 then y else z)
  | .minmax c,x,y,_ => if evalCond c (cmpFlags .w64 x y) then y else x
  | .boolOf c w,x,y,_ => if evalCond c (cmpFlags w x y) then 1 else 0
  | .andThen,x,y,_ => if x != 0 && y != 0 then 1 else 0
  | .orElse,x,y,_ => if x != 0 || y != 0 then 1 else 0
  | .neg,x,_,_ => if x == 0 then 1 else 0

def zero : E := .lit 0
def one : E := .lit 1

def commutes : Op → Bool
  | .alu op w => (w == .w32 || w == .w64) && (op matches .add | .and | .or | .xor)
  | .mul _ => true
  | _ => false

theorem commutes_ok {o : Op} (h : commutes o = true) (x y z : Word) :
    eval o x y z = eval o y x z := by
  cases o <;> simp [commutes] at h
  · rename_i op w
    cases op <;> cases w <;> simp_all [eval,evalAlu,writeBits,BitVec.add_comm,
      BitVec.and_comm,BitVec.or_comm,BitVec.xor_comm]
  · simp [eval,BitVec.mul_comm]

def reversed (x y : E) : Bool :=
  match x,y with
  | _,.lit _ => false
  | .lit _,_ => true
  | _,_ => compare x y == .gt

/-- Canonicalize the interchangeable inputs of two-address operations.
    Neither the source nor the machine side consults allocation choices. -/
def mk (o : Op) (x y z : E) : E :=
  match x,y,z with
  | .lit a,.lit b,.lit c => .lit (eval o a b c)
  | _,_,_ => if commutes o && reversed x y then .app o y x z else .app o x y z

@[simp] theorem mk_eval (v r : Values) (o x y z) :
    (mk o x y z).eval eval v r = eval o (x.eval eval v r) (y.eval eval v r) (z.eval eval v r) := by
  unfold mk
  split
  · rfl
  split
  · rename_i h
    exact commutes_ok (Bool.and_eq_true_iff.mp h).1 _ _ _
  · rfl

def un (o : Op) (x : E) := mk o x zero zero
def bin (o : Op) (x y : E) := mk o x y zero

/-- Legacy variable shifts load ECX before consuming CL. Discard just
    that zero extension. This rule is independent of the chosen registers. -/
def regAlu (o : AluOp) (w : Width) (x y : E) : E :=
  match o,y with
  | .shl,.app (.zx .w32) a _ _ => bin (.alu .shl w) x a
  | .shr,.app (.zx .w32) a _ _ => bin (.alu .shr w) x a
  | .sar,.app (.zx .w32) a _ _ => bin (.alu .sar w) x a
  | _,_ => bin (.alu o w) x y

theorem regAlu_eval (v r : Values) (o w x y) :
    (regAlu o w x y).eval eval v r = evalAlu o w (x.eval eval v r) (y.eval eval v r) := by
  have masked (z : Word) : (z.toNat &&& 4294967295) % 64 = z.toNat % 64 := by
    change (z.toNat &&& (2^32 - 1)) % 64 = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (by decide)]
  have masked64 (z : Word) : (z.toNat &&& 18446744073709551615) % 64 = z.toNat % 64 := by
    change (z.toNat &&& (2^64 - 1)) % 64 = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (by decide)]
  unfold regAlu
  split <;> cases w <;> simp [bin,mk_eval,Term.eval,eval,evalAlu,readBits,
    Width.mask64,BitVec.and_assoc,masked,masked64]

def positive : Cond → Cond × Bool
  | .ne => (.eq,false) | .notSign => (.sign,false)
  | .geU => (.ltU,false) | .leU => (.gtU,false)
  | .geS => (.ltS,false) | .leS => (.gtS,false)
  | c => (c,true)

theorem positive_ok (c : Cond) (f : Flags) :
    evalCond c f = (evalCond (positive c).1 f == (positive c).2) := by
  cases c <;> simp [positive,evalCond] <;> grind

def mirror : Cond → Cond
  | .ltS => .gtS | .gtS => .ltS | .geS => .leS | .leS => .geS
  | .ltU => .gtU | .gtU => .ltU | .geU => .leU | .leU => .geU
  | c => c

def branchPlan (x : E) (y n : Plan Op) : Plan Op :=
  match x with
  | .app .andThen a b _ => branchPlan a (branchPlan b y n) n
  | .app .orElse a b _ => branchPlan a y (branchPlan b y n)
  | .app .neg a _ _ => branchPlan a n y
  | .app (.flagsOf c) a b _ =>
    let p := positive c
    let t := bin (.cmp p.1 .w64) a b
    if p.2 then .test t y n else .test t n y
  | _ => .test (bin (.cmp .eq .w64) x zero) n y

def choose (w : Width) (c : Cond) (f : Cond → E) (yes no : E) : E :=
  let p := positive c
  if p.2 then mk (.choose w) (f p.1) yes no else mk (.choose w) (f p.1) no yes

def selectCC (w : Width) (c : Cond) (cw : Width) (x y yes no : E) :=
  choose w c (fun cc => bin (.cmp cc cw) x y) yes no

def fitsImm : E → Bool
  | .lit k => decide (-2147483648 ≤ k.toInt ∧ k.toInt ≤ 2147483647)
  | _ => false

theorem full (x : Word) : readBits .w64 x = x := by
  change x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

/-- A folded slice index contributes its constant part to the displacement.
    Recover both components from the IR term, never from the encoded SIB. -/
def splitIndex : E → E × E
  | .app (.alu .add .w64) x (.lit k) _ => (x,.lit k)
  | x => (x,zero)

theorem splitIndex_ok (v r : Values) (i : E) :
    (splitIndex i).1.eval eval v r + (splitIndex i).2.eval eval v r = i.eval eval v r := by
  unfold splitIndex
  split
  · simp [Term.eval,eval,evalAlu,writeBits,full]
  · simp [zero,Term.eval]

def source (o : Op) (x y z : E) : E :=
  match o with
  | .sib constant => if constant then (splitIndex x).2 else (splitIndex x).1
  | .flagsOf _ => .app o x y zero
  | .andThen | .orElse | .neg => .app o x y z
  | .boolOf c w => selectCC .w32 c w x y one zero
  | .select w =>
    if y == z then y else
    match x with
    | .app (.flagsOf c) a b _ => selectCC w c .w64 a b y z
    | _ => selectCC w .ne .w64 x zero y z
  | .minmax c => selectCC .w64 c .w64 x y y x
  -- A paired subtraction must retain SUB even when the left operand is zero.
  | .flaggedSub w => bin (.alu .sub w) x y
  | .alu .sub w => if x == zero then un (.minus w) y else bin o x y
  | _ => mk o x y z

/-- Fold literal SIB indices identically on the two sides. Keep the field
    displacement even when an array is not the first field of its struct. -/
def address (a i : E) (_size stride off : Nat) : E × E × Nat × Nat :=
  match i with
  | .lit k => (a,zero,1,k.toNat * stride + off)
  | .app (.alu .add .w64) j (.lit k) _ => address a j _size stride (k.toNat * stride + off)
  | _ => (a,i,stride,off)

theorem address_ok (v r : Values) (a i : E) (size stride off : Nat) :
    let (b,j,m,k) := address a i size stride off
    b.eval eval v r + j.eval eval v r * BitVec.ofNat 64 m + BitVec.ofNat 64 k =
      a.eval eval v r + i.eval eval v r * BitVec.ofNat 64 stride + BitVec.ofNat 64 off := by
  generalize e : address a i size stride off = z
  unfold address at e
  split at e
  · subst z
    simp [zero,Term.eval,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_assoc]
  · rename_i j k _
    have ih := address_ok v r a j size stride (k.toNat * stride + off)
    rw [e] at ih
    simpa [Term.eval,eval,evalAlu,full,writeBits,BitVec.ofNat_add,BitVec.ofNat_mul,
      BitVec.add_mul,BitVec.add_assoc] using ih
  · subst z; rfl
termination_by i

theorem test_eq (w : Width) (x : Word) : testFlags w x x = cmpFlags w x 0 := by
  simp [testFlags,cmpFlags,readBits,BitVec.and_assoc]

theorem cmp_zero (x : Word) : ((eval (.cmp .eq .w64) x 0 0) != 0) = (x == 0) := by
  rw [eval,← test_eq]
  simp [evalCond,testFlags,full]
  split <;> simp_all

theorem branch_ok : (Language.mk eval source branchPlan address Plan.switch).BranchCorrect := by
  intro v r c y n
  change (branchPlan c y n).follow eval v r =
    if c.eval eval v r != 0 then y.follow eval v r else n.follow eval v r
  have fallback (x : E) (yes no : Plan Op) :
      (Plan.test (bin (.cmp .eq .w64) x zero) no yes).follow eval v r =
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
      have eq := positive_ok code (cmpFlags .w64 (a.eval eval v r) (b.eval eval v r))
      cases pol : (positive code).2 <;>
        simp only [Bool.false_eq_true,↓reduceIte,Plan.follow,bin,mk_eval,Term.eval,eval,eq,pol] <;>
        cases evalCond (positive code).1 (cmpFlags .w64 (a.eval eval v r) (b.eval eval v r)) <;> rfl
  | _ => exact fallback _ _ _

structure Sym where
  reg : Reg → Option E := fun _ => none
  slot : Nat → Option E := fun _ => none
  cc : Option (Cond → E) := none

def Sym.read (a : Sym) : H → Option E
  | .reg n => a.reg n
  | .frameSlot i => a.slot i
  | .imm k => some (.lit k)

def Sym.put (a : Sym) (d : Reg) (x : Option E) : Sym :=
  {a with reg := fun n => if n = d then x else a.reg n}

def Sym.forget (a : Sym) : Sym := {a with cc := none}
-- Disjoint home namespaces for RSP-relative spills/outgoing arguments
-- and read-only, entry-RSP-relative incoming argument words.
def incoming := 131072
def Sym.reset (a : Sym) : Sym :=
  {reg := a.reg, slot := fun j => if incoming ≤ j then a.slot j else none}

def seed (hs : Bindings Reg) : Sym :=
  let find := fun (loc : H) => (hs.find? (·.2 == loc)).map (fun p => Term.input (O := Op) p.1)
  {reg := fun n => find (.reg n), slot := fun i => find (.frameSlot i)}

def slotWord (s : MachineState) (j : Nat) : Word :=
  if incoming ≤ j then (s.slots (8 + 8*(j-incoming : Nat))).getD 0
  else (s.slots (s.mem.spDelta + 8*j)).getD 0

def value (s : MachineState) : H → Word
  | .reg n => s.regs.get n
  | .frameSlot i => slotWord s i
  | .imm k => k

structure Agrees (v r : Values) (a : Sym) (s : MachineState) : Prop where
  reg : ∀ {n x}, a.reg n = some x → s.regs.get n = x.eval eval v r
  slot : ∀ {j x}, a.slot j = some x → slotWord s j = x.eval eval v r
  flags : ∀ {f}, a.cc = some f → ∀ c, (f c).eval eval v r = if evalCond c s.flags then 1 else 0

def passed (n : Nat) (first := incoming) : List H :=
  (([Reg.rdi,.rsi,.rdx,.rcx,.r8,.r9]).take n).map Home.reg ++
    (List.range (n-6)).map (fun i => .frameSlot (first+i))

@[simp] theorem passed_length (n first) : (passed n first).length = n := by
  simp [passed]
  omega

def afterCall (a : Sym) (k : Nat) (bound : RetBound) : Sym :=
  {reg := fun d => if d = .rax then some (.reply k) else if bound.clobbers d = false then a.reg d else none,
   slot := a.slot}

abbrev Out := Transfer Op Sym

def lit (i : Int) : E := .lit (BitVec.ofInt 64 i)

def wide (w : Width) := w = .w32 ∨ w = .w64
instance (w) : Decidable (wide w) := by unfold wide; infer_instance

def flags (a : Sym) (pc : Nat) (w : Width) (x y : E) : Out :=
  .next (pc+1) {a with cc := some fun c => bin (.cmp c w) x y}

def indexArg (a : Sym) : Option Reg → Option E
  | none => some zero
  | some i => a.reg i

def memArgs (a : Sym) (m : MemOp) : Option (E × E × Nat × Nat) := do
  guard (m.global = none ∧ 0 ≤ m.disp)
  let base ← a.reg (← m.base)
  let idx ← indexArg a m.index
  return address base idx m.width.bytes m.scale m.disp.toNat

def load (a : Sym) (pc k : Nat) (d : Reg) (m : MemOp) (sx : Bool) : Option Out := do
  let (b,j,u,o) ← memArgs a m
  return .effect (.load m.width.bytes sx u o) [b,j] (pc+1) (a.put d (some (.reply k)))

/-- NUL is excluded from symbol names. These observable requests use the
    Core call event without applying any SysV register clobbers. -/
def vecTag (store : Bool) (bytes mask lane : Nat) :=
  s!"\x00simd:{store}:{bytes}:{mask}:{lane}"
def compareTag (dbl : Bool) := if dbl then "\x00ucomisd" else "\x00ucomiss"
def inputTag := "\x00toVec"
def outputTag (bytes : Nat) := s!"\x00fromVec:{bytes}"
def maskTag (k bits : Nat) := s!"\x00kmov:{k}:{bits}"
def maskOutTag (k bits : Nat) := s!"\x00kmovOut:{k}:{bits}"

/-- Project a scalar float layout load with a folded index. The machine
    must supply the complete tuple (base, zero, one, index*stride+offset).
    As in the wire decoder, n is the block's zero word. -/
def foldedLayoutLoad (n base index bytes stride offset : Nat) : List (IrOp Op) :=
  [.const (n+1) (BitVec.ofNat 64 stride),.binop (n+2) (.mul .w64) index (n+1),
   .const (n+3) (BitVec.ofNat 64 offset),.binop (n+3) (.alu .add .w64) (n+2) (n+3),
   .const (n+1) 1,.call none (vecTag false bytes 0 0) [base,n,n+1,n+3]]

/-- Observe the complete addressing tuple, even for a fully masked move. -/
def vecArgs (a : Sym) (m : MemOp) : Option (List E) := do
  guard (m.global = none)
  return [← a.reg (← m.base), ← indexArg a m.index,
    .lit (BitVec.ofNat 64 m.scale),lit m.disp]

def vecSpill (a : Sym) (m : VecMem) : Sym :=
  {a with slot := fun j =>
    if incoming ≤ j || m.disjoint 0 (8*j) then a.slot j else none}

def lift (a : Sym) (pc : Nat) (i : Insn) (req : Nat × Nat) : Option Out := do
  let next := fun b => Transfer.next (O := Op) (pc+1) b
  let put := fun (d : Reg) (x : E) => next (a.put d (some x))
  let write := fun (d : Reg) (x : E) => next (a.forget.put d (some x))
  match i with
  | .nop | .vecPure | .maskAlu .. | .vecToMask _ => return next a
  | .vecPtest _ none => return next a.forget
  | .ucomis dbl .. =>
    return .effect (.call (compareTag dbl)) [] (pc+1)
      {a with cc := some fun c => un (.fpCond c) (.reply req.1)}
  | .gprToVec src =>
    return .effect (.call inputTag) [← a.reg src] (pc+1) a
  | .vecToGpr dst w bits =>
    guard (wide w)
    return .effect (.call (outputTag bits.bytes)) [] (pc+1) (a.put dst (some (.reply req.1)))
  | .bzhi w d s c => return write d (bin (.bzhi w) (← a.reg s) (← a.reg c))
  | .kmovFromGpr w k src =>
    return .effect (.call (maskTag k.index.val w.width.bits)) [← a.reg src] (pc+1) a
  | .kmovToGpr w dst k =>
    return .effect (.call (maskOutTag k.index.val w.width.bits)) [] (pc+1) (a.put dst (some (.reply req.1)))
  | .vecLoad _ m =>
    if m.stack then return next a
    return .effect (.call (vecTag false m.size.bytes 0 0)) (← vecArgs a m.addr) (pc+1) a
  | .vecStore _ m =>
    if m.stack then return next (vecSpill a m)
    return .effect (.call (vecTag true m.size.bytes 0 0)) (← vecArgs a m.addr) (pc+1) a
  | .maskedMove wr lane _ k _ m =>
    return .effect (.call (vecTag wr m.size.bytes k.index.val lane)) (← vecArgs a m.addr) (pc+1) a
  | .movReg .w64 d s => return next (a.put d (a.reg s))
  | .movReg .w32 d s => return next (a.put d ((a.reg s).map (un (.zx .w32))))
  | .movImm w d k =>
    guard (wide w)
    return put d (.lit (writeBits w 0 (BitVec.ofInt 64 k)))
  | .movzxReg .w32 w d s =>
    guard (w = .w8 ∨ w = .w16)
    return put d (un (.zx w) (← a.reg s))
  | .movsxReg .w64 w d s => return put d (un (.sx w) (← a.reg s))
  | .cmpReg w l r => return flags a pc w (← a.reg l) (← a.reg r)
  | .cmpImm w l k => return flags a pc w (← a.reg l) (lit k)
  | .testReg w l r =>
    guard (l = r)
    return flags a pc w (← a.reg l) zero
  | .cmovReg c w d s =>
    guard (wide w)
    return put d (choose w c (← a.cc) (← a.reg s) (← a.reg d))
  | .setcc d c => return put d ((← a.cc) c)
  | .adcReg sub w d s =>
    let x ← a.reg d
    let y ← a.reg s
    let z := (← a.cc) .ltU
    let b := {a with cc := some fun c => mk (.adc sub w (some c)) x y z}
    return next (b.put d (some (mk (.adc sub w none) x y z)))
  | .aluReg o w d s =>
    if o == .xor && d == s && w == .w32 then return write d zero
    let x ← a.reg d
    let y ← a.reg s
    let cc := if o == .add || o == .sub then some fun c => bin (.aluCC o w c) x y else none
    return next (({a with cc} : Sym).put d (some (regAlu o w x y)))
  | .aluImm o w d k => return write d (bin (.alu o w) (← a.reg d) (lit k))
  | .imulReg w d s =>
    guard (wide w)
    let x ← a.reg d
    let y ← a.reg s
    let b := {a with cc := some fun c => bin (.mulCC true w c) x y}
    return next (b.put d (some (bin (.mul w) x y)))
  | .imulImm w d s k =>
    guard (wide w)
    return write d (bin (.mul w) (← a.reg s) (lit k))
  | .mul w s =>
    guard (wide w)
    let x ← a.reg .rax
    let y ← a.reg s
    let b := {a with cc := some fun c => bin (.mulCC false w c) x y}
    let hi := if w == .w64 then some (bin .high x y) else none
    return next ((b.put .rax (some (bin (.lowU w) x y))).put .rdx hi)
  | .neg w d =>
    let x ← a.reg d
    let b := {a with cc := some fun c => bin (.cmp c w) zero x}
    return next (b.put d (some (un (.minus w) x)))
  | .unary64 d none => return put d (un .inv (← a.reg d))
  | .bswap w d =>
    guard (wide w)
    return put d (un (.swap w) (← a.reg d))
  | .count op d (.reg w s) =>
    guard (wide w)
    return write d (un (.count op w) (← a.reg s))
  | .shlx w d s c => return put d (bin (.alu .shl w) (← a.reg s) (← a.reg c))
  | .shrx w d s c => return put d (bin (.alu .shr w) (← a.reg s) (← a.reg c))
  | .sarx w d s c => return put d (bin (.alu .sar w) (← a.reg s) (← a.reg c))
  | .cqo w => return put .rdx (un (.sign w) (← a.reg .rax))
  | .divU w d | .divS w d =>
    let x ← a.reg .rax
    let y ← a.reg .rdx
    let z ← a.reg d
    let signed := i matches .divS ..
    let q := mk (.divide signed false w) x y z
    let rem := mk (.divide signed true w) x y z
    return next ((a.forget.put .rax (some q)).put .rdx (some rem))
  | .jmp j => return .next j a
  | .jcc c j =>
    let f ← a.cc
    let p := positive c
    return .test (f p.1) (if p.2 then j else pc+1) (if p.2 then pc+1 else j) a
  | .jmpTable idx scratch base d ts =>
    guard (idx != .rsp && scratch != .rsp && base != .rsp &&
      idx != scratch && idx != base && scratch != base &&
      0 < ts.size && ts.size ≤ 4096)
    let x ← a.reg idx
    return .switch x (some d) ts.toList ((a.forget.put scratch none).put base none)
  | .callSafe name _ _ false bound =>
    guard (req.2 ≤ 256)
    return .effect (.call name) (← (passed req.2 0).mapM a.read) (pc+1) (afterCall a req.1 bound)
  | .tailCallTable idx scratch base d ts _ _ =>
    guard (idx != .rsp && scratch != .rsp && base != .rsp &&
      idx != scratch && idx != base && scratch != base &&
      0 < ts.size && ts.size ≤ 4096 && req.2 ≤ 6)
    let x ← a.reg idx
    let xs ← (passed req.2 0).mapM a.read
    return .tailCallTable x d ts.toList xs
  | .adjRsp _ | .stackStore _ _ true => return next a.reset
  | .stackStore s off false =>
    guard (0 ≤ off ∧ off % 8 = 0 ∧ off < 8 * (incoming : Int))
    return next {a with slot := fun j => if (8*j : Int) = off then a.reg s else a.slot j}
  | .stackLoad d off pop =>
    guard (0 ≤ off ∧ off % 8 = 0 ∧ off < 8 * (incoming : Int))
    return next (if pop then a.reset.put d none else a.put d (a.slot (off.toNat / 8)))
  | .callerStackLoad w d off =>
    guard (off.toNat % 8 = 0 ∧ wide w)
    let x := a.slot (incoming + off.toNat/8)
    return next (a.put d (if w == .w32 then x.map (un (.zx .w32)) else x))
  | .loadMem w d m =>
    guard (wide w ∧ m.width = w)
    load a pc req.1 d m false
  | .movzxMem w d m =>
    guard (wide w ∧ (m.width = .w8 ∨ m.width = .w16))
    load a pc req.1 d m false
  | .movsxMem .w64 d m => load a pc req.1 d m true
  | .storeReg w m s =>
    guard (m.width = w)
    let (b,j,u,o) ← memArgs a m
    return .effect (.store w.bytes u o) [b,j,← a.reg s] (pc+1) a
  | .lea .w64 d m =>
    let gid ← m.global
    guard (m.index = none ∧ m.disp = 0)
    return .effect (.reloc (toString gid) false) [] (pc+1) (a.put d (some (.reply req.1)))
  | .trap => return .trap
  | .ret => return .ret
  | _ => failure

def silent : Insn → Prop
  | .vecLoad _ m | .vecStore _ m => m.stack
  | .ucomis .. | .gprToVec .. | .vecToGpr .. | .kmovFromGpr .. | .kmovToGpr .. | .maskedMove .. => False
  | .loadMem .. | .movzxMem .. | .movsxMem .. | .storeReg .. | .lea .. | .callSafe .. | .tailCallTable .. | .trap | .ret => False
  | _ => True

def atAddress (s : MachineState) (m : MemOp) (base idx : Word) (scale offset : Nat) :=
  evalMemAddr s.regs s.mem m = base + idx * BitVec.ofNat 64 scale + BitVec.ofNat 64 offset

def vecAddress (s : MachineState) (m : MemOp) : List Word → Prop
  | [b,j,u,o] => u = BitVec.ofNat 64 m.scale ∧ o = BitVec.ofInt 64 m.disp ∧
      evalMemAddr s.regs s.mem m = b + j*u + o
  | _ => False

def observe (s : MachineState) (i : Insn) (e : Event) (args : List Word) : Prop :=
  match i,e,args with
  | .ucomis dbl .., .call f, [] => f = compareTag dbl
  | .gprToVec src, .call f, [x] => f = inputTag ∧ s.regs.get src = x
  | .vecToGpr _ _ bits, .call f, [] => f = outputTag bits.bytes
  | .kmovFromGpr w k src, .call f, [x] =>
    f = maskTag k.index.val w.width.bits ∧ s.regs.get src = x
  | .kmovToGpr w _ k, .call f, [] =>
    f = maskOutTag k.index.val w.width.bits
  | .vecLoad _ m, .call f, xs => f = vecTag false m.size.bytes 0 0 ∧ vecAddress s m.addr xs
  | .vecStore _ m, .call f, xs => f = vecTag true m.size.bytes 0 0 ∧ vecAddress s m.addr xs
  | .maskedMove wr lane _ k _ m, .call f, xs =>
    f = vecTag wr m.size.bytes k.index.val lane ∧ vecAddress s m.addr xs
  | .loadMem _ _ m, .load n false u o, [b,j]
  | .movzxMem _ _ m, .load n false u o, [b,j]
  | .movsxMem _ _ m, .load n true u o, [b,j] => n = m.width.bytes ∧ atAddress s m b j u o
  | .storeReg w m src, .store n u o, [b,j,x] =>
    n = m.width.bytes ∧ m.width = w ∧ atAddress s m b j u o ∧
      readBits w (s.regs.get src) = readBits w x
  | .callSafe name _ _ false _, .call f, xs =>
    name = f ∧ xs.length ≤ 256 ∧ xs = (passed xs.length 0).map (value s)
  | .tailCallTable idx _ _ d ts _ _, .tailCall f, xs =>
    f = ts[(s.regs.get idx).toNat]?.getD d ∧ xs.length ≤ 6 ∧ xs = (passed xs.length 0).map (value s)
  | .lea .w64 _ m, .reloc sym false, [] =>
    ∃ gid, m.global = some gid ∧ sym = toString gid ∧ m.index = none ∧ m.disp = 0
  | _,_,_ => False

def response (_ : MachineState) (i : Insn) (t : MachineState) : Word :=
  match i with
  | .ucomis .. => packCC t.flags
  | .vecToGpr d .. | .kmovToGpr _ d _ | .loadMem _ d _ | .movzxMem _ d _ | .movsxMem _ d _ | .lea _ d _ => t.regs.get d
  | _ => t.regs.get .rax

def transitions (prog : Array Insn) (rid : Nat) (s : MachineState) (i : Insn) (t : MachineState) :=
  prog[s.pc]? = some i ∧ i.stackSafe = true ∧ s.mem.spDelta ≤ 0 ∧ t.mem.spDelta ≤ 0 ∧
    stepConcrete prog s rid = (match i with | .ret | .tailCallTable .. => .halted | _ => .next t)

def model (prog : Array Insn) (rid : Nat) : MachineModel Op Reg MachineState Sym Insn where
  lang := ⟨eval,source,branchPlan,address,Plan.switch⟩
  abi := fun args => if args.length ≤ 256 then some (args.zip (passed args.length)) else none
  result := .reg .rax
  seed := seed
  read := Sym.read
  lift := lift
  atPC := fun s pc => s.pc = pc
  step := transitions prog rid
  value := value
  holds := Agrees
  silent := silent
  returning := fun i => i = .ret
  trapping := fun i => i = .trap
  decTrapping := fun _ => inferInstance
  observe := observe
  response := response

variable {v r : Values} {a : Sym} {s t : MachineState} {prog : Array Insn} {rid : Nat}

/-- Both stack bounds follow from the existing concrete safety theorem.
    They keep positive caller offsets alive across pushes and adjustments. -/
theorem transitions_of_safe {i : Insn} (safe : runsSafely prog rid 2 s)
    (fetch : prog[s.pc]? = some i) (stack : i.stackSafe = true) (next : i ≠ .ret)
    (run : stepConcrete prog s rid = .next t) : transitions prog rid s i t := by
  rw [runsSafely,run] at safe
  refine ⟨fetch,stack,safe.1.2,(show runsSafely prog rid 1 t from safe.2).1.2,?_⟩
  rw [run]
  cases i <;> first | rfl | exact absurd rfl next | (simp [stepConcrete, fetch, stack] at run; split at run <;> contradiction)

theorem seed_ok {hs} (h : Placed (model prog rid) v hs s) : Agrees v r (seed hs) s := by
  have found (loc : H) {x : E}
      (hx : (hs.find? (·.2 == loc)).map (fun p => Term.input (O := Op) p.1) = some x) :
      value s loc = x.eval eval v r := by
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hx
    have eq := List.find?_some hp
    change (p.2 == loc) = true at eq
    rw [← beq_iff_eq.mp eq]
    exact h p (List.mem_of_find?_eq_some hp)
  exact ⟨fun {n _} hx => found (.reg n) hx,fun {j _} hx => found (.frameSlot j) hx,by simp [seed]⟩

theorem Agrees.put (h : Agrees v r a s) {d : Reg} {x : Option E} {val : Word}
    (eq : ∀ e, x = some e → val = e.eval eval v r) :
    Agrees v r (a.put d x) {s with regs := s.regs.set d val} := by
  refine ⟨?_,h.slot,h.flags⟩
  intro n e he
  by_cases same : n = d
  · subst n
    simpa [RegFile.set] using eq e (by simpa [Sym.put] using he)
  simpa [RegFile.set,same] using h.reg (n := n) (x := e) (by simpa [Sym.put,same] using he)

theorem Agrees.write (h : Agrees v r a s) {d : Reg} {x : E} {val : Word}
    (eq : val = x.eval eval v r) :
    Agrees v r (a.put d (some x)) {s with regs := s.regs.set d val} :=
  h.put (by intro e he; cases he; exact eq)

theorem Agrees.advance (h : Agrees v r a s) (j : Nat) : Agrees v r a {s with pc := j} :=
  ⟨h.reg,h.slot,h.flags⟩

theorem Agrees.setFlags (h : Agrees v r a s) {cc : Option (Cond → E)} {fl : Flags}
    (eq : ∀ {f}, cc = some f → ∀ c, (f c).eval eval v r = if evalCond c fl then 1 else 0) :
    Agrees v r {a with cc} {s with flags := fl} := ⟨h.reg,h.slot,eq⟩

theorem Agrees.forget (h : Agrees v r a s) (fl : Flags) :
    Agrees v r a.forget {s with flags := fl} := ⟨h.reg,h.slot,by simp [Sym.forget]⟩

theorem Agrees.reset (h : Agrees v r a s) (regs : t.regs = s.regs)
    (keep : ∀ k : Int, 0 ≤ k → t.slots k = s.slots k) : Agrees v r a.reset t := by
  refine ⟨by rw [regs]; exact h.reg,?_,by simp [Sym.reset]⟩
  intro j x hx
  simp [Sym.reset] at hx
  obtain ⟨hj,hx⟩ := hx
  simpa only [slotWord,ite_eq_left hj,keep (8 + 8*↑(j-incoming)) (by omega)] using h.slot hx

theorem Agrees.read (h : Agrees v r a s) {loc : H} {x} (ok : a.read loc = some x) :
    value s loc = x.eval eval v r := by
  cases loc
  · exact h.reg ok
  · exact h.slot ok
  · cases ok; rfl

theorem Agrees.args (h : Agrees v r a s) {ns xs} (ok : List.mapM a.read ns = some xs) :
    xs.map (Term.eval eval v r) = ns.map (value s) := by
  induction ns generalizing xs with
  | nil => simp at ok; simp [ok]
  | cons n ns ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,ys,hy,rfl⟩ := ok
    simp [ih hy,h.read hx]

theorem Agrees.after (h : Agrees v r a s) {k}
    {bound : RetBound} (keep : ∀ n, bound.clobbers n = false → t.regs.get n = s.regs.get n)
    (frame : ∀ j, slotWord t j = slotWord s j) (reply : t.regs.get .rax = r k) :
    Agrees v r (afterCall a k bound) t := by
  refine ⟨?_,fun {j _} hx => (frame j).trans (h.slot hx),by simp [afterCall]⟩
  intro n x hx
  simp only [afterCall] at hx
  split at hx
  · subst n; cases hx; exact reply
  split at hx
  · rename_i hn
    exact (keep n hn).trans (h.reg hx)
  · contradiction

def coldBank (s : MachineState) : Core.ColdFrame.Bank :=
  Cold.bank s

/-- Combine the local callee's return proof with the scalar projection of
    its corresponding ELF instructions. Lane j represents XMM(j+1). -/
theorem Agrees.afterCold (h : Agrees v r a s) {k m elf plan} {b : WireMachProc}
    (file : ProcCorrespondence m elf plan b) (cold : b.result.cold = true)
    (localProc : b.exported = false) (caller : ProcBundle) (mapping : RegionMap)
    (entry : t.entry = s.regs) (clean : returnsCleanly (b.toBundle m) t)
    (reply : t.regs.get .rax = r k) {mem bytes}
    (cert : certifyProgram (b.toBundle m).prog b.cert = true)
    (init : AtInvariant (b.toBundle m) (invoke s mem bytes))
    (run : Cold.Run (b.toBundle m) b.insns (invoke s mem bytes) t)
    (ret : b.insns[t.pc]? = some .ret) :
    Agrees v r (afterCall a k b.result) (resume caller s mapping t) ∧
    ∀ j < Cold.count, coldBank (resume caller s mapping t) j = coldBank s j := by
  obtain ⟨_,_,_,_,_,_,_,valid,_⟩ := file
  have saved := Cold.run_xmm (b := b.toBundle m) cert (valid cold) init rfl run ret
  refine ⟨h.after ?_ (fun _ => rfl) reply,saved⟩
  intro n hn
  change (t.regs.set .rsp (s.regs.get .rsp)).get n = _
  rw [resume_regs clean entry]
  change (if (if b.exported then RetBound.none else b.result).clobbers n then _ else _) = _
  simp [localProc,hn]

theorem choose_ok {f : Cond → E} (h : Agrees v r a s) (hf : a.cc = some f)
    {w c x y u z} (hw : wide w) (hx : a.reg u = some x) (hy : a.reg z = some y) :
    (if evalCond c s.flags then s.regs.write z w (s.regs.get u)
      else s.regs.write z w (s.regs.get z)) =
    s.regs.set z ((choose w c f x y).eval eval v r) := by
  simp only [choose,RegFile.write,h.reg hx,h.reg hy,positive_ok c s.flags]
  cases pol : (positive c).2 <;>
    simp only [Bool.false_eq_true,↓reduceIte,mk_eval,eval,h.flags hf] <;>
    cases evalCond (positive c).1 s.flags <;> rcases hw with rfl | rfl <;> rfl

theorem wide_write {w : Width} (hw : wide w) (x y : Word) :
    writeBits w x y = writeBits w 0 y := by rcases hw with rfl | rfl <;> rfl

theorem zx_write {w : Width} (hw : w = .w8 ∨ w = .w16) (x y : Word) :
    writeBits .w32 x (readBits w y) = readBits w y := by
  rcases hw with rfl | rfl <;> simp [writeBits,readBits,Width.mask64,BitVec.and_assoc]

theorem memArgs_ok {m b j u o} (h : Agrees v r a s) (args : memArgs a m = some (b,j,u,o)) :
    atAddress s m (b.eval eval v r) (j.eval eval v r) u o := by
  simp [memArgs,guard,Option.bind_eq_some_iff] at args
  obtain ⟨⟨hg,hd⟩,n,hn,x,hx,i,hi,eq⟩ := args
  have pos := address_ok v r x i m.width.bytes m.scale m.disp.toNat
  rw [eq] at pos
  unfold atAddress
  rw [pos]
  have disp : BitVec.ofInt 64 m.disp = BitVec.ofNat 64 m.disp.toNat := by
    conv => lhs; rw [← Int.toNat_of_nonneg hd]
    rfl
  cases he : m.index <;> simp [indexArg,he] at hi
  · subst i
    simp [evalMemAddr,hg,hn,he,h.reg hx,zero,Term.eval,disp]
  · simp [evalMemAddr,hg,hn,he,h.reg hx,h.reg hi,disp]

/-- Region accesses and spill slots are separate components of MachineState.
    The safety invariant identifies each initialized qword at its signed
    entry-relative offset. Its value survives *any* region update, even
    one changing every byte in all writable regions at once. -/
theorem private_spill {globals abs env} (hs : Satisfies rid globals s abs env)
    {p : Slot} (hp : p ∈ abs.slots) {j : Nat} (localSlot : j < incoming) (off : p.off = abs.spDelta + 8*j)
    (regions : RegionId → Option Region) :
    MemWF rid globals s.mem ∧ slotWord {s with mem := {s.mem with regions}} j = env p.vid := by
  exact ⟨hs.memWf,by simp [slotWord,ite_eq_right (Nat.not_le.mpr localSlot),hs.spDelta,← off,(hs.slots p hp).1]⟩

theorem Agrees.store (h : Agrees v r a s) (d : Reg) (off : Int)
    (valid : s.mem.spDelta + off < 0) (small : off < 8 * (incoming : Int)) :
    Agrees v r {a with slot := fun j => if (8*j : Int) = off then a.reg d else a.slot j}
      {s with slots := setSlot s.slots (s.mem.spDelta + off) (s.regs.get d)} := by
  refine ⟨h.reg,?_,h.flags⟩
  intro j x hx
  by_cases hj : incoming ≤ j
  · have neq : (8*j : Int) ≠ off := by omega
    have addr : (8 + 8*↑(j-incoming) : Int) ≠ s.mem.spDelta + off := by omega
    simpa [slotWord,hj,setSlot,addr] using h.slot (j := j) (x := x) (by simpa [neq] using hx)
  by_cases eq : (8*j : Int) = off
  · simpa [slotWord,hj,setSlot,eq] using h.reg (n := d) (x := x) (by simpa [eq] using hx)
  simpa [slotWord,hj,setSlot,eq] using h.slot (j := j) (x := x) (by simpa [eq] using hx)

theorem Agrees.reload {d off val} (h : Agrees v r a s) (sp : s.mem.spDelta ≤ 0)
    (ho : 0 ≤ off ∧ off % 8 = 0 ∧ off < 8 * (incoming : Int))
    (loadOK : s.slots (s.mem.spDelta + off) = some val) :
    Agrees v r (a.put d (a.slot (off.toNat / 8)))
      {s with regs := s.regs.set d val, slots := keepSlots s.slots s.mem.spDelta, stackInit := fun k => decide (s.mem.spDelta ≤ k) && s.stackInit k} := by
  have same : Agrees v r a {s with slots := keepSlots s.slots s.mem.spDelta, stackInit := fun k => decide (s.mem.spDelta ≤ k) && s.stackInit k} := by
    refine ⟨h.reg,?_,h.flags⟩
    intro j x hx
    have lo : s.mem.spDelta ≤ 8 + 8*↑(j-incoming) := by omega
    simpa only [slotWord,keepSlots,ite_eq_left lo,
      ite_eq_left (show s.mem.spDelta ≤ s.mem.spDelta + 8*j by omega)] using h.slot hx
  apply same.put
  intro x hx
  have offset : (8 * (↑(off.toNat / 8) : Int)) = off := by omega
  simpa only [slotWord,ite_eq_right (show ¬incoming ≤ off.toNat/8 by omega),offset,loadOK,Option.getD_some] using h.slot hx

theorem Agrees.reply (h : Agrees v r a s) {k d val}
    (reply : (s.regs.set d val).get d = r k) :
    Agrees v r (a.put d (some (.reply k))) {s with regs := s.regs.set d val} :=
  h.write (by simpa [RegFile.set,Term.eval] using reply)

theorem vecArgs_ok {m xs} (h : Agrees v r a s) (args : vecArgs a m = some xs) :
    vecAddress s m (xs.map (Term.eval eval v r)) := by
  simp [vecArgs,guard,Option.bind_eq_some_iff] at args
  obtain ⟨hg,b,hb,x,hx,j,hj,rfl⟩ := args
  cases hi : m.index <;> simp [indexArg,hi] at hj
  · subst j
    simp [vecAddress,evalMemAddr,hg,hb,hi,lit,zero,Term.eval,h.reg hx]
  · simp [vecAddress,evalMemAddr,hg,hb,hi,lit,Term.eval,h.reg hx,h.reg hj]

theorem Agrees.vecSpill (h : Agrees v r a s) {m : VecMem} (frame : m.inFrame s.mem.spDelta) :
    Agrees v r (vecSpill a m) {s with pc := s.pc+1, vecCount := s.vecCount+1, slots := s.vecStoreSlot m} := by
  refine ⟨h.reg,?_,h.flags⟩
  intro j x hx
  simp [X86.Cfg.vecSpill,VecMem.disjoint] at hx
  have old := h.slot hx.2
  simp [VecMem.inFrame] at frame
  simp only [slotWord,MachineState.vecStoreSlot,VecMem.disjoint,decide_eq_true_eq] at old ⊢
  split <;> rename_i hj <;> simp only [hj,↓reduceIte] at old <;> split <;> first | exact old | omega

/-- Active lanes may update regions, and suppressed lanes may zero vector
    bytes. Neither operation can change a scalar home or the flags. -/
theorem Agrees.masked (h : Agrees v r a s) {n wr lane reg k z m j}
    (run : maskedLanes n wr lane reg k z m j s = some t) : Agrees v r a t := by
  induction j generalizing s with
  | zero => cases run; exact h
  | succ j ih =>
    rw [maskedLanes] at run
    dsimp only at run
    split at run
    · split at run <;> refine ih ?_ run <;> exact ⟨h.reg,h.slot,h.flags⟩
    · split at run
      · contradiction
      split at run
      · contradiction
      split at run <;> refine ih ?_ run <;> exact ⟨h.reg,h.slot,h.flags⟩

theorem lift_ok {i req tr pc}
    (h : Agrees v r a s) (base : s.pc = pc)
    (ok : lift a pc i req = some tr) (run : transitions prog rid s i t) :
    Accurate (model prog rid) v r s i t req.1 tr := by
  subst pc
  obtain ⟨fetch,safe,sp,sp',run⟩ := run
  simp only [stepConcrete,fetch,safe,Bool.not_true,Bool.false_eq_true,↓reduceIte] at run
  cases i
  all_goals try solve | simp [lift] at ok
  all_goals dsimp only at run
  case ret | trap => simp [lift] at ok; subst tr; rfl
  case tailCallTable idx scratch base d ts io args =>
    simp [lift, guard, Option.bind_eq_some_iff] at ok
    obtain ⟨⟨_, hn⟩, x, hx, xs, hxs, rfl⟩ := ok
    have hlen : xs.length = req.2 := by
      have hl := congrArg List.length (h.args hxs)
      simp at hl
      exact hl
    simp only [Accurate, model, observe]
    refine ⟨?_, by rw [List.length_map, hlen]; exact hn.2.2.2.2.2.2.2, ?_⟩
    · rw [h.reg hx, Array.getElem?_toList]
    · simp [h.args hxs]
  case callSafe name io args tail bound =>
    cases tail <;> simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hn,xs,hx,rfl⟩ := ok
    split at run
    · contradiction
    split at run
    · contradiction
    cases run
    refine ⟨by simp [model,observe,h.args hx,hn],rfl,fun reply => h.after ?_ (fun _ => rfl) reply⟩
    intro n hn
    simp [hn]
  case jcc c j =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨f,hf,rfl⟩ := ok
    cases run
    refine ⟨trivial,?_,h.advance _⟩
    simp only [model,h.flags hf]
    rw [positive_ok c]
    cases (positive c).2 <;> cases evalCond (positive c).1 s.flags <;> rfl
  case vecPure | maskAlu | vecToMask =>
    simp [lift] at ok
    subst tr; cases run
    exact ⟨trivial,rfl,h.reg,h.slot,h.flags⟩
  case ucomis =>
    simp [lift] at ok
    subst tr; cases run
    refine ⟨rfl,rfl,fun reply => ⟨h.reg,h.slot,?_⟩⟩
    intro f hf c
    cases hf
    simp only [model,response] at reply
    simp only [un,mk_eval,Term.eval,eval,← reply,unpack_ucomis]
  case vecPtest _ mem =>
    cases mem <;> simp [lift] at ok
    subst tr
    simp at run
    subst t
    exact ⟨trivial,rfl,h.reg,h.slot,by simp [Sym.forget]⟩
  case gprToVec =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,rfl⟩ := ok
    split at run
    · contradiction
    cases run
    exact ⟨⟨rfl,h.reg hx⟩,rfl,fun _ => ⟨h.reg,h.slot,h.flags⟩⟩
  case vecToGpr =>
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,rfl⟩ := ok
    split at run
    · contradiction
    cases run
    refine ⟨rfl,rfl,fun reply => ?_⟩
    exact ⟨((h.advance _).reply reply).reg,h.slot,h.flags⟩
  case bzhi =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,y,hy,rfl⟩ := ok
    split at run
    · contradiction
    cases run
    refine ⟨trivial,rfl,((h.advance _).forget _).write ?_⟩
    simp only [bin,mk_eval,h.reg hx,h.reg hy]; rfl
  case kmovFromGpr =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,rfl⟩ := ok
    cases run
    exact ⟨⟨rfl,h.reg hx⟩,rfl,fun _ => ⟨h.reg,h.slot,h.flags⟩⟩
  case kmovToGpr =>
    simp [lift] at ok
    subst tr
    split at run
    · contradiction
    cases run
    refine ⟨rfl,rfl,fun reply => ?_⟩
    exact ⟨((h.advance _).reply reply).reg,h.slot,h.flags⟩
  case vecLoad aligned m =>
    split at run
    · cases run
      by_cases stack : m.stack = true <;> simp [lift,stack,Option.bind_eq_some_iff] at ok
      · subst tr; exact ⟨stack,rfl,h.reg,h.slot,h.flags⟩
      obtain ⟨xs,hx,rfl⟩ := ok
      exact ⟨⟨rfl,vecArgs_ok h hx⟩,rfl,fun _ => ⟨h.reg,h.slot,h.flags⟩⟩
    · contradiction
  case vecStore aligned m =>
    split at run
    · rename_i stack
      simp [lift,stack] at ok
      subst tr
      split at run
      · rename_i frame
        cases run
        exact ⟨stack,rfl,h.vecSpill (Bool.and_eq_true_iff.mp frame).1⟩
      · contradiction
    · rename_i stack
      simp [lift,stack,Option.bind_eq_some_iff] at ok
      obtain ⟨xs,hx,rfl⟩ := ok
      split at run
      · contradiction
      split at run
      · contradiction
      cases run
      exact ⟨⟨rfl,vecArgs_ok h hx⟩,rfl,fun _ => ⟨h.reg,h.slot,h.flags⟩⟩
  case maskedMove =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨xs,hx,rfl⟩ := ok
    split at run
    · contradiction
    rename_i u hu
    cases run
    exact ⟨⟨rfl,vecArgs_ok h hx⟩,rfl,fun _ => (h.masked hu).advance _⟩
  case jmp | nop =>
    simp [lift] at ok; subst tr; cases run; exact ⟨trivial,rfl,h.advance _⟩
  case jmpTable idx scratch base d ts =>
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,x,hx,rfl⟩ := ok
    have hidx : s.regs.get idx = x.eval eval v r := h.reg hx
    split at run
    · rename_i hk
      cases run
      have hpc : ts.toList[(x.eval eval v r).toNat]? = some ts[(s.regs.get idx).toNat] := by
        rw [← hidx, Array.getElem?_toList, Array.getElem?_eq_getElem hk]
      refine ⟨trivial, ?_, ?_⟩
      · refine ⟨?_, h.slot, by simp [Sym.forget, Sym.put]⟩
        intro n e he
        simp only [Sym.put, Sym.forget] at he
        split at he
        · contradiction
        split at he
        · contradiction
        rename_i hnb hns
        simpa [RegFile.set, hnb, hns] using h.reg he
      · simp [model, hpc]
    · rename_i hk
      cases run
      have hpc : ts.toList[(x.eval eval v r).toNat]? = none := by
        rw [← hidx, Array.getElem?_toList, Array.getElem?_eq_none (Nat.le_of_not_lt hk)]
      refine ⟨trivial, ?_, ?_⟩
      · refine ⟨?_, h.slot, by simp [Sym.forget, Sym.put]⟩
        intro n e he
        simp only [Sym.put, Sym.forget] at he
        split at he
        · contradiction
        split at he
        · contradiction
        exact h.reg he
      · simp [model, hpc]
  case adjRsp delta =>
    simp [lift] at ok; subst tr; cases run
    refine ⟨trivial,rfl,h.reset rfl ?_⟩
    dsimp at sp'
    intro k hk
    exact ite_eq_left (show max (s.mem.spDelta + delta) s.mem.spDelta ≤ k by omega)
  case stackStore d off push =>
    cases push <;> simp only [Bool.false_eq_true,↓reduceIte] at run <;>
      split at run <;> try contradiction
    all_goals cases run <;> simp [lift,guard,Option.bind_eq_some_iff] at ok
    · obtain ⟨ho,rfl⟩ := ok
      refine ⟨trivial,rfl,(h.advance _).store d off ?_ ho.2.2⟩
      simp_all only [Bool.or_eq_true,decide_eq_true_eq,not_or]
      omega
    · subst tr
      refine ⟨trivial,rfl,h.reset rfl ?_⟩
      intro k hk
      simp_all only [Bool.or_eq_true,decide_eq_true_eq,not_or]
      simp [setSlot,show k ≠ s.mem.spDelta - 8 + off by omega]
  case stackLoad d off pop =>
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨ho,rfl⟩ := ok
    split at run
    · contradiction
    split at run
    · contradiction
    rename_i val loaded
    cases run
    cases pop
    · exact ⟨trivial,rfl,(h.advance _).reload sp ho loaded⟩
    · refine ⟨trivial,rfl,(h.put (x := none) (d := d) (val := val) (by simp)).reset rfl ?_⟩
      intro k hk
      dsimp at sp'
      exact ite_eq_left (show s.mem.spDelta + 8 ≤ k by omega)
  case callerStackLoad w d off =>
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨hoff,hw⟩,rfl⟩ := ok
    split at run
    · contradiction
    split at run
    · contradiction
    rename_i val loaded
    cases run
    refine ⟨trivial,rfl,(h.advance _).put ?_⟩
    have arg {x} (hx : a.slot (incoming + off.toNat/8) = some x) : val = x.eval eval v r := by
      have addr : (8 * (↑(off.toNat/8) : Int)) = off.toNat := by omega
      simpa only [slotWord,ite_eq_left (Nat.le_add_right incoming _),
        Nat.add_sub_cancel_left,addr,loaded,Option.getD_some] using h.slot hx
    intro e he
    rcases hw with rfl | rfl
    · simp at he
      obtain ⟨x,hx,rfl⟩ := he
      simp only [un,mk_eval,eval,← arg hx]; rfl
    · exact arg he
  case storeReg w m src =>
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hw,b,j,u,o,ha,x,hx,rfl⟩ := ok
    split at run
    · contradiction
    cases run
    exact ⟨⟨hw.symm ▸ rfl,hw,memArgs_ok h ha,by rw [h.reg hx]; rfl⟩,rfl,fun _ => ⟨h.reg,h.slot,h.flags⟩⟩
  case cmpReg | cmpImm | testReg =>
    cases run
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    first
    | obtain ⟨x,hx,y,hy,rfl⟩ := ok
      refine ⟨trivial,rfl,h.reg,h.slot,?_⟩
      intro f hf c; cases hf; simp only [bin,mk_eval,h.reg hx,h.reg hy]; rfl
    | obtain ⟨x,hx,rfl⟩ := ok
      refine ⟨trivial,rfl,h.reg,h.slot,?_⟩
      intro f hf c; cases hf; simp only [bin,mk_eval,h.reg hx]; rfl
    | obtain ⟨rfl,x,hx,rfl⟩ := ok
      refine ⟨trivial,rfl,h.reg,h.slot,?_⟩
      intro f hf c; cases hf; simp only [bin,mk_eval,test_eq,h.reg hx]; rfl
  case divU | divS =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := ok
    split at run
    · contradiction
    rename_i q rem result
    cases run
    refine ⟨trivial,rfl,(((h.advance _).forget _).write ?_).write ?_⟩
    all_goals simp only [mk_eval,eval,divide,← h.reg hx,← h.reg hy,← h.reg hz] <;> simp [result]
  case mul w src =>
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hw,x,hx,y,hy,rfl⟩ := ok
    rcases hw with rfl | rfl <;> cases run
    all_goals refine ⟨trivial,rfl,(((h.advance _).setFlags ?_).write ?_).put ?_⟩
    all_goals first
      | (intro f hf c; cases hf; simp only [bin,mk_eval,h.reg hx,h.reg hy]; rfl)
      | (simp [bin,eval,writeBits,h.reg hx,h.reg hy,full,Width.bits])
  case cqo =>
    cases run
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,rfl⟩ := ok
    refine ⟨trivial,rfl,(h.advance _).write ?_⟩
    simp only [un,mk_eval,h.reg hx]; rfl
  all_goals split at run <;> try contradiction
  all_goals rename_i notRsp
  case loadMem | movzxMem =>
    simp [lift,load,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,b,j,u,o,ha,rfl⟩ := ok
    split at run
    · contradiction
    cases run
    exact ⟨⟨rfl,memArgs_ok h ha⟩,rfl,fun reply => (h.advance _).reply reply⟩
  case movsxMem w _ _ =>
    cases w <;> simp [lift,load,Option.bind_eq_some_iff] at ok
    obtain ⟨b,j,u,o,ha,rfl⟩ := ok
    split at run
    · contradiction
    cases run
    exact ⟨⟨rfl,memArgs_ok h ha⟩,rfl,fun reply => (h.advance _).reply reply⟩
  case lea w _ _ =>
    cases w <;> simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨gid,hg,⟨hi,hd⟩,rfl⟩ := ok
    cases run
    exact ⟨⟨gid,hg,rfl,hi,hd⟩,rfl,fun reply => (h.advance _).reply reply⟩
  case count op d src =>
    cases src <;> simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hw,x,hx,rfl⟩ := ok
    simp only [readScalar] at run
    split at run
    · contradiction
    cases run
    refine ⟨trivial,rfl,((h.advance _).forget _).write ?_⟩
    simp only [un,mk_eval,eval,h.reg hx,ScalarSrc.width,wide_write hw]
  all_goals cases run
  case movReg w _ _ =>
    cases w <;> simp [lift] at ok
    · subst tr
      refine ⟨trivial,rfl,(h.advance _).put ?_⟩
      intro e he
      obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp he
      simp only [un,mk_eval,h.reg hx]; rfl
    · subst tr; exact ⟨trivial,rfl,(h.advance _).put (fun _ hx => h.reg hx)⟩
  case movImm =>
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hw,rfl⟩ := ok
    exact ⟨trivial,rfl,(h.advance _).write (wide_write hw _ _)⟩
  case movzxReg w sw _ _ =>
    cases w <;> simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hw,x,hx,rfl⟩ := ok
    refine ⟨trivial,rfl,(h.advance _).write ?_⟩
    simp only [un,mk_eval,eval,h.reg hx,zx_write (w := sw) (by grind)]
  case movsxReg w _ _ _ =>
    cases w <;> simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,rfl⟩ := ok
    refine ⟨trivial,rfl,(h.advance _).write ?_⟩
    simp only [un,mk_eval,h.reg hx]; rfl
  case cmovReg c _ _ _ =>
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hw,f,hf,x,hx,y,hy,rfl⟩ := ok
    rw [choose_ok (c := c) h hf hw hx hy]
    exact ⟨trivial,rfl,(h.advance _).write rfl⟩
  case aluReg op w d src =>
    by_cases eq : op = .xor ∧ d = src ∧ w = .w32
    · obtain ⟨rfl,rfl,rfl⟩ := eq
      simp [lift] at ok; subst tr
      refine ⟨trivial,rfl,((h.advance _).forget _).write ?_⟩
      simp [evalAlu,writeBits,zero,Term.eval]
    simp [lift,Option.bind_eq_some_iff,show ¬((op = .xor ∧ d = src) ∧ w = .w32) by grind] at ok
    obtain ⟨x,hx,y,hy,rfl⟩ := ok
    refine ⟨trivial,rfl,((h.advance _).setFlags ?_).write ?_⟩
    · intro f hf c
      cases op <;> simp at hf <;> subst f <;> simp only [bin,mk_eval,h.reg hx,h.reg hy] <;> rfl
    simp only [regAlu_eval,h.reg hx,h.reg hy]
  case setcc =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨f,hf,rfl⟩ := ok
    exact ⟨trivial,rfl,(h.advance _).write (h.flags hf _).symm⟩
  case adcReg =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,y,hy,f,hf,rfl⟩ := ok
    have hc : ((f .ltU).eval eval v r != 0) = s.flags.cf := by
      rw [h.flags hf]; cases hh : s.flags.cf <;> simp [evalCond,hh]
    refine ⟨trivial,rfl,((h.advance _).setFlags ?_).write ?_⟩
    · intro g hg c; cases hg; simp only [mk_eval,eval,h.reg hx,h.reg hy,hc]
    simp only [mk_eval,eval,h.reg hx,h.reg hy,hc]
  case imulReg =>
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hw,x,hx,y,hy,rfl⟩ := ok
    refine ⟨trivial,rfl,((h.advance _).setFlags ?_).write ?_⟩
    · intro f hf c; cases hf; simp only [bin,mk_eval,h.reg hx,h.reg hy]; rfl
    simp only [bin,mk_eval,eval,wide_write hw,h.reg hx,h.reg hy]
  case imulImm =>
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hw,x,hx,rfl⟩ := ok
    refine ⟨trivial,rfl,((h.advance _).forget _).write ?_⟩
    simp only [bin,mk_eval,eval,wide_write hw,h.reg hx,lit,Term.eval]
  case neg =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,rfl⟩ := ok
    refine ⟨trivial,rfl,((h.advance _).setFlags ?_).write ?_⟩
    · intro f hf c; cases hf; simp only [bin,mk_eval,h.reg hx]; rfl
    simp only [un,mk_eval,h.reg hx]; rfl
  case aluImm =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,rfl⟩ := ok
    refine ⟨trivial,rfl,((h.advance _).forget _).write ?_⟩
    simp only [bin,mk_eval,h.reg hx]; rfl
  case unary64 d rot =>
    cases rot <;> simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,rfl⟩ := ok
    refine ⟨trivial,rfl,(h.advance _).write ?_⟩
    simp only [un,mk_eval,h.reg hx]; rfl
  case bswap =>
    simp [lift,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hw,x,hx,rfl⟩ := ok
    refine ⟨trivial,rfl,(h.advance _).write ?_⟩
    simp only [un,mk_eval,eval,wide_write hw,h.reg hx]
  case shlx | shrx | sarx =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,y,hy,rfl⟩ := ok
    refine ⟨trivial,rfl,(h.advance _).write ?_⟩
    simp only [bin,mk_eval,h.reg hx,h.reg hy]; rfl

theorem sound (prog : Array Insn) (rid : Nat) : Sound (model prog rid) where
  branch := branch_ok
  switch := by intro v r x d cs _; simp [model]
  seed := seed_ok
  read := by
    intro v r a s h x ha ok
    change Agrees v r a s at ha
    exact ha.read ok
  step := lift_ok


/-- Scalar FP housekeeping can be inserted by allocation. All packed
arithmetic, mask extractions, and non-stack packed moves need source rows. -/
def packed : MachInsn → Bool
  | .vecPure (.sse ..) => false
  | .vecPure (.rrr o ..) => match o with
    | .vaddss | .vsubss | .vmulss | .vminss | .vmaxss | .vdivss | .vmovss | .vmovsd => false
    | _ => true
  | .vecPure .. | .vecAluMem .. | .vecLoadMasked .. | .vecStoreMasked ..
  | .vecToMask .. | .vecCmpMask .. | .maskAlu .. => true
  | .vecLoad o _ _ m => !m.toMem.stack && !(o matches .movss | .movsd | .vmovss | .vmovsd)
  | .vecStore o _ _ m => !m.toMem.stack && !(o matches .movss | .movsd | .vmovss | .vmovsd)
  | .vecToGpr .vpmovmskb .. => true
  | _ => false

def checkFp (code : Array MachInsn) (lo hi : Nat) (rows : Core.ScalarFp.Rows) :=
  Core.ScalarFp.check Mach.fpRow code lo hi rows

theorem checked_fp {code lo hi rows} (ok : checkFp code lo hi rows = true)
    {pc row} (h : (pc,row) ∈ rows) :
    ∃ i, code[pc]? = some i ∧ Mach.fpRow i = some row ∧
      ∀ bank, (Mach.fpRow i).map (·.eval Core.Ieee754.x86SseProfile bank) =
        some (row.eval Core.Ieee754.x86SseProfile bank) := by
  obtain ⟨i,hi,eq⟩ := Core.ScalarFp.checked ok h
  exact ⟨i,hi,eq,fun _ => by rw [eq]; rfl⟩

theorem checked_fp_result {code lo hi rows} (ok : checkFp code lo hi rows = true)
    {pc row} (h : (pc,row) ∈ rows) (s : MachineState) (rid : Nat) :
    ∃ i, code[pc]? = some i ∧ i.scalarResult s rid = some (Mach.fpResult s.vregs i row) := by
  obtain ⟨i,hi,eq,_⟩ := checked_fp ok h
  exact ⟨i,hi,by simp [MachInsn.scalarResult,eq]⟩

abbrev LaneRows := List (Nat × Mach.SimdRow)

def checkLanes (code : Array MachInsn) (rows : LaneRows) :=
  Core.Simd.checkRows MachInsn.simdRow packed code 0 code.size rows

/-- Equality of open operations, for arbitrary previous vector registers,
mask registers, incoming memory bytes and GPR values. An opaque result
remains opaque, including its operation identity and all operands. -/
theorem checkLanes_sound {code rows} (ok : checkLanes code rows = true)
    {pc row} (h : (pc,row) ∈ rows) :
    ∃ i, code[pc]? = some i ∧ i.simdRow = some row ∧
      ∀ bank masks mem x, (i.simdRow.bind (·.eval bank masks mem x)) = row.eval bank masks mem x := by
  obtain ⟨i,hi,eq⟩ := Core.Simd.checkRows_at ok h
  exact ⟨i,hi,eq,by intros; rw [eq]; rfl⟩

/-- Connect a source result to the executable machine's actual oracle
entry. The separate safety theorem covers every possible oracle. -/
theorem checked_oracle {code rows} (ok : checkLanes code rows = true)
    (s : MachineState) (rid : Nat) {row result i} (h : (s.pc,row) ∈ rows)
    (hi : code[s.pc]? = some i) (value : row.resolve i s rid = some result) :
    (scalarOracle code s rid).vecOracle s.vecCount = i.commitVector s.vregs result := by
  obtain ⟨j,hj,eq,_⟩ := checkLanes_sound ok h
  rw [hi] at hj
  cases hj
  have hr : i.integerResult s rid = some result := by
    unfold MachInsn.integerResult
    rw [eq]
    exact value
  simp [scalarOracle,hi,hr]

private theorem pure_projection {i : MachInsn} {name d a b}
    (eq : i.simdRow = some ⟨.pure,name,[d,a,b],0,false⟩) :
    ∃ op, i = .vecPure op ∧ i.toInsn = .vecPure := by
  cases i <;> simp only [MachInsn.simdRow,Option.some.injEq,Mach.SimdRow.mk.injEq] at eq <;>
    try contradiction
  all_goals try simp at eq
  case maskAlu => have h := eq.2.1; split at h <;> simp at h
  case vecPure op =>
    refine ⟨op,rfl,?_⟩
    cases op <;> first | rfl | simp [Mach.VecPureOp.row] at eq

/-- The actual successor of the executable machine has exactly the IR
result in each active lane. In particular this holds with d = a or d = b.
No hypotheses on the contents of the incoming vector bank. -/
theorem checked_binary_lane {code rows} (ok : checkLanes code rows = true)
    (s : MachineState) (rid : Nat) {name w} {d a b : Fin 32}
    (h : (s.pc,⟨.pure,name,[(d.val,w),(a.val,w),(b.val,w)],0,false⟩) ∈ rows)
    (hw : w ≠ 0) {l op} (bin : Mach.SimdRow.bin name = some (l,op))
    {t} (run : stepScalar code s rid = .next t)
    {j} (hj : j < Core.Simd.count (Mach.SimdRow.width w) l) :
    Core.Simd.lane l (t.vregs d) j =
      op.scalar (Core.Simd.lane l (s.vregs a) j) (Core.Simd.lane l (s.vregs b) j) := by
  obtain ⟨i,hi,eq,_⟩ := checkLanes_sound ok h
  obtain ⟨v,rfl,proj⟩ := pure_projection eq
  let result := Core.Simd.binary (Mach.SimdRow.width w) l op (s.vregs a) (s.vregs b)
  let out : VecResult := {bank := fun i => if i.val == d.val then result else s.vregs i}
  have hval : (scalarOracle code s rid).vecOracle s.vecCount = (MachInsn.vecPure v).commitVector s.vregs out := by
    apply checked_oracle ok s rid h hi
    simp [Mach.SimdRow.resolve,Mach.SimdRow.eval,bin,hw,guard,
      Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt,out,result]
  have pc : (scalarOracle code s rid).pc = s.pc := rfl
  have hit : (code.map (·.toInsn))[(scalarOracle code s rid).pc]? = some .vecPure := by
    rw [pc,Array.getElem?_map,hi,Option.map_some,proj]
  simp only [stepScalar,stepConcrete,hit,Insn.stackSafe,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte,StepResult.next.injEq] at run
  subst t
  change Core.Simd.lane l (((scalarOracle code s rid).vecOracle s.vecCount).bank d) j = _
  rw [hval]
  have dst : (MachInsn.vecPure v).vectorDst = some d := by
    cases v <;> simp [MachInsn.simdRow,Mach.VecPureOp.row,Mach.VecOperand.arg] at eq
    all_goals simp [MachInsn.vectorDst,Fin.ext_iff,eq]
  simp only [MachInsn.commitVector,dst,out,beq_self_eq_true,↓reduceIte]
  exact Core.Simd.lane_binary _ _ _ _ _ hj

end X86.Cfg
open X86.Cfg

def checkX86CfgTv (ir : Proc) (code : Array Insn) (h : Cert) (maxRid := 16) : Bool :=
  h.start == 0 && h.stop == code.size && checkCfgTv (model code maxRid) ir code h

/-- The ELF symbol, instructions and relocations are those of b.insns.
    Use exactly their safety projection (including real call names and return
    bounds), for every entry register file and any number of CFG visits. -/
theorem x86_checkObject_cfg_tv_sound {p m elf} {b : WireMachProc} {ir h}
    (file : ObjectCorrespondence p m elf) (member : b ∈ m.procs)
    (tv : checkX86CfgTv ir (b.toBundle m).prog h b.cert.maxRid = true) :
    (∃ t, Elf.plan p m (Elf.parts m) = some t ∧ ProcCorrespondence m elf t b) ∧
    ∀ n v (s : MachineState), s.pc = 0 →
      (∀ arg ∈ ir.params.zip (passed ir.params.length), value s arg.2 = v arg.1) →
      Simulates (model (b.toBundle m).prog b.cert.maxRid) ir (b.toBundle m).prog h n 0 v s := by
  obtain ⟨t,plan,_,_,_,_,_,_,⟨procs,_⟩,_⟩ := file
  refine ⟨⟨t,plan,procs b member⟩,?_⟩
  intro n v s pc args
  obtain ⟨bounds,ok⟩ := Bool.and_eq_true_iff.mp tv
  apply cfgTv_simulation _ (sound _ _) ok
  unfold checkCfgTv at ok
  have entry := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).1
  split at entry
  · contradiction
  rename_i cut hc
  simp [model] at entry
  obtain ⟨start,_,live⟩ := entry
  refine ⟨cut,hc,?_,?_⟩
  · exact pc.trans ((beq_iff_eq.mp (Bool.and_eq_true_iff.mp bounds).1).symm.trans start.symm)
  intro arg ha
  rw [← live] at ha
  exact args arg ha

end MallowCert
