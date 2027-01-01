import MallowCert.Lang
import MallowCert.X86.Sound

/-! Translation validation for bounded SysV procedures. The two evaluators share
    word operations, never locations or register allocation decisions. -/
namespace MallowCert.Tv
open Lang

abbrev Word := BitVec 64
abbrev Regions := RegionId → Option Region

/-- Address-independent inputs to a value graph. Offsets are in bytes. -/
structure Env where
  arg : Nat → Word
  field : Fin 256 → Nat → Width → Word := fun _ _ _ => 0
  table : Nat → Width → Word → Word := fun _ _ _ => 0
  base : Nat → Word := fun _ => 0

instance : CoeFun Env (fun _ => Nat → Word) := ⟨Env.arg⟩

def readAt (rs : Regions) (n : Nat) (addr : Word) (w : Width) : Word :=
  match findValidRegion ⟨rs,0⟩ addr w.bytes false n with
  | none => 0
  | some (_,r) => loadBytesFromRegion r (addr.toNat - r.base.toNat) w.bytes

def globalBase (rs : Regions) (id : Nat) : Word :=
  match rs id with | some r => r.base | none => 0

def inputs (args : Nat → Word) (rs : Regions) (n : Nat) : Env where
  arg := args
  field := fun i off w => readAt rs n (args i + BitVec.ofNat 64 off) w
  base := globalBase rs
  table := fun id w off => readAt rs n (globalBase rs id + off) w

/-- Keep the language schema unchanged. Only TV adds an unsigned high product. -/
inductive TvBinOp where
  | scalar (op : ConstBinOp)
  | mulhi
  deriving Inhabited, DecidableEq, Repr

namespace TvBinOp
instance : Coe ConstBinOp TvBinOp := ⟨scalar⟩
@[match_pattern] abbrev add := scalar .add
@[match_pattern] abbrev sub := scalar .sub
@[match_pattern] abbrev mul := scalar .mul
@[match_pattern] abbrev div := scalar .div
@[match_pattern] abbrev rem := scalar .rem
@[match_pattern] abbrev bitAnd := scalar .bitAnd
@[match_pattern] abbrev bitOr := scalar .bitOr
@[match_pattern] abbrev bitXor := scalar .bitXor
@[match_pattern] abbrev shl := scalar .shl
@[match_pattern] abbrev shr := scalar .shr
@[match_pattern] abbrev sar := scalar .sar
@[match_pattern] abbrev min := scalar .min
@[match_pattern] abbrev max := scalar .max
@[match_pattern] abbrev eq := scalar .eq
@[match_pattern] abbrev ne := scalar .ne
@[match_pattern] abbrev lt := scalar .lt
@[match_pattern] abbrev le := scalar .le
@[match_pattern] abbrev gt := scalar .gt
@[match_pattern] abbrev ge := scalar .ge
@[match_pattern] abbrev and := scalar .and
@[match_pattern] abbrev or := scalar .or
end TvBinOp

def mulhi (a b : Word) : Word := BitVec.ofNat 64 (a.toNat * b.toNat / 2^64)

theorem mulhi_product (x y : Word) :
    (mulhi x y).toNat * 2^64 + (x * y).toNat = x.toNat * y.toNat := by
  have h : x.toNat * y.toNat < 2^64 * 2^64 :=
    Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
  rw [mulhi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide)).mpr h),
    BitVec.toNat_mul, Nat.mul_comm]
  exact Nat.div_add_mod _ _

/-- MUL reads both operands before modifying either RDX or RAX. -/
theorem mul64_step {prog : Array Insn} {s t : MachineState} {n : Nat} {r : Reg}
    (fetch : prog[s.pc]? = some (.mul .w64 r)) (step : stepConcrete prog s n = .next t) :
    let a := s.regs.get .rax
    let b := s.regs.get r
    let lo := t.regs.get .rax
    let hi := t.regs.get .rdx
    lo = a * b ∧ hi = mulhi a b ∧ hi.toNat * 2^64 + lo.toNat = a.toNat * b.toNat := by
  unfold stepConcrete at step
  rw [fetch] at step
  dsimp only at step
  split at step <;> try contradiction
  cases step
  simp only [RegFile.write, RegFile.set, writeBits, readBits_w64, Width.bits,
    Nat.shiftRight_eq_div_pow]
  exact ⟨rfl,rfl,mulhi_product _ _⟩

@[simp] def evalTvBin (op : TvBinOp) (w : Width) (sg : Signedness) (x y : Word) : Option UInt64 :=
  match op with
  | .scalar op => evalConstBinOp op ⟨x⟩ ⟨y⟩ w.bits sg false
  | .mulhi => if w = .w64 ∧ sg = .unsigned then some ⟨mulhi x y⟩ else none

def wordOp (op : TvBinOp) (w : Width) (sg : Signedness) (x y : Word) : Word :=
  ((evalTvBin op w sg x y).getD 0).toBitVec

def truth (p : Bool) : Word := if p then 1 else 0

deriving instance Ord for Width, Signedness, ConstBinOp, TvBinOp, Cond

inductive SymExpr where
  | const (v : Word)
  | param (idx : Nat)
  | zext (w : Width) (x : SymExpr)
  | sext (w : Width) (x : SymExpr)
  | bitNot (x : SymExpr)
  | bin (op : TvBinOp) (w : Width) (sg : Signedness) (a b : SymExpr)
  | cmp (cc : Cond) (w : Width) (a b : SymExpr)
  | ite (c t f : SymExpr)
  | mulHigh (w : Width) (a b : SymExpr)
  | high (w : Width) (x : SymExpr)
  | partialWrite (w : Width) (old x : SymExpr)
  | memRead (param : Fin 256) (off : Nat) (w : Width)
  | globalAddr (id : Nat)
  | lutRead (id : Nat) (w : Width) (byteOff : SymExpr)
  deriving DecidableEq, Repr, Inhabited, Ord

def highWord (w : Width) (x : Word) : Word :=
  match w with
  | .w32 => if (x &&& 0x80000000#64) != 0#64 then 0xFFFFFFFF#64 else 0#64
  | _ => if (x &&& 0x8000000000000000#64) != 0#64 then 0xFFFFFFFFFFFFFFFF#64 else 0#64

def SymExpr.eval (ρ : Env) : SymExpr → Word
  | .const x => x
  | .param i => ρ i
  | .zext w a => readBits w (a.eval ρ)
  | .sext w a => signExtendBits w (a.eval ρ)
  | .bitNot a => ~~~(a.eval ρ)
  | .bin op w s a b => wordOp op w s (a.eval ρ) (b.eval ρ)
  | .cmp cc w a b => truth (evalCond cc (cmpFlags w (a.eval ρ) (b.eval ρ)))
  | .ite c t f => if c.eval ρ != 0 then t.eval ρ else f.eval ρ
  | .mulHigh w a b =>
    let prod := (readBits w (a.eval ρ)).toNat * (readBits w (b.eval ρ)).toNat
    BitVec.ofNat 64 (prod >>> w.bits)
  | .high w a => highWord w (a.eval ρ)
  | .partialWrite w old a => writeBits w (old.eval ρ) (a.eval ρ)
  | .memRead i off w => ρ.field i off w
  | .globalAddr id => ρ.base id
  | .lutRead id w off => ρ.table id w (off.eval ρ)

def aluOp : AluOp → TvBinOp
  | .add => .add | .sub => .sub | .and => .bitAnd | .or => .bitOr
  | .xor => .bitXor | .shl => .shl | .shr => .shr | .sar => .sar

set_option maxHeartbeats 4000000
theorem alu_eq (op : AluOp) (w : Width) (x y : Word) (hw : w = .w32 ∨ w = .w64) :
    evalAlu op w x y = wordOp (aluOp op) w .unsigned x y := by
  rcases hw with rfl | rfl <;> cases op <;> try rfl
  all_goals simp [-BitVec.toNat_and, wordOp, evalConstBinOp, aluOp, Width.bits, validWidth, scalarMask,
    evalAlu, readBits, writeBits, Width.mask64, shiftWord, maskShiftCount, signExtendWord]
  all_goals try split
  all_goals try rw [show ∀ z : Word, z.toNat % 32 = (z &&& 31#64).toNat from fun z => (Nat.and_two_pow_sub_one_eq_mod z.toNat 5).symm]
  all_goals try rw [show ∀ z : Word, z.toNat % 64 = (z &&& 63#64).toNat from fun z => (Nat.and_two_pow_sub_one_eq_mod z.toNat 6).symm]
  all_goals bv_decide

theorem mul_eq (w : Width) (x y : Word) (hw : w = .w32 ∨ w = .w64) :
    writeBits w x (readBits w x * readBits w y) = wordOp .mul w .unsigned x y := by
  rcases hw with rfl | rfl <;> try rfl
  simp [wordOp, evalConstBinOp, Width.bits, validWidth, scalarMask,
    readBits, writeBits, Width.mask64]

  bv_decide

def ccOf (op : TvBinOp) (s : Signedness) : Cond :=
  match op with
  | .eq => .eq | .ne => .ne
  | .lt => if s = .signed then .ltS else .ltU
  | .le => if s = .signed then .leS else .leU
  | .gt => if s = .signed then .gtS else .gtU
  | _ => if s = .signed then .geS else .geU

def comparison : TvBinOp → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

theorem cmp_eq (op : TvBinOp) (s : Signedness) (x y : Word) (h : comparison op) :
    truth (evalCond (ccOf op s) (cmpFlags .w64 x y)) = wordOp op .w64 s x y := by
  cases op <;> try contradiction
  rename_i op; cases op <;> try contradiction
  all_goals cases s <;> simp [wordOp, evalConstBinOp, Width.bits, validWidth, scalarMask, lessWord,
    signExtendWord, truthWord, truth, ccOf, evalCond, cmpFlags, readBits, Width.mask64, Width.signBit,
    -BitVec.toNat_and, ← BitVec.lt_def] <;> bv_decide

def mkZext (w : Width) (a : SymExpr) : SymExpr :=
  if w = .w64 then a else
  match a with
  | .const v => .const (readBits w v)
  | .zext v x => if v.bits ≤ w.bits then a else .zext w x
  | .bin _ v .. => if v.bits ≤ w.bits then a else .zext w a
  | .cmp .. => a
  | _ => .zext w a

theorem word_mask (op : TvBinOp) (w : Width) (s : Signedness) (x y : Word) :
    readBits w (wordOp op w s x y) = wordOp op w s x y := by
  cases op with
  | mulhi =>
    cases w <;> cases s <;> simp [wordOp, readBits, Width.mask64] <;> bv_decide
  | scalar op =>
    simp only [wordOp, evalTvBin]
    cases h : evalConstBinOp op ⟨x⟩ ⟨y⟩ w.bits s false with
    | none => simp [readBits]
    | some v =>
      have hm := evalConstBinOp_masked op ⟨x⟩ ⟨y⟩ w.bits s false v h
      cases w <;> simp [readBits, Width.mask64, Width.bits, scalarMask] at * <;> bv_decide

@[simp] theorem eval_zext (ρ : Env) (w : Width) (a : SymExpr) :
    (mkZext w a).eval ρ = readBits w (a.eval ρ) := by
  unfold mkZext
  split
  · subst w; simp [readBits, Width.mask64]; bv_decide
  cases a <;> simp [SymExpr.eval]
  · split <;> rename_i v _ _ <;> cases v <;> cases w <;>
      simp_all [SymExpr.eval, Width.bits, readBits, Width.mask64] <;> bv_decide
  · split
    · rename_i op v s x y h
      have e := word_mask op v s (x.eval ρ) (y.eval ρ)
      cases w <;> cases v <;> simp [SymExpr.eval, Width.bits, readBits, Width.mask64] at * <;> bv_decide
    · rfl
  · unfold truth; split <;> cases w <;> decide

def mkSext (w : Width) (a : SymExpr) : SymExpr :=
  if w = .w64 then a else
  match a with
  | .const v => .const (signExtendBits w v)
  | .sext v _ => if v.bits ≤ w.bits then a else .sext w a
  | _ => .sext w a

@[simp] theorem eval_sext (ρ : Env) (w : Width) (a : SymExpr) :
    (mkSext w a).eval ρ = signExtendBits w (a.eval ρ) := by
  unfold mkSext
  split
  · subst w; rfl
  cases a <;> simp [SymExpr.eval]
  split
  · rename_i v _ h
    cases v <;> cases w <;> simp [SymExpr.eval, Width.bits, signExtendBits] at * <;> bv_decide
  · rfl

/-- Canonicalize each complementary pair to a single predicate. -/
def positive : Cond → Cond × Bool
  | .ne => (.eq,true) | .geU => (.ltU,true) | .leU => (.gtU,true)
  | .geS => (.ltS,true) | .leS => (.gtS,true) | .notSign => (.sign,true)
  | c => (c,false)

def mkIte (c t f : SymExpr) : SymExpr :=
  if t = f then t else
  match c with
  | .const v => if v != 0 then t else f
  | .cmp cc w a b =>
    let p := positive cc
    if p.2 then .ite (.cmp p.1 w a b) f t else .ite c t f
  | _ => .ite c t f

@[simp] theorem eval_ite (ρ : Env) (c t f : SymExpr) :
    (mkIte c t f).eval ρ = if c.eval ρ != 0 then t.eval ρ else f.eval ρ := by
  unfold mkIte
  split
  · subst f; simp
  cases c <;> try rfl
  · simp [SymExpr.eval]; split <;> rfl
  · rename_i cc w a b
    cases cc <;> simp [positive, SymExpr.eval, truth, evalCond] <;> grind

/-- Seven paired tests can already expand past 256 nodes under predicate
    ordering. Charge both branches against one budget and stop counting as
    soon as it runs out, including on shared trees with very large expansions. -/
private def spendItes : SymExpr → Nat → Option Nat
  | .ite _ _ _, 0 => none
  | .ite _ t f, n+1 => (spendItes t n).bind (spendItes f)
  | _, n => some n

private def canReorder (t f : SymExpr) :=
  ((spendItes t 1024).bind (spendItes f)).isSome

/-- Canonicalize a decision tree by pulling the minimum top predicate of `t`/`f`
    above `c` and eliminating redundant tests (`ite p a a = a`). -/
def bddIte : Nat → SymExpr → SymExpr → SymExpr → SymExpr
  | 0, c, t, f => mkIte c t f
  | fuel + 1, c, t, f =>
    if t = f then t else
    let pt := match t with | .ite p _ _ => some p | _ => none
    let pf := match f with | .ite p _ _ => some p | _ => none
    let best := match pt, pf with
      | some a, some b => some (if compare a b == Ordering.gt then b else a)
      | some a, none => some a
      | none, some b => some b
      | none, none => none
    match best with
    | some p =>
      if p = c then
        let t' := match t with | .ite q a _ => if q = c then a else t | _ => t
        let f' := match f with | .ite q _ b => if q = c then b else f | _ => f
        mkIte c t' f'
      else if compare c p == Ordering.gt && canReorder t f then
        let t1 := match t with | .ite q a _ => if q = p then a else t | _ => t
        let t2 := match t with | .ite q _ b => if q = p then b else t | _ => t
        let f1 := match f with | .ite q a _ => if q = p then a else f | _ => f
        let f2 := match f with | .ite q _ b => if q = p then b else f | _ => f
        mkIte p (bddIte fuel c t1 f1) (bddIte fuel c t2 f2)
      else mkIte c t f
    | none => mkIte c t f

private theorem eval_then (ρ : Env) (p t : SymExpr) (hp : p.eval ρ != 0) :
    (match t with | .ite q a _ => if q = p then a else t | _ => t).eval ρ = t.eval ρ := by
  cases t with
  | ite q a b =>
    dsimp only
    split
    · rename_i h; subst h; simp only [SymExpr.eval, hp, ↓reduceIte]
    · rfl
  | _ => rfl

private theorem eval_else (ρ : Env) (p t : SymExpr) (hp : (p.eval ρ != 0) = false) :
    (match t with | .ite q _ b => if q = p then b else t | _ => t).eval ρ = t.eval ρ := by
  cases t with
  | ite q a b =>
    dsimp only
    split
    · rename_i h; subst h; simp only [SymExpr.eval, hp, Bool.false_eq_true, ↓reduceIte]
    · rfl
  | _ => rfl

@[simp] theorem eval_bddIte (ρ : Env) (fuel : Nat) (c t f : SymExpr) :
    (bddIte fuel c t f).eval ρ = if c.eval ρ != 0 then t.eval ρ else f.eval ρ := by
  induction fuel generalizing c t f with
  | zero => exact eval_ite ρ c t f
  | succ fuel ih =>
    unfold bddIte
    split
    · rename_i h; subst h; simp
    dsimp only
    split
    · rename_i p _
      split
      · rename_i h; subst h
        rw [eval_ite]
        by_cases hc : (p.eval ρ != 0) = true
        · simp only [hc, ↓reduceIte]; exact eval_then ρ p t hc
        · have hcf : (p.eval ρ != 0) = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact eval_else ρ p f hcf
      · split
        · rw [eval_ite, ih, ih]
          by_cases hp : (p.eval ρ != 0) = true
          · simp only [hp, ↓reduceIte, eval_then ρ p t hp, eval_then ρ p f hp]
          · have hpf : (p.eval ρ != 0) = false := Bool.eq_false_iff.mpr hp
            simp only [hpf, Bool.false_eq_true, ↓reduceIte, eval_else ρ p t hpf, eval_else ρ p f hpf]
        · exact eval_ite ρ c t f
    · exact eval_ite ρ c t f

def orderIte (c t f : SymExpr) : SymExpr :=
  match mkIte c t f with
  | .ite p a b => bddIte 32 p a b
  | e => e

@[simp] theorem eval_orderIte (ρ : Env) (c t f : SymExpr) :
    (orderIte c t f).eval ρ = if c.eval ρ != 0 then t.eval ρ else f.eval ρ := by
  unfold orderIte
  rw [← eval_ite ρ c t f]
  cases h : mkIte c t f with
  | ite p a b => exact eval_bddIte ρ 32 p a b
  | _ => rfl

def write (w : Width) (old a : SymExpr) : SymExpr :=
  match w with
  | .w64 => a
  | .w32 => match a with
    | .ite c t f => mkIte c (mkZext .w32 t) (mkZext .w32 f)
    | _ => mkZext .w32 a
  | _ => .partialWrite w old a

@[simp] theorem eval_write (ρ : Env) (w : Width) (old a : SymExpr) :
    (write w old a).eval ρ = writeBits w (old.eval ρ) (a.eval ρ) := by
  cases w <;> try rfl
  cases a <;> simp [write, SymExpr.eval, writeBits, readBits, Width.mask64] <;> split <;> rfl

def commutes : TvBinOp → Bool
  | .add | .mul | .mulhi | .bitAnd | .bitOr | .bitXor => true
  | _ => false

theorem comm_eq (op : TvBinOp) (w : Width) (s : Signedness) (x y : Word) (h : commutes op) :
    wordOp op w s x y = wordOp op w s y x := by
  unfold wordOp
  cases op
  case mulhi => simp [mulhi, Nat.mul_comm]
  rename_i op; cases op <;> try contradiction
  · simp only [evalTvBin]; rw [Lang.add_comm]
  · simp only [evalTvBin]; rw [Lang.mul_comm]
  · simp only [evalTvBin]; rw [Lang.bitAnd_comm]
  · simp only [evalTvBin]; rw [Lang.bitOr_comm]
  · simp only [evalTvBin]; rw [Lang.bitXor_comm]

def mkOrdered (op : TvBinOp) (w : Width) (s : Signedness) (a b : SymExpr) : SymExpr :=
  if commutes op && compare a b == .lt then .bin op w s b a else .bin op w s a b

@[simp] theorem eval_ordered (ρ : Env) (op : TvBinOp) (w : Width) (s : Signedness) (a b : SymExpr) :
    (mkOrdered op w s a b).eval ρ = wordOp op w s (a.eval ρ) (b.eval ρ) := by
  unfold mkOrdered
  split
  · rename_i h; exact comm_eq _ _ _ _ _ (Bool.and_eq_true_iff.mp h).1
  · rfl

def mkBin (op : TvBinOp) (w : Width) (s : Signedness) (a b : SymExpr) : SymExpr :=
  if op = .bitAnd ∧ a = b then mkZext w a else
  if a = b ∧ (op = .sub ∨ op = .bitXor) then .const 0 else
  match a, b with
  | .const x, .const y => .const (wordOp op w s x y)
  | _, .const y =>
    if y = 0 ∧ (op = .mul ∨ op = .bitAnd) then .const 0
    else if (y = 0 ∧ (op = .add ∨ op = .sub ∨ op = .bitOr ∨ op = .bitXor ∨ op = .shl ∨ op = .shr ∨ op = .sar)) ∨
        (y = 1 ∧ op = .mul) ∨ (y = -1 ∧ op = .bitAnd) then mkZext w a
    else if op = .bitAnd ∧ w = .w64 ∧ y = 255 then mkZext .w8 a
    else if op = .bitAnd ∧ w = .w64 ∧ y = 65535 then mkZext .w16 a
    else mkOrdered op w s a b
  | _, _ => mkOrdered op w s a b

@[simp] theorem eval_bin (ρ : Env) (op : TvBinOp) (w : Width) (s : Signedness) (a b : SymExpr) :
    (mkBin op w s a b).eval ρ = wordOp op w s (a.eval ρ) (b.eval ρ) := by
  unfold mkBin
  split
  · rename_i h; rcases h with ⟨rfl,rfl⟩
    rw [eval_zext]
    cases w <;> simp [wordOp, evalConstBinOp, validWidth, Width.bits, scalarMask, readBits, Width.mask64] <;> bv_decide
  split
  · rename_i h
    rcases h with ⟨rfl, rfl | rfl⟩ <;> cases w <;> simp [SymExpr.eval, wordOp, evalConstBinOp, validWidth, Width.bits, scalarMask]
  split
  · rfl
  · split
    · rename_i h
      rcases h with ⟨rfl, rfl | rfl⟩ <;> cases w <;>
        simp [SymExpr.eval, wordOp, evalConstBinOp, validWidth, Width.bits, scalarMask]
    split
    · rename_i h
      rw [eval_zext]
      rcases h with ⟨rfl, h⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        all_goals cases w <;> simp [SymExpr.eval, wordOp, evalConstBinOp, validWidth, Width.bits, scalarMask,
          readBits, Width.mask64, shiftWord, maskShiftCount, signExtendWord] <;> bv_decide
      all_goals cases w <;> simp [SymExpr.eval, wordOp, evalConstBinOp, validWidth, Width.bits, scalarMask,
          readBits, Width.mask64] <;> bv_decide
    split
    · rename_i h; rcases h with ⟨rfl,rfl,rfl⟩
      simp [SymExpr.eval, wordOp, evalConstBinOp, validWidth, Width.bits, scalarMask, readBits, Width.mask64]
      bv_decide
    split
    · rename_i h; rcases h with ⟨rfl,rfl,rfl⟩
      simp [SymExpr.eval, wordOp, evalConstBinOp, validWidth, Width.bits, scalarMask, readBits, Width.mask64]
      bv_decide
    exact eval_ordered ..
  · exact eval_ordered ..

def mkCast (ty : ScalarTy) (a : SymExpr) : SymExpr :=
  match ty with
  | .u8 => mkZext .w8 a
  | .u16 | .f16 => mkZext .w16 a
  | .u32 | .f32 => mkZext .w32 a
  | .i8 => mkSext .w8 a
  | .i16 => mkSext .w16 a
  | .i32 => mkSext .w32 a
  | .bool => mkIte (.cmp .ne .w64 a (.const 0)) (.const 1) (.const 0)
  | _ => a

@[simp] theorem eval_cast (ρ : Env) (ty : ScalarTy) (a : SymExpr) :
    (mkCast ty a).eval ρ = (evalCast ⟨a.eval ρ⟩ .u64 ty).toBitVec := by
  cases ty <;> simp [mkCast, evalCast, canonicalWord, isSignedInt, isInt, isFloat,
    signedness, storageBits, scalarMask, signExtendWord, truthWord, readBits, Width.mask64,
    signExtendBits, SymExpr.eval, truth, evalCond, cmpFlags] <;> bv_decide

def choose (c t f : SymExpr) : SymExpr :=
  match c with
  | .ite d x y => mkIte d (choose x t f) (choose y t f)
  | _ => mkIte c t f

@[simp] theorem eval_choose (ρ : Env) (c t f : SymExpr) :
    (choose c t f).eval ρ = if c.eval ρ != 0 then t.eval ρ else f.eval ρ := by
  induction c <;> simp only [choose, eval_ite, SymExpr.eval, *]
  split <;> simp [*]

def chooseOrdered (c t f : SymExpr) : SymExpr :=
  match c with
  | .ite d x y => orderIte d (chooseOrdered x t f) (chooseOrdered y t f)
  | _ => orderIte c t f

@[simp] theorem eval_chooseOrdered (ρ : Env) (c t f : SymExpr) :
    (chooseOrdered c t f).eval ρ = if c.eval ρ != 0 then t.eval ρ else f.eval ρ := by
  induction c <;> simp only [chooseOrdered, eval_orderIte, SymExpr.eval, *]
  split <;> simp [*]

/-- Compare at the IR compute width. A 64-bit predicate on two explicitly
    extended words realizes exactly this 32-bit comparison. -/
def cmpWord (s : Signedness) (x : SymExpr) :=
  if s = .signed then mkSext .w32 x else mkZext .w32 x

theorem cmp_eq32 (op : TvBinOp) (s : Signedness) (ρ : Env) (x y : SymExpr) (h : comparison op) :
    truth (evalCond (ccOf op s) (cmpFlags .w64 ((cmpWord s x).eval ρ) ((cmpWord s y).eval ρ))) =
      wordOp op .w32 s (x.eval ρ) (y.eval ρ) := by
  cases op <;> try contradiction
  rename_i op; cases op <;> try contradiction
  all_goals cases s <;> simp [cmpWord, wordOp, evalConstBinOp, Width.bits, validWidth, scalarMask, lessWord,
    signExtendWord, signExtendBits, truthWord, truth, ccOf, evalCond, cmpFlags, readBits, Width.mask64,
    Width.signBit, -BitVec.toNat_and, ← BitVec.lt_def] <;> bv_decide

/-- Only boolean-valued comparison results can ignore the ALU width. -/
def materialized : SymExpr → Bool
  | .const x => decide (x = 0 ∨ x = 1)
  | .ite _ t f => materialized t && materialized f
  | _ => false

theorem materialized_bit (ρ : Env) (a : SymExpr) (h : materialized a) :
    a.eval ρ = 0 ∨ a.eval ρ = 1 := by
  induction a with
  | const x => simpa [materialized, SymExpr.eval] using h
  | ite _ _ _ _ iht ihf =>
    simp only [materialized, Bool.and_eq_true] at h
    rw [SymExpr.eval]
    split
    · exact iht h.1
    · exact ihf h.2
  | _ => simp [materialized] at h

/-- Normalize eager bitwise logic to the same decisions as a branch using
    the materialized result. Ordinary words still use width-aware bitwise ops. -/
def logicCore (op : TvBinOp) (w : Width) (s : Signedness) (a b : SymExpr) : SymExpr :=
  if materialized a && materialized b then
    if op = .bitAnd then choose a b (.const 0)
    else if op = .bitOr then choose a (.const 1) b
    else if op = .bitXor then choose a (choose b (.const 0) (.const 1)) b
    else mkBin op w s a b
  else mkBin op w s a b

@[simp] theorem eval_logicCore (ρ : Env) (op : TvBinOp) (w : Width) (s : Signedness) (a b : SymExpr) :
    (logicCore op w s a b).eval ρ = wordOp op w s (a.eval ρ) (b.eval ρ) := by
  unfold logicCore
  split
  · rename_i h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    repeat' first | exact eval_bin .. | split
    all_goals
      subst op
      simp only [eval_choose, SymExpr.eval]
      rcases materialized_bit ρ a ha with e | e <;> rcases materialized_bit ρ b hb with f | f <;>
        rw [e,f] <;> cases w <;> simp [wordOp, evalConstBinOp, Width.bits, validWidth, scalarMask]
  exact eval_bin ..

/-- Normalize eager bitwise logic on materialized booleans without premature
    predicate reordering; `canon` orders the resulting decision tree via `bddIte`. -/
def logic (op : TvBinOp) (w : Width) (s : Signedness) (a b : SymExpr) : SymExpr :=
  logicCore op w s a b

@[simp] theorem eval_logic (ρ : Env) (op : TvBinOp) (w : Width) (s : Signedness) (a b : SymExpr) :
    (logic op w s a b).eval ρ = wordOp op w s (a.eval ρ) (b.eval ρ) :=
  eval_logicCore ..

def sourceOp (op : TvBinOp) (w : Width) (s : Signedness) (a b : SymExpr) : SymExpr :=
  if op = .and ∧ w = .w64 then choose a (choose b (.const 1) (.const 0)) (.const 0)
  else if op = .or ∧ w = .w64 then choose a (.const 1) (choose b (.const 1) (.const 0))
  else if comparison op ∧ w = .w64 then
    mkIte (.cmp (ccOf op s) .w64 a b) (.const 1) (.const 0)
  else if comparison op ∧ w = .w32 then
    mkIte (.cmp (ccOf op s) .w64 (cmpWord s a) (cmpWord s b)) (.const 1) (.const 0)
  else logic op w s a b

@[simp] theorem eval_sourceOp (ρ : Env) (op : TvBinOp) (w : Width) (s : Signedness) (a b : SymExpr) :
    (sourceOp op w s a b).eval ρ = wordOp op w s (a.eval ρ) (b.eval ρ) := by
  unfold sourceOp
  split
  · rename_i h; rcases h with ⟨rfl,rfl⟩
    simp [SymExpr.eval, wordOp, evalConstBinOp, Width.bits, validWidth, scalarMask, truthWord]; bv_decide
  split
  · rename_i h; rcases h with ⟨rfl,rfl⟩
    simp [SymExpr.eval, wordOp, evalConstBinOp, Width.bits, validWidth, scalarMask, truthWord]; bv_decide
  split
  · rename_i h
    try simp at h
    rcases h with ⟨h,rfl⟩
    simp only [eval_ite, SymExpr.eval, ← cmp_eq op s _ _ h]
    unfold truth; split <;> decide
  split
  · rename_i h; rcases h with ⟨h,rfl⟩
    simp only [eval_ite, SymExpr.eval, ← cmp_eq32 op s ρ a b h]
    unfold truth; split <;> decide
  · exact eval_logic ..

/-- Source value graph. Edges carrying block parameters are substituted
    simultaneously. A branch holds the two continuation results. -/
inductive TvIrProc where
  | const (v : Word)
  | param (i : Fin 256)
  | cast (ty : ScalarTy) (x : TvIrProc)
  | bitNot (x : TvIrProc)
  | bin (op : TvBinOp) (w : Width) (s : Signedness) (x y : TvIrProc)
  | branch (c t f : TvIrProc)
  | memRead (param : Fin 256) (off : Nat) (w : Width)
  | lutRead (id : Nat) (w : Width) (byteOff : TvIrProc)
  deriving Inhabited

def evalTvIr (p : TvIrProc) (ρ : Env) : Option Word :=
  match p with
  | .const v => some v
  | .param i => some (ρ i)
  | .cast ty a => do return (evalCast ⟨← evalTvIr a ρ⟩ .u64 ty).toBitVec
  | .bitNot a => do return ~~~(← evalTvIr a ρ)
  | .bin op w s a b => do
    let x ← evalTvIr a ρ
    let y ← evalTvIr b ρ
    return (← evalTvBin op w s x y).toBitVec
  | .branch c t f => do
    if (← evalTvIr c ρ) != 0 then evalTvIr t ρ else evalTvIr f ρ
  | .memRead i off w => some (ρ.field i off w)
  | .lutRead id w off => do return ρ.table id w (← evalTvIr off ρ)

/-- A comparison materialized as a boolean may instead be consumed
    directly by a branch or CMOV. -/
def symEvalTvIr : TvIrProc → SymExpr
  | .const v => .const v
  | .param i => .param i
  | .cast ty x => mkCast ty (symEvalTvIr x)
  | .bitNot x => .bitNot (symEvalTvIr x)
  | .bin op w s x y => sourceOp op w s (symEvalTvIr x) (symEvalTvIr y)
  | .branch c t f => choose (symEvalTvIr c) (symEvalTvIr t) (symEvalTvIr f)
  | .memRead i off w => .memRead i off w
  | .lutRead id w off => .lutRead id w (symEvalTvIr off)

theorem symEvalTvIr_sound (p : TvIrProc) (ρ : Env) (v : Word) (h : evalTvIr p ρ = some v) :
    (symEvalTvIr p).eval ρ = v := by
  induction p generalizing v <;> simp only [evalTvIr, bind, Option.bind_eq_some_iff,
    pure, Option.some.injEq, symEvalTvIr, eval_cast, eval_sourceOp, eval_choose, SymExpr.eval] at *
  · exact h
  · exact h
  · obtain ⟨x,hx,rfl⟩ := h; rename_i ih; rw [ih x hx]
  · obtain ⟨x,hx,rfl⟩ := h; rename_i ih; rw [ih x hx]
  · obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := h
    rename_i iha ihb; rw [iha x hx, ihb y hy, wordOp, hz]; rfl
  · obtain ⟨x,hx,h⟩ := h
    rename_i ihc iht ihf
    rw [ihc x hx]; split at h <;> rename_i hc <;> simp only [hc, ↓reduceIte] <;> first | exact iht v h | exact ihf v h
  · exact h
  · obtain ⟨x,hx,rfl⟩ := h; rename_i ih; rw [ih x hx]

theorem signed_word (w : Width) (x : Word) (hw : w = .w32 ∨ w = .w64) :
    (signExtendWord (⟨x⟩ &&& scalarMask w.bits) w.bits).toBitVec.toInt = toSignedInt w x := by
  have h : (signExtendWord (⟨x⟩ &&& scalarMask w.bits) w.bits).toBitVec =
      ((readBits w x).truncate w.bits).signExtend 64 := by
    rcases hw with rfl|rfl <;> simp [signExtendWord, scalarMask, Width.bits, readBits, Width.mask64] <;> bv_decide
  rw [h, BitVec.toInt_signExtend_of_le (by rcases hw with rfl|rfl <;> decide)]
  unfold toSignedInt
  have hn : (readBits w x).toNat < 2^w.bits := by
    rcases hw with rfl|rfl
    · exact BitVec.lt_def.mp (show readBits .w32 x < 4294967296#64 by simp [readBits, Width.mask64]; bv_decide)
    · exact BitVec.isLt _
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hn]
  rcases hw with rfl|rfl <;> simp [Width.bits] <;> (repeat split) <;> omega

theorem dividend_eq (w : Width) (x : Word) (hw : w = .w32 ∨ w = .w64) :
    toSignedInt w (highWord w x) * Int.ofNat (2^w.bits) + Int.ofNat (readBits w x).toNat =
      toSignedInt w x := by
  have h : ((x &&& w.signBit) != 0#64) = decide (readBits w x ≥ w.signBit) := by
    rcases hw with rfl|rfl <;> simp [readBits, Width.mask64, Width.signBit] <;> bv_decide
  simp only [ge_iff_le, BitVec.le_def] at h
  rcases hw with rfl|rfl <;> simp only [highWord, Width.signBit] at * <;> rw [h] <;>
    split <;> simp [toSignedInt, Width.bits, readBits, Width.mask64] at * <;> (repeat split) <;> omega

theorem quotient_signed (w : Width) (x y : Word) (hw : w = .w32 ∨ w = .w64) (q : Bool) :
    (quotientOrRem (⟨x⟩ &&& scalarMask w.bits) (⟨y⟩ &&& scalarMask w.bits) w.bits true q).toBitVec =
      BitVec.ofInt 64 (if q then (toSignedInt w x).tdiv (toSignedInt w y)
                      else (toSignedInt w x).tmod (toSignedInt w y)) := by
  rw [← signed_word w x hw, ← signed_word w y hw]
  unfold quotientOrRem
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h
    simp at h
    rcases hw with rfl|rfl
    · have : False := by
        have e := h.1
        simp [Width.bits, signExtendWord, scalarMask] at e
        bv_decide
      contradiction
    · have e1 := congrArg Int64.toBitVec h.1
      have e2 := congrArg Int64.toBitVec h.2
      simp only [Width.bits, show ∀ x, signExtendWord x 64 = x from fun _ => rfl, UInt64.toBitVec_toInt64] at *
      rw [e1, e2]; cases q <;> simp only [↓reduceIte, Bool.false_eq_true, e1] <;> decide
  · cases q
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← BitVec.toInt_srem, BitVec.ofInt_toInt]; rfl
    · simp only [↓reduceIte]
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_ofInt, ← BitVec.toInt_sdiv]; rfl

theorem div_eq (w : Width) (x y a b : Word) (hw : w = .w32 ∨ w = .w64)
    (h : execDivU w x 0 y = some (a,b)) :
    wordOp .div w .unsigned x y = a ∧ wordOp .rem w .unsigned x y = b := by
  unfold execDivU at h
  rcases hw with rfl|rfl <;>
    simp [readBits, Width.bits, Width.mask64, -BitVec.toNat_and] at h <;>
    try split at h <;> try contradiction
  all_goals simp at h; rcases h with ⟨nz,_,rfl,rfl⟩
  all_goals simp [wordOp, evalConstBinOp, validWidth, Width.bits, scalarMask,
    quotientOrRem, writeBits, -BitVec.toNat_and]
  all_goals split
  all_goals try (rename_i e; exact (nz (congrArg UInt64.toNat e)).elim)
  all_goals constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp [show ∀ n : Nat, n &&& 18446744073709551615 = n % 18446744073709551616 from
      fun n => Nat.and_two_pow_sub_one_eq_mod n 64,
      show ∀ n : Nat, n &&& 4294967295 = n % 4294967296 from fun n => Nat.and_two_pow_sub_one_eq_mod n 32,
      Nat.mod_mod_of_dvd _ (show 4294967296 ∣ 18446744073709551616 by decide)]

theorem idiv_eq (w : Width) (x y a b : Word) (hw : w = .w32 ∨ w = .w64)
    (h : execDivS w x (highWord w x) y = some (a,b)) :
    wordOp .div w .signed x y = a ∧ wordOp .rem w .signed x y = b := by
  have nw : (w == .w8) = false := by rcases hw with rfl|rfl <;> rfl
  simp [execDivS, nw] at h
  rcases h with ⟨nz,_,rfl,rfl⟩
  have ne : (⟨y⟩ &&& scalarMask w.bits : UInt64) ≠ 0 := by
    intro he
    apply nz
    rw [← signed_word w y hw, he]
    rcases hw with rfl|rfl <;> decide
  have vw : validWidth w.bits = true := by rcases hw with rfl|rfl <;> rfl
  simp [wordOp, evalConstBinOp, vw, ne, quotient_signed w x y hw]
  have d := dividend_eq w x hw
  simp at d
  rw [d]
  rcases hw with rfl|rfl
  · exact ⟨rfl,rfl⟩
  · simp [writeBits, Width.bits, scalarMask]; bv_decide

def wide (w : Width) : Prop := w = .w32 ∨ w = .w64
instance (w : Width) : Decidable (wide w) := inferInstanceAs (Decidable (w = .w32 ∨ w = .w64))

/-- Re-testing a materialized boolean (or a constant) against zero
    recovers its predicate. Preserve non-boolean operands verbatim. -/
def onZero (a t f : SymExpr) : SymExpr :=
  match a with
  | .const _ | .ite .. => chooseOrdered a f t
  | _ => orderIte (.cmp .eq .w64 a (.const 0)) t f

@[simp] theorem eval_onZero (ρ : Env) (a t f : SymExpr) :
    (onZero a t f).eval ρ = if a.eval ρ = 0 then t.eval ρ else f.eval ρ := by
  have h (x : Word) : truth (evalCond .eq (cmpFlags .w64 x 0#64)) = 0#64 ↔ x ≠ 0#64 := by
    simp [truth, evalCond, cmpFlags, readBits, Width.mask64]; bv_decide
  cases a <;> simp [onZero, h, SymExpr.eval] <;> try rfl

def narrow (w : Width) (a : SymExpr) : SymExpr :=
  match a with
  | .ite c t f => mkIte c (narrow w t) (narrow w f)
  | .sext v b => if w = v then mkZext w b else mkZext w a
  | _ => mkZext w a

@[simp] theorem eval_narrow (ρ : Env) (w : Width) (a : SymExpr) :
    (narrow w a).eval ρ = readBits w (a.eval ρ) := by
  induction a <;> simp only [narrow, eval_zext, eval_ite, SymExpr.eval, *]
  · split
    · subst w; rw [eval_zext]; rename_i v _ _
      cases v <;> simp [readBits, Width.mask64, signExtendBits] <;> bv_decide
    · rw [eval_zext]; rfl
  · split <;> rfl

/-- A 32-bit copy into ECX before a variable shift preserves the masked
    count. Use the low word on both sides; never narrow the data operand. -/
def shiftOp : TvBinOp → Bool
  | .shl | .shr | .sar => true
  | _ => false

theorem count_eq (op : TvBinOp) (w : Width) (s : Signedness) (x y : Word) (h : shiftOp op) :
    wordOp op w s x (readBits .w32 y) = wordOp op w s x y := by
  have m : maskShiftCount ⟨readBits .w32 y⟩ w.bits false = maskShiftCount ⟨y⟩ w.bits false := by
    apply UInt64.toBitVec_inj.mp
    cases w <;> simp [maskShiftCount, Width.bits, readBits, Width.mask64] <;> bv_decide
  cases op <;> try contradiction
  rename_i op; cases op <;> try contradiction
  all_goals simp [wordOp, evalConstBinOp, shiftWord, m]

def scaled (n : Word) (a : SymExpr) : SymExpr :=
  if n = 2 then mkBin .shl .w64 .unsigned a (.const 1)
  else if n = 4 then mkBin .shl .w64 .unsigned a (.const 2)
  else if n = 8 then mkBin .shl .w64 .unsigned a (.const 3)
  else mkBin .mul .w64 .unsigned a (.const n)

def canonBin (op : TvBinOp) (w : Width) (s : Signedness) (a b : SymExpr) : SymExpr :=
  if op = .mul ∧ w = .w64 ∧ s = .unsigned then
    match b with
    | .const n => scaled n a
    | _ => mkBin op w s a b
  else if op = .sar ∧ w = .w64 ∧ s = .unsigned then
    match a,b with
    | .bin .shl .w64 .unsigned x (.const n), .const m =>
      if n = 56 ∧ m = 56 then mkSext .w8 x
      else if n = 48 ∧ m = 48 then mkSext .w16 x
      else mkBin op w s a b
    | _,_ => mkBin op w s a (mkZext .w32 b)
  else if shiftOp op then mkBin op w s a (mkZext .w32 b)
  else logic op w s a b

@[simp] theorem eval_scaled (ρ : Env) (n : Word) (a : SymExpr) :
    (scaled n a).eval ρ = wordOp .mul .w64 .unsigned (a.eval ρ) n := by
  unfold scaled
  split
  · subst n
    rw [eval_bin, SymExpr.eval]
    erw [← alu_eq .shl .w64 _ _ (.inr rfl), ← mul_eq .w64 _ _ (.inr rfl)]
    simp [evalAlu, readBits, Width.mask64, writeBits]
    bv_decide
  split
  · subst n
    rw [eval_bin, SymExpr.eval]
    erw [← alu_eq .shl .w64 _ _ (.inr rfl), ← mul_eq .w64 _ _ (.inr rfl)]
    simp [evalAlu, readBits, Width.mask64, writeBits]
    bv_decide
  split
  · subst n
    rw [eval_bin, SymExpr.eval]
    erw [← alu_eq .shl .w64 _ _ (.inr rfl), ← mul_eq .w64 _ _ (.inr rfl)]
    simp [evalAlu, readBits, Width.mask64, writeBits]
    bv_decide
  simp [SymExpr.eval]

@[simp] theorem eval_canonBin (ρ : Env) (op : TvBinOp) (w : Width) (s : Signedness) (a b : SymExpr) :
    (canonBin op w s a b).eval ρ = wordOp op w s (a.eval ρ) (b.eval ρ) := by
  unfold canonBin
  split
  · rename_i h; rcases h with ⟨rfl,rfl,rfl⟩
    split <;> simp [SymExpr.eval]
  split
  · rename_i h; rcases h with ⟨rfl,rfl,rfl⟩
    split
    · split
      · rename_i h; rcases h with ⟨rfl,rfl⟩
        simp only [SymExpr.eval, eval_sext]
        erw [← alu_eq .sar .w64 _ _ (.inr rfl), ← alu_eq .shl .w64 _ _ (.inr rfl)]
        simp [evalAlu, readBits, Width.mask64, writeBits, signExtendBits]
        bv_decide
      split
      · rename_i h; rcases h with ⟨rfl,rfl⟩
        simp only [SymExpr.eval, eval_sext]
        erw [← alu_eq .sar .w64 _ _ (.inr rfl), ← alu_eq .shl .w64 _ _ (.inr rfl)]
        simp [evalAlu, readBits, Width.mask64, writeBits, signExtendBits]
        bv_decide
      exact eval_bin ..
    · rw [eval_bin, eval_zext, count_eq _ _ _ _ _ (by rfl)]
  split
  · rename_i h; rw [eval_bin, eval_zext, count_eq _ _ _ _ _ h]
  exact eval_logic ..

/-- SETcc writes just the low byte. Only erase the other bytes when the
    old register is known zero or MOVZX discards them. -/
def materialize (cc : Cond) (w : Width) (a b : SymExpr) :=
  mkIte (.cmp cc w a b) (.const 1) (.const 0)

@[simp] theorem eval_materialize (ρ : Env) (cc : Cond) (w : Width) (a b : SymExpr) :
    (materialize cc w a b).eval ρ = truth (evalCond cc (cmpFlags w (a.eval ρ) (b.eval ρ))) := by
  simp only [materialize, eval_ite, SymExpr.eval, truth]
  split <;> decide

def partialByte (old x : SymExpr) :=
  match old, x with
  | .const n, .cmp cc w a b =>
      if n = 0 then materialize cc w a b else .partialWrite .w8 old x
  | _, _ => .partialWrite .w8 old x

@[simp] theorem eval_partialByte (ρ : Env) (old x : SymExpr) :
    (partialByte old x).eval ρ = writeBits .w8 (old.eval ρ) (x.eval ρ) := by
  unfold partialByte; split
  · split
    · rename_i h; subst h; simp only [eval_materialize, SymExpr.eval, truth]; split <;> decide
    rfl
  rfl

def narrowByte (w : Width) (a : SymExpr) :=
  match w, a with
  | .w8, .partialWrite .w8 _ (.cmp cc v x y) => materialize cc v x y
  | .w8, .partialWrite .w8 _ x => narrow .w8 x
  | _, _ => narrow w a

@[simp] theorem eval_narrowByte (ρ : Env) (w : Width) (a : SymExpr) :
    (narrowByte w a).eval ρ = readBits w (a.eval ρ) := by
  unfold narrowByte; split
  · simp [SymExpr.eval, truth, readBits, Width.mask64, writeBits]; bv_decide
  · simp [SymExpr.eval, readBits, Width.mask64, writeBits]; bv_decide
  exact eval_narrow ..

def normIte (c t f : SymExpr) : SymExpr :=
  match c with
  | .cmp .eq w a (.const v) => if v = 0 then onZero (narrowByte w a) t f else orderIte c t f
  | _ => orderIte c t f

@[simp] theorem eval_normIte (ρ : Env) (c t f : SymExpr) :
    (normIte c t f).eval ρ = if c.eval ρ != 0 then t.eval ρ else f.eval ρ := by
  unfold normIte; split
  · split
    · rename_i h; subst h
      rw [eval_onZero, eval_narrowByte]
      rename_i w a
      simp only [SymExpr.eval]
      have h (x : Word) : (truth (evalCond .eq (cmpFlags w x 0)) != 0) = decide (readBits w x = 0) := by
        cases w <;> simp [truth, evalCond, cmpFlags, readBits, Width.mask64] <;> bv_decide
      simp only [h, decide_eq_true_eq]
    exact eval_orderIte ..
  exact eval_orderIte ..

def signedNarrow (w : Width) (a : SymExpr) : SymExpr :=
  match a with
  | .ite c t f => mkIte c (signedNarrow w t) (signedNarrow w f)
  | _ => mkSext w a

@[simp] theorem eval_signedNarrow (ρ : Env) (w : Width) (a : SymExpr) :
    (signedNarrow w a).eval ρ = signExtendBits w (a.eval ρ) := by
  induction a <;> simp only [signedNarrow, eval_sext, eval_ite, SymExpr.eval, *]
  split <;> rfl

/-- Mirror the loop simulator's constant comparisons on the graph side.
    Widen 32-bit comparisons with the appropriate signedness. The raw sign
    flag is width-sensitive even when the extended operands compare equally. -/
def canonCmp (cc : Cond) (w : Width) (a b : SymExpr) : SymExpr :=
  match a,b with
  | .const x, .const y => .const (truth (evalCond cc (cmpFlags w x y)))
  | _,_ =>
    if w = .w32 then
      match cc with
      | .sign | .notSign => .cmp cc w a b
      | .ltS | .leS | .gtS | .geS => .cmp cc .w64 (signedNarrow w a) (signedNarrow w b)
      | _ => .cmp cc .w64 (narrow w a) (narrow w b)
    else .cmp cc w a b

@[simp] theorem eval_canonCmp (ρ : Env) (cc : Cond) (w : Width) (a b : SymExpr) :
    (canonCmp cc w a b).eval ρ = truth (evalCond cc (cmpFlags w (a.eval ρ) (b.eval ρ))) := by
  unfold canonCmp
  split
  · rfl
  split
  · subst w
    cases cc <;> try rfl
    all_goals
      simp [SymExpr.eval, truth, evalCond, cmpFlags, readBits, signExtendBits, Width.mask64,
        Width.signBit, -BitVec.toNat_and, ← BitVec.lt_def] <;> bv_decide
  rfl

def canon : SymExpr → SymExpr
  | .zext w x => narrowByte w (canon x)
  | .sext w x => signedNarrow w (canon x)
  | .partialWrite .w8 old a => partialByte (canon old) (canon a)
  | .bin op w s a b => canonBin op w s (canon a) (canon b)
  | .cmp cc w a b => canonCmp cc w (canon a) (canon b)
  | .ite c t f => normIte (canon c) (canon t) (canon f)
  | .bitNot a => .bitNot (canon a)
  | .lutRead id w off => .lutRead id w (canon off)
  | a => a

@[simp] theorem eval_canon (ρ : Env) (a : SymExpr) : (canon a).eval ρ = a.eval ρ := by
  induction a <;> simp [canon, SymExpr.eval, *]
  rename_i w _ _ _ _; cases w <;> simp [canon, SymExpr.eval, *]

def mkAlu (op : AluOp) (w : Width) (x y : SymExpr) : SymExpr :=
  logic (aluOp op) w .unsigned x y

@[simp] theorem eval_alu (ρ : Env) (op : AluOp) (w : Width) (x y : SymExpr) (hw : wide w) :
    (mkAlu op w x y).eval ρ = evalAlu op w (x.eval ρ) (y.eval ρ) := by
  rw [mkAlu, eval_logic, alu_eq op w _ _ hw]

/-- The two destinations of unsigned MUL are computed from the same old operands. -/
def mkMulHigh (w : Width) (x y : SymExpr) : SymExpr :=
  if w = .w64 then mkBin .mulhi .w64 .unsigned x y else .mulHigh w x y

@[simp] theorem eval_mulHigh (ρ : Env) (w : Width) (x y : SymExpr) :
    (mkMulHigh w x y).eval ρ = BitVec.ofNat 64
      (((readBits w (x.eval ρ)).toNat * (readBits w (y.eval ρ)).toNat) >>> w.bits) := by
  unfold mkMulHigh
  split
  · subst w
    simp [wordOp, mulhi, readBits_w64, Width.bits, Nat.shiftRight_eq_div_pow]
  · rfl

def mkMul (w : Width) (x y : SymExpr) : SymExpr := mkBin .mul w .unsigned x y

theorem eval_mul (ρ : Env) (w : Width) (old x y : SymExpr) (hw : wide w) :
    (mkMul w x y).eval ρ = writeBits w (old.eval ρ) (readBits w (x.eval ρ) * readBits w (y.eval ρ)) := by
  rw [mkMul, eval_bin, ← mul_eq _ _ _ hw]
  rcases hw with rfl|rfl <;> rfl

theorem mul_nat (ρ : Env) (w : Width) (x y : SymExpr) (hw : wide w) :
    (mkMul w x y).eval ρ = writeBits w (x.eval ρ)
      (BitVec.ofNat 64 ((readBits w (x.eval ρ)).toNat * (readBits w (y.eval ρ)).toNat)) := by
  rw [eval_mul ρ w x x y hw]
  rfl

theorem neg_eq (w : Width) (x : Word) (hw : wide w) :
    wordOp .sub w .unsigned 0 x = writeBits w x (0 - x) := by
  rcases hw with rfl|rfl <;> simp [wordOp, evalConstBinOp, Width.bits, validWidth, scalarMask, writeBits] <;> bv_decide

def address (r : Reg → SymExpr) (m : MemOp) : SymExpr :=
  let b := (m.base.map r).getD (.const 0)
  let i := (m.index.map fun j => mkMul .w64 (r j) (.const (BitVec.ofNat 64 m.scale))).getD (.const 0)
  mkAlu .add .w64 (mkAlu .add .w64 b i) (.const (BitVec.ofInt 64 m.disp))

theorem add64 (x y : Word) : evalAlu .add .w64 x y = x + y := by
  simp [evalAlu, writeBits, readBits, Width.mask64]; bv_decide

theorem eval_addr (ρ : Env) (r : Reg → SymExpr) (s : MachineState) (m : MemOp)
    (h : m.global = none) (hr : ∀ i, (r i).eval ρ = s.regs.get i) :
    (address r m).eval ρ = evalMemAddr s.regs s.mem m := by
  have hw : wide .w64 := .inr rfl
  have mul64 (x y : SymExpr) : (mkMul .w64 x y).eval ρ = x.eval ρ * y.eval ρ := by
    rw [eval_mul ρ .w64 x x y hw]
    simp [writeBits, readBits, Width.mask64]; bv_decide
  unfold address
  rw [eval_alu _ _ _ _ _ hw, eval_alu _ _ _ _ _ hw, add64, add64]
  cases hb : m.base <;> cases hi : m.index <;>
    simp [SymExpr.eval, mul64, evalMemAddr, hb, hi, hr, h]

abbrev Store (α : Type) := Fin 256 × Nat × Width × α
abbrev Update := Word × Width × Word

def resolve (ρ : Env) (x : Store SymExpr) : Update :=
  (ρ x.1 + BitVec.ofNat 64 x.2.1, x.2.2.1, x.2.2.2.eval ρ)

/-- Newest store first. The witness must account for the entire memory, including
    padding and regions the procedure never mentions. Stack slots are separate. -/
inductive Written (n : Nat) (start : Regions) : List Update → Regions → Prop
  | nil : Written n start [] start
  | store {ws rs addr w v id r} : Written n start ws rs →
      findValidRegion ⟨rs,0⟩ addr (Width.bytes w) true n = some (id,r) →
      Written n start ((addr,w,v)::ws) (fun k => if k == id then
        some (storeBytesToRegion r (addr.toNat - r.base.toNat) w.bytes v) else rs k)

theorem find_regions (m : Mem) (addr : Word) (bytes : Nat) (wr : Bool) (n : Nat) :
    findValidRegion ⟨m.regions,0⟩ addr bytes wr n = findValidRegion m addr bytes wr n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [findValidRegion, Mem.canAccess, ih]; rfl

/-- Resolve every byte, with the last store taking precedence. -/
def finalByte (addr : Nat) (old : UInt8) : List Update → UInt8
  | [] => old
  | (a,w,v)::ws =>
    if a.toNat ≤ addr ∧ addr < a.toNat + w.bytes then
      UInt8.ofNat ((v.toNat >>> ((addr - a.toNat) * 8)) % 256)
    else finalByte addr old ws

theorem Written.bytes {n start ws rs} (h : Written n start ws rs)
    {gs} (wf : MemWF n gs ⟨start,0⟩) {j r} (hj : j < n) (hr : start j = some r) :
    ∃ t, rs j = some t ∧ t.base = r.base ∧ t.len = r.len ∧
      ∀ k, k < r.len → t.bytes k = finalByte (r.base.toNat + k) (r.bytes k) ws := by
  have preserve {us stop} (run : Written n start us stop) : MemWF n gs ⟨stop,0⟩ := by
    induction run with
    | nil => exact wf
    | store _ found ih => exact store_preserves_memWF ih (findValidRegion_spec found).1
  induction h with
  | nil => exact ⟨r,hr,rfl,rfl,fun _ _ => rfl⟩
  | @store ws rs addr w v id old prev found ih =>
    obtain ⟨t,ht,hb,hl,bytes⟩ := ih
    obtain ⟨ho,ok,_⟩ := findValidRegion_spec found
    by_cases eq : j = id
    · subst j
      change rs id = some old at ho
      rw [ht] at ho; cases ho
      refine ⟨storeBytesToRegion old (addr.toNat - old.base.toNat) w.bytes v, by simp, hb, hl, ?_⟩
      intro k hk
      simp [Mem.canAccess, ht,hb] at ok
      simp only [storeBytesToRegion, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le,
        finalByte, hb, bytes k hk]
      have ge : r.base.toNat ≤ addr.toNat := ok.1.2
      have sub : k - (addr.toNat - r.base.toNat) = r.base.toNat + k - addr.toNat := by omega
      rw [sub]
      split <;> split <;> first | rfl | (exfalso; omega)
    · refine ⟨t,by simp [eq,ht],hb,hl,?_⟩
      intro k hk
      have miss := (rawStore_isolated v (preserve prev) found).2.2 j t hj eq ht k (by omega)
      rw [hb] at miss
      rw [finalByte, ite_eq_right (by omega), bytes k hk]

theorem finalByte_untouched (addr : Nat) (old : UInt8) (ws : List Update)
    (miss : ∀ x ∈ ws, addr < x.1.toNat ∨ x.1.toNat + x.2.1.bytes ≤ addr) :
    finalByte addr old ws = old := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,w,v⟩ := x
    have h := miss (a,w,v) (by simp)
    dsimp only at h
    rw [finalByte, ite_eq_right (by omega)]
    exact ih (fun y hy => miss y (by simp [hy]))

/-- Each byte of a store that no later store overwrote is its corresponding
    little-endian byte. The list in a result places later stores first. -/
theorem finalByte_written (a : Word) (w : Width) (v : Word) (k : Nat) (hk : k < w.bytes)
    (old : UInt8) (later earlier : List Update)
    (miss : ∀ x ∈ later, a.toNat + k < x.1.toNat ∨ x.1.toNat + x.2.1.bytes ≤ a.toNat + k) :
    finalByte (a.toNat + k) old (later ++ (a,w,v)::earlier) =
      UInt8.ofNat ((v.toNat >>> (k * 8)) % 256) := by
  induction later with
  | nil => simp [finalByte,hk]
  | cons x xs ih =>
    obtain ⟨b,u,y⟩ := x
    have h := miss (b,u,y) (by simp)
    dsimp only at h
    rw [List.cons_append, finalByte, ite_eq_right (by omega)]
    exact ih (fun z hz => miss z (by simp [hz]))

inductive Location where
  | field (i : Fin 256) (off : Nat)
  | lut (id : Nat) (off : SymExpr)

def Location.addr (ρ : Env) : Location → Word
  | .field i off => ρ i + BitVec.ofNat 64 off
  | .lut id off => ρ.base id + off.eval ρ

def Location.read (w : Width) : Location → SymExpr
  | .field i off => .memRead i off w
  | .lut id off => .lutRead id w off

def locate (r : Reg → SymExpr) (m : MemOp) : Option Location :=
  if m.global ≠ none then none else
  let ix := (m.index.map fun j => mkMul .w64 (r j) (.const (BitVec.ofNat 64 m.scale))).getD (.const 0)
  let off := mkAlu .add .w64 ix (.const (BitVec.ofInt 64 m.disp))
  match m.base.map r, off with
  | some (.param i), .const k => if h : i < 256 then some (.field ⟨i,h⟩ k.toNat) else none
  | some (.globalAddr id), x => some (.lut id x)
  | _,_ => none

theorem locate_addr {ρ : Env} {r : Reg → SymExpr} {s : MachineState} {m : MemOp} {l : Location}
    (hr : ∀ i, (r i).eval ρ = s.regs.get i) (h : locate r m = some l) :
    l.addr ρ = evalMemAddr s.regs s.mem m := by
  unfold locate at h
  split at h
  · contradiction
  rename_i hg
  have he := eval_addr ρ r s m (by simpa using hg) hr
  rw [← he]
  unfold address
  have hw : wide .w64 := .inr rfl
  rw [eval_alu _ _ _ _ _ hw, eval_alu _ _ _ _ _ hw, add64, add64, BitVec.add_assoc,
      ← add64 _ (SymExpr.eval ρ (.const (BitVec.ofInt 64 m.disp))), ← eval_alu _ _ _ _ _ hw]
  dsimp only at h
  split at h
  · split at h <;> try contradiction
    cases h
    simp_all only [Location.addr, Option.getD_some, SymExpr.eval, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · cases h
    simp_all only [Location.addr, Option.getD_some, SymExpr.eval]
  · contradiction

/-- Unrelated stores cannot change a read, even when several read-only views
    cover the address. The search order depends only on region metadata. -/
private theorem read_store {rs : Regions} {id : Nat} {r : Region} {a : Word} {b : Nat}
    (orig : rs id = some r) (start : r.base.toNat ≤ a.toNat) (v addr : Word) (w : Width)
    (far : addr.toNat + w.bytes ≤ a.toNat ∨ a.toNat + b ≤ addr.toNat) (n : Nat) :
    readAt (fun k => if k == id then some (storeBytesToRegion r (a.toNat - r.base.toNat) b v)
        else rs k) n addr w = readAt rs n addr w := by
  let t := storeBytesToRegion r (a.toNat - r.base.toNat) b v
  have bytes (lo : r.base.toNat ≤ addr.toNat) :
      loadBytesFromRegion t (addr.toNat - r.base.toNat) w.bytes =
        loadBytesFromRegion r (addr.toNat - r.base.toNat) w.bytes := by
    have aux (k acc : Nat) (hk : k ≤ w.bytes) :
        loadBytesFromRegion.go t (addr.toNat - r.base.toNat) k acc =
        loadBytesFromRegion.go r (addr.toNat - r.base.toNat) k acc := by
      induction k generalizing acc with
      | zero => rfl
      | succ k ih =>
        rw [loadBytesFromRegion.go, loadBytesFromRegion.go, ih _ (by omega)]
        have e : t.bytes (addr.toNat - r.base.toNat + k) = r.bytes (addr.toNat - r.base.toNat + k) := by
          simp only [t,storeBytesToRegion,Bool.and_eq_true,decide_eq_true_eq,ge_iff_le]
          rw [ite_eq_right (by omega)]
        rw [e]
    exact congrArg (BitVec.ofNat 64) (aux _ 0 (by omega))
  unfold readAt
  induction n with
  | zero => rfl
  | succ j ih =>
    let after : Mem := ⟨fun k => if k == id then some t else rs k,0⟩
    let before : Mem := ⟨rs,0⟩
    have same : after.canAccess j addr w.bytes false = before.canAccess j addr w.bytes false := by
      by_cases hj : j = id
      · subst j
        simp only [after,before,Mem.canAccess,beq_self_eq_true,↓reduceIte,orig,t,storeBytesToRegion]
      · simp only [after,before,Mem.canAccess,beq_iff_eq,hj,↓reduceIte]
    rw [findValidRegion,findValidRegion,same]
    by_cases ok : before.canAccess j addr w.bytes false
    · rw [ite_eq_left ok,ite_eq_left ok]
      by_cases hj : j = id
      · subst j
        simp [before,Mem.canAccess,orig] at ok
        simp only [beq_self_eq_true,↓reduceIte,orig]
        exact bytes (by omega)
      · simp only [beq_iff_eq,hj,↓reduceIte]
        cases h : rs j
        · simp [before,Mem.canAccess,h] at ok
        · rfl
    · rw [ite_eq_right ok,ite_eq_right ok]
      exact ih

theorem Written.read {n start ws rs} (h : Written n start ws rs)
    (addr : Word) (w : Width) (far : ∀ x ∈ ws,
      addr.toNat + w.bytes ≤ x.1.toNat ∨ x.1.toNat + x.2.1.bytes ≤ addr.toNat) :
    readAt rs n addr w = readAt start n addr w := by
  induction h with
  | nil => rfl
  | @store ws rs a b v id r prev found ih =>
    obtain ⟨hr,ok,_⟩ := findValidRegion_spec found
    change rs id = some r at hr
    simp only [Mem.canAccess,hr,Bool.and_eq_true,decide_eq_true_eq] at ok
    have near := far (a,b,v) (by simp)
    rw [read_store (a := a) (b := b.bytes) hr ok.1.2 v addr w near n]
    exact ih (fun x hx => far x (by simp [hx]))

/-- Only policy capabilities can justify a read of the entry image after a
    store. No assumption about pointer inequality is inferred from IR names. -/
abbrev Shape := Fin 256 → RegCap

def apart (shape : Shape) (i : Fin 256) (off : Nat) (w : Width) (j : Fin 256) (pos : Nat) (b : Width) : Bool :=
  match shape i, shape j with
  | .ptrRegion p size _ _, .ptrRegion q len true _ =>
    decide (off + w.bytes ≤ size ∧ pos + b.bytes ≤ len ∧
      (p ≠ q ∨ off + w.bytes ≤ pos ∨ pos + b.bytes ≤ off))
  | _,_ => false

def Separated (shape : Shape) (ρ : Env) : Prop :=
  ∀ i off w j pos b, apart shape i off w j pos b →
    (ρ i + BitVec.ofNat 64 off).toNat + w.bytes ≤ (ρ j + BitVec.ofNat 64 pos).toNat ∨
    (ρ j + BitVec.ofNat 64 pos).toNat + b.bytes ≤ (ρ i + BitVec.ofNat 64 off).toNat

def readable (shape : Shape) (ws : List (Store SymExpr)) (l : Location) (w : Width) : Bool :=
  ws.all fun (j,pos,b,_) => match l with
    | .field i off => apart shape i off w j pos b
    | .lut .. => false

structure SymState where
  shape : Shape := fun _ => .scalar
  pc : Nat := 0
  reg : Reg → SymExpr
  flags : Option (Width × SymExpr × SymExpr) := none
  slots : Int → Option SymExpr := fun _ => none
  sp : Int := 0
  writes : List (Store SymExpr) := []

structure Agrees (ρ : Env) (n : Nat) (start : Regions) (u : SymState) (s : MachineState) : Prop where
  pc : s.pc = u.pc
  sp : s.mem.spDelta = u.sp
  reg : ∀ i, (u.reg i).eval ρ = s.regs.get i
  flags : ∀ w a b, u.flags = some (w,a,b) → cmpFlags w (a.eval ρ) (b.eval ρ) = s.flags
  slots : ∀ i a x, u.slots i = some a → s.slots i = some x → a.eval ρ = x
  env : ρ = inputs ρ.arg start n
  apart : Separated u.shape ρ
  memory : Written n start (u.writes.map (resolve ρ)) s.mem.regions

theorem Agrees.of_read {ρ n start u s} (a : Agrees ρ n start u s)
    {m l id r} (clean : readable u.shape u.writes l m.width) (loc : locate u.reg m = some l)
    (found : findValidRegion s.mem (evalMemAddr s.regs s.mem m) m.width.bytes false n = some (id,r)) :
    (l.read m.width).eval ρ = loadBytesFromRegion r
      ((evalMemAddr s.regs s.mem m).toNat - r.base.toNat) m.width.bytes := by
  have he := locate_addr a.reg loc
  have hx : (l.read m.width).eval ρ = readAt start n (l.addr ρ) m.width := by
    rw [a.env]; cases l <;> rfl
  rw [hx, ← a.memory.read, he, readAt, find_regions, found]
  intro x hx
  obtain ⟨⟨j,pos,b,v⟩,mem,rfl⟩ := List.mem_map.mp hx
  have e := List.all_eq_true.mp clean _ mem
  cases l with
  | lut => contradiction
  | field i off => exact a.apart i off _ j pos b e


def SymState.put (u : SymState) (r : Reg) (x : SymExpr) : SymState :=
  { u with reg := fun i => if i = r then x else u.reg i }

def SymState.store (u : SymState) (r : Reg) (w : Width) (x : SymExpr) : SymState :=
  u.put r (write w (u.reg r) x)

inductive Transition where
  | fail
  | trap
  | done (x : SymExpr)
  | go (u : SymState)
  | fork (c : SymExpr) (t f : SymState)

def bitwise : AluOp → Bool
  | .and | .or | .xor => true
  | _ => false

/-- A byte ALU operation consumes only the low bytes of SETcc temporaries.
    The destination still retains its other seven bytes, even after AND. -/
def regAlu (op : AluOp) (w : Width) (x y : SymExpr) : SymExpr :=
  if w = .w8 then
    .partialWrite .w8 x (mkAlu op .w8 (narrowByte .w8 x) (narrowByte .w8 y))
  else mkAlu op w x y

theorem eval_regAlu (ρ : Env) (op : AluOp) (w : Width) (x y : SymExpr)
    (hw : wide w ∨ w = .w8 ∧ bitwise op) :
    (regAlu op w x y).eval ρ = evalAlu op w (x.eval ρ) (y.eval ρ) := by
  rcases hw with h | ⟨rfl,h⟩
  · rw [regAlu, ite_eq_right (by rcases h with rfl|rfl <;> decide), eval_alu _ _ _ _ _ h]
  cases op <;> try contradiction
  all_goals
    simp [regAlu, SymExpr.eval, mkAlu, aluOp, wordOp, evalConstBinOp, validWidth,
      scalarMask, Width.bits, evalAlu, readBits, Width.mask64, writeBits]
    bv_decide

theorem bitwise_flags (w : Width) (x y : Word) (old : Flags) (op : AluOp) (h : bitwise op) :
    cmpFlags w (evalAlu op w x y) 0 = aluFlags op w x y old := by
  have eq (v : Word) : cmpFlags w v 0 = testFlags w (readBits w v) (readBits w v) := by
    cases w <;> simp [cmpFlags, testFlags, readBits, Width.mask64, Width.signBit,
      Flags.mk.injEq, -BitVec.toNat_and] <;> bv_decide
  rw [eq]
  cases op <;> first | contradiction | rfl

def stepAluReg (u : SymState) (op : AluOp) (w : Width) (d src : Reg) : Transition :=
  if wide w ∨ w = .w8 ∧ bitwise op then
    let v := regAlu op w (u.reg d) (u.reg src)
    .go {u.put d v with pc := u.pc + 1, flags := if bitwise op then some (w,v,.const 0) else none}
  else .fail

/-- On a constant loop counter there is only one successor. Other comparisons
    still fork and must validate both paths. -/
def jump (cc : Cond) (w : Width) (x y : SymExpr) (t f : SymState) : Transition :=
  match x, y with
  | .const a, .const b => .go (if evalCond cc (cmpFlags w a b) then t else f)
  | _, _ => .fork (.cmp cc w x y) t f

def stepSym (u : SymState) (i : Insn) : Transition :=
  let r := u.reg
  let v := {u with pc := u.pc + 1}
  let cl := {v with flags := none}
  match i with
  | .ret => .done (r .rax)
  | .trap => if u.writes = [] then .trap else .fail
  | .nop | .assertFact .. => .go v
  | .movReg w d a => .go (v.store d w (r a))
  | .movImm w d x => .go (v.store d w (.const (BitVec.ofInt 64 x)))
  | .movzxReg w sw d a => .go (v.store d w (mkZext sw (r a)))
  | .movsxReg w sw d a => .go (v.store d w (mkSext sw (r a)))
  | .xchg w a b => .go ((v.store a w (r b)).store b w (r a))
  | .lea w d m =>
    if m.global = none then .go (v.store d w (address r m)) else
    match m.global with
    | some id => if u.writes = [] ∧ m.index = none ∧ m.disp = 0 then .go (v.store d w (.globalAddr id)) else .fail
    | none => .fail
  | .loadMem w d m | .movzxMem w d m =>
    match locate r m with
    | some l => if readable u.shape u.writes l m.width then .go (v.store d w (l.read m.width)) else .fail
    | none => .fail
  | .movsxMem w d m =>
    match locate r m with
    | some l => if readable u.shape u.writes l m.width then .go (v.store d w (mkSext m.width (l.read m.width))) else .fail
    | none => .fail
  | .storeReg w m src =>
    match locate r m with
    | some (.field i off) => .go {v with writes := (i,off,m.width,mkZext w (r src)) :: u.writes}
    | _ => .fail
  | .storeImm _ m imm =>
    match locate r m with
    | some (.field i off) => .go {v with writes := (i,off,m.width,.const (BitVec.ofInt 64 imm)) :: u.writes}
    | _ => .fail
  | .aluReg op w d a => stepAluReg u op w d a
  | .aluImm op w d x =>
    if wide w then .go (cl.put d (mkAlu op w (r d) (.const (BitVec.ofInt 64 x)))) else .fail
  | .shlx w d a b => if wide w then .go (v.put d (mkAlu .shl w (r a) (r b))) else .fail
  | .shrx w d a b => if wide w then .go (v.put d (mkAlu .shr w (r a) (r b))) else .fail
  | .sarx w d a b => if wide w then .go (v.put d (mkAlu .sar w (r a) (r b))) else .fail
  | .incDec inc w d =>
    if wide w then .go (cl.put d (mkAlu (if inc then .add else .sub) w (r d) (.const 1))) else .fail
  | .mul w d =>
    if wide w then .go ((cl.put .rax (mkMul w (r .rax) (r d))).store .rdx w (mkMulHigh w (r .rax) (r d)))
    else .fail
  | .imulReg w d a => if wide w then .go (cl.put d (mkMul w (r d) (r a))) else .fail
  | .imulImm w d a x =>
    if wide w then .go (cl.put d (mkMul w (r a) (.const (BitVec.ofInt 64 x)))) else .fail
  | .neg w d =>
    if wide w then .go (cl.put d (mkBin .sub w .unsigned (.const 0) (r d))) else .fail
  | .unary64 d none => .go (v.put d (.bitNot (r d)))
  | .cmpReg w a b => .go {v with flags := some (w,r a,r b)}
  | .cmpImm w a x => .go {v with flags := some (w,r a,.const (BitVec.ofInt 64 x))}
  | .testReg w a b =>
    .go {v with flags := some (w,mkBin .bitAnd w .unsigned (r a) (r b),.const 0)}
  | .cmovReg cc w d a =>
    match u.flags with
    | none => .fail
    | some (fw,x,y) => .go (v.store d w (mkIte (.cmp cc fw x y) (r a) (r d)))
  | .setcc d cc =>
    match u.flags with
    | none => .fail
    | some (fw,x,y) => .go (v.store d .w8 (.cmp cc fw x y))
  | .cqo w => .go (v.put .rdx (.high w (r .rax)))
  | .divU w d =>
    if wide w ∧ r .rdx = .const 0 then
      .go ((cl.put .rax (mkBin .div w .unsigned (r .rax) (r d))).put .rdx
        (mkBin .rem w .unsigned (r .rax) (r d)))
    else .fail
  | .divS w d =>
    if wide w ∧ r .rdx = .high w (r .rax) then
      .go ((cl.put .rax (mkBin .div w .signed (r .rax) (r d))).put .rdx
        (mkBin .rem w .signed (r .rax) (r d)))
    else .fail
  | .jmp pc => .go {u with pc}
  | .jcc cc pc =>
    match u.flags with
    | none => .fail
    | some (fw,x,y) => jump cc fw x y {u with pc} v
  | .adjRsp n => .go {cl with sp := u.sp + n}
  | .stackStore a off push =>
    let sp := if push then u.sp - 8 else u.sp
    .go {v with sp, slots := fun k => if k = sp + off then some (r a) else u.slots k}
  | .stackLoad d off pop =>
    match u.slots (u.sp + off) with
    | none => .fail
    | some x => .go {v.put d x with sp := if pop then u.sp + 8 else u.sp}
  | .callerStackLoad w d off =>
    match u.slots (8 + off.toNat) with
    | none => .fail
    | some x => .go (v.store d w x)
  | _ => .fail

def Sim (ρ : Env) (n : Nat) (start : Regions) (s : MachineState) (tr : Transition) (res : StepResult) : Prop :=
  match tr with
  | .fail => True
  | .trap => match res with
    | .next _ | .halted => False
    | .trap => s.mem.regions = start
    | .fault => True
  | .done x => match res with
    | .next _ | .trap => False
    | .halted => x.eval ρ = s.regs.get .rax
    | .fault => True
  | .go u => match res with
    | .next t => Agrees ρ n start u t
    | .halted | .trap => False
    | .fault => True
  | .fork c l r => match res with
    | .next t => Agrees ρ n start (if c.eval ρ != 0 then l else r) t
    | .halted | .trap => False
    | .fault => True

theorem sim_aluReg {ρ n start u s} (a : Agrees ρ n start u s)
    (op : AluOp) (w : Width) (d src : Reg) :
    Sim ρ n start s (stepAluReg u op w d src)
      (if d == .rsp then .fault else .next {s with
        pc := u.pc + 1
        regs := s.regs.set d (evalAlu op w (s.regs.get d) (s.regs.get src)),
        flags := aluFlags op w (s.regs.get d) (s.regs.get src) s.flags}) := by
  unfold stepAluReg
  split <;> try exact True.intro
  rename_i hw
  by_cases hd : (d == Reg.rsp) = true
  · rw [ite_eq_left hd]; exact True.intro
  rw [ite_eq_right hd]
  simp only [Sim]
  refine ⟨rfl, a.sp, ?_, ?_, a.slots, a.env, a.apart, a.memory⟩
  · simp [SymState.put, RegFile.set, apply_ite (SymExpr.eval ρ), eval_regAlu ρ _ _ _ _ hw, a.reg]
  · intro fw x y hf
    dsimp only at hf
    split at hf <;> try contradiction
    rename_i h
    cases hf
    simp only [eval_regAlu ρ _ _ _ _ hw, a.reg, SymExpr.eval]
    exact bitwise_flags _ _ _ _ _ h

theorem sim_jump {ρ n start s cc w x y t f res}
    (h : Sim ρ n start s (.fork (.cmp cc w x y) t f) res) :
    Sim ρ n start s (jump cc w x y t f) res := by
  unfold jump
  split
  · cases res <;> simp only [Sim, SymExpr.eval, truth] at * <;> try assumption
    split <;> rename_i he <;> simp [he] at h <;> exact h
  exact h

theorem test_eq (w : Width) (x y : Word) :
    cmpFlags w (wordOp .bitAnd w .unsigned x y) 0 = testFlags w x y := by
  cases w <;> simp [wordOp, evalConstBinOp, validWidth, Width.bits, scalarMask, testFlags,
    cmpFlags, readBits, Width.mask64, Width.signBit, Flags.mk.injEq, -BitVec.toNat_and
    ] <;> bv_decide

theorem sim_step {start : Regions} (ρ : Env) (u : SymState) (s : MachineState) (prog : Array Insn) (n : Nat)
    (a : Agrees ρ n start u s) (i : Insn) (fetch : prog[u.pc]? = some i) :
    Sim ρ n start s (stepSym u i) (stepConcrete prog s n) := by
  unfold stepConcrete
  rw [a.pc, fetch]
  dsimp only
  split
  · cases stepSym u i <;> trivial
  have hr := a.reg
  have hf := a.flags
  have hs := a.slots
  have hp := a.sp
  have hm := a.memory
  have hen := a.env
  have sep := a.apart
  cases i
  case aluReg op w d src _ => exact sim_aluReg a op w d src
  case' unary64 d rot _ => cases rot
  all_goals simp only [stepSym, hp] <;> try exact True.intro
  all_goals
    repeat' first | exact True.intro | apply sim_jump | exact hr .rax | (apply Agrees.mk; all_goals try assumption) | (change Sim _ _ _ _ _ _; split)
  all_goals try simp [SymState.store, SymState.put, RegFile.write, RegFile.set, SymExpr.eval, hr, hp,
      apply_ite (SymExpr.eval ρ)]
  all_goals try exact test_eq ..
  all_goals try (rename_i hg _; simp [eval_addr ρ u.reg s _ hg hr])
  all_goals try (rename_i he; rw [hf _ _ _ he]; unfold truth; split <;> simp_all [-hen])
  all_goals try (rename_i he _; rw [hf _ _ _ he]; unfold truth; split <;> simp_all [-hen])
  all_goals try (rename_i hw _; simp [eval_alu ρ _ _ _ _ hw, SymExpr.eval, hr])
  all_goals try (rename_i hw _ _; simp [eval_alu ρ _ _ _ _ hw, SymExpr.eval, hr])
  all_goals try (rename_i hw _; simp [show ∀ x, wordOp .sub _ .unsigned 0#64 x = _ from fun x => neg_eq _ x hw])
  all_goals try (rename_i d _ _ hw _; simp [eval_mul ρ _ (u.reg d) _ _ hw, SymExpr.eval, hr])
  all_goals try (rename_i d _ _ _ hw _; simp [eval_mul ρ _ (u.reg d) _ _ hw, SymExpr.eval, hr])
  case isFalse.mul.isTrue.reg =>
    rename_i hw
    simp [mul_nat ρ _ _ _ hw, hr]
    rcases hw with rfl|rfl <;> intro <;> rfl
  all_goals try (rename_i h _ _ _ he; rw [← hr .rdx, h.2, SymExpr.eval] at he
                 first | have hh := div_eq _ _ _ _ _ h.1 he; simp [hh]
                       | rw [hr] at he; have hh := idiv_eq _ _ _ _ _ h.1 he; simp [hh])
  all_goals try (intro i x z hx hz; unfold keepSlots at hz; split at hz <;>
                 first | contradiction | exact hs i x z hx hz)
  all_goals try (intro i x z hx hz; unfold setSlot at hz; split at hx <;> split at hz <;> grind)
  all_goals try (rename_i hx _ _ _ hz; simp [hs _ _ _ hx hz])
  all_goals try (rename_i hx _ _ _ _ hz; simp [hs _ _ _ hx hz])
  all_goals try (rcases hw with rfl|rfl <;> intros <;> rfl)
  all_goals try simp [highWord]
  all_goals try first | exact hs | (intro; rfl)
  all_goals try (rename_i clean; rw [clean,List.map_nil] at hm; cases hm; rfl)
  all_goals try (rename_i loc clean _ _ _ _ found; rw [a.of_read clean loc found]; exact fun _ => rfl)
  all_goals try
    rename_i loc _ id r found
    have addr := locate_addr hr loc
    simp only [Location.addr] at addr
    simp only [resolve, addr, eval_zext, SymExpr.eval, hr, ← beq_iff_eq (a := _ ) (b := id)]
    apply Written.store hm
    rw [find_regions]; exact found
  case h_1.isTrue.isFalse.reg =>
    rename_i id he cond _
    rw [cond.1,List.map_nil] at hm
    have eq : s.mem.regions = start := by cases hm; rfl
    have base : ρ.base id = globalBase start id := by rw [hen]; rfl
    simp [evalMemAddr, he, cond.2.1, cond.2.2, base, globalBase, eq]
    intro; rfl

/-- A finite execution ending at a successful RET. Faults and explicit traps
    do not return a word and cannot inhabit this relation. -/
inductive Returns (prog : Array Insn) (n : Nat) : MachineState → Word → Prop
  | halt {s} : stepConcrete prog s n = .halted → Returns prog n s (s.regs.get .rax)
  | next {s t v} : stepConcrete prog s n = .next t → Returns prog n t v → Returns prog n s v

/-- A finite execution ending at an explicit UD2, never at a fault. -/
inductive Traps (prog : Array Insn) (n : Nat) : MachineState → Prop
  | here {s} : stepConcrete prog s n = .trap → Traps prog n s
  | next {s t} : stepConcrete prog s n = .next t → Traps prog n t → Traps prog n s

/-- `live` is nonzero exactly where the code returns instead of trapping.
    `value` is the returned word there and has no meaning elsewhere. -/
structure Outcome where
  live : SymExpr
  value : SymExpr
  writes : List (Store SymExpr)

/-- A trapping arm contributes its condition to `live`, but no value. -/
def join (c : SymExpr) (l r : Outcome) : Outcome where
  live := mkIte c l.live r.live
  value :=
    if l.live = .const 0 then r.value
    else if r.live = .const 0 then l.value
    else mkIte c l.value r.value
  writes := if l.live = .const 0 then r.writes else l.writes

theorem join_live (ρ : Env) (c : SymExpr) (l r : Outcome) :
    (join c l r).live.eval ρ = if c.eval ρ != 0 then l.live.eval ρ else r.live.eval ρ :=
  eval_ite ..

theorem join_value (ρ : Env) (c : SymExpr) (l r : Outcome) (h : (join c l r).live.eval ρ ≠ 0) :
    (join c l r).value.eval ρ = if c.eval ρ != 0 then l.value.eval ρ else r.value.eval ρ := by
  rw [join_live] at h
  unfold join
  dsimp only
  split
  · rename_i hl
    rw [hl] at h
    split
    · rename_i hc; rw [ite_eq_left hc] at h; exact absurd rfl h
    · rfl
  split
  · rename_i hr
    rw [hr] at h
    split
    · rfl
    · rename_i hc; rw [ite_eq_right hc] at h; exact absurd rfl h
  exact eval_ite ..

/-- Fuel bounds recursion on each path. The second bound counts forks
    across the entire tree, passing only the unused budget to the other arm. -/
def tvExecMach (prog : Array Insn) (u : SymState) (branches : Nat) : Nat → Option (Outcome × Nat)
  | 0 => none
  | fuel+1 =>
    match prog[u.pc]? with
    | none => none
    | some i =>
      match stepSym u i with
      | .fail => none
      | .trap => some (⟨.const 0,.const 0,[]⟩,branches)
      | .done e => some (⟨.const 1,e,u.writes⟩,branches)
      | .go v => tvExecMach prog v branches fuel
      | .fork c l r =>
        match branches with
        | 0 => none
        | k+1 => do
          let x ← tvExecMach prog l k fuel
          let y ← tvExecMach prog r x.2 fuel
          if x.1.live = .const 0 ∨ y.1.live = .const 0 ∨ x.1.writes = y.1.writes then
            return (join c x.1 y.1, y.2)
          else none

theorem exec_sound {start : Regions} (prog : Array Insn) (n : Nat) (ρ : Env) (u : SymState) (s : MachineState)
    (k fuel : Nat) (e : Outcome × Nat) (v : Word) (agree : Agrees ρ n start u s)
    (ok : tvExecMach prog u k fuel = some e) (run : Returns prog n s v) :
    e.1.live.eval ρ ≠ 0 ∧ e.1.value.eval ρ = v := by
  induction fuel generalizing k u s e with
  | zero => contradiction
  | succ fuel ih =>
    rw [tvExecMach] at ok
    split at ok
    · contradiction
    rename_i i fetch
    have h := sim_step ρ u s prog n agree i fetch
    cases he : stepSym u i <;> rw [he] at h <;> simp only [he, Option.some.injEq] at ok
    · contradiction
    · cases run with
      | halt hr => rw [hr] at h; contradiction
      | next hr _ => rw [hr] at h; contradiction
    · subst e; cases run with
      | halt hr => rw [hr] at h; exact ⟨by simp [SymExpr.eval],h⟩
      | next hr _ => rw [hr] at h; contradiction
    · cases run with
      | halt hr => rw [hr] at h; contradiction
      | next hr rest => rw [hr] at h; exact ih _ _ _ _ h ok rest
    · rename_i c _ _
      cases k with
      | zero => contradiction
      | succ k =>
        simp only [bind, Option.bind_eq_some_iff, pure] at ok
        obtain ⟨x,hx,y,hy,ok⟩ := ok
        split at ok <;> try contradiction
        cases ok
        cases run with
        | halt hr => rw [hr] at h; contradiction
        | next hr rest =>
          rw [hr] at h
          simp only [Sim] at h
          have both : (join c x.1 y.1).live.eval ρ ≠ 0 ∧
              (if c.eval ρ != 0 then x.1.value.eval ρ else y.1.value.eval ρ) = v := by
            rw [join_live]
            split <;> rename_i hc <;> simp only [hc, ↓reduceIte] at h
            · exact ih _ _ _ _ h hx rest
            · exact ih _ _ _ _ h hy rest
          exact ⟨both.1,(join_value _ _ _ _ both.1).trans both.2⟩

theorem exec_trap {start : Regions} (prog : Array Insn) (n : Nat) (ρ : Env) (u : SymState) (s : MachineState)
    (k fuel : Nat) (e : Outcome × Nat) (agree : Agrees ρ n start u s)
    (ok : tvExecMach prog u k fuel = some e) (run : Traps prog n s) : e.1.live.eval ρ = 0 := by
  induction fuel generalizing k u s e with
  | zero => contradiction
  | succ fuel ih =>
    rw [tvExecMach] at ok
    split at ok
    · contradiction
    rename_i i fetch
    have h := sim_step ρ u s prog n agree i fetch
    cases he : stepSym u i <;> rw [he] at h <;> simp only [he, Option.some.injEq] at ok
    · contradiction
    · subst e; rfl
    · cases run with
      | here hr => rw [hr] at h; contradiction
      | next hr _ => rw [hr] at h; contradiction
    · cases run with
      | here hr => rw [hr] at h; contradiction
      | next hr rest => rw [hr] at h; exact ih _ _ _ _ h ok rest
    · cases k with
      | zero => contradiction
      | succ k =>
        simp only [bind, Option.bind_eq_some_iff, pure] at ok
        obtain ⟨x,hx,y,hy,ok⟩ := ok
        split at ok <;> try contradiction
        cases ok
        cases run with
        | here hr => rw [hr] at h; contradiction
        | next hr rest =>
          rw [hr] at h
          simp only [Sim] at h
          rw [join_live]
          split <;> rename_i hc <;> simp only [hc, ↓reduceIte] at h
          · exact ih _ _ _ _ h hx rest
          · exact ih _ _ _ _ h hy rest

/-- Total correctness for accepted code. An explicit trap also preserves the entry
    image. No fault or infinite execution can inhabit this relation. -/
inductive Runs (prog : Array Insn) (n : Nat) (start : Regions) :
    MachineState → Option (Word × List Update) → Prop
  | trap {s} : stepConcrete prog s n = .trap → s.mem.regions = start → Runs prog n start s none
  | halt {s ws} : stepConcrete prog s n = .halted → Written n start ws s.mem.regions →
      Runs prog n start s (some (s.regs.get .rax,ws))
  | next {s t result} : stepConcrete prog s n = .next t → Runs prog n start t result →
      Runs prog n start s result

/-- Execute exactly the given number of nonterminal concrete steps. -/
def advance (prog : Array Insn) (n : Nat) : Nat → MachineState → Option MachineState
  | 0, s => some s
  | k + 1, s => match stepConcrete prog s n with
    | .next t => advance prog n k t
    | _ => none

/-- Extract a concrete final state with the specified return register and a
    byte-for-byte postcondition on every region in the original memory. -/
theorem Runs.post {prog n start s v ws} (run : Runs prog n start s (some (v,ws)))
    {gs} (wf : MemWF n gs ⟨start,0⟩) :
    ∃ fuel t, advance prog n fuel s = some t ∧ stepConcrete prog t n = .halted ∧
      t.regs.get .rax = v ∧ ∀ j r, j < n → start j = some r →
        ∃ u, t.mem.regions j = some u ∧ u.base = r.base ∧ u.len = r.len ∧
          ∀ k, k < r.len → u.bytes k = finalByte (r.base.toNat + k) (r.bytes k) ws := by
  generalize he : some (v,ws) = result at run
  induction run with
  | trap => contradiction
  | @halt s _ halt mem =>
    cases he
    exact ⟨0,s,rfl,halt,rfl,fun _ _ hj hr => mem.bytes wf hj hr⟩
  | next step _ ih =>
    obtain ⟨fuel,t,exec,post⟩ := ih he
    exact ⟨fuel + 1,t,by simp only [advance,step,exec],post⟩

def Outcome.eval (ρ : Env) (e : Outcome) : Option (Word × List Update) :=
  if e.live.eval ρ = 0 then none else some (e.value.eval ρ,e.writes.map (resolve ρ))

theorem join_eval (ρ : Env) (c : SymExpr) (l r : Outcome)
    (agree : l.live = .const 0 ∨ r.live = .const 0 ∨ l.writes = r.writes) :
    (join c l r).eval ρ = if c.eval ρ != 0 then l.eval ρ else r.eval ρ := by
  have hw (h : (join c l r).live.eval ρ ≠ 0) :
      (join c l r).writes = if c.eval ρ != 0 then l.writes else r.writes := by
    rw [join_live] at h
    simp only [join]
    split <;> split <;> simp_all [SymExpr.eval]
    rcases agree with he | he
    · simp [he,SymExpr.eval] at h
    exact he
  unfold Outcome.eval
  split
  · rename_i zero
    rw [join_live] at zero
    split at zero <;> rename_i hc <;> simp only [hc, zero, Bool.false_eq_true, ↓reduceIte]
  · rename_i nz
    rw [join_value ρ c l r nz, hw nz]
    rw [join_live] at nz
    split at nz <;> rename_i hc <;> simp only [hc, nz, Bool.false_eq_true, ↓reduceIte]

theorem exec_total {start : Regions} (prog : Array Insn) (n : Nat) (ρ : Env) (u : SymState) (s : MachineState)
    (k fuel : Nat) (e : Outcome × Nat) (agree : Agrees ρ n start u s)
    (ok : tvExecMach prog u k fuel = some e) (safe : runsSafely prog n fuel s) :
    Runs prog n start s (e.1.eval ρ) := by
  induction fuel generalizing k u s e with
  | zero => contradiction
  | succ fuel ih =>
    rw [tvExecMach] at ok
    split at ok
    · contradiction
    rename_i i fetch
    have h := sim_step ρ u s prog n agree i fetch
    rw [runsSafely] at safe
    replace safe := safe.2
    cases he : stepSym u i <;> rw [he] at h <;> simp only [he, Option.some.injEq] at ok
    · contradiction
    · subst e
      cases step : stepConcrete prog s n <;> rw [step] at h safe <;> try contradiction
      exact .trap step h
    · subst e
      cases step : stepConcrete prog s n <;> rw [step] at h safe <;> try contradiction
      simp only [Outcome.eval, SymExpr.eval, show (1 : Word) ≠ 0 by decide, ↓reduceIte]
      rw [show _ = s.regs.get .rax from h]
      exact .halt step agree.memory
    · cases step : stepConcrete prog s n <;> rw [step] at h safe <;> try contradiction
      exact .next step (ih _ _ _ _ h ok safe)
    · rename_i c _ _
      cases k with
      | zero => contradiction
      | succ k =>
        simp only [bind, Option.bind_eq_some_iff, pure] at ok
        obtain ⟨x,hx,y,hy,ok⟩ := ok
        split at ok <;> try contradiction
        rename_i same
        cases ok
        cases step : stepConcrete prog s n <;> rw [step] at h safe <;> try contradiction
        apply Runs.next step
        simp only [Sim] at h
        rw [join_eval _ _ _ _ same]
        split <;> rename_i hc <;> simp only [hc, ↓reduceIte] at h
        · exact ih _ _ _ _ h hx safe
        · exact ih _ _ _ _ h hy safe

def regIndex : Reg → Nat
  | .rdi => 0 | .rsi => 1 | .rdx => 2 | .rcx => 3 | .r8 => 4 | .r9 => 5
  | r => 256 + r.toNat

def callerArg (k : Int) : Option Nat :=
  if k ≥ 8 ∧ k % 8 = 0 ∧ k ≤ 2000 then some (5 + k.toNat / 8) else none

def initial (shape : Shape) : SymState :=
  { shape, reg := fun r => .param (regIndex r)
    slots := fun k => (callerArg k).map .param }

/-- Extra symbolic variables represent arbitrary scratch and saved registers.
    They are disjoint from all source parameter indices. -/
def extend (ρ : Env) (s : MachineState) : Env :=
  {ρ with arg := fun i => if i < 256 then ρ i else s.regs.get ((Reg.ofNat? (i-256)).getD .rax)}

structure Abi (ρ : Env) (s : MachineState) : Prop where
  pc : s.pc = 0
  sp : s.mem.spDelta = 0
  args : ∀ r, regIndex r < 256 → ρ (regIndex r) = s.regs.get r
  stack : ∀ k i x, callerArg k = some i → s.slots k = some x → ρ i = x

theorem entry_agrees (ρ : Env) (s : MachineState) (h : Abi ρ s) (n : Nat)
    (env : ρ = inputs ρ.arg s.mem.regions n) :
    ∀ shape, Separated shape ρ → Agrees (extend ρ s) n s.mem.regions (initial shape) s := by
  intro shape sep
  refine ⟨h.pc,h.sp,?_,?_,?_,?_,?_,.nil⟩
  · intro r; cases r <;> first | rfl | exact h.args _ (by decide)
  · intros; contradiction
  · intro k e x he hx
    simp [initial] at he
    obtain ⟨i,hi,rfl⟩ := he
    have lt : i < 256 := by unfold callerArg at hi; split at hi <;> simp at hi <;> omega
    simpa [SymExpr.eval, extend, lt] using h.stack k i x hi hx

  · rw [env]
    simp [extend, inputs]
  · simpa [Separated,initial,extend] using sep

theorem extend_ir (p : TvIrProc) (ρ : Env) (s : MachineState) :
    evalTvIr p (extend ρ s) = evalTvIr p ρ := by
  induction p <;> simp_all [evalTvIr, extend]

def symEq (a b : SymExpr) := decide (a = b) || decide (canon a = canon b)

theorem symEq_sound (ρ : Env) (a b : SymExpr) (h : symEq a b) : a.eval ρ = b.eval ρ := by
  simp [symEq] at h
  rcases h with h|h
  · rw [h]
  · rw [← eval_canon ρ a, ← eval_canon ρ b, h]

/-- A source procedure. On a nonzero precondition, return the specified
    word (unless void) and commit the specified writes. Otherwise trap. -/
structure TvSpec where
  pre : TvIrProc := .const 1
  body : TvIrProc := .const 0
  writes : List (Store TvIrProc) := []
  isVoid : Bool := false
  deriving Inhabited

def TvSpec.stores (p : TvSpec) : List (Store SymExpr) :=
  p.writes.map fun (i,off,w,x) => (i,off,w,mkZext w (symEvalTvIr x))

/-- Enough steps for 64 trips plus the exit test, capped independently of
    the number of symbolic branches. Exhaustion is rejection, never success. -/
def tvCheckProc (p : TvSpec) (prog : Array Insn) (shape : Shape := fun _ => .scalar) : Bool :=
  match tvExecMach prog (initial shape) 8192 (min 65536 (65 * prog.size)) with
  | some e => symEq e.1.live (symEvalTvIr p.pre) &&
      (decide (e.1.live = .const 0) ||
        ((p.isVoid || symEq e.1.value (symEvalTvIr p.body)) && decide (e.1.writes = p.stores)))
  | none => false

/-- The total value of the checked graph. Unsafe division is ruled out by
    the separate machine safety proof, even on a path discarded by a branch. -/
def TvIrProc.value (ρ : Env) : TvIrProc → Word
  | .param i => ρ i
  | .const v => v
  | .cast ty x => (evalCast ⟨x.value ρ⟩ .u64 ty).toBitVec
  | .bitNot x => ~~~(x.value ρ)
  | .bin op w s x y => wordOp op w s (x.value ρ) (y.value ρ)
  | .branch c t f => if c.value ρ != 0 then t.value ρ else f.value ρ
  | .memRead i off w => ρ.field i off w
  | .lutRead id w off => ρ.table id w (off.value ρ)

theorem value_eq (ρ : Env) (s : MachineState) (p : TvIrProc) :
    (symEvalTvIr p).eval (extend ρ s) = p.value ρ := by
  induction p <;> simp only [symEvalTvIr, eval_sourceOp, eval_cast, eval_choose, SymExpr.eval,
    TvIrProc.value, *] <;> simp [extend]

abbrev Result := Option (Word × List (Store Word))

def TvSpec.eval (p : TvSpec) (ρ : Env) : Result :=
  if p.pre.value ρ = 0 then none else
    some (p.body.value ρ, p.writes.map fun (i,off,w,x) => (i,off,w,readBits w (x.value ρ)))

def addresses (ρ : Env) (out : Result) : Option (Word × List Update) :=
  out.map fun (v,ws) => (v,ws.map fun (i,off,w,x) => (ρ i + BitVec.ofNat 64 off,w,x))

/-- A successful void return hides only RAX. A trap is still a distinct
    outcome and all stores, including the empty list, must match exactly. -/
def RunsFor (isVoid : Bool) (prog : Array Insn) (n : Nat) (start : Regions)
    (s : MachineState) (result : Option (Word × List Update)) : Prop :=
  if isVoid then
    match result with
    | none => Runs prog n start s none
    | some (_,ws) => ∃ v, Runs prog n start s (some (v,ws))
  else Runs prog n start s result

theorem RunsFor.void_post {prog n start s v ws}
    (run : RunsFor true prog n start s (some (v,ws))) {gs} (wf : MemWF n gs ⟨start,0⟩) :
    ∃ fuel t, advance prog n fuel s = some t ∧ stepConcrete prog t n = .halted ∧
      ∀ j r, j < n → start j = some r →
        ∃ u, t.mem.regions j = some u ∧ u.base = r.base ∧ u.len = r.len ∧
          ∀ k, k < r.len → u.bytes k = finalByte (r.base.toNat + k) (r.bytes k) ws := by
  obtain ⟨_,h⟩ := run
  obtain ⟨fuel,t,steps,ret,_,bytes⟩ := h.post wf
  exact ⟨fuel,t,steps,ret,bytes⟩

theorem tvCheckProc_total {p : TvSpec} {prog : Array Insn} {shape : Shape} (accepted : tvCheckProc p prog shape)
    {ρ : Env} {s : MachineState} (abi : Abi ρ s) {n : Nat} (env : ρ = inputs ρ.arg s.mem.regions n)
    (sep : Separated shape ρ) (safe : ∀ fuel, runsSafely prog n fuel s) :
    RunsFor p.isVoid prog n s.mem.regions s (addresses ρ (p.eval ρ)) := by
  unfold tvCheckProc at accepted
  split at accepted
  · rename_i e ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at accepted
    have run := exec_total prog n _ _ _ _ _ _ (entry_agrees ρ s abi n env shape sep) ok (safe _)
    have live := symEq_sound (extend ρ s) _ _ accepted.1
    rw [Outcome.eval, live, value_eq] at run
    unfold addresses TvSpec.eval
    split <;> rename_i h <;> simp only [h, ↓reduceIte, Option.map_none, Option.map_some] at run ⊢
    · cases p.isVoid <;> exact run
    have nz : e.1.live.eval (extend ρ s) ≠ 0 := by rw [live, value_eq]; exact h
    obtain ⟨ret,writes⟩ := accepted.2.resolve_left (fun eq => nz (by rw [eq]; rfl))
    have stores : List.map (resolve (extend ρ s)) p.stores =
        p.writes.map (fun (i,off,w,x) => (ρ i + BitVec.ofNat 64 off,w,readBits w (x.value ρ))) := by
      rw [TvSpec.stores, List.map_map]
      apply List.map_congr_left
      rintro ⟨i,off,w,x⟩ _
      simp only [Function.comp_apply, resolve, eval_zext, value_eq]
      simp [extend]
    rw [writes, stores] at run
    rw [List.map_map]
    cases hv : p.isVoid
    · have value := symEq_sound (extend ρ s) _ _ (ret.resolve_left (by simp [hv]))
      rw [value, value_eq] at run
      exact run
    · exact ⟨_,run⟩
  · contradiction

/-- Finite executions of the machine code match the source. Neither a wrong
    result nor a missing, misplaced or excessive trap satisfies this. -/
structure Refines (p : TvSpec) (prog : Array Insn) (n : Nat) (ρ : Env) (s : MachineState) : Prop where
  value : p.isVoid = false → ∀ v result, evalTvIr p.body ρ = some v → Returns prog n s result → result = v
  returns : ∀ g result, evalTvIr p.pre ρ = some g → Returns prog n s result → g ≠ 0
  traps : ∀ g, evalTvIr p.pre ρ = some g → Traps prog n s → g = 0
  total : (∀ fuel, runsSafely prog n fuel s) →
    RunsFor p.isVoid prog n s.mem.regions s (addresses ρ (p.eval ρ))

theorem tvCheckProc_sound (p : TvSpec) (prog : Array Insn) {shape : Shape} (accepted : tvCheckProc p prog shape)
    (ρ : Env) (s : MachineState) (abi : Abi ρ s) (n : Nat) (env : ρ = inputs ρ.arg s.mem.regions n)
    (sep : Separated shape ρ) : Refines p prog n ρ s := by
  have total := tvCheckProc_total accepted abi env sep
  unfold tvCheckProc at accepted
  split at accepted
  · rename_i e ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at accepted
    have agree := entry_agrees ρ s abi n env shape sep
    have live := symEq_sound (extend ρ s) _ _ accepted.1
    have source (q : TvIrProc) (v : Word) (h : evalTvIr q ρ = some v) :
        (symEvalTvIr q).eval (extend ρ s) = v :=
      symEvalTvIr_sound q _ _ (by rw [extend_ir, h])
    refine ⟨fun hv v result h run => ?_,fun g result h run => ?_,fun g h run => ?_,total⟩
    · obtain ⟨nz,returned⟩ := exec_sound prog n _ _ _ _ _ _ _ agree ok run
      have ret := (accepted.2.resolve_left (fun eq => nz (by rw [eq]; rfl))).1
      have value := symEq_sound (extend ρ s) _ _ (ret.resolve_left (by simp [hv]))
      rw [← returned, value, source _ _ h]
    · rw [← source _ _ h, ← live]
      exact (exec_sound prog n _ _ _ _ _ _ _ agree ok run).1
    · rw [← source _ _ h, ← live]
      exact exec_trap prog n _ _ _ _ _ _ agree ok run
  · contradiction

end MallowCert.Tv
