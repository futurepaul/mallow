import MallowCert.Lang
import MallowCert.Machine

/-! Translation validation for scalar SysV procedures. The two evaluators share
    word operations, never locations or register allocation decisions. -/
namespace MallowCert.Tv
open Lang

abbrev Word := BitVec 64
abbrev Env := Nat → Word
abbrev TvBinOp := ConstBinOp

def wordOp (op : TvBinOp) (w : Width) (sg : Signedness) (x y : Word) : Word :=
  ((evalConstBinOp op ⟨x⟩ ⟨y⟩ w.bits sg false).getD 0).toBitVec

def truth (p : Bool) : Word := if p then 1 else 0

deriving instance Ord for Width, Signedness, ConstBinOp, Cond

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
  unfold wordOp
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
  | .add | .mul | .bitAnd | .bitOr | .bitXor => true
  | _ => false

theorem comm_eq (op : TvBinOp) (w : Width) (s : Signedness) (x y : Word) (h : commutes op) :
    wordOp op w s x y = wordOp op w s y x := by
  unfold wordOp
  cases op <;> try contradiction
  · rw [Lang.add_comm]
  · rw [Lang.mul_comm]
  · rw [Lang.bitAnd_comm]
  · rw [Lang.bitOr_comm]
  · rw [Lang.bitXor_comm]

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

/-- Compare at the IR compute width. A 64-bit predicate on two explicitly
    extended words realizes exactly this 32-bit comparison. -/
def cmpWord (s : Signedness) (x : SymExpr) :=
  if s = .signed then mkSext .w32 x else mkZext .w32 x

theorem cmp_eq32 (op : TvBinOp) (s : Signedness) (ρ : Env) (x y : SymExpr) (h : comparison op) :
    truth (evalCond (ccOf op s) (cmpFlags .w64 ((cmpWord s x).eval ρ) ((cmpWord s y).eval ρ))) =
      wordOp op .w32 s (x.eval ρ) (y.eval ρ) := by
  cases op <;> try contradiction
  all_goals cases s <;> simp [cmpWord, wordOp, evalConstBinOp, Width.bits, validWidth, scalarMask, lessWord,
    signExtendWord, signExtendBits, truthWord, truth, ccOf, evalCond, cmpFlags, readBits, Width.mask64,
    Width.signBit, -BitVec.toNat_and, ← BitVec.lt_def] <;> bv_decide

def sourceOp (op : TvBinOp) (w : Width) (s : Signedness) (a b : SymExpr) : SymExpr :=
  if op = .and ∧ w = .w64 then choose a (choose b (.const 1) (.const 0)) (.const 0)
  else if op = .or ∧ w = .w64 then choose a (.const 1) (choose b (.const 1) (.const 0))
  else if comparison op ∧ w = .w64 then
    mkIte (.cmp (ccOf op s) .w64 a b) (.const 1) (.const 0)
  else if comparison op ∧ w = .w32 then
    mkIte (.cmp (ccOf op s) .w64 (cmpWord s a) (cmpWord s b)) (.const 1) (.const 0)
  else mkBin op w s a b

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
  · exact eval_bin ..

/-- Source value graph. Edges carrying block parameters are substituted
    simultaneously. A branch holds the two continuation results. -/
inductive TvIrProc where
  | const (v : Word)
  | param (i : Fin 256)
  | cast (ty : ScalarTy) (x : TvIrProc)
  | bitNot (x : TvIrProc)
  | bin (op : TvBinOp) (w : Width) (s : Signedness) (x y : TvIrProc)
  | branch (c t f : TvIrProc)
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
    return (← evalConstBinOp op ⟨x⟩ ⟨y⟩ w.bits s false).toBitVec
  | .branch c t f => do
    if (← evalTvIr c ρ) != 0 then evalTvIr t ρ else evalTvIr f ρ

/-- A comparison materialized as a boolean may instead be consumed
    directly by a branch or CMOV. -/
def symEvalTvIr : TvIrProc → SymExpr
  | .const v => .const v
  | .param i => .param i
  | .cast ty x => mkCast ty (symEvalTvIr x)
  | .bitNot x => .bitNot (symEvalTvIr x)
  | .bin op w s x y => sourceOp op w s (symEvalTvIr x) (symEvalTvIr y)
  | .branch c t f => choose (symEvalTvIr c) (symEvalTvIr t) (symEvalTvIr f)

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
    split at h <;> try contradiction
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
  | .const _ | .ite .. => choose a f t
  | _ => mkIte (.cmp .eq .w64 a (.const 0)) t f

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

def normIte (c t f : SymExpr) : SymExpr :=
  match c with
  | .cmp .eq w a (.const v) => if v = 0 then onZero (narrow w a) t f else mkIte c t f
  | _ => mkIte c t f

@[simp] theorem eval_normIte (ρ : Env) (c t f : SymExpr) :
    (normIte c t f).eval ρ = if c.eval ρ != 0 then t.eval ρ else f.eval ρ := by
  unfold normIte; split
  · split
    · rename_i h; subst h
      rw [eval_onZero, eval_narrow]
      rename_i w a
      simp only [SymExpr.eval]
      have h (x : Word) : (truth (evalCond .eq (cmpFlags w x 0)) != 0) = decide (readBits w x = 0) := by
        cases w <;> simp [truth, evalCond, cmpFlags, readBits, Width.mask64] <;> bv_decide
      simp only [h, decide_eq_true_eq]
    exact eval_ite ..
  exact eval_ite ..

/-- Fold the pair of 0/1 temporaries used to implement eager boolean logic.
    Match only the actual constants, preserving arbitrary bitwise operands. -/
def logic (op : TvBinOp) (w : Width) (s : Signedness) (a b : SymExpr) : SymExpr :=
  match a, b with
  | .ite p (.const i) (.const j), .ite _ (.const k) (.const l) =>
    if i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 1 ∧ w = .w32 then
      if op = .bitOr then mkIte p b (.const 1)
      else if op = .bitAnd then mkIte p (.const 0) b else mkBin op w s a b
    else mkBin op w s a b
  | _, _ => mkBin op w s a b

@[simp] theorem eval_logic (ρ : Env) (op : TvBinOp) (w : Width) (s : Signedness) (a b : SymExpr) :
    (logic op w s a b).eval ρ = wordOp op w s (a.eval ρ) (b.eval ρ) := by
  unfold logic; split
  · split
    · rename_i h; rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
      split
      · subst op; simp only [eval_ite, SymExpr.eval]; (repeat' split) <;> simp [wordOp, evalConstBinOp, validWidth, Width.bits, scalarMask]
      split
      · subst op; simp only [eval_ite, SymExpr.eval]; (repeat' split) <;> simp [wordOp, evalConstBinOp, validWidth, Width.bits, scalarMask]
      exact eval_bin ..
    exact eval_bin ..
  exact eval_bin ..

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
  else mkBin op w s a b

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
  exact eval_bin ..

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
  | _, _ => narrow w a

@[simp] theorem eval_narrowByte (ρ : Env) (w : Width) (a : SymExpr) :
    (narrowByte w a).eval ρ = readBits w (a.eval ρ) := by
  unfold narrowByte; split
  · simp [SymExpr.eval, truth, readBits, Width.mask64, writeBits]; bv_decide
  exact eval_narrow ..

def signedNarrow (w : Width) (a : SymExpr) : SymExpr :=
  match a with
  | .ite c t f => mkIte c (signedNarrow w t) (signedNarrow w f)
  | _ => mkSext w a

@[simp] theorem eval_signedNarrow (ρ : Env) (w : Width) (a : SymExpr) :
    (signedNarrow w a).eval ρ = signExtendBits w (a.eval ρ) := by
  induction a <;> simp only [signedNarrow, eval_sext, eval_ite, SymExpr.eval, *]
  split <;> rfl

def canon : SymExpr → SymExpr
  | .zext w x => narrowByte w (canon x)
  | .sext w x => signedNarrow w (canon x)
  | .partialWrite .w8 old a => partialByte (canon old) (canon a)
  | .bin op w s a b => canonBin op w s (canon a) (canon b)
  | .cmp cc w a b => .cmp cc w (canon a) (canon b)
  | .ite c t f => normIte (canon c) (canon t) (canon f)
  | .bitNot a => .bitNot (canon a)
  | a => a

@[simp] theorem eval_canon (ρ : Env) (a : SymExpr) : (canon a).eval ρ = a.eval ρ := by
  induction a <;> simp [canon, SymExpr.eval, *]
  rename_i w _ _ _ _; cases w <;> simp [canon, SymExpr.eval, *]

def mkAlu (op : AluOp) (w : Width) (x y : SymExpr) : SymExpr :=
  logic (aluOp op) w .unsigned x y

@[simp] theorem eval_alu (ρ : Env) (op : AluOp) (w : Width) (x y : SymExpr) (hw : wide w) :
    (mkAlu op w x y).eval ρ = evalAlu op w (x.eval ρ) (y.eval ρ) := by
  rw [mkAlu, eval_logic, alu_eq op w _ _ hw]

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

structure SymState where
  pc : Nat := 0
  reg : Reg → SymExpr
  flags : Option (Width × SymExpr × SymExpr) := none
  slots : Int → Option SymExpr := fun _ => none
  sp : Int := 0

structure Agrees (ρ : Env) (u : SymState) (s : MachineState) : Prop where
  pc : s.pc = u.pc
  sp : s.mem.spDelta = u.sp
  reg : ∀ i, (u.reg i).eval ρ = s.regs.get i
  flags : ∀ w a b, u.flags = some (w,a,b) → cmpFlags w (a.eval ρ) (b.eval ρ) = s.flags
  slots : ∀ i a x, u.slots i = some a → s.slots i = some x → a.eval ρ = x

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

def stepSym (u : SymState) (i : Insn) : Transition :=
  let r := u.reg
  let v := {u with pc := u.pc + 1}
  let cl := {v with flags := none}
  match i with
  | .ret => .done (r .rax)
  | .trap => .trap
  | .nop | .assertFact .. => .go v
  | .movReg w d a => .go (v.store d w (r a))
  | .movImm w d x => .go (v.store d w (.const (BitVec.ofInt 64 x)))
  | .movzxReg w sw d a => .go (v.store d w (mkZext sw (r a)))
  | .movsxReg w sw d a => .go (v.store d w (mkSext sw (r a)))
  | .xchg w a b => .go ((v.store a w (r b)).store b w (r a))
  | .lea w d m =>
    if m.global = none then .go (v.store d w (address r m)) else .fail
  | .aluReg op w d a =>
    if wide w then .go (cl.put d (mkAlu op w (r d) (r a))) else .fail
  | .aluImm op w d x =>
    if wide w then .go (cl.put d (mkAlu op w (r d) (.const (BitVec.ofInt 64 x)))) else .fail
  | .shlx w d a b => if wide w then .go (v.put d (mkAlu .shl w (r a) (r b))) else .fail
  | .shrx w d a b => if wide w then .go (v.put d (mkAlu .shr w (r a) (r b))) else .fail
  | .sarx w d a b => if wide w then .go (v.put d (mkAlu .sar w (r a) (r b))) else .fail
  | .incDec inc w d =>
    if wide w then .go (cl.put d (mkAlu (if inc then .add else .sub) w (r d) (.const 1))) else .fail
  | .mul w d =>
    if wide w then .go ((cl.put .rax (mkMul w (r .rax) (r d))).store .rdx w (.mulHigh w (r .rax) (r d)))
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
    | some (fw,x,y) => .fork (.cmp cc fw x y) {u with pc} v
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

def Sim (ρ : Env) (s : MachineState) (tr : Transition) (res : StepResult) : Prop :=
  match tr with
  | .fail => True
  | .trap => match res with
    | .next _ | .halted => False
    | .trap | .fault => True
  | .done x => match res with
    | .next _ | .trap => False
    | .halted => x.eval ρ = s.regs.get .rax
    | .fault => True
  | .go u => match res with
    | .next t => Agrees ρ u t
    | .halted | .trap => False
    | .fault => True
  | .fork c l r => match res with
    | .next t => Agrees ρ (if c.eval ρ != 0 then l else r) t
    | .halted | .trap => False
    | .fault => True

theorem test_eq (w : Width) (x y : Word) :
    cmpFlags w (wordOp .bitAnd w .unsigned x y) 0 = testFlags w x y := by
  cases w <;> simp [wordOp, evalConstBinOp, validWidth, Width.bits, scalarMask, testFlags,
    cmpFlags, readBits, Width.mask64, Width.signBit, Flags.mk.injEq, -BitVec.toNat_and
    ] <;> bv_decide

theorem sim_step (ρ : Env) (u : SymState) (s : MachineState) (prog : Array Insn) (n : Nat)
    (a : Agrees ρ u s) (i : Insn) (fetch : prog[u.pc]? = some i) :
    Sim ρ s (stepSym u i) (stepConcrete prog s n) := by
  unfold stepConcrete
  rw [a.pc, fetch]
  dsimp only
  split
  · cases stepSym u i <;> trivial
  have hr := a.reg
  have hf := a.flags
  have hs := a.slots
  have hp := a.sp
  cases i
  case' unary64 d rot _ => cases rot
  all_goals simp only [stepSym, hp] <;> try exact True.intro
  all_goals
    repeat' first | exact True.intro | exact hr .rax | (apply Agrees.mk; all_goals try assumption) | (change Sim _ _ _ _; split)
  all_goals try simp [SymState.store, SymState.put, RegFile.write, RegFile.set, SymExpr.eval, hr, hp,
      apply_ite (SymExpr.eval ρ)]
  all_goals try exact test_eq ..
  all_goals try (rename_i hg _; simp [eval_addr ρ u.reg s _ hg hr])
  all_goals try (rename_i he; rw [hf _ _ _ he]; unfold truth; split <;> simp_all)
  all_goals try (rename_i he _; rw [hf _ _ _ he]; unfold truth; split <;> simp_all)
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
  all_goals first | exact hs | (intro; rfl)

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

/-- A trapping arm contributes its condition to `live`, but no value. -/
def join (c : SymExpr) (l r : Outcome) : Outcome where
  live := mkIte c l.live r.live
  value :=
    if l.live = .const 0 then r.value
    else if r.live = .const 0 then l.value
    else mkIte c l.value r.value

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
      | .trap => some (⟨.const 0,.const 0⟩,branches)
      | .done e => some (⟨.const 1,e⟩,branches)
      | .go v => tvExecMach prog v branches fuel
      | .fork c l r =>
        match branches with
        | 0 => none
        | k+1 => do
          let x ← tvExecMach prog l k fuel
          let y ← tvExecMach prog r x.2 fuel
          return (join c x.1 y.1, y.2)

theorem exec_sound (prog : Array Insn) (n : Nat) (ρ : Env) (u : SymState) (s : MachineState)
    (k fuel : Nat) (e : Outcome × Nat) (v : Word) (agree : Agrees ρ u s)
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
        simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
        obtain ⟨x,hx,y,hy,rfl⟩ := ok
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

theorem exec_trap (prog : Array Insn) (n : Nat) (ρ : Env) (u : SymState) (s : MachineState)
    (k fuel : Nat) (e : Outcome × Nat) (agree : Agrees ρ u s)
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
        simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
        obtain ⟨x,hx,y,hy,rfl⟩ := ok
        cases run with
        | here hr => rw [hr] at h; contradiction
        | next hr rest =>
          rw [hr] at h
          simp only [Sim] at h
          rw [join_live]
          split <;> rename_i hc <;> simp only [hc, ↓reduceIte] at h
          · exact ih _ _ _ _ h hx rest
          · exact ih _ _ _ _ h hy rest

def regIndex : Reg → Nat
  | .rdi => 0 | .rsi => 1 | .rdx => 2 | .rcx => 3 | .r8 => 4 | .r9 => 5
  | r => 256 + r.toNat

def callerArg (k : Int) : Option Nat :=
  if k ≥ 8 ∧ k % 8 = 0 ∧ k ≤ 2000 then some (5 + k.toNat / 8) else none

def initial : SymState :=
  { reg := fun r => .param (regIndex r)
    slots := fun k => (callerArg k).map .param }

/-- Extra symbolic variables represent arbitrary scratch and saved registers.
    They are disjoint from all source parameter indices. -/
def extend (ρ : Env) (s : MachineState) : Env := fun i =>
  if i < 256 then ρ i else s.regs.get ((Reg.ofNat? (i-256)).getD .rax)

structure Abi (ρ : Env) (s : MachineState) : Prop where
  pc : s.pc = 0
  sp : s.mem.spDelta = 0
  args : ∀ r, regIndex r < 256 → ρ (regIndex r) = s.regs.get r
  stack : ∀ k i x, callerArg k = some i → s.slots k = some x → ρ i = x

theorem entry_agrees (ρ : Env) (s : MachineState) (h : Abi ρ s) : Agrees (extend ρ s) initial s := by
  refine ⟨h.pc,h.sp,?_,?_,?_⟩
  · intro r; cases r <;> first | rfl | exact h.args _ (by decide)
  · intros; contradiction
  · intro k e x he hx
    simp [initial] at he
    obtain ⟨i,hi,rfl⟩ := he
    have lt : i < 256 := by unfold callerArg at hi; split at hi <;> simp at hi <;> omega
    simpa [SymExpr.eval, extend, lt] using h.stack k i x hi hx

theorem extend_ir (p : TvIrProc) (ρ : Env) (s : MachineState) :
    evalTvIr p (extend ρ s) = evalTvIr p ρ := by
  induction p <;> simp_all [evalTvIr, extend]

def symEq (a b : SymExpr) := decide (a = b) || decide (canon a = canon b)

theorem symEq_sound (ρ : Env) (a b : SymExpr) (h : symEq a b) : a.eval ρ = b.eval ρ := by
  simp [symEq] at h
  rcases h with h|h
  · rw [h]
  · rw [← eval_canon ρ a, ← eval_canon ρ b, h]

/-- A source procedure. An export with `requires` clauses returns `body` where
    `pre` is nonzero and stops at a trap elsewhere. -/
structure TvSpec where
  pre : TvIrProc := .const 1
  body : TvIrProc
  deriving Inhabited

/-- Finite executions of the machine code match the source. Neither a wrong
    result nor a missing, misplaced or excessive trap satisfies this. -/
structure Refines (p : TvSpec) (prog : Array Insn) (n : Nat) (ρ : Env) (s : MachineState) : Prop where
  value : ∀ v result, evalTvIr p.body ρ = some v → Returns prog n s result → result = v
  returns : ∀ g result, evalTvIr p.pre ρ = some g → Returns prog n s result → g ≠ 0
  traps : ∀ g, evalTvIr p.pre ρ = some g → Traps prog n s → g = 0

def tvCheckProc (p : TvSpec) (prog : Array Insn) : Bool :=
  match tvExecMach prog initial 8192 (min 4096 prog.size) with
  | some e => symEq e.1.live (symEvalTvIr p.pre) && symEq e.1.value (symEvalTvIr p.body)
  | none => false

theorem tvCheckProc_sound (p : TvSpec) (prog : Array Insn) (accepted : tvCheckProc p prog)
    (ρ : Env) (s : MachineState) (abi : Abi ρ s) (n : Nat) : Refines p prog n ρ s := by
  unfold tvCheckProc at accepted
  split at accepted
  · rename_i e ok
    rw [Bool.and_eq_true] at accepted
    have agree := entry_agrees ρ s abi
    have live := symEq_sound (extend ρ s) _ _ accepted.1
    have value := symEq_sound (extend ρ s) _ _ accepted.2
    have source (q : TvIrProc) (v : Word) (h : evalTvIr q ρ = some v) :
        (symEvalTvIr q).eval (extend ρ s) = v :=
      symEvalTvIr_sound q _ _ (by rw [extend_ir, h])
    refine ⟨fun v result h run => ?_,fun g result h run => ?_,fun g h run => ?_⟩
    · rw [← (exec_sound prog n _ _ _ _ _ _ _ agree ok run).2, value, source _ _ h]
    · rw [← source _ _ h, ← live]
      exact (exec_sound prog n _ _ _ _ _ _ _ agree ok run).1
    · rw [← source _ _ h, ← live]
      exact exec_trap prog n _ _ _ _ _ _ agree ok run
  · contradiction

end MallowCert.Tv
