/- Universal certification by path-sensitive symbolic execution. The checking
   budget bounds proof search only. Dynamic execution is not fuel bounded. -/
import MallowCert.PtxMachine

namespace MallowCert.Ptx

def Buffer.valid (b : Buffer) : Prop :=
  0 < b.stride ∧ b.count < 2^64 ∧ b.base + b.bytes < 2^64

instance (b : Buffer) : Decidable b.valid := by unfold Buffer.valid; infer_instance

def separate (b c : Buffer) : Prop :=
  (b.writable = false ∧ c.writable = false) ∨ b.base + b.bytes ≤ c.base ∨ c.base + c.bytes ≤ b.base

instance (b c : Buffer) : Decidable (separate b c) := by unfold separate; infer_instance

def layout (bs : List Buffer) : Bool :=
  bs.all fun b => decide b.valid && bs.all fun c => b.name == c.name || decide (separate b c)

theorem physical_disjoint {bs : List Buffer} (h : layout bs) {b c : Buffer}
    (hb : b ∈ bs) (hc : c ∈ bs) (hne : b.name ≠ c.name)
    (hw : b.writable = true ∨ c.writable = true) :
    b.base + b.bytes ≤ c.base ∨ c.base + c.bytes ≤ b.base := by
  have pair := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h b hb)).2 c hc
  simp [hne, separate] at pair
  grind

/-- Ordered ABI. A lower bound names another buffer whose element count
    this buffer must cover. maxCount is an inclusive policy limit. Stride is
    the element size in bytes: 4 for a word, 1 for a byte, otherwise the
    size of a layout. -/
structure BufferSpec where
  name : String
  writable : Bool
  atLeast : String
  maxCount : Nat
  stride : Nat := 4
  deriving Repr

structure PtxPolicy where
  entry : String
  threads : Nat
  buffers : List BufferSpec
  scalars : List (PtxType × String) := []
  deriving Repr

def conforms (a : Launch) (b : BufferSpec) : Bool :=
  let x := a.buf b.name
  a.buffers.contains x && x.name == b.name && x.stride == b.stride &&
  x.base % 16 == 0 && x.writable == b.writable &&
  (a.buf b.atLeast).count ≤ x.count && x.count ≤ b.maxCount

def launchOK (p : PtxPolicy) (a : Launch) : Bool :=
  0 < a.blocks && a.blocks < 2^31 && layout a.buffers &&
  (a.buffers.map Buffer.name == p.buffers.map BufferSpec.name) &&
  p.buffers.all (conforms a)

structure Valid (m : PtxModule) (p : PtxPolicy) (u : Input) : Prop where
  launch : launchOK p u.launch
  cta : u.cta < u.launch.blocks
  tid : u.tid < m.threads
  threads : m.threads ≤ 1024
  shared : ∀ name size, (name,size) ∈ m.shared →
    u.launch.sharedBase name % 16 = 0 ∧ u.launch.sharedBase name + size < 2^64

def Safe (m : PtxModule) (a : Launch) : Event → Prop
  | .access sp addr t w =>
    addr % t.bytes = 0 ∧ addr + t.bytes < 2^64 ∧
    if sp == .shared then
      ∃ name size, (name,size) ∈ m.shared ∧ a.sharedBase name ≤ addr ∧
        addr + t.bytes ≤ a.sharedBase name + size
    else
      ∃ b ∈ a.buffers, (w = true → b.writable = true) ∧ b.base ≤ addr ∧
        addr + t.bytes ≤ b.base + b.bytes
  | .atomic _ addr _ _ =>
    addr % 4 = 0 ∧ addr + 4 < 2^64 ∧
      ∃ b ∈ a.buffers, b.writable = true ∧ b.base ≤ addr ∧ addr + 4 ≤ b.base + b.bytes
  | .divide d overflow => d ≠ 0 ∧ overflow = false
  | .gather _ addr =>
    addr % 16 = 0 ∧ addr + 16 < 2^64 ∧ ∃ name size, (name,size) ∈ m.shared ∧
      a.sharedBase name ≤ addr ∧ addr + 16 ≤ a.sharedBase name + size
  | .sync .. | .localOp => True

def tidRange (n : Nat) := Interval.range 0#64 (BitVec.ofNat 64 (n-1))

theorem tid_in_range {n i : Nat} (h : i < n) (hn : n ≤ 1024) :
    (tidRange n).contains (BitVec.ofNat 64 i) := by
  simp [tidRange, Interval.contains, Interval.range, BitVec.le_def,
    Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (show n-1 < 2^64 by omega)]
  omega

def PtxModule.regType (m : PtxModule) (r : PtxReg) : Option PtxType :=
  (m.regs.find? fun pair => pair.2.contains r).map Prod.fst

def PtxModule.hasArg (m : PtxModule) : Arg → Bool
  | .symbol s => (m.shared.lookup s).isSome
  | .reg r => (m.regType r).isSome
  | .imm n => n < 2^64
  | .floatBits .. | .special .. => true

def PtxModule.hasPred (m : PtxModule) : Option PtxPred → Bool
  | none => true
  | some (.positive r) | some (.negative r) => m.regType r == some .pred

/-- A memory operand must hold the whole access. Narrow loads may extend into
    a wider register, but neither predicates nor f16 are memory types. -/
def fitsRegister (t rt : PtxType) : Bool :=
  t != .pred && t != .f16 && rt != .pred && rt.bytes ≥ (if t.bytes == 16 then 4 else t.bytes)

def PtxModule.hasWord (m : PtxModule) : Arg → Bool
  | .reg r => (m.regType r).any [.u32,.b32].contains
  | .imm n => n < 2^32
  | _ => false

/-- Resolve declarations including dead blocks.
    In particular a memory address must be a declared 64-bit register. -/
def wellFormed (m : PtxModule) : PtxInsn → Bool
  | .label .. | .barrier | .ret => true
  | .bra p target => m.hasPred p && m.code.contains (.label target)
  | .trap p => m.hasPred p
  | .mem w sp t addr rs =>
    m.regType addr == some .u64 && (!w || sp != .global_cs) &&
    rs.length == (if t.bytes == 16 then 4 else 1) && rs.all fun r =>
      (m.regType r).any (fitsRegister t)
  | .atom op d addr args =>
    m.regType addr == some .u64 && m.hasWord (.reg d) &&
    args.length == op.arity && args.all m.hasWord
  | .mma op d a b c =>
    d.length == 4 && a.length == op.words.1 && b.length == op.words.2 && c.length == 4 &&
    (d ++ a ++ b ++ c).all fun r => m.hasWord (.reg r)
  | .ldmatrix ds addr =>
    m.regType addr == some .u64 && ds.length == 4 && ds.all fun r => m.hasWord (.reg r)
  | .param t d name => m.params.contains (t,name) && m.regType d == some t
  | .setp _cmp _ty d x y => m.regType d == some .pred && m.hasArg x && m.hasArg y
  | .alu op t d args =>
    (m.regType d).any (fun dt => dt.bytes == (if op == .mul_wide then 2*t.bytes else t.bytes)) &&
    args.length == op.arity && args.all m.hasArg
  | .cvt _round t _src d x => (m.regType d).any (·.bytes == t.bytes) && m.hasArg x
  | .warp op d args => (m.regType d).isSome && args.length == op.arity && args.all m.hasArg
  | .unpack lo hi x => m.regType lo == some .b16 && m.regType hi == some .b16 && m.hasArg x

def scalarOK (ty : PtxType) (name : String) : Bool :=
  match ty with
  | .f32 | .u32 | .s32 => true
  | .u64 => !(name.endsWith "_ptr" || name.endsWith "_len")
  | _ => false

def structureOK (m : PtxModule) (p : PtxPolicy) : Bool :=
  m.code.size ≤ 8192 && m.name == p.entry && m.threads == p.threads && 0 < m.threads && m.threads ≤ 1024 &&
  p.scalars.all (fun (t,name) => scalarOK t name) && p.buffers.all (0 < ·.stride) &&
  m.params == (p.buffers.flatMap fun b =>
    [(.u64,"param_" ++ b.name ++ "_ptr"),(.u64,"param_" ++ b.name ++ "_len")]) ++
      p.scalars &&
  (m.params.map Prod.snd).Nodup && (m.shared.map Prod.fst).Nodup &&
  (m.regs.flatMap fun pair => pair.2.map PtxReg.text).Nodup &&
  (m.code.toList.filterMap fun insn =>
    if let .label name := insn then some name else none).Nodup &&
  m.code.all (wellFormed m) && decodePtx (renderPtx m) == some m

abbrev Symbols := PtxReg → Term

def Term.val (u : Input) (x : Term) := x.eval u (fun _ => 0)

def Term.known : Term → Bool
  | .reg .. | .top => false
  | .tri _ x y z => x.known && y.known && z.known
  | .low x => x.known
  | .bin _ x y => x.known && y.known
  | _ => true

def Term.uniform : Term → Bool
  | .idx .. | .sym .. | .load .. | .tid | .reg .. | .top => false
  | .low x => x.uniform
  | .bin _ x y => x.uniform && y.uniform
  | .tri _ x y z => x.uniform && y.uniform && z.uniform
  | _ => true

/-- Fixed by the launch, hence equal in every invocation of one dispatch. -/
def Term.const : Term → Bool
  | .num .. | .grid | .scalar .. | .base .. | .len .. | .shared .. => true
  | .low x => x.const
  | .bin _ x y => x.const && y.const
  | .tri _ x y z => x.const && y.const && z.const
  | _ => false

theorem const_val {x : Term} (h : x.const) {u v : Input} (same : u.launch = v.launch) :
    x.val u = x.val v := by
  unfold Term.val
  induction x <;> simp_all [Term.const,Term.eval]

/-- What all lanes of a group share, including the counters of shared loops. -/
def common (u : Input) : Input := {u with tid := 0, ghosts := fun _ _ => 0}

theorem uniform_val {x : Term} (h : x.uniform) (u : Input) :
    x.val (common u) = x.val u := by
  unfold Term.val
  induction x <;> simp_all [Term.uniform,Term.eval,common]

def narrow : Term → Term
  | .num n => .num (n % 2^32)
  | .low x => .low x
  | x => .low x

theorem narrow_val (x : Term) (u : Input) :
    (narrow x).val u = x.val u % 2^32 := by
  cases x <;> simp [narrow,Term.val,Term.eval]

theorem narrow_known (x : Term) : (narrow x).known = x.known := by
  cases x <;> rfl

def substTerm (s : Symbols) : Term → Term
  | .reg r => s r
  | .idx .. | .sym .. | .load .. | .round .. => .num 0
  | .tri op x y z => .tri op (substTerm s x) (substTerm s y) (substTerm s z)
  | .low x => narrow (substTerm s x)
  | .bin op x y => .bin op (substTerm s x) (substTerm s y)
  | x => x

def Models (u : Input) (s : Symbols) (r : Regs) :=
  ∀ d, (s d).known → r d = (s d).val u

theorem subst_sound {u : Input} {s : Symbols} {r : Regs} (h : Models u s r)
    (x : Term) (k : (substTerm s x).known) :
    x.eval u.real r = (substTerm s x).val u := by
  induction x with
  | idx => simp [Term.eval,Input.real,Term.val,substTerm]
  | reg d => exact h d k
  | low x ih =>
    rw [substTerm,narrow_val,Term.eval,ih (by simpa [substTerm,narrow_known] using k)]
  | tri op x y z ih jh kh =>
    simp only [substTerm,Term.known,Bool.and_eq_true] at k
    rw [Term.eval,ih k.1.1,jh k.1.2,kh k.2]
    rfl
  | bin op x y ih jh =>
    simp only [substTerm,Term.known,Bool.and_eq_true] at k
    rw [Term.eval,ih k.1,jh k.2]
    rfl
  | _ => rfl

theorem model_put {u : Input} {s : Symbols} {r : Regs} (h : Models u s r)
    (d : PtxReg) (x : Term) :
    Models u (put s d (substTerm s x)) (put r d (x.eval u.real r)) := by
  intro i
  unfold put
  split
  · exact subst_sound h x
  · exact h i

abbrev Path := List Term
def Holds (u : Input) (path : Path) := ∀ x ∈ path, x.val u ≠ 0

/-- A comparison, or a conjunction or disjunction of comparisons. -/
def Term.bit : Term → Bool
  | .bin .lt .. | .bin .le .. | .bin .eq .. | .bin .ne .. => true
  | .bin .band x y | .bin .bor x y => x.bit && y.bit
  | _ => false

theorem bit_sound {x : Term} (u : Input) (h : x.bit) : x.val u ≤ 1 := by
  induction x using Term.bit.induct <;> simp only [Term.bit,Bool.and_eq_true] at h <;>
    simp only [Term.val,Term.eval,Bin.eval] at *
  case case5 ih jh => exact Nat.le_trans (Nat.mod_le ..) (Nat.le_trans Nat.and_le_left (ih h.1))
  case case6 x y ih jh =>
    have a := ih h.1
    have b := jh h.2
    generalize x.eval u _ = p at *
    generalize y.eval u _ = q at *
    match p,q with
    | 0,0 | 0,1 | 1,0 | 1,1 => decide
    | _+2,_ | _,_+2 => omega
  all_goals first | contradiction | (split <;> omega)

/-- Facts of a branch on `x`, taken (`true`) or not. A conjunction holds only
    if both tests do. A disjunction fails only if both do, and flags compared
    with zero stand for the test that set them. -/
def assume : Bool → Term → Path → Path
  | true, .bin .band a b, path => assume true a (assume true b path)
  | false, .bin .bor a b, path =>
    if a.bit && b.bit then assume false a (assume false b path) else path
  | w, .bin .eq x y, path =>
    (if w then .bin .eq x y else .bin .ne x y) :: if y == .num 0 && x.bit then assume (!w) x path else path
  | w, .bin .ne x y, path =>
    (if w then .bin .ne x y else .bin .eq x y) :: if y == .num 0 && x.bit then assume w x path else path
  | false, .bin .lt a b, path => .bin .le b a :: path
  | false, .bin .le a b, path => .bin .lt b a :: path
  | true, x, path => x :: path
  | false, _, path => path

theorem Holds.cons {u path x} (h : Holds u path) (hx : Term.val u x ≠ 0) : Holds u (x :: path) :=
  fun _ hy => (List.mem_cons.mp hy).elim (· ▸ hx) (h _)

theorem assume_sound {u} (w : Bool) (x : Term) (path : Path) (hp : Holds u path)
    (hx : if w then x.val u ≠ 0 else x.val u = 0) : Holds u (assume w x path) := by
  induction w, x, path using assume.induct
  case case1 a b path ih jh =>
    have hx : (a.val u &&& b.val u) % 2^32 ≠ 0 := hx
    rw [assume]
    exact jh (ih hp (by simp; intro he; simp [he] at hx)) (by simp; intro he; simp [he] at hx)
  case case2 a b path bits ih jh =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp bits
    have hx : (a.val u ||| b.val u) % 2^32 = 0 := hx
    have := bit_sound u ha
    have := bit_sound u hb
    rw [assume,ite_eq_left bits]
    have : a.val u = 0 ∧ b.val u = 0 := by
      generalize a.val u = p at *
      generalize b.val u = q at *
      match p,q with
      | 0,0 => simp
      | 0,1 | 1,0 | 1,1 => simp at hx
      | _+2,_ | _,_+2 => omega
    exact jh (ih hp this.2) this.1
  case case3 a b path no => rwa [assume,ite_eq_right no]
  case case4 w x y path ih =>
    rw [assume]
    refine Holds.cons ?_ ?_
    · split
      · rename_i h
        obtain ⟨hy,_⟩ := Bool.and_eq_true_iff.mp h
        cases beq_iff_eq.mp hy
        exact ih hp (by cases w <;> simp_all [Term.val,Term.eval,Bin.eval] <;> grind)
      · exact hp
    · cases w <;> simp_all [Term.val,Term.eval,Bin.eval]
  case case5 w x y path ih =>
    rw [assume]
    refine Holds.cons ?_ ?_
    · split
      · rename_i h
        obtain ⟨hy,_⟩ := Bool.and_eq_true_iff.mp h
        cases beq_iff_eq.mp hy
        exact ih hp (by cases w <;> simp_all [Term.val,Term.eval,Bin.eval] <;> grind)
      · exact hp
    · cases w <;> simp_all [Term.val,Term.eval,Bin.eval]
  case case8 => rw [assume] <;> first | assumption | exact hp.cons (by simpa using hx)
  case case9 => rw [assume] <;> assumption
  all_goals
    rw [assume]
    exact hp.cons (by simp_all [Term.val,Term.eval,Bin.eval])

def threadsIV (m : PtxModule) := tidRange m.threads
def blocksIV := Interval.range 0#64 2147483646#64

theorem input_ranges {m p u} (h : Valid m p u) :
    (threadsIV m).contains (BitVec.ofNat 64 u.tid) ∧
    blocksIV.contains (BitVec.ofNat 64 u.cta) ∧ u.cta < 2^31 := by
  have ha := h.launch
  simp only [launchOK,Bool.and_eq_true,decide_eq_true_eq] at ha
  have hc := h.cta
  have : u.cta < 2^31 := by omega
  refine ⟨tid_in_range h.tid h.threads,?_,this⟩
  simp [blocksIV, Interval.range, Interval.contains, BitVec.le_def]
  omega

/-- A loop-carried aligned index leaves space for the next guard. -/
def IndexOK (i : Nat) := i + 4 < 2^32 ∧ i % 4 = 0

def aligned4 : Term → Bool
  | .num n => n % 4 == 0
  | .idx .. => true
  | .low x => aligned4 x
  | .bin .shl _ (.num n) => 2 ≤ n
  | .bin .mul32 _ (.num n) => n % 4 == 0
  | .bin .add32 x (.num c) => aligned4 x && c % 4 == 0
  | _ => false

theorem aligned_sound (u : Input) (x : Term) (h : aligned4 x) : x.val u % 4 = 0 := by
  induction x using aligned4.induct <;> rw [aligned4] at h <;> try contradiction
  case case4 a n =>
    have hn : 2 ≤ min 32 n := by simp at h; omega
    have hd : 4 ∣ 2 ^ min 32 n := Nat.pow_dvd_pow 2 hn
    have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_mul_left _ (a.val u)))
    simp [Term.val,Term.eval,Bin.eval,Nat.shiftLeft_eq] at this ⊢
    omega
  case case5 a n =>
    have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans
      (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)) (Nat.dvd_mul_left _ (a.val u)))
    simp [Term.val,Term.eval,Bin.eval] at this ⊢
    omega
  case case6 a c ih =>
    obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp h
    have := ih ha
    simp [Term.val,Term.eval,Bin.eval] at hc this ⊢
    omega
  all_goals simp_all [Term.val,Term.eval] <;> omega

theorem buffer_facts {m p u} (v : Valid m p u) {b} (hb : b ∈ p.buffers) :
    let a := u.launch
    let x := a.buf b.name
    x ∈ a.buffers ∧ x.valid ∧ x.stride = b.stride ∧ x.base % 16 = 0 ∧
      x.writable = b.writable ∧ (a.buf b.atLeast).count ≤ x.count ∧ x.count ≤ b.maxCount := by
  have ha := v.launch
  simp only [launchOK,Bool.and_eq_true] at ha
  have hc := List.all_eq_true.mp ha.2 b hb
  simp only [conforms,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hx,_⟩,hs⟩,hal⟩,hw⟩,hl⟩,hu⟩ := hc
  have mem := List.mem_of_elem_eq_true hx
  exact ⟨mem,of_decide_eq_true (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp ha.1.1.2 _ mem)).1,hs,hal,hw,hl,hu⟩

theorem test_true {P : Prop} [Decidable P] (h : (if P then 1 else 0 : Nat) ≠ 0) : P := by
  split at h <;> simp_all

/-- The low two bits of an index are zero. A loop counter keeps the residue of
    its first value modulo a step that is a multiple of four. -/
def quad (path : Path) : Term → Bool
  | .num n => n % 4 == 0
  | .idx .. => true
  | .low x => quad path x || path.any fun
    | .bin .eq (.bin .rem32 y (.num n)) (.bin .rem32 first (.num k)) =>
      y == .low x && n == k && n % 4 == 0 && n < 2^32 && aligned4 first
    | _ => false
  | .bin .add32 x y | .bin .sub32 x y | .bin .bor x y => quad path x && quad path y
  | .bin .mul32 x y | .bin .band x y => quad path x || quad path y
  | .bin .shl x (.num n) => 2 ≤ n || quad path x
  | _ => false

theorem quad_sound {u path} (h : Holds u path) (x : Term) (ok : quad path x) : x.val u % 4 = 0 := by
  induction x using quad.induct
  case case10 => unfold quad at ok; split at ok <;> simp_all
  all_goals rw [quad] at ok
  case case1 n => exact beq_iff_eq.mp ok
  case case2 => simp [Term.val,Term.eval]
  case case3 x ih =>
    rcases Bool.or_eq_true_iff.mp ok with ok | ok
    · have := ih ok
      change x.val u % 2^32 % 4 = 0
      omega
    · obtain ⟨t,ht,ok⟩ := List.any_eq_true.mp ok
      split at ok <;> try contradiction
      rename_i y n first k
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨rfl,rfl⟩,four⟩,small⟩,al⟩ := ok
      have eq : x.val u % 2^32 % 2^32 % (n % 2^32) = first.val u % 2^32 % (n % 2^32) := test_true (h _ ht)
      have al := aligned_sound u first al
      have dvd : 4 ∣ n := Nat.dvd_of_mod_eq_zero four
      rw [Nat.mod_mod,Nat.mod_eq_of_lt small] at eq
      have e := congrArg (· % 4) eq
      simp only [Nat.mod_mod_of_dvd _ dvd] at e
      change x.val u % 2^32 % 4 = 0
      omega
  case case4 x y ih jh | case5 x y ih jh =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp ok
    have := ih hx
    have := jh hy
    simp only [Term.val,Term.eval,Bin.eval] at *
    omega
  case case6 x y ih jh =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp ok
    have hx := ih hx
    have hy := jh hy
    change (x.val u ||| y.val u) % 2^32 % 4 = 0
    rw [Nat.mod_mod_of_dvd _ (by decide),show 4 = 2^2 from rfl,Nat.or_mod_two_pow]
    simp only [show 2^2 = 4 from rfl,hx,hy]
    rfl
  case case7 x y ih jh =>
    change x.val u * y.val u % 2^32 % 4 = 0
    rw [Nat.mod_mod_of_dvd _ (by decide),Nat.mul_mod]
    rcases Bool.or_eq_true_iff.mp ok with ok | ok
    · simp [ih ok]
    · simp [jh ok]
  case case8 x y ih jh =>
    change (x.val u &&& y.val u) % 2^32 % 4 = 0
    rw [Nat.mod_mod_of_dvd _ (by decide),show 4 = 2^2 from rfl,Nat.and_mod_two_pow]
    simp only [show 2^2 = 4 from rfl]
    rcases Bool.or_eq_true_iff.mp ok with ok | ok
    · simp [ih ok]
    · simp [jh ok]
  case case9 x n ih =>
    change (x.val u <<< min 32 n) % 2^32 % 4 = 0
    rw [Nat.mod_mod_of_dvd _ (by decide),Nat.shiftLeft_eq,Nat.mul_mod]
    rcases Bool.or_eq_true_iff.mp ok with ok | ok
    · have : 2 ≤ min 32 n := by have := of_decide_eq_true ok; omega
      have : 4 ∣ 2 ^ min 32 n := Nat.pow_dvd_pow 2 this
      rw [Nat.mod_eq_zero_of_dvd this]
      simp
    · simp [ih ok]

def word : Term → Bool
  | .num n => n < 2^32
  | .low .. | .bin .add32 .. | .bin .mul32 .. => true
  | _ => false

theorem word_sound {x : Term} (u : Input) (h : word x) : x.val u < 2^32 := by
  unfold word at h
  split at h <;> simp [Term.val,Term.eval,Bin.eval] at * <;> omega

def below (path : Path) (a b : Term) : Bool :=
  a == b || path.contains (.bin .le a b) || match a,b with
    | .num m,.num n => m ≤ n
    | .low x,y => x == y
    | _,_ => false

theorem below_sound {u path a b} (h : Holds u path) (ok : below path a b) :
    a.val u ≤ b.val u := by
  simp only [below,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
  rcases ok with (rfl|hp)|ok
  · exact Nat.le_refl _
  · exact test_true (h _ hp)
  · split at ok <;> try contradiction
    · exact of_decide_eq_true ok
    · cases beq_iff_eq.mp ok
      exact Nat.mod_le _ _

/-- Offsets are added modulo 2^32. This can only reduce the upper bound. -/
def offsetOK (i base : Term) (w span : Nat) : Bool :=
  (i == base && w ≤ span) || match i,base with
  | .num j,.num k => j + w ≤ k + span
  | .low (.bin .add32 x (.num c)),_ => narrow x == base && c + w ≤ span
  | _,_ => false

theorem offset_sound {i base w span} (u : Input) (ok : offsetOK i base w span) :
    i.val u + w ≤ base.val u + span := by
  simp only [offsetOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  rcases ok with ⟨rfl,hle⟩ | ok
  · omega
  split at ok <;> try contradiction
  · exact of_decide_eq_true ok
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨rfl,hc⟩ := ok
  rw [narrow_val]
  simp [Term.val,Term.eval,Bin.eval]
  omega

def windowOK (i lhs : Term) (w extra : Nat) : Bool :=
  offsetOK i lhs w extra || match lhs with
  | .bin .add64 base (.num k) =>
    word base && k ≤ 2^32 && offsetOK i base w (k+extra)
  | _ => false

theorem window_sound {i lhs w extra} (u : Input) (ok : windowOK i lhs w extra) :
    i.val u + w ≤ lhs.val u + extra := by
  rcases Bool.or_eq_true_iff.mp ok with ok|ok
  · exact offset_sound u ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hw,hk⟩,ho⟩ := ok
  have hs := word_sound u hw
  have hoff := offset_sound u ho
  simp only [Term.val,Term.eval,Bin.eval] at hs hoff ⊢
  omega

def constOK (i limit : Term) (w : Nat) : Bool :=
  match i,limit with
  | .num j,.num n => j + w ≤ n
  | .low (.bin .band _ (.num mask)),.num n => mask + w ≤ n
  | _,_ => false

theorem const_sound {i limit w} (u : Input) (ok : constOK i limit w) :
    i.val u + w ≤ limit.val u := by
  unfold constOK at ok
  split at ok <;> try contradiction
  · exact of_decide_eq_true ok
  · rename_i x mask n
    have := @Nat.and_le_right (x.val u) mask
    simp [Term.val,Term.eval,Bin.eval] at *
    omega

/-- Compare the *wide* area. A truncated u32 area alone proves
    nothing unless the dimensions establish that it did not overflow. -/
def areaOK (path : Path) (rows cols limit : Term) :=
  word rows && word cols && (below path (.bin .mul64 rows cols) limit ||
    match rows,cols with
    | .num m,.num n => m*n < 2^32 &&
      (below path (.num (m*n)) limit ||
       below path (.low (.bin .mul32 rows cols)) limit)
    | _,_ => false)

theorem area_sound {u path rows cols limit} (h : Holds u path)
    (ok : areaOK path rows cols limit) : rows.val u * cols.val u ≤ limit.val u := by
  obtain ⟨hw,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp hw
  rcases Bool.or_eq_true_iff.mp ok with wide|small
  · have bound := below_sound h wide
    have sz : rows.val u * cols.val u < 2^64 := by
      change _ < 2^32 * 2^32
      exact Nat.mul_lt_mul_of_lt_of_lt (word_sound u hr) (word_sound u hc)
    change (rows.val u * cols.val u) % 2^64 ≤ limit.val u at bound
    rwa [Nat.mod_eq_of_lt sz] at bound
  · split at small <;> try contradiction
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at small
    rcases small with ⟨hn,hb|hb⟩
    all_goals
      have := below_sound h hb
      simp [Term.val,Term.eval,Bin.eval] at this ⊢
      omega

theorem rectangular_index {r c rows cols : Nat} (hr : r < rows) (hc : c < cols) :
    r * cols + c < rows * cols := by
  have := Nat.mul_le_mul_right cols hr
  rw [Nat.succ_mul] at this
  omega

theorem rectangular_no_wrap {r c rows cols : Nat} (hr : r < rows) (hc : c < cols)
    (fits : rows * cols ≤ 2^32) :
    (r * cols % 2^32 + c) % 2^32 = r * cols + c := by
  have := rectangular_index hr hc
  omega

def rowOK (path : Path) (r cols c limit : Term) :=
  word r && word c && path.contains (.bin .lt c cols) &&
    path.any fun test => match test with
    | .bin .lt j rows => j == r && areaOK path rows cols limit
    | _ => false

theorem row_sound {u path r cols c limit} (h : Holds u path) (ok : rowOK path r cols c limit) :
    r.val u * cols.val u + c.val u < limit.val u := by
  simp only [rowOK,Bool.and_eq_true,List.contains_iff_mem,List.any_eq_true] at ok
  obtain ⟨⟨_,hc⟩,t,ht,hr⟩ := ok
  split at hr <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq] at hr
  obtain ⟨rfl,area⟩ := hr
  apply Nat.lt_of_lt_of_le _ (area_sound h area)
  exact rectangular_index (test_true (h _ ht)) (test_true (h _ hc))

def rectOK (path : Path) (i limit : Term) : Bool :=
  match i with
  | .low (.bin .add32 (.bin .mul32 r n) c)
  | .low (.bin .add32 (.low (.bin .mul32 r n)) c) => rowOK path r n c limit
  | _ => false

theorem rect_sound {u path i limit} (h : Holds u path) (ok : rectOK path i limit) :
    i.val u + 1 ≤ limit.val u := by
  unfold rectOK at ok
  split at ok <;> try contradiction
  all_goals
    have := row_sound h ok
    simp [Term.val,Term.eval,Bin.eval] at this ⊢
    omega

def covers (path : Path) (i limit : Term) (w : Nat) : Bool :=
  constOK i limit w || path.any fun test => match test with
    | .bin .lt lhs rhs => below path rhs limit && windowOK i lhs w 1
    | .bin .le lhs rhs => below path rhs limit && windowOK i lhs w 0
    | _ => false

theorem covers_sound {u path i limit w} (h : Holds u path) (ok : covers path i limit w) :
    i.val u + w ≤ limit.val u := by
  rcases Bool.or_eq_true_iff.mp ok with hc | ok
  · exact const_sound u hc
  obtain ⟨test,ht,hg⟩ := List.any_eq_true.mp ok
  split at hg <;> try contradiction
  all_goals
    obtain ⟨hb,hw⟩ := Bool.and_eq_true_iff.mp hg
    have := below_sound h hb
    have := window_sound u hw
    have hh := h _ ht
    simp only [Term.val,Term.eval,Bin.eval] at *
    have := test_true hh
    omega

/-- A field lies wholly inside its element and is naturally aligned in every
    element. Layout alignment is thus checked here, not trusted. -/
def fieldOK (stride offset width : Nat) : Bool :=
  offset + width ≤ stride && stride % width == 0 && offset % width == 0 && 16 % width == 0

/-- One byte at a constant distance from an index, as in a word that is read
    byte by byte. A sum that wraps lands below the bound as well. -/
def byteOK (path : Path) (i limit : Term) : Bool :=
  match i with
  | .bin .add64 x (.num c) => covers path x limit (c+1)
  | _ => false

theorem byte_sound {u path i limit} (h : Holds u path) (ok : byteOK path i limit) :
    i.val u + 1 ≤ limit.val u := by
  unfold byteOK at ok
  split at ok <;> try contradiction
  rename_i x c
  have := covers_sound h ok
  have := Nat.mod_le (x.val u + c) (2^64)
  change (x.val u + c) % 2^64 + 1 ≤ _
  omega

/-- Element `i` plus a byte offset, with `limit` counting elements. Only
    word arrays permit one access to span four consecutive elements. -/
def extentOK (path : Path) (i limit : Term) (stride offset width : Nat) : Bool :=
  (fieldOK stride offset width && (covers path i limit 1 || rectOK path i limit)) ||
  (stride == 4 && offset == 0 && width == 16 && quad path i && covers path i limit 4) ||
  (stride == 1 && offset == 0 && width == 1 && byteOK path i limit)

theorem field_sound {i limit base stride offset width : Nat} (al : base % 16 = 0)
    (hi : i + 1 ≤ limit) (ok : fieldOK stride offset width) :
    i * stride + offset + width ≤ limit * stride ∧
      (base + (i * stride + offset)) % width = 0 := by
  simp only [fieldOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨fit,hs⟩,ho⟩,hw⟩ := ok
  have room := Nat.mul_le_mul_right stride hi
  rw [Nat.succ_mul] at room
  refine ⟨by omega,Nat.mod_eq_zero_of_dvd ?_⟩
  exact Nat.dvd_add
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hw) (Nat.dvd_of_mod_eq_zero al))
    (Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero hs) i)
      (Nat.dvd_of_mod_eq_zero ho))

theorem extent_sound {u path i limit stride offset width base} (h : Holds u path)
    (al : base % 16 = 0) (ok : extentOK path i limit stride offset width) :
    i.val u * stride + offset + width ≤ limit.val u * stride ∧
      (base + (i.val u * stride + offset)) % width = 0 := by
  simp only [extentOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with (⟨hf,hc|hr⟩|⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,ha⟩,hc⟩)|⟨⟨⟨rfl,rfl⟩,rfl⟩,hb⟩
  · exact field_sound al (covers_sound h hc) hf
  · exact field_sound al (rect_sound h hr) hf
  · have := quad_sound h _ ha
    have := covers_sound h hc
    omega
  · have := byte_sound h hb
    omega

/-- Recover an element index from the emitted, scaled byte offset.
    Literal products must fit before truncation, even if wrapping would
    put the address back inside the allocation. -/
def scaled (stride : Nat) : Term → Option Term
  | .bin .wide i (.num k) => if k == stride && k < 2^32 then some (narrow i) else none
  | .bin .mul64 (.num i) (.num k) =>
    if i*k < 2^64 && i*k % stride == 0 then some (.num (i*k/stride)) else none
  | .bin .mul64 i (.num k) => if k == stride then some i else none
  | .num n => if n % stride == 0 then some (.num (n/stride)) else none
  | _ => none

/-- A 64-bit product is exact only below 2^64. The caller discharges that
    premise from the element bound and the size of the allocation. -/
theorem scaled_sound {stride : Nat} {x i : Term} (u : Input) (ok : scaled stride x = some i)
    (fits : i.val u * stride < 2^64) : x.val u = i.val u * stride := by
  unfold scaled at ok
  split at ok <;> try contradiction
  all_goals
    split at ok <;> try contradiction
    rename_i hk
    cases Option.some.inj ok
  · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hk
    obtain ⟨rfl,hk⟩ := hk
    rw [narrow_val]
    simp [Term.val,Term.eval,Bin.eval,Nat.mod_eq_of_lt hk]
  · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hk
    simp only [Term.val,Term.eval,Bin.eval]
    rw [Nat.mod_eq_of_lt hk.1,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hk.2)]
  · cases beq_iff_eq.mp hk
    exact Nat.mod_eq_of_lt fits
  · exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hk))).symm

/-- Split `index * stride + offset`. A constant of a whole element or more is
    never a field offset, so it cannot stand in for a larger index. Bytes
    are their own index and carry no scale. -/
def elementAt (stride : Nat) (x : Term) : Option (Term × Nat) :=
  if stride == 1 then some (x,0) else match x with
  | .bin .add64 x (.num c) => if c < stride then (scaled stride x).map (·,c) else none
  | x => (scaled stride x).map (·,0)

theorem element_at_sound {stride : Nat} {x i : Term} {c : Nat} (u : Input)
    (ok : elementAt stride x = some (i,c)) (fits : i.val u * stride + c < 2^64) :
    x.val u = i.val u * stride + c := by
  unfold elementAt at ok
  split at ok
  · rename_i one
    cases Option.some.inj ok
    simp [beq_iff_eq.mp one]
  split at ok
  · split at ok <;> try contradiction
    obtain ⟨j,hj,he⟩ := Option.map_eq_some_iff.mp ok
    cases he
    have := scaled_sound u hj (by omega)
    simp only [Term.val,Term.eval,Bin.eval] at this fits ⊢
    omega
  · obtain ⟨j,hj,he⟩ := Option.map_eq_some_iff.mp ok
    cases he
    exact scaled_sound u hj (by omega)

def globalOK (p : PtxPolicy) (path : Path) (name : String) (x : Term)
    (width : Nat) (w : Bool) : Bool :=
  p.buffers.any fun b => b.name == name && (!w || b.writable) &&
    (elementAt b.stride x).any fun e =>
      extentOK path e.1 (.len b.atLeast) b.stride e.2 width ||
      extentOK path e.1 (.len b.name) b.stride e.2 width

theorem global_bounds {m p u path name x w width} (v : Valid m p u) (h : Holds u path)
    (ok : globalOK p path name x width w) :
    let b := u.launch.buf name
    b ∈ u.launch.buffers ∧ (w = true → b.writable = true) ∧
      (Term.bin .add64 (.base name) x).val u = b.base + x.val u ∧
      x.val u + width ≤ b.bytes ∧ (b.base + x.val u) % width = 0 ∧ b.base + b.bytes < 2^64 := by
  simp only [globalOK,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',beq_iff_eq,Option.any_eq_true] at ok
  obtain ⟨b,hb,⟨rfl,hw⟩,⟨i,c⟩,hi,cases⟩ := ok
  obtain ⟨mem,⟨_,_,endLt⟩,stride,al,wr,hl,_⟩ := buffer_facts v hb
  have endLt' := endLt
  rw [Buffer.bytes,stride] at endLt
  suffices bound : i.val u * b.stride + c + width ≤ (u.launch.buf b.name).count * b.stride ∧
      ((u.launch.buf b.name).base + (i.val u * b.stride + c)) % width = 0 by
    rw [← element_at_sound u hi (by omega)] at bound
    refine ⟨mem,by grind,?_,by rw [Buffer.bytes,stride]; exact bound.1,bound.2,endLt'⟩
    simp only [Term.val,Term.eval,Bin.eval] at bound ⊢
    exact Nat.mod_eq_of_lt (by omega)
  rcases cases with hp | hp
  · obtain ⟨hle,ha⟩ := extent_sound h al hp
    exact ⟨Nat.le_trans hle (Nat.mul_le_mul_right b.stride hl),ha⟩
  · exact extent_sound h al hp

theorem global_sound {m p u path name x t w sp} (v : Valid m p u) (h : Holds u path)
    (hs : (sp == Space.shared) = false)
    (ok : globalOK p path name x (PtxType.bytes t) w) :
    Safe m u.launch (.access sp ((Term.bin .add64 (.base name) x).val u) t w) := by
  obtain ⟨mem,wr,eq,fit,al,small⟩ := global_bounds v h ok
  simp only [Safe,hs,Bool.false_eq_true,↓reduceIte]
  rw [eq]
  exact ⟨al,by omega,_,mem,wr,by omega,by omega⟩

def tidTerm := Term.low .tid

/-- Intersect the launch interval with every dominating unsigned tid test. -/
def tidUpper (m : PtxModule) : Path → Nat
  | [] => (threadsIV m).hi.toNat
  | x :: xs => match x with
    | .bin .lt (.low .tid) (.num n) => min (n-1) (tidUpper m xs)
    | _ => tidUpper m xs

theorem tid_upper_sound {m p u path} (v : Valid m p u) (h : Holds u path) :
    u.tid ≤ tidUpper m path := by
  have := v.tid
  have := v.threads
  induction path with
  | nil =>
    have hi := (input_ranges v).1.2
    rw [BitVec.le_def,BitVec.toNat_ofNat] at hi
    rw [tidUpper]
    omega
  | cons x xs ih =>
    have hx := h x (by simp)
    have htail := ih (fun _ hmem => h _ (List.mem_cons_of_mem _ hmem))
    unfold tidUpper
    split
    · simp [Term.val,Term.eval,Bin.eval] at hx
      have := test_true hx
      omega
    · exact htail

def sharedLimit (m : PtxModule) (path : Path) : Term → Option Nat
  | .bin .mul64 (.num 0) _ => some 0
  | .bin .wide (.low .cta) (.num 4) => some (blocksIV.hi.toNat * 4)
  | .bin .wide (.low .tid) (.num 4) =>
    some (tidUpper m path * 4)
  | .bin .wide (.low (.bin .shr (.low .tid) (.num 5))) (.num 4) =>
    some ((tidUpper m path / 32) * 4)
  | _ => none

theorem shared_limit_sound {m p u path x n} (v : Valid m p u) (h : Holds u path)
    (ok : sharedLimit m path x = some n) (ha : n % 4 = 0) :
    x.val u ≤ n ∧ x.val u % 4 = 0 := by
  have hi := tid_upper_sound v h
  have hc := (input_ranges v).2.1.2
  rw [BitVec.le_def,BitVec.toNat_ofNat] at hc
  have := (input_ranges v).2.2
  have := v.tid
  have := v.threads
  unfold sharedLimit at ok
  split at ok <;> try contradiction
  all_goals
    simp only [Option.some.injEq] at ok
    subst n
    simp [Term.val,Term.eval,Bin.eval,Nat.shiftRight_eq_div_pow] at *
    <;> omega

def lesser : Option Nat → Option Nat → Option Nat
  | some a,some b => some (min a b)
  | some a,none | none,some a => some a
  | none,none => none

theorem lesser_sound {v : Nat} {a b : Option Nat} (ha : ∀ n, a = some n → v ≤ n)
    (hb : ∀ n, b = some n → v ≤ n) : ∀ n, lesser a b = some n → v ≤ n := by
  intro n h
  cases a <;> cases b <;> simp_all [lesser]
  omega

/-- The best literal bound of `x` among the branch facts. -/
def factual (path : Path) (x : Term) : Option Nat :=
  path.foldl (fun best f => lesser best (match f with
    | .bin .lt y (.num n) => if y == x then some (n-1) else none
    | .bin .le y (.num n) | .bin .eq y (.num n) => if y == x then some n else none
    | _ => none)) none

theorem factual_sound {u path} (h : Holds u path) (x : Term) :
    ∀ n, factual path x = some n → x.val u ≤ n := by
  unfold factual
  suffices all : ∀ (best : Option Nat), (∀ n, best = some n → x.val u ≤ n) →
      ∀ n, path.foldl _ best = some n → x.val u ≤ n from all none (by simp)
  induction path with
  | nil => exact fun _ hb => hb
  | cons f fs ih =>
    intro best hb
    rw [List.foldl_cons]
    refine ih (fun _ m => h _ (List.mem_cons_of_mem _ m)) _ (lesser_sound hb fun n hn => ?_)
    have hf := h f (by simp)
    split at hn <;> try contradiction
    all_goals
      split at hn <;> try contradiction
      rename_i hy
      cases beq_iff_eq.mp hy
      cases Option.some.inj hn
      have := test_true hf
      simp only [Term.val,Term.eval] at this ⊢
      omega

/-- A literal upper bound of an index, from its lane, masks and shifts, and
    from the guards of enclosing branches and loops. -/
def upper (m : PtxModule) (path : Path) : Term → Option Nat
  | .num n => some n
  | .tid => some (m.threads - 1)
  | .low x => lesser (lesser (upper m path x) (some (2^32-1))) (factual path (.low x))
  | .bin op x y =>
    let a := upper m path x
    let b := upper m path y
    let both := fun f : Nat → Nat → Nat => a.bind fun i => b.map (f i)
    let bound := match op,y with
      | .add32,_ | .add64,_ => both (· + ·)
      | .mul32,_ | .mul64,_ | .wide,_ => both (· * ·)
      | .band,_ | .min32,_ => lesser a b
      | .shl,.num k => a.map (· * 2^(min 32 k))
      | .shr,.num k => a.map (· / 2^(min 32 k))
      | .div32,.num k => if k < 2^32 then a.map (· / k) else none
      | .rem32,.num k => if 0 < k && k < 2^32 then lesser a (some (k-1)) else a
      | _,_ => none
    lesser bound (factual path (.bin op x y))
  | _ => none

theorem upper_sound {m p u path} (v : Valid m p u) (h : Holds u path) (x : Term) :
    ∀ n, upper m path x = some n → x.val u ≤ n := by
  induction x with
  | num k => intro n e; cases Option.some.inj e; exact Nat.le_refl _
  | tid =>
    intro n e
    cases Option.some.inj e
    have := v.tid
    simp only [Term.val,Term.eval]
    omega
  | low x ih =>
    refine lesser_sound (lesser_sound (fun n e => ?_) fun n e => ?_) (factual_sound h _)
    · exact Nat.le_trans (Nat.mod_le ..) (ih n e)
    · cases Option.some.inj e
      change x.val u % 2^32 ≤ _
      omega
  | bin op x y ih jh =>
    refine lesser_sound (fun n e => ?_) (factual_sound h _)
    have both {f : Nat → Nat → Nat} (e : ((upper m path x).bind fun i => (upper m path y).map (f i)) = some n) :
        ∃ i j, x.val u ≤ i ∧ y.val u ≤ j ∧ f i j = n := by
      obtain ⟨i,hi,e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨j,hj,e⟩ := Option.map_eq_some_iff.mp e
      exact ⟨i,j,ih i hi,jh j hj,e⟩
    change op.eval (x.val u) (y.val u) ≤ n
    dsimp only at e
    split at e
    · obtain ⟨i,j,hi,hj,rfl⟩ := both e
      exact Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add hi hj)
    · obtain ⟨i,j,hi,hj,rfl⟩ := both e
      exact Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add hi hj)
    · obtain ⟨i,j,hi,hj,rfl⟩ := both e
      exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul hi hj)
    · obtain ⟨i,j,hi,hj,rfl⟩ := both e
      exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul hi hj)
    · obtain ⟨i,j,hi,hj,rfl⟩ := both e
      exact Nat.mul_le_mul (Nat.le_trans (Nat.mod_le ..) hi) (Nat.le_trans (Nat.mod_le ..) hj)
    · refine lesser_sound (v := (x.val u &&& y.val u) % 2^32) (fun k ek => ?_) (fun k ek => ?_) n e
      · exact Nat.le_trans (Nat.mod_le ..) (Nat.le_trans Nat.and_le_left (ih k ek))
      · exact Nat.le_trans (Nat.mod_le ..) (Nat.le_trans Nat.and_le_right (jh k ek))
    · refine lesser_sound (v := min (x.val u % 2^32) (y.val u % 2^32)) (fun k ek => ?_) (fun k ek => ?_) n e
      · exact Nat.le_trans (Nat.min_le_left ..) (Nat.le_trans (Nat.mod_le ..) (ih k ek))
      · exact Nat.le_trans (Nat.min_le_right ..) (Nat.le_trans (Nat.mod_le ..) (jh k ek))
    · obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp e
      change (x.val u <<< _) % 2^32 ≤ _
      rw [Nat.shiftLeft_eq]
      exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul_right _ (ih i hi))
    · obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp e
      change (x.val u % 2^32) >>> _ ≤ _
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div_right (Nat.le_trans (Nat.mod_le ..) (ih i hi))
    · split at e <;> try contradiction
      rename_i k small
      obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp e
      change x.val u % 2^32 / (k % 2^32) ≤ _
      rw [Nat.mod_eq_of_lt small]
      exact Nat.div_le_div_right (Nat.le_trans (Nat.mod_le ..) (ih i hi))
    · rename_i k
      have le : x.val u % 2^32 % (k % 2^32) ≤ x.val u :=
        Nat.le_trans (Nat.mod_le ..) (Nat.mod_le ..)
      change x.val u % 2^32 % (k % 2^32) ≤ n
      split at e
      · rename_i hk
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hk
        refine lesser_sound (fun j ej => Nat.le_trans le (ih j ej)) (fun j ej => ?_) n e
        cases Option.some.inj ej
        have := Nat.mod_lt (x.val u % 2^32) (show 0 < k % 2^32 by omega)
        omega
      · exact Nat.le_trans le (ih n e)
    · contradiction
  | _ => intro n e; contradiction

/-- A word, or an aligned row of four, whose largest offset is inside. -/
def boundedOK (m : PtxModule) (path : Path) (i : Term) (width size : Nat) : Bool :=
  (upper m path i).any fun n =>
    (width == 4 && n*4 + 4 ≤ size) || (width == 16 && quad path i && n/4*16 + 16 ≤ size)

theorem bounded_sound {m p u path i width size base} (v : Valid m p u) (h : Holds u path)
    (al : base % 16 = 0) (ok : boundedOK m path i width size) :
    i.val u * 4 + 0 + width ≤ size ∧ (base + (i.val u * 4 + 0)) % width = 0 := by
  simp only [boundedOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Option.any_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨n,hn,ok⟩ := ok
  have := upper_sound v h i n hn
  rcases ok with ⟨rfl,fit⟩ | ⟨⟨rfl,ha⟩,fit⟩
  · omega
  · have := quad_sound h i ha
    omega

def sharedOK (m : PtxModule) (path : Path) (name : String) (x : Term) (width : Nat) : Bool :=
  m.shared.any fun b => b.1 == name && (
    (width == 4 && (sharedLimit m path x).any fun n => n % 4 == 0 && n + 4 ≤ b.2) ||
    (elementAt 4 x).any fun e => extentOK path e.1 (.num (b.2/4)) 4 e.2 width ||
      (e.2 == 0 && boundedOK m path e.1 width b.2))

theorem shared_sound {m p u path name x t w} (v : Valid m p u) (h : Holds u path)
    (ok : sharedOK m path name x (PtxType.bytes t)) :
    Safe m u.launch (.access .shared ((Term.bin .add64 (.shared name) x).val u) t w) := by
  simp only [sharedOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Option.any_eq_true,
    List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨name,size⟩,hb,rfl,cases⟩ := ok
  obtain ⟨al,bound⟩ := v.shared name size hb
  suffices safe : x.val u + t.bytes ≤ size ∧
      (u.launch.sharedBase name + x.val u) % t.bytes = 0 ∧ 0 < t.bytes by
    simp only [Safe,Term.val,Term.eval,Bin.eval,show (Space.shared == Space.shared) = true from rfl,↓reduceIte] at safe ⊢
    rw [Nat.mod_eq_of_lt (show u.launch.sharedBase name + x.eval u (fun _ => 0) < 2^64 by omega)]
    exact ⟨safe.2.1,by omega,name,size,hb,by omega,by omega⟩
  rcases cases with ⟨ht,n,hn,ha,hs⟩ | he
  · obtain ⟨hx,hal⟩ := shared_limit_sound v h hn ha
    rw [ht]
    omega
  · obtain ⟨⟨i,c⟩,hi,he⟩ := he
    have ⟨small,ha⟩ : i.val u * 4 + c + t.bytes ≤ size ∧
        (u.launch.sharedBase name + (i.val u * 4 + c)) % t.bytes = 0 := by
      rcases he with he | ⟨rfl,he⟩
      · obtain ⟨hle,ha⟩ := extent_sound h al he
        refine ⟨?_,ha⟩
        simp only [Term.val,Term.eval] at hle ⊢
        omega
      · exact bounded_sound v h al he
    have hle := small
    rw [← element_at_sound u hi (by omega)] at hle ha
    simp only [Term.val] at hle ha ⊢
    exact ⟨by omega,ha,by cases t <;> decide⟩

def memoryOK (m : PtxModule) (p : PtxPolicy) (path : Path) (sp : Space)
    (t : PtxType) (w : Bool) (addr : Term) : Bool :=
  addr.known && match addr with
  | .bin .add64 (.base name) x =>
    sp != .shared && globalOK p path name x t.bytes w
  | .bin .add64 (.shared name) x => sp == .shared && sharedOK m path name x t.bytes
  | _ => false

theorem memory_sound {m p u path sp t w s r d} (v : Valid m p u) (h : Holds u path)
    (hr : Models u s r) (ok : memoryOK m p path sp t w (s d)) :
    Safe m u.launch (.access sp (r d) t w) := by
  obtain ⟨k,ok⟩ := Bool.and_eq_true_iff.mp ok
  rw [hr d k]
  split at ok
  · obtain ⟨hs,hg⟩ := Bool.and_eq_true_iff.mp ok
    rename_i he
    rw [he]
    exact global_sound v h (by cases sp <;> first | rfl | contradiction) hg
  · obtain ⟨hs,hg⟩ := Bool.and_eq_true_iff.mp ok
    rename_i he
    rw [he]
    cases sp <;> try contradiction
    exact shared_sound v h hg
  · contradiction

/-- An atomic is checked exactly like an aligned four-byte global store. -/
theorem atomic_sound {m p u path s r d op x y} (v : Valid m p u) (h : Holds u path)
    (hr : Models u s r) (ok : memoryOK m p path .global .u32 true (s d)) :
    Safe m u.launch (.atomic op (r d) x y) := by
  obtain ⟨al,small,b,mem,wr,lo,hi⟩ := memory_sound v h hr ok
  exact ⟨al,small,b,mem,wr rfl,lo,hi⟩

def positive (path : Path) (step : Term) :=
  path.contains (.bin .lt (.num 0) step) || path.contains (.bin .ne step (.num 0))

theorem positive_sound {u path step} (h : Holds u path) (ok : positive path step) :
    0 < step.val u := by
  simp only [positive,Bool.or_eq_true,List.contains_iff_mem] at ok
  rcases ok with hp|hp <;> have hl := h _ hp <;>
    simp only [Term.val,Term.eval,Bin.eval] at hl ⊢ <;> have := test_true hl <;> omega

def constantDivOK (t : PtxType) : Term → Bool
  | .num y => y % t.modulus != 0 && (!t.signed || y % t.modulus != t.modulus - 1)
  | _ => false

def divOK (path : Path) (t : PtxType) (y : Term) :=
  constantDivOK t y || (t == .u32 && y.known && positive path (narrow y))

theorem div_sound {m : PtxModule} {u s r path t x y} (hr : Models u s r) (hp : Holds u path)
    (h : divOK path t (substTerm s y)) :
    Safe m u.launch (division t x (y.eval u.real r)) := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · cases e : substTerm s y <;> rw [e] at h <;> try contradiction
    rw [subst_sound hr y (by rw [e]; rfl),e]
    simp [constantDivOK,division,Safe,Term.val,Term.eval] at *
    grind
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨ht,hk⟩,hpos⟩ := h
    cases t <;> try contradiction
    have := positive_sound hp hpos
    rw [narrow_val] at this
    rw [subst_sound hr y hk]
    exact ⟨Nat.ne_of_gt this,rfl⟩

/-- Only a uniform branch can choose between different barrier schedules. The
    backedge of a loop whose lanes count apart has no schedule of its own, so no
    sync may occur on the way to it, even on one path through an iteration. A
    loop whose lanes count together may synchronize: `loop` binds its counter,
    and `back` returns to the header with the next value of the counter. -/
inductive Schedule where
  | done
  | sync (pc : Nat) (tail : Schedule)
  | choice (guard : Term) (yes no : Schedule)
  | back (pc : Nat) (next : Term)
  | loop (pc : Nat) (start : Term) (body : Schedule)
  deriving DecidableEq, Repr

/-- The rounds of a loop from counter `i` on. A round may continue only with a
    larger 32-bit counter, hence the recursion ends without any fuel. -/
def turns (f : (Nat → List Nat) → Nat → List Nat) (i : Nat) : List Nat :=
  f (fun j => if i < j ∧ j < 2^32 then turns f j else []) i
termination_by 2^32 - i

def Input.turn (u : Input) (pc i : Nat) : Input :=
  {u with rounds := fun q => if q = pc then i else u.rounds q}

/-- `again pc i` is the schedule from the header `pc` of an enclosing loop on. -/
def Schedule.eval (u : Input) (again : Nat → Nat → List Nat) : Schedule → List Nat
  | .done => []
  | .sync pc tail => pc :: tail.eval u again
  | .choice x a b => if x.val (common u) ≠ 0 then a.eval u again else b.eval u again
  | .back pc next => again pc (next.val (common u))
  | .loop pc start body => turns (fun next i => body.eval (u.turn pc i)
      fun q j => if q = pc then next j else again q j) (start.val (common u))

/-- A schedule depends on the lane in no way. -/
theorem Schedule.eval_common {u v : Input} (same : common u = common v) (again) (s : Schedule) :
    s.eval u again = s.eval v again := by
  induction s generalizing u v again with
  | done => rfl
  | sync pc tail ih => simp only [eval,ih same]
  | choice x a b ih jh => simp only [eval,same,ih same,jh same]
  | back pc next => simp only [eval,same]
  | loop pc start body ih =>
    simp only [eval,same]
    congr 1
    funext next i
    exact ih (u := u.turn pc i) (v := v.turn pc i) (show (common u).turn pc i = (common v).turn pc i by rw [same]) _

/-- One non-atomic global store as the traversal saw it: `width` bytes at
    `offset` in the buffer `name`, under the branch facts of `path`. -/
structure Site where
  pc : Nat
  name : String
  offset : Term
  width : Nat
  path : Path
  deriving DecidableEq, Repr

structure Report where
  back : List Nat
  out : Option Schedule
  cost : Nat := 0
  sites : List Site := []
  deriving Repr

/-- The rest of the schedule after a return to an enclosing loop. It is one
    list where lanes count apart, and depends on the counter otherwise. -/
structure Cont where
  again : Nat → List Nat
  turn : Nat → Nat → List Nat

def Report.fits (S : List Site) (u : Input) (again : Cont) (goal : List Nat) (r : Report) :=
  (∀ id ∈ r.back, goal = again.again id) ∧ (∀ s, r.out = some s → goal = s.eval u again.turn) ∧
    ∀ s ∈ r.sites, s ∈ S

def merge (x : Term) (a b : Report) : Option Report :=
  match a.out,b.out with
  | some l,some r =>
    if l = r then some ⟨a.back ++ b.back,some l,a.cost + b.cost + 1,a.sites ++ b.sites⟩
    else if x.uniform && a.back.isEmpty && b.back.isEmpty then
      some ⟨[],some (.choice x l r),a.cost + b.cost + 1,a.sites ++ b.sites⟩
    else none
  | _,_ => some ⟨a.back ++ b.back,a.out.or b.out,a.cost + b.cost + 1,a.sites ++ b.sites⟩

theorem merge_sound {S u again goal x a b c} (hm : merge x a b = some c)
    (hf : Report.fits S u again goal c) :
    (x.val u ≠ 0 → a.fits S u again goal) ∧ (x.val u = 0 → b.fits S u again goal) := by
  unfold merge at hm
  split at hm
  · split at hm
    · simp [Report.fits] at *
      grind
    · split at hm
      · rename_i hu
        simp at hu
        have := uniform_val hu.1.1 u
        cases Option.some.inj hm
        simp [Report.fits,Schedule.eval] at *
        grind
      · contradiction
  · cases ha : a.out <;> cases hb : b.out <;>
      simp [Report.fits,ha,hb,Option.or] at * <;> grind

def pushSync (pc : Nat) (r : Report) : Option Report := do
  guard r.back.isEmpty
  return ⟨[],some (.sync pc (← r.out)),r.cost,r.sites⟩

theorem sync_sound {S u again goal pc a b} (hp : pushSync pc a = some b)
    (hf : Report.fits S u again goal b) :
    ∃ tail, goal = pc :: tail ∧ a.fits S u again tail := by
  simp [pushSync,guard,Option.bind_eq_some_iff] at hp
  obtain ⟨ha,s,hs,rfl⟩ := hp
  exact ⟨s.eval u again.turn,hf.2.1 _ rfl,by simpa [Report.fits,ha,hs] using hf.2.2⟩

/-- Each proof-search step owns one ghost snapshot. A loop rebinds its
    snapshot on every iteration, leaving all enclosing snapshots intact. -/
structure Loop where
  pc : Nat
  id : Nat
  counter : PtxReg
  vector : Bool
  keep : List PtxReg
  saved : Symbols
  /-- A step fixed by the launch. The counter then keeps its entry value
      modulo this step, which tells the counters of two lanes apart. -/
  modulus : Option Term := none
  /-- All lanes have the same counter in every round, so the body may
      synchronize. -/
  turn : Bool := false

def PtxInsn.syncs : PtxInsn → Bool
  | .barrier | .warp .. | .mma .. | .ldmatrix .. => true
  | _ => false

def writes : PtxInsn → List PtxReg
  | .param _ d _ | .alu _ _ d _ | .cvt _ _ _ d _ | .setp _ _ d _ _ | .warp _ d _ | .atom _ d _ _ => [d]
  | .unpack x y _ => [x,y]
  | .mem false _ _ _ ds | .ldmatrix ds _ | .mma _ ds _ _ _ => ds
  | _ => []

/-- Mark on enqueue so even a cyclic graph takes at most one visit per PC. -/
private def reachable (edges : Array (List Nat)) (start : Nat) : Array Bool := Id.run do
  let mut seen := (Array.replicate edges.size false).set! start true
  let mut todo := [start]
  for _ in [:edges.size] do
    let pc :: rest := todo | break
    todo := rest
    for dest in edges[pc]! do
      unless seen[dest]! do
        seen := seen.set! dest true
        todo := dest :: todo
  return seen

/-- Cut edges into the header before walking from entry. A predecessor
    still reachable without the header is not a backedge source. In
    particular, a late nested block can jump backwards to a for-loop's
    step block without making the step block a loop header. The flag tells
    whether an iteration can synchronize. -/
private def loopWrites (m : PtxModule) (header : Nat) : Option (List PtxReg × Bool) := do
  let mut succ := Array.replicate m.code.size []
  let mut pred := Array.replicate m.code.size []
  for pc in [:m.code.size] do
    let next := match fetch m pc with
      | .jump dest => [dest]
      | .branch _ yes no => [yes,no]
      | .ret | .fault => []
      | _ => [pc+1]
    for dest in next do
      if dest ≥ m.code.size then continue
      if dest != header then succ := succ.modify pc (dest :: ·)
      pred := pred.modify dest (pc :: ·)
  if header != 0 then
    let bypass := reachable succ 0
    pred := pred.modify header (·.filter fun src => !bypass[src]!)
  -- Intersect paths from the header with paths returning through a latch.
  let forward := reachable succ header
  guard (pred[header]!.any fun src => forward[src]!)
  let backward := reachable pred header
  let mut dirty := []
  let mut syncs := false
  for pc in [:m.code.size] do
    if forward[pc]! && backward[pc]! then
      dirty := writes m.code[pc]! ++ dirty
      syncs := syncs || m.code[pc]!.syncs
  return (dirty,syncs)

/-- The step of a loop whose every latch adds the same launch constant. -/
private def fixedStep (m : PtxModule) (body : Array PtxInsn) (i : PtxReg) (keep : List PtxReg)
    (s : Symbols) : Option Term := do
  let only := fun r => match m.code.filter (fun op => writes op == [r]) with
    | #[op] => some op
    | _ => none
  let rec origin (fuel : Nat) (r : PtxReg) : PtxReg := match fuel,only r with
    | n+1,some (.alu .mov .u32 _ [.reg from_]) => origin n from_
    | _,_ => r
  let steps := body.filterMap fun op => do
    let .alu .mov _ d [.reg next] := op | none
    guard (d == i)
    let .alu .addOp .u32 _ [.reg j,step] ← only (origin 4 next) | none
    guard (j == i)
    return step
  let step ← steps[0]?
  guard (steps.all (· == step))
  let M ← match step with
    | .imm n => some (.num n)
    | .reg r =>
      if keep.contains r then some (s r) else match only r with
      | some (.alu .mov .u32 _ [.imm n]) => some (.num n)
      | some (.cvt .plain .u32 .u64 _ (.reg w)) => match only w with
        | some (.alu .mov .u64 _ [.imm n]) => some (.num (n % 2^32))
        | _ => none
      | _ => none
    | _ => none
  guard M.const
  return M

/-- Discovery is only a heuristic. Both the incoming and returning edges
    are checked, even when the apparent write set is incomplete. -/
def suggest (m : PtxModule) (pc id : Nat) (s : Symbols) : Option Loop := do
  let .label label ← m.code[pc]? | none
  let body := m.code.extract pc m.code.size
  guard (body.contains (.bra none label))
  -- Only the header's own guard can identify the induction variable.
  let test ← body.findIdx? (· matches .setp .. | .bra .. | .trap .. | .ret)
  let .setp cmp _ _ (.reg lhs) _ ← body[test]? | none
  let ops := body.extract 0 test
  let vector := cmp == .le
  let i ← if vector then do
      let .alu .addOp .u32 _ [.reg i,_] ← ops.find? (fun op => writes op == [lhs]) | none
      pure i
    else match ops.find? (fun op => writes op == [lhs]) with
      | some (.cvt .plain .u64 .u32 _ (.reg i)) => some i
      | _ => some lhs
  let (dirty,syncs) ← loopWrites m pc
  let keep := (m.regs.flatMap Prod.snd).filter fun r =>
    !dirty.contains r && (s r).known
  return ⟨pc,id,i,vector,keep,s,fixedStep m body i keep s,syncs && !vector && (s i).uniform⟩

def Loop.index (l : Loop) : Term :=
  .low (if l.turn then .round l.pc else if l.vector then .idx l.id l.counter else .sym l.id l.counter)

def Loop.header (l : Loop) : Symbols := fun d =>
  if d = l.counter then l.index
  else if l.keep.contains d then l.saved d else .sym l.id d

def Loop.kept (l : Loop) (s : Symbols) :=
  l.keep.all fun d => (s d).known && s d == l.saved d

def Loop.preserves (l : Loop) (u : Input) (r : Regs) :=
  ∀ d ∈ l.keep, r d = (l.saved d).val u

theorem kept_sound {l : Loop} {u s r} (h : Models u s r) (k : l.kept s) :
    l.preserves u r := by
  intro d hd
  have hk := List.all_eq_true.mp k d hd
  simp only [Bool.and_eq_true,beq_iff_eq] at hk
  rw [h d hk.1,hk.2]

def Loop.inv (l : Loop) (i : Nat) := i < 2^32 ∧ (l.vector → IndexOK i)

def Loop.entryOK (l : Loop) (s : Symbols) :=
  l.kept s && (s l.counter).known && word (s l.counter) &&
    (!l.vector || s l.counter == .low (.bin .shl tidTerm (.num 2))) &&
    s l.counter == l.saved l.counter && l.modulus.all Term.const &&
    (!l.turn || !l.vector && (s l.counter).uniform)

/-- Counter values `i` and `j` agree modulo the step, if it is fixed. -/
def Loop.cong (l : Loop) (u : Input) (i j : Nat) :=
  ∀ M, l.modulus = some M → i % (M.val u % 2^32) = j % (M.val u % 2^32)

def Loop.facts (l : Loop) : Path :=
  match l.modulus with
  | none => []
  | some M => [.bin .eq (.bin .rem32 l.index M) (.bin .rem32 (l.saved l.counter) M)]

theorem entry_sound {l : Loop} {m p u s r} (v : Valid m p u) (hm : Models u s r)
    (ok : l.entryOK s) : l.preserves u r ∧ l.inv (r l.counter) ∧
      r l.counter = (l.saved l.counter).val u ∧ (∀ M, l.modulus = some M → M.const) ∧
      (l.turn → (l.saved l.counter).uniform) := by
  simp only [Loop.entryOK,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hk,hc⟩,hw⟩,hv⟩,he⟩,hM⟩,ht⟩ := ok
  rw [hm _ hc]
  refine ⟨kept_sound hm hk,⟨word_sound u hw,fun h => ?_⟩,by rw [he],fun M h => by simpa [h] using hM,
    fun h => he ▸ (ht.resolve_left (by simp [h])).2⟩
  rw [hv.resolve_left (by simp [h])]
  have := v.tid
  have := v.threads
  simp [IndexOK,tidTerm,Term.val,Term.eval,Bin.eval,Nat.shiftLeft_eq]
  omega

def loopGuard (i : Term) (name : String) : Term :=
  .bin .le (.low (.bin .add32 i (.num 4)))
    (.low (.bin .band (.low (.len name)) (.num 4294967292)))

def Term.ceiling : Term → Nat
  | .num n => n
  | .low .. => 2^32-1
  | _ => 2^64

def stepOK (path : Path) (step : Term) (limit : Nat) : Bool :=
  match step with
  | .num n => 0 < n && n ≤ limit
  | _ => positive path step && path.any fun t => match t with
      | .bin .le x (.num n) => x == step && n ≤ limit
      | _ => false

theorem step_sound {u path step limit} (h : Holds u path) (ok : stepOK path step limit) :
    0 < step.val u ∧ step.val u ≤ limit := by
  unfold stepOK at ok
  split at ok
  · simpa [Term.val,Term.eval] using ok
  · simp only [Bool.and_eq_true,List.any_eq_true] at ok
    obtain ⟨pos,t,ht,hb⟩ := ok
    split at hb <;> try contradiction
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hb
    obtain ⟨rfl,hn⟩ := hb
    exact ⟨positive_sound h pos, Nat.le_trans (test_true (h _ ht)) hn⟩

/-- A grid-stride product can itself wrap to zero. Require strict
    positivity independently of the runtime headroom comparison. -/
def runtimeStep (path : Path) (bound step : Term) :=
  positive path step && word step &&
    path.contains (.bin .le bound (.bin .sub64 (.num (2^32)) step))

theorem runtimeStep_sound {u path bound step} (h : Holds u path) (ok : runtimeStep path bound step) :
    0 < step.val u ∧ bound.val u + step.val u ≤ 2^32 := by
  simp only [runtimeStep,Bool.and_eq_true,List.contains_iff_mem] at ok
  obtain ⟨⟨hp,hw⟩,hh⟩ := ok
  refine ⟨positive_sound h hp,?_⟩
  have := word_sound u hw
  have hb := h _ hh
  simp only [Term.val,Term.eval,Bin.eval] at this hb ⊢
  have := test_true hb
  omega

def strideOK (p : PtxPolicy) (path : Path) (i step : Term) :=
  (p.buffers.any fun b =>
    (path.contains (.bin .lt i (.len b.name)) || path.contains (.bin .lt i (.low (.len b.name)))) &&
    stepOK path step (2^32 - b.maxCount)) ||
  path.any fun t => match t with
    | .bin .lt j bound => i == j && (stepOK path step (2^32 - bound.ceiling) || runtimeStep path bound step)
    | _ => false

theorem stride_sound {m p u path i step} (v : Valid m p u) (h : Holds u path)
    (ok : strideOK p path i step) :
    0 < step.val u ∧ i.val u + step.val u < 2^32 := by
  simp only [strideOK,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem] at ok
  rcases ok with ⟨b,hb,hg,hs⟩ | ⟨t,ht,hg⟩
  · obtain ⟨pos,le⟩ := step_sound h hs
    obtain ⟨_,_,_,_,_,_,hl⟩ := buffer_facts v hb
    rcases hg with hg|hg <;> have hh := h _ hg <;>
      simp only [Term.val,Term.eval,Bin.eval] at hh ⊢ le pos <;> have := test_true hh <;> omega
  · split at hg <;> try contradiction
    rename_i j bound
    simp only [Bool.and_eq_true,beq_iff_eq] at hg
    obtain ⟨rfl,hs⟩ := hg
    have lt : i.val u < bound.val u := test_true (h _ ht)
    rcases Bool.or_eq_true_iff.mp hs with hs|hs
    case inr =>
      have := runtimeStep_sound h hs
      omega
    obtain ⟨pos,le⟩ := step_sound h hs
    unfold Term.ceiling at le
    split at le <;> simp [Term.val,Term.eval] at lt <;> unfold Term.val at * <;> omega

def Loop.backOK (l : Loop) (p : PtxPolicy) (path : Path) (s : Symbols) :=
  l.kept s && (s l.counter).known && word (s l.counter) && (!l.turn || (s l.counter).uniform && !l.vector) &&
    match narrow (s l.counter) with
    | .low (.bin .add32 i step) => i == l.index && l.modulus.all (· == step) &&
      if l.vector then
        match step with
        | .num n => 0 < n && n % 4 == 0 &&
          p.buffers.any fun b => b.maxCount + n < 2^32 && path.contains (loopGuard i b.name)
        | _ => false
      else strideOK p path i step
    | _ => false

theorem back_sound {l : Loop} {m p u path s r} (v : Valid m p u) (hm : Models u s r)
    (h : Holds u path) (ok : l.backOK p path s) :
    l.preserves u r ∧ l.index.val u < r l.counter ∧ l.inv (r l.counter) ∧
      l.cong u (r l.counter) (l.index.val u) ∧
      (l.turn → (s l.counter).val (common u) = r l.counter) := by
  simp only [Loop.backOK,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨hk,hc⟩,hw⟩,ht⟩,ok⟩ := ok
  have shared (h : l.turn) : (s l.counter).val (common u) = r l.counter := by
    rw [hm _ hc]
    exact uniform_val (by simpa [h] using ht : _ ∧ _).1 u
  have flat (h : l.vector) : l.turn = false := by cases e : l.turn <;> simp_all
  refine ⟨kept_sound hm hk,?_⟩
  suffices l.index.val u < r l.counter ∧ l.inv (r l.counter) ∧
      l.cong u (r l.counter) (l.index.val u) from ⟨this.1,this.2.1,this.2.2,shared⟩
  rw [hm _ hc,← Nat.mod_eq_of_lt (word_sound u hw),← narrow_val]
  split at ok <;> try contradiction
  rename_i i step he
  rw [he]
  obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨eq,mod⟩ := Bool.and_eq_true_iff.mp eq
  have eq' := beq_iff_eq.mp eq
  subst i
  have same (small : l.index.val u + step.val u < 2^32) :
      l.cong u ((Term.low (.bin .add32 l.index step)).val u) (l.index.val u) := by
    intro M hM
    have : M = step := by simpa [hM] using mod
    subst M
    have e : (Term.low (.bin .add32 l.index step)).val u = l.index.val u + step.val u := by
      simp only [Term.val,Term.eval,Bin.eval] at small ⊢
      omega
    rw [e,Nat.mod_eq_of_lt (show step.val u < 2^32 by omega),Nat.add_mod_right]
  split at ok
  · rename_i vec
    split at ok <;> try contradiction
    simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true,
      decide_eq_true_eq,List.contains_iff_mem] at ok
    obtain ⟨⟨pos,align⟩,b,hb,hmax,hg⟩ := ok
    obtain ⟨_,_,_,_,_,_,hl⟩ := buffer_facts v hb
    have hh := h _ hg
    simp [loopGuard,Loop.index,vec,flat vec,Term.val,Term.eval,Bin.eval] at hh
    have mask := @Nat.and_le_left ((u.launch.buf b.name).count % 4294967296) 4294967292
    refine and_assoc.mp ⟨?_,same (by simp [Loop.index,vec,flat vec,Term.val,Term.eval]; omega)⟩
    simp [Loop.inv,IndexOK,Loop.index,vec,flat vec,Term.val,Term.eval,Bin.eval]
    omega
  · rename_i vec
    have hs := stride_sound v h ok
    refine and_assoc.mp ⟨?_,same hs.2⟩
    simp [Loop.inv,vec,Term.val,Term.eval,Bin.eval] at hs ⊢
    omega

/-- Limit expression expansion. Long dependency chains can always be
    summarized by an opaque result. This loses information, never safety. -/
def Term.spend : Term → Nat → Option Nat
  | _, 0 => none
  | .tri _ a b c, n+1 => ((a.spend n).bind b.spend).bind c.spend
  | .bin _ a b, n+1 => (a.spend n).bind b.spend
  | .low a, n+1 => a.spend n
  | _, n+1 => some n

def record (n : Nat) (s : Symbols) (d : PtxReg) (x : Term) : Term :=
  let t := substTerm s x
  if (t.spend 256).isSome && t.known then t
  else .sym n d

def fresh (n : Nat) (s : Symbols) (ds : List PtxReg) : Symbols :=
  overwrite s ds (.sym n)

/-- Words read from memory stay recognizable: an index built from them
    depends on data that no launch condition describes. -/
def loaded (n : Nat) (s : Symbols) (ds : List PtxReg) : Symbols :=
  overwrite s ds (.load n)

def storeSites (pc : Nat) (path : Path) (sp : Space) (t : PtxType) (w : Bool) : Term → List Site
  | .bin .add64 (.base name) x => if w && sp != .shared then [⟨pc,name,x,t.bytes,path⟩] else []
  | _ => []

def Report.log (r : Report) (new : List Site) : Report := {r with sites := new ++ r.sites}

abbrev Checker := Nat → Symbols → Path → List Loop → Option Report

def inspect (m : PtxModule) (p : PtxPolicy) (n budget : Nat) (go : Nat → Checker)
    (pc : Nat) (s : Symbols) (path : Path) (lp : List Loop) : Act → Option Report
  | .fault => none
  | .ret => some ⟨[],some .done,0,[]⟩
  | .assign d x => go budget (pc+1) (put s d (record n s d x)) path lp
  | .forget ds => go budget (pc+1) (fresh n s ds) path lp
  | .jump dest => go budget dest s path lp
  | .branch d yes no => do
    guard (s d).known
    let a ← go (budget-1) yes s (assume true (s d) path) lp
    let b ← go (budget-1-a.cost) no s (assume false (s d) path) lp
    merge (s d) a b
  | .sync ds => do
    pushSync pc (← go budget (pc+1) (fresh n s ds) path lp)
  | .gather a ds => do
    guard (memoryOK m p path .shared .v4_u32 false (s a))
    pushSync pc (← go budget (pc+1) (loaded n s ds) path lp)
  | .mem w sp t a ds =>
    if memoryOK m p path sp t w (s a) then
      (go budget (pc+1) (loaded n s ds) path lp).map (·.log (storeSites pc path sp t w (s a)))
    else none
  | .atomic _ d a _ _ =>
    if memoryOK m p path .global .u32 true (s a) then
      go budget (pc+1) (loaded n s [d]) path lp
    else none
  | .divide t d x y rem =>
    if divOK path t (substTerm s y) then
      let next := if t == .u32 then put s d (record n s d (.bin (if rem then .rem32 else .div32) x y))
        else fresh n s [d]
      go budget (pc+1) next path lp
    else none

/-- What a backedge contributes to the schedule. -/
def Loop.returned (l : Loop) (s : Symbols) : Report :=
  if l.turn then ⟨[],some (.back l.pc (s l.counter)),0,[]⟩ else ⟨[l.id],none,0,[]⟩

def closeLoop (l : Loop) (r : Report) : Option Report :=
  if l.turn then do
    guard r.back.isEmpty
    return {r with out := some (.loop l.pc (l.saved l.counter) (← r.out))}
  else some {r with back := r.back.filter (· != l.id)}

def check (m : PtxModule) (p : PtxPolicy) : Nat → Nat → Checker
  | 0, _ => fun _ _ _ _ => none
  | n+1, budget => fun pc s path lp =>
    let go := check m p n
    if budget == 0 then none else
    if let some l := lp.find? (·.pc == pc) then
      if l.backOK p path s then some (l.returned s) else none
    else if let some l := suggest m pc n s then
      match fetch m pc with
      | .jump dest =>
        if l.pc == pc && l.id == n && l.entryOK s then
          (go budget dest l.header (l.facts ++ path) (l :: lp)).bind (closeLoop l)
        else none
      | _ => none
    else inspect m p n budget go pc s path lp (fetch m pc)

/-- The site describes this store: its address is the symbolic one for some
    ghost snapshot satisfying the facts of the path, inside the named buffer. -/
def Site.hits (s : Site) (u : Input) (addr width : Nat) : Prop :=
  let b := u.launch.buf s.name
  s.width = width ∧ b ∈ u.launch.buffers ∧ b.writable = true ∧ b.base + b.bytes < 2^64 ∧
    ∃ (g : Oracle) (ρ : Nat → Nat), let v := {u with ghosts := g, rounds := ρ}
      Holds v s.path ∧ addr = b.base + s.offset.val v ∧ s.offset.val v + width ≤ b.bytes

/-- Every non-atomic global store is an instance of a logged site. -/
def Logged (S : List Site) (u : Input) : Event → Prop
  | .access sp addr t true => sp ≠ .shared → ∃ s ∈ S, s.hits u addr t.bytes
  | _ => True

theorem store_logged {S m p u path sp t w s r d pc} (v : Valid m p u) (h : Holds u path)
    (hr : Models u s r) (ok : memoryOK m p path sp t w (s d))
    (sub : ∀ x ∈ storeSites pc path sp t w (s d), x ∈ S) :
    Logged S u (.access sp (r d) t w) := by
  cases w <;> try exact True.intro
  intro hs
  obtain ⟨k,ok⟩ := Bool.and_eq_true_iff.mp ok
  rw [hr d k]
  split at ok
  · rename_i name x he
    obtain ⟨mem,wr,eq,fit,_,small⟩ := global_bounds v h (Bool.and_eq_true_iff.mp ok).2
    have ne : (sp != .shared) = true := by cases sp <;> first | rfl | contradiction
    rw [he] at sub ⊢
    refine ⟨_,sub _ (by simp [storeSites,ne]; rfl),?_⟩
    exact ⟨rfl,mem,wr rfl,small,u.ghosts,u.rounds,h,eq,fit⟩
  · have shared := (Bool.and_eq_true_iff.mp ok).1
    cases sp <;> first | exact absurd rfl hs | exact absurd shared (by decide)
  · contradiction

def Good (S : List Site) (m : PtxModule) (u : Input) (data : Oracle) (k pc : Nat) (r : Regs)
    (goal : List Nat) :=
  ∃ es, Executes m u.real data k pc r es ∧
    (∀ e ∈ es, Safe m u.launch e ∧ Logged S u e) ∧ syncs es = goal

theorem Good.next {S m u data k pc r e dest t rest goal}
    (exec : advance u.real pc r (data k) (fetch m pc) = some (e,dest,t))
    (safe : Safe m u.launch e ∧ Logged S u e) (tail : Good S m u data (k+1) dest t rest)
    (eq : (e.syncPC.toList ++ rest) = goal) : Good S m u data k pc r goal := by
  obtain ⟨es,run,h,hs⟩ := tail
  refine ⟨_,.next exec run,by simpa [safe] using h,?_⟩
  rw [← eq,← hs]
  cases e <;> rfl

/-- The rest of the schedule when a lane returns to the header with `r`. -/
def Loop.goal (l : Loop) (again : Cont) (r : Regs) : List Nat :=
  if l.turn then again.turn l.pc (r l.counter) else again.again l.id

def Resume (S : List Site) (m : PtxModule) (u : Input) (data : Oracle) (lp : List Loop)
    (again : Cont) (n : Nat) :=
  ∀ l ∈ lp, n ≤ l.id ∧ ∀ k r, l.index.val u < r l.counter → l.inv (r l.counter) →
    l.preserves u r → l.cong u (r l.counter) (l.index.val u) →
    Good S m u data k l.pc r (l.goal again r)

/-- Universally quantify all unused snapshots, and the counters of all loops
    that are not open. Consequently a new load cannot accidentally inherit a
    bound on a previous register value. -/
def State (S : List Site) (m : PtxModule) (u : Input) (data : Oracle) (lp : List Loop)
    (again : Cont) (n : Nat) (s : Symbols) (path : Path) (r : Regs) :=
  ∀ (g : Oracle) (ρ : Nat → Nat), (∀ j, n ≤ j → g j = u.ghosts j) →
    (∀ l ∈ lp, ρ l.pc = u.rounds l.pc) →
    let w := {u with ghosts := g, rounds := ρ}
    Models w s r ∧ Holds w path ∧ Resume S m w data lp again n

def bindGhost (u : Input) (n : Nat) (r : Regs) : Input :=
  { u with ghosts := fun j => if j = n then r else u.ghosts j }

theorem State.next {S m u data lp again n s path r t r'}
    (st : State S m u data lp again (n+1) s path r)
    (transfer : ∀ w : Input, w.real = u.real → w.ghosts n = r' → Models w s r → Models w t r') :
    State S m (bindGhost u n r') data lp again n t path r' := by
  intro g ρ hg hρ
  obtain ⟨hm,hp,hr⟩ := st g ρ
    (fun j hj => by rw [hg j (by omega)]; simp [bindGhost,show j ≠ n by omega]) hρ
  refine ⟨transfer _ rfl (by simpa [bindGhost] using hg n (by omega)) hm,hp,?_⟩
  intro l hl
  exact ⟨Nat.le_of_succ_le (hr l hl).1,(hr l hl).2⟩

theorem model_fresh {w s r n ds result} (hg : Input.ghosts w n = overwrite r ds result)
    (hm : Models w s r) : Models w (fresh n s ds) (overwrite r ds result) := by
  intro i
  unfold fresh overwrite
  split
  · rename_i h
    simp only [Term.val,Term.eval,hg,overwrite,h,↓reduceIte,implies_true]
  · exact hm i

theorem model_loaded {w s r n ds result} (hg : Input.ghosts w n = overwrite r ds result)
    (hm : Models w s r) : Models w (loaded n s ds) (overwrite r ds result) := by
  intro i
  unfold loaded overwrite
  split
  · rename_i h
    simp only [Term.val,Term.eval,hg,overwrite,h,↓reduceIte,implies_true]
  · exact hm i

theorem model_record {w s r n d x} (hg : Input.ghosts w n = put r d (x.eval w.real r))
    (hm : Models w s r) : Models w (put s d (record n s d x)) (put r d (x.eval w.real r)) := by
  simp only [record]
  split
  · exact model_put hm d x
  · intro i
    unfold put
    split
    · subst i
      simp [Term.val,Term.eval,hg,put]
    · exact hm i

theorem Report.rebind {S u again goal} {a : Report} (fit : Report.fits S u again goal a)
    (n r) : a.fits S (bindGhost u n r) again goal :=
  ⟨fit.1,fun s hs => (fit.2.1 s hs).trans (Schedule.eval_common (by rfl) _ s),fit.2.2⟩

theorem fits_log {S u again goal} {a : Report} {new} (fit : Report.fits S u again goal (a.log new)) :
    a.fits S u again goal ∧ ∀ s ∈ new, s ∈ S :=
  ⟨⟨fit.1,fit.2.1,fun s h => fit.2.2 s (List.mem_append_right _ h)⟩,
    fun s h => fit.2.2 s (List.mem_append_left _ h)⟩

def Sound (S : List Site) (m : PtxModule) (p : PtxPolicy) (n : Nat) (go : Checker) :=
  ∀ {pc s path lp report}, go pc s path lp = some report →
  ∀ {u data k r again goal}, Valid m p u → State S m u data lp again n s path r →
    report.fits S u again goal → Good S m u data k pc r goal

theorem Valid.rebind {m p u} (v : Valid m p u) (n r) : Valid m p (bindGhost u n r) :=
  ⟨v.launch,v.cta,v.tid,v.threads,v.shared⟩

theorem Sound.next {S m p n go} (ih : Sound S m p n go) {pc s path lp report}
    (ok : go pc s path lp = some report)
    {u data k r again goal} (v : Valid m p u)
    (st : State S m (bindGhost u n r) data lp again n s path r)
    (fit : report.fits S u again goal) : Good S m u data k pc r goal :=
  ih ok (u := bindGhost u n r) (v.rebind _ _) st (Report.rebind fit _ _)

theorem inspect_sound {S m p n budget go} (ih : ∀ b, Sound S m p n (go b)) {pc s path lp report}
    (ok : inspect m p n budget go pc s path lp (fetch m pc) = some report)
    {u data k r again goal} (v : Valid m p u) (st : State S m u data lp again (n+1) s path r)
    (fit : report.fits S u again goal) : Good S m u data k pc r goal := by
  obtain ⟨hr,h,_⟩ := st u.ghosts u.rounds (by simp) (by simp)
  cases hf : fetch m pc <;> rw [hf,inspect] at ok
  case fault => contradiction
  case ret =>
    cases Option.some.inj ok
    exact ⟨[],.ret hf,by simp,(fit.2.1 _ rfl).symm⟩
  case assign d x =>
    refine Good.next (rest := goal) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩)
      (Sound.next (ih _) ok v (st.next ?_) fit) rfl
    intro w he hg hm
    rw [← he] at hg ⊢
    exact model_record hg hm
  case forget ds =>
    exact Good.next (rest := goal) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩)
      (Sound.next (ih _) ok v (st.next fun _ _ hg hm => model_fresh hg hm) fit) rfl
  case jump dest =>
    exact Good.next (rest := goal) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩)
      (Sound.next (ih _) ok v (st.next fun _ _ _ hm => hm) fit) rfl
  case gather a ds =>
    simp only [bind,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,safe,rep,ha,hp⟩ := ok
    split at safe <;> try contradiction
    rename_i hm
    obtain ⟨tail,eq,ft⟩ := sync_sound hp fit
    exact Good.next (e := .gather pc (r a)) (rest := tail) (by rw [hf,advance])
      ⟨memory_sound v h hr hm,trivial⟩
      (Sound.next (ih _) ha v (st.next fun _ _ hg he => model_loaded hg he) ft) eq.symm
  case mem w sp t a ds =>
    split at ok <;> try contradiction
    rename_i hm
    obtain ⟨rep,got,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨fit,sub⟩ := fits_log fit
    exact Good.next (rest := goal) (by rw [hf,advance])
      ⟨memory_sound v h hr hm,store_logged v h hr hm sub⟩
      (Sound.next (ih _) got v (st.next fun _ _ hg he => model_loaded hg he) fit) rfl
  case atomic op d a x y =>
    split at ok <;> try contradiction
    rename_i hm
    exact Good.next (rest := goal) (by rw [hf,advance]) ⟨atomic_sound v h hr hm,trivial⟩
      (Sound.next (ih _) ok v (st.next fun _ _ hg he => model_loaded hg he) fit) rfl
  case divide t d x y rem =>
    split at ok <;> try contradiction
    rename_i hd
    refine Good.next (rest := goal) (by rw [hf,advance]; rfl) ⟨div_sound hr h hd,trivial⟩
      (Sound.next (ih _) ok v (st.next ?_) fit) rfl
    intro w he hg hm
    rw [← he] at hg ⊢
    by_cases ht : (t == PtxType.u32) = true <;> simp only [ht,↓reduceIte] at hg ⊢
    · exact model_record (x := .bin (if rem then .rem32 else .div32) x y) hg hm
    · exact model_fresh hg hm
  case sync ds =>
    simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,ha,hp⟩ := ok
    obtain ⟨tail,eq,ft⟩ := sync_sound hp fit
    exact Good.next (e := .sync pc) (rest := tail) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩)
      (Sound.next (ih _) ha v (st.next fun _ _ hg hm => model_fresh hg hm) ft) eq.symm
  case branch d yes no =>
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨known,a,ha,b,hb,hm⟩ := ok
    obtain ⟨fa,fb⟩ := merge_sound hm fit
    have st' := st.next (t := s) (r' := r) fun _ _ _ hm => hm
    refine Good.next (rest := goal) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩) ?_ rfl
    split
    · rename_i ht
      refine Sound.next (ih _) ha v ?_ (fa ((hr _ known) ▸ ht))
      intro g ρ hg hρ
      obtain ⟨hg',hp,hres⟩ := st' g ρ hg hρ
      exact ⟨hg',assume_sound _ _ _ hp (by simpa [← hg' _ known] using ht),hres⟩
    · rename_i ht
      refine Sound.next (ih _) hb v ?_ (fb (by rw [← hr _ known]; simpa using ht))
      intro g ρ hg hρ
      obtain ⟨hg',hp,hres⟩ := st' g ρ hg hρ
      exact ⟨hg',assume_sound _ _ _ hp (by simpa [← hg' _ known] using ht),hres⟩

theorem index_eval {l : Loop} {w : Input} {r : Regs} (hg : w.ghosts l.id = r)
    (ht : l.turn → w.rounds l.pc = r l.counter) (hi : l.inv (r l.counter)) :
    l.index.val w = r l.counter := by
  unfold Loop.index
  split
  · rename_i h
    exact (congrArg (· % 2^32) (ht h)).trans (Nat.mod_eq_of_lt hi.1)
  split
  · rename_i hv
    have := hi.2 hv
    unfold IndexOK at this
    simp [Term.val,Term.eval,hg]
    omega
  · exact (congrArg (fun f : Regs => f l.counter % 2^32) hg).trans (Nat.mod_eq_of_lt hi.1)

/-- One arrival at the header with the registers `regs`. The body may assume
    the header's symbols and facts. It must hand any later arrival back to
    `resume`, and every return to an outer loop to the outer continuation. -/
theorem header_state {S m p} {l : Loop} {u data r again next lp path s} {ρ : Nat → Nat} {regs : Regs}
    (v : Valid m p u) (st : State S m u data lp again (l.id+1) s path r) (entry : l.entryOK s)
    (hi : l.inv (regs l.counter)) (hcong : l.cong u (regs l.counter) (r l.counter))
    (kept : ∀ d ∈ l.keep, regs d = r d) (outer : ∀ o ∈ lp, ρ o.pc = u.rounds o.pc)
    (count : l.turn → ρ l.pc = regs l.counter)
    (others : ∀ o ∈ lp, l.id < o.id → ∀ r', o.goal next r' = o.goal again r')
    (resume : ∀ k (regs' : Regs), regs l.counter < regs' l.counter → l.inv (regs' l.counter) →
      l.cong u (regs' l.counter) (r l.counter) → (∀ d ∈ l.keep, regs' d = r d) →
      Good S m u data k l.pc regs' (l.goal next regs')) :
    State S m (bindGhost {u with rounds := ρ} l.id regs) data (l :: lp) next l.id l.header
      (l.facts ++ path) regs := by
  intro g σ hg hσ
  have snap : g l.id = regs := by simpa [bindGhost] using hg l.id (by omega)
  have turned : l.turn → σ l.pc = regs l.counter := fun h => (hσ l (by simp)).trans (count h)
  obtain ⟨hm,hp,back⟩ := st g σ (fun j hj => by
      rw [hg j (by omega)]; simp [bindGhost,show j ≠ l.id by omega])
    fun o ho => (hσ o (List.mem_cons_of_mem _ ho)).trans (outer o ho)
  let w : Input := {u with ghosts := g, rounds := σ}
  have vi : Valid m p w := ⟨v.launch,v.cta,v.tid,v.threads,v.shared⟩
  obtain ⟨preserved,start,first,fixed,_⟩ := entry_sound vi hm entry
  have idx := index_eval (w := w) snap turned hi
  refine ⟨?_,?_,?_⟩
  · intro d
    unfold Loop.header
    split
    · subst d; exact fun _ => idx.symm
    · split
      · rename_i hd
        have hd' := List.contains_iff_mem.mp hd
        exact fun _ => (kept d hd').trans (preserved d hd')
      · exact fun _ => (congrFun snap d).symm
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · unfold Loop.facts at hx
      split at hx
      · contradiction
      · rename_i M hM
        cases List.mem_singleton.mp hx
        have e := hcong M hM
        rw [← const_val (fixed M hM) (u := w) (v := u) rfl,first,← idx] at e
        have small := start.1
        rw [first] at small
        have := hi.1
        rw [← idx] at this
        have eq : l.index.val w % 2^32 % (M.val w % 2^32) =
            (l.saved l.counter).val w % 2^32 % (M.val w % 2^32) := by
          rw [Nat.mod_eq_of_lt this,Nat.mod_eq_of_lt small,e]
        exact Nat.ne_of_gt (Nat.lt_of_lt_of_eq Nat.zero_lt_one (ite_eq_left eq).symm)
    · exact hp x hx
  · intro other mem
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨Nat.le_refl _,fun k' regs' lt hi' hk hc => ?_⟩
      refine resume k' regs' (idx ▸ lt) hi' (fun M hM => ?_) fun d hd =>
        (hk d hd).trans (preserved d hd).symm
      have e := hc M hM
      have f := const_val (fixed M hM) (u := w) (v := u) rfl
      exact (f ▸ e).trans ((congrArg (· % _) idx).trans (hcong M hM))
    · obtain ⟨hge,hr⟩ := back other mem
      refine ⟨by omega,fun k' regs' lt hi' hk hc => ?_⟩
      rw [others other mem (by omega)]
      exact hr k' regs' lt hi' hk hc

/-- Returning to an inner header decreases its own rank. A return to an
    outer header must instead discharge the outer continuation unchanged. -/
theorem loop_sound {S m p go} {l : Loop} (ih : Sound S m p l.id go) {dest report closed path lp}
    (hf : fetch m l.pc = .jump dest) (ok : go dest l.header (l.facts ++ path) (l :: lp) = some report)
    (hc : closeLoop l report = some closed) (new : lp.find? (·.pc == l.pc) = none)
    {u data k r again goal s} (v : Valid m p u)
    (st : State S m u data lp again (l.id+1) s path r) (entry : l.entryOK s)
    (fit : closed.fits S u again goal) : Good S m u data k l.pc r goal := by
  obtain ⟨_,start,first,_,uni⟩ := entry_sound v (st u.ghosts u.rounds (by simp) (by simp)).1 entry
  have apart : ∀ o ∈ lp, o.pc ≠ l.pc := by simpa using new
  unfold closeLoop at hc
  split at hc
  · -- All lanes are in the same round, whose counter selects the schedule.
    rename_i ht
    simp only [bind,guard,pure,Option.bind_eq_some_iff] at hc
    obtain ⟨_,hb,body,hout,he⟩ := hc
    cases Option.some.inj he
    replace hb : report.back = [] := by
      cases e : report.back with
      | nil => rfl
      | cons => simp [e] at hb
    let F : (Nat → List Nat) → Nat → List Nat := fun next i => body.eval (u.turn l.pc i)
      fun q j => if q = l.pc then next j else again.turn q j
    have whole : goal = turns F (r l.counter) := by
      rw [fit.2.1 _ rfl,Schedule.eval,uniform_val (uni ht),first]
    rw [whole]
    suffices run : ∀ regs : Regs, l.inv (regs l.counter) → l.cong u (regs l.counter) (r l.counter) →
        (∀ d ∈ l.keep, regs d = r d) → ∀ k, Good S m u data k l.pc regs (turns F (regs l.counter)) by
      exact run r start (fun _ _ => rfl) (by simp) k
    intro regs
    induction regs using (measure (fun regs : Regs => 2^32 - regs l.counter)).wf.induction with
    | h regs recur =>
      intro hi hcong kept k
      let next : Cont := ⟨again.again,fun q j => if q = l.pc then
        (if regs l.counter < j ∧ j < 2^32 then turns F j else []) else again.turn q j⟩
      rw [turns]
      refine Good.next (rest := _) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩) ?_ rfl
      refine ih ok (u := bindGhost (u.turn l.pc (regs l.counter)) l.id regs) (again := next)
        ⟨v.launch,v.cta,v.tid,v.threads,v.shared⟩ ?_ ?_
      · refine header_state v st entry hi hcong kept (fun o ho => by simp [apart o ho])
          (fun _ => by simp) (fun o ho _ r' => ?_) fun k' regs' lt hi' hc' hk => ?_
        · simp [Loop.goal,next,apart o ho]
        · have := hi'.1
          simp only [Loop.goal,ht,next,↓reduceIte,lt,this,and_self]
          exact recur regs' (by change 2^32 - _ < 2^32 - _; omega) hi' hc' hk k'
      · refine ⟨by simp [hb],fun s hs => ?_,fit.2.2⟩
        cases hout.symm.trans hs
        exact Schedule.eval_common (by rfl) _ _
  · -- Lanes may leave after different rounds, so no round synchronizes.
    rename_i ht
    cases Option.some.inj hc
    let next : Cont := ⟨fun id => if id = l.id then goal else again.again id,again.turn⟩
    have fits : report.fits S u next goal := by
      refine ⟨fun id hid => ?_,fit.2⟩
      simp only [next]
      split
      · rfl
      · exact fit.1 id (by simp [*])
    suffices run : ∀ regs : Regs, l.inv (regs l.counter) → l.cong u (regs l.counter) (r l.counter) →
        (∀ d ∈ l.keep, regs d = r d) → ∀ k, Good S m u data k l.pc regs goal by
      exact run r start (fun _ _ => rfl) (by simp) k
    intro regs
    induction regs using (measure (fun regs : Regs => 2^32 - regs l.counter)).wf.induction with
    | h regs recur =>
      intro hi hcong kept k
      refine Good.next (rest := goal) (by rw [hf,advance]) (by exact ⟨trivial,trivial⟩)
        (Sound.next ih ok v ?_ fits) rfl
      refine header_state (ρ := u.rounds) v st entry hi hcong kept (fun _ _ => rfl)
        (fun h => absurd h ht) (fun o _ ho r' => ?_) fun k' regs' lt hi' hc' hk => ?_
      · simp [Loop.goal,next,show o.id ≠ l.id by omega]
      · have := hi'.1
        simp only [Loop.goal,ht,next,↓reduceIte,Bool.false_eq_true]
        exact recur regs' (by change 2^32 - _ < 2^32 - _; omega) hi' hc' hk k'

theorem check_sound (S m p n budget) : Sound S m p n (check m p n budget) := by
  induction n generalizing budget with
  | zero => intro pc s path lp report h; contradiction
  | succ n ih =>
    intro pc s path lp report ok u data k r again goal v st fit
    rw [check] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok
    · rename_i l eq
      split at ok <;> try contradiction
      rename_i hk
      cases Option.some.inj ok
      obtain ⟨hm,h,resume⟩ := st u.ghosts u.rounds (by simp) (by simp)
      obtain ⟨keep,lt,hi,hc,shared⟩ := back_sound v hm h hk
      have he : l.pc = pc := by simpa using List.find?_some eq
      have back : goal = l.goal again r := by
        unfold Loop.returned at fit
        unfold Loop.goal
        split at fit <;> rename_i ht <;> simp only [ht,↓reduceIte,Bool.false_eq_true]
        · rw [fit.2.1 _ rfl,Schedule.eval,shared ht]
        · exact fit.1 l.id (by simp)
      rw [back,← he]
      exact (resume l (List.mem_of_find?_eq_some eq)).2 k r lt hi keep hc
    · rename_i none_
      replace none_ := Option.eq_none_iff_forall_ne_some.mpr none_
      split at ok
      · rename_i l hs
        split at ok <;> try contradiction
        rename_i dest hf
        split at ok <;> try contradiction
        rename_i entry
        simp only [Bool.and_eq_true,beq_iff_eq] at entry
        obtain ⟨⟨rfl,rfl⟩,entry⟩ := entry
        obtain ⟨rep,hrep,closed⟩ := Option.bind_eq_some_iff.mp ok
        exact loop_sound (ih _) hf hrep closed none_ v st entry fit
      · exact inspect_sound ih ok v st fit

/-- Total branch visits, debited across both successors. Deeply nested
    guards cost linearly and sequential diamonds cannot exhaust the host. -/
def branchBudget := 4096

def explore (m : PtxModule) (p : PtxPolicy) : Option Report := do
  guard (structureOK m p)
  let report ← check m p (m.code.size + 1) branchBudget 0 (fun _ => .top) [] []
  guard report.back.isEmpty
  return report

def analyze (m : PtxModule) (p : PtxPolicy) : Option Schedule := (explore m p).bind (·.out)

/- Write disjointness within one dispatch.

   Every logged site describes the address of a store for all lanes at once.
   Two engines show that distinct lanes never write a common byte. `linear`
   reads the element index as a number in mixed radix whose digits include the
   lane and the group, in time independent of the grid. `listed` evaluates the
   remaining, bit-permuted indices for every invocation of a concrete launch. -/

/-- A sum of scaled 32-bit words, standing for its residue modulo 2^32. -/
structure Lin where
  c : Nat
  xs : List (Nat × Term)

def dot (u : Input) (xs : List (Nat × Term)) : Nat :=
  (xs.map fun x => x.1 * (x.2.val u % 2^32)).sum

def Lin.val (u : Input) (l : Lin) : Nat := l.c + dot u l.xs

/-- Insert by descending scale, joining equal words. -/
def insertDigit (k : Nat) (x : Term) : List (Nat × Term) → List (Nat × Term)
  | [] => [(k,x)]
  | (j,y) :: ys => if j < k then (k,x) :: (j,y) :: ys else (j,y) :: insertDigit k x ys

theorem dot_insert (u : Input) (k x) (ys : List (Nat × Term)) :
    dot u (insertDigit k x ys) = k * (x.val u % 2^32) + dot u ys := by
  induction ys with
  | nil => simp [insertDigit,dot]
  | cons y ys ih =>
    unfold insertDigit
    split
    · simp [dot]
    · simp only [dot,List.map_cons,List.sum_cons] at ih ⊢
      omega

def sortDigits (xs : List (Nat × Term)) : List (Nat × Term) :=
  xs.foldr (fun x ys => insertDigit x.1 x.2 ys) []

theorem dot_sort (u : Input) (xs : List (Nat × Term)) : dot u (sortDigits xs) = dot u xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sortDigits,List.foldr_cons,dot_insert]
    change _ + dot u (sortDigits xs) = _
    rw [ih]
    rfl

def Lin.add (a b : Lin) : Lin := ⟨a.c + b.c,a.xs ++ b.xs⟩
def Lin.scale (n : Nat) (a : Lin) : Lin := ⟨n * a.c,a.xs.map fun x => (n * x.1,x.2)⟩

theorem dot_append (u : Input) (xs ys) : dot u (xs ++ ys) = dot u xs + dot u ys := by
  simp [dot]

theorem Lin.val_add (u : Input) (a b : Lin) : (a.add b).val u = a.val u + b.val u := by
  simp only [Lin.val,Lin.add,dot_append]
  omega

theorem Lin.val_scale (u : Input) (n) (a : Lin) : (a.scale n).val u = n * a.val u := by
  have : dot u (a.scale n).xs = n * dot u a.xs := by
    simp only [Lin.scale]
    induction a.xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [dot,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih,Nat.mul_add,Nat.mul_assoc]
  rw [Lin.val,this,Lin.val,Nat.mul_add]
  rfl

/-- Values of the terms that a check treats as numbers. -/
abbrev Known := Term → Option Nat
def Known.sound (ev : Known) (a : Launch) :=
  ∀ t n, ev t = some n → ∀ u : Input, u.launch = a → t.val u = n

def isZero (ev : Known) (t : Term) : Bool := (ev t).any (· % 2^32 == 0)

def lin (ev : Known) (t : Term) : Lin :=
  match ev t with
  | some n => ⟨n,[]⟩
  | none => match t with
    | .low x => lin ev x
    | .bin .add32 x y | .bin .add64 x y => (lin ev x).add (lin ev y)
    | .bin .mul32 x y | .bin .mul64 x y | .bin .wide x y =>
      if isZero ev x || isZero ev y then ⟨0,[]⟩ else
      match ev x,ev y with
      | some n,_ => (lin ev y).scale n
      | _,some n => (lin ev x).scale n
      | _,_ => ⟨0,[(1,t)]⟩
    | .bin .shl x (.num k) => if k < 32 then (lin ev x).scale (2^k) else ⟨0,[(1,t)]⟩
    | _ => ⟨0,[(1,t)]⟩

theorem lin_atom (u : Input) (t : Term) : (⟨0,[(1,t)]⟩ : Lin).val u % 2^32 = t.val u % 2^32 := by
  simp [Lin.val,dot]

theorem mul_residue {a b c d n : Nat} (h : a % n = c % n) (k : b % n = d % n) :
    a * b % n = c * d % n := by
  rw [Nat.mul_mod,h,k,← Nat.mul_mod]

theorem isZero_sound {ev : Known} {u : Input} (hev : ev.sound u.launch) {t} (h : isZero ev t) :
    t.val u % 2^32 = 0 := by
  obtain ⟨n,hn,hz⟩ := (Option.any_eq_true ..).mp h
  rw [hev t n hn u rfl]
  exact beq_iff_eq.mp hz

/-- Both product forms of `lin` keep the residue. -/
theorem lin_product {ev : Known} {u : Input} (hev : ev.sound u.launch) {x y t : Term}
    (hx : (lin ev x).val u % 2^32 = x.val u % 2^32) (hy : (lin ev y).val u % 2^32 = y.val u % 2^32)
    (ht : t.val u % 2^32 = x.val u * y.val u % 2^32) :
    (if isZero ev x || isZero ev y then (⟨0,[]⟩ : Lin) else match ev x,ev y with
      | some n,_ => (lin ev y).scale n
      | _,some n => (lin ev x).scale n
      | _,_ => ⟨0,[(1,t)]⟩).val u % 2^32 = t.val u % 2^32 := by
  split
  · rename_i h
    rw [ht,Nat.mul_mod]
    rcases Bool.or_eq_true_iff.mp h with h|h <;> simp [isZero_sound hev h,Lin.val,dot]
  · rw [ht]
    split
    · rename_i n h
      rw [Lin.val_scale,hev x n h u rfl]
      exact mul_residue rfl hy
    · rename_i n h _
      rw [Lin.val_scale,hev y n h u rfl,Nat.mul_comm]
      exact mul_residue hx rfl
    · rw [lin_atom,ht]

theorem lin_sound {ev : Known} {u : Input} (hev : ev.sound u.launch) (t : Term) :
    (lin ev t).val u % 2^32 = t.val u % 2^32 := by
  induction t with
  | low x ih =>
    unfold lin
    split
    · rename_i n h
      simp [Lin.val,dot,hev _ n h u rfl]
    · change (lin ev x).val u % 2^32 = x.val u % 2^32 % 2^32
      rw [ih,Nat.mod_mod]
  | bin op x y ih jh =>
    unfold lin
    split
    · rename_i n h
      simp [Lin.val,dot,hev _ n h u rfl]
    · split
      · contradiction
      · rename_i he
        cases he
        rw [Lin.val_add,Nat.add_mod,ih,jh,← Nat.add_mod]
        change _ = (x.val u + y.val u) % 2^32 % 2^32
        rw [Nat.mod_mod]
      · rename_i he
        cases he
        rw [Lin.val_add,Nat.add_mod,ih,jh,← Nat.add_mod]
        change _ = (x.val u + y.val u) % 2^64 % 2^32
        rw [Nat.mod_mod_of_dvd _ (by decide)]
      · rename_i he
        cases he
        exact lin_product hev ih jh (by
          change x.val u * y.val u % 2^32 % 2^32 = _
          rw [Nat.mod_mod])
      · rename_i he
        cases he
        exact lin_product hev ih jh (by
          change x.val u * y.val u % 2^64 % 2^32 = _
          rw [Nat.mod_mod_of_dvd _ (by decide)])
      · rename_i he
        cases he
        exact lin_product hev ih jh (by
          change (x.val u % 2^32) * (y.val u % 2^32) % 2^32 = _
          rw [← Nat.mul_mod])
      · rename_i k he
        cases he
        split
        · rename_i hk
          rw [Lin.val_scale]
          change _ = (x.val u <<< min 32 k) % 2^32 % 2^32
          rw [Nat.mod_mod,Nat.shiftLeft_eq,Nat.mul_comm (x.val u),Nat.min_eq_right (by omega)]
          exact mul_residue rfl ih
        · exact lin_atom ..
      · exact lin_atom ..
  | _ =>
    unfold lin
    split
    · rename_i n h
      simp [Lin.val,dot,hev _ n h u rfl]
    · exact lin_atom ..

/-- What the engines know besides `ev`: the group and lane counts. -/
structure Shape where
  ev : Known
  grid : Nat
  lanes : Nat

structure Shape.sound (k : Shape) (u : Input) : Prop where
  ev : k.ev.sound u.launch
  cta : u.cta < k.grid
  tid : u.tid < k.lanes
  grid : k.grid ≤ 2^31
  lanes : k.lanes ≤ 2^31

/-- The largest value of a digit without looking at any path. -/
def Shape.top (k : Shape) : Term → Nat
  | .tid => k.lanes - 1
  | .cta => k.grid - 1
  | _ => 2^32 - 1

def Shape.total (k : Shape) (xs : List (Nat × Term)) : Nat := (xs.map fun x => x.1 * k.top x.2).sum

theorem total_sound {k : Shape} {u} (s : k.sound u) (xs) : dot u xs ≤ k.total xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have : x.2.val u % 2^32 ≤ k.top x.2 := by
      have := s.tid
      have := s.cta
      have := Nat.mod_lt (x.2.val u) (show 0 < 2^32 by decide)
      unfold Shape.top
      split
      · rename_i e; simp only [e,Term.val,Term.eval]; omega
      · rename_i e; simp only [e,Term.val,Term.eval]; omega
      · omega
    have := Nat.mul_le_mul_left x.1 this
    simp only [dot,Shape.total,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- A sum of digits that cannot wrap is zero only if every digit is. -/
def Shape.zeroed (k : Shape) (x : Term) : Term → Bool
  | .bin .eq y b =>
    let l := lin k.ev y
    k.ev b == some 0 && l.xs.any (fun d => d.2 == x && 0 < d.1) && l.c + k.total l.xs < 2^32
  | _ => false

theorem dot_mem {u xs} {d : Nat × Term} (h : d ∈ xs) : d.1 * (d.2.val u % 2^32) ≤ dot u xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [dot,List.map_cons,List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem zeroed_sound {k : Shape} {u x t} (s : k.sound u) (h : t.val u ≠ 0) (ok : k.zeroed x t) :
    x.val u % 2^32 = 0 := by
  unfold Shape.zeroed at ok
  split at ok <;> try contradiction
  rename_i y b
  simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hb,d,mem,rfl,pos⟩,small⟩ := ok
  have zero : y.val u = b.val u := test_true h
  rw [s.ev _ 0 hb u rfl] at zero
  have eq := lin_sound s.ev y
  have le := total_sound s (lin k.ev y).xs
  have one := dot_mem (u := u) mem
  rw [zero,Nat.mod_eq_of_lt (by simp only [Lin.val]; omega)] at eq
  simp only [Lin.val] at eq
  have none_ : d.1 * (d.2.val u % 2^32) = 0 := by omega
  exact (Nat.mul_eq_zero.mp none_).resolve_left (by omega)

/-- The value of `x`, if an equality on the path or a unit range fixes it. -/
def Shape.pin (k : Shape) (path : Path) (x : Term) : Option Nat :=
  if (x == .tid && k.lanes == 1) || (x == .cta && k.grid == 1) || path.any (k.zeroed x) then some 0
  else path.findSome? fun
    | .bin .eq y b => if y == .low x then k.ev b else none
    | .bin .lt y b => if y == .low x && k.ev b == some 1 then some 0 else none
    | _ => none

theorem pin_sound {k : Shape} {u path x n} (s : k.sound u) (h : Holds u path)
    (ok : k.pin path x = some n) : x.val u % 2^32 = n := by
  unfold Shape.pin at ok
  split at ok
  · rename_i one
    cases Option.some.inj ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at one
    have := s.cta
    have := s.tid
    rcases one with (⟨rfl,_⟩|⟨rfl,_⟩)|one
    · simp only [Term.val,Term.eval]; omega
    · simp only [Term.val,Term.eval]; omega
    · obtain ⟨t,ht,ok⟩ := List.any_eq_true.mp one
      exact zeroed_sound s (h t ht) ok
  · obtain ⟨t,ht,ok⟩ := List.exists_of_findSome?_eq_some ok
    have hh := h t ht
    split at ok <;> try contradiction
    · split at ok <;> try contradiction
      rename_i hy
      cases beq_iff_eq.mp hy
      rw [← s.ev _ n ok u rfl]
      exact test_true hh
    · split at ok <;> try contradiction
      rename_i b hy
      simp only [Bool.and_eq_true,beq_iff_eq] at hy
      obtain ⟨rfl,hb⟩ := hy
      cases Option.some.inj ok
      have : x.val u % 2^32 < b.val u := test_true hh
      rw [s.ev _ 1 hb u rfl] at this
      omega

/-- Tighten an exclusive bound of the word `x` by the comparisons on a path. -/
def Shape.cap (k : Shape) (path : Path) (x : Term) (own : Nat) : Nat :=
  path.foldl (fun n t => match t with
    | .bin .lt y b => if y == .low x then min n ((k.ev b).getD n) else n
    | .bin .le y b => if y == .low x then min n (((k.ev b).map (· + 1)).getD n) else n
    | _ => n) own

theorem cap_sound {k : Shape} {u path x n} (s : k.sound u) (h : Holds u path)
    (own : x.val u % 2^32 < n) : x.val u % 2^32 < k.cap path x n := by
  unfold Shape.cap
  induction path generalizing n with
  | nil => exact own
  | cons t ts ih =>
    rw [List.foldl_cons]
    refine ih (fun _ m => h _ (List.mem_cons_of_mem _ m)) ?_
    have ht := h t (by simp)
    split
    · split
      · rename_i b hy
        cases beq_iff_eq.mp hy
        rw [Nat.lt_min]
        refine ⟨own,?_⟩
        cases e : k.ev b with
        | none => exact own
        | some m =>
          have : x.val u % 2^32 < b.val u := test_true ht
          rwa [s.ev _ m e u rfl] at this
      · exact own
    · split
      · rename_i b hy
        cases beq_iff_eq.mp hy
        rw [Nat.lt_min]
        refine ⟨own,?_⟩
        cases e : k.ev b with
        | none => exact own
        | some m =>
          have : x.val u % 2^32 ≤ b.val u := test_true ht
          rw [s.ev _ m e u rfl] at this
          exact Nat.lt_succ_of_le this
      · exact own
    · exact own

/-- An exclusive bound of the word `x`. -/
def Shape.bound (k : Shape) (path : Path) (x : Term) : Nat :=
  k.cap path x <| match x with
    | .tid => k.lanes
    | .cta => k.grid
    | .bin .band _ (.num n) => n + 1
    | .bin .div32 (.low y) m =>
      if (k.ev m).any (fun n => 0 < n && n < 2^32) then
        (k.cap path y (2^32) - 1) / (k.ev m).getD 1 + 1
      else 2^32
    | _ => 2^32

theorem bound_sound {k : Shape} {u path x} (s : k.sound u) (h : Holds u path) :
    x.val u % 2^32 < k.bound path x := by
  refine cap_sound s h ?_
  split
  · have := s.tid; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) this
  · have := s.cta; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) this
  · rename_i a n
    have := @Nat.and_le_right (a.val u) n
    change (a.val u &&& n) % 2^32 % 2^32 < n + 1
    omega
  · rename_i y m
    split
    · rename_i hm
      obtain ⟨n,hn,hr⟩ := (Option.any_eq_true ..).mp hm
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hr
      have := cap_sound (x := y) (n := 2^32) s h (by omega)
      rw [hn,Option.getD_some]
      change (y.val u % 2^32) % 2^32 / (m.val u % 2^32) % 2^32 < _
      rw [s.ev _ n hn u rfl,Nat.mod_eq_of_lt hr.2,Nat.mod_mod]
      refine Nat.lt_succ_of_le (Nat.le_trans (Nat.mod_le ..) (Nat.div_le_div_right ?_))
      omega
    · omega
  · omega

def Shape.reach (k : Shape) (path : Path) (xs : List (Nat × Term)) : Nat :=
  (xs.map fun x => x.1 * (k.bound path x.2 - 1)).sum

theorem reach_sound {k : Shape} {u path} (s : k.sound u) (h : Holds u path) (xs) :
    dot u xs ≤ k.reach path xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [dot,Shape.reach,List.map_cons,List.sum_cons] at ih ⊢
    have := bound_sound (x := x.2) s h
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) ih

/-- Replace fixed words by numbers. A loop counter becomes its number of
    completed steps, scaled by the step, plus its value on entry. -/
def Shape.settle (k : Shape) (path : Path) (x : Term) : Lin :=
  match k.pin path x with
  | some n => ⟨n,[]⟩
  | none =>
    let steps := path.findSome? fun
      | .bin .eq (.bin .rem32 y m) (.bin .rem32 i m') =>
        if y == .low x && m == m' then do
          let n ← k.ev m
          let entry := lin k.ev i
          guard (0 < n && n < 2^32 && entry.c + k.reach path entry.xs < n)
          return ⟨entry.c,(n,.bin .div32 (.low x) m) :: entry.xs⟩
        else none
      | _ => none
    steps.getD ⟨0,[(1,x)]⟩

theorem settle_sound {k : Shape} {u path} (s : k.sound u) (h : Holds u path) (x : Term) :
    (k.settle path x).val u % 2^32 = x.val u % 2^32 := by
  unfold Shape.settle
  split
  · rename_i n hn
    simp [Lin.val,dot,← pin_sound s h hn]
  dsimp only
  cases e : List.findSome? _ path with
  | none => exact lin_atom ..
  | some l =>
    obtain ⟨t,ht,ok⟩ := List.exists_of_findSome?_eq_some e
    split at ok <;> try contradiction
    rename_i y m i m'
    split at ok <;> try contradiction
    rename_i same
    simp only [Bool.and_eq_true,beq_iff_eq] at same
    obtain ⟨rfl,rfl⟩ := same
    simp only [guard,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨n,hn,_,hg,ok⟩ := ok
    split at hg <;> try contradiction
    rename_i hg'
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hg'
    obtain ⟨⟨pos,small⟩,room⟩ := hg'
    cases Option.some.inj ok
    have hh : (x.val u % 2^32) % 2^32 % (m.val u % 2^32) = i.val u % 2^32 % (m.val u % 2^32) :=
      test_true (h _ ht)
    have hm := s.ev _ n hn u rfl
    rw [hm,Nat.mod_eq_of_lt small,Nat.mod_mod] at hh
    have entry := lin_sound s.ev i
    have le := reach_sound s h (lin k.ev i).xs
    have exact_ : (lin k.ev i).val u = i.val u % 2^32 := by
      rw [← entry]
      exact (Nat.mod_eq_of_lt (by unfold Lin.val; omega)).symm
    have lt : (lin k.ev i).val u < n := by unfold Lin.val; omega
    rw [← exact_,Nat.mod_eq_of_lt lt] at hh
    have q : (Term.bin .div32 (.low x) m).val u = (x.val u % 2^32) / n := by
      change (x.val u % 2^32) % 2^32 / (m.val u % 2^32) = _
      rw [hm,Nat.mod_eq_of_lt small,Nat.mod_mod]
    have dm := Nat.div_add_mod (x.val u % 2^32) n
    have ql : (x.val u % 2^32) / n < 2^32 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega)
    change ((lin k.ev i).c + dot u ((n,_) :: (lin k.ev i).xs)) % 2^32 = _
    simp only [Lin.val,dot,List.map_cons,List.sum_cons] at hh ⊢
    rw [q,Nat.mod_eq_of_lt ql]
    omega

/-- The digits of an element index, most significant first. -/
def Shape.form (k : Shape) (path : Path) (t : Term) : Lin :=
  let l : Lin := (lin k.ev t).xs.foldl (fun l x => l.add ((k.settle path x.2).scale x.1)) ⟨(lin k.ev t).c,[]⟩
  ⟨l.c,sortDigits (l.xs.filter (·.1 % 2^32 != 0))⟩

theorem dot_filter (u : Input) (xs : List (Nat × Term)) :
    dot u (xs.filter (·.1 % 2^32 != 0)) % 2^32 = dot u xs % 2^32 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    split
    · simp only [dot,List.map_cons,List.sum_cons] at ih ⊢
      omega
    · rename_i hz
      have hz : x.1 % 2^32 = 0 := by simpa using hz
      rw [ih]
      simp only [dot,List.map_cons,List.sum_cons]
      rw [Nat.add_mod,Nat.mul_mod,hz]
      simp

theorem form_sound {k : Shape} {u path} (s : k.sound u) (h : Holds u path) (t : Term) :
    (k.form path t).val u % 2^32 = t.val u % 2^32 := by
  rw [← lin_sound s.ev t]
  unfold Shape.form
  have step (xs : List (Nat × Term)) (l : Lin) :
      (xs.foldl (fun (l : Lin) x => l.add ((k.settle path x.2).scale x.1)) l).val u % 2^32 =
        (l.val u + dot u xs) % 2^32 := by
    induction xs generalizing l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,ih,Lin.val_add,Lin.val_scale]
      have e := mul_residue (a := x.1) (c := x.1) rfl (settle_sound s h x.2)
      have e' := mul_residue (a := x.1) (c := x.1) (n := 2^32) rfl (Nat.mod_mod (x.2.val u) (2^32))
      simp only [dot,List.map_cons,List.sum_cons]
      omega
  have := step (lin k.ev t).xs ⟨(lin k.ev t).c,[]⟩
  dsimp only
  generalize List.foldl _ _ _ = l at this ⊢
  have f := dot_filter u l.xs
  simp only [Lin.val,dot_sort] at this ⊢
  have : dot u [] = 0 := rfl
  omega

def lane : Term → Option Term
  | .tid => some .tid
  | .cta => some .cta
  | _ => none

theorem lane_eq {x y : Term} (h : lane x = lane y) (is : (lane x).isSome) : x = y := by
  cases x <;> first | contradiction | (cases y <;> first | rfl | contradiction)

/-- Line up the digits of two indices. Each scale exceeds everything that the
    digits and the rest `r` below it can add up to, so a sum determines them. -/
def Shape.align (k : Shape) (p q : Path) : List (Nat × Term) → List (Nat × Term) → Nat → Option Nat
  | [],[],r => some r
  | (i,x) :: xs,(j,y) :: ys,r => do
    let below ← k.align p q xs ys r
    guard (i == j && lane x == lane y && below ≤ i)
    return i * (max (k.bound p x) (k.bound q y) - 1) + below
  | _,_,_ => none

theorem scaled_digits {k x y a b r : Nat} (ha : a < r) (hb : b < r) (hr : r ≤ k)
    (h : k * x + a = k * y + b) : x = y ∧ a = b := by
  have hx : (k * x + a) / k = x := by
    rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]
  have hy : (k * y + b) / k = y := by
    rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]
  have : x = y := by rw [← hx,h,hy]
  subst y
  exact ⟨rfl,by omega⟩

theorem align_sound {k : Shape} {u v p q} (su : k.sound u) (sv : k.sound v) (hu : Holds u p)
    (hv : Holds v q) {xs ys r n} (ok : k.align p q xs ys r = some n) {a b} (ha : a < r) (hb : b < r) :
    dot u xs + a < n ∧ dot v ys + b < n ∧ (dot u xs + a = dot v ys + b → a = b ∧
      ∀ j x, (j,x) ∈ xs → (lane x).isSome → x.val u % 2^32 = x.val v % 2^32) := by
  induction xs, ys, r using Shape.align.induct generalizing n with
  | case1 r =>
    cases Option.some.inj ok
    simp [dot,ha,hb]
  | case2 i x xs j y ys r ih =>
    simp only [Shape.align,guard,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨m,hm,_,hg,ok⟩ := ok
    split at hg <;> try contradiction
    rename_i hg'
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hg'
    obtain ⟨⟨rfl,hl⟩,room⟩ := hg'
    cases Option.some.inj ok
    obtain ⟨la,lb,inj⟩ := ih hm ha hb
    have bx := bound_sound (x := x) su hu
    have by_ := bound_sound (x := y) sv hv
    have mx := Nat.mul_le_mul_left i (show x.val u % 2^32 ≤ max (k.bound p x) (k.bound q y) - 1 by omega)
    have my := Nat.mul_le_mul_left i (show y.val v % 2^32 ≤ max (k.bound p x) (k.bound q y) - 1 by omega)
    simp only [dot,List.map_cons,List.sum_cons] at la lb inj ⊢
    refine ⟨by omega,by omega,fun eq => ?_⟩
    rw [Nat.add_assoc,Nat.add_assoc] at eq
    obtain ⟨same,eq⟩ := scaled_digits la lb room eq
    obtain ⟨rest,lanes⟩ := inj eq
    refine ⟨rest,fun j' x' mem is => ?_⟩
    rcases List.mem_cons.mp mem with e | mem
    · cases e
      cases lane_eq hl is
      exact same
    · exact lanes j' x' mem is
  | case3 => simp [Shape.align] at ok

/-- An element of `span` words starting at the index, all inside the store. -/
structure Cells where
  form : Lin
  span : Nat

/-- Lanes and groups that this form can tell apart, or that are fixed. -/
def Shape.separates (k : Shape) (p q : Path) (xs : List (Nat × Term)) (x : Term) : Bool :=
  xs.any (·.2 == x) || ((k.pin p x).isSome && k.pin p x == k.pin q x)

/-- Digits below the least significant lane digit only blur the position. -/
def Shape.disjoint (k : Shape) (p q : Path) (a b : Cells) : Bool :=
  let unit := (a.form.xs ++ b.form.xs).foldl (fun n x => if (lane x.2).isSome then min n x.1 else n) (2^32)
  let ah := a.form.xs.takeWhile (·.1 ≥ unit)
  let al := a.form.xs.dropWhile (·.1 ≥ unit)
  let bh := b.form.xs.takeWhile (·.1 ≥ unit)
  let bl := b.form.xs.dropWhile (·.1 ≥ unit)
  let shift := (b.form.c + 2^32 - a.form.c % 2^32) % 2^32
  let rest := max (k.reach p al + a.span) (shift + k.reach q bl + b.span)
  k.separates p q ah .tid && k.separates p q ah .cta &&
    (k.align p q ah bh rest).any (· ≤ 2^32)

theorem disjoint_sound {k : Shape} {u v p q} (su : k.sound u) (sv : k.sound v) (hu : Holds u p)
    (hv : Holds v q) {a b : Cells} (ok : k.disjoint p q a b) {i j : Nat} (hi : i < a.span)
    (hj : j < b.span) (eq : (a.form.val u + i) % 2^32 = (b.form.val v + j) % 2^32) :
    u.tid = v.tid ∧ u.cta = v.cta := by
  unfold Shape.disjoint at ok
  dsimp only at ok
  generalize List.foldl _ _ _ = unit at ok
  simp only [Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ht,hc⟩,n,hn,small⟩ := ok
  have ea := congrArg (dot u) (List.takeWhile_append_dropWhile (p := fun x : Nat × Term => decide (x.1 ≥ unit)) (l := a.form.xs))
  have eb := congrArg (dot v) (List.takeWhile_append_dropWhile (p := fun x : Nat × Term => decide (x.1 ≥ unit)) (l := b.form.xs))
  rw [dot_append] at ea eb
  have ra := reach_sound su hu (a.form.xs.dropWhile fun x => decide (x.1 ≥ unit))
  have rb := reach_sound sv hv (b.form.xs.dropWhile fun x => decide (x.1 ≥ unit))
  generalize shifted : (b.form.c + 2^32 - a.form.c % 2^32) % 2^32 = d at hn
  obtain ⟨la,lb,inj⟩ := align_sound su sv hu hv hn
    (a := dot u (a.form.xs.dropWhile fun x => decide (x.1 ≥ unit)) + i)
    (b := d + dot v (b.form.xs.dropWhile fun x => decide (x.1 ≥ unit)) + j) (by omega) (by omega)
  simp only [Lin.val] at eq
  obtain ⟨_,lanes⟩ := inj (by omega)
  have known (x : Term) (is : (lane x).isSome)
      (h : k.separates p q (a.form.xs.takeWhile fun x => decide (x.1 ≥ unit)) x) :
      x.val u % 2^32 = x.val v % 2^32 := by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨⟨j,y⟩,mem,hy⟩ := List.any_eq_true.mp h
      cases beq_iff_eq.mp hy
      exact lanes j _ mem is
    · obtain ⟨some_,same⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp some_
      have same := beq_iff_eq.mp same
      rw [pin_sound su hu hn,pin_sound sv hv (same ▸ hn)]
  have tid : u.tid % 2^32 = v.tid % 2^32 := known .tid rfl ht
  have cta : u.cta % 2^32 = v.cta % 2^32 := known .cta rfl hc
  have := su.tid; have := su.cta; have := su.grid; have := su.lanes
  have := sv.tid; have := sv.cta
  omega

/-- Byte offsets `[lo,hi)` written by the invocation `owner`. -/
structure Extent where
  lo : Nat
  hi : Nat
  owner : Nat × Nat

/-- One sweep over extents sorted by `lo`. Everything seen so far ends at `hi`,
    and extents not owned by `owner` ended before the current one began. -/
def sweep : List Extent → Nat → Nat × Nat → Bool
  | [],_,_ => true
  | e :: es,hi,owner =>
    if e.owner == owner then sweep es (max hi e.hi) owner
    else hi ≤ e.lo && sweep es e.hi e.owner

theorem sweep_sound {es hi owner} (sorted : es.Pairwise (·.lo ≤ ·.lo)) (ok : sweep es hi owner) :
    (∀ e ∈ es, e.owner = owner ∨ hi ≤ e.lo) ∧ es.Pairwise fun a b => a.owner = b.owner ∨ a.hi ≤ b.lo := by
  induction es generalizing hi owner with
  | nil => simp
  | cons e es ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    rw [sweep] at ok
    split at ok
    · rename_i same
      have same := beq_iff_eq.mp same
      obtain ⟨all,pairs⟩ := ih rest ok
      refine ⟨fun x hx => ?_,List.pairwise_cons.mpr ⟨fun x hx => ?_,pairs⟩⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact .inl same
        · exact (all x hx).imp id (by omega)
      · exact (all x hx).imp (same.trans ·.symm) (by omega)
    · obtain ⟨le,ok⟩ := Bool.and_eq_true_iff.mp ok
      have le := of_decide_eq_true le
      obtain ⟨all,pairs⟩ := ih rest ok
      refine ⟨fun x hx => ?_,List.pairwise_cons.mpr ⟨fun x hx => (all x hx).imp (·.symm) id,pairs⟩⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr le
      · exact .inr (Nat.le_trans le (first x hx))

def apart (es : List Extent) : Bool :=
  match es.mergeSort fun a b => a.lo ≤ b.lo with
  | [] => true
  | e :: es => sweep es e.hi e.owner

theorem pairwise_either {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b} (ha : a ∈ l)
    (hb : b ∈ l) : a = b ∨ R a b ∨ R b a := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact .inl rfl
    · exact .inr (.inl (first _ hb'))
    · exact .inr (.inr (first _ ha'))
    · exact ih rest ha' hb'

theorem apart_sound {es a b} (ok : apart es) (ha : a ∈ es) (hb : b ∈ es) (ne : a.owner ≠ b.owner) :
    a.hi ≤ b.lo ∨ b.hi ≤ a.lo := by
  have sorted := List.pairwise_mergeSort (le := fun a b : Extent => decide (a.lo ≤ b.lo))
    (by simp; omega) (by simp; omega) es
  simp only [decide_eq_true_eq] at sorted
  rw [← List.mem_mergeSort (le := fun a b : Extent => decide (a.lo ≤ b.lo))] at ha hb
  unfold apart at ok
  split at ok
  · rename_i e; rw [e] at ha; contradiction
  · rename_i e es' eq
    rw [eq] at ha hb sorted
    obtain ⟨_,rest⟩ := List.pairwise_cons.mp sorted
    have ⟨all,pairs⟩ := sweep_sound rest ok
    have full := List.pairwise_cons.mpr ⟨fun x hx => (all x hx).imp (·.symm) id,pairs⟩
    rcases pairwise_either full ha hb with rfl | h | h
    · contradiction
    · exact .inl (h.resolve_left ne)
    · exact .inr (h.resolve_left ne.symm)

/-- The unknown words of a term: loop counters and other ghost snapshots. -/
def unknowns : Term → List Term
  | .low (.sym i r) => [.low (.sym i r)]
  | .low (.idx i r) => [.low (.idx i r)]
  | .low (.load i r) => [.low (.load i r)]
  | .low (.round pc) => [.low (.round pc)]
  | .low x => unknowns x
  | .bin _ x y => unknowns x ++ unknowns y
  | .tri _ x y z => unknowns x ++ unknowns y ++ unknowns z
  | .sym i r => [.sym i r]
  | .idx i r => [.idx i r]
  | .load i r => [.load i r]
  | .round pc => [.round pc]
  | _ => []

/-- No ghost, hence a function of the launch, the group and the lane. -/
def Term.closed : Term → Bool
  | .sym .. | .idx .. | .load .. | .round .. | .reg .. | .top => false
  | .low x => x.closed
  | .bin _ x y => x.closed && y.closed
  | .tri _ x y z => x.closed && y.closed && z.closed
  | _ => true

theorem closed_val {t : Term} (h : t.closed) (u : Input) : t.val u.real = t.val u := by
  unfold Term.val
  induction t <;> simp_all [Term.closed,Term.eval,Input.real]

abbrev Env := List (Term × Nat)
def Env.holds (e : Env) (u : Input) := ∀ x ∈ e, x.1.val u = x.2

def plug (e : Env) (t : Term) : Term :=
  match e.lookup t with
  | some n => .num n
  | none => match t with
    | .low x => .low (plug e x)
    | .bin op x y => .bin op (plug e x) (plug e y)
    | .tri op x y z => .tri op (plug e x) (plug e y) (plug e z)
    | t => t

theorem lookup_mem {e : Env} {t n} (h : e.lookup t = some n) : (t,n) ∈ e := by
  induction e with
  | nil => contradiction
  | cons x e ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i eq
      cases Option.some.inj h
      cases beq_iff_eq.mp eq
      simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem plug_val {e : Env} {u : Input} (h : e.holds u) (t : Term) : (plug e t).val u = t.val u := by
  have hit {t n} (eq : e.lookup t = some n) : (Term.num n).val u = t.val u := (h _ (lookup_mem eq)).symm
  induction t <;> unfold plug <;> split <;> (try exact hit (by assumption)) <;>
    simp_all [Term.val,Term.eval]

/-- An upper bound of an unknown, itself free of unknowns. -/
def boundOf (path : Path) (x : Term) : Option Term :=
  path.findSome? fun
    | .bin .lt y b => if y == x && b.closed then some b else none
    | .bin .le (.bin .add64 y (.num c)) b =>
      if y == x && b.closed && word y && 0 < c && c < 2^32 then some b else none
    | _ => none

/-- The values `first`, `first + step`, ... below `limit`. -/
structure Range where
  limit : Term
  step : Term
  first : Term

def Range.closed (r : Range) : Bool := r.limit.closed && r.step.closed && r.first.closed

def Range.count (r : Range) (u : Input) : Nat := r.limit.val u / (r.step.val u % 2^32) + 1

def Range.values (r : Range) (u : Input) : List Nat :=
  let step := r.step.val u % 2^32
  (List.range (r.count u)).map fun k => r.first.val u % 2^32 % step + step * k

def Range.holds (r : Range) (u : Input) (n : Nat) : Prop :=
  n < r.limit.val u ∧ n % (r.step.val u % 2^32) = r.first.val u % 2^32 % (r.step.val u % 2^32)

theorem Range.complete {r : Range} {u : Input} {n} (h : r.holds u n) : n ∈ r.values u := by
  obtain ⟨lt,eq⟩ := h
  simp only [Range.values,Range.count,List.mem_map,List.mem_range]
  refine ⟨n / (r.step.val u % 2^32),Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt lt)),?_⟩
  rw [← eq]
  exact Nat.mod_add_div ..

/-- An unknown with a bound, and the stride of its loop if that is known. -/
def rangeOf (path : Path) (x : Term) : Option Range := do
  let limit ← boundOf path x
  let (step,first) := (path.findSome? fun
    | .bin .eq (.bin .rem32 y m) (.bin .rem32 i m') =>
      if y == x && m == m' && word x then some (m,i) else none
    | _ => none).getD (.num 1,.num 0)
  let r : Range := ⟨limit,step,first⟩
  guard r.closed
  return r

/-- All values that the unknowns can take in one invocation. -/
def choices (u : Input) : List (Term × Range) → List Env
  | [] => [[]]
  | (x,r) :: xs => (choices u xs).flatMap fun e => (r.values u).map fun n => (x,n) :: e

theorem range_closed {r : Range} (h : r.closed) (v : Input) {n} (holds : r.holds v n) :
    r.holds v.real n := by
  simp only [Range.closed,Bool.and_eq_true] at h
  obtain ⟨⟨a,b⟩,c⟩ := h
  simpa only [Range.holds,closed_val a v,closed_val b v,closed_val c v] using holds

theorem choices_complete {u : Input} (v : Input) (real : v.real = u) (xs : List (Term × Range))
    (h : ∀ x ∈ xs, x.2.closed ∧ x.2.holds v (x.1.val v)) :
    ∃ e ∈ choices u xs, e.holds v ∧ e.map Prod.fst = xs.map Prod.fst := by
  induction xs with
  | nil => exact ⟨[],by simp [choices],by simp [Env.holds],rfl⟩
  | cons x xs ih =>
    obtain ⟨e,mem,holds,eq⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨c,holds'⟩ := h x (by simp)
    have within := range_closed c v holds'
    rw [real] at within
    refine ⟨(x.1,x.1.val v) :: e,?_,?_,by simp [eq]⟩
    · simp only [choices,List.mem_flatMap,List.mem_map]
      exact ⟨e,mem,_,Range.complete within,rfl⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · exact holds y hy

/-- Unknowns with their ranges, the offset, and the facts of the path that
    can be decided once the unknowns have values. -/
structure Plan where
  vars : List (Term × Range)
  offset : Term
  facts : List Term
  width : Nat

def erase (vars : List (Term × Range)) : Env := vars.map fun x => (x.1,0)

def Site.plan (s : Site) : Option Plan := do
  let vars ← (unknowns s.offset).eraseDups.mapM fun x => (rangeOf s.path x).map fun r => (x,r)
  return ⟨vars,s.offset,s.path.filter fun f => (plug (erase vars) f).closed,s.width⟩

def Plan.run (p : Plan) (u : Input) : Option (List Extent) :=
  (choices u p.vars).foldr (fun e rest => do
    let rest ← rest
    if p.facts.all fun f => (plug e f).val u != 0 || !(plug e f).closed then
      let x := plug e p.offset
      guard x.closed
      return ⟨x.val u,x.val u + p.width,u.cta,u.tid⟩ :: rest
    else return rest) (some [])

/-- Bounds the work, never the claim: an oversized plan proves nothing. -/
def Plan.small (p : Plan) (u : Input) : Bool :=
  (p.vars.map fun x => x.2.count u).foldl (· * ·) 1 ≤ 4096

def invocations (a : Launch) (lanes : Nat) : List Input :=
  (List.range a.blocks).flatMap fun c => (List.range lanes).map fun t => ⟨a,c,t,fun _ _ => 0,fun _ => 0⟩

/-- Every extent written through these sites, over a whole dispatch. -/
def extents (a : Launch) (lanes : Nat) (sites : List Site) : Option (List Extent) := do
  let plans ← sites.mapM Site.plan
  let runs ← (invocations a lanes).mapM fun u => plans.mapM fun p =>
    if p.small u then p.run u else none
  return runs.flatten.flatten

theorem boundOf_sound {v path x b} (h : Holds v path) (ok : boundOf path x = some b) :
    b.closed ∧ x.val v < b.val v := by
  obtain ⟨t,ht,ok⟩ := List.exists_of_findSome?_eq_some ok
  split at ok <;> try contradiction
  · split at ok <;> try contradiction
    rename_i y b' hy
    simp only [Bool.and_eq_true,beq_iff_eq] at hy
    cases Option.some.inj ok
    exact ⟨hy.2,hy.1 ▸ test_true (h _ ht)⟩
  · split at ok <;> try contradiction
    rename_i y c b' hy
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hy
    cases Option.some.inj ok
    obtain ⟨⟨⟨⟨rfl,closed⟩,hw⟩,pos⟩,hc⟩ := hy
    have le : (y.val v + c) % 2^64 ≤ b.val v := test_true (h _ ht)
    have := word_sound v hw
    exact ⟨closed,by omega⟩

theorem rangeOf_sound {v path x r} (h : Holds v path) (ok : rangeOf path x = some r) :
    r.closed ∧ r.holds v (x.val v) := by
  simp only [rangeOf,guard,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨limit,hb,_,hc,ok⟩ := ok
  split at hc <;> try contradiction
  rename_i closed
  cases Option.some.inj ok
  refine ⟨closed,(boundOf_sound h hb).2,?_⟩
  cases e : List.findSome? _ path with
  | none => simp [Term.val,Term.eval,Nat.mod_one]
  | some found =>
    obtain ⟨t,ht,ok⟩ := List.exists_of_findSome?_eq_some e
    split at ok <;> try contradiction
    rename_i y m i m'
    split at ok <;> try contradiction
    rename_i same
    simp only [Bool.and_eq_true,beq_iff_eq] at same
    cases Option.some.inj ok
    obtain ⟨⟨rfl,rfl⟩,hw⟩ := same
    have eq := test_true (h _ ht)
    have small := word_sound v hw
    simp only [Term.val,Term.eval,Bin.eval,Option.getD_some] at eq small ⊢
    rw [Nat.mod_eq_of_lt small] at eq
    exact eq

theorem run_mem {p : Plan} {u : Input} {out e} (ok : p.run u = some out) (mem : e ∈ choices u p.vars)
    (facts : ∀ f ∈ p.facts, (plug e f).closed → (plug e f).val u ≠ 0) :
    (plug e p.offset).closed ∧
      ⟨(plug e p.offset).val u,(plug e p.offset).val u + p.width,u.cta,u.tid⟩ ∈ out := by
  unfold Plan.run at ok
  generalize choices u p.vars = es at ok mem
  induction es generalizing out with
  | nil => contradiction
  | cons x es ih =>
    simp only [List.foldr_cons,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨rest,hr,ok⟩ := ok
    rcases List.mem_cons.mp mem with rfl | mem
    · have : (p.facts.all fun f => (plug e f).val u != 0 || !(plug e f).closed) = true := by
        rw [List.all_eq_true]
        intro f hf
        have := facts f hf
        cases h : (plug e f).closed <;> simp_all
      rw [ite_eq_left this] at ok
      simp only [guard,Option.bind_eq_some_iff] at ok
      obtain ⟨_,hc,ok⟩ := ok
      split at hc <;> try contradiction
      rename_i closed
      cases Option.some.inj ok
      exact ⟨closed,by simp⟩
    · obtain ⟨closed,mem⟩ := ih hr mem
      refine ⟨closed,?_⟩
      split at ok
      · simp only [guard,Option.bind_eq_some_iff] at ok
        obtain ⟨_,_,ok⟩ := ok
        cases Option.some.inj ok
        exact List.mem_cons_of_mem _ mem
      · cases Option.some.inj ok
        exact mem

theorem mapM_get {f : α → Option β} {xs : List α} {ys : List β} (h : xs.mapM f = some ys)
    {x} (hx : x ∈ xs) : ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at h
    obtain ⟨b,hb,bs,hbs,h⟩ := h
    cases Option.some.inj h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b,by simp,hb⟩
    · obtain ⟨y,hy,e⟩ := ih hbs hx
      exact ⟨y,List.mem_cons_of_mem _ hy,e⟩

theorem mapM_fst {f : Term → Option Range} {xs : List Term} {ys}
    (h : xs.mapM (fun x => (f x).map fun b => (x,b)) = some ys) :
    ∀ y ∈ ys, f y.1 = some y.2 := by
  induction xs generalizing ys with
  | nil => cases Option.some.inj h; simp
  | cons a xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
    obtain ⟨_,⟨b,hb,rfl⟩,bs,hbs,h⟩ := h
    cases Option.some.inj h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hb
    · exact ih hbs y hy

theorem extents_sound {a lanes sites out} (ok : extents a lanes sites = some out) {s} (hs : s ∈ sites)
    {v : Input} (launch : v.launch = a) (cta : v.cta < a.blocks) (tid : v.tid < lanes)
    (h : Holds v s.path) :
    ⟨s.offset.val v,s.offset.val v + s.width,v.cta,v.tid⟩ ∈ out := by
  simp only [extents,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨plans,hp,runs,hr,ok⟩ := ok
  cases Option.some.inj ok
  obtain ⟨p,mp,plan⟩ := mapM_get hp hs
  have real : v.real = ⟨a,v.cta,v.tid,fun _ _ => 0,fun _ => 0⟩ := by rw [← launch]; rfl
  have inv : (⟨a,v.cta,v.tid,fun _ _ => 0,fun _ => 0⟩ : Input) ∈ invocations a lanes := by
    simp only [invocations,List.mem_flatMap,List.mem_map,List.mem_range]
    exact ⟨_,cta,_,tid,rfl⟩
  obtain ⟨row,mr,hrow⟩ := mapM_get hr inv
  obtain ⟨cell,mc,hc⟩ := mapM_get hrow mp
  split at hc <;> try contradiction
  simp only [Site.plan,bind,Option.bind_eq_some_iff] at plan
  obtain ⟨vars,hv,plan⟩ := plan
  cases Option.some.inj plan
  obtain ⟨e,me,holds,_⟩ := choices_complete v real vars fun x hx =>
    rangeOf_sound h (mapM_fst hv x hx)
  obtain ⟨closed,mem⟩ := run_mem hc me fun f hf hclosed => by
    rw [← real,closed_val hclosed,plug_val holds]
    exact h f (List.mem_filter.mp hf).1
  rw [← real,closed_val closed,plug_val holds] at mem
  exact List.mem_flatten.mpr ⟨cell,List.mem_flatten.mpr ⟨row,mr,mc⟩,mem⟩

/-- Numbers known before any launch, and numbers known at one launch. -/
def Term.literal : Term → Bool
  | .num .. => true
  | .low x => x.literal
  | .bin _ x y => x.literal && y.literal
  | .tri _ x y z => x.literal && y.literal && z.literal
  | _ => false

def atLaunch (a : Launch) : Known := fun t =>
  if t.const then some (t.val ⟨a,0,0,fun _ _ => 0,fun _ => 0⟩) else none

def atCompile : Known := fun t =>
  if t.literal then some (t.val ⟨⟨0,[],fun _ => 0,fun _ => 0⟩,0,0,fun _ _ => 0,fun _ => 0⟩) else none

theorem atLaunch_sound (a : Launch) : (atLaunch a).sound a := by
  intro t n h u hu
  unfold atLaunch at h
  split at h <;> try contradiction
  rename_i c
  cases Option.some.inj h
  exact const_val c hu

theorem literal_val {t : Term} (h : t.literal) (u v : Input) : t.val u = t.val v := by
  unfold Term.val
  induction t <;> simp_all [Term.literal,Term.eval]

theorem atCompile_sound (a : Launch) : atCompile.sound a := by
  intro t n h u _
  unfold atCompile at h
  split at h <;> try contradiction
  rename_i c
  cases Option.some.inj h
  exact literal_val c _ _

/-- The elements of stride `n` that a store covers, by its first element. -/
def Site.cells (k : Shape) (n : Nat) (s : Site) : Option Cells := do
  let (i,c) ← elementAt n s.offset
  guard (word i && 0 < n && n ≤ 2^31 && c < 2^32)
  return ⟨k.form s.path i,(c + s.width + n - 1) / n⟩

/-- The terms that all invocations of a launch agree on, or all the others. -/
def Lin.part (l : Lin) (fixed : Bool) : List (Nat × Term) := l.xs.filter (·.2.const == fixed)

theorem dot_part (u : Input) (l : Lin) : dot u l.xs = dot u (l.part true) + dot u (l.part false) := by
  unfold Lin.part
  induction l.xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [dot] at ih ⊢
    cases h : x.2.const <;> simp [h] at ih ⊢ <;> omega

theorem dot_fixed {u v : Input} (same : u.launch = v.launch) (l : Lin) :
    dot u (l.part true) = dot v (l.part true) := by
  unfold dot
  congr 1
  refine List.map_congr_left fun x hx => ?_
  have c : x.2.const = true := by simpa using (List.mem_filter.mp hx).2
  rw [const_val c same]

def Cells.vary (a : Cells) : Cells := {a with form := ⟨a.form.c,a.form.part false⟩}

def Shape.pair (k : Shape) (n : Nat) (s t : Site) : Bool :=
  match s.cells k n,t.cells k n with
  | some a,some b =>
    k.disjoint s.path t.path a b || k.disjoint t.path s.path b a ||
      (a.form.part true == b.form.part true && k.disjoint s.path t.path a.vary b.vary)
  | _,_ => false

theorem cells_sound {k : Shape} {v} {s : Site} {n} {a : Cells} (sv : k.sound v) (h : Holds v s.path)
    (ok : s.cells k n = some a) :
    ∃ i, i % 2^32 = a.form.val v % 2^32 ∧ 0 < n ∧
      ∀ x, s.offset.val v ≤ x → x < s.offset.val v + s.width → ∃ j, x / n = i + j ∧ j < a.span := by
  simp only [Site.cells,guard,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨i,c⟩,he,_,hg,ok⟩ := ok
  split at hg <;> try contradiction
  rename_i hg'
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hg'
  obtain ⟨⟨⟨hw,pos⟩,hn⟩,hc⟩ := hg'
  cases Option.some.inj ok
  have small := word_sound v hw
  have room := Nat.mul_le_mul (Nat.le_of_lt small) hn
  have eq := element_at_sound v he (by omega)
  refine ⟨i.val v,(form_sound sv h i).symm,pos,fun x lo hi => ?_⟩
  rw [eq] at lo hi
  refine ⟨(x - i.val v * n) / n,?_,?_⟩
  · have : x = n * i.val v + (x - i.val v * n) := by rw [Nat.mul_comm n]; omega
    rw [this,Nat.mul_add_div pos,← this]
  · refine Nat.div_lt_of_lt_mul (?_ : _ < n * ((c + s.width + n - 1) / n))
    have := Nat.div_add_mod (c + s.width + n - 1) n
    have := Nat.mod_lt (c + s.width + n - 1) pos
    omega

theorem pair_sound {k : Shape} {n u v} {s t : Site} (su : k.sound u) (sv : k.sound v)
    (launch : u.launch = v.launch) (hs : Holds u s.path)
    (ht : Holds v t.path) (ok : k.pair n s t) (ne : (u.cta,u.tid) ≠ (v.cta,v.tid))
    (sw : 0 < s.width) (tw : 0 < t.width) :
    s.offset.val u + s.width ≤ t.offset.val v ∨ t.offset.val v + t.width ≤ s.offset.val u := by
  unfold Shape.pair at ok
  split at ok <;> try contradiction
  rename_i a b ha hb
  obtain ⟨i,hi,_,ci⟩ := cells_sound su hs ha
  obtain ⟨j,hj,_,cj⟩ := cells_sound sv ht hb
  by_cases meet : s.offset.val u + s.width ≤ t.offset.val v ∨ t.offset.val v + t.width ≤ s.offset.val u
  · exact meet
  exfalso
  let x := max (s.offset.val u) (t.offset.val v)
  obtain ⟨p,ep,lp⟩ := ci x (by omega) (by omega)
  obtain ⟨q,eq,lq⟩ := cj x (by omega) (by omega)
  have same : (a.form.val u + p) % 2^32 = (b.form.val v + q) % 2^32 := by omega
  apply ne
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with (h | h) | ⟨fixed,h⟩
  · obtain ⟨e,f⟩ := disjoint_sound su sv hs ht h lp lq same
    rw [e,f]
  · obtain ⟨e,f⟩ := disjoint_sound sv su ht hs h lq lp same.symm
    rw [e,f]
  · have ea := dot_part u a.form
    have eb := dot_part v b.form
    rw [← fixed,← dot_fixed launch] at eb
    obtain ⟨e,f⟩ := disjoint_sound su sv hs ht h (i := p) (j := q) lp lq (by
      simp only [Lin.val,Cells.vary] at same ⊢
      omega)
    rw [e,f]

/-- An address built from memory contents, or from a loop counter that only
    memory contents bound. No launch condition can describe such a store. -/
def Term.loaded (t : Term) : Bool :=
  (unknowns t).any fun x => x matches .load .. | .low (.load ..)

def Site.scattered (s : Site) : Bool :=
  (unknowns s.offset).any fun x => x.loaded ||
    ((boundOf s.path x).isNone && s.path.any fun
      | .bin .lt y b => y == x && b.loaded
      | _ => false)

/-- Exchange two ghost snapshots, to compare sites found on different paths. -/
def swapId (i j n : Nat) : Nat := if n = i then j else if n = j then i else n

def Term.swap (i j : Nat) : Term → Term
  | .sym n r => .sym (swapId i j n) r
  | .idx n r => .idx (swapId i j n) r
  | .load n r => .load (swapId i j n) r
  | .low x => .low (x.swap i j)
  | .bin op x y => .bin op (x.swap i j) (y.swap i j)
  | .tri op x y z => .tri op (x.swap i j) (y.swap i j) (z.swap i j)
  | t => t

def Site.swap (i j : Nat) (s : Site) : Site :=
  {s with offset := s.offset.swap i j,path := s.path.map (·.swap i j)}

theorem swapId_twice (i j n) : swapId i j (swapId i j n) = n := by
  unfold swapId
  repeat' split
  all_goals omega

theorem swap_val (i j : Nat) (t : Term) (u : Input) :
    (t.swap i j).val {u with ghosts := fun n => u.ghosts (swapId i j n)} = t.val u := by
  unfold Term.val
  induction t <;> simp_all [Term.swap,Term.eval,swapId_twice]

theorem swap_hits {s : Site} {u x w} (i j) (h : s.hits u x w) : (s.swap i j).hits u x w := by
  obtain ⟨hw,mem,wr,small,g,ρ,hp,eq,fit⟩ := h
  have e := swap_val i j s.offset {u with ghosts := g, rounds := ρ}
  refine ⟨hw,mem,wr,small,fun n => g (swapId i j n),ρ,?_,?_,?_⟩
  · intro t ht
    obtain ⟨t',mem,rfl⟩ := List.mem_map.mp ht
    rw [swap_val i j t' {u with ghosts := g, rounds := ρ}]
    exact hp t' mem
  · exact eq.trans (congrArg _ e.symm)
  · exact Nat.le_trans (Nat.le_of_eq (congrArg (· + w) e)) fit

def ghostId : Term → Nat
  | .low x => ghostId x
  | .sym n _ | .idx n _ | .load n _ => n
  | _ => 0

/-- Number the snapshots of an offset in order of appearance. -/
def Site.canonical (s : Site) : Site :=
  let count := ((unknowns s.offset).map ghostId).eraseDups.length
  (List.range count).foldl (fun s k =>
    match (((unknowns s.offset).map ghostId).eraseDups)[k]? with
    | some id => s.swap id k
    | none => s) s

theorem canonical_hits {s : Site} {u x w} (h : s.hits u x w) : s.canonical.hits u x w := by
  unfold Site.canonical
  dsimp only
  generalize List.range _ = ks
  induction ks generalizing s with
  | nil => exact h
  | cons k ks ih =>
    rw [List.foldl_cons]
    apply ih
    split
    · exact swap_hits _ _ h
    · exact h

/-- Keep one site per address expression, with the facts common to all paths. -/
def join (s : Site) : List Site → List Site
  | [] => [s]
  | t :: ts =>
    if s.name == t.name && s.width == t.width && s.offset == t.offset then
      {t with path := t.path.filter s.path.contains} :: ts
    else t :: join s ts

theorem hits_weaken {s : Site} {u x w} (path : Path) (sub : ∀ t ∈ path, t ∈ s.path)
    (h : s.hits u x w) : ({s with path} : Site).hits u x w := by
  obtain ⟨hw,mem,wr,small,g,ρ,hp,rest⟩ := h
  exact ⟨hw,mem,wr,small,g,ρ,fun t ht => hp t (sub t ht),rest⟩

theorem join_hits {s : Site} {ts : List Site} {u x w} (h : s.hits u x w ∨ ∃ t ∈ ts, t.hits u x w) :
    ∃ t ∈ join s ts, t.hits u x w := by
  induction ts with
  | nil => exact ⟨s,by simp [join],h.resolve_right (by simp)⟩
  | cons t ts ih =>
    unfold join
    split
    · rename_i same
      simp only [Bool.and_eq_true,beq_iff_eq] at same
      obtain ⟨⟨en,ew⟩,eo⟩ := same
      rcases h with h | ⟨r,hr,h⟩
      · refine ⟨_,List.mem_cons_self,?_⟩
        obtain ⟨pc,name,offset,width,path⟩ := s
        dsimp only at en ew eo
        subst en ew eo
        exact hits_weaken (s := ⟨pc,t.name,t.offset,t.width,path⟩) _ (by simp) h
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨_,List.mem_cons_self,hits_weaken _ (by simp; exact fun _ h _ => h) h⟩
        · exact ⟨r,List.mem_cons_of_mem _ hr,h⟩
    · rcases h with h | ⟨r,hr,h⟩
      · obtain ⟨r,hr,h⟩ := ih (.inl h)
        exact ⟨r,List.mem_cons_of_mem _ hr,h⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨r,List.mem_cons_self,h⟩
        · obtain ⟨r,hr,h⟩ := ih (.inr ⟨r,hr,h⟩)
          exact ⟨r,List.mem_cons_of_mem _ hr,h⟩

def summarize (sites : List Site) : List Site := sites.foldr (fun s ts => join s.canonical ts) []

theorem summarize_hits {sites : List Site} {s u x w} (mem : s ∈ sites) (h : s.hits u x w) :
    ∃ t ∈ summarize sites, t.hits u x w := by
  induction sites with
  | nil => contradiction
  | cons r rs ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact join_hits (.inl (canonical_hits h))
    · exact join_hits (.inr (ih mem))

/-- The non-atomic global stores of the kernel, one entry per path. -/
def stores (m : PtxModule) (p : PtxPolicy) : List Site := ((explore m p).map Report.sites).getD []

/-- Buffers that are written at an address read from memory. Nothing is
    claimed about the stores into these. -/
def outside (raw : List Site) : List String := ((raw.filter Site.scattered).map Site.name).eraseDups

/-- The other stores, one entry per address. -/
def inside (raw : List Site) : List Site :=
  let out := outside raw
  (summarize raw).filter fun s => !out.contains s.name

def scattered (m : PtxModule) (p : PtxPolicy) : List String := outside (stores m p)
def tracked (m : PtxModule) (p : PtxPolicy) : List Site := inside (stores m p)

/-- Every pair of stores to one buffer, by the arithmetic of the indices. -/
def linear (k : Shape) (p : PtxPolicy) (g : List Site) : Bool :=
  g.all fun s => (p.buffers.find? (·.name == s.name)).any fun b => g.all fun t => k.pair b.stride s t

/-- Every pair of stores to one buffer, by listing one whole dispatch. -/
def listed (m : PtxModule) (a : Launch) (g : List Site) : Bool :=
  (extents a m.threads g).any apart

def raceOn (m : PtxModule) (p : PtxPolicy) (a : Launch) (sites : List Site) : Bool :=
  (sites.map Site.name).eraseDups.all fun n =>
    let g := sites.filter (·.name == n)
    linear ⟨atLaunch a,a.blocks,m.threads⟩ p g || listed m a g

/-- No two invocations of the launch `a` store to a common byte. -/
def raceOK (m : PtxModule) (p : PtxPolicy) (a : Launch) : Bool := raceOn m p a (tracked m p)

def staticOn (m : PtxModule) (p : PtxPolicy) (grid : Nat) (sites : List Site) : Bool :=
  grid ≤ 2^31 && (sites.map Site.name).eraseDups.all fun n =>
    linear ⟨atCompile,grid,m.threads⟩ p (sites.filter (·.name == n))

/-- The same for every launch of at most `grid` groups, whatever its scalars,
    buffer sizes and addresses. Only literals of the kernel are used. -/
def raceStatic (m : PtxModule) (p : PtxPolicy) (grid : Nat) : Bool := staticOn m p grid (tracked m p)

/- A certificate must not hold a kernel that races in every launch. Scalars
   can decide whether indices overlap, so a kernel that is not disjoint for
   all of them must show a launch without a race for each of its stores. The
   candidates below are ordinary launches. Choosing them is a heuristic, but
   each one is checked with the same predicates as any other launch. -/

def scalesOf : Term → List String
  | .bin .mul32 x y => named x ++ named y ++ scalesOf x ++ scalesOf y
  | .low x => scalesOf x
  | .bin _ x y => scalesOf x ++ scalesOf y
  | .tri _ x y z => scalesOf x ++ scalesOf y ++ scalesOf z
  | _ => []
where named
  | .low (.scalar n) | .scalar n => [n]
  | _ => []

def place (count : Nat) : Nat → List BufferSpec → List Buffer
  | _,[] => []
  | base,b :: bs =>
    let b' : Buffer := ⟨b.name,base,count,b.stride,b.writable⟩
    b' :: place count ((base + b'.bytes + 15) / 16 * 16) bs

/-- Scalars that the path to a store compares with a literal. -/
def Site.pins (s : Site) : List (String × Nat) :=
  s.path.filterMap fun
    | .bin .eq (.low (.scalar n)) (.num k) => some (n,k)
    | _ => none

def candidate (p : PtxPolicy) (scales : List String) (pins : List (String × Nat))
    (blocks count small large : Nat) : Launch :=
  ⟨blocks,place ((p.buffers.map (·.maxCount)).foldl min count) 4096 p.buffers,fun _ => 0,
    fun n => (pins.lookup n).getD (if scales.contains n then large else small)⟩

/-- Some invocation of the launch can take the branches that lead to this
    store, as far as the launch, the group and the lane decide them. Below a
    bound of zero there is no value at all, as in a loop that never runs. -/
def Site.feasible (m : PtxModule) (a : Launch) (s : Site) : Bool :=
  let facts := s.path.filterMap fun
    | .bin .lt x b => if x.closed then guard b.closed *> some (.bin .lt x b) else if b.closed then some b else none
    | t => if t.closed then some t else none
  (invocations a m.threads).any fun u => facts.all fun f => f.val u != 0

/-- No launch reaches this store, such as one that needs a second grid row. -/
def Site.dead (s : Site) : Bool := s.path.any fun f => atCompile f == some 0

def readsGroup (m : PtxModule) : Bool :=
  m.code.any fun
    | .alu _ _ _ args => args.contains (.special .ctaid_x)
    | _ => false

/-- Several groups, unless the kernel ignores its group number and is meant for
    one. The short buffers hold two groups, which is enough for the length
    guards to silence the groups beyond the planes of a multi-plane kernel.
    An odd length leaves a tail behind the whole vectors. -/
def freeLaunch (m : PtxModule) (p : PtxPolicy) (sites : List Site) (s : Site) : Option Launch :=
  let scales := (sites.flatMap fun s => scalesOf s.offset).eraseDups
  let shapes := (if readsGroup m then [3,2] else [1]).flatMap fun b =>
    [(b,2^28),(b,2*m.threads),(b,2*m.threads+3)]
  let values := if p.scalars.all (·.1 == .f32) then [(0,0)]
    else [(64,4096),(1024,4096),(4,1024),(2,1024),(1,1024),(16,16),(0,0)]
  shapes.findSome? fun (blocks,count) =>
    values.findSome? fun (small,large) =>
      let a := candidate p scales s.pins blocks count small large
      if launchOK p a && s.feasible m a && raceOn m p a sites then some a else none

/-- The first store without a race-free launch that reaches it. -/
def racy (m : PtxModule) (p : PtxPolicy) (sites : List Site) : Option Site :=
  if staticOn m p 3 sites then none
  else sites.find? fun s => !s.dead &&
    !(sites.any fun t => t.pc == s.pc && (freeLaunch m p sites t).isSome)

def certify (m : PtxModule) (p : PtxPolicy) : Bool :=
  (explore m p).any fun rep => rep.out.isSome && (racy m p (inside rep.sites)).isNone

def certifyText (text : String) (p : PtxPolicy) : Option PtxModule := do
  let m ← decodePtx text
  guard (certify m p)
  return m

theorem certifyText_sound {text p m} (ok : certifyText text p = some m) :
    renderPtx m = text ∧ certify m p = true := by
  simp [certifyText,guard,Option.bind_eq_some_iff] at ok
  grind [decode_exact]

/-- Each PC occurrence is reached by every lane, in order, before return.
    Equality of counts alone would permit distinct static barrier sites. -/
def Invariant {n} (m : PtxModule) (a : Launch) (s : PtxMachine n) : Prop :=
  (∀ i, ∀ e ∈ s.remaining i, Safe m a e) ∧
  ∀ i j, syncs (s.remaining i) = syncs (s.remaining j)

theorem preserved {n} {m : PtxModule} {a : Launch} {s t : PtxMachine n}
    (h : Invariant m a s) (st : Step s t) : Invariant m a t := by
  obtain ⟨safe,uniform⟩ := h
  cases st with
  | localStep i e tail data head localOnly =>
    have eq : syncs tail = syncs (s.remaining i) := by simp [head, syncs, localOnly]
    constructor
    · intro j ev he
      simp only at he
      split at he
      · subst j; apply safe i; rw [head]; exact List.mem_cons_of_mem _ he
      · exact safe j ev he
    · intro j k
      simp only
      split <;> split <;> (try rw [eq]) <;> apply uniform
  | rendezvous pc heads tails all same =>
    constructor
    · intro j ev he
      apply safe j
      rw [all j]
      exact List.mem_cons_of_mem _ he
    · intro j k
      have hjk := uniform j k
      simpa [all, syncs, same] using hjk

/-- If anyone is still active there is an enabled local step or a unanimous
    rendezvous. An early return opposite a pending barrier is impossible. -/
theorem progress {n} {m : PtxModule} {a : Launch} {s : PtxMachine n}
    (h : Invariant m a s) :
    (∀ i, s.active i = false) ∨ ∃ t, Step s t := by
  classical
  by_cases localReady : ∃ i e tail, s.remaining i = e :: tail ∧ e.syncPC = none
  · obtain ⟨i,e,tail,hd,he⟩ := localReady
    exact .inr ⟨_,.localStep i e tail (fun _index => 0) hd he⟩
  have ready : ∀ i, s.remaining i = [] ∨
      ∃ e pc tail, s.remaining i = e :: tail ∧ e.syncPC = some pc := by
    intro i
    cases hd : s.remaining i with
    | nil => exact .inl rfl
    | cons e tail =>
      cases he : e.syncPC with
      | none => exact False.elim (localReady ⟨i,e,tail,hd,he⟩)
      | some pc => exact .inr ⟨e,pc,tail,rfl,he⟩
  by_cases done : ∀ i, s.remaining i = []
  · exact .inl (by simp [PtxMachine.active, done])
  right
  obtain ⟨i,hi⟩ := Classical.not_forall.mp done
  obtain ⟨e,pc,tail,hd,he⟩ := (ready i).resolve_left hi
  have meet (j) : ∃ f rest, s.remaining j = f :: rest ∧ f.syncPC = some pc := by
    have eq := h.2 i j
    rcases ready j with hj | ⟨f,pc',tail',hj,hf⟩
    · simp [hd,hj,syncs,he] at eq
    · simp [hd,hj,syncs,he,hf] at eq
      exact ⟨f,tail',hj,by rw [hf,eq.1]⟩
  obtain ⟨heads,meet⟩ := Classical.axiomOfChoice meet
  obtain ⟨tails,meet⟩ := Classical.axiomOfChoice meet
  exact ⟨_,.rendezvous pc heads tails (fun j => (meet j).1) fun j => (meet j).2⟩

def work {n} (s : PtxMachine n) : Nat :=
  ((List.finRange n).map fun i => (s.remaining i).length).sum

private theorem sum_decreases {n} (f g : Fin n → Nat) (le : ∀ i, f i ≤ g i)
    (i : Fin n) (lt : f i < g i) (is : List (Fin n)) :
    (is.map f).sum ≤ (is.map g).sum ∧ (i ∈ is → (is.map f).sum < (is.map g).sum) := by
  induction is with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    have := le j
    refine ⟨by omega, ?_⟩
    rintro (rfl | h)
    · omega
    · have := ih.2 h
      omega

/-- Even an adversarial scheduler cannot postpone a barrier forever. -/
theorem work_decreases {n} (hn : 0 < n) {s t : PtxMachine n} (st : Step s t) :
    work t < work s := by
  have decreases : (∀ i, (t.remaining i).length ≤ (s.remaining i).length) ∧
      ∃ i, (t.remaining i).length < (s.remaining i).length := by
    cases st with
    | localStep i e tail data head localOnly =>
      constructor
      · intro j
        simp only
        split
        · subst j; simp [head]
        · exact Nat.le_refl _
      · exact ⟨i,by simp [head]⟩
    | rendezvous pc heads tails all same =>
      exact ⟨by simp [all],⟨0,hn⟩,by simp [all]⟩
  obtain ⟨le,i,lt⟩ := decreases
  exact (sum_decreases _ _ le i lt _).2 (List.mem_finRange i)

inductive Reach {n} (s : PtxMachine n) : PtxMachine n → Prop where
  | initial : Reach s s
  | next {t u} : Reach s t → Step t u → Reach s u

theorem reachable_safe {n} {m : PtxModule} {a : Launch} {s t : PtxMachine n}
    (init : Invariant m a s) (r : Reach s t) : Invariant m a t := by
  induction r with
  | initial => exact init
  | next _ st ih => exact preserved ih st

def laneInput (a : Launch) (cta : Nat) (i : Fin n) : Input := ⟨a,cta,i.val,fun _ _ => 0,fun _ => 0⟩

theorem explore_threads {m p rep} (ok : explore m p = some rep) :
    0 < m.threads ∧ m.threads ≤ 1024 := by
  simp [explore,guard,Option.bind_eq_some_iff] at ok
  have hs := ok.1
  simp only [structureOK,Bool.and_eq_true,decide_eq_true_eq] at hs
  grind

theorem lane_sound {m p rep plan} (ok : explore m p = some rep) (hout : rep.out = some plan)
    {u} (v : Valid m p u) (data : Oracle) (r : Regs) :
    Good rep.sites m u data 0 0 r (plan.eval u fun _ _ => []) := by
  simp [explore,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,hgo,hb⟩ := ok
  exact check_sound rep.sites m p _ _ hgo v (again := ⟨fun _ => [],fun _ _ => []⟩)
    (by simp [State,Models,Term.known,Holds,Resume]) (by simp [Report.fits,hb,hout])

theorem executes_unique {m u data k pc r xs ys}
    (a : Executes m u data k pc r xs) (b : Executes m u data k pc r ys) : xs = ys := by
  induction a generalizing ys with
  | ret h =>
    cases b with
    | ret => rfl
    | next h' _ => simp [h,advance] at h'
  | next h _ ih =>
    cases b with
    | ret h' => simp [h',advance] at h
    | next h' tail =>
      rw [h] at h'
      cases Option.some.inj h'
      exact congrArg _ (ih tail)

/-- Distinct invocations of one dispatch never store to a common byte with
    non-atomic global stores. The invocations are arbitrary: any two lanes of
    any two groups, with arbitrary contents of memory, initial registers and
    results of loads, atomics, shuffles and floating operations. The claim
    omits stores into the buffers `except`. It says nothing about loads. -/
def WriteRaceFree (m : PtxModule) (a : Launch) (except : List String) : Prop :=
  ∀ (c₁ c₂ : Nat) (t₁ t₂ : Fin m.threads), c₁ < a.blocks → c₂ < a.blocks → (c₁,t₁) ≠ (c₂,t₂) →
  ∀ (d₁ d₂ : Oracle) (r₁ r₂ : Regs) (es₁ es₂ : List Event),
    Executes m (laneInput a c₁ t₁) d₁ 0 0 r₁ es₁ → Executes m (laneInput a c₂ t₂) d₂ 0 0 r₂ es₂ →
  ∀ sp₁ sp₂ x₁ x₂ ty₁ ty₂, .access sp₁ x₁ ty₁ true ∈ es₁ → .access sp₂ x₂ ty₂ true ∈ es₂ →
    sp₁ ≠ .shared → sp₂ ≠ .shared →
    (∀ n ∈ except, ¬ ((a.buf n).base ≤ x₁ ∧ x₁ + ty₁.bytes ≤ (a.buf n).base + (a.buf n).bytes)) →
    x₁ + ty₁.bytes ≤ x₂ ∨ x₂ + ty₂.bytes ≤ x₁

theorem buf_name (a : Launch) (n : String) : (a.buf n).name = n := by
  unfold Launch.buf
  cases h : a.buffers.find? (·.name == n) with
  | none => rfl
  | some b => simpa using List.find?_some h

theorem group_disjoint {m p a} (engine : ∀ n ∈ ((tracked m p).map Site.name).eraseDups,
      let g := (tracked m p).filter (·.name == n)
      (∃ k : Shape, linear k p g ∧ ∀ u : Input, u.launch = a → u.cta < a.blocks → u.tid < m.threads →
        k.sound u) ∨ listed m a g)
    {u v : Input} (lu : u.launch = a) (lv : v.launch = a) (cu : u.cta < a.blocks) (cv : v.cta < a.blocks)
    (tu : u.tid < m.threads) (tv : v.tid < m.threads) (ne : (u.cta,u.tid) ≠ (v.cta,v.tid))
    {s t : Site} (hs : s ∈ tracked m p) (ht : t ∈ tracked m p) (same : s.name = t.name)
    (pu : Holds u s.path) (pv : Holds v t.path) (sw : 0 < s.width) (tw : 0 < t.width) :
    s.offset.val u + s.width ≤ t.offset.val v ∨ t.offset.val v + t.width ≤ s.offset.val u := by
  have ms : s ∈ (tracked m p).filter (·.name == s.name) := by simp [hs]
  have mt : t ∈ (tracked m p).filter (·.name == s.name) := by simp [ht,same]
  rcases engine s.name (by simpa using ⟨s,hs,rfl⟩) with ⟨k,ok,sound⟩ | ok
  · have ok := List.all_eq_true.mp ok s ms
    obtain ⟨b,_,ok⟩ := (Option.any_eq_true ..).mp ok
    exact pair_sound (sound u lu cu tu) (sound v lv cv tv) (lu.trans lv.symm) pu pv (List.all_eq_true.mp ok t mt) ne sw tw
  · obtain ⟨es,he,ok⟩ := (Option.any_eq_true ..).mp ok
    exact apart_sound ok (extents_sound he ms lu cu tu pu) (extents_sound he mt lv cv tv pv) ne

theorem write_disjoint {m p a} (cert : (explore m p).any (·.out.isSome)) (launch : launchOK p a)
    (shared : ∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64)
    (engine : ∀ n ∈ ((tracked m p).map Site.name).eraseDups,
      let g := (tracked m p).filter (·.name == n)
      (∃ k : Shape, linear k p g ∧ ∀ u : Input, u.launch = a → u.cta < a.blocks → u.tid < m.threads →
        k.sound u) ∨ listed m a g) :
    WriteRaceFree m a (scattered m p) := by
  obtain ⟨rep,hx,hout⟩ := (Option.any_eq_true ..).mp cert
  obtain ⟨plan,hout⟩ := Option.isSome_iff_exists.mp hout
  intro c₁ c₂ t₁ t₂ hc₁ hc₂ ne d₁ d₂ r₁ r₂ es₁ es₂ run₁ run₂ sp₁ sp₂ x₁ x₂ ty₁ ty₂ e₁ e₂ g₁ g₂ out
  have hn := (explore_threads hx).2
  have site (c) (t : Fin m.threads) (hc : c < a.blocks) (d r es) (run : Executes m (laneInput a c t) d 0 0 r es)
      (sp : Space) (x : Nat) (ty : PtxType) (e : .access sp x ty true ∈ es) (g : sp ≠ .shared) :
      ∃ s ∈ summarize (stores m p), s.hits (laneInput a c t) x ty.bytes := by
    obtain ⟨es',run',safe,_⟩ := lane_sound hx hout (u := laneInput a c t) ⟨launch,hc,t.isLt,hn,shared⟩ d r
    rw [executes_unique run run'] at e
    obtain ⟨s,mem,h⟩ := (safe _ e).2 g
    exact summarize_hits (by simpa [stores,hx] using mem) h
  obtain ⟨s,ms,hs⟩ := site c₁ t₁ hc₁ d₁ r₁ es₁ run₁ sp₁ x₁ ty₁ e₁ g₁
  obtain ⟨t,mt,ht⟩ := site c₂ t₂ hc₂ d₂ r₂ es₂ run₂ sp₂ x₂ ty₂ e₂ g₂
  obtain ⟨ws,bs,wr,_,gs,ρs,ps,eqs,fs⟩ := hs
  obtain ⟨wt,bt,_,_,gt,ρt,pt,eqt,ft⟩ := ht
  have pos (t : PtxType) : 0 < t.bytes := by cases t <;> decide
  have lay : layout a.buffers := by
    simp only [launchOK,Bool.and_eq_true] at launch
    exact launch.1.1.2
  let u : Input := {laneInput a c₁ t₁ with ghosts := gs, rounds := ρs}
  let v : Input := {laneInput a c₂ t₂ with ghosts := gt, rounds := ρt}
  change x₁ = (a.buf s.name).base + s.offset.val u at eqs
  change x₂ = (a.buf t.name).base + t.offset.val v at eqt
  change s.offset.val u + ty₁.bytes ≤ (a.buf s.name).bytes at fs
  change t.offset.val v + ty₂.bytes ≤ (a.buf t.name).bytes at ft
  by_cases same : s.name = t.name
  · have keep : s.name ∉ scattered m p := fun mem => out _ mem (by omega)
    have ks : s ∈ tracked m p := List.mem_filter.mpr ⟨ms,by simpa [scattered] using keep⟩
    have kt : t ∈ tracked m p := List.mem_filter.mpr ⟨mt,by simpa [scattered] using same ▸ keep⟩
    have := group_disjoint engine (u := u) (v := v) rfl rfl hc₁ hc₂ t₁.isLt t₂.isLt
      (fun h => ne (by simpa [u,v,laneInput,Fin.ext_iff] using h)) ks kt same ps pt (ws ▸ pos _) (wt ▸ pos _)
    rw [← same] at eqt
    rw [ws,wt] at this
    omega
  · have := physical_disjoint lay bs bt (by rwa [laneInput,laneInput,buf_name,buf_name]) (.inl wr)
    change (a.buf s.name).base + (a.buf s.name).bytes ≤ (a.buf t.name).base ∨
      (a.buf t.name).base + (a.buf t.name).bytes ≤ (a.buf s.name).base at this
    omega

theorem certify_analyze {m p} (ok : certify m p) : (analyze m p).isSome := by
  obtain ⟨rep,hx,ok⟩ := (Option.any_eq_true ..).mp ok
  simp only [analyze,hx,Option.bind_some]
  exact (Bool.and_eq_true_iff.mp ok).1

theorem analyzed {m p} (cert : (analyze m p).isSome) : (explore m p).any (·.out.isSome) := by
  obtain ⟨plan,h⟩ := Option.isSome_iff_exists.mp cert
  obtain ⟨rep,hx,hout⟩ := Option.bind_eq_some_iff.mp h
  exact (Option.any_eq_true ..).mpr ⟨rep,hx,by simp [hout]⟩

theorem lanes_small {m p} (cert : (analyze m p).isSome) : m.threads ≤ 2^31 := by
  obtain ⟨rep,hx,_⟩ := (Option.any_eq_true ..).mp (analyzed cert)
  have := (explore_threads hx).2
  omega

theorem grid_small {p a} (launch : launchOK p a) : a.blocks ≤ 2^31 := by
  simp only [launchOK,Bool.and_eq_true,decide_eq_true_eq] at launch
  omega

/-- Any launch that passes `raceOK` is free of write races. -/
theorem race_sound {m p a} (cert : (analyze m p).isSome) (launch : launchOK p a) (race : raceOK m p a)
    (shared : ∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64) :
    WriteRaceFree m a (scattered m p) := by
  refine write_disjoint (analyzed cert) launch shared fun n hn => ?_
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp race n hn) with ok | ok
  · exact .inl ⟨_,ok,fun u hu hc ht => ⟨hu ▸ atLaunch_sound a,hc,ht,grid_small launch,lanes_small cert⟩⟩
  · exact .inr ok

/-- A kernel that passes `raceStatic` is free of write races in every legal
    launch up to that many groups. -/
theorem race_static_sound {m p a grid} (cert : (analyze m p).isSome) (launch : launchOK p a)
    (race : raceStatic m p grid) (fits : a.blocks ≤ grid)
    (shared : ∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64) :
    WriteRaceFree m a (scattered m p) := by
  obtain ⟨small,race⟩ := Bool.and_eq_true_iff.mp race
  refine write_disjoint (analyzed cert) launch shared fun n hn => .inl ⟨_,List.all_eq_true.mp race n hn,?_⟩
  exact fun u hu hc ht => ⟨hu ▸ atCompile_sound a,Nat.lt_of_lt_of_le hc fits,ht,
    of_decide_eq_true small,lanes_small cert⟩

theorem freeLaunch_sound {m p sites s a} (h : freeLaunch m p sites s = some a) :
    launchOK p a ∧ s.feasible m a ∧ raceOn m p a sites := by
  unfold freeLaunch at h
  obtain ⟨_,_,h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨_,_,h⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h
  split at h <;> try contradiction
  rename_i ok
  cases Option.some.inj h
  simp only [Bool.and_eq_true] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

/-- What a certificate says about races without knowing the launch. Either
    every launch of up to three groups is free of them, or each store that can
    run at all has a legal launch that reaches it and is free of them. For a
    particular launch, use `race_sound` or `race_static_sound`. -/
theorem certify_races {m p} (ok : certify m p) :
    (∀ a, launchOK p a → a.blocks ≤ 3 → (∀ name size, (name,size) ∈ m.shared →
        a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64) →
      WriteRaceFree m a (scattered m p)) ∨
    ∀ s ∈ tracked m p, s.dead = false → ∃ t ∈ tracked m p, t.pc = s.pc ∧ ∃ a, launchOK p a ∧
      t.feasible m a ∧ ((∀ name size, (name,size) ∈ m.shared →
        a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64) →
      WriteRaceFree m a (scattered m p)) := by
  have cert := certify_analyze ok
  obtain ⟨rep,hx,ok⟩ := (Option.any_eq_true ..).mp ok
  have none_ := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp ok).2
  have eq : inside rep.sites = tracked m p := by simp [tracked,stores,hx]
  rw [eq] at none_
  unfold racy at none_
  split at none_
  · rename_i static
    exact .inl fun a launch fits shared => race_static_sound cert launch static fits shared
  · refine .inr fun s hs live => ?_
    have h := List.find?_eq_none.mp none_ s hs
    simp only [live,Bool.not_false,Bool.true_and,Bool.not_eq_true,Bool.not_eq_false',
      List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨t,ht,same,w⟩ := h
    obtain ⟨a,w⟩ := Option.isSome_iff_exists.mp w
    obtain ⟨launch,reach,race⟩ := freeLaunch_sound w
    exact ⟨t,ht,same,a,launch,reach,race_sound cert launch race⟩

/-- Instructions that a whole warp executes together. -/
def PtxInsn.collective : PtxInsn → Bool
  | .warp .. | .mma .. | .ldmatrix .. => true
  | _ => false

/-- A collective instruction needs full warps. Otherwise it is a fault, and no
    execution has an event for it. -/
theorem collective_full {m : PtxModule} {pc : Nat} {op : PtxInsn} (code : m.code[pc]? = some op)
    (coll : op.collective) (live : fetch m pc ≠ .fault) : m.threads % 32 = 0 := by
  unfold fetch at live
  simp only [code,Option.map_some,Option.getD_some] at live
  cases op
  case warp | mma | ldmatrix =>
    simp only [lower] at live
    split at live
    · exact beq_iff_eq.mp (by assumption)
    · exact absurd rfl live
  all_goals exact Bool.noConfusion coll

/-- An event carries the location of a synchronizing instruction only if the
    lane really executed the instruction there. -/
theorem executes_sync {m u data k pc r es} (run : Executes m u data k pc r es) :
    ∀ e ∈ es, ∀ at_, e.syncPC = some at_ →
      (∃ ds, fetch m at_ = .sync ds) ∨ ∃ a ds, fetch m at_ = .gather a ds := by
  induction run with
  | ret => intro e he; contradiction
  | @next k pc r e dest s es h rest ih =>
    intro e' he' at_ sync
    rcases List.mem_cons.mp he' with rfl | he'
    · cases hf : fetch m pc <;> rw [hf,advance] at h <;>
        first
        | contradiction
        | (cases Option.some.inj h
           first
           | (cases Option.some.inj sync
              first
              | exact .inl ⟨_,hf⟩
              | exact .inr ⟨_,_,hf⟩)
           | contradiction)
    · exact ih e' he' at_ sync

/-- Position of a rendezvous in one lane, matched in another lane. -/
theorem syncs_split {xs ys : List Event} (same : syncs xs = syncs ys) {pre e post pc}
    (hx : xs = pre ++ e :: post) (he : e.syncPC = some pc) :
    ∃ pre' e' post', ys = pre' ++ e' :: post' ∧ e'.syncPC = some pc ∧ syncs pre' = syncs pre := by
  subst hx
  have eq : syncs ys = syncs pre ++ pc :: syncs post := by
    rw [← same]
    simp [syncs,he]
  clear same
  generalize syncs pre = before at eq
  induction ys generalizing before with
  | nil => simp [syncs] at eq
  | cons y ys ih =>
    cases hy : y.syncPC with
    | none =>
      obtain ⟨pre',e',post',rfl,he',hp⟩ := ih before (by simpa [syncs,hy] using eq)
      exact ⟨y :: pre',e',post',rfl,he',by simpa [syncs,hy] using hp⟩
    | some q =>
      cases before with
      | nil =>
        simp [syncs,hy] at eq
        exact ⟨[],y,ys,rfl,by rw [hy,eq.1],rfl⟩
      | cons b before =>
        simp [syncs,hy] at eq
        obtain ⟨pre',e',post',rfl,he',hp⟩ := ih before (by simpa [syncs] using eq.2)
        exact ⟨y :: pre',e',post',rfl,he',by simp only [syncs] at hp; simp [syncs,hy,hp,eq.1]⟩

/-- Any legal grid, descriptor lengths, physical addresses, arbitrary bytes,
    initial register contents and per-instruction read results. All lanes
    terminate. Every possible execution has the certified schedule. At every
    reachable state either the CTA has returned or a step is enabled and
    every possible step strictly decreases the remaining work. -/
theorem ptx_certify_sound {m p} (ok : certify m p)
    (a : Launch) (cta : Nat) (launch : launchOK p a) (hc : cta < a.blocks)
    (shared : ∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64)
    (data : Fin m.threads → Oracle) (regs : Fin m.threads → Regs)
    (g sh : Nat → UInt8) :
    layout a.buffers = true ∧
    (∀ i : Fin m.threads, ∃ es, Executes m (laneInput a cta i) (data i) 0 0 (regs i) es) ∧
    ∀ traces : Fin m.threads → List Event,
      (∀ i, Executes m (laneInput a cta i) (data i) 0 0 (regs i) (traces i)) →
      ∀ t, Reach ⟨traces,g,sh⟩ t →
        Invariant m a t ∧ ((∀ i, t.active i = false) ∨ ∃ u, Step t u) ∧
          ∀ u, Step t u → work u < work t := by
  obtain ⟨plan,ha⟩ := Option.isSome_iff_exists.mp (certify_analyze ok)
  obtain ⟨rep,hx,hout⟩ := Option.bind_eq_some_iff.mp ha
  have hn := explore_threads hx
  have lanes (i : Fin m.threads) := lane_sound hx hout (u := laneInput a cta i)
    ⟨launch,hc,i.isLt,hn.2,shared⟩ (data i) (regs i)
  refine ⟨by simp only [launchOK,Bool.and_eq_true] at launch; exact launch.1.1.2,
    fun i => ?_,?_⟩
  · obtain ⟨es,run,_⟩ := lanes i
    exact ⟨es,run⟩
  intro traces runs t reach
  have facts (i : Fin m.threads) :
      (∀ e ∈ traces i, Safe m a e) ∧ syncs (traces i) =
        plan.eval ⟨a,cta,0,fun _ _ => 0,fun _ => 0⟩ fun _ _ => [] := by
    obtain ⟨es,run,safe,eq⟩ := lanes i
    rw [executes_unique (runs i) run]
    exact ⟨fun e he => (safe e he).1,eq.trans (Schedule.eval_common (by rfl) _ plan)⟩
  have inv := reachable_safe (m := m) (a := a)
    ⟨fun i => (facts i).1, fun i j => (facts i).2.trans (facts j).2.symm⟩ reach
  exact ⟨inv,progress inv,fun _ st => work_decreases hn.1 st⟩

/-- What `mma.sync`, `ldmatrix`, shuffles and votes require of a warp. Take any
    complete executions of the lanes of one group, with arbitrary memory. If a
    lane reaches such an instruction, then its warp has all 32 lanes, and each of
    them reaches the same instruction after the same rendezvous as this lane.
    Thus none has returned before or waits elsewhere. This holds separately for
    every dynamic instance, such as each round of a loop, and does not depend on
    how the lanes interleave. A lane's own row of an `ldmatrix` is 16-byte
    aligned and inside one shared array, whatever the launch. -/
theorem ptx_warp_sound {m p} (ok : certify m p)
    (a : Launch) (cta : Nat) (launch : launchOK p a) (hc : cta < a.blocks)
    (shared : ∀ name size, (name,size) ∈ m.shared →
      a.sharedBase name % 16 = 0 ∧ a.sharedBase name + size < 2^64)
    (data : Fin m.threads → Oracle) (regs : Fin m.threads → Regs) (traces : Fin m.threads → List Event)
    (runs : ∀ i, Executes m (laneInput a cta i) (data i) 0 0 (regs i) (traces i))
    (i : Fin m.threads) {pre e post pc op} (here : traces i = pre ++ e :: post)
    (sync : e.syncPC = some pc) (code : m.code[pc]? = some op) (coll : op.collective) :
    m.threads % 32 = 0 ∧
    (∀ lane < 32, ∃ j : Fin m.threads, j.val = i.val / 32 * 32 + lane ∧
      ∃ pre' e' post', traces j = pre' ++ e' :: post' ∧ e'.syncPC = some pc ∧ syncs pre' = syncs pre) ∧
    ∀ addr, e = .gather pc addr → addr % 16 = 0 ∧ ∃ name size, (name,size) ∈ m.shared ∧
      a.sharedBase name ≤ addr ∧ addr + 16 ≤ a.sharedBase name + size := by
  have inv := ((ptx_certify_sound ok a cta launch hc shared data regs (fun _ => 0) (fun _ => 0)).2.2
    traces runs _ .initial).1
  have live : fetch m pc ≠ .fault := by
    rcases executes_sync (runs i) e (by simp [here]) pc sync with ⟨_,h⟩ | ⟨_,_,h⟩ <;> simp [h]
  have full := collective_full code coll live
  refine ⟨full,fun lane hl => ?_,fun addr he => ?_⟩
  · have := i.isLt
    exact ⟨⟨i.val / 32 * 32 + lane,by omega⟩,rfl,syncs_split (inv.2 i _) here sync⟩
  · have safe := inv.1 i e (by simp [here])
    rw [he] at safe
    exact ⟨safe.1,safe.2.2⟩

end MallowCert.Ptx
