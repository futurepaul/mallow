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
  | .idx .. | .sym .. | .tid | .reg .. | .top => false
  | .low x => x.uniform
  | .bin _ x y => x.uniform && y.uniform
  | .tri _ x y z => x.uniform && y.uniform && z.uniform
  | _ => true

def common (u : Input) : Input := {u.real with tid := 0}

theorem uniform_val {x : Term} (h : x.uniform) (u : Input) :
    x.val (common u) = x.val u := by
  unfold Term.val
  induction x <;> simp_all [Term.uniform,Term.eval,common,Input.real]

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
  | .idx .. | .sym .. => .num 0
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

/-- A taken and.pred implies both tests. Even for arbitrary bits,
    a nonzero bitwise conjunction entails two nonzero inputs. -/
def assumeTrue : Term → Path → Path
  | .bin .band a b, path => assumeTrue a (assumeTrue b path)
  | x,path => x :: path

theorem assumeTrue_sound {u path x} (hp : Holds u path) (hx : Term.val u x ≠ 0) :
    Holds u (assumeTrue x path) := by
  induction x, path using assumeTrue.induct with
  | case1 a b path ih jh =>
    have pair : a.val u ≠ 0 ∧ b.val u ≠ 0 := by
      change (a.val u &&& b.val u) % 2^32 ≠ 0 at hx
      constructor <;> intro he <;> simp [he] at hx
    rw [assumeTrue]
    exact jh (ih hp pair.2) pair.1
  | case2 x path he =>
    rw [assumeTrue] <;> try exact he
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hp _ hy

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

/-- Element `i` plus a byte offset, with `limit` counting elements. Only
    word arrays permit one access to span four consecutive elements. -/
def extentOK (path : Path) (i limit : Term) (stride offset width : Nat) : Bool :=
  (fieldOK stride offset width && (covers path i limit 1 || rectOK path i limit)) ||
  (stride == 4 && offset == 0 && width == 16 && aligned4 i && covers path i limit 4)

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
  rcases ok with ⟨hf,hc|hr⟩|⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,ha⟩,hc⟩
  · exact field_sound al (covers_sound h hc) hf
  · exact field_sound al (rect_sound h hr) hf
  · have := aligned_sound u _ ha
    have := covers_sound h hc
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

theorem global_sound {m p u path name x t w sp} (v : Valid m p u) (h : Holds u path)
    (hs : (sp == Space.shared) = false)
    (ok : globalOK p path name x (PtxType.bytes t) w) :
    Safe m u.launch (.access sp ((Term.bin .add64 (.base name) x).val u) t w) := by
  simp only [globalOK,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',beq_iff_eq,Option.any_eq_true] at ok
  obtain ⟨b,hb,⟨rfl,hw⟩,⟨i,c⟩,hi,cases⟩ := ok
  obtain ⟨mem,⟨_,_,endLt⟩,stride,al,wr,hl,_⟩ := buffer_facts v hb
  rw [Buffer.bytes,stride] at endLt
  simp only [Safe,hs,Bool.false_eq_true,↓reduceIte]
  suffices bound : i.val u * b.stride + c + t.bytes ≤ (u.launch.buf b.name).count * b.stride ∧
      ((u.launch.buf b.name).base + (i.val u * b.stride + c)) % t.bytes = 0 by
    rw [← element_at_sound u hi (by omega)] at bound
    simp only [Term.val,Term.eval,Bin.eval] at bound ⊢
    rw [Nat.mod_eq_of_lt (show (u.launch.buf b.name).base + x.eval u (fun _ => 0) < 2^64 by omega)]
    refine ⟨?_,?_,_,mem,by grind,?_,?_⟩ <;> try rw [Buffer.bytes,stride]
    all_goals omega
  rcases cases with hp | hp
  · obtain ⟨hle,ha⟩ := extent_sound h al hp
    exact ⟨Nat.le_trans hle (Nat.mul_le_mul_right b.stride hl),ha⟩
  · exact extent_sound h al hp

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

def sharedOK (m : PtxModule) (path : Path) (name : String) (x : Term) (width : Nat) : Bool :=
  m.shared.any fun b => b.1 == name && (
    (width == 4 && (sharedLimit m path x).any fun n => n % 4 == 0 && n + 4 ≤ b.2) ||
    (elementAt 4 x).any fun e => extentOK path e.1 (.num (b.2/4)) 4 e.2 width)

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
    obtain ⟨hle,ha⟩ := extent_sound h al he
    have small : i.val u * 4 + c + t.bytes ≤ size := by
      simp only [Term.val,Term.eval] at hle ⊢
      omega
    rw [← element_at_sound u hi (by omega)] at hle ha
    simp only [Term.val,Term.eval] at hle ha ⊢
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

/-- Only a uniform branch can choose between different barrier schedules.
    A loop backedge has no exit schedule of its own. No sync may occur on
    the way to a backedge, even on just one path through an iteration. -/
inductive Schedule where
  | done
  | sync (pc : Nat) (tail : Schedule)
  | choice (guard : Term) (yes no : Schedule)
  deriving DecidableEq, Repr

def Schedule.eval (u : Input) : Schedule → List Nat
  | .done => []
  | .sync pc tail => pc :: tail.eval u
  | .choice x a b => if x.val (common u) ≠ 0 then a.eval u else b.eval u

structure Report where
  back : List Nat
  out : Option Schedule
  cost : Nat := 0
  deriving Repr

def Report.fits (u : Input) (again : Nat → List Nat) (goal : List Nat) (r : Report) :=
  (∀ id ∈ r.back, goal = again id) ∧ ∀ s, r.out = some s → goal = s.eval u

def merge (x : Term) (a b : Report) : Option Report :=
  match a.out,b.out with
  | some l,some r =>
    if l = r then some ⟨a.back ++ b.back,some l,a.cost + b.cost + 1⟩
    else if x.uniform && a.back.isEmpty && b.back.isEmpty then some ⟨[],some (.choice x l r),a.cost + b.cost + 1⟩
    else none
  | _,_ => some ⟨a.back ++ b.back,a.out.or b.out,a.cost + b.cost + 1⟩

theorem merge_sound {u again goal x a b c} (hm : merge x a b = some c)
    (hf : Report.fits u again goal c) :
    (x.val u ≠ 0 → a.fits u again goal) ∧ (x.val u = 0 → b.fits u again goal) := by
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
  return ⟨[],some (.sync pc (← r.out)),r.cost⟩

theorem sync_sound {u again goal pc a b} (hp : pushSync pc a = some b)
    (hf : Report.fits u again goal b) :
    ∃ tail, goal = pc :: tail ∧ a.fits u again tail := by
  simp [pushSync,guard,Option.bind_eq_some_iff] at hp
  obtain ⟨ha,s,hs,rfl⟩ := hp
  exact ⟨s.eval u,hf.2 _ rfl,by simp [Report.fits,ha,hs]⟩

/-- Each proof-search step owns one ghost snapshot. A loop rebinds its
    snapshot on every iteration, leaving all enclosing snapshots intact. -/
structure Loop where
  pc : Nat
  id : Nat
  counter : PtxReg
  vector : Bool
  keep : List PtxReg
  saved : Symbols

def writes : PtxInsn → List PtxReg
  | .param _ d _ | .alu _ _ d _ | .cvt _ _ _ d _ | .setp _ _ d _ _ | .warp _ d _ | .atom _ d _ _ => [d]
  | .unpack x y _ => [x,y]
  | .mem false _ _ _ ds => ds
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
    step block without making the step block a loop header. -/
private def loopWrites (m : PtxModule) (header : Nat) : Option (List PtxReg) := do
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
  for pc in [:m.code.size] do
    if forward[pc]! && backward[pc]! then dirty := writes m.code[pc]! ++ dirty
  return dirty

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
  let dirty ← loopWrites m pc
  let keep := (m.regs.flatMap Prod.snd).filter fun r =>
    !dirty.contains r && (s r).known
  return ⟨pc,id,i,vector,keep,s⟩

def Loop.index (l : Loop) : Term :=
  .low (if l.vector then .idx l.id l.counter else .sym l.id l.counter)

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
    (!l.vector || s l.counter == .low (.bin .shl tidTerm (.num 2)))

theorem entry_sound {l : Loop} {m p u s r} (v : Valid m p u) (hm : Models u s r)
    (ok : l.entryOK s) : l.preserves u r ∧ l.inv (r l.counter) := by
  simp only [Loop.entryOK,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
  obtain ⟨⟨⟨hk,hc⟩,hw⟩,hv⟩ := ok
  rw [hm _ hc]
  refine ⟨kept_sound hm hk,word_sound u hw,fun h => ?_⟩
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
  l.kept s && (s l.counter).known && word (s l.counter) &&
    match narrow (s l.counter) with
    | .low (.bin .add32 i step) => i == l.index &&
      if l.vector then
        match step with
        | .num n => 0 < n && n % 4 == 0 &&
          p.buffers.any fun b => b.maxCount + n < 2^32 && path.contains (loopGuard i b.name)
        | _ => false
      else strideOK p path i step
    | _ => false

theorem back_sound {l : Loop} {m p u path s r} (v : Valid m p u) (hm : Models u s r)
    (h : Holds u path) (ok : l.backOK p path s) :
    l.preserves u r ∧ l.index.val u < r l.counter ∧ l.inv (r l.counter) := by
  simp only [Loop.backOK,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨hk,hc⟩,hw⟩,ok⟩ := ok
  refine ⟨kept_sound hm hk,?_⟩
  rw [hm _ hc,← Nat.mod_eq_of_lt (word_sound u hw),← narrow_val]
  split at ok <;> try contradiction
  rename_i i step he
  rw [he]
  obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp ok
  have eq' := beq_iff_eq.mp eq
  subst i
  split at ok
  · rename_i vec
    split at ok <;> try contradiction
    simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true,
      decide_eq_true_eq,List.contains_iff_mem] at ok
    obtain ⟨⟨pos,align⟩,b,hb,hmax,hg⟩ := ok
    obtain ⟨_,_,_,_,_,_,hl⟩ := buffer_facts v hb
    have hh := h _ hg
    simp [loopGuard,Loop.index,vec,Term.val,Term.eval,Bin.eval] at hh
    have mask := @Nat.and_le_left ((u.launch.buf b.name).count % 4294967296) 4294967292
    simp [Loop.inv,IndexOK,Loop.index,vec,Term.val,Term.eval,Bin.eval]
    omega
  · rename_i vec
    have hs := stride_sound v h ok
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

/-- Retain operations used in offset, masking, alignment or stride proofs.
    Other lane-dependent ALU results only need a stable identity. -/
def Term.compact : Term → Bool
  | .tri .. | .bin .sub32 .. | .bin .div32 .. | .bin .rem32 ..
  | .bin .min32 .. | .bin .max32 .. | .bin .bor .. | .bin .xor32 .. => true
  | _ => false

def record (n : Nat) (s : Symbols) (d : PtxReg) (x : Term) : Term :=
  let t := substTerm s x
  -- Uniform expressions are evaluated in the common CTA input at schedule choices.
  if (t.spend 256).isSome && t.known && (t.uniform || !t.compact) then
    t
  else .sym n d

def fresh (n : Nat) (s : Symbols) (ds : List PtxReg) : Symbols :=
  overwrite s ds (.sym n)

abbrev Checker := Nat → Symbols → Path → List Loop → Option Report

def inspect (m : PtxModule) (p : PtxPolicy) (n budget : Nat) (go : Nat → Checker)
    (pc : Nat) (s : Symbols) (path : Path) (lp : List Loop) : Act → Option Report
  | .fault => none
  | .ret => some ⟨[],some .done,0⟩
  | .assign d x => go budget (pc+1) (put s d (record n s d x)) path lp
  | .forget ds => go budget (pc+1) (fresh n s ds) path lp
  | .jump dest => go budget dest s path lp
  | .branch d yes no => do
    guard (s d).known
    let a ← go (budget-1) yes s (assumeTrue (s d) path) lp
    let b ← go (budget-1-a.cost) no s path lp
    merge (s d) a b
  | .sync ds => do
    pushSync pc (← go budget (pc+1) (fresh n s ds) path lp)
  | .mem w sp t a ds =>
    if memoryOK m p path sp t w (s a) then
      go budget (pc+1) (fresh n s ds) path lp
    else none
  | .atomic _ d a _ _ =>
    if memoryOK m p path .global .u32 true (s a) then
      go budget (pc+1) (fresh n s [d]) path lp
    else none
  | .divide t d x y rem =>
    if divOK path t (substTerm s y) then
      let next := if t == .u32 then put s d (record n s d (.bin (if rem then .rem32 else .div32) x y))
        else fresh n s [d]
      go budget (pc+1) next path lp
    else none

def closeLoop (id : Nat) (r : Report) : Report :=
  { r with back := r.back.filter (· != id) }

def check (m : PtxModule) (p : PtxPolicy) : Nat → Nat → Checker
  | 0, _ => fun _ _ _ _ => none
  | n+1, budget => fun pc s path lp =>
    let go := check m p n
    if budget == 0 then none else
    if let some l := lp.find? (·.pc == pc) then
      if l.backOK p path s then some ⟨[l.id],none,0⟩ else none
    else if let some l := suggest m pc n s then
      match fetch m pc with
      | .jump dest =>
        if l.pc == pc && l.id == n && l.entryOK s then
          (go budget dest l.header path (l :: lp)).map (closeLoop n)
        else none
      | _ => none
    else inspect m p n budget go pc s path lp (fetch m pc)

def Good (m : PtxModule) (u : Input) (data : Oracle) (k pc : Nat) (r : Regs) (goal : List Nat) :=
  ∃ es, Executes m u.real data k pc r es ∧
    (∀ e ∈ es, Safe m u.launch e) ∧ syncs es = goal

theorem Good.next {m u data k pc r e dest t rest goal}
    (exec : advance u.real pc r (data k) (fetch m pc) = some (e,dest,t))
    (safe : Safe m u.launch e) (tail : Good m u data (k+1) dest t rest)
    (eq : (e.syncPC.toList ++ rest) = goal) : Good m u data k pc r goal := by
  obtain ⟨es,run,h,hs⟩ := tail
  refine ⟨_,.next exec run,by simp [safe]; exact h,?_⟩
  rw [← eq,← hs]
  cases e <;> rfl

def Resume (m : PtxModule) (u : Input) (data : Oracle) (lp : List Loop)
    (again : Nat → List Nat) (n : Nat) :=
  ∀ l ∈ lp, n ≤ l.id ∧ ∀ k r, l.index.val u < r l.counter → l.inv (r l.counter) →
    l.preserves u r → Good m u data k l.pc r (again l.id)

/-- Universally quantify all unused snapshots. Consequently a new load
    cannot accidentally inherit a bound on a previous register value. -/
def State (m : PtxModule) (u : Input) (data : Oracle) (lp : List Loop)
    (again : Nat → List Nat) (n : Nat) (s : Symbols) (path : Path) (r : Regs) :=
  ∀ g : Oracle, (∀ j, n ≤ j → g j = u.ghosts j) →
    let w := {u with ghosts := g}
    Models w s r ∧ Holds w path ∧ Resume m w data lp again n

def bindGhost (u : Input) (n : Nat) (r : Regs) : Input :=
  { u with ghosts := fun j => if j = n then r else u.ghosts j }

theorem State.next {m u data lp again n s path r t r'}
    (st : State m u data lp again (n+1) s path r)
    (transfer : ∀ w : Input, w.real = u.real → w.ghosts n = r' → Models w s r → Models w t r') :
    State m (bindGhost u n r') data lp again n t path r' := by
  intro g hg
  obtain ⟨hm,hp,hr⟩ := st g (fun j hj => by rw [hg j (by omega)]; simp [bindGhost,show j ≠ n by omega])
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

theorem schedule_real (s : Schedule) (u : Input) : s.eval u = s.eval u.real := by
  induction s <;> simp_all [Schedule.eval,common,Input.real] <;> split <;> simp_all

theorem Report.rebind {u again goal a} (fit : Report.fits u again goal a)
    (n r) : a.fits (bindGhost u n r) again goal :=
  ⟨fit.1,fun s hs => (fit.2 s hs).trans ((schedule_real s u).trans
    (schedule_real s (bindGhost u n r)).symm)⟩

def Sound (m : PtxModule) (p : PtxPolicy) (n : Nat) (go : Checker) :=
  ∀ {pc s path lp report}, go pc s path lp = some report →
  ∀ {u data k r again goal}, Valid m p u → State m u data lp again n s path r →
    report.fits u again goal → Good m u data k pc r goal

theorem Valid.rebind {m p u} (v : Valid m p u) (n r) : Valid m p (bindGhost u n r) :=
  ⟨v.launch,v.cta,v.tid,v.threads,v.shared⟩

theorem Sound.next {m p n go} (ih : Sound m p n go) {pc s path lp report}
    (ok : go pc s path lp = some report)
    {u data k r again goal} (v : Valid m p u)
    (st : State m (bindGhost u n r) data lp again n s path r)
    (fit : report.fits u again goal) : Good m u data k pc r goal :=
  ih ok (u := bindGhost u n r) (v.rebind _ _) st (Report.rebind fit _ _)

theorem inspect_sound {m p n budget go} (ih : ∀ b, Sound m p n (go b)) {pc s path lp report}
    (ok : inspect m p n budget go pc s path lp (fetch m pc) = some report)
    {u data k r again goal} (v : Valid m p u) (st : State m u data lp again (n+1) s path r)
    (fit : report.fits u again goal) : Good m u data k pc r goal := by
  obtain ⟨hr,h,_⟩ := st u.ghosts (by simp)
  cases hf : fetch m pc <;> rw [hf,inspect] at ok
  case fault => contradiction
  case ret =>
    cases Option.some.inj ok
    exact ⟨[],.ret hf,by simp,(fit.2 _ rfl).symm⟩
  case assign d x =>
    refine Good.next (rest := goal) (by rw [hf,advance]) (by trivial)
      (Sound.next (ih _) ok v (st.next ?_) fit) rfl
    intro w he hg hm
    rw [← he] at hg ⊢
    exact model_record hg hm
  case forget ds =>
    exact Good.next (rest := goal) (by rw [hf,advance]) (by trivial)
      (Sound.next (ih _) ok v (st.next fun _ _ hg hm => model_fresh hg hm) fit) rfl
  case jump dest =>
    exact Good.next (rest := goal) (by rw [hf,advance]) (by trivial)
      (Sound.next (ih _) ok v (st.next fun _ _ _ hm => hm) fit) rfl
  case mem w sp t a ds =>
    split at ok <;> try contradiction
    rename_i hm
    exact Good.next (rest := goal) (by rw [hf,advance]) (memory_sound v h hr hm)
      (Sound.next (ih _) ok v (st.next fun _ _ hg he => model_fresh hg he) fit) rfl
  case atomic op d a x y =>
    split at ok <;> try contradiction
    rename_i hm
    exact Good.next (rest := goal) (by rw [hf,advance]) (atomic_sound v h hr hm)
      (Sound.next (ih _) ok v (st.next fun _ _ hg he => model_fresh hg he) fit) rfl
  case divide t d x y rem =>
    split at ok <;> try contradiction
    rename_i hd
    refine Good.next (rest := goal) (by rw [hf,advance]; rfl) (div_sound hr h hd)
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
    exact Good.next (e := .sync pc) (rest := tail) (by rw [hf,advance]) (by trivial)
      (Sound.next (ih _) ha v (st.next fun _ _ hg hm => model_fresh hg hm) ft) eq.symm
  case branch d yes no =>
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨known,a,ha,b,hb,hm⟩ := ok
    obtain ⟨fa,fb⟩ := merge_sound hm fit
    have st' := st.next (t := s) (r' := r) fun _ _ _ hm => hm
    refine Good.next (rest := goal) (by rw [hf,advance]) (by trivial) ?_ rfl
    split
    · rename_i ht
      refine Sound.next (ih _) ha v ?_ (fa ((hr _ known) ▸ ht))
      intro g hg
      obtain ⟨hg',hp,hres⟩ := st' g hg
      exact ⟨hg',assumeTrue_sound hp ((hg' _ known) ▸ ht),hres⟩
    · rename_i ht
      exact Sound.next (ih _) hb v st' (fb (by rw [← hr _ known]; simpa using ht))

theorem index_eval {l : Loop} {w : Input} {r : Regs}
    (hg : w.ghosts l.id = r) (hi : l.inv (r l.counter)) :
    l.index.val w = r l.counter := by
  unfold Loop.index
  split
  · rename_i hv
    have := hi.2 hv
    unfold IndexOK at this
    simp [Term.val,Term.eval,hg]
    omega
  · exact (congrArg (fun f : Regs => f l.counter % 2^32) hg).trans (Nat.mod_eq_of_lt hi.1)

/-- Returning to an inner header decreases its own rank. A return to an
    outer header must instead discharge the outer continuation unchanged. -/
theorem loop_sound {m p go} {l : Loop} (ih : Sound m p l.id go) {dest report path lp}
    (hf : fetch m l.pc = .jump dest) (ok : go dest l.header path (l :: lp) = some report)
    {u data k r again goal s} (v : Valid m p u)
    (st : State m u data lp again (l.id+1) s path r) (entry : l.entryOK s)
    (fit : (closeLoop l.id report).fits u again goal) :
    Good m u data k l.pc r goal := by
  let next := fun id => if id = l.id then goal else again id
  have fits : report.fits u next goal := by
    refine ⟨fun id hid => ?_,fit.2⟩
    unfold next
    split
    · rfl
    · exact fit.1 id (by simp [closeLoop, *])
  suffices run : ∀ regs : Regs, l.inv (regs l.counter) →
      (∀ d ∈ l.keep, regs d = r d) → ∀ k, Good m u data k l.pc regs goal by
    exact run r (entry_sound v (st u.ghosts (by simp)).1 entry).2 (by simp) k
  intro regs
  induction regs using (measure (fun regs : Regs => 2^32 - regs l.counter)).wf.induction with
  | h regs recur =>
    intro hi kept k
    refine Good.next (rest := goal) (by rw [hf,advance]) (by trivial)
      (Sound.next ih ok v ?_ fits) rfl
    intro g hg
    have snap : g l.id = regs := by simpa [bindGhost] using hg l.id (by omega)
    obtain ⟨hm,hp,resume⟩ := st g (fun j hj => by
      rw [hg j (by omega)]; simp [bindGhost,show j ≠ l.id by omega])
    let w := {u with ghosts := g}
    have vi : Valid m p w := ⟨v.launch,v.cta,v.tid,v.threads,v.shared⟩
    have preserved := (entry_sound vi hm entry).1
    have idx := index_eval (w := w) snap hi
    refine ⟨?_,hp,?_⟩
    · intro d
      unfold Loop.header
      split
      · subst d; exact fun _ => idx.symm
      · split
        · rename_i hd
          have hd' := List.contains_iff_mem.mp hd
          exact fun _ => (kept d hd').trans (preserved d hd')
        · exact fun _ => (congrFun snap d).symm
    · intro other mem
      rcases List.mem_cons.mp mem with rfl | mem
      · refine ⟨Nat.le_refl _,?_⟩
        intro k' regs' lt hi' hk
        simp only [next,↓reduceIte]
        apply recur regs' _ hi' (fun d hd => (hk d hd).trans (preserved d hd).symm) k'
        change 2^32 - regs' _ < 2^32 - regs _
        change other.index.val w < regs' other.counter at lt
        rw [idx] at lt
        have := hi'.1
        omega
      · obtain ⟨hge,hr⟩ := resume other mem
        refine ⟨by omega,?_⟩
        simp only [next,show other.id ≠ l.id by omega,↓reduceIte]
        exact hr

theorem check_sound (m p n budget) : Sound m p n (check m p n budget) := by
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
      obtain ⟨hm,h,resume⟩ := st u.ghosts (by simp)
      obtain ⟨keep,lt,hi⟩ := back_sound v hm h hk
      have he : l.pc = pc := by simpa using List.find?_some eq
      rw [fit.1 l.id (by simp),← he]
      exact (resume l (List.mem_of_find?_eq_some eq)).2 k r lt hi keep
    · split at ok
      · rename_i l hs
        split at ok <;> try contradiction
        rename_i dest hf
        split at ok <;> try contradiction
        rename_i entry
        simp only [Bool.and_eq_true,beq_iff_eq] at entry
        obtain ⟨⟨rfl,rfl⟩,entry⟩ := entry
        obtain ⟨rep,hrep,rfl⟩ := Option.map_eq_some_iff.mp ok
        exact loop_sound (ih _) hf hrep v st entry fit
      · exact inspect_sound ih ok v st fit

/-- Total branch visits, debited across both successors. Deeply nested
    guards cost linearly and sequential diamonds cannot exhaust the host. -/
def branchBudget := 4096

def analyze (m : PtxModule) (p : PtxPolicy) : Option Schedule := do
  guard (structureOK m p)
  let report ← check m p (m.code.size + 1) branchBudget 0 (fun _ => .top) [] []
  guard report.back.isEmpty
  report.out
def certify (m : PtxModule) (p : PtxPolicy) := (analyze m p).isSome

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
  | rendezvous pc tails all =>
    constructor
    · intro j ev he
      apply safe j
      rw [all j]
      exact List.mem_cons_of_mem _ he
    · intro j k
      have hjk := uniform j k
      simpa [all, syncs, Event.syncPC] using hjk

/-- If anyone is still active there is an enabled local step or a unanimous
    rendezvous. An early return opposite a pending barrier is impossible. -/
theorem progress {n} {m : PtxModule} {a : Launch} {s : PtxMachine n}
    (h : Invariant m a s) :
    (∀ i, s.active i = false) ∨ ∃ t, Step s t := by
  classical
  by_cases localReady : ∃ i e tail, s.remaining i = e :: tail ∧ e.syncPC = none
  · obtain ⟨i,e,tail,hd,he⟩ := localReady
    exact .inr ⟨_,.localStep i e tail (fun _index => 0) hd he⟩
  have ready : ∀ i, s.remaining i = [] ∨ ∃ pc tail, s.remaining i = .sync pc :: tail := by
    intro i
    cases hd : s.remaining i with
    | nil => exact .inl rfl
    | cons e tail =>
      cases e with
      | sync pc => exact .inr ⟨pc,tail,rfl⟩
      | access | atomic | divide | localOp => exact False.elim (localReady ⟨i,_,tail,hd,rfl⟩)
  by_cases done : ∀ i, s.remaining i = []
  · exact .inl (by simp [PtxMachine.active, done])
  right
  obtain ⟨i,hi⟩ := Classical.not_forall.mp done
  obtain ⟨pc,tail,hd⟩ := (ready i).resolve_left hi
  refine ⟨_,.rendezvous pc (fun j => (s.remaining j).drop 1) ?_⟩
  intro j
  have eq := h.2 i j
  rcases ready j with hj | ⟨pc',tail',hj⟩
  · simp [hd,hj,syncs,Event.syncPC] at eq
  · simp [hd,hj,syncs,Event.syncPC] at eq
    simp [hj,eq.1]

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
    | rendezvous pc tails all =>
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

def laneInput (a : Launch) (cta : Nat) (i : Fin n) : Input := ⟨a,cta,i.val,fun _ _ => 0⟩

theorem lane_sound {m p plan} (ok : analyze m p = some plan) {u} (v : Valid m p u)
    (data : Oracle) (r : Regs) : Good m u data 0 0 r (plan.eval u) := by
  simp [analyze,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,rep,hgo,hb,hout⟩ := ok
  exact check_sound m p _ _ hgo v (again := fun _ => [])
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
  obtain ⟨plan,ha⟩ := Option.isSome_iff_exists.mp ok
  have hs := ha
  simp [analyze,guard,Option.bind_eq_some_iff] at hs
  replace hs := hs.1
  simp only [structureOK,Bool.and_eq_true,decide_eq_true_eq] at hs
  have hn : 0 < m.threads ∧ m.threads ≤ 1024 := by grind
  have lanes (i : Fin m.threads) := lane_sound ha (u := laneInput a cta i)
    ⟨launch,hc,i.isLt,hn.2,shared⟩ (data i) (regs i)
  refine ⟨by simp only [launchOK,Bool.and_eq_true] at launch; exact launch.1.1.2,
    fun i => ?_,?_⟩
  · obtain ⟨es,run,_⟩ := lanes i
    exact ⟨es,run⟩
  intro traces runs t reach
  have facts (i : Fin m.threads) :
      (∀ e ∈ traces i, Safe m a e) ∧ syncs (traces i) = plan.eval ⟨a,cta,0,fun _ _ => 0⟩ := by
    obtain ⟨es,run,safe,eq⟩ := lanes i
    rw [executes_unique (runs i) run]
    refine ⟨safe,eq.trans ?_⟩
    clear ha hs lanes eq
    induction plan <;> simp_all only [Schedule.eval,laneInput,common] <;> rfl
  have inv := reachable_safe (m := m) (a := a)
    ⟨fun i => (facts i).1, fun i j => (facts i).2.trans (facts j).2.symm⟩ reach
  exact ⟨inv,progress inv,fun _ st => work_decreases hn.1 st⟩

end MallowCert.Ptx
