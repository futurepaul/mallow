import Std.Data.TreeMap
import MallowCert.PtxMachine
import MallowCert.Core.RaceFree

/-! Launch policy, instruction well-formedness, symbolic registers, path facts and store sites. -/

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

private def argOK (m : PtxModule) (ty : PtxReg → Option PtxType) : Arg → Bool
  | .symbol s => (m.shared.lookup s).isSome
  | .reg r => (ty r).isSome
  | .imm n => n < 2^64
  | .floatBits .. | .special .. => true

private def predOK (ty : PtxReg → Option PtxType) : Option PtxPred → Bool
  | none => true
  | some (.positive r) | some (.negative r) => ty r == some .pred

/-- A memory operand must hold the whole access. Narrow loads may extend into
    a wider register, but neither predicates nor f16 are memory types. -/
def fitsRegister (t rt : PtxType) : Bool :=
  t != .pred && t != .f16 && rt != .pred && rt.bytes ≥ (if t.bytes == 16 then 4 else t.bytes)

private def wordOK (ty : PtxReg → Option PtxType) : Arg → Bool
  | .reg r => (ty r).any [.u32,.b32].contains
  | .imm n => n < 2^32
  | _ => false

/-- Resolve declarations including dead blocks.
    In particular a memory address must be a declared 64-bit register. -/
private def operands (m : PtxModule) (ty : PtxReg → Option PtxType) : PtxInsn → Bool
  | .label .. | .barrier | .ret => true
  | .bra p target => predOK ty p && m.code.contains (.label target)
  | .trap p => predOK ty p
  | .mem w sp t addr rs =>
    ty addr == some .u64 && (!w || sp != .global_cs) &&
    rs.length == (if t.bytes == 16 then 4 else 1) && rs.all fun r =>
      (ty r).any (fitsRegister t)
  | .atom op d addr args =>
    ty addr == some .u64 && wordOK ty (.reg d) &&
    args.length == op.arity && args.all (wordOK ty)
  | .mma op d a b c =>
    d.length == 4 && a.length == op.words.1 && b.length == op.words.2 && c.length == 4 &&
    (d ++ a ++ b ++ c).all fun r => wordOK ty (.reg r)
  | .ldmatrix ds addr =>
    ty addr == some .u64 && ds.length == 4 && ds.all fun r => wordOK ty (.reg r)
  | .param t d name => m.params.contains (t,name) && ty d == some t
  | .setp _cmp _ty d x y => ty d == some .pred && argOK m ty x && argOK m ty y
  | .alu op t d args =>
    (ty d).any (fun dt => dt.bytes == (if op == .mul_wide then 2*t.bytes else t.bytes)) &&
    args.length == op.arity && args.all (argOK m ty)
  | .cvt _round t _src d x => (ty d).any (·.bytes == t.bytes) && argOK m ty x
  | .warp op d args => (ty d).isSome && args.length == op.arity && args.all (argOK m ty)
  | .unpack lo hi x => ty lo == some .b16 && ty hi == some .b16 && argOK m ty x

def wellFormed (m : PtxModule) := operands m m.regType

-- Register declarations are often one per line. Build the index once
-- per module instead of scanning every declaration for every operand.
instance : Hashable PtxReg where
  hash
    | .r i => hash i
    | .ptr i => hash (i,1)
    | .len i => hash (i,2)
    | .v i j => hash (i,j,3)
    | .tmp t => hash t.text

private abbrev RegMap := Std.HashMap PtxReg PtxType

private def addRegs (t : PtxType) (rs : List PtxReg) (db : RegMap) :=
  rs.foldl (fun table r => table.insert r t) db

private theorem addRegs_get (r t rs db) :
    (addRegs t rs db)[r]? = if rs.contains r then some t else db[r]? := by
  unfold addRegs
  induction rs generalizing db with
  | nil => simp
  | cons d rest ih =>
    rw [List.foldl_cons,ih,Std.HashMap.getElem?_insert]
    simp; grind

private def regMap (groups : List (PtxType × List PtxReg)) : RegMap :=
  groups.foldr (fun group => addRegs group.1 group.2) {}

private theorem regMap_get (m : PtxModule) :
    (fun r => (regMap m.regs)[r]?) = m.regType := by
  funext r
  unfold regMap PtxModule.regType
  induction m.regs with
  | nil => simp
  | cons g rest ih =>
    rw [List.foldr_cons,addRegs_get,ih,List.find?_cons]
    cases g.2.contains r <;> rfl

private def checkOperands (m : PtxModule) : Bool :=
  let db := regMap m.regs
  m.code.all (operands m (fun r => db[r]?))

theorem checkOperands_eq (m : PtxModule) : checkOperands m = m.code.all (wellFormed m) := by
  simp only [checkOperands,regMap_get,wellFormed]

private def distinctNames (seen : Std.HashSet String) : List String → Bool
  | [] => true
  | x :: xs => !seen.contains x && distinctNames (seen.insert x) xs

private theorem distinctNames_iff (xs seen) :
    distinctNames seen xs ↔ xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [distinctNames]
  | cons x xs ih =>
    simp only [distinctNames,Bool.and_eq_true,Bool.not_eq_true',ih,
      List.nodup_cons,List.mem_cons,Std.HashSet.mem_insert,beq_iff_eq]
    grind

theorem distinct_registers (xs : List String) : distinctNames {} xs ↔ xs.Nodup := by
  simp [distinctNames_iff]

def scalarOK (ty : PtxType) (name : String) : Bool :=
  match ty with
  | .f32 | .u32 | .s32 => true
  | .u64 => !(name.endsWith "_ptr" || name.endsWith "_len")
  | _ => false

def codeLimit : Nat := 32768

/-- Keep rejection reasons and the structural acceptance test in lockstep. -/
def structureIssue (m : PtxModule) (p : PtxPolicy) : Option String :=
  if ¬ (0 < m.threads ∧ m.threads ≤ 1024) then
    some s!"invalid workgroup thread count {m.threads} (expected 1..1024)"
  else if m.code.size > codeLimit then some s!"code size {m.code.size} exceeds PTX limit {codeLimit}"
  else if m.name != p.entry then some s!"entry name mismatch (found '{m.name}')"
  else if m.threads != p.threads then
    some s!"workgroup thread count mismatch (expected {p.threads}, found {m.threads})"
  else if !p.scalars.all (fun (t,name) => scalarOK t name) then some "invalid scalar parameter"
  else if !p.buffers.all (0 < ·.stride) then some "invalid buffer stride"
  else if m.params != (p.buffers.flatMap fun b =>
    [(.u64,"param_" ++ b.name ++ "_ptr"),(.u64,"param_" ++ b.name ++ "_len")]) ++
      p.scalars then some "ABI parameter mismatch"
  else if ¬ (m.params.map Prod.snd).Nodup then some "duplicate parameter name"
  else if ¬ (m.shared.map Prod.fst).Nodup then some "duplicate shared-memory declaration"
  else if !distinctNames {} (m.regs.flatMap fun pair => pair.2.map PtxReg.text) then
    some "duplicate register declaration"
  else if ¬ (m.code.toList.filterMap fun insn =>
    if let .label name := insn then some name else none).Nodup then some "duplicate label"
  else if !checkOperands m then Id.run do
    for ins in m.code, pc in [:m.code.size] do
      if !wellFormed m ins then return some s!"PC {pc} ({ins.render.trimAscii}): invalid operands"
    return some "invalid operands"
  else if decodePtx (renderPtx m) != some m then some "noncanonical PTX rendering"
  else none

def structureOK (m : PtxModule) (p : PtxPolicy) : Bool :=
  (structureIssue m p).isNone

-- A structural key keeps lookup reducible in the kernel (unlike hashing).
private def PtxReg.key : PtxReg → List Nat
  | .r i => [0,i]
  | .ptr i => [1,i]
  | .len i => [2,i]
  | .v i j => [3,i,j]
  | .tmp t => [4,t.ctorIdx]

private theorem sameKey (i d : PtxReg) : i.key = d.key ↔ i = d := by
  have scratch (x y : Scratch) : x.ctorIdx = y.ctorIdx ↔ x = y := by
    cases x <;> cases y <;> decide
  cases i <;> cases d <;> simp [PtxReg.key,scratch]

/-- Index register writes since the last loop header. A chain of functional
    updates otherwise makes rechecking every saved register quadratic. -/
structure Symbols where
  base : PtxReg → Term
  updates : Std.TreeMap (List Nat) Term := {}

def Symbols.read (s : Symbols) (r : PtxReg) : Term :=
  match s.updates[r.key]? with
  | some t => t
  | none => s.base r

instance : CoeFun Symbols (fun _ => PtxReg → Term) := ⟨Symbols.read⟩

def Symbols.put (s : Symbols) (d : PtxReg) (t : Term) : Symbols :=
  {s with updates := s.updates.insert d.key t}

@[simp] theorem Symbols.read_put (s : Symbols) (d : PtxReg) (t : Term) (i : PtxReg) :
    (s.put d t) i = if i = d then t else s i := by
  simp [Symbols.put,Symbols.read,Std.TreeMap.getElem?_insert,sameKey]
  grind

def Symbols.overwrite (s : Symbols) (ds : List PtxReg) (data : PtxReg → Term) : Symbols :=
  ds.foldl (fun m d => m.put d (data d)) s

@[simp] theorem Symbols.read_overwrite (s : Symbols) (ds : List PtxReg) (data : PtxReg → Term) (i : PtxReg) :
    (s.overwrite ds data) i = if ds.contains i then data i else s i := by
  induction ds generalizing s with
  | nil => simp [Symbols.overwrite]
  | cons d ds ih =>
    rw [show s.overwrite (d :: ds) data = (s.put d (data d)).overwrite ds data from rfl, ih]
    simp only [Symbols.read_put,List.contains_cons,Bool.or_eq_true,beq_iff_eq]
    grind

@[simp] theorem Symbols.read_base (f : PtxReg → Term) (i : PtxReg) :
    ({base := f} : Symbols) i = f i := by simp [Symbols.read]

def Term.val (u : Input) (x : Term) := x.eval u (fun _ => 0)

def Term.known : Term → Bool
  | .reg .. | .top => false
  | .tri _ x y z => x.known && y.known && z.known
  | .low x | .ro _ x => x.known
  | .bin _ x y => x.known && y.known
  | _ => true

/-- A uniform term can depend on the CTA and on synchronized loop
    counters. Only a coherent immutable load inherits address uniformity. -/
def Term.uniform : Term → Bool
  | .idx .. | .sym .. | .load .. | .tid | .reg .. | .top => false
  | .low x | .ro _ x => x.uniform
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
  | .ro name a => .ro name (substTerm s a)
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
  | ro name a ih =>
    rw [Term.eval,ih k]
    rfl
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
    Models u (s.put d (substTerm s x)) (put r d (x.eval u.real r)) := by
  intro i
  simp only [Symbols.read_put,put]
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

theorem test_true {P : Prop} [Decidable P] (h : (if P then 1 else 0 : Nat) ≠ 0) : P := by
  split at h <;> simp_all

def word : Term → Bool
  | .num n => n < 2^32
  | .low .. | .bin .add32 .. | .bin .mul32 .. => true
  | _ => false

theorem word_sound {x : Term} (u : Input) (h : word x) : x.val u < 2^32 := by
  unfold word at h
  split at h <;> simp [Term.val,Term.eval,Bin.eval] at * <;> omega

open Core (AccessKind AccessSpace)

/-- A checked instruction occurrence, including its path and access mode.
    Shared epoch labels can conservatively merge repeated loop iterations. -/
structure Site where
  pc : Nat
  space : AccessSpace
  kind : AccessKind
  offset : Term
  width : Nat
  path : Path
  deriving DecidableEq, Repr

def Site.name (s : Site) := s.space.name

def Site.hits (s : Site) (u : Input) (sp : AccessSpace) (kind : AccessKind)
    (off width : Nat) : Prop :=
  s.space = sp ∧ s.kind = kind ∧ s.width = width ∧
    ∃ (g : Oracle) (ρ : Nat → Nat), let v := {u with ghosts := g, rounds := ρ}
      Holds v s.path ∧ off = s.offset.val v

end MallowCert.Ptx
