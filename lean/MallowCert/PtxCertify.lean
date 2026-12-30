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
    this buffer must cover. maxCount is an inclusive policy limit. -/
structure BufferSpec where
  name : String
  writable : Bool
  atLeast : String
  maxCount : Nat
  deriving Repr

structure PtxPolicy where
  entry : String
  threads : Nat
  buffers : List BufferSpec
  floats : List String := []
  deriving Repr

def conforms (a : Launch) (b : BufferSpec) : Bool :=
  let x := a.buf b.name
  a.buffers.contains x && x.name == b.name && x.stride == 4 &&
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

/-- Resolve declarations including dead blocks.
    In particular a memory address must be a declared 64-bit register. -/
def wellFormed (m : PtxModule) : PtxInsn → Bool
  | .label .. | .barrier | .ret => true
  | .bra p target => m.hasPred p && m.code.contains (.label target)
  | .trap p => m.hasPred p
  | .mem w sp t addr rs =>
    m.regType addr == some .u64 && (!w || sp != .global_cs) &&
    rs.length == (if t.bytes == 16 then 4 else 1) && rs.all fun r =>
      (m.regType r).any fun rt => rt.bytes ≥ min 4 t.bytes || (rt == .b16 && t.bytes == 2)
  | .param t d name => m.params.contains (t,name) && m.regType d == some t
  | .setp _cmp _ty d x y => m.regType d == some .pred && m.hasArg x && m.hasArg y
  | .alu op t d args =>
    (m.regType d).any (fun dt => dt.bytes == (if op == .mul_wide then 2*t.bytes else t.bytes)) &&
    args.length == op.arity && args.all m.hasArg
  | .cvt _round t _src d x => (m.regType d).any (·.bytes == t.bytes) && m.hasArg x
  | .warp op d args => (m.regType d).isSome && args.length == op.arity && args.all m.hasArg
  | .unpack lo hi x => m.regType lo == some .b16 && m.regType hi == some .b16 && m.hasArg x

def structureOK (m : PtxModule) (p : PtxPolicy) : Bool :=
  m.code.size ≤ 1024 && m.name == p.entry && m.threads == p.threads && 0 < m.threads && m.threads ≤ 1024 &&
  m.params == (p.buffers.flatMap fun b =>
    [(.u64,"param_" ++ b.name ++ "_ptr"),(.u64,"param_" ++ b.name ++ "_len")]) ++
      p.floats.map (fun s => (.f32,s)) &&
  (m.params.map Prod.snd).Nodup && (m.shared.map Prod.fst).Nodup &&
  (m.regs.flatMap fun pair => pair.2.map PtxReg.text).Nodup &&
  (m.code.toList.filterMap fun insn =>
    if let .label name := insn then some name else none).Nodup &&
  m.code.all (wellFormed m) && decodePtx (renderPtx m) == some m

abbrev Symbols := PtxReg → Term

def Term.val (u : Input) (x : Term) := x.eval u (fun _ => 0)

def Term.known : Term → Bool
  | .reg .. | .top => false
  | .low x => x.known
  | .bin _ x y => x.known && y.known
  | _ => true

def Term.stable : Term → Bool
  | .idx => false
  | .low x => x.stable
  | .bin _ x y => x.stable && y.stable
  | _ => true

def Term.uniform : Term → Bool
  | .idx | .tid | .reg .. | .top => false
  | .low x => x.uniform
  | .bin _ x y => x.uniform && y.uniform
  | _ => true

theorem stable_val {x : Term} (h : x.stable) (u : Input) (i : Nat) :
    x.val {u with idx := i} = x.val u := by
  unfold Term.val
  induction x <;> simp_all [Term.stable,Term.eval]

def common (u : Input) : Input := {u with tid := 0, idx := 0}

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
  | .idx => .num 0
  | .low x => narrow (substTerm s x)
  | .bin op x y => .bin op (substTerm s x) (substTerm s y)
  | x => x

def Models (u : Input) (s : Symbols) (r : Regs) :=
  ∀ d, (s d).known → r d = (s d).val u

theorem subst_sound {u : Input} {s : Symbols} {r : Regs} (h : Models u s r)
    (x : Term) (k : (substTerm s x).known) :
    x.eval {u with idx := 0} r = (substTerm s x).val u := by
  induction x with
  | reg d => exact h d k
  | low x ih =>
    rw [substTerm,narrow_val,Term.eval,ih (by simpa [substTerm,narrow_known] using k)]
  | bin op x y ih jh =>
    simp only [substTerm,Term.known,Bool.and_eq_true] at k
    rw [Term.eval,ih k.1,jh k.2]
    rfl
  | _ => rfl

theorem model_put {u : Input} {s : Symbols} {r : Regs} (h : Models u s r)
    (d : PtxReg) (x : Term) :
    Models u (put s d (substTerm s x)) (put r d (x.eval {u with idx := 0} r)) := by
  intro i
  unfold put
  split
  · exact subst_sound h x
  · exact h i

theorem model_forget {u : Input} {s : Symbols} {r : Regs} (h : Models u s r)
    (ds : List PtxReg) (data : Regs) :
    Models u (overwrite s ds (fun _ => .top)) (overwrite r ds data) := by
  intro i
  unfold overwrite
  split
  · simp [Term.known]
  · exact h i

abbrev Path := List Term
def Holds (u : Input) (path : Path) := ∀ x ∈ path, x.val u ≠ 0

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

def indexBits : Term → Tnum
  | .low (.bin .shl _ (.num 2)) | .low .idx => Tnum.u32Any.shlConstBits 2#64 .w32
  | _ => Tnum.unknown

theorem index_aligned {u : Input} (hi : IndexOK u.idx) (x : Term)
    (h : (indexBits x).isAligned 4#64) : x.val u % 4 = 0 := by
  unfold indexBits at h
  split at h
  · simp [Term.val,Term.eval,Bin.eval,Nat.shiftLeft_eq]
  · unfold IndexOK at hi
    simp [Term.val,Term.eval]
    omega
  · contradiction

theorem buffer_facts {m p u} (v : Valid m p u) {b} (hb : b ∈ p.buffers) :
    let a := u.launch
    let x := a.buf b.name
    x ∈ a.buffers ∧ x.valid ∧ x.stride = 4 ∧ x.base % 16 = 0 ∧
      x.writable = b.writable ∧ (a.buf b.atLeast).count ≤ x.count ∧ x.count ≤ b.maxCount := by
  have ha := v.launch
  simp only [launchOK,Bool.and_eq_true] at ha
  have hc := List.all_eq_true.mp ha.2 b hb
  simp only [conforms,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hx,_⟩,hs⟩,hal⟩,hw⟩,hl⟩,hu⟩ := hc
  have mem := List.mem_of_elem_eq_true hx
  exact ⟨mem,of_decide_eq_true (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp ha.1.1.2 _ mem)).1,hs,hal,hw,hl,hu⟩

def globalOK (p : PtxPolicy) (path : Path) (name : String) (x : Term)
    (width : Nat) (w : Bool) : Bool :=
  let i := Term.low x
  p.buffers.any fun b => b.name == name && (!w || b.writable) && (
    (width == 4 && path.contains (.bin .lt i (.len b.atLeast))) ||
    (width == 16 && (indexBits i).isAligned 4#64 &&
      path.contains (.bin .le (.bin .add64 i (.num 4)) (.len b.atLeast))))

theorem test_true {P : Prop} [Decidable P] (h : (if P then 1 else 0 : Nat) ≠ 0) : P := by
  split at h <;> simp_all

theorem global_sound {m p u path name x t w sp} (v : Valid m p u) (h : Holds u path)
    (hi : IndexOK u.idx) (hs : (sp == Space.shared) = false)
    (ok : globalOK p path name x (PtxType.bytes t) w) :
    Safe m u.launch (.access sp
      ((Term.bin .add64 (.base name) (.bin .wide (.low x) (.num 4))).val u) t w) := by
  simp only [globalOK,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',beq_iff_eq,List.contains_iff_mem] at ok
  obtain ⟨b,hb,⟨rfl,hw⟩,cases⟩ := ok
  obtain ⟨mem,⟨_,_,endLt⟩,stride,al,wr,hl,_⟩ := buffer_facts v hb
  rw [Buffer.bytes,stride] at endLt
  simp only [Safe,hs,Bool.false_eq_true,↓reduceIte]
  suffices bound : (Term.low x).val u * 4 + t.bytes ≤ (u.launch.buf b.name).count * 4 ∧
      ((u.launch.buf b.name).base + (Term.low x).val u * 4) % t.bytes = 0 by
    simp only [Term.val,Term.eval,Bin.eval,Nat.mod_mod] at bound ⊢
    simp only [show 4 % 2^32 = 4 from rfl]
    rw [Nat.mod_eq_of_lt (show (u.launch.buf b.name).base + (x.eval u (fun _ => 0) % 2^32) * 4 < 2^64 by omega)]
    refine ⟨?_,?_,_,mem,by grind,?_,?_⟩ <;> try rw [Buffer.bytes,stride]
    all_goals omega
  rcases cases with ⟨ht,hp⟩ | ⟨⟨ht,ha⟩,hp⟩
  · have hh := h _ hp
    simp [Term.val,Term.eval,Bin.eval] at hh
    have := test_true hh
    rw [ht]
    simp [Term.val,Term.eval]
    omega
  · have hh := h _ hp
    have align := index_aligned hi _ ha
    simp [Term.val,Term.eval,Bin.eval] at hh align
    have := test_true hh
    rw [ht]
    simp [Term.val,Term.eval]
    omega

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
  | .num n => some n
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
  width == 4 && (sharedLimit m path x).any fun n =>
    n % 4 == 0 && m.shared.any fun b => b.1 == name && n + 4 ≤ b.2

theorem shared_sound {m p u path name x t w} (v : Valid m p u) (h : Holds u path)
    (ok : sharedOK m path name x (PtxType.bytes t)) :
    Safe m u.launch (.access .shared ((Term.bin .add64 (.shared name) x).val u) t w) := by
  simp only [sharedOK,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true,
    List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨ht,n,hn,ha,⟨name,size⟩,hb,rfl,hs⟩ := ok
  obtain ⟨al,bound⟩ := v.shared name size hb
  obtain ⟨hx,hal⟩ := shared_limit_sound v h hn ha
  simp only [Safe,ht,Term.val,Term.eval,Bin.eval] at *
  refine ⟨?_,?_,?_⟩
  · omega
  · omega
  · simp only [show (Space.shared == Space.shared) = true from rfl,↓reduceIte]
    exact ⟨name,size,hb,by omega,by omega⟩

def memoryOK (m : PtxModule) (p : PtxPolicy) (path : Path) (sp : Space)
    (t : PtxType) (w : Bool) (addr : Term) : Bool :=
  addr.known && match addr with
  | .bin .add64 (.base name) (.bin .wide (.low x) (.num 4)) =>
    sp != .shared && globalOK p path name x t.bytes w
  | .bin .add64 (.shared name) x => sp == .shared && sharedOK m path name x t.bytes
  | _ => false

theorem memory_sound {m p u path sp t w s r d} (v : Valid m p u) (h : Holds u path)
    (hi : IndexOK u.idx) (hr : Models u s r) (ok : memoryOK m p path sp t w (s d)) :
    Safe m u.launch (.access sp (r d) t w) := by
  obtain ⟨k,ok⟩ := Bool.and_eq_true_iff.mp ok
  rw [hr d k]
  split at ok
  · obtain ⟨hs,hg⟩ := Bool.and_eq_true_iff.mp ok
    rename_i he
    rw [he]
    exact global_sound v h hi (by cases sp <;> first | rfl | contradiction) hg
  · obtain ⟨hs,hg⟩ := Bool.and_eq_true_iff.mp ok
    rename_i he
    rw [he]
    cases sp <;> try contradiction
    exact shared_sound v h hg
  · contradiction

def divOK (t : PtxType) : Term → Bool
  | .num y => y % t.modulus != 0 && (!t.signed || y % t.modulus != t.modulus - 1)
  | _ => false

theorem div_sound {m : PtxModule} {u s r t x y} (hr : Models u s r)
    (h : divOK t (substTerm s y)) :
    Safe m u.launch (division t x (y.eval {u with idx := 0} r)) := by
  cases e : substTerm s y <;> rw [e] at h <;> try contradiction
  rw [subst_sound hr y (by rw [e]; rfl),e]
  simp [divOK,division,Safe,Term.val,Term.eval] at *
  grind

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
  back : Bool
  out : Option Schedule
  deriving Repr

def Report.fits (u : Input) (again goal : List Nat) (r : Report) :=
  (r.back = true → goal = again) ∧ ∀ s, r.out = some s → goal = s.eval u

def merge (x : Term) (a b : Report) : Option Report :=
  match a.out,b.out with
  | some l,some r =>
    if l = r then some ⟨a.back || b.back,some l⟩
    else if x.uniform && !a.back && !b.back then some ⟨false,some (.choice x l r)⟩
    else none
  | _,_ => some ⟨a.back || b.back,a.out.or b.out⟩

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
  guard (!r.back)
  return ⟨false,some (.sync pc (← r.out))⟩

theorem sync_sound {u again goal pc a b} (hp : pushSync pc a = some b)
    (hf : Report.fits u again goal b) :
    ∃ tail, goal = pc :: tail ∧ a.fits u again tail := by
  simp [pushSync,guard,Option.bind_eq_some_iff] at hp
  obtain ⟨ha,s,hs,rfl⟩ := hp
  exact ⟨s.eval u,hf.2 _ rfl,by simp [Report.fits,ha,hs]⟩

/-- Header discovery is a heuristic. Both incoming and returning edges
    must establish the proposed invariant. No trust in block order, names,
    or the set of apparent writes is needed. -/
structure Loop where
  pc : Nat
  counter : PtxReg
  keep : List PtxReg
  saved : Symbols

def writes : PtxInsn → List PtxReg
  | .param _ d _ | .alu _ _ d _ | .cvt _ _ _ d _ | .setp _ _ d _ _ | .warp _ d _ => [d]
  | .unpack x y _ => [x,y]
  | .mem false _ _ _ ds => ds
  | _ => []

def suggest (m : PtxModule) (pc : Nat) (s : Symbols) : Option Loop := do
  let .label label ← m.code[pc]? | none
  let some endPC := m.code.findIdx? (· == .bra none label) | none
  guard (endPC > pc)
  let .alu .addOp .u32 _ [.reg i,_] ← m.code[pc+3]? | none
  let dirty := (m.code.extract pc endPC).toList.flatMap writes
  let keep := (m.regs.flatMap Prod.snd).filter fun r =>
    !dirty.contains r && (s r).stable && (s r).known
  return ⟨pc,i,keep,s⟩

def Loop.header (l : Loop) : Symbols := fun d =>
  if d = l.counter then .low .idx
  else if l.keep.contains d then l.saved d else .top

def Loop.kept (l : Loop) (s : Symbols) :=
  l.keep.all fun d => (l.saved d).stable && s d == l.saved d

theorem header_sound {l : Loop} {s u r i} (hm : Models u s r) (hk : l.kept s)
    (hc : (s l.counter).known) (he : (s l.counter).val u = i) (hi : IndexOK i) :
    Models {u with idx := i} l.header r := by
  intro d
  unfold Loop.header
  split
  · subst d
    intro _
    rw [hm _ hc,he]
    exact (Nat.mod_eq_of_lt (by unfold IndexOK at hi; omega)).symm
  · split
    · rename_i hd
      have hh := List.all_eq_true.mp hk d (List.contains_iff_mem.mp hd)
      simp only [Bool.and_eq_true,beq_iff_eq] at hh
      intro h
      rw [stable_val hh.1,← hh.2]
      exact hm _ (hh.2.symm ▸ h)
    · simp [Term.known]

def Loop.entryOK (l : Loop) (s : Symbols) :=
  l.kept s && s l.counter == .low (.bin .shl tidTerm (.num 2))

theorem entry_sound {l : Loop} {m p u s r} (v : Valid m p u) (hm : Models u s r)
    (ok : l.entryOK s) :
    ∃ i, IndexOK i ∧ Models {u with idx := i} l.header r := by
  simp only [Loop.entryOK,Bool.and_eq_true,beq_iff_eq] at ok
  have hi : IndexOK ((s l.counter).val u) := by
    have := v.tid
    have := v.threads
    rw [ok.2]
    simp [IndexOK,tidTerm,Term.val,Term.eval,Bin.eval,Nat.shiftLeft_eq]
    omega
  exact ⟨_,hi,header_sound hm ok.1 (by rw [ok.2]; rfl) rfl hi⟩

def loopGuard (name : String) : Term :=
  .bin .le (.low (.bin .add32 (.low .idx) (.num 4)))
    (.low (.bin .band (.low (.len name)) (.num 4294967292)))

/-- Recover the step from the symbolic update. Require strict progress,
    preserved alignment, and enough headroom for the next guard. -/
def Loop.backOK (l : Loop) (p : PtxPolicy) (path : Path) (s : Symbols) :=
  l.kept s && match s l.counter with
  | .low (.bin .add32 (.low .idx) (.num step)) =>
    0 < step && step % 4 == 0 &&
    p.buffers.any fun b => b.maxCount + step < 2^32 && path.contains (loopGuard b.name)
  | _ => false

theorem back_sound {l : Loop} {m p u path s r} (v : Valid m p u) (hm : Models u s r)
    (h : Holds u path) (hi : IndexOK u.idx) (ok : l.backOK p path s) :
    ∃ i, u.idx < i ∧ IndexOK i ∧ Models {u with idx := i} l.header r := by
  obtain ⟨hk,ok⟩ := Bool.and_eq_true_iff.mp ok
  split at ok <;> try contradiction
  rename_i step he
  simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true,
    decide_eq_true_eq,List.contains_iff_mem] at ok
  obtain ⟨⟨pos,align⟩,b,hb,hmax,hg⟩ := ok
  obtain ⟨_,_,_,_,_,_,hl⟩ := buffer_facts v hb
  have hg := h _ hg
  simp [loopGuard,Term.val,Term.eval,Bin.eval] at hg
  have mask := @Nat.and_le_left ((u.launch.buf b.name).count % 4294967296) 4294967292
  have inc : (s l.counter).val u = u.idx + step ∧ IndexOK (u.idx + step) := by
    rw [he]
    unfold IndexOK at *
    simp [Term.val,Term.eval,Bin.eval]
    omega
  exact ⟨_,by omega,inc.2,header_sound hm hk (by rw [he]; rfl) inc.1 inc.2⟩

/-- Bound the expanded term size, even when a sequence of arithmetic
    assignments repeatedly doubles the size of its input expression. -/
def Term.spend : Term → Nat → Option Nat
  | _, 0 => none
  | .bin _ a b, n+1 => (a.spend n).bind b.spend
  | .low a, n+1 => a.spend n
  | _, n+1 => some n

abbrev Checker := Nat → Symbols → Path → Option Loop → Option Report

def inspect (m : PtxModule) (p : PtxPolicy) (go : Checker)
    (pc : Nat) (s : Symbols) (path : Path) (lp : Option Loop) : Act → Option Report
  | .fault => none
  | .ret => some ⟨false,some .done⟩
  | .assign d x =>
    let term := substTerm s x
    if (term.spend 256).isSome then go (pc+1) (put s d term) path lp else none
  | .forget ds => go (pc+1) (overwrite s ds (fun _ => .top)) path lp
  | .jump dest => go dest s path lp
  | .branch d yes no => do
    guard (s d).known
    let a ← go yes s (s d :: path) lp
    let b ← go no s path lp
    merge (s d) a b
  | .sync ds => do
    pushSync pc (← go (pc+1) (overwrite s ds (fun _ => .top)) path lp)
  | .mem w sp t a ds =>
    if memoryOK m p path sp t w (s a) then
      go (pc+1) (overwrite s ds (fun _ => .top)) path lp
    else none
  | .divide t d _ y =>
    if divOK t (substTerm s y) then go (pc+1) (overwrite s [d] (fun _ => .top)) path lp
    else none

def closeLoop (r : Report) : Option Report := r.out.map fun plan => ⟨false,some plan⟩

def check (m : PtxModule) (p : PtxPolicy) : Nat → Nat → Checker
  | 0, _ => fun _ _ _ _ => none
  | n+1, splits => fun pc s path lp =>
    let go := check m p n (if let .branch .. := fetch m pc then splits-1 else splits)
    if splits == 0 then none else
    if let some l := lp.filter (·.pc == pc) then
      if l.backOK p path s then some ⟨true,none⟩ else none
    else if let some l := suggest m pc s then
      match fetch m pc with
      | .jump dest =>
        if l.pc == pc && l.entryOK s then (go dest l.header [] (some l)).bind closeLoop else none
      | _ => none
    else inspect m p go pc s path lp (fetch m pc)

def Good (m : PtxModule) (u : Input) (data : Oracle) (k pc : Nat) (r : Regs) (goal : List Nat) :=
  ∃ es, Executes m {u with idx := 0} data k pc r es ∧
    (∀ e ∈ es, Safe m u.launch e) ∧ syncs es = goal

theorem Good.next {m u data k pc r e dest t rest goal}
    (exec : advance {u with idx := 0} pc r (data k) (fetch m pc) = some (e,dest,t))
    (safe : Safe m u.launch e) (tail : Good m u data (k+1) dest t rest)
    (eq : (e.syncPC.toList ++ rest) = goal) : Good m u data k pc r goal := by
  obtain ⟨es,run,h,hs⟩ := tail
  refine ⟨_,.next exec run,by simp [safe]; exact h,?_⟩
  rw [← eq,← hs]
  cases e <;> rfl

def Resume (m : PtxModule) (u : Input) (data : Oracle) (lp : Option Loop)
    (again : List Nat) :=
  ∀ l, lp = some l → ∀ i, u.idx < i → IndexOK i → ∀ k r,
    Models {u with idx := i} l.header r → Good m u data k l.pc r again

def Sound (m : PtxModule) (p : PtxPolicy) (go : Checker) :=
  ∀ {pc s path lp report}, go pc s path lp = some report →
  ∀ {u data k r again goal}, Valid m p u → IndexOK u.idx → Models u s r → Holds u path →
    Resume m u data lp again → report.fits u again goal → Good m u data k pc r goal

theorem inspect_sound {m p go} (ih : Sound m p go) {pc s path lp report}
    (ok : inspect m p go pc s path lp (fetch m pc) = some report)
    {u data k r again goal} (v : Valid m p u) (hi : IndexOK u.idx) (hr : Models u s r)
    (h : Holds u path) (resume : Resume m u data lp again) (fit : report.fits u again goal) :
    Good m u data k pc r goal := by
  cases hf : fetch m pc <;> rw [hf,inspect] at ok
  case fault => contradiction
  case ret =>
    cases Option.some.inj ok
    exact ⟨[],.ret hf,by simp,(fit.2 _ rfl).symm⟩
  case assign d x =>
    dsimp only at ok
    split at ok <;> try contradiction
    apply Good.next (rest := goal) (by rw [hf,advance]) (by trivial)
      (ih ok v hi (model_put hr d x) h resume fit)
    rfl
  case forget ds =>
    apply Good.next (rest := goal) (by rw [hf,advance]) (by trivial)
      (ih ok v hi (model_forget hr ds _) h resume fit)
    rfl
  case jump dest =>
    apply Good.next (rest := goal) (by rw [hf,advance]) (by trivial)
      (ih ok v hi hr h resume fit)
    rfl
  case mem w sp t a ds =>
    split at ok <;> try contradiction
    rename_i hm
    exact Good.next (rest := goal) (by rw [hf,advance]) (memory_sound v h hi hr hm)
      (ih ok v hi (model_forget hr ds _) h resume fit) rfl
  case divide t d x y =>
    split at ok <;> try contradiction
    rename_i hd
    exact Good.next (rest := goal) (by rw [hf,advance]) (div_sound hr hd)
      (ih ok v hi (model_forget hr [d] _) h resume fit) rfl
  case sync ds =>
    simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,ha,hp⟩ := ok
    obtain ⟨tail,eq,ft⟩ := sync_sound hp fit
    exact Good.next (e := .sync pc) (rest := tail) (by rw [hf,advance]) (by trivial)
      (ih ha v hi (model_forget hr ds _) h resume ft) eq.symm
  case branch d yes no =>
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨known,a,ha,b,hb,hm⟩ := ok
    obtain ⟨fa,fb⟩ := merge_sound hm fit
    refine Good.next (rest := goal) (by rw [hf,advance]) (by trivial) ?_ rfl
    rw [hr _ known]
    split
    · rename_i ht
      apply ih ha v hi hr _ resume (fa ht)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ht
      · exact h _ hx
    · rename_i ht
      exact ih hb v hi hr h resume (fb (by simpa using ht))

theorem schedule_idx (s : Schedule) (u : Input) (i : Nat) :
    s.eval {u with idx := i} = s.eval u := by
  induction s <;> simp_all [Schedule.eval,common] <;> split <;> simp_all

theorem loop_sound {m p go} (ih : Sound m p go) {l : Loop} {dest report plan}
    (hf : fetch m l.pc = .jump dest) (ok : go dest l.header [] (some l) = some report)
    (out : report.out = some plan) {u data} (v : Valid m p u)
    (i : Nat) (hi : IndexOK i) (k r) (hr : Models {u with idx := i} l.header r) :
    Good m u data k l.pc r (plan.eval u) := by
  induction i using (measure (fun i => 2^32 - i)).wf.induction generalizing k r with
  | h i recur =>
    refine Good.next (rest := plan.eval u) (by rw [hf,advance]) (by trivial) ?_ rfl
    have vi : Valid m p {u with idx := i} :=
      ⟨v.launch,v.cta,v.tid,v.threads,v.shared⟩
    refine ih ok (u := {u with idx := i}) vi hi hr (by simp [Holds]) (again := plan.eval u) ?_ ?_
    · intro other eq j lt hj k' r' hr'
      cases Option.some.inj eq
      apply recur j _ hj k' r' hr'
      change i < j at lt
      change 2^32 - j < 2^32 - i
      unfold IndexOK at hi
      omega
    · simp [Report.fits,out,schedule_idx]

theorem check_sound (m p n splits) : Sound m p (check m p n splits) := by
  induction n generalizing splits with
  | zero => intro pc s path lp report h; contradiction
  | succ n ih =>
    intro pc s path lp report ok u data k r again goal v hi hr h resume fit
    rw [check] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok
    · rename_i l eq
      split at ok <;> try contradiction
      rename_i hk
      cases Option.some.inj ok
      obtain ⟨i,lt,hidx,hm⟩ := back_sound v hr h hi hk
      cases lp <;> simp [Option.filter] at eq
      obtain ⟨he, rfl⟩ := eq
      rename_i l
      rw [fit.1 rfl,← he]
      exact resume l rfl i lt hidx k r hm
    · split at ok
      · rename_i l hs
        split at ok <;> try contradiction
        rename_i dest hf
        split at ok <;> try contradiction
        rename_i entry
        simp only [Bool.and_eq_true,beq_iff_eq] at entry
        simp [closeLoop,Option.bind_eq_some_iff] at ok
        obtain ⟨rep,hrep,plan,hplan,rfl⟩ := ok
        obtain ⟨i,hidx,hm⟩ := entry_sound v hr entry.2
        rw [fit.2 _ rfl,← entry.1]
        exact loop_sound (ih _) (by rw [entry.1,hf]) hrep hplan v i hidx k r hm
      · exact inspect_sound (ih _) ok v hi hr h resume fit

def analyze (m : PtxModule) (p : PtxPolicy) : Option Schedule := do
  guard (structureOK m p)
  let report ← check m p (m.code.size + 1) 14 0 (fun _ => .top) [] none
  guard (!report.back)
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
      | access | divide | localOp => exact False.elim (localReady ⟨i,_,tail,hd,rfl⟩)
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

def laneInput (a : Launch) (cta : Nat) (i : Fin n) : Input := ⟨a,cta,i.val,0⟩

theorem lane_sound {m p plan} (ok : analyze m p = some plan) {u} (v : Valid m p u)
    (data : Oracle) (r : Regs) (hi : u.idx = 0) :
    Good m u data 0 0 r (plan.eval u) := by
  simp [analyze,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,rep,hgo,hb,hout⟩ := ok
  exact check_sound m p _ _ hgo v (by rw [hi]; unfold IndexOK; decide)
    (by simp [Models,Term.known]) (by simp [Holds])
    (again := []) (by simp [Resume]) (by simp [Report.fits,hb,hout])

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
  simp [analyze,guard,Option.bind_eq_some_iff,structureOK] at hs
  have hn : 0 < m.threads ∧ m.threads ≤ 1024 := by grind
  have lanes (i : Fin m.threads) := lane_sound ha (u := laneInput a cta i)
    ⟨launch,hc,i.isLt,hn.2,shared⟩ (data i) (regs i) rfl
  refine ⟨by simp only [launchOK,Bool.and_eq_true] at launch; exact launch.1.1.2,
    fun i => ?_,?_⟩
  · obtain ⟨es,run,_⟩ := lanes i
    exact ⟨es,run⟩
  intro traces runs t reach
  have facts (i : Fin m.threads) :
      (∀ e ∈ traces i, Safe m a e) ∧ syncs (traces i) = plan.eval ⟨a,cta,0,0⟩ := by
    obtain ⟨es,run,safe,eq⟩ := lanes i
    rw [executes_unique (runs i) run]
    refine ⟨safe,eq.trans ?_⟩
    clear ha hs lanes eq
    induction plan <;> simp_all only [Schedule.eval,laneInput,common] <;> rfl
  have inv := reachable_safe (m := m) (a := a)
    ⟨fun i => (facts i).1, fun i j => (facts i).2.trans (facts j).2.symm⟩ reach
  exact ⟨inv,progress inv,fun _ st => work_decreases hn.1 st⟩

end MallowCert.Ptx
