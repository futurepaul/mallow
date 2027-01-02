import MallowCert.Core.Requires
import MallowCert.Arm64Machine
import MallowCert.Core.Caps
import MallowCert.Core.ConstTime

namespace MallowCert.Arm64

/-- Use the same physical separation predicate as the x86 model. -/
def MemWF (im : Image) : Prop :=
  im.stackLo ≤ im.stackHi ∧ im.stackHi < 2^64 ∧
  im.regions.Pairwise Region.separated ∧
  ∀ r ∈ im.regions, r.base.toNat + r.span < 2^64 ∧
    (r.base.toNat + r.span ≤ im.stackLo ∨ im.stackHi ≤ r.base.toNat)

instance (a b : Region) : Decidable (a.separated b) := by
  unfold Region.separated
  infer_instance

instance (im : Image) : Decidable (MemWF im) := by
  unfold MemWF
  infer_instance

def stackOK (im : Image) (s : State) : Prop :=
  im.stackLo ≤ s.sp.toNat ∧ s.sp.toNat ≤ im.stackHi ∧ s.sp.toNat % 16 = 0

instance (im : Image) (s : State) : Decidable (stackOK im s) := by
  unfold stackOK
  infer_instance

/-- Every checked memory span lies in allocated stack space or in a live
    region. A write additionally requires ownership and misses protected fields. -/
theorem access_sound {im : Image} {s : State} {p size : Nat} {write : Bool}
    (hs : stackOK im s) (h : im.access s p size write = true) :
    (im.stackLo ≤ s.sp.toNat ∧ s.sp.toNat ≤ p ∧ p + size ≤ im.stackHi) ∨
    ∃ r ∈ im.regions, r.alive = true ∧ r.inFlight = false ∧ r.base.toNat ≤ p ∧
      p + size ≤ r.base.toNat + r.span ∧ (write = true → r.writable = true ∧
        rawWriteOK r.fields (p-r.base.toNat) (p+size-r.base.toNat) = true) := by
  simp [Image.access] at h
  rcases h with ⟨⟨lo, hi⟩,_⟩ | ⟨r, hr, ⟨⟨⟨alive, owned⟩, lo⟩, hi⟩, hw⟩
  · exact .inl ⟨hs.1, lo, hi⟩
  · exact .inr ⟨r, hr, alive, owned, lo, hi, by cases write <;> simp_all⟩

/-- No other region can authorize a read of uninitialized stack bytes. -/
theorem stack_read_initialized {im : Image} {s : State} {p size : Nat}
    (wf : MemWF im) (hs : stackOK im s) (lo : s.sp.toNat ≤ p) (hi : p + size ≤ im.stackHi)
    (ok : im.access s p size false = true) : ∀ i < size, s.initialized (p+i) = true := by
  intro i h
  simp [Image.access] at ok
  rcases ok with ⟨_,init⟩ | ⟨r,hr,⟨⟨_,lb⟩,ub⟩⟩
  · exact init i h
  · have sep := (wf.2.2.2 r hr).2
    have := hs.1
    omega

theorem nonzero_divisor {im : Image} {s t : State} {op : Alu} {w d n m}
    (div : op = .udiv ∨ op = .sdiv) (h : step im s (.alu op w d n m) = some t) :
    clip w (s.read m) ≠ 0 := by
  rcases div with rfl | rfl <;> simp [step, guard, Option.bind_eq_some_iff] at h <;> exact h.2.1

def savedX : List Arm64Reg := [.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29]
def coldX : List Arm64Reg := [.x1,.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14]
def abiX (cold : Bool) := if cold then savedX ++ coldX else savedX

theorem saved_abiX {r} (cold : Bool) (hr : r ∈ savedX) : r ∈ abiX cold := by
  cases cold <;> simp [abiX, hr]

def savedV : List Arm64VReg := [.v8,.v9,.v10,.v11,.v12,.v13,.v14,.v15]

/-- AAPCS64 preserves only the low halves of v8..v15. x18 is reserved
    for the platform on Darwin and may not be borrowed even temporarily. -/
def Preserved (entry s : State) (cold := false) : Prop :=
  s.sp = entry.sp ∧ s.x .x30 = entry.x .x30 ∧
  (∀ r ∈ abiX cold, s.x r = entry.x r) ∧
  (∀ r ∈ savedV, (s.v r).truncate 64 = (entry.v r).truncate 64)

instance (entry s : State) (cold : Bool) : Decidable (Preserved entry s cold) := by
  unfold Preserved
  infer_instance

def fetch (im : Image) (s : State) : Option Arm64Insn := do
  guard (im.base ≤ s.pc && s.pc % 4 == 0)
  im.code[(s.pc - im.base) / 4]?

/-- Replay a concrete path with a shadow stack. Each call has its own
    restoration obligation. No fall-through, trap or exhausted fuel counts as return. -/
inductive SafeTrace (im : Image) : List State → State → State → Prop where
  | done {entry s} :
      stackOK im s → fetch im s = some .ret → Preserved entry s →
      SafeTrace im [entry] s s
  | next {frames frames' s t last i} :
      stackOK im s → fetch im s = some i → step im s i = some t →
      t.x .x18 = s.x .x18 →
      (match i, frames with
       | .bl _, _ => frames' = t :: frames
       | .ret, e :: es => Preserved e s ∧ frames' = es
       | .ret, [] => False
       | _, _ => frames' = frames) →
      frames' ≠ [] → SafeTrace im frames' t last → SafeTrace im frames s last

def nextFrames (frames : List State) (s t : State) (i : Arm64Insn) : Option (List State) :=
  match i, frames with
  | .bl _, _ => some (t :: frames)
  | .ret, e :: es => if Preserved e s then some es else none
  | .ret, [] => none
  | _, _ => some frames

def replay (im : Image) : Nat → List State → State → Option State
  | 0, _, _ => none
  | fuel+1, frames, s => do
    guard (stackOK im s)
    let i ← fetch im s
    let t ← step im s i
    guard (t.x .x18 = s.x .x18)
    let es ← nextFrames frames s t i
    if es.isEmpty then
      guard (frames.length == 1)
      return s
    replay im fuel es t

def certify (im : Image) (fuel : Nat) (s : State) : Option State := do
  guard (MemWF im)
  guard (im.base % 4 == 0 && im.base + 4 * im.code.size < 2^64)
  replay im fuel [s] s

private theorem replay_sound {im : Image} {fuel : Nat} {frames : List State} {s last : State}
    (h : replay im fuel frames s = some last) : SafeTrace im frames s last := by
  induction fuel generalizing s frames with
  | zero => simp [replay] at h
  | succ fuel ih =>
    simp [replay, guard, Option.bind_eq_some_iff] at h
    obtain ⟨hs, i, hi, t, ht, hx, es, he, h⟩ := h
    split at h
    · subst es
      simp [Option.bind_eq_some_iff] at h
      obtain ⟨hl, rfl⟩ := h
      obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp hl
      cases i <;> simp [nextFrames] at he
      exact .done hs hi he
    · refine .next hs hi ht hx ?_ (by assumption) (ih h)
      cases i <;> cases frames <;> simp [nextFrames] at he ⊢ <;> grind

theorem SafeTrace.restores {im : Image} {frames : List State} {s last entry : State}
    (tr : SafeTrace im frames s last) (h : frames.getLast? = some entry) : Preserved entry last := by
  induction tr with
  | done _ _ hp => simp at h; subst entry; exact hp
  | @next fs fs' _ _ _ i _ _ _ _ hf hn _ ih =>
    apply ih
    cases i <;> cases fs <;> simp_all
    rwa [List.getLast?_cons_of_ne_nil hn] at h

theorem certify_sound {im : Image} {fuel : Nat} {s last : State}
    (h : certify im fuel s = some last) : MemWF im ∧ SafeTrace im [s] s last ∧ Preserved s last := by
  unfold certify at h
  simp [guard, Option.bind_eq_some_iff] at h
  let tr := replay_sound h.2.2
  exact ⟨h.1, tr, tr.restores rfl⟩

/-! Universal checker. Replay above is only a concrete execution diagnostic.
    Inference proposes a finite set of assertions per instruction. A separate
    closure pass checks every one of them, including all back edges. -/
abbrev R := Arm64Reg
def regs : List R := [.x0,.x1,.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x9,.x10,.x11,
  .x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,
  .x25,.x26,.x27,.x28,.x29,.x30,.sp,.xzr]

theorem mem_regs (r : R) : r ∈ regs := by cases r <;> decide

/-! Symbols are structural. Only the shared difference graph needs numeric
    indices, allocated locally for a single graph operation below. -/
inductive Atom where
  | reg (index : Fin 31)
  | zero
  | sp
  | caller (off : Nat)
  | ghost (name : Nat)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable, Repr

inductive Narrow where
  | u32 | byte | u16
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable, Repr

def kindMask : Narrow → X
  | .u32 => 0xffffffff
  | .byte => 255
  | .u16 => 65535

inductive Sym where
  | full (a : Atom)
  | trunc (k : Narrow) (i : Sym)
  | sxtw (i : Sym)
  | const (n : Nat)
  | diff (hi lo : Sym)
  | scaled (i : Sym) (stride : Nat)
  | sum (i j : Sym)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable, Repr

/-- Preserve the inference numbering of the 64 ghost slots per PC. -/
def ghostAt (pc k : Nat) : Nat := 1024 + pc*64 + k

namespace Sym

@[match_pattern] abbrev zero : Sym := .full .zero
def sp : Sym := .full .sp
def reg (i : Fin 31) : Sym := .full (.reg i)
def caller (off : Nat) : Sym := .full (.caller off)
def ghost (g : Nat) : Sym := .full (.ghost g)

def entryReg? : Sym → Option (Fin 31)
  | .full (.reg i) => some i
  | _ => none

def isFull (i : Sym) : Bool := i matches .full _
def isSxtw (i : Sym) : Bool := i matches .sxtw _
def isConst (i : Sym) : Bool := i matches .const _
def isComposite (i : Sym) : Bool := i matches .diff .. | .sum .. | .scaled ..
def basic (i : Sym) : Bool := i matches .full _ | .trunc .. | .const _

/-- Retain the checker's original inference budget for right operands.
    This limit is independent of the identity and meaning of a symbol. -/
def smallOperand : Sym → Bool
  | .full (.ghost g) | .const g => g < 2^29
  | .trunc _ i | .sxtw i => i.smallOperand
  | .full _ => true
  | .diff .. | .sum .. | .scaled .. => false

def canCombine (i j : Sym) : Bool := i.basic && j.basic && j.smallOperand

/-- An inequality against a constant also admits a sign-extended operand. -/
def canExclude (i : Sym) : Bool := (i.basic || i.isSxtw) && i.smallOperand

def operands : Sym → List Sym
  | .scaled i _ => [i]
  | .diff i j | .sum i j => [i,j]
  | _ => []

def isGhost : Sym → Bool
  | .full (.ghost _) => true
  | .trunc _ i | .sxtw i => i.isGhost
  | _ => false

end Sym

/-- Caller stack arguments are read as little endian words. -/
def word (bytes : Nat → UInt8) (p : Nat) : X := (loadBytes bytes p 8).truncate 64

def atom (e : State) (ν : Nat → X) : Atom → X
  | .reg i => e.read (regs[i.val]?.getD .xzr)
  | .zero => 0
  | .sp => e.sp
  | .caller off => word e.bytes (e.sp.toNat + off)
  | .ghost g => ν g

def env (e : State) (ν : Nat → X) : Sym → X
  | .full a => atom e ν a
  | .trunc k i => env e ν i &&& kindMask k
  | .sxtw i => extend (env e ν i) .sxtw
  | .const n => BitVec.ofNat 64 n
  | .diff hi lo => env e ν hi - env e ν lo
  | .scaled i k => env e ν i * BitVec.ofNat 64 k
  | .sum i j => clip .w32 (env e ν i + env e ν j)

theorem env_atom (e : State) (ν : Nat → X) (a : Atom) : env e ν (.full a) = atom e ν a := rfl

theorem env_kind (e : State) (ν : Nat → X) (i : Sym) (k : Narrow) :
    env e ν (.trunc k i) = env e ν i &&& kindMask k := rfl

theorem env_sxtw (e : State) (ν : Nat → X) (i : Sym) :
    env e ν (.sxtw i) = extend (env e ν i) .sxtw := rfl

/-- A sign-extended word lies in one of two disjoint X intervals. -/
theorem sxtw_range {e : State} {ν : Nat → X} {i : Sym} (hi : i.isSxtw = true) :
    (env e ν i).toNat < 2^31 ∨ 2^64 - 2^31 ≤ (env e ν i).toNat := by
  cases i <;> try contradiction
  rename_i i
  let y := (env e ν i).truncate 32
  have eq : env e ν (.sxtw i) = y.signExtend 64 := rfl
  rw [eq,BitVec.toNat_signExtend,BitVec.toNat_setWidth,BitVec.msb_eq_decide]
  have := y.isLt
  simp only [decide_eq_true_eq,Nat.mod_eq_of_lt (show y.toNat < 2^64 by omega)]
  split <;> omega

def nonnegCap (i : Sym) := if i.isSxtw then 2^31-1 else 2^63-1
def negativeFloor (i : Sym) := if i.isSxtw then 2^64-2^31 else 2^63

theorem nonnegCap_sound {e : State} {ν : Nat → X} {i : Sym}
    (h : (env e ν i).toNat < 2^63) : (env e ν i).toNat ≤ nonnegCap i := by
  unfold nonnegCap
  split
  · have := sxtw_range (e := e) (ν := ν) (i := i) (by assumption); omega
  · omega

theorem negativeFloor_sound {e : State} {ν : Nat → X} {i : Sym}
    (h : 2^63 ≤ (env e ν i).toNat) : negativeFloor i ≤ (env e ν i).toNat := by
  unfold negativeFloor
  split
  · have := sxtw_range (e := e) (ν := ν) (i := i) (by assumption); omega
  · omega

theorem env_const (e : State) (ν : Nat → X) (n : Nat) :
    env e ν (.const n) = BitVec.ofNat 64 n := rfl

theorem env_zero (e : State) (ν : Nat → X) : env e ν (.full .zero) = 0#64 := rfl

theorem env_sp (e : State) (ν : Nat → X) : env e ν .sp = e.sp := rfl

theorem env_plain_diff (e : State) (ν : Nat → X) (hi lo : Sym) :
    env e ν (.diff hi lo) = env e ν hi - env e ν lo := rfl

theorem env_diff (e : State) (ν : Nat → X) (hi lo : Sym) :
    env e ν (.diff hi lo) = env e ν hi - env e ν lo := env_plain_diff e ν hi lo

theorem env_sum (e : State) (ν : Nat → X) (i j : Sym) :
    env e ν (.sum i j) = clip .w32 (env e ν i + env e ν j) := rfl

/-- Rebind one ghost. Symbols that do not mention it keep their value. -/
def upd (ν : Nat → X) (g : Nat) (x : X) : Nat → X := fun a => if a = g then x else ν a

def uses (g : Nat) : Sym → Bool
  | .full a => a == .ghost g
  | .trunc _ i | .sxtw i | .scaled i _ => uses g i
  | .const _ => false
  | .diff i j | .sum i j => uses g i || uses g j

theorem atom_upd (e : State) (ν : Nat → X) {g : Nat} {a : Atom} (ne : a ≠ .ghost g) (x : X) :
    atom e (upd ν g x) a = atom e ν a := by
  cases a <;> simp_all [atom,upd]

theorem env_upd (e : State) (ν : Nat → X) {g : Nat} {i : Sym} (h : uses g i = false) (x : X) :
    env e (upd ν g x) i = env e ν i := by
  induction i <;> simp only [uses,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at h
  case full => exact atom_upd e ν h x
  all_goals simp_all [env]

theorem env_ghost (e : State) (ν : Nat → X) (g : Nat) (x : X) :
    env e (upd ν g x) (.ghost g) = x := by
  simp [Sym.ghost,env,atom,upd]

/-- Where the ABI places one word of an argument at entry. -/
inductive Loc where
  | reg (r : R)
  | stack (off : Nat)
  deriving DecidableEq

def Arm64Reg.entryId (r : R) : Sym :=
  if h : r.code.toNat < 31 then .reg ⟨_,h⟩ else if r = .xzr then .zero else .sp

def Loc.id : Loc → Sym
  | .reg r => r.entryId
  | .stack off => .caller off

/-- Byte offsets tracked by both caller and callee for stack arguments. -/
def callerLimit : Nat := 960

def Loc.ok : Loc → Prop
  | .reg r => r ≠ .sp
  | .stack off => off < callerLimit

instance (l : Loc) : Decidable l.ok := by cases l <;> (unfold Loc.ok; infer_instance)

def Loc.read (e : State) : Loc → X
  | .reg r => e.read r
  | .stack off => word e.bytes (e.sp.toNat+off)

theorem env_entry (e : State) (ν : Nat → X) (r : R) (h : r ≠ .sp) :
    env e ν r.entryId = e.read r := by
  cases r <;> rfl

theorem env_loc (e : State) (ν : Nat → X) {l : Loc} (h : l.ok) : env e ν l.id = l.read e := by
  cases l with
  | reg r => exact env_entry e ν r h
  | stack _ => rfl

structure Slice where
  base : Loc
  count : Loc
  stride : Nat
  write : Bool
  volatile : Bool := false
  guarded : Bool := false
  deriving DecidableEq

structure DataGrant where
  name : String
  size : Nat
  write : Bool
  deriving DecidableEq

structure PtrGrant where
  base : Loc
  size : Nat
  write : Bool
  volatile : Bool := false
  deriving DecidableEq

/-- `args` lists the initialized caller stack arguments as byte offsets from
    the entry SP and natural widths. ELF pads each to eight bytes, while
    Darwin packs them, so the checker assumes no alignment here. -/
structure ProcGrant where
  cold : Bool := false
  name : String
  exported : Bool
  stackBytes : Nat
  predicates : List Core.RequiresPred := []
  privMask : Nat := 0
  constTime : Bool := false
  fuelReg : Option R := none
  slices : List Slice
  ptrs : List PtrGrant
  args : List (Nat × Nat) := []
  arrays : List (Nat × Nat) := []
  start : Nat := 0
  stop : Nat := 0
  deriving DecidableEq

structure Arm64Policy where
  cold : Bool := false
  hermetic : Bool := false
  targets : List ProcGrant := []
  start : Nat := 0
  stop : Nat := 0
  name : String := ""
  stackBytes : Nat
  predicates : List Core.RequiresPred := []
  privMask : Nat := 0
  constTime : Bool := false
  fuelReg : Option R := none
  slices : List Slice := []
  ptrs : List PtrGrant := []
  args : List (Nat × Nat) := []
  arrays : List (Nat × Nat) := []
  globals : List DataGrant := []
  bounds : Nat → Interval × Tnum := fun _ => (.full, .unknown)

def Arm64Policy.forProc (p : Arm64Policy) (q : ProcGrant) : Arm64Policy :=
  {cold := q.cold, hermetic := p.hermetic, name := q.name, predicates := q.predicates, start := q.start, stop := q.stop, stackBytes := q.stackBytes,
   privMask := q.privMask, constTime := q.constTime, fuelReg := q.fuelReg,
   slices := q.slices, ptrs := q.ptrs, args := q.args, arrays := q.arrays, globals := p.globals, targets := p.targets}

def handles (ss : List Slice) (ps : List PtrGrant) : List (Loc × Bool) :=
  ss.map (fun l => (l.base,l.write)) ++ ps.map (fun l => (l.base,l.write))

/-- The ABI contract is independent of the untrusted certificate. Slice
    lengths count elements. The signed object-size bound permits proving
    small positive index increments cannot wrap after a bounds check. A
    read-only parameter asks nothing about who else may write its region. -/
structure Entry (p : Arm64Policy) (im : Image) (e : State) : Prop where
  pc : e.pc = im.base + 4*p.start
  linked : ∀ q ∈ p.targets, ∃ x, im.resolve q.name = some x ∧ x.toNat = im.base + 4*q.start
  stack : stackOK im e
  space : im.stackLo + p.stackBytes ≤ e.sp.toNat
  bounds : ∀ i < 31, (p.bounds i).1.contains (e.read (regs[i]?.getD .xzr)) ∧
    (p.bounds i).2.contains (e.read (regs[i]?.getD .xzr))
  -- A writable contract cannot reuse one physical region for two
  -- arguments. MemWF then separates different regions by their full spans.
  distinct : ∀ l ∈ handles p.slices p.ptrs, ∀ r ∈ handles p.slices p.ptrs,
    l.1 ≠ r.1 → (l.2 = true ∨ r.2 = true) → l.1.read e ≠ r.1.read e
  slices : ∀ l ∈ p.slices, l.base.ok ∧ l.count.ok ∧
    (l.count.read e).toNat < 2^63 ∧
    ∃ r ∈ im.regions, r.base = l.base.read e ∧ r.len = (l.count.read e).toNat * l.stride ∧
      r.alive = true ∧ r.inFlight = false ∧
      (l.write = true → r.writable = true ∧ r.fields = []) ∧
      (l.guarded = true → l.stride ∈ ([1, 2, 4, 8] : List Nat) ∧ 2^32 * l.stride ≤ r.guardLen)
  args : ∀ arg ∈ p.args, e.sp.toNat + arg.1 + arg.2 ≤ im.stackHi ∧
    ∀ i < arg.2, e.initialized (e.sp.toNat + arg.1 + i) = true
  ptrs : ∀ l ∈ p.ptrs, l.base.ok ∧
    ∃ r ∈ im.regions, r.base = l.base.read e ∧ r.len = l.size ∧
      r.alive = true ∧ r.inFlight = false ∧
      (l.write = true → r.writable = true ∧ r.fields = [])
  globals : ∀ l ∈ p.globals, ∃ r ∈ im.regions, im.resolve l.name = some r.base ∧
    r.len = l.size ∧ r.alive = true ∧ r.inFlight = false ∧
    r.writable = l.write ∧ (l.write = true → r.fields = [])

/-! Difference constraints. The relaxation is shared with the x86 checker and
    stops once a pass adds nothing. Constants compare by value. -/
structure SymEdge where
  lhs : Sym
  rhs : Sym
  offset : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def SymEdge.holds (ρ : Sym → X) (d : SymEdge) : Prop :=
  (ρ d.lhs).toNat + d.offset ≤ (ρ d.rhs).toNat

/-- Intern only the symbols of the current graph. Repeated endpoints have
    the same index. No bound on the size of a symbol is needed. -/
def symbols (es : List SymEdge) : List Sym := es.flatMap fun d => [d.lhs,d.rhs]

def symbolAt (tab : List Sym) (i : Nat) : Sym := tab[i]?.getD .zero

theorem symbolAt_idxOf {tab : List Sym} {i : Sym} (h : i ∈ tab) :
    symbolAt tab (tab.idxOf i) = i := by
  have lt := List.idxOf_lt_length_of_mem h
  simp [symbolAt,List.getElem?_eq_getElem lt,List.getElem_idxOf]

def SymEdge.encode (tab : List Sym) (d : SymEdge) : DiffEdge :=
  ⟨tab.idxOf d.lhs,tab.idxOf d.rhs,d.offset⟩

def SymEdge.decode (tab : List Sym) (d : DiffEdge) : SymEdge :=
  ⟨symbolAt tab d.lhs,symbolAt tab d.rhs,d.offset⟩

theorem SymEdge.decode_encode (root : Sym) {es : List SymEdge} {d : SymEdge} (hd : d ∈ es) :
    decode (root :: symbols es) (encode (root :: symbols es) d) = d := by
  have hl : d.lhs ∈ symbols es := List.mem_flatMap.mpr ⟨d,hd,by simp⟩
  have hr : d.rhs ∈ symbols es := List.mem_flatMap.mpr ⟨d,hd,by simp⟩
  simp only [decode,encode,symbolAt_idxOf (List.mem_cons_of_mem root hl),
    symbolAt_idxOf (List.mem_cons_of_mem root hr)]

private def relaxSymStep (edges : List SymEdge) (best : List (Sym × Nat)) : List (Sym × Nat) :=
  edges.foldl (fun acc e =>
    match acc.find? (fun p => p.1 == e.lhs) with
    | none => acc
    | some (_, du) =>
      let cand := du + e.offset
      match acc.find? (fun p => p.1 == e.rhs) with
      | none => (e.rhs, cand) :: acc
      | some (_, prev) => if cand > prev then (e.rhs, cand) :: acc else acc
  ) best

private theorem relaxSymStep_sound {ρ : Sym → X} {l : Sym} {edges : List SymEdge}
    (hedges : ∀ d ∈ edges, d.holds ρ) {best : List (Sym × Nat)}
    (hbest : ∀ m ∈ best, (ρ l).toNat + m.2 ≤ (ρ m.1).toNat) :
    ∀ m ∈ relaxSymStep edges best, (ρ l).toNat + m.2 ≤ (ρ m.1).toNat := by
  unfold relaxSymStep
  induction edges generalizing best with
  | nil => exact hbest
  | cons e es ih =>
    simp only [List.foldl_cons]
    apply ih (fun d hd => hedges d (List.mem_cons_of_mem e hd))
    have he := hedges e List.mem_cons_self
    unfold SymEdge.holds at he
    cases hf : best.find? (fun p => p.1 == e.lhs) with
    | none => exact hbest
    | some pu =>
      have hpu_mem := List.mem_of_find?_eq_some hf
      have hpu_eq : pu.1 = e.lhs := by simpa using List.find?_some hf
      have hpu_le : (ρ l).toNat + pu.2 ≤ (ρ e.lhs).toNat := by rw [← hpu_eq]; exact hbest pu hpu_mem
      dsimp only
      cases hf2 : best.find? (fun p => p.1 == e.rhs) with
      | none =>
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · dsimp only; omega
        · exact hbest m hm
      | some pv =>
        dsimp only
        split
        · intro m hm
          rcases List.mem_cons.mp hm with rfl | hm
          · dsimp only; omega
          · exact hbest m hm
        · exact hbest

private def reachGo (es : List SymEdge) : Nat → List (Sym × Nat) → List (Sym × Nat)
  | 0, best => best
  | n+1, best =>
    let next := relaxSymStep es best
    if next.length == best.length then best else reachGo es n next

def reach (es : List SymEdge) (l : Sym) : List (Sym × Nat) := reachGo es 16 [(l,0)]

theorem reach_sound {ρ : Sym → X} {es : List SymEdge} (h : ∀ d ∈ es, d.holds ρ) (l : Sym) :
    ∀ m ∈ reach es l, (ρ l).toNat + m.2 ≤ (ρ m.1).toNat := by
  have go : ∀ n best, (∀ m ∈ best, (ρ l).toNat + m.2 ≤ (ρ m.1).toNat) →
      ∀ m ∈ reachGo es n best, (ρ l).toNat + m.2 ≤ (ρ m.1).toNat := by
    intro n
    induction n with
    | zero => intro best hb; exact hb
    | succ n ih =>
      intro best hb
      simp only [reachGo]
      split
      · exact hb
      · exact ih _ (relaxSymStep_sound h hb)
  exact go 16 _ (by simp)

def cval : Sym → Option Nat
  | .const n => some (n % 2^64)
  | .zero => some 0
  | _ => none

theorem cval_sound (e : State) (ν : Nat → X) {i : Sym} {n : Nat} (h : cval i = some n) :
    (env e ν i).toNat = n := by
  unfold cval at h
  split at h <;> cases h <;> rfl

/-- A constant below an ID, from its own value or a direct edge. -/
def lower (es : List SymEdge) (r : Sym) : Nat :=
  es.foldl (fun b d => match cval d.lhs with
    | some c => if d.rhs = r then max b (c+d.offset) else b
    | none => b) ((cval r).getD 0)

theorem lower_sound {e : State} {ν : Nat → X} {es : List SymEdge} (h : ∀ d ∈ es, d.holds (env e ν)) (r : Sym) :
    lower es r ≤ (env e ν r).toNat := by
  have go : ∀ (es : List SymEdge) (b : Nat), (∀ d ∈ es, d.holds (env e ν)) → b ≤ (env e ν r).toNat →
      es.foldl (fun b d => match cval d.lhs with
        | some c => if d.rhs = r then max b (c+d.offset) else b
        | none => b) b ≤ (env e ν r).toNat := by
    intro es
    induction es with
    | nil => intro b _ hb; exact hb
    | cons d ds ih =>
      intro b h hb
      refine ih _ (fun d hd => h d (List.mem_cons_of_mem _ hd)) ?_
      have hd := h d List.mem_cons_self
      unfold SymEdge.holds at hd
      dsimp only
      split
      · rename_i c hc
        rw [cval_sound e ν hc] at hd
        split
        · rename_i eq; exact Nat.max_le.mpr ⟨hb,eq ▸ hd⟩
        · exact hb
      · exact hb
  refine go es _ h ?_
  cases hc : cval r with
  | none => simp
  | some c => simp [cval_sound e ν hc]

/-- `prove es l r n` derives l + n ≤ r. -/
def proveVia (es : List SymEdge) (l r : Sym) (n : Nat) : Bool :=
  (l == r && n == 0) ||
  es.any (fun d => d.lhs == l && d.rhs == r && n ≤ d.offset) ||
  let low := lower es r
  (reach es l).any fun m => (m.1 == r && n ≤ m.2) || match cval m.1 with
    | some c => c + n ≤ low + m.2
    | none => false

/-- A constant may also start from any bound that begins with a constant. -/
def prove (es : List SymEdge) (l r : Sym) (n : Nat) : Bool :=
  proveVia es l r n || match cval l with
    | some c => es.any fun d => match cval d.lhs with
      | some k => d.lhs != l && (reach es d.lhs).any fun m => m.1 == r && c + n ≤ k + m.2
      | none => false
    | none => false

theorem proveVia_sound {e : State} {ν : Nat → X} {es : List SymEdge} (h : ∀ d ∈ es, d.holds (env e ν)) {l r : Sym} {n : Nat}
    (ok : proveVia es l r n = true) : (env e ν l).toNat + n ≤ (env e ν r).toNat := by
  simp only [proveVia,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  rcases ok with (⟨rfl,rfl⟩ | ⟨d,hd,⟨rfl,rfl⟩,le⟩) | ⟨m,hm,⟨rfl,le⟩ | ok⟩
  · omega
  · have := h d hd; unfold SymEdge.holds at this; omega
  · have := reach_sound h l m hm; omega
  · have := reach_sound h l m hm
    have low := lower_sound h r
    split at ok
    · rename_i c hc
      have := cval_sound e ν hc
      simp at ok
      omega
    · contradiction

theorem prove_sound {e : State} {ν : Nat → X} {es : List SymEdge} (h : ∀ d ∈ es, d.holds (env e ν)) {l r : Sym} {n : Nat}
    (ok : prove es l r n = true) : (env e ν l).toNat + n ≤ (env e ν r).toNat := by
  simp only [prove,Bool.or_eq_true] at ok
  rcases ok with ok | ok
  · exact proveVia_sound h ok
  · split at ok
    · rename_i c hc
      obtain ⟨d,_,ok⟩ := List.any_eq_true.mp ok
      split at ok
      · rename_i k hk
        simp only [Bool.and_eq_true,List.any_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
        obtain ⟨_,m,hm,rfl,le⟩ := ok
        have := reach_sound h d.lhs m hm
        have := cval_sound e ν hc
        have := cval_sound e ν hk
        omega
      · contradiction
    · contradiction

def kindCap : Sym → Nat
  | .trunc k _ => (kindMask k).toNat
  | .sum .. => 2^32-1
  | _ => 2^64-1

theorem kindCap_sound (e : State) (ν : Nat → X) (i : Sym) : (env e ν i).toNat ≤ kindCap i := by
  have max := (env e ν i).isLt
  cases i <;> simp only [kindCap] <;> try omega
  · rw [env_kind,BitVec.toNat_and]; exact Nat.and_le_right
  · rw [env_sum]; simp [clip]; exact Nat.and_le_right

/-- Greatest value an ID can take, from its kind, constants and edges. -/
def upper (es : List SymEdge) (i : Sym) : Nat :=
  (reach es i).foldl (fun b m => min b ((cval m.1).getD (kindCap m.1) - m.2)) (2^64-1)

theorem upper_sound {e : State} {ν : Nat → X} {es : List SymEdge} (h : ∀ d ∈ es, d.holds (env e ν)) (i : Sym) :
    (env e ν i).toNat ≤ upper es i := by
  have go : ∀ (ms : List (Sym × Nat)) (b : Nat), (∀ m ∈ ms, (env e ν i).toNat + m.2 ≤ (env e ν m.1).toNat) →
      (env e ν i).toNat ≤ b →
      (env e ν i).toNat ≤ ms.foldl (fun b m => min b ((cval m.1).getD (kindCap m.1) - m.2)) b := by
    intro ms
    induction ms with
    | nil => intro b _ hb; exact hb
    | cons m ms ih =>
      intro b h hb
      refine ih _ (fun m hm => h m (List.mem_cons_of_mem _ hm)) ?_
      have hm := h m List.mem_cons_self
      have cap := kindCap_sound e ν m.1
      refine Nat.le_min.mpr ⟨hb,Nat.le_sub_of_add_le (Nat.le_trans hm ?_)⟩
      cases hc : cval m.1 with
      | none => exact cap
      | some c => exact Nat.le_of_eq (cval_sound e ν hc)
  exact go _ _ (reach_sound h i) (by have := (env e ν i).isLt; omega)

def CmpDen (ρ : Sym → X) (f : NZCV) : Option (Sym × X × Sym) → Prop
  | none => True
  | some (i,k,l) => f = flags .w64 false (ρ i + k) (ρ l)

/-- Exact arithmetic retained until a consumer needs a symbolic name. -/
inductive Derived where
  | minimum | mask | quotient | remainder
  deriving DecidableEq

def Derived.den (x y z : X) : Derived → Prop
  | .minimum => x.toNat = min y.toNat z.toNat
  | .mask => x = y &&& z
  | .quotient => x = y / z
  | .remainder => x.toNat = y.toNat % z.toNat

inductive Value where
  | top
  | signedWord
  | ref (id : Sym)
  | lit (v : X)
  | plus (id : Sym) (k : X)
  | addr (base low index : Sym) (stride disp : Nat)
  | localAddr (depth : Nat) (index : Sym) (shift disp : Nat)
  | page (name : String)
  | dataAddr (name : String) (index : Sym) (shift disp : Nat)
  | test (cmp : Option (Sym × X × Sym)) (c : Arm64Cond)
  | bits (iv : Interval) (tn : Tnum)
  | derived (op : Derived) (i j : Sym)
  | codeBase (basePc : Nat)
  | codeEntry (basePc : Nat) (index : Sym)
  deriving DecidableEq

def Value.den (im : Image) (ρ : Sym → X) (x : X) : Value → Prop
  | .top => True
  | .signedWord => x = extend x .sxtw
  | .ref i => x = ρ i
  | .lit v => x = v
  | .plus i k => x = ρ i + k
  | .addr b l i k d => x = ρ b + (ρ l + ρ i) * BitVec.ofNat 64 k + BitVec.ofNat 64 d
  | .localAddr depth i k d => x = ρ .sp - BitVec.ofNat 64 depth + (ρ i <<< k) + BitVec.ofNat 64 d
  | .page name => ∃ v, im.resolve name = some v ∧ x = v &&& 0xfffffffffffff000
  | .dataAddr name i k d => ∃ v, im.resolve name = some v ∧ x = v + (ρ i <<< k) + BitVec.ofNat 64 d
  | .test cmp c => ∃ f, CmpDen ρ f cmp ∧ x = if f.holds c then 1 else 0
  | .bits iv tn => iv.contains x ∧ tn.contains x
  | .derived op i j => op.den x (ρ i) (ρ j)
  | .codeBase basePc => x.toNat = im.base + 4 * basePc
  | .codeEntry basePc i => x = BitVec.ofNat 64 (im.base + 4 * basePc) + (ρ i <<< 2) ∧ im.base + 4 * basePc < 2^64

def cmpFree (g : Nat) : Option (Sym × X × Sym) → Bool
  | none => true
  | some (i,_,l) => !uses g i && !uses g l

/-- A value whose symbols do not mention ghost `g`. -/
def Value.free (g : Nat) : Value → Bool
  | .ref i | .plus i _ | .dataAddr _ i _ _ | .codeEntry _ i => !uses g i
  | .localAddr _ i _ _ => !uses g i
  | .addr b l i _ _ => !uses g b && !uses g l && !uses g i
  | .test cmp _ => cmpFree g cmp
  | .derived _ i j => !uses g i && !uses g j
  | .top | .signedWord | .lit _ | .page _ | .codeBase _ | .bits .. => true

theorem cmp_upd {e : State} {ν : Nat → X} {g f cmp} (h : cmpFree g cmp = true) (x : X)
    (hc : CmpDen (env e ν) f cmp) : CmpDen (env e (upd ν g x)) f cmp := by
  cases cmp with
  | none => trivial
  | some c =>
    simp only [cmpFree,Bool.and_eq_true,Bool.not_eq_true'] at h
    simpa only [CmpDen,env_upd e ν h.1,env_upd e ν h.2] using hc

theorem den_upd {im : Image} {e : State} {ν : Nat → X} {g : Nat} {v : Value} {y : X}
    (h : v.free g = true) (x : X) (hv : v.den im (env e ν) y) : v.den im (env e (upd ν g x)) y := by
  cases v <;> simp only [Value.free,Bool.and_eq_true,Bool.not_eq_true'] at h <;> try exact hv
  · simpa only [Value.den,env_upd e ν h] using hv
  · simpa only [Value.den,env_upd e ν h] using hv
  · simpa only [Value.den,env_upd e ν h.1.1,env_upd e ν h.1.2,env_upd e ν h.2] using hv
  · simpa only [Value.den,env_sp,env_upd e ν h] using hv
  · simpa only [Value.den,env_upd e ν h] using hv
  · obtain ⟨f,hf,eq⟩ := hv
    exact ⟨f,cmp_upd h x hf,eq⟩
  · simpa only [Value.den,env_upd e ν h.1,env_upd e ν h.2] using hv
  · simpa only [Value.den,env_upd e ν h] using hv

/-- Syntactic entry count of a dense ARM64 jump table ending at `br n` at `pc`.
    Recognizes `cmp/cmpImm; b.hs; adr n, .+12; add n, n, idx, lsl #2; br n`
    followed by `N` contiguous trampoline branches (`1 ≤ N ≤ 4096`). -/
def tableSize (code : Array Arm64Insn) (pc : Nat) (n : Arm64Reg) : Option Nat := do
  guard (pc ≥ 4)
  let some (.adr d delta) := code[pc - 2]? | none
  guard (d == n && delta == 12)
  let some (.addShift .w64 d' n' idx shift) := code[pc - 1]? | none
  guard (d' == n && n' == n && shift == 2)
  let some (.bCond .hs _) := code[pc - 3]? | none
  let N ← match code[pc - 4]? with
    | some (.cmpImm .w64 idx' k) =>
      if idx' == idx then some k.toNat else none
    | some (.cmp .w64 idx' lim) =>
      if idx' == idx && pc ≥ 5 then
        match code[pc - 5]? with
        | some (.movz .w64 lim' k hw) =>
          if lim' == lim && hw == 0 then some k.toNat else none
        | _ => none
      else none
    | _ => none
  guard (0 < N && N ≤ 4096 && pc + N < code.size)
  return N

/-- `init` is a bit mask over bytes at SP, and `mem` maps the SP offset of an
    eight-byte frame slot to the word stored there. -/
structure Abs where
  reg : R → Value := fun r => .ref r.entryId
  cmp : Option (Sym × X × Sym) := none
  edges : List SymEdge := []
  pairs : List (R × R) := []
  locals : Nat := 0
  init : Nat := 0
  mem : List (Nat × Value) := []

def Abs.depth (a : Abs) : Nat := a.locals + a.pairs.length * 16

def Saved (e : State) (bytes : Nat → UInt8) (pos : Nat) : List (R × R) → Prop
  | [] => True
  | (a,b) :: tail => loadBytes bytes pos 16 = e.read b ++ e.read a ∧ Saved e bytes (pos+16) tail

/-- With no interference every read-only byte is preserved. Shared bytes
    are identified by physical address, including through immutable aliases. -/
def ReadOnly (im : Image) (e : State) (bytes : Nat → UInt8)
    (shared : Nat → Bool := fun _ => false) : Prop :=
  ∀ r ∈ im.regions, r.writable = false → ∀ i, r.base.toNat ≤ i → i < r.base.toNat + r.len →
    shared i = false → bytes i = e.bytes i

def Caller (im : Image) (e s : State) : Prop :=
  ∀ i, e.sp.toNat ≤ i → i < im.stackHi →
    s.bytes i = e.bytes i ∧ (e.initialized i = true → s.initialized i = true)

structure Holds (im : Image) (e : State) (ν : Nat → X) (a : Abs) (s : State) : Prop where
  reg : ∀ r, r ≠ .sp → Value.den im (env e ν) (s.read r) (a.reg r)
  cmp : CmpDen (env e ν) s.nzcv a.cmp
  edges : ∀ d ∈ a.edges, d.holds (env e ν)
  stack : stackOK im s
  depth : s.sp.toNat + a.locals + a.pairs.length * 16 = e.sp.toNat
  saved : Saved e s.bytes (s.sp.toNat + a.locals) a.pairs
  ro : ReadOnly im e s.bytes im.shared
  platform : s.x .x18 = e.x .x18
  init : ∀ i, a.init.testBit i = true → s.initialized (s.sp.toNat+i) = true
  caller : Caller im e s
  vec : ∀ r ∈ savedV, (s.v r).truncate 64 = (e.v r).truncate 64
  mem : ∀ m ∈ a.mem, m.1 + 8 ≤ a.locals ∧ Value.den im (env e ν) (word s.bytes (s.sp.toNat+m.1)) m.2

variable {p : Arm64Policy} {im : Image} {e s : State} {ν : Nat → X} {a : Abs}

theorem initial (he : Entry p im e) : Holds im e ν {} e where
  reg r hr := (env_entry e ν r hr).symm
  cmp := trivial
  edges := by simp
  stack := he.stack
  depth := by simp
  saved := trivial
  ro _ _ _ _ _ _ _ := rfl
  platform := rfl
  init := by simp
  caller _ _ _ := ⟨rfl,id⟩
  vec _ _ := rfl
  mem := by simp

theorem Holds.atPc (h : Holds im e ν a s) (pc : Nat) : Holds im e ν a {s with pc} := {h with}

def put (a : Abs) (d : R) (v : Value) : Option Abs :=
  if d = .sp ∨ d = .x18 then none else
  if d = .xzr then some a else some {a with reg := fun r => if r = d then v else a.reg r}

theorem Holds.putX {d : R} {x : X} {v : Value} {b : Abs}
    (h : Holds im e ν a s) (hv : v.den im (env e ν) x) (ok : put a d v = some b) :
    Holds im e ν b (s.put d x) := by
  unfold put at ok
  split at ok
  · contradiction
  split at ok <;> simp only [Option.some.injEq] at ok
  · subst d b
    simpa [State.put]
  · rename_i hd hz
    simp at hd
    subst b
    simp [State.put, hd.1, hz]
    refine {h with reg := ?_, platform := ?_}
    · intro r hr
      by_cases eq : r = d
      · subst r
        simpa [State.read, hr, hz]
      · simpa [State.read, hr, eq] using h.reg r hr
    · simp [Ne.symm hd.2, h.platform]

end MallowCert.Arm64
