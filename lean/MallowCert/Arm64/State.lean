import MallowCert.Arm64Machine
import MallowCert.Core.Caps
import MallowCert.Core.ConstTime

namespace MallowCert.Arm64

/-- Use the same physical separation predicate as the x86 model. -/
def MemWF (im : Image) : Prop :=
  im.stackLo ≤ im.stackHi ∧ im.stackHi < 2^64 ∧
  im.regions.Pairwise Region.separated ∧
  ∀ r ∈ im.regions, r.base.toNat + r.len < 2^64 ∧
    (r.base.toNat + r.len ≤ im.stackLo ∨ im.stackHi ≤ r.base.toNat)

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
      p + size ≤ r.base.toNat + r.len ∧ (write = true → r.writable = true ∧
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
def savedV : List Arm64VReg := [.v8,.v9,.v10,.v11,.v12,.v13,.v14,.v15]

/-- AAPCS64 preserves only the low halves of v8..v15. x18 is reserved
    for the platform on Darwin and may not be borrowed even temporarily. -/
def Preserved (entry s : State) : Prop :=
  s.sp = entry.sp ∧ s.x .x30 = entry.x .x30 ∧
  (∀ r ∈ savedX, s.x r = entry.x r) ∧
  (∀ r ∈ savedV, (s.v r).truncate 64 = (entry.v r).truncate 64)

instance (entry s : State) : Decidable (Preserved entry s) := by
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

/-! Symbols. An atom is an entry register 0..30, zero 32, the entry SP 33, the
    caller stack word at byte offset a-64 for 64 ≤ a < 1024, or a ghost bound
    by the checker. An ID packs an atom and a kind: 0 full, 1 u32, 2 byte,
    3 u16, 4 the constant a, 5 the difference of two IDs, 6 the zero-extended W sum of two IDs,
    7 the sign-extended W register. -/
def ghost0 : Nat := 1024
def diffBase : Nat := 2^32
def constId (n : Nat) : Nat := 8*n+4
def diffId (hi lo : Nat) : Nat := 8*(hi*diffBase+lo)+5
def sumId (i j : Nat) : Nat := 8*(i*diffBase+j)+6

/-- Caller stack arguments are read as little endian words. -/
def word (bytes : Nat → UInt8) (p : Nat) : X := (loadBytes bytes p 8).truncate 64

def atom (e : State) (ν : Nat → X) (a : Nat) : X :=
  if a < 31 then e.read (regs[a]?.getD .xzr) else
  if a = 32 then 0 else if a = 33 then e.sp else
  if 64 ≤ a ∧ a < ghost0 then word e.bytes (e.sp.toNat + (a-64)) else ν a

def kindMask (k : Nat) : X :=
  if k = 1 then 0xffffffff else if k = 2 then 255 else if k = 3 then 65535 else BitVec.allOnes 64

def plain (e : State) (ν : Nat → X) (i : Nat) : X :=
  if i%8 = 4 then BitVec.ofNat 64 (i/8) else
  if i%8 = 7 then extend (atom e ν (i/8)) .sxtw else atom e ν (i/8) &&& kindMask (i%8)

def env (e : State) (ν : Nat → X) (i : Nat) : X :=
  if i%8 = 5 then plain e ν (i/8/diffBase) - plain e ν (i/8%diffBase) else
  if i%8 = 6 then clip .w32 (plain e ν (i/8/diffBase) + plain e ν (i/8%diffBase)) else plain e ν i

theorem env_atom (e : State) (ν : Nat → X) (a : Nat) : env e ν (8*a) = atom e ν a := by
  have all (x : X) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  simp [env,plain,kindMask,all]

theorem env_kind (e : State) (ν : Nat → X) {i k : Nat} (hi : i%8 = 0) (hk : k < 4) :
    env e ν (i+k) = env e ν i &&& kindMask k := by
  have all (x : X) : x &&& kindMask 0 = x := BitVec.and_allOnes
  simp [env,plain,show (i+k)%8 = k by omega,show (i+k)/8 = i/8 by omega,hi,all,
    show k ≠ 4 by omega,show k ≠ 5 by omega,show k ≠ 6 by omega,show k ≠ 7 by omega]

theorem env_sxtw (e : State) (ν : Nat → X) {i : Nat} (hi : i%8 = 0) :
    env e ν (i+7) = extend (env e ν i) .sxtw := by
  have all (x : X) : x &&& kindMask 0 = x := BitVec.and_allOnes
  simp [env,plain,show (i+7)%8 = 7 by omega,show (i+7)/8 = i/8 by omega,hi,all]

/-- A sign-extended word lies in one of two disjoint X intervals. -/
theorem sxtw_range {e : State} {ν : Nat → X} {i : Nat} (hi : i%8 = 7) :
    (env e ν i).toNat < 2^31 ∨ 2^64 - 2^31 ≤ (env e ν i).toNat := by
  let y := (atom e ν (i/8)).truncate 32
  have eq : env e ν i = y.signExtend 64 := by simp [env,plain,hi]; rfl
  rw [eq,BitVec.toNat_signExtend,BitVec.toNat_setWidth,BitVec.msb_eq_decide]
  have := y.isLt
  simp only [decide_eq_true_eq,Nat.mod_eq_of_lt (show y.toNat < 2^64 by omega)]
  split <;> omega

def nonnegCap (i : Nat) := if i%8 = 7 then 2^31-1 else 2^63-1
def negativeFloor (i : Nat) := if i%8 = 7 then 2^64-2^31 else 2^63

theorem nonnegCap_sound {e : State} {ν : Nat → X} {i : Nat}
    (h : (env e ν i).toNat < 2^63) : (env e ν i).toNat ≤ nonnegCap i := by
  unfold nonnegCap
  split
  · have := sxtw_range (e := e) (ν := ν) (i := i) (by assumption); omega
  · omega

theorem negativeFloor_sound {e : State} {ν : Nat → X} {i : Nat}
    (h : 2^63 ≤ (env e ν i).toNat) : negativeFloor i ≤ (env e ν i).toNat := by
  unfold negativeFloor
  split
  · have := sxtw_range (e := e) (ν := ν) (i := i) (by assumption); omega
  · omega

theorem env_const (e : State) (ν : Nat → X) (n : Nat) :
    env e ν (constId n) = BitVec.ofNat 64 n := by
  simp [env,plain,constId,show (8*n+4)%8 = 4 by omega,show (8*n+4)/8 = n by omega]

theorem env_zero (e : State) (ν : Nat → X) : env e ν 256 = 0#64 := by
  rw [show 256 = 8*32 from rfl,env_atom]; rfl

theorem env_sp (e : State) (ν : Nat → X) : env e ν 264 = e.sp := by
  rw [show 264 = 8*33 from rfl,env_atom]; rfl

theorem env_plain_diff {hi lo : Nat} (hh : hi%8 < 5) (hl : lo%8 < 5 ∨ lo%8 = 7) (hb : lo < diffBase) (e : State) (ν : Nat → X) :
    env e ν (diffId hi lo) = env e ν hi - env e ν lo := by
  unfold diffBase at hb
  have a : (8*(hi*2^32+lo)+5)%8 = 5 := by omega
  have b : (8*(hi*2^32+lo)+5)/8/2^32 = hi := by omega
  have c : (8*(hi*2^32+lo)+5)/8%2^32 = lo := by omega
  unfold diffId diffBase env
  simp only [diffBase,a,b,c,show hi%8 ≠ 5 by omega,show lo%8 ≠ 5 by omega,
    show hi%8 ≠ 6 by omega,show lo%8 ≠ 6 by omega,ite_true,ite_false]

theorem env_diff {hi lo : Nat} (hh : hi%8 < 5) (hl : lo%8 < 5) (hb : lo < diffBase) (e : State) (ν : Nat → X) :
    env e ν (diffId hi lo) = env e ν hi - env e ν lo :=
  env_plain_diff hh (.inl hl) hb e ν

theorem env_sum {i j : Nat} (hi : i%8 < 5) (hj : j%8 < 5) (hb : j < diffBase) (e : State) (ν : Nat → X) :
    env e ν (sumId i j) = clip .w32 (env e ν i + env e ν j) := by
  unfold diffBase at hb
  unfold sumId diffBase env
  simp [diffBase, show (8*(i*2^32+j)+6)%8 = 6 by omega,
    show (8*(i*2^32+j)+6)/8/2^32 = i by omega, show (8*(i*2^32+j)+6)/8%2^32 = j by omega,
    show i%8 ≠ 5 by omega,show j%8 ≠ 5 by omega,show i%8 ≠ 6 by omega,show j%8 ≠ 6 by omega]

/-- Rebind one ghost. IDs that do not mention it keep their value. -/
def upd (ν : Nat → X) (g : Nat) (x : X) : Nat → X := fun a => if a = g then x else ν a

def uses (g i : Nat) : Bool :=
  if i%8 = 5 ∨ i%8 = 6 then i/8/diffBase/8 == g || i/8%diffBase/8 == g else i%8 != 4 && i/8 == g

theorem atom_upd (e : State) (ν : Nat → X) {g a : Nat} (ne : a ≠ g) (x : X) :
    atom e (upd ν g x) a = atom e ν a := by
  simp [atom,upd,ne]

theorem env_upd (e : State) (ν : Nat → X) {g i : Nat} (h : uses g i = false) (x : X) :
    env e (upd ν g x) i = env e ν i := by
  unfold uses at h
  unfold env plain
  split at h
  · rename_i hk
    simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne] at h
    rcases hk with hk | hk <;> simp [hk,atom_upd e ν h.1,atom_upd e ν h.2]
  · rename_i hk
    simp only [not_or] at hk
    simp only [hk.1,hk.2,ite_false]
    split
    · rfl
    · rename_i hc
      rw [atom_upd e ν (by simpa [hc] using h)]

theorem env_ghost (e : State) (ν : Nat → X) {g : Nat} (h : ghost0 ≤ g) (x : X) :
    env e (upd ν g x) (8*g) = x := by
  unfold ghost0 at h
  rw [env_atom]
  simp [atom,upd,ghost0,show ¬g < 31 by omega,show g ≠ 32 by omega,show g ≠ 33 by omega,
    show ¬g < 1024 by omega]

/-- Where the ABI places one word of an argument at entry. -/
inductive Loc where
  | reg (r : R)
  | stack (off : Nat)
  deriving DecidableEq

def Arm64Reg.entryId (r : R) : Nat := 8*(if r = .xzr then 32 else r.code.toNat)

def Loc.id : Loc → Nat
  | .reg r => r.entryId
  | .stack off => 8*(64+off)

def Loc.ok : Loc → Prop
  | .reg r => r ≠ .sp
  | .stack off => off < 960

instance (l : Loc) : Decidable l.ok := by cases l <;> (unfold Loc.ok; infer_instance)

def Loc.read (e : State) : Loc → X
  | .reg r => e.read r
  | .stack off => word e.bytes (e.sp.toNat+off)

theorem env_entry (e : State) (ν : Nat → X) (r : R) (h : r ≠ .sp) :
    env e ν r.entryId = e.read r := by
  rw [Arm64Reg.entryId,env_atom]
  cases r <;> first | rfl | contradiction

theorem env_loc (e : State) (ν : Nat → X) {l : Loc} (h : l.ok) : env e ν l.id = l.read e := by
  cases l with
  | reg r => exact env_entry e ν r h
  | stack off =>
    unfold Loc.ok at h
    rw [Loc.id,env_atom]
    simp [atom,ghost0,Loc.read,show ¬64+off < 31 by omega,show 64+off ≠ 32 by omega,
      show 64+off ≠ 33 by omega,show 64+off < 1024 by omega]

structure Slice where
  base : Loc
  count : Loc
  stride : Nat
  write : Bool
  volatile : Bool := false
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
  name : String
  exported : Bool
  stackBytes : Nat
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
  targets : List ProcGrant := []
  start : Nat := 0
  stop : Nat := 0
  name : String := ""
  stackBytes : Nat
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
  {name := q.name, start := q.start, stop := q.stop, stackBytes := q.stackBytes,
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
      (l.write = true → r.writable = true ∧ r.fields = [])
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
def reachGo (es : List DiffEdge) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, best => best
  | n+1, best =>
    let next := relaxStep es best
    if next.length == best.length then best else reachGo es n next

def reach (es : List DiffEdge) (l : Nat) : List (Nat × Nat) := reachGo es 16 [(l,0)]

theorem reach_sound {ρ : Nat → X} {es : List DiffEdge} (h : ∀ d ∈ es, d.holds ρ) (l : Nat) :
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
      · exact ih _ (relaxStep_sound ρ l es h best hb)
  exact go 16 _ (by simp)

def cval (i : Nat) : Option Nat :=
  if i%8 = 4 then some (i/8 % 2^64) else if i = 256 then some 0 else none

theorem cval_sound (e : State) (ν : Nat → X) {i n : Nat} (h : cval i = some n) : (env e ν i).toNat = n := by
  unfold cval at h
  split at h
  · rename_i hi
    simp at h
    simp [env,plain,hi,h]
  · split at h
    · rename_i hi
      subst i
      simp at h
      rw [env_zero,← h]; rfl
    · contradiction

/-- A constant below an ID, from its own value or a direct edge. -/
def lower (es : List DiffEdge) (r : Nat) : Nat :=
  es.foldl (fun b d => match cval d.lhs with
    | some c => if d.rhs = r then max b (c+d.offset) else b
    | none => b) ((cval r).getD 0)

theorem lower_sound {e : State} {ν : Nat → X} {es : List DiffEdge} (h : ∀ d ∈ es, d.holds (env e ν)) (r : Nat) :
    lower es r ≤ (env e ν r).toNat := by
  have go : ∀ (es : List DiffEdge) (b : Nat), (∀ d ∈ es, d.holds (env e ν)) → b ≤ (env e ν r).toNat →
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
      unfold DiffEdge.holds at hd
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
def proveVia (es : List DiffEdge) (l r n : Nat) : Bool :=
  let low := lower es r
  (reach es l).any fun m => (m.1 == r && n ≤ m.2) || match cval m.1 with
    | some c => c + n ≤ low + m.2
    | none => false

/-- A constant may also start from any bound that begins with a constant. -/
def prove (es : List DiffEdge) (l r n : Nat) : Bool :=
  proveVia es l r n || match cval l with
    | some c => es.any fun d => match cval d.lhs with
      | some k => d.lhs != l && (reach es d.lhs).any fun m => m.1 == r && c + n ≤ k + m.2
      | none => false
    | none => false

theorem proveVia_sound {e : State} {ν : Nat → X} {es : List DiffEdge} (h : ∀ d ∈ es, d.holds (env e ν)) {l r n : Nat}
    (ok : proveVia es l r n = true) : (env e ν l).toNat + n ≤ (env e ν r).toNat := by
  simp only [proveVia,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨m,hm,⟨rfl,le⟩ | ok⟩ := ok
  · have := reach_sound h l m hm; omega
  · have := reach_sound h l m hm
    have low := lower_sound h r
    split at ok
    · rename_i c hc
      have := cval_sound e ν hc
      simp at ok
      omega
    · contradiction

theorem prove_sound {e : State} {ν : Nat → X} {es : List DiffEdge} (h : ∀ d ∈ es, d.holds (env e ν)) {l r n : Nat}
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

def kindCap (i : Nat) : Nat :=
  if i%8 = 1 ∨ i%8 = 6 then 2^32-1 else if i%8 = 2 then 255 else if i%8 = 3 then 65535 else 2^64-1

theorem kindCap_sound (e : State) (ν : Nat → X) (i : Nat) : (env e ν i).toNat ≤ kindCap i := by
  unfold kindCap
  split
  · rename_i h; rcases h with h | h <;> simp [env,plain,h,kindMask,clip] <;> exact Nat.and_le_right
  split
  · rename_i h; simp only [env,plain,h,kindMask]; simp; exact Nat.and_le_right
  split
  · rename_i h; simp only [env,plain,h,kindMask]; simp; exact Nat.and_le_right
  · have := (env e ν i).isLt; omega

/-- Greatest value an ID can take, from its kind, constants and edges. -/
def upper (es : List DiffEdge) (i : Nat) : Nat :=
  (reach es i).foldl (fun b m => min b ((cval m.1).getD (kindCap m.1) - m.2)) (2^64-1)

theorem upper_sound {e : State} {ν : Nat → X} {es : List DiffEdge} (h : ∀ d ∈ es, d.holds (env e ν)) (i : Nat) :
    (env e ν i).toNat ≤ upper es i := by
  have go : ∀ (ms : List (Nat × Nat)) (b : Nat), (∀ m ∈ ms, (env e ν i).toNat + m.2 ≤ (env e ν m.1).toNat) →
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

def CmpDen (ρ : Nat → X) (f : NZCV) : Option (Nat × X × Nat) → Prop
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
  | ref (id : Nat)
  | lit (v : X)
  | plus (id : Nat) (k : X)
  | addr (base low index stride disp : Nat)
  | localAddr (depth index shift disp : Nat)
  | page (name : String)
  | dataAddr (name : String) (index shift disp : Nat)
  | test (cmp : Option (Nat × X × Nat)) (c : Arm64Cond)
  | bits (iv : Interval) (tn : Tnum)
  | derived (op : Derived) (i j : Nat)
  deriving DecidableEq

def Value.den (im : Image) (ρ : Nat → X) (x : X) : Value → Prop
  | .top => True
  | .signedWord => x = extend x .sxtw
  | .ref i => x = ρ i
  | .lit v => x = v
  | .plus i k => x = ρ i + k
  | .addr b l i k d => x = ρ b + (ρ l + ρ i) * BitVec.ofNat 64 k + BitVec.ofNat 64 d
  | .localAddr depth i k d => x = ρ 264 - BitVec.ofNat 64 depth + (ρ i <<< k) + BitVec.ofNat 64 d
  | .page name => ∃ v, im.resolve name = some v ∧ x = v &&& 0xfffffffffffff000
  | .dataAddr name i k d => ∃ v, im.resolve name = some v ∧ x = v + (ρ i <<< k) + BitVec.ofNat 64 d
  | .test cmp c => ∃ f, CmpDen ρ f cmp ∧ x = if f.holds c then 1 else 0
  | .bits iv tn => iv.contains x ∧ tn.contains x
  | .derived op i j => op.den x (ρ i) (ρ j)

def cmpFree (g : Nat) : Option (Nat × X × Nat) → Bool
  | none => true
  | some (i,_,l) => !uses g i && !uses g l

/-- A value whose symbols do not mention ghost `g`. -/
def Value.free (g : Nat) : Value → Bool
  | .ref i | .plus i _ | .dataAddr _ i _ _ => !uses g i
  | .localAddr _ i _ _ => !uses g i && !uses g 264
  | .addr b l i _ _ => !uses g b && !uses g l && !uses g i
  | .test cmp _ => cmpFree g cmp
  | .derived _ i j => !uses g i && !uses g j
  | .top | .signedWord | .lit _ | .page _ | .bits .. => true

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
  · simpa only [Value.den,env_upd e ν h.1,env_upd e ν h.2] using hv
  · simpa only [Value.den,env_upd e ν h] using hv
  · obtain ⟨f,hf,eq⟩ := hv
    exact ⟨f,cmp_upd h x hf,eq⟩
  · simpa only [Value.den,env_upd e ν h.1,env_upd e ν h.2] using hv

/-- `init` is a bit mask over bytes at SP, and `mem` maps the SP offset of an
    eight-byte frame slot to the word stored there. -/
structure Abs where
  reg : R → Value := fun r => .ref r.entryId
  cmp : Option (Nat × X × Nat) := none
  edges : List DiffEdge := []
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
