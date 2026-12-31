import MallowCert.Arm64Machine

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
    3 u16, 4 the constant a, 5 the difference of two IDs. -/
def ghost0 : Nat := 1024
def diffBase : Nat := 2^32
def constId (n : Nat) : Nat := 8*n+4
def diffId (hi lo : Nat) : Nat := 8*(hi*diffBase+lo)+5

/-- Caller stack arguments are read as little endian words. -/
def word (bytes : Nat → UInt8) (p : Nat) : X := (loadBytes bytes p 8).truncate 64

def atom (e : State) (ν : Nat → X) (a : Nat) : X :=
  if a < 31 then e.read (regs[a]?.getD .xzr) else
  if a = 32 then 0 else if a = 33 then e.sp else
  if 64 ≤ a ∧ a < ghost0 then word e.bytes (e.sp.toNat + (a-64)) else ν a

def kindMask (k : Nat) : X :=
  if k = 1 then 0xffffffff else if k = 2 then 255 else if k = 3 then 65535 else BitVec.allOnes 64

def plain (e : State) (ν : Nat → X) (i : Nat) : X :=
  if i%8 = 4 then BitVec.ofNat 64 (i/8) else atom e ν (i/8) &&& kindMask (i%8)

def env (e : State) (ν : Nat → X) (i : Nat) : X :=
  if i%8 = 5 then plain e ν (i/8/diffBase) - plain e ν (i/8%diffBase) else plain e ν i

theorem env_atom (e : State) (ν : Nat → X) (a : Nat) : env e ν (8*a) = atom e ν a := by
  have all (x : X) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  simp [env,plain,kindMask,all]

theorem env_kind (e : State) (ν : Nat → X) {i k : Nat} (hi : i%8 = 0) (hk : k < 4) :
    env e ν (i+k) = env e ν i &&& kindMask k := by
  have all (x : X) : x &&& kindMask 0 = x := BitVec.and_allOnes
  simp [env,plain,show (i+k)%8 = k by omega,show (i+k)/8 = i/8 by omega,hi,all,
    show k ≠ 4 by omega,show k ≠ 5 by omega]

theorem env_const (e : State) (ν : Nat → X) (n : Nat) :
    env e ν (constId n) = BitVec.ofNat 64 n := by
  simp [env,plain,constId,show (8*n+4)%8 = 4 by omega,show (8*n+4)/8 = n by omega]

theorem env_zero (e : State) (ν : Nat → X) : env e ν 256 = 0#64 := by
  rw [show 256 = 8*32 from rfl,env_atom]; rfl

theorem env_sp (e : State) (ν : Nat → X) : env e ν 264 = e.sp := by
  rw [show 264 = 8*33 from rfl,env_atom]; rfl

theorem env_diff {hi lo : Nat} (hh : hi%8 ≠ 5) (hl : lo%8 ≠ 5) (hb : lo < diffBase) (e : State) (ν : Nat → X) :
    env e ν (diffId hi lo) = env e ν hi - env e ν lo := by
  unfold diffBase at hb
  have a : (8*(hi*2^32+lo)+5)%8 = 5 := by omega
  have b : (8*(hi*2^32+lo)+5)/8/2^32 = hi := by omega
  have c : (8*(hi*2^32+lo)+5)/8%2^32 = lo := by omega
  unfold diffId diffBase env
  simp only [diffBase,a,b,c,hh,hl,ite_true,ite_false]

/-- Rebind one ghost. IDs that do not mention it keep their value. -/
def upd (ν : Nat → X) (g : Nat) (x : X) : Nat → X := fun a => if a = g then x else ν a

def uses (g i : Nat) : Bool :=
  if i%8 = 5 then i/8/diffBase/8 == g || i/8%diffBase/8 == g else i%8 != 4 && i/8 == g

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
    simp only [hk,ite_true,atom_upd e ν h.1,atom_upd e ν h.2]
  · rename_i hk
    simp only [hk,ite_false]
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
  deriving DecidableEq

/-- `args` lists the initialized caller stack arguments as byte offsets from
    the entry SP and natural widths. ELF pads each to eight bytes, while
    Darwin packs them, so the checker assumes no alignment here. -/
structure ProcGrant where
  name : String
  exported : Bool
  stackBytes : Nat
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
  slices : List Slice := []
  ptrs : List PtrGrant := []
  args : List (Nat × Nat) := []
  arrays : List (Nat × Nat) := []
  globals : List DataGrant := []
  bounds : Nat → Interval × Tnum := fun _ => (.full, .unknown)

def Arm64Policy.forProc (p : Arm64Policy) (q : ProcGrant) : Arm64Policy :=
  {name := q.name, start := q.start, stop := q.stop, stackBytes := q.stackBytes,
   slices := q.slices, ptrs := q.ptrs, args := q.args, arrays := q.arrays, globals := p.globals, targets := p.targets}

def handles (ss : List Slice) (ps : List PtrGrant) : List (Loc × Bool) :=
  ss.map (fun l => (l.base,l.write)) ++ ps.map (fun l => (l.base,l.write))

/-- The ABI contract is independent of the untrusted certificate. Slice
    lengths count elements. The signed object-size bound permits proving
    small positive index increments cannot wrap after a bounds check. -/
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
      r.writable = l.write ∧ (l.write = true → r.fields = [])

  args : ∀ arg ∈ p.args, e.sp.toNat + arg.1 + arg.2 ≤ im.stackHi ∧
    ∀ i < arg.2, e.initialized (e.sp.toNat + arg.1 + i) = true
  ptrs : ∀ l ∈ p.ptrs, l.base.ok ∧
    ∃ r ∈ im.regions, r.base = l.base.read e ∧ r.len = l.size ∧
      r.alive = true ∧ r.inFlight = false ∧
      r.writable = l.write ∧ (l.write = true → r.fields = [])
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
  if i%8 = 1 then 2^32-1 else if i%8 = 2 then 255 else if i%8 = 3 then 65535 else 2^64-1

theorem kindCap_sound (e : State) (ν : Nat → X) (i : Nat) : (env e ν i).toNat ≤ kindCap i := by
  unfold kindCap
  split
  · rename_i h; simp only [env,plain,h,kindMask]; simp; exact Nat.and_le_right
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

inductive Value where
  | top
  | ref (id : Nat)
  | lit (v : X)
  | plus (id : Nat) (k : X)
  | addr (base low index stride disp : Nat)
  | localAddr (depth index shift disp : Nat)
  | page (name : String)
  | dataAddr (name : String) (index shift disp : Nat)
  | test (cmp : Option (Nat × X × Nat)) (c : Arm64Cond)
  | bits (iv : Interval) (tn : Tnum)
  deriving DecidableEq

def Value.den (im : Image) (ρ : Nat → X) (x : X) : Value → Prop
  | .top => True
  | .ref i => x = ρ i
  | .lit v => x = v
  | .plus i k => x = ρ i + k
  | .addr b l i k d => x = ρ b + (ρ l + ρ i) * BitVec.ofNat 64 k + BitVec.ofNat 64 d
  | .localAddr depth i k d => x = ρ 264 - BitVec.ofNat 64 depth + (ρ i <<< k) + BitVec.ofNat 64 d
  | .page name => ∃ v, im.resolve name = some v ∧ x = v &&& 0xfffffffffffff000
  | .dataAddr name i k d => ∃ v, im.resolve name = some v ∧ x = v + (ρ i <<< k) + BitVec.ofNat 64 d
  | .test cmp c => ∃ f, CmpDen ρ f cmp ∧ x = if f.holds c then 1 else 0
  | .bits iv tn => iv.contains x ∧ tn.contains x

def cmpFree (g : Nat) : Option (Nat × X × Nat) → Bool
  | none => true
  | some (i,_,l) => !uses g i && !uses g l

/-- A value whose symbols do not mention ghost `g`. -/
def Value.free (g : Nat) : Value → Bool
  | .ref i | .plus i _ | .dataAddr _ i _ _ => !uses g i
  | .localAddr _ i _ _ => !uses g i && !uses g 264
  | .addr b l i _ _ => !uses g b && !uses g l && !uses g i
  | .test cmp _ => cmpFree g cmp
  | .top | .lit _ | .page _ | .bits .. => true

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

def ReadOnly (im : Image) (e : State) (bytes : Nat → UInt8) : Prop :=
  ∀ r ∈ im.regions, r.writable = false → ∀ i, r.base.toNat ≤ i → i < r.base.toNat + r.len →
    bytes i = e.bytes i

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
  ro : ReadOnly im e s.bytes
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
  ro _ _ _ _ _ _ := rfl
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

theorem Holds.putQ {d : Arm64VReg} {x : Q} (h : Holds im e ν a s) (hd : d ∉ savedV) :
    Holds im e ν a (s.putV d x) := by
  refine {h with vec := ?_}
  intro r hr
  have ne : r ≠ d := by rintro rfl; contradiction
  simpa [State.putV,ne] using h.vec r hr

theorem Saved.same {f g : Nat → UInt8} {pos pairs}
    (h : Saved e f pos pairs) (hg : ∀ i, pos ≤ i → g i = f i) : Saved e g pos pairs := by
  induction pairs generalizing pos with
  | nil => trivial
  | cons ab tail ih =>
    simp only [Saved] at *
    refine ⟨?_, ih h.2 (fun i hi => hg i (by omega))⟩
    rw [← h.1]
    unfold loadBytes
    congr 1
    funext acc i
    rw [hg _ (by omega)]

private theorem byte_cast (x : Q) : BitVec.ofNat 128 x.toNat.toUInt8.toNat = (x.truncate 8).zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate,BitVec.zeroExtend,Nat.toUInt8,UInt8.ofNat, UInt8.toNat]

/-- A little endian load, bit by bit. Narrow loads are truncations of wide ones. -/
theorem load_bit (f : Nat → UInt8) (p : Nat) {n : Nat} (hn : n ≤ 16) (i : Nat) :
    (loadBytes f p n).getLsbD i = (decide (i < 8*n) && (f (p+i/8)).toNat.testBit (i%8)) := by
  induction n with
  | zero => simp [loadBytes]
  | succ n ih =>
    have byte (j : Nat) (hj : 8 ≤ j) : (f (p+n)).toNat.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (f (p+n)).toNat_lt (Nat.pow_le_pow_right (by decide) hj))
    unfold loadBytes at *
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,BitVec.getLsbD_or,ih (by omega)]
    simp only [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ofNat]
    by_cases lt : i < 8*n
    · simp [lt,show i < 8*(n+1) by omega]
    · by_cases ub : i < 8*(n+1)
      · have q : i/8 = n := by omega
        simp [lt,ub,show i < 128 by omega,q,show i-8*n = i%8 by omega,show i%8 < 128 by omega]
      · simp [lt,ub,byte (i-8*n) (by omega)]

theorem store_load (s : State) (pos : Nat) (v : Q) :
    loadBytes (s.store pos 16 v).bytes pos 16 = v := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [load_bit _ _ (by decide)]
  have hb : (s.store pos 16 v).bytes (pos+i/8) = (v >>> (8*(i/8))).toNat.toUInt8 := by
    simp [State.store,show i/8 < 16 by omega]
  have eq := congrArg (fun x : Q => x.getLsbD (i%8)) (byte_cast (v >>> (8*(i/8))))
  simp only [BitVec.getLsbD_ofNat,BitVec.truncate,BitVec.zeroExtend,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight] at eq
  rw [hb]
  simpa [show i < 8*16 by omega,show i%8 < 128 by omega,show i%8 < 8 by omega,show 8*(i/8)+i%8 = i by omega] using eq

theorem word_bit (f : Nat → UInt8) (p i : Nat) :
    (word f p).getLsbD i = (decide (i < 64) && (f (p+i/8)).toNat.testBit (i%8)) := by
  simp only [word,BitVec.truncate,BitVec.getLsbD_setWidth]
  rw [load_bit _ _ (by decide)]
  by_cases h : i < 64 <;> simp [h]

theorem word_same {f g : Nat → UInt8} {p : Nat} (h : ∀ i < 8, g (p+i) = f (p+i)) : word g p = word f p := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [word_bit,word_bit,h _ (by omega)]

theorem word_store (s : State) (pos : Nat) (v : Q) :
    word (s.store pos 8 v).bytes pos = v.truncate 64 := by
  have eq : word (s.store pos 8 v).bytes pos = word (s.store pos 16 v).bytes pos :=
    word_same fun i hi => by simp [State.store,hi,show i < 16 by omega]
  rw [eq]
  have full := store_load s pos v
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  have bit := congrArg (fun x : Q => x.getLsbD i) full
  simp only [load_bit _ _ (show 16 ≤ 16 by decide)] at bit
  rw [word_bit]
  simp only [BitVec.truncate,BitVec.getLsbD_setWidth,← bit]
  simp [hi,show i < 128 by omega]

theorem ro_stack (wf : MemWF im) (h : ReadOnly im e s.bytes)
    {pos n} (lo : im.stackLo ≤ pos) (hi : pos + n ≤ im.stackHi) (v : Q) :
    ReadOnly im e (s.store pos n v).bytes := by
  intro r hr hw i hi₁ hi₂
  have sep := (wf.2.2.2 r hr).2
  simp [State.store, show ¬ (pos ≤ i ∧ i < pos+n) by omega, h r hr hw i hi₁ hi₂]

def pushPair (p : Arm64Policy) (a : Abs) (u v : R) : Option Abs := do
  guard (a.locals = 0 ∧ (a.pairs.length + 1)*16 ≤ p.stackBytes ∧ u ≠ .sp ∧ v ≠ .sp ∧
    a.reg u = .ref u.entryId ∧ a.reg v = .ref v.entryId)
  return {a with init := 0, mem := [], pairs := (u,v) :: a.pairs}

theorem Holds.pristine (h : Holds im e ν a s) {r : R} (hr : r ≠ .sp)
    (hv : a.reg r = .ref r.entryId) : s.read r = e.read r := by
  simpa [hv,Value.den,env_entry e ν r hr] using h.reg r hr

theorem push_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e ν a s)
    {u v b} (ok : pushPair p a u v = some b) :
    im.stackLo + 16 ≤ s.sp.toNat ∧ Holds im e ν b
      (({s with sp := s.sp - 16} : State).store (s.sp.toNat-16) 16 (s.read v ++ s.read u)) := by
  simp [pushPair,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨hl,hs,hu,hv,ru,rv⟩,rfl⟩ := ok
  obtain ⟨_,hi,al⟩ := h.stack
  have dep := h.depth
  have := he.space
  have lo : im.stackLo + 16 ≤ s.sp.toNat := by omega
  have sp : (s.sp - 16).toNat = s.sp.toNat - 16 := by
    rw [BitVec.toNat_sub]; simp; omega
  refine ⟨lo, ?_, h.cmp, h.edges, ?_, ?_, ?_, ?_, h.platform, by simp, ?_, h.vec, by simp⟩
  · intro r hr
    simpa [State.store,State.read,hr] using h.reg r hr
  · simp only [stackOK,State.store,sp]; omega
  · simp only [State.store, sp,List.length_cons]; omega
  · simp only [State.store,sp,hl,Nat.add_zero,Saved]
    constructor
    · rw [h.pristine hu ru,h.pristine hv rv]
      exact store_load s _ _
    · have old := h.saved
      rw [hl,Nat.add_zero] at old
      rw [show s.sp.toNat - 16 + 16 = s.sp.toNat by omega]
      exact old.same fun i hi' => by simp; omega
  · exact ro_stack (s := s) (pos := s.sp.toNat-16) (n := 16) wf h.ro (by omega) (by omega) _

  · intro i hi₁ hi₂
    have old := h.caller i hi₁ hi₂
    simp [State.store,show ¬i < s.sp.toNat - 16 + 16 by omega,old.1]
    exact old.2

def popPair (a : Abs) (u v : R) : Option Abs := do
  guard (a.locals = 0 ∧ a.pairs = (u,v) :: a.pairs.tail ∧ u ≠ .sp ∧ v ≠ .sp)
  let t ← put a u (.ref u.entryId)
  let b ← put t v (.ref v.entryId)
  return {b with init := 0, mem := [], pairs := a.pairs.tail}

theorem put_frame {d v b} (ok : put a d v = some b) :
    b.locals = a.locals ∧ b.pairs = a.pairs ∧ ∀ s x, (State.put s d x).sp = s.sp := by
  unfold put at ok
  split at ok
  · contradiction
  rename_i hd
  simp at hd
  split at ok <;> simp only [Option.some.injEq] at ok <;> subst b <;>
    simp [State.put,hd.1] <;> grind

theorem pop_sound (he : Entry p im e) (h : Holds im e ν a s) {u v b}
    (ok : popPair a u v = some b) :
    s.sp.toNat + 16 ≤ im.stackHi ∧
    let w := s.load s.sp.toNat 16
    Holds im e ν b { (s.put u (w.truncate 64)).put v ((w >>> 64).truncate 64) with sp := s.sp + 16 } := by
  simp [popPair,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨hl,hp,hu,hv⟩, t,ht,b,hb,rfl⟩ := ok
  have old := h.saved
  have dep := h.depth
  rw [hl,Nat.add_zero,hp,Saved] at old
  rw [hl,hp,List.length_cons] at dep
  obtain ⟨lo,_,al⟩ := h.stack
  have hi := he.stack.2.1
  have lim := e.sp.isLt
  have sp : (s.sp + 16).toNat = s.sp.toNat + 16 := by
    rw [BitVec.toNat_add]; simp; omega
  have halves (x y : X) :
      (y ++ x).truncate 64 = x ∧ ((y ++ x) >>> 64).truncate 64 = y := by
    constructor <;> apply BitVec.eq_of_getLsbD_eq_iff.mpr <;> intro i hi <;>
      simp only [BitVec.truncate,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,hi,decide_true,Bool.true_and] <;>
      rw [BitVec.getLsbD_append] <;> simp [hi]
  simp only [State.load,old.1,(halves _ _).1,(halves _ _).2]
  have mid := h.putX (v := .ref u.entryId) (x := e.read u) (env_entry e ν u hu).symm ht
  have fin := mid.putX (v := .ref v.entryId) (x := e.read v) (env_entry e ν v hv).symm hb
  refine ⟨by omega, ?_,fin.cmp,fin.edges,?_,?_,?_,fin.ro,fin.platform,by simp,fin.caller,fin.vec,by simp⟩
  · intro r hr
    simpa [State.read,hr] using fin.reg r hr
  · simp only [stackOK,sp]; omega
  · simp only [sp,(put_frame hb).1,(put_frame ht).1]; omega
  · simp only [sp,(put_frame hb).1,(put_frame ht).1,hl,Nat.add_zero]
    have hs := fin.saved
    rw [(put_frame hb).2.2,(put_frame ht).2.2,(put_frame hb).1,(put_frame ht).1,
        hl,Nat.add_zero,(put_frame hb).2.1,(put_frame ht).2.1,hp,Saved] at hs
    exact hs.2

def adjust (p : Arm64Policy) (a : Abs) (sub : Bool) (n : Nat) : Option Abs := do
  guard (n % 16 = 0 ∧ (if sub then a.locals + n + a.pairs.length*16 ≤ p.stackBytes else n ≤ a.locals))
  return {a with init := 0, mem := [], locals := if sub then a.locals+n else a.locals-n}

theorem adjust_sound (he : Entry p im e) (h : Holds im e ν a s)
    {sub b} {v : X} (ok : adjust p a sub v.toNat = some b) :
    Holds im e ν b {s with sp := if sub then s.sp - v else s.sp + v} := by
  simp [adjust,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨al,lim⟩,rfl⟩ := ok
  obtain ⟨lo,hi,al'⟩ := h.stack
  have dep := h.depth
  have := he.space
  have := e.sp.isLt
  have := he.stack.2.1
  have eq : (if sub then s.sp-v else s.sp+v).toNat +
      (if sub then a.locals+v.toNat else a.locals-v.toNat) = s.sp.toNat+a.locals ∧
      stackOK im {s with sp := if sub then s.sp-v else s.sp+v} := by
    cases sub <;> simp [stackOK,BitVec.toNat_sub,BitVec.toNat_add] at lim ⊢ <;> omega
  refine {h with reg := ?_, stack := eq.2, depth := eq.1 ▸ ?_, saved := ?_, init := by simp, mem := by simp}
  · intro r hr
    simpa [State.read,hr] using h.reg r hr
  · exact h.depth
  · simpa only [eq.1] using h.saved

-- A region write cannot touch an immutable physical alias, even when
-- the region list also contains several overlapping immutable entries.
theorem separated {rs : List Region} {r t : Region}
    (hw : r.writable = true) (ht : t.writable = false)
    (hp : rs.Pairwise Region.separated) (hr : r ∈ rs) (hm : t ∈ rs)
    (nr : 0 < r.len) (nt : 0 < t.len) :
    r.base.toNat + r.len ≤ t.base.toNat ∨ t.base.toNat + t.len ≤ r.base.toNat := by
  induction rs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hr with rfl | hrr <;> rcases List.mem_cons.mp hm with rfl | hmm
    · simp_all
    · exact (head _ hmm (.inl hw)).2 nr nt
    · exact ((head _ hrr (.inr hw)).2 nt nr).symm
    · exact ih tail hrr hmm

/-- What a checked access touches: a fixed SP offset, a range of the current
    frame, or a live region that the stack never overlaps. -/
inductive Place where
  | slot (o : Nat)
  | range (lo hi : Nat)
  | region

def Place.spans (im : Image) (s : State) (pos n : Nat) : Place → Prop
  | .slot o => pos = s.sp.toNat + o ∧ pos + n ≤ im.stackHi
  | .range lo hi => s.sp.toNat + lo ≤ pos ∧ pos + n ≤ s.sp.toNat + hi
  | .region => pos + n ≤ s.sp.toNat ∨ im.stackHi ≤ pos

def Span (im : Image) (a : Abs) (s : State) (pos n : Nat) (wr : Bool) (pl : Place) : Prop :=
  im.access s pos n wr = true ∧ pos+n < 2^64 ∧
  (wr = true → pos+n ≤ s.sp.toNat+a.locals ∨ im.stackHi ≤ pos) ∧ pl.spans im s pos n

def hasInit (a : Abs) (o n : Nat) : Bool := (a.init >>> o) &&& (2^n-1) == 2^n-1

theorem hasInit_sound (h : Holds im e ν a s) {o n : Nat} (ok : hasInit a o n = true) :
    ∀ i < n, s.initialized (s.sp.toNat+o+i) = true := by
  intro i hi
  rw [Nat.add_assoc]
  apply h.init
  have eq := congrArg (Nat.testBit · i) (beq_iff_eq.mp ok)
  simpa [Nat.testBit_and,Nat.testBit_two_pow_sub_one,hi,Nat.testBit_shiftRight] using eq

/-- Forget overlapping slots, then record the new word. -/
def Abs.wrote (a : Abs) (pl : Place) (n : Nat) (v : Value) : Abs :=
  match pl with
  | .slot o => {a with
      init := a.init ||| ((2^n-1) <<< o)
      mem := (if n = 8 ∧ v ≠ .top then [(o,v)] else []) ++ a.mem.filter fun m => m.1+8 ≤ o || o+n ≤ m.1}
  | .range lo hi => {a with mem := a.mem.filter fun m => m.1+8 ≤ lo || hi ≤ m.1}
  | .region => a

theorem Holds.store {pos n v pl} (h : Holds im e ν a s) (wf : MemWF im)
    (he : Entry p im e) (hs : Span im a s pos n true pl) : Holds im e ν {a with mem := []} (s.store pos n v) := by
  obtain ⟨acc,_,sep,_⟩ := hs
  have := h.depth
  have top := he.stack.2.1
  have bound := sep rfl
  refine {h with saved := ?_, ro := ?_, init := ?_, caller := ?_, mem := by simp}
  · rcases bound with l | l
    · exact h.saved.same (fun i hi => by simp [State.store]; omega)
    · have same (pairs : List (R × R)) (start : Nat) (room : start + pairs.length * 16 ≤ pos)
          (old : Saved e s.bytes start pairs) : Saved e (s.store pos n v).bytes start pairs := by
        induction pairs generalizing start with
        | nil => trivial
        | cons head tail ih =>
          simp only [Saved,List.length_cons] at old room ⊢
          refine ⟨?_,ih _ (by omega) old.2⟩
          rw [← old.1]
          unfold loadBytes
          have hb (i : Nat) (hi : i < 16) : (s.store pos n v).bytes (start+i) = s.bytes (start+i) := by
            simp [State.store,show ¬pos ≤ start+i by omega]
          rw [show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by decide]
          simp only [List.foldl_cons,List.foldl_nil]
          simp (disch := decide) only [hb]
      exact same a.pairs (s.sp.toNat+a.locals) (by omega) h.saved
  · rcases access_sound h.stack acc with ⟨lo,lb,ub⟩ | ⟨r,hr,_,_,lb,ub,hw⟩
    · exact ro_stack (s := s) wf h.ro (Nat.le_trans lo lb) ub v
    · intro t ht wt i il iu
      have miss : ¬ (pos ≤ i ∧ i < pos+n) := by
        intro hit
        have := separated (hw rfl).1 wt wf.2.2.1 hr ht (by omega) (by omega)
        omega
      simp [State.store,miss,h.ro t ht wt i il iu]

  · intro i hi
    simp [State.store,h.init i hi]
  · intro i il iu
    have old := h.caller i il iu
    simp [State.store,show ¬(pos ≤ i ∧ i < pos+n) by omega,old.1]
    exact old.2

theorem Holds.wrote {pos n x v pl} (h : Holds im e ν a s) (wf : MemWF im)
    (he : Entry p im e) (hs : Span im a s pos n true pl)
    (hv : n = 8 → Value.den im (env e ν) (x.truncate 64) v) :
    Holds im e ν (a.wrote pl n v) (s.store pos n x) := by
  have u := h.store (v := x) wf he hs
  obtain ⟨_,_,sep,sp⟩ := hs
  have dep := h.depth
  have top := he.stack.2.1
  have keep {m : Nat × Value} (hm : m ∈ a.mem) (miss : ∀ i < 8, ¬(pos ≤ s.sp.toNat+m.1+i ∧ s.sp.toNat+m.1+i < pos+n)) :
      m.1 + 8 ≤ a.locals ∧ Value.den im (env e ν) (word (s.store pos n x).bytes (s.sp.toNat+m.1)) m.2 := by
    obtain ⟨fit,old⟩ := h.mem m hm
    refine ⟨fit,?_⟩
    rw [word_same (f := s.bytes)]
    · exact old
    · intro i hi; simp [State.store,miss i hi]
  cases pl with
  | slot o =>
    obtain ⟨rfl,hi⟩ := sp
    refine {u with init := ?_, mem := ?_}
    · intro i hi
      simp only [Abs.wrote,Nat.testBit_or,Bool.or_eq_true] at hi
      rcases hi with old | new
      · exact u.init i old
      · simp [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one] at new
        simp [State.store]; omega
    · intro m hm
      simp only [Abs.wrote,List.mem_append,List.mem_filter,Bool.or_eq_true,decide_eq_true_eq] at hm
      rcases hm with new | ⟨old,miss⟩
      · split at new
        · rename_i n8
          obtain ⟨rfl,_⟩ := n8
          simp at new
          subst m
          have := sep rfl
          refine ⟨?_,?_⟩
          · change o + 8 ≤ a.locals
            omega
          · change Value.den im (env e ν) (word (s.store (s.sp.toNat+o) 8 x).bytes (s.sp.toNat+o)) v
            rw [word_store]; exact hv rfl
        · contradiction
      · exact keep old (by omega)
  | range lo hi =>
    refine {u with mem := ?_}
    intro m hm
    simp only [Abs.wrote,List.mem_filter,Bool.or_eq_true,decide_eq_true_eq] at hm
    unfold Place.spans at sp
    exact keep hm.1 (by omega)
  | region =>
    refine {u with mem := ?_}
    intro m hm
    have := (h.mem m hm).1
    unfold Place.spans at sp
    exact keep hm (by omega)

/-- SP offset of a constant stack address, from SP or a frame pointer. -/
def frameAt (a : Abs) (base : R) (off : Nat) : Option Nat :=
  if base = .sp then some off else
  match a.reg base with
  | .localAddr depth i _ d => if i = 256 ∧ depth ≤ a.depth then some (a.depth-depth+d+off) else none
  | _ => none

/-- Constant offsets may address the frame or a declared caller argument. -/
def slotOK (p : Arm64Policy) (a : Abs) (o n : Nat) (wr : Bool) : Bool :=
  (o+n ≤ a.locals && (wr || hasInit a o n)) ||
    (!wr && p.args.any fun arg => a.depth+arg.1 ≤ o && o+n ≤ a.depth+arg.1+arg.2)

theorem slot_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e ν a s)
    {base off o n wr} (hf : frameAt a base off = some o) (ok : slotOK p a o n wr = true) :
    Span im a s ((s.read base).toNat + off) n wr (.slot o) := by
  have dep := h.depth
  have top := he.stack.2.1
  have lim := wf.2.1
  have eqd : s.sp.toNat + a.depth = e.sp.toNat := by unfold Abs.depth; omega
  have room : s.sp.toNat+o+n ≤ im.stackHi ∧ (wr = true → o+n ≤ a.locals) ∧
      (wr = true ∨ ∀ i < n, s.initialized (s.sp.toNat+o+i) = true) := by
    simp only [slotOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.any_eq_true] at ok
    rcases ok with ⟨fit,init⟩ | ⟨rfl,arg,ha,lo,hi⟩
    · exact ⟨by omega,fun _ => fit,init.imp_right (hasInit_sound h)⟩
    · obtain ⟨cap,init⟩ := he.args arg ha
      refine ⟨by omega,by simp,.inr ?_⟩
      intro i hi'
      have good := init (o-(a.depth+arg.1)+i) (by omega)
      rw [show s.sp.toNat+o+i = e.sp.toNat+arg.1+(o-(a.depth+arg.1)+i) by omega]
      exact (h.caller _ (by omega) (by omega)).2 good
  have pos : (s.read base).toNat + off = s.sp.toNat + o := by
    unfold frameAt at hf
    split at hf
    · subst base
      cases hf
      simp [State.read]
    · rename_i nb
      have hr := h.reg base nb
      split at hf <;> try contradiction
      rename_i depth i k d hv
      split at hf <;> try contradiction
      rename_i ok
      obtain ⟨rfl,le⟩ := ok
      cases hf
      rw [hv,Value.den,env_zero,env_sp] at hr
      rw [hr]
      simp only [BitVec.zero_shiftLeft,BitVec.add_zero,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show depth < 2^64 by omega)]
      rw [show 2^64-depth+e.sp.toNat = e.sp.toNat-depth+2^64 by omega,Nat.add_mod_right]
      repeat rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [pos]
  refine ⟨?_,by omega,fun hw => .inl (by have := room.2.1 hw; omega),rfl,room.1⟩
  simp only [Image.access,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  exact .inl ⟨⟨by omega,room.1⟩,room.2.2⟩

def ptrOK (p : Arm64Policy) (id off n : Nat) (wr : Bool) : Bool :=
  p.ptrs.any fun l => id == l.base.id && off+n ≤ l.size && (!wr || l.write)

theorem fixed_span (wf : MemWF im) (h : Holds im e ν a s) {r : Region} (hm : r ∈ im.regions)
    (live : r.alive = true) (free : r.inFlight = false) {pos n wr}
    (write : wr = true → r.writable = true ∧ r.fields = [])
    (lo : r.base.toNat ≤ pos) (hi : pos+n ≤ r.base.toNat+r.len) :
    Span im a s pos n wr .region := by
  obtain ⟨lim,sep⟩ := wf.2.2.2 r hm
  have := h.stack.1
  refine ⟨?_, by omega, fun _ => by omega, by unfold Place.spans; omega⟩
  rw [Image.access,Bool.or_eq_true]
  right
  apply List.any_eq_true.mpr
  refine ⟨r,hm,?_⟩
  cases wr
  · simp [live,free,lo,hi]
  · obtain ⟨w,f⟩ := write rfl
    simp [live,free,lo,hi,w,f,rawWriteOK]

theorem ptr_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e ν a s)
    {b off n wr} (ok : ptrOK p b off n wr = true) :
    Span im a s ((env e ν b).toNat + off) n wr .region ∧ (env e ν b).toNat + off < 2^64 := by
  simp [ptrOK] at ok
  obtain ⟨l,hl,⟨rfl,fit⟩,write⟩ := ok
  obtain ⟨hb,r,hm,rb,rl,live,free,perm,rw'⟩ := he.ptrs l hl
  rw [env_loc e ν hb,← rb]
  have := (wf.2.2.2 r hm).1
  refine ⟨fixed_span wf h hm live free ?_ (by omega) (by omega),by omega⟩
  intro hw
  have yes : l.write = true := by simp [hw] at write; exact write
  exact ⟨perm.trans yes,rw' yes⟩

/-- `x + y + n ≤ c`, shown through a bound on the difference `c - x`. -/
def splitOK (es : List DiffEdge) (c x y n : Nat) : Bool :=
  x % 8 != 5 && x < diffBase && c % 8 != 5 && prove es x c 0 && prove es y (diffId c x) n

theorem split_sound {e : State} {ν : Nat → X} {es : List DiffEdge} (h : ∀ d ∈ es, d.holds (env e ν)) {c x y n : Nat}
    (ok : splitOK es c x y n = true) : (env e ν x + env e ν y).toNat + n ≤ (env e ν c).toNat := by
  simp only [splitOK,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨klow,hlow⟩,hcount⟩,order⟩,diff⟩ := ok
  have le := prove_sound h order
  have lt := prove_sound h diff
  rw [env_diff hcount klow hlow,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)] at lt
  rw [BitVec.toNat_add]
  have := Nat.mod_le ((env e ν x).toNat + (env e ν y).toNat) (2^64)
  omega

/-- Index within a slice, or below the constant extent of a pointee. -/
def elemOK (p : Arm64Policy) (es : List DiffEdge) (b low i k d n : Nat) (wr : Bool) : Bool :=
  decide (0 < k ∧ k < 2^64) && ((p.slices.any fun l =>
    b == l.base.id && k == l.stride && (!wr || l.write) &&
    let units := (d+n+l.stride-1) / l.stride
    (if low == 256 then prove es i l.count.id units || splitOK es l.count.id i (constId 0) units
     else splitOK es l.count.id low i units || splitOK es l.count.id i low units)) ||
   (p.ptrs.any fun l => b == l.base.id && (!wr || l.write) &&
     (upper es low + upper es i)*k + d + n ≤ l.size))

set_option maxHeartbeats 900000 in
theorem elem_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e ν a s)
    {b low i k d n wr} {x : X} (hx : x = env e ν b + (env e ν low + env e ν i) * BitVec.ofNat 64 k + BitVec.ofNat 64 d)
    {off : Nat} (ok : elemOK p a.edges b low i k (d+off) n wr = true) :
    Span im a s (x.toNat + off) n wr .region := by
  simp only [elemOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨kpos,klim⟩,ok⟩ := ok
  rcases ok with ⟨l,hl,⟨⟨rfl,rfl⟩,write⟩,diff⟩ | ⟨l,hl,⟨rfl,write⟩,fit⟩
  · obtain ⟨hb,hc,_,r,hm,rb,rl,live,free,perm,rw'⟩ := he.slices l hl
    have nowrap := (wf.2.2.2 r hm).1
    have bound : (env e ν low + env e ν i).toNat + ((d+off+n+l.stride-1) / l.stride) ≤
        (env e ν l.count.id).toNat := by
      split at diff
      · subst low
        simp only [env_zero,BitVec.zero_add]
        rcases Bool.or_eq_true_iff.mp diff with diff | diff
        · exact prove_sound h.edges diff
        · simpa [env_const] using split_sound h.edges diff
      · rcases Bool.or_eq_true_iff.mp diff with diff | diff
        · exact split_sound h.edges diff
        · rw [BitVec.add_comm]; exact split_sound h.edges diff
    rw [env_loc e ν hc] at bound
    rw [env_loc e ν hb,← rb] at hx
    have fit := Nat.mul_le_mul_right l.stride bound
    rw [Nat.add_mul,← rl] at fit
    have pad : d+off+n ≤ ((d+off+n+l.stride-1) / l.stride) * l.stride := by
      have mod := Nat.mod_lt (d+off+n+l.stride-1) kpos
      have decomp := Nat.div_add_mod (d+off+n+l.stride-1) l.stride
      rw [Nat.mul_comm]
      omega
    have loc : x.toNat = r.base.toNat + (env e ν low + env e ν i).toNat * l.stride + d := by
      rw [hx,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt klim,BitVec.toNat_ofNat]
      repeat rw [Nat.mod_eq_of_lt (by omega)]
    rw [loc]
    refine fixed_span wf h hm live free ?_ (by omega) (by omega)
    intro hw
    have yes : l.write = true := by simpa [hw] using write
    exact ⟨perm.trans yes,rw' yes⟩
  · obtain ⟨hb,r,hm,rb,rl,live,free,perm,rw'⟩ := he.ptrs l hl
    have nowrap := (wf.2.2.2 r hm).1
    have ul := upper_sound h.edges low
    have ui := upper_sound h.edges i
    have sum : (env e ν low + env e ν i).toNat ≤ upper a.edges low + upper a.edges i := by
      rw [BitVec.toNat_add]
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add ul ui)
    have mul := Nat.mul_le_mul_right k sum
    rw [env_loc e ν hb,← rb] at hx
    have loc : x.toNat = r.base.toNat + (env e ν low + env e ν i).toNat * k + d := by
      rw [hx,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt klim,BitVec.toNat_ofNat]
      repeat rw [Nat.mod_eq_of_lt (by omega)]
    rw [loc]
    refine fixed_span wf h hm live free ?_ (by omega) (by omega)
    intro hw
    have yes : l.write = true := by simpa [hw] using write
    exact ⟨perm.trans yes,rw' yes⟩

/-- A constant offset from the start of a slice, below a proven length. -/
def headOK (p : Arm64Policy) (es : List DiffEdge) (b d n : Nat) (wr : Bool) : Bool :=
  p.slices.any fun l => b == l.base.id && elemOK p es b 256 (constId 0) l.stride d n wr

theorem head_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e ν a s)
    {b d n wr} {x : X} (hx : x = env e ν b + BitVec.ofNat 64 d)
    {off : Nat} (ok : headOK p a.edges b (d+off) n wr = true) :
    Span im a s (x.toNat + off) n wr .region := by
  simp only [headOK,List.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨l,_,_,ok⟩ := ok
  exact elem_sound wf he h (by rw [hx,env_zero,env_const]; simp) ok

def place (p : Arm64Policy) (a : Abs) (base : R) (off n : Nat) (wr : Bool) : Option Place :=
  match frameAt a base off with
  | some o => if slotOK p a o n wr then some (.slot o) else none
  | none =>
    if base = .sp then none else
    match a.reg base with
    | .ref b => if ptrOK p b off n wr || headOK p a.edges b (0+off) n wr then some .region else none
    | .plus b v => if ptrOK p b (v.toNat+off) n wr || headOK p a.edges b (v.toNat+off) n wr then some .region else none
    | .localAddr depth i k d =>
      let size := upper a.edges i * 2^k + n
      if depth = a.depth ∧ d+off+size ≤ a.locals ∧ (wr = true ∨ hasInit a (d+off) size = true) then
        some (.range (d+off) (d+off+size)) else none
    | .dataAddr name i k d => if p.globals.any fun l =>
        name == l.name && upper a.edges i * 2^k + d + off + n ≤ l.size && (!wr || l.write) then some .region else none
    | .addr b low i k d => if elemOK p a.edges b low i k (d+off) n wr then some .region else none
    | _ => none

set_option maxHeartbeats 900000 in
theorem addr_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e ν a s)
    {base off n wr pl} (ok : place p a base off n wr = some pl) :
    Span im a s ((s.read base).toNat + off) n wr pl := by
  unfold place at ok
  split at ok
  · rename_i o hf
    split at ok <;> try contradiction
    cases ok
    exact slot_sound wf he h hf (by assumption)
  split at ok <;> try contradiction
  rename_i nb
  have hr := h.reg base nb
  split at ok <;> try contradiction
  · rename_i b hv
    split at ok <;> try contradiction
    rename_i good
    cases ok
    rw [hv,Value.den] at hr
    rcases Bool.or_eq_true_iff.mp good with good | good
    · rw [hr]
      exact (ptr_sound wf he h good).1
    · exact head_sound wf he h (by simpa using hr) good
  · rename_i b v hv
    split at ok <;> try contradiction
    rename_i good
    cases ok
    rw [hv,Value.den] at hr
    rcases Bool.or_eq_true_iff.mp good with good | good
    case inr => exact head_sound wf he h (by simpa using hr) good
    obtain ⟨span,lim⟩ := ptr_sound wf he h good
    rw [hr,BitVec.toNat_add,Nat.mod_eq_of_lt (by omega),Nat.add_assoc]
    exact span
  · rename_i depth i k d hv
    rw [hv,Value.den,env_sp] at hr
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i good
    cases ok
    obtain ⟨dep,fit,init⟩ := good
    have hd := h.depth
    have eqd : s.sp.toNat + depth = e.sp.toNat := by rw [dep]; unfold Abs.depth; omega
    have := he.stack.2.1
    have := wf.2.1
    have bound := Nat.mul_le_mul_right (2^k) (upper_sound h.edges i)
    have eq : (s.read base).toNat = s.sp.toNat + (env e ν i).toNat * 2^k + d := by
      rw [hr,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_sub,
        BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show depth < 2^64 by omega)]
      rw [show 2^64-depth+e.sp.toNat = s.sp.toNat+2^64 by omega,Nat.add_mod_right]
      repeat rw [Nat.mod_eq_of_lt (by omega)]
    rw [eq]
    refine ⟨?_, by omega, fun _ => by omega, by unfold Place.spans; omega⟩
    rw [Image.access,Bool.or_eq_true]
    left
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,List.all_eq_true,List.mem_range]
    refine ⟨⟨by omega,by omega⟩,init.imp_right ?_⟩
    intro good r hr'
    rw [show s.sp.toNat + (env e ν i).toNat * 2^k + d + off + r =
        s.sp.toNat + (d+off)+((env e ν i).toNat * 2^k+r) by omega]
    exact hasInit_sound h good _ (by omega)
  · rename_i name i k d hv
    split at ok <;> try contradiction
    rename_i good
    cases ok
    rw [hv,Value.den] at hr
    obtain ⟨v,resolve,eq⟩ := hr
    simp [List.any_eq_true] at good
    obtain ⟨l,hl,⟨rfl,fit⟩,write⟩ := good
    obtain ⟨r,hm,rb,rl,live,free,perm,rw'⟩ := he.globals l hl
    rw [rb] at resolve
    cases resolve
    have := (wf.2.2.2 r hm).1
    have bound := Nat.mul_le_mul_right (2^k) (upper_sound h.edges i)
    rw [eq,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
    repeat rw [Nat.mod_eq_of_lt (by omega)]
    refine fixed_span wf h hm live free ?_ (by omega) (by omega)
    intro hw
    have yes : l.write = true := by simp [hw] at write; exact write
    exact ⟨perm.trans yes,rw' yes⟩
  · rename_i b low i k d hv
    split at ok <;> try contradiction
    rename_i good
    cases ok
    rw [hv,Value.den] at hr
    exact elem_sound wf he h hr good

theorem scaled_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e ν a s)
    {base} {off : BitVec 12} {n wr pl} (nb : base ≠ Arm64Reg.xzr)
    (ok : place p a base (off.toNat*n) n wr = some pl) :
    let pos := (s.read base).toNat + off.toNat*n
    address im s base (.scaled off) n wr = some pos ∧ Span im a s pos n wr pl := by
  have good := addr_sound wf he h ok
  refine ⟨?_,good⟩
  have hi := good.2.1
  simp [address,guard,nb,good.1,hi]

/-- The word at a frame slot, or the projection of a caller argument. -/
def loadVal (a : Abs) (pl : Place) (n : Nat) (sx : Bool) : Value :=
  let rest : Value := if n < 8 then .bits ⟨0,BitVec.ofNat 64 (2^(8*n)-1)⟩ .unknown else .top
  if sx then .top else
  match pl with
  | .slot o =>
    if n = 8 ∧ (a.mem.lookup o).isSome then (a.mem.lookup o).getD .top else
    if a.depth ≤ o ∧ o < a.depth + 960 then
      let id := 8*(64+(o-a.depth))
      if n = 8 then .ref id else if n = 4 then .ref (id+1) else if n = 2 then .ref (id+3) else
      if n = 1 then .ref (id+2) else rest
    else rest
  | _ => rest

theorem lookup_mem {l : List (Nat × Value)} {o : Nat} {v : Value} (h : l.lookup o = some v) : (o,v) ∈ l := by
  induction l with
  | nil => contradiction
  | cons m l ih =>
    obtain ⟨k,w⟩ := m
    rw [List.lookup_cons] at h
    split at h
    · rename_i eq
      simp at eq h
      subst eq h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem mask_bit (k i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 (2^k-1)).getLsbD i = decide (i < k) := by
  rw [BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one]
  simp [hi]

theorem load_mask {f g : Nat → UInt8} {p n : Nat} (hn : n ≤ 8) (same : ∀ i < n, f (p+i) = g (p+i)) :
    (loadBytes f p n).truncate 64 = word g p &&& BitVec.ofNat 64 (2^(8*n)-1) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [BitVec.getLsbD_and,word_bit,mask_bit _ _ hi]
  simp only [BitVec.truncate,BitVec.getLsbD_setWidth]
  rw [load_bit _ _ (by omega)]
  by_cases lt : i < 8*n
  · rw [same (i/8) (by omega)]; simp [hi,lt]
  · simp [lt]

theorem loadVal_sound (h : Holds im e ν a s) {pos n pl}
    (hs : Span im a s pos n false pl) (hn : n ≤ 8) :
    Value.den im (env e ν) ((s.load pos n).truncate 64) (loadVal a pl n false) := by
  have rest : Value.den im (env e ν) ((s.load pos n).truncate 64)
      (if n < 8 then .bits ⟨0,BitVec.ofNat 64 (2^(8*n)-1)⟩ .unknown else .top) := by
    split
    · rw [State.load,load_mask hn (g := s.bytes) (fun _ _ => rfl)]
      refine ⟨⟨by simp [BitVec.le_def],?_⟩,?_⟩
      · rw [BitVec.le_def,BitVec.toNat_and]
        exact Nat.and_le_right
      · change _ &&& ~~~(BitVec.allOnes 64) = 0
        simp
    · trivial
  unfold loadVal
  simp only [Bool.false_eq_true,ite_false]
  split
  · rename_i o
    obtain ⟨_,_,_,rfl,hi⟩ := hs
    split
    · rename_i good
      obtain ⟨rfl,some⟩ := good
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp some
      rw [hv]
      exact (h.mem _ (lookup_mem hv)).2
    split
    · rename_i good
      have dep := h.depth
      have eqd : s.sp.toNat + a.depth = e.sp.toNat := by unfold Abs.depth; omega
      have loc : env e ν (8*(64+(o-a.depth))) = word e.bytes (s.sp.toNat+o) := by
        have := env_loc e ν (l := .stack (o-a.depth)) (by unfold Loc.ok; omega)
        rw [Loc.id] at this
        rw [this,Loc.read,show e.sp.toNat+(o-a.depth) = s.sp.toNat+o by omega]
      have masked := load_mask (f := s.bytes) (g := e.bytes) (p := s.sp.toNat+o) hn
        (fun i hi' => (h.caller _ (by omega) (by omega)).1)
      have kind {k : Nat} (hk : k < 4) := env_kind e ν (i := 8*(64+(o-a.depth))) (k := k) (by omega) hk
      split
      · subst n
        rw [Value.den,loc,State.load,masked]
        exact BitVec.and_allOnes
      split
      · subst n; rw [Value.den,kind (by decide),loc,State.load,masked]; rfl
      split
      · subst n; rw [Value.den,kind (by decide),loc,State.load,masked]; rfl
      split
      · subst n; rw [Value.den,kind (by decide),loc,State.load,masked]; rfl
      · exact rest
    · exact rest
  · exact rest

def width : Arm64Width → Width | .w32 => .w32 | .w64 => .w64

def Value.range (p : Arm64Policy) (es : List DiffEdge) : Value → Interval × Tnum
  | .ref i => if i%8 = 0 ∧ i/8 < 31 then p.bounds (i/8) else
      (⟨BitVec.ofNat 64 (min (lower es i) (2^64-1)),BitVec.ofNat 64 (min (upper es i) (2^64-1))⟩,.unknown)
  | .lit k => (.singleton k,.const k)
  | .bits iv tn => (iv,tn)
  | _ => (.full,.unknown)

def excludes (p : Arm64Policy) (es : List DiffEdge) (v : Value) (w : Arm64Width) (k : X) : Bool :=
  let (iv,tn) := v.range p es
  (k &&& ~~~tn.mask) != clip w tn.val ||
    (iv.hi ≤ (width w).mask64 && (k < iv.lo || iv.hi < k)) ||
    (k == 0 && match v with
      | .ref i => 0 < lower es i && (w == .w64 || upper es i < 2^32)
      | _ => false)

private theorem clip_small {w : Arm64Width} {x : X} (h : w = .w64 ∨ x.toNat < 2^32) : clip w x = x := by
  cases w
  · apply BitVec.eq_of_toNat_eq
    have lim : x.toNat < 2^32 := h.elim (by simp) id
    change (x &&& 0xffffffff#64).toNat = x.toNat
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 32).trans (Nat.mod_eq_of_lt lim)
  · rfl

theorem exclude_sound (he : Entry p im e) (h : Holds im e ν a s) {v : Value} {x k w}
    (hv : v.den im (env e ν) x) (ok : excludes p a.edges v w k = true) : clip w x ≠ k := by
  have rng : (v.range p a.edges).1.contains x ∧ (v.range p a.edges).2.contains x := by
    have unk : Tnum.unknown.contains x := by
      change x &&& ~~~(BitVec.allOnes 64) = 0
      simp
    have full : Interval.full.contains x ∧ Tnum.unknown.contains x := by
      refine ⟨?_,unk⟩
      simp [Interval.full,Interval.contains,BitVec.le_def]; omega
    cases v <;> simp only [Value.den,Value.range] at hv ⊢ <;> try assumption
    · rename_i i
      split
      · rename_i hi
        rw [hv,show i = 8*(i/8) by omega,env_atom]
        simpa [atom,hi.2,show 8*(i/8)/8 = i/8 by omega] using he.bounds (i/8) hi.2
      · subst x
        have lo := lower_sound h.edges i
        have hi := upper_sound h.edges i
        have lt := (env e ν i).isLt
        refine ⟨⟨?_,?_⟩,unk⟩ <;> rw [BitVec.le_def,BitVec.toNat_ofNat] <;> omega
    · subst x; simp [Interval.singleton,Interval.contains,Tnum.const,Tnum.contains]; exact BitVec.and_allOnes
  obtain ⟨⟨lo,hi⟩,bits⟩ := rng
  intro eq
  subst k
  simp only [excludes,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
  rcases ok with (ne | ⟨cap,out⟩) | ⟨zero,ok⟩
  · apply ne
    unfold Tnum.contains at bits
    rw [← bits]
    cases w
    · change x &&& 0xffffffff#64 &&& _ = (x &&& _) &&& 0xffffffff#64
      rw [BitVec.and_assoc,BitVec.and_assoc,BitVec.and_comm (x := 0xffffffff#64)]
    · rfl
  · have id : clip w x = x := by
      apply clip_small
      cases w
      · have lim : x.toNat ≤ 2^32 - 1 := Nat.le_trans hi cap
        omega
      · simp
    rw [id] at out
    rcases out with bad | bad
    · exact (Nat.not_lt_of_ge lo) bad
    · exact (Nat.not_lt_of_ge hi) bad
  · split at ok <;> try contradiction
    rename_i i
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ok zero
    rw [Value.den] at hv
    subst x
    have lo := lower_sound h.edges i
    have hi := upper_sound h.edges i
    rw [clip_small (ok.2.imp_right fun lt => by omega)] at zero
    rw [zero] at lo
    simp at lo
    omega

def minInt (w : Arm64Width) : X := 1 <<< (w.bits - 1)

def DivSafe (s : State) : Arm64Insn → Prop
  | .alu .udiv w _ _ m => clip w (s.read m) ≠ 0
  | .alu .sdiv w _ n m => clip w (s.read m) ≠ 0 ∧
    (clip w (s.read n) ≠ minInt w ∨ clip w (s.read m) ≠ (width w).mask64)
  | _ => True

def divOK (p : Arm64Policy) (a : Abs) (w : Arm64Width) (n m : R) : Alu → Bool
  | .udiv => excludes p a.edges (a.reg m) w 0
  | .sdiv => excludes p a.edges (a.reg m) w 0 && (excludes p a.edges (a.reg n) w (minInt w) ||
      excludes p a.edges (a.reg m) w (width w).mask64)
  | _ => true

theorem div_sound (he : Entry p im e) (h : Holds im e ν a s)
    {op w n m} (d : R) (hn : n ≠ Arm64Reg.sp) (hm : m ≠ Arm64Reg.sp)
    (ok : divOK p a w n m op = true) :
    DivSafe s (.alu op w d n m) ∧
    (!(op == .udiv || op == .sdiv) || clip w (s.read m) != 0) = true := by
  cases op <;> simp [divOK,DivSafe] at ok ⊢
  · obtain ⟨nz,ex⟩ := ok
    have ne := exclude_sound he h (h.reg m hm) nz
    exact ⟨⟨ne,ex.imp (exclude_sound he h (h.reg n hn)) (exclude_sound he h (h.reg m hm))⟩,ne⟩
  · have ne := exclude_sound he h (h.reg m hm) ok
    exact ne

/-- v + (w << shift), where v is the base and w the index. -/
def sumVal (v w : Value) (shift : Nat) : Value :=
  match v,w with
  | .ref i,.ref l => .addr i 256 l (2^shift) 0
  | .ref i,.addr low 256 l 1 0 => .addr i low l (2^shift) 0
  | .ref i,.plus l k => .addr i 256 l (2^shift) (k <<< shift).toNat
  | .plus i k,.ref l => .addr i 256 l (2^shift) k.toNat
  | .addr b 256 l m d,.ref i => if m = 2^shift then .addr b l i m d else .top
  | .addr b l i m d,.lit k => .addr b l i m (d + (k <<< shift).toNat)
  | .ref i,.lit k => .plus i (k <<< shift)
  | .plus i k,.lit l => .plus i (k + (l <<< shift))
  | .lit k,.lit l => .lit (k + (l <<< shift))
  | .localAddr d 256 0 0,.ref i => .localAddr d i shift 0
  | .localAddr d 256 0 0,.lit k => .localAddr d (constId k.toNat) shift 0
  | .dataAddr g 256 0 0,.ref i => .dataAddr g i shift 0
  | .dataAddr g 256 0 0,.lit k => .dataAddr g (constId k.toNat) shift 0
  | _,_ => .top

theorem sum_sound {v w : Value} {x y : X}
    (hv : v.den im (env e ν) x) (hw : w.den im (env e ν) y) (k : Nat) :
    (sumVal v w k).den im (env e ν) (x + (y <<< k)) := by
  have pow : BitVec.ofNat 64 (2^k) = BitVec.twoPow 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_twoPow]
  have shift (z : X) : z <<< k = z * BitVec.twoPow 64 k := (BitVec.mul_twoPow_eq_shiftLeft ..).symm
  have cast (d : Nat) (z : X) : BitVec.ofNat 64 (d + z.toNat) = BitVec.ofNat 64 d + z := by simp [BitVec.ofNat_add]
  unfold sumVal
  split <;> try trivial
  case h_5 =>
    split
    · rename_i hm
      subst hm
      simp only [Value.den,env_zero,pow,shift] at hv hw ⊢
      rw [hv,hw]; grind
    · trivial
  all_goals simp only [Value.den,env_zero,env_sp,env_const,pow,shift,cast,BitVec.ofNat_toNat,BitVec.setWidth_eq] at hv hw ⊢
  all_goals first
    | (rw [hv,hw]; done)
    | (rw [hv,hw]; grind)
    | (obtain ⟨u,hu,eq⟩ := hv; exact ⟨u,hu,by rw [eq,hw]; simp⟩)

-- General layout strides are materialized in a register and used by MADD.
def maddVal (sub : Bool) (w : Arm64Width) (x y z : Value) : Value :=
  match sub,w,x,y,z with
  | false,.w64,.ref i,.lit k,.ref b => .addr b 256 i k.toNat 0
  | false,.w64,.plus i j,.lit k,.ref b => .addr b 256 i k.toNat (j*k).toNat
  | false,.w64,.ref i,.lit k,.plus b d => .addr b 256 i k.toNat d.toNat
  | false,.w64,.addr low 256 i 1 0,.lit k,.ref b => .addr b low i k.toNat 0
  | false,.w64,.lit i,.lit k,.ref b => .plus b (i*k)
  | _,_,_,_,_ => .top

theorem madd_sound {v w u : Value} {x y z : X}
    (hv : v.den im (env e ν) x) (hw : w.den im (env e ν) y) (hu : u.den im (env e ν) z)
    (sub : Bool) (width : Arm64Width) :
    (maddVal sub width v w u).den im (env e ν) (clip width (if sub then z-x*y else z+x*y)) := by
  cases sub <;> cases width <;> try exact True.intro
  change (maddVal false .w64 v w u).den im (env e ν) (z+x*y)
  unfold maddVal
  split <;> simp only [Value.den,env_zero,BitVec.ofNat_toNat,BitVec.setWidth_eq] at hv hw hu ⊢ <;>
    first | trivial | (rw [hv,hw,hu]; done) | (rw [hv,hw,hu]; grind)

def subVal (a b : Value) : Value :=
  match a,b with
  | .ref hi,.ref lo => if hi%8 ≠ 5 ∧ lo%8 ≠ 5 ∧ lo < diffBase then .ref (diffId hi lo) else .top
  | .lit x,.lit y => .lit (x-y)
  | .ref i,.lit k => .plus i (-k)
  | .plus i k,.lit l => .plus i (k-l)
  | _,_ => .top

theorem sub_sound {v w : Value} {x y : X}
    (hv : v.den im (env e ν) x) (hw : w.den im (env e ν) y) :
    (subVal v w).den im (env e ν) (x-y) := by
  unfold subVal
  split
  · split
    · rename_i h
      simp [Value.den,env_diff h.1 h.2.1 h.2.2] at hv hw ⊢
      rw [hv,hw]
    · trivial
  all_goals simp only [Value.den] at hv hw ⊢; try grind

/-- Unsigned range up to a constant. -/
def below (k : X) : Value := .bits ⟨0,k⟩ .unknown

theorem below_sound {x k : X} (h : x.toNat ≤ k.toNat) (ρ : Nat → X) : (below k).den im ρ x := by
  refine ⟨⟨by simp [BitVec.le_def],h⟩,?_⟩
  change x &&& ~~~(BitVec.allOnes 64) = 0
  simp

def aluVal (op : Alu) (w : Arm64Width) (x y : Value) : Value :=
  match op,w with
  | .add,.w64 => sumVal x y 0
  | .sub,.w64 => subVal x y
  | .and,_ => match x,y with
    | _,.lit k => below (clip w k)
    | .lit k,_ => below (clip w k)
    | _,_ => if w = .w32 then .bits .u32Any .u32Any else .top
  | .lsr,.w64 => match y with
    | .lit k => below ((BitVec.allOnes 64) >>> (k.toNat % 64))
    | _ => .top
  | _,.w32 => .bits .u32Any .u32Any
  | _,_ => .top

private theorem clip_and (w : Arm64Width) (x y : X) :
    (clip w (clip w x &&& clip w y)).toNat ≤ (clip w y).toNat ∧ (clip w (clip w x &&& clip w y)).toNat ≤ (clip w x).toNat := by
  have cl (z : X) : (clip w z).toNat ≤ z.toNat := by
    cases w
    · change (z &&& 0xffffffff#64).toNat ≤ _
      rw [BitVec.toNat_and]; exact Nat.and_le_left
    · exact Nat.le_refl _
  constructor <;> refine Nat.le_trans (cl _) ?_ <;> rw [BitVec.toNat_and]
  · exact Nat.and_le_right
  · exact Nat.and_le_left

theorem alu_sound {v z : Value} {x y : X}
    (hv : v.den im (env e ν) x) (hz : z.den im (env e ν) y) (op : Alu) (w : Arm64Width) :
    (aluVal op w v z).den im (env e ν) (aluResult w x y op) := by
  have mask (r : X) : Value.den im (env e ν) (clip .w32 r) (.bits .u32Any .u32Any) := by
    refine ⟨⟨Nat.zero_le _,?_⟩,?_⟩
    · change (r &&& 0xffffffff#64).toNat ≤ (0xffffffff#64).toNat
      rw [BitVec.toNat_and]
      exact Nat.and_le_right
    · change (r &&& 0xffffffff#64) &&& ~~~0xffffffff#64 = 0
      simp [BitVec.and_assoc]
  by_cases an : op = .and
  · subst op
    simp only [aluVal]
    split
    · cases hz; exact below_sound (clip_and w x y).1 _
    · cases hv; exact below_sound (clip_and w x y).2 _
    · split
      · subst w; exact mask _
      · trivial
  cases w
  · cases op <;> first | contradiction | exact mask _
  · cases op <;> try trivial
    · simpa [aluResult,clip,aluVal] using sum_sound hv hz 0
    · exact sub_sound hv hz
    · simp only [aluVal]
      split
      · cases hz
        rename_i k
        apply below_sound
        simp only [aluResult,clip,Arm64Width.bits]
        simp [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
        exact Nat.div_le_div_right (by have := x.isLt; omega)
      · trivial

def compare (x y : Value) : Option (Nat × X × Nat) :=
  match x,y with
  | .ref i,.lit k => some (i,0,constId k.toNat)
  | .ref i,.ref l => some (i,0,l)
  | .plus i k,.ref l => some (i,k,l)
  | .plus i k,.lit l => some (i,k,constId l.toNat)
  | .lit k,.ref l => some (constId k.toNat,0,l)
  | .lit k,.lit l => some (constId k.toNat,0,constId l.toNat)
  | _,_ => none

theorem cmp_sound {v z : Value} {x y : X}
    (hv : v.den im (env e ν) x) (hz : z.den im (env e ν) y) :
    CmpDen (env e ν) (flags .w64 false x y) (compare v z) := by
  unfold compare
  split <;> simp_all [Value.den,CmpDen,env_const]

theorem unsigned_cmp {x y : X} {c : Arm64Cond} (hc : c = .lo ∨ c = .ls)
    (t : (flags .w64 false x y).holds c = true) :
    x.toNat + (if c = .lo then 1 else 0) ≤ y.toNat := by
  rcases hc with rfl | rfl <;> simp [flags,clip,NZCV.holds] at t ⊢
  · exact t
  · rcases t with lt | eq
    · exact Nat.le_of_lt lt
    · have : x = y := by simpa using BitVec.sub_eq_iff_eq_add.mp eq
      simp [this]

theorem unsigned_ge {x y : X} {c : Arm64Cond} (hc : c = .hs ∨ c = .hi)
    (t : (flags .w64 false x y).holds c = true) :
    y.toNat + (if c = .hi then 1 else 0) ≤ x.toNat := by
  rcases hc with rfl | rfl <;> simp [flags,clip,NZCV.holds] at t ⊢
  · exact t
  · obtain ⟨le,ne⟩ := t
    have : x.toNat ≠ y.toNat := fun eq => ne (by simp [BitVec.eq_of_toNat_eq eq])
    have : y.toNat ≤ x.toNat := le
    omega

theorem equal_cmp {x y : X} (t : (flags .w64 false x y).holds .eq = true) : x = y := by
  simp [flags,clip,NZCV.holds] at t
  simpa using BitVec.sub_eq_iff_eq_add.mp t

theorem unequal_cmp {x y : X} (t : (flags .w64 false x y).holds .ne = true) : x ≠ y := by
  rintro rfl
  simp [flags,clip,NZCV.holds] at t

def inverse : Arm64Cond → Arm64Cond
  | .eq => .ne | .ne => .eq | .hs => .lo | .lo => .hs | .mi => .pl | .pl => .mi | .vs => .vc | .vc => .vs
  | .hi => .ls | .ls => .hi | .ge => .lt | .lt => .ge | .gt => .le | .le => .gt

theorem inverse_holds (f : NZCV) (c : Arm64Cond) : f.holds (inverse c) = !f.holds c := by
  cases c <;> simp [inverse,NZCV.holds] <;> cases f.n <;> cases f.v <;> cases f.z <;> rfl

theorem Holds.addEdge (h : Holds im e ν a s) {d : DiffEdge} (hd : d.holds (env e ν)) :
    Holds im e ν {a with edges := d :: a.edges} s :=
  {h with edges := fun _ hm => (List.mem_cons.mp hm).elim (· ▸ hd) (h.edges _)}

/-- Keep only facts that do not already follow. A lower bound of a remaining
    length hi-lo also bounds lo below hi once the difference cannot wrap. -/
def learn (a : Abs) (d : DiffEdge) : Abs :=
  let a := if prove a.edges d.lhs d.rhs d.offset then a else {a with edges := d :: a.edges}
  let hi := d.rhs/8/diffBase
  let lo := d.rhs/8%diffBase
  match cval d.lhs with
  | some c => if d.rhs%8 = 5 ∧ d.rhs = diffId hi lo ∧ hi%8 ≠ 5 ∧ lo%8 ≠ 5 ∧ lo < diffBase ∧ prove a.edges lo hi 0 = true then
      {a with edges := ⟨lo,hi,c+d.offset⟩ :: a.edges} else a
  | none => a

theorem learn_sound (h : Holds im e ν a s) {d : DiffEdge} (hd : d.holds (env e ν)) :
    Holds im e ν (learn a d) s := by
  unfold learn
  have mid : Holds im e ν (if prove a.edges d.lhs d.rhs d.offset then a else {a with edges := d :: a.edges}) s := by
    split
    · exact h
    · exact h.addEdge hd
  generalize (if prove a.edges d.lhs d.rhs d.offset then a else {a with edges := d :: a.edges}) = b at mid ⊢
  dsimp only
  split
  · rename_i c hc
    split
    · rename_i ok
      obtain ⟨_,eq,hh,hl,lim,ord⟩ := ok
      have le := prove_sound mid.edges ord
      apply mid.addEdge
      unfold DiffEdge.holds at hd ⊢
      dsimp only
      rw [cval_sound e ν hc,eq,env_diff hh hl lim,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)] at hd
      omega
    · exact mid
  · exact mid

/-- An addition that cannot wrap: from its bound, or below a slice length. -/
def noWrap (p : Arm64Policy) (es : List DiffEdge) (i : Nat) (k : X) : Bool :=
  k == 0 || upper es i + k.toNat < 2^64 ||
    (k.toNat < 2^63 && p.slices.any fun sl => prove es i sl.count.id 0)

theorem noWrap_sound (he : Entry p im e) (h : Holds im e ν a s) {i k}
    (ok : noWrap p a.edges i k = true) : (env e ν i).toNat + k.toNat < 2^64 := by
  simp only [noWrap,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.any_eq_true] at ok
  rcases ok with (rfl | up) | ⟨hk,sl,hl,le⟩
  · simp; exact (env e ν i).isLt
  · have := upper_sound h.edges i; omega
  · have b := prove_sound h.edges le
    obtain ⟨_,hs,hi,_⟩ := he.slices sl hl
    rw [env_loc e ν hs] at b
    omega

/-- Refine by a comparison known to hold. -/
def assume (p : Arm64Policy) (a : Abs) (cmp : Option (Nat × X × Nat)) (c : Arm64Cond) : Abs :=
  match cmp with
  | none => a
  | some (i,k,l) =>
    if c = .lo ∨ c = .ls then
      if noWrap p a.edges i k then learn a ⟨i,l,k.toNat + if c = .lo then 1 else 0⟩ else a
    else if k ≠ 0 then a
    else if c = .hs ∨ c = .hi then learn a ⟨l,i,if c = .hi then 1 else 0⟩
    else if c = .eq then learn (learn a ⟨l,i,0⟩) ⟨i,l,0⟩
    else if c = .ne then
      if prove a.edges i l 0 then learn a ⟨i,l,1⟩ else if prove a.edges l i 0 then learn a ⟨l,i,1⟩ else a
    else a

theorem assume_sound (he : Entry p im e) (h : Holds im e ν a s)
    {c cmp f} (hc : CmpDen (env e ν) f cmp) (t : f.holds c = true) :
    Holds im e ν (assume p a cmp c) s := by
  unfold assume
  split
  · exact h
  rename_i i k l
  rw [CmpDen] at hc
  rw [hc] at t
  split
  · rename_i lt
    split
    · rename_i nw
      have cmp := unsigned_cmp lt t
      rw [BitVec.toNat_add,Nat.mod_eq_of_lt (noWrap_sound he h nw)] at cmp
      exact learn_sound h (by simpa [DiffEdge.holds,Nat.add_assoc] using cmp)
    · exact h
  split
  · exact h
  rename_i hk
  simp only [ne_eq,Decidable.not_not] at hk
  rw [hk,show env e ν i + 0 = env e ν i by simp] at t
  split
  · rename_i ge
    exact learn_sound h (unsigned_ge ge t)
  split
  · subst c
    have eq := equal_cmp t
    exact learn_sound (learn_sound h (by simp [DiffEdge.holds,eq])) (by simp [DiffEdge.holds,eq])
  split
  · subst c
    have ne : (env e ν i).toNat ≠ (env e ν l).toNat := fun eq => unequal_cmp t (BitVec.eq_of_toNat_eq eq)
    split
    · rename_i le
      have := prove_sound h.edges le
      exact learn_sound h (by simp only [DiffEdge.holds]; omega)
    split
    · rename_i le
      have := prove_sound h.edges le
      exact learn_sound h (by simp only [DiffEdge.holds]; omega)
    · exact h
  · exact h

-- CSET captures a comparison even when a later CMP overwrites NZCV.
-- A branch on it can recover the implication after the first guard
-- of a short-circuit expression has established the no-wrap premise.
def assumeZ (p : Arm64Policy) (a : Abs) (w : Arm64Width) (n : R) (zero : Bool) : Abs :=
  match a.reg n with
  | .test cmp c => assume p a cmp (if zero then inverse c else c)
  | .ref i =>
    if zero then if w = .w64 ∨ upper a.edges i < 2^32 then learn a ⟨i,constId 0,0⟩ else a
    else learn a ⟨constId 0,i,1⟩
  | _ => a

theorem assumeZ_sound (he : Entry p im e) (h : Holds im e ν a s)
    {n : R} {w} (hn : n ≠ .sp) {zero : Bool} (hz : (clip w (s.read n) == 0) = zero) :
    Holds im e ν (assumeZ p a w n zero) s := by
  have val := h.reg _ hn
  unfold assumeZ
  split
  · rename_i cmp c eq
    rw [eq,Value.den] at val
    obtain ⟨f,fc,yes⟩ := val
    apply assume_sound he h fc
    cases t : f.holds c <;> rw [yes,t] at hz <;> cases w <;> simp [clip] at hz <;> subst zero <;>
      simp [inverse_holds,t]
  · rename_i i eq
    rw [eq,Value.den] at val
    rw [val] at hz
    split
    · rename_i yes
      subst zero
      split
      · rename_i small
        have up := upper_sound h.edges i
        rw [clip_small (small.imp_right fun lt => by omega)] at yes
        apply learn_sound h
        simp only [beq_iff_eq] at yes
        simp [DiffEdge.holds,yes]
      · exact h
    · rename_i no
      subst zero
      apply learn_sound h
      simp only [DiffEdge.holds,env_const]
      have : env e ν i ≠ 0 := by
        intro z; apply no; rw [z]; cases w <;> rfl
      have : (env e ν i).toNat ≠ 0 := fun z => this (BitVec.eq_of_toNat_eq z)
      simp; omega
  · exact h

/-- Zero extension from 32 (kind 1), 8 (kind 2) or 16 bits (kind 3). -/
def narrow (es : List DiffEdge) (k : Nat) (v : Value) : Value :=
  match v with
  | .ref i => if upper es i ≤ (kindMask k).toNat then .ref i else
      if i%8 = 0 then .ref (i+k) else below (kindMask k)
  | .lit c => .lit (c &&& kindMask k)
  | .test cmp c => .test cmp c
  | .bits iv tn => if iv.hi ≤ kindMask k then .bits iv tn else below (kindMask k)
  | _ => below (kindMask k)

theorem narrow_sound (h : Holds im e ν a s) {x : X} {v : Value} (hv : v.den im (env e ν) x)
    {k : Nat} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    (narrow a.edges k v).den im (env e ν) (x &&& kindMask k) := by
  have any (x : X) : (below (kindMask k)).den im (env e ν) (x &&& kindMask k) := by
    apply below_sound
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  have small {x : X} (hx : x.toNat ≤ (kindMask k).toNat) : x &&& kindMask k = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    rcases hk with rfl | rfl | rfl
    · exact (Nat.and_two_pow_sub_one_eq_mod _ 32).trans (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hx))
    · exact (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hx))
    · exact (Nat.and_two_pow_sub_one_eq_mod _ 16).trans (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hx))
  unfold narrow
  split
  · rename_i i
    split
    · rename_i le
      rw [small (by rw [hv]; exact Nat.le_trans (upper_sound h.edges i) le)]
      exact hv
    split
    · rename_i hi
      rw [Value.den,env_kind e ν hi (by omega),hv]
    · exact any x
  · cases hv; rfl
  · obtain ⟨f,fc,eq⟩ := hv
    refine ⟨f,fc,?_⟩
    rw [eq]
    rcases hk with rfl | rfl | rfl <;> split <;> rfl
  · split
    · rename_i le
      rw [small (Nat.le_trans hv.1.2 le)]
      exact hv
    · exact any x
  · exact any x

def displace (v : Value) (k : X) : Value :=
  match v with
  | .ref i => .plus i k
  | .plus i j => .plus i (j+k)
  | .lit c => .lit (c+k)
  | .addr b l i m off => .addr b l i m (off+k.toNat)
  | .localAddr d i m off => .localAddr d i m (off+k.toNat)
  | .dataAddr g i m off => .dataAddr g i m (off+k.toNat)
  | _ => .top

theorem displace_sound {x : X} {v : Value} (hv : v.den im (env e ν) x) (k : X) :
    (displace v k).den im (env e ν) (x+k) := by
  have eq (off : Nat) : BitVec.ofNat 64 (off+k.toNat) = BitVec.ofNat 64 off + k := by
    simp [BitVec.ofNat_add]
  unfold displace
  split <;> simp [Value.den,eq,BitVec.add_assoc] at hv ⊢ <;> grind

/-! Ghosts. A location with no symbolic value is named before use, and a value
    that differs between two paths is named where they meet. Rebinding first
    drops every fact about the previous value of the ghost. -/
def scrub (g : Nat) (a : Abs) : Abs :=
  {a with
    reg := fun r => if (a.reg r).free g then a.reg r else .top
    cmp := if cmpFree g a.cmp then a.cmp else none
    edges := a.edges.filter fun d => !uses g d.lhs && !uses g d.rhs
    mem := a.mem.filter fun m => m.2.free g}

theorem scrub_sound (h : Holds im e ν a s) (g : Nat) (x : X) :
    Holds im e (upd ν g x) (scrub g a) s := by
  refine {h with reg := ?_, cmp := ?_, edges := ?_, mem := ?_}
  · intro r hr
    simp only [scrub]
    split
    · exact den_upd (by assumption) x (h.reg r hr)
    · trivial
  · simp only [scrub]
    split
    · exact cmp_upd (by assumption) x h.cmp
    · trivial
  · intro d hd
    simp only [scrub,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hd
    unfold DiffEdge.holds
    rw [env_upd e ν hd.2.1,env_upd e ν hd.2.2]
    exact h.edges d hd.1
  · intro m hm
    simp only [scrub,List.mem_filter] at hm
    exact ⟨(h.mem m hm.1).1,den_upd hm.2 x (h.mem m hm.1).2⟩

/-- Bounds a new name inherits from the value it stands for. -/
def facts (g : Nat) (v : Value) (es : List DiffEdge) : List DiffEdge :=
  match v with
  | .lit k => [⟨8*g,constId k.toNat,0⟩,⟨constId k.toNat,8*g,0⟩]
  | .bits iv _ => [⟨8*g,constId iv.hi.toNat,0⟩]
  | .test _ _ => [⟨8*g,constId 1,0⟩]
  | .ref h => if uses g h then [] else [⟨8*g,h,0⟩,⟨h,8*g,0⟩]
  | .plus h k =>
    if es.any (fun d => d.lhs == h && k.toNat ≤ d.offset) then
      (if uses g h then [] else [⟨h,8*g,k.toNat⟩]) ++
      es.filterMap (fun d => if d.lhs = h ∧ k.toNat ≤ d.offset ∧ uses g d.rhs = false then
        some ⟨8*g,d.rhs,d.offset-k.toNat⟩ else none) ++
      es.filterMap (fun d => if d.rhs = h ∧ uses g d.lhs = false then some ⟨d.lhs,8*g,d.offset+k.toNat⟩ else none)
    else if (-k).toNat ≤ lower es h then
      (if uses g h then [] else [⟨8*g,h,(-k).toNat⟩]) ++
      es.filterMap (fun d => if d.lhs = h ∧ uses g d.rhs = false then some ⟨8*g,d.rhs,d.offset+(-k).toNat⟩ else none)
    else []
  | _ => []

theorem facts_sound {es : List DiffEdge} (hes : ∀ d ∈ es, d.holds (env e ν)) {v : Value} {x : X}
    (hv : v.den im (env e ν) x) {g : Nat} (hg : ghost0 ≤ g) :
    ∀ d ∈ facts g v es, d.holds (env e (upd ν g x)) := by
  have self := env_ghost e ν hg x
  unfold facts
  split
  · cases hv
    rename_i k
    simp [DiffEdge.holds,self,env_const]
  · rename_i iv tn
    have := hv.1.2
    rw [BitVec.le_def] at this
    simp [DiffEdge.holds,self,env_const]
    exact this
  · obtain ⟨f,_,eq⟩ := hv
    simp only [List.mem_singleton,forall_eq,DiffEdge.holds,self,env_const]
    rw [eq]; split <;> decide
  · rename_i h
    split
    · simp
    · rename_i fr
      simp only [Bool.not_eq_true] at fr
      rw [Value.den] at hv
      intro d hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl | rfl <;> simp only [DiffEdge.holds,self,env_upd e ν fr] <;> rw [hv] <;> exact Nat.le_refl _
  · rename_i h k
    rw [Value.den] at hv
    split
    · rename_i wrap
      simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at wrap
      obtain ⟨d,hd,rfl,le⟩ := wrap
      have bound := hes d hd
      unfold DiffEdge.holds at bound
      have lim := (env e ν d.rhs).isLt
      have val : x.toNat = (env e ν d.lhs).toNat + k.toNat := by
        rw [hv,BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
      intro c hc
      simp only [List.mem_append,List.mem_filterMap,Option.ite_none_right_eq_some,Option.some.injEq] at hc
      rcases hc with (hc | ⟨b,hb,⟨eq,le',fr⟩,rfl⟩) | ⟨b,hb,⟨eq,fr⟩,rfl⟩
      · split at hc
        · contradiction
        · rename_i fr
          simp only [Bool.not_eq_true] at fr
          simp only [List.mem_singleton] at hc
          subst c
          simp only [DiffEdge.holds,self,env_upd e ν fr]; omega
      · have old := hes b hb
        unfold DiffEdge.holds at old ⊢
        dsimp only
        rw [eq] at old
        rw [self,env_upd e ν fr]; omega
      · have old := hes b hb
        unfold DiffEdge.holds at old ⊢
        dsimp only
        rw [eq] at old
        rw [self,env_upd e ν fr]; omega
    split
    · rename_i le
      have low := lower_sound hes h
      have val : x.toNat + (-k).toNat = (env e ν h).toNat := by
        have eq : x = env e ν h - (-k) := by rw [hv]; simp
        rw [eq,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
        omega
      intro c hc
      simp only [List.mem_append,List.mem_filterMap,Option.ite_none_right_eq_some,Option.some.injEq] at hc
      rcases hc with hc | ⟨b,hb,⟨eq,fr⟩,rfl⟩
      · split at hc
        · contradiction
        · rename_i fr
          simp only [Bool.not_eq_true] at fr
          simp only [List.mem_singleton] at hc
          subst c
          simp only [DiffEdge.holds,self,env_upd e ν fr]; omega
      · have old := hes b hb
        unfold DiffEdge.holds at old ⊢
        dsimp only
        rw [eq] at old
        rw [self,env_upd e ν fr]; omega
    · simp
  · simp

/-- Name a register, or the frame slot at a fixed SP offset. -/
def bindLoc (g : Nat) (l : Loc) (a : Abs) : Abs :=
  if g < ghost0 then a else
  match l with
  | .reg r =>
    if r = .sp ∨ r = .xzr ∨ a.reg r = .ref (8*g) then a else
    let b := scrub g a
    {b with reg := fun q => if q = r then .ref (8*g) else b.reg q, edges := facts g (a.reg r) a.edges ++ b.edges}
  | .stack o =>
    let v := (a.mem.lookup o).getD .top
    if o+8 ≤ a.locals ∧ v ≠ .ref (8*g) then
      let b := scrub g a
      {b with mem := (o,.ref (8*g)) :: b.mem.filter (fun m => m.1 != o), edges := facts g v a.edges ++ b.edges}
    else a

theorem bind_sound (h : Holds im e ν a s) (g : Nat) (l : Loc) :
    ∃ ν', Holds im e ν' (bindLoc g l a) s := by
  unfold bindLoc
  split
  · exact ⟨_,h⟩
  rename_i hg
  have hg : ghost0 ≤ g := by omega
  split
  · rename_i r
    split
    · exact ⟨_,h⟩
    rename_i hr
    simp only [not_or] at hr
    refine ⟨upd ν g (s.read r),?_⟩
    have b := scrub_sound h g (s.read r)
    refine {b with reg := ?_, edges := ?_}
    · intro q hq
      dsimp only
      split
      · subst q; exact (env_ghost e ν hg _).symm
      · exact b.reg q hq
    · intro d hd
      rcases List.mem_append.mp hd with new | old
      · exact facts_sound h.edges (h.reg r hr.1) hg d new
      · exact b.edges d old
  · rename_i o
    dsimp only
    split
    · rename_i fit
      refine ⟨upd ν g (word s.bytes (s.sp.toNat+o)),?_⟩
      have b := scrub_sound h g (word s.bytes (s.sp.toNat+o))
      refine {b with edges := ?_, mem := ?_}
      rotate_left
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | old
        · exact ⟨fit.1,(env_ghost e ν hg _).symm⟩
        · exact b.mem m (List.mem_filter.mp old).1
      · intro d hd
        rcases List.mem_append.mp hd with new | old
        · refine facts_sound (im := im) h.edges ?_ hg d new
          cases hv : a.mem.lookup o with
          | none => trivial
          | some v => exact (h.mem _ (lookup_mem hv)).2
        · exact b.edges d old
    · exact ⟨_,h⟩

def ghostAt (pc k : Nat) : Nat := ghost0 + pc*64 + k

def vague : Value → Bool
  | .top | .bits .. => true
  | _ => false

def nameReg (g : Nat) (r : R) (a : Abs) : Abs := if vague (a.reg r) then bindLoc g (.reg r) a else a

def nameSlot (g : Nat) (n : R) (off : Nat) (a : Abs) : Abs :=
  match frameAt a n off with
  | some o => if vague ((a.mem.lookup o).getD .top) then bindLoc g (.stack o) a else a
  | none => a

/-- Operands an instruction compares, adds, copies or spills get a name. -/
def prep (pc : Nat) (i : Arm64Insn) (a : Abs) : Abs :=
  let g := ghostAt pc 0
  match i with
  | .alu _ _ _ n m | .addShift _ _ n m _ | .cmp _ n m | .madd _ _ _ n m _ => nameReg (g+1) m (nameReg g n a)
  | .addImm _ _ _ n _ | .cmpImm _ n _ | .mov _ _ n | .extend _ _ n | .cbz _ n _ | .cbnz _ n _
  | .mem (.str .w64) n _ _ => nameReg g n a
  | .mem (.ldr .w64) _ n (.scaled k) => nameSlot g n (k.toNat*8) a
  | _ => a

theorem name_sound (h : Holds im e ν a s) (g : Nat) (r : R) : ∃ ν', Holds im e ν' (nameReg g r a) s := by
  unfold nameReg
  split
  · exact bind_sound h g _
  · exact ⟨_,h⟩

theorem prep_sound (h : Holds im e ν a s) (pc : Nat) (i : Arm64Insn) : ∃ ν', Holds im e ν' (prep pc i a) s := by
  unfold prep
  dsimp only
  split
  case h_13 => exact ⟨_,h⟩
  case h_12 =>
    unfold nameSlot
    split
    · split
      · exact bind_sound h _ _
      · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  case h_1 n m => obtain ⟨_,h⟩ := name_sound h (ghostAt pc 0) n; exact name_sound h _ _
  case h_2 n m _ => obtain ⟨_,h⟩ := name_sound h (ghostAt pc 0) n; exact name_sound h _ _
  case h_3 n m => obtain ⟨_,h⟩ := name_sound h (ghostAt pc 0) n; exact name_sound h _ _
  case h_4 n m _ => obtain ⟨_,h⟩ := name_sound h (ghostAt pc 0) n; exact name_sound h _ _
  all_goals exact name_sound h _ _

/-- Negation or normalization of a one-bit value. -/
def oneVal (xor : Bool) : Value → Value
  | .test cmp c => .test cmp (if xor then inverse c else c)
  | _ => if xor then .top else below 1

theorem one_sound {x : X} {v : Value} (hv : v.den im (env e ν) x) (xor : Bool) :
    (oneVal xor v).den im (env e ν) (clip .w32 (if xor then x ^^^ 1 else x &&& 1)) := by
  have low : (below 1).den im (env e ν) (clip .w32 (x &&& 1)) := by
    apply below_sound
    change ((x &&& 1#64) &&& 0xffffffff#64).toNat ≤ (1#64).toNat
    rw [BitVec.and_assoc,BitVec.toNat_and]
    exact Nat.and_le_right
  cases v
  case test cmp c =>
    obtain ⟨f,fc,val⟩ := hv
    refine ⟨f,fc,?_⟩
    rw [val]
    cases xor <;> simp only [Bool.false_eq_true,ite_true,ite_false,inverse_holds] <;> cases f.holds c <;> rfl
  all_goals cases xor <;> first | exact low | trivial

/-- Unsupported instructions, including unresolved calls, fail closed.
    This pass handles straight-line code. Branches and RET are below. -/
def advance (p : Arm64Policy) (a : Abs) : Arm64Insn → Option Abs
  | .alu op w d n m => do
    guard (n ≠ .sp ∧ m ≠ .sp ∧ divOK p a w n m op = true)
    put a d (aluVal op w (a.reg n) (a.reg m))
  | .addShift .w64 d n m k => do
    guard (n ≠ .sp ∧ m ≠ .sp)
    put a d (sumVal (a.reg n) (a.reg m) k.toNat)
  | .addShift .w32 d .. | .addImm _ .w32 d .. | .mvn _ d _ | .fromF _ d _ | .fcvtz _ _ _ d _ | .csel _ d .. => do
    guard (d ≠ .sp)
    put a d .top
  | .addImm sub .w64 d n k =>
    if d = .sp ∧ n = .sp then adjust p a sub (k.zeroExtend 64).toNat
    else if n = .sp then
      if sub then none else put a d (.localAddr a.depth 256 0 k.toNat)
    else put a d (displace (a.reg n) (if sub then -(k.zeroExtend 64) else k.zeroExtend 64))
  | .adrp d name => do
    guard (∃ g ∈ p.globals, g.name = name)
    put a d (.page name)
  | .addLo12 d n name => do
    guard (n ≠ .sp ∧ a.reg n = .page name)
    put a d (.dataAddr name 256 0 0)
  | .mov .w64 d n => do
    guard (n ≠ .sp)
    put a d (a.reg n)
  | .mov .w32 d n => do
    guard (n ≠ .sp)
    put a d (narrow a.edges 1 (a.reg n))
  | .extend op d n => do
    guard (n ≠ .sp)
    put a d (match op with
      | .uxtb => narrow a.edges 2 (a.reg n)
      | .uxth => narrow a.edges 3 (a.reg n)
      | _ => .top)
  | .cset _ d c => put a d (.test a.cmp c)
  | .bitOne xor d n => do
    guard (n ≠ .sp)
    put a d (oneVal xor (a.reg n))
  | .movz w d k hw => put a d (.lit (clip w (BitVec.ofNat 64 k.toNat <<< (hw.toNat*16))))
  | .movk w d k hw => put a d (match a.reg d with
      | .lit v => .lit (clip w ((v &&& ~~~(65535#64 <<< (hw.toNat*16))) ||| (BitVec.ofNat 64 k.toNat <<< (hw.toNat*16))))
      | _ => .top)
  | .bitop op w d _ => put a d (if op = .clz then below (BitVec.ofNat 64 w.bits) else .top)
  | .cmp .w64 n m => do
    guard (n ≠ .sp ∧ m ≠ .sp)
    return {a with cmp := compare (a.reg n) (a.reg m)}
  | .cmpImm .w64 n k => do
    guard (n ≠ .sp)
    return {a with cmp := compare (a.reg n) (.lit (k.zeroExtend 64))}
  | .mem op t n (.scaled k) => do
    guard (n ≠ .xzr)
    let pl ← place p a n (k.toNat*op.shape.1) op.shape.1 op.shape.2.1
    if op.shape.2.1 then return a.wrote pl op.shape.1 (a.reg t) else put a t (loadVal a pl op.shape.1 op.shape.2.2)
  | .ldrQ t n (.scaled k) => do
    guard (n ≠ .xzr ∧ t ∉ savedV)
    let _ ← place p a n (k.toNat*16) 16 false
    return a
  | .strQ _ n (.scaled k) => do
    guard (n ≠ .xzr)
    let pl ← place p a n (k.toNat*16) 16 true
    return a.wrote pl 16 .top
  | .memF w store t n (.scaled k) => do
    let size := w.bits/8
    guard (n ≠ .xzr ∧ (store = true ∨ t ∉ savedV))
    let pl ← place p a n (k.toNat*size) size store
    return if store then a.wrote pl size .top else a
  | .madd sub w d n m r => do
    guard (n ≠ .sp ∧ m ≠ .sp ∧ r ≠ .sp)
    put a d (maddVal sub w (a.reg n) (a.reg m) (a.reg r))
  | .fcmp .. | .tst .. | .tstByte .. | .cmp .w32 .. | .cmpImm .w32 .. => some {a with cmp := none}
  | .fp _ d _ | .neon _ d .. | .vec8 _ d _ => if d ∈ savedV then none else some a
  | .stp u v => pushPair p a u v
  | .ldp u v => popPair a u v
  | _ => none

@[simp] theorem put_pc (s : State) (d : R) (x : X) : (s.put d x).pc = s.pc := by
  unfold State.put; split <;> try split <;> rfl
  rfl

theorem Holds.setCmp (h : Holds im e ν a s) {f c} (hc : CmpDen (env e ν) f c) :
    Holds im e ν {a with cmp := c} {s with nzcv := f} := {h with cmp := hc}

private theorem clz_below (w : Arm64Width) (x : X) : (bitResult .clz w x).toNat ≤ (BitVec.ofNat 64 w.bits).toNat := by
  cases w
  · have := BitVec.clz_le (x := (clip .w32 x).truncate 32)
    simp only [bitResult,beq_self_eq_true,ite_true,Arm64Width.bits,BitVec.zeroExtend,BitVec.toNat_setWidth]
    rw [BitVec.le_def] at this
    simp at this ⊢; omega
  · have := BitVec.clz_le (x := clip .w64 x)
    simpa [bitResult,Arm64Width.bits,BitVec.le_def] using this

set_option maxHeartbeats 1600000 in
theorem advance_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e ν a s)
    {i : Arm64Insn} {b : Abs} (valid : i.valid = true) (ok : advance p a i = some b) :
    DivSafe s i ∧ ∃ t, step im s i = some t ∧ t.pc = s.pc + 4 ∧ Holds im e ν b t := by
  have ht := h.atPc (s.pc+4)
  cases i <;> simp only [advance] at ok <;> try contradiction
  case alu op w d n m =>
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨hn,hm,div⟩,put'⟩ := ok
    obtain ⟨safe,g⟩ := div_sound he h d hn hm div
    refine ⟨safe,_,?_,?_, ht.putX (alu_sound (h.reg _ hn) (h.reg _ hm) op w) put'⟩
    · simp only [step,guard,valid,g,ite_true]; rfl
    · simp
  case addShift w d n m k =>
    cases w <;> simp [guard,Option.bind_eq_some_iff] at ok
    · simp [DivSafe,step,guard,valid]
      exact ht.putX (v := .top) trivial ok.2
    obtain ⟨⟨hn,hm⟩,ok⟩ := ok
    refine ⟨trivial,_,?_,?_, ht.putX (sum_sound (h.reg _ hn) (h.reg _ hm) k.toNat) ok⟩
    · simp [step,guard,valid,clip]
    · simp
  case addImm sub w d n k =>
    cases w <;> simp only at ok
    · simp [guard,Option.bind_eq_some_iff] at ok
      simp [DivSafe,step,guard,valid]
      exact ht.putX (v := .top) trivial ok.2
    split at ok
    · rename_i pair
      obtain ⟨rfl,rfl⟩ := pair
      refine ⟨trivial,_,?_,rfl,adjust_sound he ht ok⟩
      simp [step,guard,valid,clip,State.put,State.read]
    split at ok
    · subst n
      cases sub <;> simp at ok
      simp [DivSafe,step,guard,valid,clip]
      apply ht.putX _ ok
      have depth := h.depth
      have eq : e.sp - BitVec.ofNat 64 a.depth = s.sp := by
        rw [BitVec.sub_eq_iff_eq_add]
        apply BitVec.eq_of_toNat_eq
        unfold Abs.depth
        rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
      simp [Value.den,env_zero,env_sp,eq,State.read]
    · rename_i nsp
      simp [DivSafe,step,guard,valid,clip]
      have dis := displace_sound (h.reg _ nsp) (if sub then -(k.zeroExtend 64) else k.zeroExtend 64)
      apply ht.putX _ ok
      cases sub <;> simpa [BitVec.sub_eq_add_neg] using dis
  case adrp d name =>
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨g,hg,rfl⟩,ok⟩ := ok
    obtain ⟨r,_,resolve,_⟩ := he.globals g hg
    simp [DivSafe,step,guard,valid,resolve]
    exact ht.putX (v := .page _) ⟨_,resolve,rfl⟩ ok
  case addLo12 d n name =>
    simp [guard,Option.bind_eq_some_iff] at ok
    have hv := h.reg _ ok.1.1
    rw [ok.1.2,Value.den] at hv
    obtain ⟨x,resolve,eq⟩ := hv
    simp [DivSafe,step,guard,valid,resolve]
    apply ht.putX _ ok.2
    refine ⟨_,resolve,?_⟩
    rw [eq,env_zero]
    simp
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_and,BitVec.toNat_and]
    change ((x.toNat &&& 0xfffffffffffff000) + (x.toNat &&& (2^12-1))) % 2^64 = x.toNat
    have div : (x.toNat &&& 0xfffffffffffff000) / 2^12 = x.toNat / 2^12 := by
      rw [Nat.and_div_two_pow]
      exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 52) (by omega)
    have rem : (x.toNat &&& 0xfffffffffffff000) % 2^12 = 0 := by
      rw [Nat.and_mod_two_pow]; simp
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  case extend op d n =>
    simp [guard,Option.bind_eq_some_iff] at ok
    simp [DivSafe,step,guard,valid]
    apply ht.putX _ ok.2
    cases op <;> try trivial
    · exact narrow_sound h (h.reg _ ok.1) (.inr (.inl rfl))
    · exact narrow_sound h (h.reg _ ok.1) (.inr (.inr rfl))
  case mov w d n =>
    cases w <;> simp [guard,Option.bind_eq_some_iff] at ok
    · simp [DivSafe,step,guard,valid]
      exact ht.putX (narrow_sound h (h.reg _ ok.1) (.inl rfl)) ok.2
    · simp [DivSafe,step,guard,valid,clip]
      exact ht.putX (h.reg _ ok.1) ok.2
  case movz =>
    simp [DivSafe,step,guard,valid]
    exact ht.putX (v := .lit _) rfl ok
  case movk w d k hw =>
    have nsp : d ≠ .sp := by rintro rfl; simp [Arm64Insn.valid] at valid
    simp [DivSafe,step,guard,valid]
    apply ht.putX _ ok
    split
    · rename_i v eq
      have hv := h.reg d nsp
      rw [eq,Value.den] at hv
      rw [hv]; rfl
    · trivial
  case bitOne xor d n =>
    simp [guard,Option.bind_eq_some_iff] at ok
    simp only [DivSafe,step,guard,valid]
    exact ⟨trivial,_,rfl,by simp,ht.putX (one_sound (h.reg n ok.1) xor) ok.2⟩
  case cset w d c =>
    simp [DivSafe,step,guard,valid]
    apply ht.putX _ ok
    refine ⟨s.nzcv,h.cmp,?_⟩
    cases s.nzcv.holds c <;> cases w <;> rfl
  case bitop op w d n =>
    simp [DivSafe,step,guard,valid]
    apply ht.putX _ ok
    split
    · subst op; exact below_sound (clz_below w _) _
    · trivial
  case madd sub w d n m r =>
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨hn,hm,hr⟩,ok⟩ := ok
    simp [DivSafe,step,guard,valid]
    exact ht.putX (madd_sound (h.reg _ hn) (h.reg _ hm) (h.reg _ hr) sub w) ok
  case csel | fromF | fcvtz | mvn =>
    simp [guard,Option.bind_eq_some_iff] at ok
    simp [DivSafe,step,guard,valid]
    exact ht.putX (v := .top) trivial ok.2
  case cmp w n m =>
    cases w <;> simp [guard,Option.bind_eq_some_iff] at ok
    · subst b
      simp [DivSafe,step,guard,valid]
      exact ht.setCmp (c := none) trivial
    obtain ⟨⟨hn,hm⟩,rfl⟩ := ok
    simp [DivSafe,step,guard,valid]
    exact ht.setCmp (cmp_sound (h.reg _ hn) (h.reg _ hm))
  case cmpImm w n k =>
    cases w <;> simp [guard,Option.bind_eq_some_iff] at ok
    · subst b
      simp [DivSafe,step,guard,valid]
      exact ht.setCmp (c := none) trivial
    obtain ⟨hn,rfl⟩ := ok
    simp [DivSafe,step,guard,valid]
    exact ht.setCmp (cmp_sound (h.reg _ hn) (z := .lit _) rfl)
  case fcmp | tst | tstByte =>
    simp at ok
    subst b
    simp [DivSafe,step,guard,valid]
    exact ht.setCmp (c := none) trivial
  case stp =>
    obtain ⟨lo,post⟩ := push_sound wf he ht ok
    refine ⟨trivial,_,?_,rfl,post⟩
    simp [step,guard,valid,show im.stackLo + 16 ≤ s.sp.toNat from lo,State.read]
  case ldp =>
    obtain ⟨hi,post⟩ := pop_sound he ht ok
    refine ⟨trivial,_,?_,by simp,post⟩
    simp [step,guard,valid,show s.sp.toNat + 16 ≤ im.stackHi from hi,State.load]
  case neon | fp | vec8 =>
    split at ok
    · contradiction
    simp at ok
    subst b
    simp [DivSafe,step,guard,valid]
    exact ⟨rfl,ht.putQ (by assumption)⟩
  case mem op t n off =>
    cases off <;> simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨nb,pl,good,ok⟩ := ok
    have ⟨addr,span⟩ := scaled_sound wf he h nb good
    have nt : t ≠ .sp := by rintro rfl; simp [Arm64Insn.valid] at valid
    cases isStore : op.shape.2.1 <;> rw [isStore] at addr
    · simp [isStore] at ok
      rw [isStore] at span
      simp only [step,guard,valid,ite_true,addr,pure,Option.bind_eq_bind,Option.bind_some,isStore, Bool.false_eq_true,ite_false]
      refine ⟨trivial,_,rfl,by simp,ht.putX ?_ ok⟩
      cases sx : op.shape.2.2
      · exact loadVal_sound h span (by cases op <;> simp [Access.shape] <;> rename_i w <;> cases w <;> decide)
      · simp only [loadVal,ite_true]; trivial
    · simp [isStore] at ok
      subst b
      rw [isStore] at span
      simp only [step,guard,valid,ite_true,addr,pure,Option.bind_eq_bind,Option.bind_some,isStore]
      refine ⟨trivial,_,rfl,rfl,ht.wrote wf he span ?_⟩
      intro _
      rw [show ((s.read t).zeroExtend 128).truncate 64 = s.read t by simp [BitVec.truncate,BitVec.zeroExtend]]
      exact h.reg t nt
  case memF w store t n off =>
    cases off <;> simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨nb,hd⟩,pl,good,rfl⟩ := ok
    have ⟨addr,span⟩ := scaled_sound wf he h nb good
    cases store <;> simp [DivSafe,step,guard,valid,addr] at hd ⊢
    · exact ⟨rfl,ht.putQ hd⟩
    · exact ⟨rfl,ht.wrote wf he span fun _ => trivial⟩
  case ldrQ t n off =>
    cases off <;> simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨nb,hd⟩,⟨pl,good⟩,rfl⟩ := ok
    have ⟨addr,_⟩ := scaled_sound wf he h nb good
    simp [DivSafe,step,guard,valid,addr]
    exact ⟨rfl,ht.putQ hd⟩
  case strQ t n off =>
    cases off <;> simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨nb,pl,good,rfl⟩ := ok
    have ⟨addr,span⟩ := scaled_sound wf he h nb good
    simp [DivSafe,step,guard,valid,addr]
    exact ⟨rfl,ht.wrote wf he span fun _ => trivial⟩

/-- An untrusted inference hint. A cut marks a loop head, where inference
    keeps a single assertion. The closure pass never reads it. -/
structure Cut where
  pc : Nat
  index : R
  keep : List R

abbrev Arm64Cert := List Cut

def balanced (a : Abs) : Prop :=
  a.locals = 0 ∧ a.pairs = [] ∧ ∀ r ∈ Arm64Reg.x30 :: savedX, a.reg r = .ref r.entryId

instance (a : Abs) : Decidable (balanced a) := by unfold balanced; infer_instance

theorem restored (h : Holds im e ν a s) (ok : balanced a) : Preserved e s := by
  obtain ⟨locals,pairs,regs'⟩ := ok
  have dep := h.depth
  simp [locals,pairs] at dep
  refine ⟨BitVec.eq_of_toNat_eq dep,h.pristine (r := .x30) (by decide) (regs' _ (by simp)),?_,h.vec⟩
  intro r hr
  have sp : r ≠ .sp := by rintro rfl; simp [savedX] at hr
  have zr : r ≠ .xzr := by rintro rfl; simp [savedX] at hr
  simpa [State.read,sp,zr] using h.pristine sp (regs' r (by simp [hr]))

/-- The word a callee will read as this argument. A stack argument is a
    tracked slot at the bottom of the caller's frame. -/
def argVal (a : Abs) : Loc → Value
  | .reg r => if r.code.toNat < 8 then a.reg r else .top
  | .stack off => if off < 960 then (a.mem.lookup off).getD .top else .top

-- Exact forwarding preserves the caller's physical region and its element
-- count. Writable aliases are ruled out on the symbolic origins as well.
def Borrow (p : Arm64Policy) (a : Abs) (q : ProcGrant) : Prop :=
  a.depth + q.stackBytes ≤ p.stackBytes ∧
  (∀ arg ∈ q.args, arg.1+arg.2 ≤ a.locals ∧ hasInit a arg.1 arg.2 = true) ∧
  (∀ l ∈ q.slices, ∃ r ∈ p.slices, argVal a l.base = .ref r.base.id ∧ argVal a l.count = .ref r.count.id ∧
      r.stride = l.stride ∧ r.write = l.write) ∧
  (∀ l ∈ q.ptrs, ∃ r ∈ p.ptrs, argVal a l.base = .ref r.base.id ∧ r.size = l.size ∧ r.write = l.write) ∧
  ∀ l ∈ handles q.slices q.ptrs, ∀ r ∈ handles q.slices q.ptrs,
    l.1 ≠ r.1 → (l.2 = true ∨ r.2 = true) →
    ∃ x ∈ handles p.slices p.ptrs, ∃ y ∈ handles p.slices p.ptrs,
      x.1 ≠ y.1 ∧ (x.2 = true ∨ y.2 = true) ∧ x.1.ok ∧ y.1.ok ∧
      argVal a l.1 = .ref x.1.id ∧ argVal a r.1 = .ref y.1.id

set_option synthInstance.maxSize 2048 in
instance (p a q) : Decidable (Borrow p a q) := by unfold Borrow; infer_instance

def callState (s : State) (addr : X) : State :=
  {s.put .x30 (BitVec.ofNat 64 (s.pc + 4)) with pc := addr.toNat}

theorem call_bytes (s : State) (addr : X) : (callState s addr).bytes = s.bytes ∧ (callState s addr).sp = s.sp := by
  simp [callState,State.put]

theorem borrow_sound (he : Entry p im e) (h : Holds im e ν a s)
    {q} {addr : X} (ok : Borrow p a q) (pc : addr.toNat = im.base + 4*q.start) :
    Entry (p.forProc q) im (callState s addr) := by
  have fwd {l x : Loc} (hx : x.ok) (val : argVal a l = .ref x.id) :
      l.ok ∧ l.read (callState s addr) = x.read e := by
    cases l with
    | reg r =>
      simp only [argVal] at val
      split at val <;> try contradiction
      rename_i hr
      have ns : r ≠ .sp := by rintro rfl; contradiction
      have nl : r ≠ .x30 := by rintro rfl; contradiction
      refine ⟨ns,?_⟩
      have old : (callState s addr).read r = s.read r := by simp [callState,State.put,State.read,ns,nl]
      rw [Loc.read,old]
      simpa [val,Value.den,env_loc e ν hx] using h.reg r ns
    | stack off =>
      simp only [argVal] at val
      split at val <;> try contradiction
      rename_i hr
      refine ⟨hr,?_⟩
      cases hv : a.mem.lookup off with
      | none => simp [hv] at val
      | some v =>
        simp [hv] at val
        subst v
        have slot := (h.mem _ (lookup_mem hv)).2
        rw [Loc.read,(call_bytes s addr).1,(call_bytes s addr).2]
        simpa [Value.den,env_loc e ν hx] using slot
  obtain ⟨space,args,ss,ps,distinct⟩ := ok
  have dep := h.depth
  unfold Abs.depth at space
  refine ⟨pc,he.linked,h.stack,?_,?_,?_,?_,?_,?_,he.globals⟩
  · change im.stackLo + q.stackBytes ≤ s.sp.toNat
    have := he.space
    omega
  · intro i _
    constructor
    · simp [Arm64Policy.forProc,Interval.full,Interval.contains,BitVec.le_def]; omega
    · change _ &&& ~~~(BitVec.allOnes 64) = 0
      simp
  · intro l hl r hr ne wr
    obtain ⟨x,hx,y,hy,neq,w,ns,nt,h₁,h₂⟩ := distinct l hl r hr ne wr
    rw [(fwd ns h₁).2,(fwd nt h₂).2]
    exact he.distinct x hx y hy neq w
  · intro l hl
    obtain ⟨r,hr,rb,rc,stride,wr⟩ := ss l hl
    obtain ⟨nb,nc,hc',mem⟩ := he.slices r hr
    refine ⟨(fwd nb rb).1,(fwd nc rc).1,?_⟩
    rw [(fwd nb rb).2,(fwd nc rc).2,← stride,← wr]
    exact ⟨hc',mem⟩
  · intro arg ha
    obtain ⟨fit,init⟩ := args arg ha
    have := he.stack.2.1
    change s.sp.toNat + arg.1 + arg.2 ≤ im.stackHi ∧ ∀ i < arg.2, s.initialized (s.sp.toNat + arg.1 + i) = true
    exact ⟨by omega,hasInit_sound h init⟩
  · intro l hl
    obtain ⟨r,hr,rb,size,wr⟩ := ps l hl
    obtain ⟨nb,mem⟩ := he.ptrs r hr
    refine ⟨(fwd nb rb).1,?_⟩
    rw [(fwd nb rb).2,← size,← wr]
    exact mem

/-- The callee may overwrite caller-saved registers, but no byte at or above
    the SP at the call. Initialized bytes, spilled slots and bounds remain. -/
def afterCall (a : Abs) : Abs :=
  {a with cmp := none, reg := fun r => if r ∈ savedX then a.reg r else .top, init := a.init % 2^a.locals}

def Returned (im : Image) (entry u : State) : Prop :=
  Preserved entry u ∧ ReadOnly im entry u.bytes ∧ Caller im entry u ∧ u.x .x18 = entry.x .x18

def resume (u : State) : State := {u with pc := (u.read .x30).toNat}

theorem Saved.bounded {f g : Nat → UInt8} {pos pairs top}
    (h : Saved e f pos pairs) (room : pos + pairs.length * 16 ≤ top)
    (hg : ∀ i, pos ≤ i → i < top → g i = f i) : Saved e g pos pairs := by
  induction pairs generalizing pos with
  | nil => trivial
  | cons ab tail ih =>
    simp only [Saved,List.length_cons] at h room ⊢
    refine ⟨?_, ih h.2 (by omega) (fun i hi => hg i (by omega))⟩
    rw [← h.1]
    unfold loadBytes
    have hb (i : Nat) (hi : i < 16) : g (pos+i) = f (pos+i) := hg _ (by omega) (by omega)
    rw [show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by decide]
    simp (disch := decide) only [List.foldl_cons,List.foldl_nil,hb]

theorem ReadOnly.trans {u : State} (a : ReadOnly im e s.bytes) (b : ReadOnly im s u.bytes) :
    ReadOnly im e u.bytes := fun r hr wr i lo hi => (b r hr wr i lo hi).trans (a r hr wr i lo hi)

theorem return_sound (he : Entry p im e) (h : Holds im e ν a s) {addr u}
    (post : Returned im (callState s addr) u) : Holds im e ν (afterCall a) (resume u) := by
  obtain ⟨⟨sp,_,xs,vs⟩,ro,caller,platform⟩ := post
  change u.sp = s.sp at sp
  have dep := h.depth
  have top := he.stack.2.1
  have same (i) (lo : s.sp.toNat ≤ i) (hi : i < im.stackHi) :
      u.bytes i = s.bytes i ∧ (s.initialized i = true → u.initialized i = true) := caller i lo hi
  refine ⟨?_,trivial,h.edges,?_,?_,?_,h.ro.trans (s := s) ro,platform.trans h.platform,?_,?_,?_,?_⟩
  · intro r hr
    simp only [afterCall]
    split
    · rename_i mem
      have ne : r ≠ .x30 := by rintro rfl; simp [savedX] at mem
      have eq : (resume u).read r = s.read r := by simp [resume,State.read,hr,xs r mem,callState,State.put,ne]
      rw [eq]
      exact h.reg r hr
    · trivial
  · simpa only [resume,stackOK,sp] using h.stack
  · simpa only [resume,afterCall,sp] using h.depth
  · simp only [resume,afterCall,sp]
    exact h.saved.bounded (top := im.stackHi) (by omega) fun i lo hi => (same i (by omega) hi).1
  · intro i hi
    simp only [afterCall,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at hi
    simp only [resume,sp]
    exact (caller _ (by change s.sp.toNat ≤ _; omega) (by omega)).2 (h.init _ hi.2)
  · intro i lo hi
    have old := h.caller i lo hi
    have mid := same i (by omega) hi
    exact ⟨mid.1.trans old.1,mid.2 ∘ old.2⟩
  · intro r hr
    exact (vs r hr).trans (h.vec r hr)
  · intro m hm
    obtain ⟨fit,val⟩ := h.mem m hm
    refine ⟨fit,?_⟩
    simp only [resume,sp]
    rw [word_same (f := s.bytes)]
    · exact val
    · intro i hi; exact (same _ (by omega) (by omega)).1

/-- `implies a b`: every state described by `a` is described by `b`. -/
def implies (a b : Abs) : Bool :=
  a.locals == b.locals && a.pairs == b.pairs && regs.all (fun r => b.reg r == .top || a.reg r == b.reg r) &&
  (b.cmp == none || a.cmp == b.cmp) && a.init &&& b.init == b.init &&
  b.mem.all (fun m => a.mem.contains m) &&
  b.edges.all (fun d => (a.edges.any fun c => decide (c = d)) || prove a.edges d.lhs d.rhs d.offset)

theorem implies_sound (h : Holds im e ν a s) {b : Abs} (ok : implies a b = true) : Holds im e ν b s := by
  simp only [implies,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨⟨⟨locals,pairs⟩,reg⟩,cmp⟩,init⟩,mem⟩,edges⟩ := ok
  refine ⟨?_,?_,?_,h.stack,?_,?_,h.ro,h.platform,?_,h.caller,h.vec,?_⟩
  · intro r hr
    rcases reg r (mem_regs r) with top | eq
    · rw [top]; trivial
    · rw [← eq]; exact h.reg r hr
  · rcases cmp with none | eq
    · rw [none]; trivial
    · rw [← eq]; exact h.cmp
  · intro d hd
    rcases edges d hd with old | new
    · obtain ⟨c,hc,eq⟩ := List.any_eq_true.mp old
      exact of_decide_eq_true eq ▸ h.edges c hc
    · exact prove_sound h.edges new
  · rw [← locals,← pairs]; exact h.depth
  · rw [← locals,← pairs]; exact h.saved
  · intro i hi
    apply h.init
    rw [← init,Nat.testBit_and,Bool.and_eq_true] at hi
    exact hi.1
  · intro m hm
    rw [← locals]
    exact h.mem m (mem m hm)

/-- An assertion with the locations it renames on arrival. -/
abbrev Fix := Abs × List (Nat × Loc)
abbrev Node := Nat × Abs
abbrev Graph := Array (List Fix)

def bindAll (phi : List (Nat × Loc)) (a : Abs) : Abs := phi.foldl (fun a m => bindLoc m.1 m.2 a) a

theorem bindAll_sound (h : Holds im e ν a s) (phi : List (Nat × Loc)) :
    ∃ ν', Holds im e ν' (bindAll phi a) s := by
  induction phi generalizing ν a with
  | nil => exact ⟨ν,h⟩
  | cons m phi ih =>
    obtain ⟨_,h⟩ := bind_sound h m.1 m.2
    exact ih h

def states (g : Graph) (pc : Nat) : List Fix := (g[pc]?).getD []

def covers (g : Graph) (n : Node) : Bool := (states g n.1).any fun f => implies (bindAll f.2 n.2) f.1

/-- The outcome of a comparison that the assertion already decides. -/
def known (a : Abs) (c : Arm64Cond) : Bool :=
  match a.cmp with
  | some (i,k,l) => k == 0 && match c with
    | .ls => prove a.edges i l 0
    | .lo => prove a.edges i l 1
    | .hs => prove a.edges l i 0
    | .hi => prove a.edges l i 1
    | _ => false
  | none => false

theorem known_sound (h : Holds im e ν a s) {c} (ok : known a c = true) : s.nzcv.holds c = true := by
  have cmp := h.cmp
  unfold known at ok
  split at ok <;> try contradiction
  rename_i i k l eq
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨rfl,bound⟩ := ok
  rw [eq,CmpDen,show env e ν i + 0 = env e ν i by simp] at cmp
  cases t : s.nzcv.holds c
  · have flip : s.nzcv.holds (inverse c) = true := by rw [inverse_holds,t]; rfl
    rw [cmp] at flip
    cases c <;> try contradiction
    case hs =>
      have := unsigned_cmp (.inl rfl) flip
      have := prove_sound h.edges bound
      simp [inverse] at *; omega
    case lo =>
      have := unsigned_ge (.inl rfl) flip
      have := prove_sound h.edges bound
      simp [inverse] at *; omega
    case hi =>
      have := unsigned_cmp (.inr rfl) flip
      have := prove_sound h.edges bound
      simp [inverse] at *; omega
    case ls =>
      have := unsigned_ge (.inr rfl) flip
      have := prove_sound h.edges bound
      simp [inverse] at *; omega
  · rfl

def edges (p : Arm64Policy) (pc : Nat) (a₀ : Abs) (i : Arm64Insn) : Option (List Node) := do
  let a := prep pc i a₀
  let jump := fun (d : Int) (b : Abs) => do
    guard (0 ≤ (pc : Int) + d)
    return (((pc : Int)+d).toNat, b)
  match i with
  | .ret => guard (balanced a); return []
  | .brk k => guard (k ≠ proofTrap); return [] -- terminal: no fall-through edge
  | .bl name =>
    guard (∃ q ∈ p.targets, q.name = name ∧ Borrow p a q)
    return [(pc+1,afterCall a)]
  | .b k => return [← jump k.toInt a]
  | .bCond c k =>
    let taken ← jump k.toInt (assume p a a.cmp c)
    return if known a c then [taken] else if known a (inverse c) then [(pc+1,a)] else
      [taken,(pc+1,assume p a a.cmp (inverse c))]
  | .cbz w n k => return [← jump k.toInt (assumeZ p a w n true),(pc+1,assumeZ p a w n false)]
  | .cbnz w n k => return [← jump k.toInt (assumeZ p a w n false),(pc+1,assumeZ p a w n true)]
  | .tbnz63 _ k => return [← jump k.toInt a,(pc+1,a)]
  | _ => return [(pc+1,← advance p a i)]

def inspect (p : Arm64Policy) (code : Array Arm64Insn) (n : Node) : Option (List Node) := do
  let i ← code[n.1]?
  guard (i.valid && (p.stop == 0 || (p.start ≤ n.1 && n.1 < p.stop)))
  edges p n.1 n.2 i

def Backed (a : Abs) : Prop :=
  ∀ r ∈ Arm64Reg.x30 :: savedX, a.reg r = .ref r.entryId ∨
    ∃ uv ∈ a.pairs, r = uv.1 ∨ r = uv.2

instance (a : Abs) : Decidable (Backed a) := by unfold Backed; infer_instance

/-- Even between the prologue and epilogue, every protected GPR is
    pristine or has its entry value saved in the active physical frame. -/
def FrameSafe (e s : State) : Prop :=
  (∀ r ∈ savedV, (s.v r).truncate 64 = (e.v r).truncate 64) ∧
  ∃ (locals : Nat) (pairs : List (R × R)), s.sp.toNat + locals + pairs.length * 16 = e.sp.toNat ∧
    Saved e s.bytes (s.sp.toNat + locals) pairs ∧
    ∀ r ∈ Arm64Reg.x30 :: savedX, s.read r = e.read r ∨
      ∃ uv ∈ pairs, r = uv.1 ∨ r = uv.2

theorem Holds.frameSafe (h : Holds im e ν a s) (backed : Backed a) : FrameSafe e s := by
  refine ⟨h.vec,a.locals,a.pairs,h.depth,h.saved,?_⟩
  intro r hr
  have sp : r ≠ .sp := by rintro rfl; simp [savedX] at hr
  exact (backed r hr).imp_left (h.pristine sp)

/-- The table is inductive: it covers the entry and every successor of each of
    its assertions. How inference found it is irrelevant. -/
def closed (p : Arm64Policy) (code : Array Arm64Insn) (g : Graph) : Bool :=
  covers g (p.start,{}) && (List.range g.size).all fun pc => (states g pc).all fun f =>
    decide (Backed f.1) && match inspect p code (pc,f.1) with
      | none => false
      | some next => next.all (covers g)

/-! Untrusted inference. States that meet are joined once a program point has
    several, so a chain of branches costs linear instead of exponential space.
    A location with different values gets a ghost that keeps shared bounds. -/
private def scalar : Value → Bool
  | .ref _ | .lit _ | .plus .. => true
  | _ => false

private def locVal (a : Abs) : Loc → Value
  | .reg r => a.reg r
  | .stack o => (a.mem.lookup o).getD .top

private def insertEdge (es : List DiffEdge) (d : DiffEdge) : List DiffEdge :=
  if d.lhs == d.rhs || prove es d.lhs d.rhs d.offset then es else d :: es

private def Value.mentions : Value → List Nat
  | .ref i | .plus i _ | .dataAddr _ i _ _ | .localAddr _ i _ _ => [i]
  | .addr b l i _ _ => [b,l,i]
  | .test (some (i,_,l)) _ => [i,l]
  | _ => []

private def isGhost (i : Nat) : Bool := i%8 < 4 && ghost0 ≤ i/8

/-- Eliminate ghosts no value mentions, keeping the bounds that pass through
    them, and store registers in a table. -/
private def compact (a : Abs) : Abs := Id.run do
  let tab := (regs.map a.reg).toArray
  let ids := tab.toList.flatMap Value.mentions ++ a.mem.flatMap (·.2.mentions) ++
    (match a.cmp with | some (i,_,l) => [i,l] | none => [])
  let ids := ids ++ ids.flatMap fun i => if i%8 == 5 then [i/8/diffBase,i/8%diffBase] else []
  let mut es := a.edges.eraseDups
  let dead := ((es.flatMap fun d => [d.lhs,d.rhs]).eraseDups).filter fun i => isGhost i && !ids.contains i
  for g in dead do
    let ins := es.filter (·.rhs == g)
    let outs := es.filter (·.lhs == g)
    es := es.filter fun d => d.lhs != g && d.rhs != g
    if ins.length * outs.length ≤ 64 then
      for i in ins do
        for o in outs do es := insertEdge es ⟨i.lhs,o.rhs,i.offset+o.offset⟩
  return {a with reg := fun r => tab[if r == .xzr then 32 else r.code.toNat]?.getD .top, edges := es}

private def join (pc : Nat) (widen : Bool) (f : Fix) (a : Abs) : Fix := Id.run do
  let (b,phi) := f
  let a := bindAll phi a
  let locs := (regs.filter fun r => ![Arm64Reg.sp,.xzr,.x18].contains r).map Loc.reg ++ b.mem.map (Loc.stack ·.1)
  let diff := if widen then [] else locs.filter fun l =>
    let x := locVal a l
    let y := locVal b l
    x != y && scalar x && scalar y
  let new := (diff.take (60-phi.length)).zipIdx.map fun (l,i) => (ghostAt pc (2+phi.length+i),l)
  let a := bindAll new a
  let b := bindAll new b
  let mut cands := b.edges
  if !widen then
    cands := cands ++ a.edges
    let anchors := ((a.edges ++ b.edges).flatMap fun d => [d.lhs,d.rhs]).eraseDups.filter fun i => i%8 != 4
    for (g,_) in new do
      let hi := max (upper a.edges (8*g)) (upper b.edges (8*g))
      let lo := min (lower a.edges (8*g)) (lower b.edges (8*g))
      cands := (if hi < 2^64-1 then [⟨8*g,constId hi,0⟩] else []) ++ (if lo > 0 then [⟨constId lo,8*g,0⟩] else []) ++
        cands ++ anchors.flatMap fun r => [⟨8*g,r,0⟩,⟨r,8*g,0⟩]
  let mut es : List DiffEdge := []
  for d in cands do
    if prove a.edges d.lhs d.rhs d.offset && prove b.edges d.lhs d.rhs d.offset then es := insertEdge es d
  let c : Abs := {b with
    reg := fun r => if a.reg r == b.reg r then b.reg r else .top
    cmp := if a.cmp == b.cmp then b.cmp else none
    init := a.init &&& b.init
    mem := b.mem.filter fun m => a.mem.contains m
    edges := es}
  return (compact c, phi ++ new)

/-- Where an instruction can continue, ignoring its operands. -/
private def exits (code : Array Arm64Insn) (pc : Nat) : List Nat :=
  let to := fun (d : Int) => ((pc : Int)+d).toNat
  match code[pc]? with
  | some (.b k) => [to k.toInt]
  | some (.bCond _ k) | some (.cbz _ _ k) | some (.cbnz _ _ k) => [to k.toInt,pc+1]
  | some (.tbnz63 _ k) => [to k.toInt,pc+1]
  | some .ret | some (.brk _) | none => []
  | _ => [pc+1]

/-- States live at the points where control flow meets, one at a loop head and
    a few elsewhere. A fixed point there determines every other assertion. -/
def inferGraph (p : Arm64Policy) (cert : Arm64Cert) (code : Array Arm64Insn) : Graph := Id.run do
  let n := code.size
  let start := p.start
  let stop := if p.stop == 0 then n else min n p.stop
  let mut preds : Array Nat := Array.replicate n 0
  let mut heads : Array Bool := Array.replicate n false
  for cut in cert do heads := heads.setIfInBounds cut.pc true
  for i in [start:stop] do
    for t in exits code i do
      preds := preds.modify t (· + 1)
      if t ≤ i then heads := heads.setIfInBounds t true
  preds := preds.modify start (· + 2)
  let meets := fun t => preds[t]! ≥ 2 || heads[t]!
  let mut tab : Graph := Array.replicate n []
  let mut todo : Array (List Abs) := Array.replicate n []
  let mut joins : Array Nat := Array.replicate n 0
  todo := todo.setIfInBounds start [{}]
  let mut pc := start
  for _ in [:128*n+128] do
    if pc ≥ n then break
    let arrivals := todo[pc]!
    todo := todo.set! pc []
    let mut fresh : List Fix := []
    if meets pc then
      let mut here := tab[pc]!
      for a in arrivals.reverse do
        if here.any fun f => implies (bindAll f.2 a) f.1 then continue
        let limit := if heads[pc]! then 1 else 4
        let f : Fix := match here with
          | old :: _ => if here.length ≥ limit && old.1.locals == a.locals && old.1.pairs == a.pairs then
              join pc (joins[pc]! ≥ 4) old a else (compact a,[])
          | [] => (compact a,[])
        joins := joins.modify pc (· + if here.length ≥ limit then 1 else 0)
        let stale := fun (g : Fix) => implies (bindAll f.2 g.1) f.1
        here := f :: here.filter (!stale ·)
        fresh := f :: fresh.filter (!stale ·)
      tab := tab.set! pc here
    else fresh := arrivals.map fun a => (compact a,[])
    let mut next := pc+1
    for f in fresh do
      for (t,b) in (inspect p code (pc,f.1)).getD [] do
        if t < n then
          todo := todo.modify t (b :: ·)
          next := min next t
    pc := next
    for _ in [pc:n] do
      if pc < n && todo[pc]!.isEmpty then pc := pc+1 else break
  -- Spread the fixed point over the straight-line code between meeting points.
  let mut work := (List.range n).filter fun k => !tab[k]!.isEmpty
  for _ in [:2*n] do
    match work with
    | [] => break
    | k :: rest =>
      let mut reached : List Nat := []
      for f in tab[k]! do
        for (t,b) in (inspect p code (k,f.1)).getD [] do
          if t < n && !meets t then
            tab := tab.modify t ((compact b,[]) :: ·)
            if !reached.contains t then reached := t :: reached
      work := reached ++ rest
  return tab

/-- Check the complete zero-fill contract, including unused array elements.
    The per-access initialized-byte invariant is checked independently. -/
def zeroedPrologue (p : Arm64Policy) (code : Array Arm64Insn) : Bool := Id.run do
  if p.arrays.isEmpty then return true
  let mut pc := p.start
  for _ in [:code.size] do
    if let some (.stp ..) := code[pc]? then pc := pc+1 else break
  if let some (.addImm false .w64 .x29 .sp k) := code[pc]? then
    if k == 0 then pc := pc+1
  let some (.addImm true .w64 .sp .sp frame) := code[pc]? | return false
  pc := pc+1
  for (off,size) in p.arrays do
    if off % 8 != 0 || size == 0 || off + size > frame.toNat then return false
    for i in [:(size+7)/8] do
      let some (.mem (.str .w64) .xzr .sp (.scaled k)) := code[pc]? | return false
      if pc ≥ p.stop || k.toNat * 8 != off + 8*i then return false
      pc := pc+1
  return true

def checkProc (p : Arm64Policy) (cert : Arm64Cert) (code : Array Arm64Insn) : Bool :=
  zeroedPrologue p code && closed p code (inferGraph p cert code)

def arm64_certify (p : Arm64Policy) (cert : Arm64Cert) (code : Array Arm64Insn) : Bool :=
  checkProc p cert code && p.targets.all fun q => checkProc (p.forProc q) cert code

def AtNode (im : Image) (e : State) (g : Graph) (s : State) : Prop :=
  ∃ pc f ν, f ∈ states g pc ∧ s.pc = im.base + 4*pc ∧ Holds im e ν f.1 s

def Layout (im : Image) : Prop := im.base % 4 = 0 ∧ im.base + 4 * im.code.size < 2^64

theorem inspect_closed {g} (ok : closed p im.code g = true) {pc f} (hn : f ∈ states g pc) :
    Backed f.1 ∧ ∃ i next, im.code[pc]? = some i ∧ i.valid = true ∧ edges p pc f.1 i = some next ∧
      ∀ n ∈ next, covers g n = true := by
  simp only [closed,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  have lt : pc < g.size := by
    unfold states at hn
    cases h : g[pc]? with
    | none => simp [h] at hn
    | some _ => exact (Array.getElem?_eq_some_iff.mp h).choose
  obtain ⟨back,all⟩ := ok.2 pc lt f hn
  refine ⟨back,?_⟩
  cases eq : inspect p im.code (pc,f.1) with
  | none => simp [eq] at all
  | some next =>
    simp only [eq,List.all_eq_true] at all
    simp [inspect,guard,Option.bind_eq_some_iff] at eq
    obtain ⟨i,hi,⟨hv,_⟩,hn⟩ := eq
    exact ⟨i,next,hi,hv,hn,all⟩

theorem node_bound {g} (ok : closed p im.code g = true) {n} (hn : covers g n = true) : n.1 < im.code.size := by
  obtain ⟨f,hf,_⟩ := List.any_eq_true.mp hn
  obtain ⟨_,_,_,hi,_⟩ := inspect_closed ok hf
  exact (Array.getElem?_eq_some_iff.mp hi).choose

theorem at_node {g n} (hn : covers g n = true)
    (hp : s.pc = im.base + 4*n.1) (h : Holds im e ν n.2 s) : AtNode im e g s := by
  obtain ⟨f,hf,le⟩ := List.any_eq_true.mp hn
  obtain ⟨_,h⟩ := bindAll_sound h f.2
  exact ⟨n.1,f,_,hf,hp,implies_sound h le⟩

theorem jump_sound {pc g} (ok : closed p im.code g = true)
    (layout : Layout im) (hp : s.pc = im.base + 4*pc) (h : Holds im e ν a s)
    {take : Bool} {d : Int} (lo : 0 ≤ (pc : Int) + (if take then d else 1))
    (hn : covers g (((pc : Int) + (if take then d else 1)).toNat,a) = true) :
    ∃ t, branch s take d = some t ∧ AtNode im e g t := by
  have hi := node_bound ok hn
  have limit := layout.2
  let pos := (s.pc : Int) + (if take then 4*d else 4)
  refine ⟨{s with pc := pos.toNat},?_,at_node hn ?_ (h.atPc _)⟩
  · cases take <;> simp [pos,branch,guard,Option.bind_eq_some_iff] at lo hi ⊢ <;> omega
  · cases take <;> simp [pos] at lo ⊢ <;> omega

def Progress (p : Arm64Policy) (im : Image) (e : State) (g : Graph) (s : State) (i : Arm64Insn) : Prop :=
  (∃ name t q, i = .bl name ∧ step im s i = some t ∧ q ∈ p.targets ∧
    Entry (p.forProc q) im t ∧ ∀ u, Returned im t u → AtNode im e g (resume u)) ∨
  (∀ name, i ≠ .bl name) ∧ DivSafe s i ∧ ((i = .ret ∧ Preserved e s) ∨ (∃ k, i = .brk k) ∨
    i ≠ .ret ∧ ∃ t, step im s i = some t ∧ AtNode im e g t)

theorem branch_pair {pc g} (ok : closed p im.code g = true)
    (layout : Layout im) (hp : s.pc = im.base + 4*pc)
    {take : Bool} {d : Int} {b f : Abs} (ht : take = true → Holds im e ν b s)
    (hfall : take = false → Holds im e ν f s)
    (lo : 0 ≤ (pc : Int) + d) (hn : covers g (((pc : Int) + d).toNat,b) = true)
    (hf : covers g (pc+1,f) = true) :
    ∃ t, branch s take d = some t ∧ AtNode im e g t := by
  cases take
  · exact jump_sound ok layout hp (hfall rfl) (by simp; omega) (by simpa)
  · exact jump_sound ok layout hp (ht rfl) lo hn

set_option maxHeartbeats 900000 in
theorem progress (wf : MemWF im) (he : Entry p im e) (layout : Layout im)
    {pc g next i} (ok : closed p im.code g = true)
    (hp : s.pc = im.base + 4*pc) (h₀ : Holds im e ν a s) (valid : i.valid = true)
    (trans : edges p pc a i = some next) (sub : ∀ n ∈ next, covers g n = true) :
    Progress p im e g s i := by
  unfold edges at trans
  obtain ⟨ν,h⟩ := prep_sound h₀ pc i
  dsimp only at trans
  generalize prep pc i a = a at trans h
  split at trans
  · right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff] at trans
    exact ⟨trivial,.inl ⟨rfl,restored h trans.1⟩⟩
  · exact .inr ⟨by simp,trivial,.inr (.inl ⟨_,rfl⟩)⟩
  · left
    simp [guard,Option.bind_eq_some_iff] at trans
    obtain ⟨⟨q,hq,rfl,borrow⟩,rfl⟩ := trans
    obtain ⟨addr,resolve,dest⟩ := he.linked q hq
    refine ⟨q.name,callState s addr,q,rfl,?_,hq,borrow_sound he h borrow dest,?_⟩
    · simp [step,valid,guard,resolve,callState,State.put]
    · intro u post
      apply at_node (n := (pc+1,afterCall a)) (sub _ (by simp)) _ (return_sound he h post)
      have hi := node_bound ok (n := (pc+1,afterCall a)) (sub _ (by simp))
      have := layout.2
      simp [resume,State.read,post.1.2.1,callState,State.put,Nat.mod_eq_of_lt (show s.pc+4 < 2^64 by omega)]
      omega
  · right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr (.inr ⟨by simp,?_⟩)⟩
    simp [step,guard,valid]
    exact jump_sound ok layout hp h lo (sub _ (by simp))
  · right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr (.inr ⟨by simp,?_⟩)⟩
    simp [step,guard,valid]
    rename_i c k
    cases yes : known a c
    · cases no : known a (inverse c)
      · simp [yes,no] at sub
        exact branch_pair ok layout hp (assume_sound he h h.cmp)
          (fun f => assume_sound he h h.cmp (by rw [inverse_holds,f]; rfl)) lo sub.1 sub.2
      · have f := known_sound h no
        rw [inverse_holds] at f
        simp at f
        rw [f]
        simp [yes,no] at sub
        exact jump_sound ok layout hp h (by simp; omega) (by simpa using sub)
    · rw [known_sound h yes]
      exact jump_sound ok layout hp (assume_sound he h h.cmp (known_sound h yes)) lo (sub _ (by simp [yes]))
  · right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr (.inr ⟨by simp,?_⟩)⟩
    simp only [step,guard,valid]
    simp [Arm64Insn.valid] at valid
    exact branch_pair ok layout hp (fun z => assumeZ_sound he h valid z) (fun z => assumeZ_sound he h valid z)
      lo (sub _ (by simp)) (sub _ (by simp))
  · right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr (.inr ⟨by simp,?_⟩)⟩
    simp only [step,guard,valid]
    simp [Arm64Insn.valid] at valid
    rename_i w n k
    refine branch_pair (b := assumeZ p a w n false) (f := assumeZ p a w n true) ok layout hp
      (fun z => assumeZ_sound he h valid ?_) (fun z => assumeZ_sound he h valid ?_) lo (sub _ (by simp)) (sub _ (by simp))
    · simpa using z
    · simpa using z
  · right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr (.inr ⟨by simp,?_⟩)⟩
    simp [step,guard,valid]
    exact branch_pair ok layout hp (fun _ => h) (fun _ => h) lo (sub _ (by simp)) (sub _ (by simp))
  · right
    refine ⟨?_,?_⟩
    · intro name eq
      subst i
      simp_all
    simp [Option.bind_eq_some_iff] at trans
    obtain ⟨b,adv,rfl⟩ := trans
    obtain ⟨div,t,st,pos,ht⟩ := advance_sound wf he h valid adv
    have nr : i ≠ .ret := by rintro rfl; simp [advance] at adv
    exact ⟨div,.inr (.inr ⟨nr,t,st,at_node (n := (pc+1,b)) (sub _ (by simp)) (by dsimp only; omega) ht⟩)⟩

theorem node_progress (wf : MemWF im) (he : Entry p im e) (layout : Layout im)
    {g} (ok : closed p im.code g = true) (hs : AtNode im e g s) :
    stackOK im s ∧ ReadOnly im e s.bytes ∧ s.x .x18 = e.x .x18 ∧
    ∃ i, fetch im s = some i ∧ Progress p im e g s i := by
  obtain ⟨pc,f,ν,hn,hp,h⟩ := hs
  obtain ⟨_,i,next,hi,valid,trans,sub⟩ := inspect_closed ok hn
  refine ⟨h.stack,h.ro,h.platform,i,?_,progress wf he layout ok hp h valid trans sub⟩
  have := layout.1
  simp [fetch,guard,show im.base ≤ s.pc by omega,show s.pc % 4 = 0 by omega,
    show (s.pc-im.base)/4 = pc by omega,hi]

/-- The shadow stack tracks each entry, including nested calls. A top-level
    RET ends reachability, while a nested RET continues at the saved LR.
    BRK ends it at any depth. -/
inductive Reachable (im : Image) (root : State) : List State → State → Prop where
  | start : Reachable im root [root] root
  | next {fs s t i} : Reachable im root fs s → fetch im s = some i →
      i ≠ .ret → (∀ name, i ≠ .bl name) → step im s i = some t → Reachable im root fs t
  | call {fs s t name} : Reachable im root fs s → fetch im s = some (.bl name) →
      step im s (.bl name) = some t → Reachable im root (t::fs) t
  | pop {fs s t e} : Reachable im root (e::fs) s → fs ≠ [] → fetch im s = some .ret →
      step im s .ret = some t → Reachable im root fs t

def Safe (im : Image) (root : State) : Prop :=
  ∀ e fs s, Reachable im root (e::fs) s →
    stackOK im s ∧ FrameSafe e s ∧ ReadOnly im root s.bytes ∧ s.x .x18 = root.x .x18 ∧
    ∃ i, fetch im s = some i ∧ DivSafe s i ∧ (i = .ret → Returned im e s) ∧
      ((∃ t, step im s i = some t) ∨ ∃ k, i = .brk k)

/-- No reachable instruction faults. -/
theorem Safe.no_fault {im : Image} {root e s : State} {fs : List State}
    (safe : Safe im root) (reach : Reachable im root (e::fs) s) :
    ∃ i, fetch im s = some i ∧ exec im s i ≠ .fault := by
  obtain ⟨_,_,_,_,i,hi,_,_,⟨t,st⟩ | ⟨k,rfl⟩⟩ := safe e fs s reach
  · exact ⟨i,hi,by simp [exec_step st]⟩
  · exact ⟨_,hi,by simp [exec]⟩

/-- A trap leaves the stack in bounds, every callee-saved register intact or
    saved in the active frame, and all read-only memory unchanged. -/
theorem Safe.trap {im : Image} {root e s : State} {fs : List State} {k : UInt16}
    (safe : Safe im root) (reach : Reachable im root (e::fs) s) (_ : fetch im s = some (.brk k)) :
    exec im s (.brk k) = .trap s k ∧ (∀ t, step im s (.brk k) ≠ some t) ∧
    stackOK im s ∧ FrameSafe e s ∧ ReadOnly im root s.bytes ∧ s.x .x18 = root.x .x18 := by
  obtain ⟨hs,frame,ro,platform,_⟩ := safe e fs s reach
  exact ⟨(brk_terminal im s k).1,(brk_terminal im s k).2,hs,frame,ro,platform⟩

-- The return continuation is universal over all states satisfying the
-- callee's postcondition. No execution fuel or termination assumption.
inductive Active (im : Image) (root : State) (cert : Arm64Cert) : List State → State → Prop where
  | frame {e s fs g p} :
      Entry p im e → ReadOnly im root e.bytes → e.x .x18 = root.x .x18 →
      closed p im.code g = true →
      (∀ q ∈ p.targets, checkProc (p.forProc q) cert im.code = true) →
      AtNode im e g s →
      (fs ≠ [] → ∀ u, Returned im e u → Active im root cert fs (resume u)) →
      Active im root cert (e::fs) s

theorem activate {root fs cert} (he : Entry p im e) (ro : ReadOnly im root e.bytes)
    (platform : e.x .x18 = root.x .x18) (ok : checkProc p cert im.code = true)
    (targets : ∀ q ∈ p.targets, checkProc (p.forProc q) cert im.code = true)
    (k : fs ≠ [] → ∀ u, Returned im e u → Active im root cert fs (resume u)) :
    Active im root cert (e::fs) e := by
  have ok := (Bool.and_eq_true_iff.mp ok).2
  refine .frame he ro platform ok targets ?_ k
  simp only [closed,Bool.and_eq_true] at ok
  exact at_node ok.1 he.pc (initial (ν := fun _ => 0) he)

theorem arm64_certify_sound {cert} (ok : arm64_certify p cert im.code = true)
    (wf : MemWF im) (layout : Layout im) (he : Entry p im e) : Safe im e := by
  simp only [arm64_certify,Bool.and_eq_true,List.all_eq_true] at ok
  have inv {fs s} (reach : Reachable im e fs s) : Active im e cert fs s := by
    induction reach with
    | start => exact activate he (fun _ _ _ _ _ _ => rfl) rfl ok.1 ok.2 (by simp)
    | next _ hf nr nc st ih =>
      cases ih with
      | frame entry ro hx cl targets node k =>
        obtain ⟨_,_,_,_,fi,post⟩ := node_progress wf entry layout cl node
        rw [hf] at fi
        cases fi
        rcases post with ⟨name,_,_,eq,_⟩ | ⟨_,_,⟨eq,_⟩ | ⟨_,rfl⟩ | ⟨_,_,ht,hn⟩⟩
        · exact False.elim (nc name eq)
        · contradiction
        · exact absurd st ((brk_terminal ..).2 _)
        · rw [st] at ht; cases ht; exact .frame entry ro hx cl targets hn k
    | @call _ source target _ _ hf st ih =>
      cases ih with
      | @frame entry s fs g p ent ro hx cl targets node k =>
        obtain ⟨_,hr,hx',_,fi,post⟩ := node_progress wf ent layout cl node
        rw [hf] at fi
        cases fi
        rcases post with ⟨name,t,q,_,ht,hq,child,cont⟩ | ⟨nc,_⟩
        · rw [st] at ht
          cases ht
          have data : target.bytes = source.bytes ∧ target.x .x18 = source.x .x18 := by
            simp [step,guard,Option.bind_eq_some_iff] at st
            obtain ⟨_,_,_,rfl⟩ := st
            simp [State.put]
          apply activate child _ (data.2.trans (hx'.trans hx)) (targets q hq) targets
          · intro _ u hu
            exact .frame ent ro hx cl targets (cont u hu) k
          · rw [data.1]
            exact ro.trans (s := entry) hr
        · exact False.elim (nc _ rfl)
    | pop _ ne hf st ih =>
      cases ih with
      | frame ent ro hx cl targets node k =>
        obtain ⟨_,hr,hx',_,fi,post⟩ := node_progress wf ent layout cl node
        rw [hf] at fi
        cases fi
        rcases post with ⟨_,_,_,eq,_⟩ | ⟨_,_,⟨_,pres⟩ | ⟨_,eq⟩ | ⟨nr,_⟩⟩
        · contradiction
        · obtain ⟨_,_,_,_,_,h⟩ := node
          cases st
          exact k ne _ ⟨pres,hr,h.caller,hx'⟩
        · contradiction
        · contradiction
  intro entry fs s reach
  cases inv reach with
  | frame ent ro hx cl targets node k =>
    obtain ⟨hs,hr,hx',i,hi,post⟩ := node_progress wf ent layout cl node
    obtain ⟨_,_,_,hg,_,h⟩ := node
    refine ⟨hs,h.frameSafe (inspect_closed cl hg).1,ro.trans (s := entry) hr,hx'.trans hx,i,hi,?_⟩
    rcases post with ⟨_,t,_,rfl,st,_⟩ | ⟨_,div,⟨rfl,pres⟩ | ⟨k,rfl⟩ | ⟨ne,t,st,_⟩⟩
    · exact ⟨trivial,by simp,.inl ⟨t,st⟩⟩
    · exact ⟨div,fun _ => ⟨pres,hr,h.caller,hx'⟩,.inl ⟨_,rfl⟩⟩
    · exact ⟨trivial,by simp,.inr ⟨k,rfl⟩⟩
    · exact ⟨div,fun eq => False.elim (ne eq),.inl ⟨t,st⟩⟩

theorem Safe.immutable_slice (he : Entry p im e) (safe : Safe im e)
    {l} (hl : l ∈ p.slices) (ro : l.write = false) {entry fs} (reach : Reachable im e (entry::fs) s)
    {i : Nat} (hi : i < (l.count.read e).toNat * l.stride) :
    s.bytes ((l.base.read e).toNat+i) = e.bytes ((l.base.read e).toNat+i) := by
  obtain ⟨_,_,_,r,hr,base,len,_,_,perm,_⟩ := he.slices l hl
  exact (safe entry fs s reach).2.2.1 r hr (perm.trans ro) _ (by rw [base]; omega)
    (by rw [base,len]; omega)

end MallowCert.Arm64
