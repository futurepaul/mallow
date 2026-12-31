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
    The certificate supplies widening points. A separate closure pass checks
    every inferred assertion, including all back edges, before acceptance. -/
abbrev R := Arm64Reg
def regs : List R := [.x0,.x1,.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x9,.x10,.x11,
  .x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,
  .x25,.x26,.x27,.x28,.x29,.x30,.sp,.xzr]

theorem mem_regs (r : R) : r ∈ regs := by cases r <;> decide

-- Symbol IDs: entry registers 0..30, loop index 31, zero 32, entry SP 33,
-- u32 and byte projections at 34 and 65, differences of entry registers
-- at 96 (32×32 slots), then constants at 1120.
def env (e : State) (j : X) (i : Nat) : X :=
  if i == 31 then j else
  if i == 33 then e.sp else
  if i ≥ 1120 then BitVec.ofNat 64 (i-1120) else
  if i ≥ 96 then e.read (regs[(i-96)/32]?.getD .xzr) - e.read (regs[(i-96)%32]?.getD .xzr) else
  if i ≥ 65 then e.read (regs[i-65]?.getD .xzr) &&& 255 else
  if i ≥ 34 then clip .w32 (e.read (regs[i-34]?.getD .xzr)) else
  e.read (regs[i]?.getD .xzr)

theorem env_const (e : State) (j : X) (n : Nat) :
    env e j (1120+n) = BitVec.ofNat 64 n := by
  simp [env,show 1120+n ≠ 31 by omega, show 1120+n ≠ 33 by omega]

def diffId (hi lo : Nat) := 96 + (hi*32+lo)

theorem env_diff {hi lo : Nat} (hh : hi < 31) (hl : lo < 31) (e : State) (j : X) :
    env e j (diffId hi lo) = env e j hi - env e j lo := by
  simp (disch := omega) [env,diffId,show (hi*32+lo)/32 = hi by omega,
    show (hi*32+lo)%32 = lo by omega]
  repeat first | rfl | omega | split

def Arm64Reg.entryId (r : R) : Nat := if r = .xzr then 32 else r.code.toNat

theorem env_entry (e : State) (j : X) (r : R) (h : r ≠ .sp) :
    env e j r.entryId = e.read r := by cases r <;> first | rfl | contradiction

structure Slice where
  base : R
  count : R
  stride : Nat
  write : Bool
  deriving DecidableEq

structure DataGrant where
  name : String
  size : Nat
  write : Bool
  deriving DecidableEq

structure PtrGrant where
  base : R
  size : Nat
  write : Bool
  deriving DecidableEq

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

def handles (ss : List Slice) (ps : List PtrGrant) : List (R × Bool) :=
  ss.map (fun l => (l.base,l.write)) ++ ps.map (fun l => (l.base,l.write))

/-- The ABI contract is independent of the untrusted certificate. Slice
    lengths count elements. The signed object-size bound permits proving
    small positive index increments cannot wrap after a bounds check. -/
structure Entry (p : Arm64Policy) (im : Image) (e : State) : Prop where
  pc : e.pc = im.base + 4*p.start
  linked : ∀ q ∈ p.targets, ∃ x, im.resolve q.name = some x ∧ x.toNat = im.base + 4*q.start
  stack : stackOK im e
  space : im.stackLo + p.stackBytes ≤ e.sp.toNat
  bounds : ∀ i, i ≠ 31 → (p.bounds i).1.contains (env e 0 i) ∧
    (p.bounds i).2.contains (env e 0 i)
  -- A writable contract cannot reuse one physical region for two
  -- arguments. MemWF then separates different regions by their full spans.
  distinct : ∀ l ∈ handles p.slices p.ptrs, ∀ r ∈ handles p.slices p.ptrs,
    l.1 ≠ r.1 → (l.2 = true ∨ r.2 = true) → e.read l.1 ≠ e.read r.1
  slices : ∀ l ∈ p.slices, l.base ≠ .sp ∧ l.count ≠ .sp ∧
    (e.read l.count).toNat < 2^63 ∧
    ∃ r ∈ im.regions, r.base = e.read l.base ∧ r.len = (e.read l.count).toNat * l.stride ∧
      r.alive = true ∧ r.inFlight = false ∧
      r.writable = l.write ∧ (l.write = true → r.fields = [])

  args : ∀ arg ∈ p.args, e.sp.toNat + arg.1 + arg.2 ≤ im.stackHi ∧
    ∀ i < arg.2, e.initialized (e.sp.toNat + arg.1 + i) = true
  ptrs : ∀ l ∈ p.ptrs, l.base ≠ .sp ∧
    ∃ r ∈ im.regions, r.base = e.read l.base ∧ r.len = l.size ∧
      r.alive = true ∧ r.inFlight = false ∧
      r.writable = l.write ∧ (l.write = true → r.fields = [])
  globals : ∀ l ∈ p.globals, ∃ r ∈ im.regions, im.resolve l.name = some r.base ∧
    r.len = l.size ∧ r.alive = true ∧ r.inFlight = false ∧
    r.writable = l.write ∧ (l.write = true → r.fields = [])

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
  | .localAddr depth i k d => x = ρ 33 - BitVec.ofNat 64 depth + (ρ i <<< k) + BitVec.ofNat 64 d
  | .page name => ∃ v, im.resolve name = some v ∧ x = v &&& 0xfffffffffffff000
  | .dataAddr name i k d => ∃ v, im.resolve name = some v ∧ x = v + (ρ i <<< k) + BitVec.ofNat 64 d
  | .test cmp c => x ≠ 0 → ∃ f, CmpDen ρ f cmp ∧ f.holds c = true
  | .bits iv tn => iv.contains x ∧ tn.contains x

structure Abs where
  reg : R → Value := fun r => .ref r.entryId
  cmp : Option (Nat × X × Nat) := none
  edges : List DiffEdge := []
  pairs : List (R × R) := []
  locals : Nat := 0
  init : List Nat := []

def Saved (e : State) (bytes : Nat → UInt8) (pos : Nat) : List (R × R) → Prop
  | [] => True
  | (a,b) :: tail => loadBytes bytes pos 16 = e.read b ++ e.read a ∧ Saved e bytes (pos+16) tail

def ReadOnly (im : Image) (e : State) (bytes : Nat → UInt8) : Prop :=
  ∀ r ∈ im.regions, r.writable = false → ∀ i, r.base.toNat ≤ i → i < r.base.toNat + r.len →
    bytes i = e.bytes i

def Caller (im : Image) (e s : State) : Prop :=
  ∀ i, e.sp.toNat ≤ i → i < im.stackHi →
    s.bytes i = e.bytes i ∧ (e.initialized i = true → s.initialized i = true)

structure Holds (im : Image) (e : State) (j : X) (a : Abs) (s : State) : Prop where
  reg : ∀ r, r ≠ .sp → Value.den im (env e j) (s.read r) (a.reg r)
  cmp : CmpDen (env e j) s.nzcv a.cmp
  edges : ∀ d ∈ a.edges, d.holds (env e j)
  stack : stackOK im s
  depth : s.sp.toNat + a.locals + a.pairs.length * 16 = e.sp.toNat
  saved : Saved e s.bytes (s.sp.toNat + a.locals) a.pairs
  ro : ReadOnly im e s.bytes
  platform : s.x .x18 = e.x .x18
  init : ∀ i ∈ a.init, s.initialized (s.sp.toNat+i) = true
  caller : Caller im e s
  vec : ∀ r ∈ savedV, (s.v r).truncate 64 = (e.v r).truncate 64

variable {p : Arm64Policy} {im : Image} {e s : State} {j : X} {a : Abs}

theorem initial (he : Entry p im e) : Holds im e 0 {} e :=
  ⟨fun r hr => (env_entry e 0 r hr).symm, trivial, by simp, he.stack, by simp,
   trivial, fun _ _ _ _ _ _ => rfl, rfl, by simp, fun _ _ _ => ⟨rfl,id⟩, fun _ _ => rfl⟩

theorem Holds.atPc (h : Holds im e j a s) (pc : Nat) : Holds im e j a {s with pc} :=
  ⟨h.reg,h.cmp,h.edges,h.stack,h.depth,h.saved,h.ro,h.platform,h.init,h.caller,h.vec⟩

def put (a : Abs) (d : R) (v : Value) : Option Abs :=
  if d = .sp ∨ d = .x18 then none else
  if d = .xzr then some a else some {a with reg := fun r => if r = d then v else a.reg r}

theorem Holds.putX {d : R} {x : X} {v : Value} {b : Abs}
    (h : Holds im e j a s) (hv : v.den im (env e j) x) (ok : put a d v = some b) :
    Holds im e j b (s.put d x) := by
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
    refine ⟨?_,h.cmp,h.edges,h.stack,h.depth,h.saved,h.ro,?_,h.init,h.caller,h.vec⟩
    · intro r hr
      by_cases eq : r = d
      · subst r
        simpa [State.read, hr, hz]
      · simpa [State.read, hr, eq] using h.reg r hr
    · simp [Ne.symm hd.2, h.platform]

theorem Holds.putQ {d : Arm64VReg} {x : Q} (h : Holds im e j a s) (hd : d ∉ savedV) :
    Holds im e j a (s.putV d x) := by
  refine ⟨h.reg,h.cmp,h.edges,h.stack,h.depth,h.saved,h.ro,h.platform,h.init,h.caller,?_⟩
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

theorem store_load (s : State) (pos : Nat) (v : Q) :
    loadBytes (s.store pos 16 v).bytes pos 16 = v := by
  have byte (i : Nat) (hi : i < 16) :
      (s.store pos 16 v).bytes (pos+i) = (v >>> (8*i)).toNat.toUInt8 := by
    simp [State.store,hi]
  have cast (x : Q) : BitVec.ofNat 128 x.toNat.toUInt8.toNat = (x.truncate 8).zeroExtend 128 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate,BitVec.zeroExtend,Nat.toUInt8,UInt8.ofNat, UInt8.toNat]
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  have partialLoad (n : Nat) (hn : n ≤ 16) :
      (loadBytes (s.store pos 16 v).bytes pos n).getLsbD i =
        (decide (i < 8*n) && v.getLsbD i) := by
    induction n with
    | zero => simp [loadBytes]
    | succ n ih =>
      unfold loadBytes at *
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
        BitVec.getLsbD_or,ih (by omega),byte n (by omega),cast]
      by_cases lt : i < 8*n
      · simp [lt,show i < 8*(n+1) by omega]
      · simp only [BitVec.getLsbD_shiftLeft, BitVec.truncate,BitVec.zeroExtend,
          BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight]
        simp [lt,hi,show i-8*n < 128 by omega,show 8*n+(i-8*n) = i by omega,
          show (i-8*n < 8) ↔ (i < 8*(n+1)) by omega]
  simpa [hi] using partialLoad 16 (by decide)

theorem ro_stack (wf : MemWF im) (h : ReadOnly im e s.bytes)
    {pos n} (lo : im.stackLo ≤ pos) (hi : pos + n ≤ im.stackHi) (v : Q) :
    ReadOnly im e (s.store pos n v).bytes := by
  intro r hr hw i hi₁ hi₂
  have sep := (wf.2.2.2 r hr).2
  simp [State.store, show ¬ (pos ≤ i ∧ i < pos+n) by omega, h r hr hw i hi₁ hi₂]

def pushPair (p : Arm64Policy) (a : Abs) (u v : R) : Option Abs := do
  guard (a.locals = 0 ∧ (a.pairs.length + 1)*16 ≤ p.stackBytes ∧ u ≠ .sp ∧ v ≠ .sp ∧
    a.reg u = .ref u.entryId ∧ a.reg v = .ref v.entryId)
  return {a with init := [], pairs := (u,v) :: a.pairs}

theorem Holds.pristine (h : Holds im e j a s) {r : R} (hr : r ≠ .sp)
    (hv : a.reg r = .ref r.entryId) : s.read r = e.read r := by
  simpa [hv,Value.den,env_entry e j r hr] using h.reg r hr

theorem push_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e j a s)
    {u v b} (ok : pushPair p a u v = some b) :
    im.stackLo + 16 ≤ s.sp.toNat ∧ Holds im e j b
      (({s with sp := s.sp - 16} : State).store (s.sp.toNat-16) 16 (s.read v ++ s.read u)) := by
  simp [pushPair,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨hl,hs,hu,hv,ru,rv⟩,rfl⟩ := ok
  obtain ⟨_,hi,al⟩ := h.stack
  have dep := h.depth
  have := he.space
  have lo : im.stackLo + 16 ≤ s.sp.toNat := by omega
  have sp : (s.sp - 16).toNat = s.sp.toNat - 16 := by
    rw [BitVec.toNat_sub]; simp; omega
  refine ⟨lo, ?_, h.cmp, h.edges, ?_, ?_, ?_, ?_, h.platform, by simp, ?_, h.vec⟩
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
  return {b with init := [], pairs := a.pairs.tail}

theorem put_frame {d v b} (ok : put a d v = some b) :
    b.locals = a.locals ∧ b.pairs = a.pairs ∧ ∀ s x, (State.put s d x).sp = s.sp := by
  unfold put at ok
  split at ok
  · contradiction
  rename_i hd
  simp at hd
  split at ok <;> simp only [Option.some.injEq] at ok <;> subst b <;>
    simp [State.put,hd.1] <;> grind

theorem pop_sound (he : Entry p im e) (h : Holds im e j a s) {u v b}
    (ok : popPair a u v = some b) :
    s.sp.toNat + 16 ≤ im.stackHi ∧
    let w := s.load s.sp.toNat 16
    Holds im e j b { (s.put u (w.truncate 64)).put v ((w >>> 64).truncate 64) with sp := s.sp + 16 } := by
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
  have mid := h.putX (v := .ref u.entryId) (x := e.read u) (env_entry e j u hu).symm ht
  have fin := mid.putX (v := .ref v.entryId) (x := e.read v) (env_entry e j v hv).symm hb
  refine ⟨by omega, ?_,fin.cmp,fin.edges,?_,?_,?_,fin.ro,fin.platform,by simp,fin.caller,fin.vec⟩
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
  return {a with init := [], locals := if sub then a.locals+n else a.locals-n}

theorem adjust_sound (he : Entry p im e) (h : Holds im e j a s)
    {sub b} {v : X} (ok : adjust p a sub v.toNat = some b) :
    Holds im e j b {s with sp := if sub then s.sp - v else s.sp + v} := by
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
  refine ⟨?_,h.cmp,h.edges,eq.2,eq.1 ▸ ?_,?_,h.ro,h.platform,by simp,h.caller,h.vec⟩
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

def Span (im : Image) (a : Abs) (s : State) (pos n : Nat) (wr : Bool) : Prop :=
  im.access s pos n wr = true ∧ pos+n < 2^64 ∧
  (wr = true → pos+n ≤ s.sp.toNat+a.locals ∨ im.stackHi ≤ pos)

theorem Holds.store {pos n v} (h : Holds im e j a s) (wf : MemWF im)
    (he : Entry p im e) (hs : Span im a s pos n true) : Holds im e j a (s.store pos n v) := by
  obtain ⟨acc,_,sep⟩ := hs
  have := h.depth
  have top := he.stack.2.1
  have bound := sep rfl
  refine ⟨h.reg,h.cmp,h.edges,h.stack,h.depth,?_,?_,h.platform,?_,?_,h.vec⟩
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

def mark (a : Abs) (base : R) (off size : Nat) : Abs :=
  if base = .sp then
    {a with init := (List.range size).map (off+·) ++ a.init.filter fun i => i < off || i ≥ off+size}
  else a

theorem Holds.markStore {base : R} {off size : Nat} {v}
    (h : Holds im e j a s) (wf : MemWF im) (he : Entry p im e)
    (hs : Span im a s ((s.read base).toNat + off) size true) :
    Holds im e j (mark a base off size) (s.store ((s.read base).toNat + off) size v) := by
  have u := h.store (v := v) wf he hs
  unfold mark
  split
  · subst base
    refine ⟨u.reg,u.cmp,u.edges,u.stack,u.depth,u.saved,u.ro,u.platform,?_,u.caller,u.vec⟩
    intro i hi
    simp at hi
    rcases hi with ⟨k,hk,rfl⟩ | old
    · simp [State.store, State.read]; omega
    · exact u.init _ old.1
  · exact u

-- A constant, a normalized byte argument, or a comparison against a
-- constant can bound an index even when no slice-length register exists.
def upper (a : Abs) (i : Nat) : Nat :=
  if i = 32 then 0 else if i ≥ 1120 then i-1120 else
  match a.edges.find? (fun d => d.lhs == i && d.rhs ≥ 1120) with
  | some d => d.rhs-1120-d.offset
  | none => if 65 ≤ i ∧ i < 96 then 255 else 2^64-1

theorem upper_sound (h : Holds im e j a s) (i : Nat) :
    (env e j i).toNat ≤ upper a i := by
  unfold upper
  split
  · subst i; exact Nat.le_refl 0
  split
  · rename_i hi
    simp [env,hi,show i ≠ 31 by omega,show i ≠ 33 by omega]
    exact Nat.mod_le _ _
  split
  · rename_i d hd
    have bound := h.edges d (List.mem_of_find?_eq_some hd)
    have tests := List.find?_some hd
    simp at tests
    have lim : 1120 ≤ d.rhs := tests.2
    unfold DiffEdge.holds at bound
    rw [tests.1,← Nat.add_sub_of_le lim,env_const,BitVec.toNat_ofNat] at bound
    have := Nat.mod_le (d.rhs-1120) (2^64)
    omega
  · split
    · rename_i hi
      simp [env,hi.1,show ¬i ≥ 96 by omega,show ¬i ≥ 1120 by omega,show i ≠ 31 by omega,show i ≠ 33 by omega,BitVec.toNat_and]
      exact Nat.and_le_right
    · have := (env e j i).isLt; omega

def ptrOK (p : Arm64Policy) (id off n : Nat) (wr : Bool) : Bool :=
  p.ptrs.any fun l => id == l.base.entryId && off+n ≤ l.size && (!wr || l.write)

theorem fixed_span (wf : MemWF im) (h : Holds im e j a s) {r : Region} (hm : r ∈ im.regions)
    (live : r.alive = true) (free : r.inFlight = false) {pos n wr}
    (write : wr = true → r.writable = true ∧ r.fields = [])
    (lo : r.base.toNat ≤ pos) (hi : pos+n ≤ r.base.toNat+r.len) :
    Span im a s pos n wr := by
  obtain ⟨lim,sep⟩ := wf.2.2.2 r hm
  refine ⟨?_, by omega, fun _ => by have := h.stack.1; omega⟩
  rw [Image.access,Bool.or_eq_true]
  right
  apply List.any_eq_true.mpr
  refine ⟨r,hm,?_⟩
  cases wr
  · simp [live,free,lo,hi]
  · obtain ⟨w,f⟩ := write rfl
    simp [live,free,lo,hi,w,f,rawWriteOK]

theorem ptr_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e j a s)
    {b off n wr} (ok : ptrOK p b off n wr = true) :
    Span im a s ((env e j b).toNat + off) n wr ∧ (env e j b).toNat + off < 2^64 := by
  simp [ptrOK] at ok
  obtain ⟨l,hl,⟨rfl,fit⟩,write⟩ := ok
  obtain ⟨hb,r,hm,rb,rl,live,free,perm,rw'⟩ := he.ptrs l hl
  rw [env_entry e j _ hb,← rb]
  have := (wf.2.2.2 r hm).1
  refine ⟨fixed_span wf h hm live free ?_ (by omega) (by omega),by omega⟩
  intro hw
  have yes : l.write = true := by simp [hw] at write; exact write
  exact ⟨perm.trans yes,rw' yes⟩

def initializedRange (a : Abs) (start size : Nat) : Bool :=
  (List.range size).all fun i => a.init.contains (start+i)

def addrOK (p : Arm64Policy) (a : Abs) (base : R) (off n : Nat) (wr : Bool) : Bool :=
  if base = .sp then decide ((off+n ≤ a.locals ∧ (wr = true ∨ ∀ i ∈ List.range n, off+i ∈ a.init)) ∨
    (wr = false ∧ ∃ arg ∈ p.args, off = a.locals + a.pairs.length*16 + arg.1 ∧ n = arg.2))
  else match a.reg base with
  | .ref b => ptrOK p b off n wr
  | .plus b v => ptrOK p b (v.toNat+off) n wr
  | .localAddr depth i k d =>
    let size := upper a i * 2^k + n
    depth == a.locals + a.pairs.length*16 && d+off+size ≤ a.locals &&
      (wr || initializedRange a (d+off) size)
  | .dataAddr name i k d => p.globals.any fun l =>
    name == l.name && upper a i * 2^k + d + off + n ≤ l.size && (!wr || l.write)
  | .addr b low i k d => p.slices.any fun l =>
    b == l.base.entryId && k == l.stride && decide (0 < k ∧ k < 2^64) && (!wr || l.write) &&
    (if low == 32 then proveDiffLe i l.count.entryId ((d+off+n+l.stride-1) / l.stride) a.edges
     else low < 31 && l.count.entryId < 31 && proveDiffLe low l.count.entryId 0 a.edges &&
       proveDiffLe i (diffId l.count.entryId low) ((d+off+n+l.stride-1) / l.stride) a.edges)
  | _ => false

set_option maxHeartbeats 900000 in
theorem addr_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e j a s)
    {base off n wr} (ok : addrOK p a base off n wr = true) :
    Span im a s ((s.read base).toNat + off) n wr := by
  unfold addrOK at ok
  split at ok
  · subst base
    simp only [decide_eq_true_eq] at ok
    have := h.depth
    have := he.stack.2.1
    have := wf.2.1
    rcases ok with ok|⟨rfl,arg,ha,rfl,rfl⟩
    case inr =>
      have dep := h.depth
      have eq : s.sp.toNat + (a.locals + a.pairs.length*16 + arg.1) = e.sp.toNat + arg.1 := by omega
      obtain ⟨hi,init⟩ := he.args arg ha
      simp only [Span,State.read,beq_self_eq_true,ite_true,eq,Image.access,Bool.or_eq_true,
        Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq]
      refine ⟨.inl ⟨⟨by omega,hi⟩,.inr ?_⟩,by omega,by simp⟩
      intro i hi'
      exact (h.caller _ (by omega) (by omega)).2 (init i hi')
    have init : wr = true ∨ ∀ i < n, s.initialized (s.sp.toNat + off + i) = true := by
      rcases ok.2 with r | r
      · exact .inl r
      · exact .inr fun i hi => by rw [Nat.add_assoc]; exact h.init _ (r i (List.mem_range.mpr hi))
    simp [Span,State.read,Image.access, List.all_eq_true, init]; omega
  · rename_i nb
    have hr := h.reg base nb
    split at ok <;> try contradiction
    · rename_i b hv
      rw [hv,Value.den] at hr
      rw [hr]
      exact (ptr_sound wf he h ok).1
    · rename_i b v hv
      rw [hv,Value.den] at hr
      obtain ⟨span,lim⟩ := ptr_sound wf he h ok
      rw [hr,BitVec.toNat_add,Nat.mod_eq_of_lt (by omega),Nat.add_assoc]
      exact span
    · rename_i depth i k d hv
      rw [hv,Value.den] at hr
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.or_eq_true] at ok
      obtain ⟨⟨dep,fit⟩,init⟩ := ok
      have := h.depth
      have := he.stack.2.1
      have := wf.2.1
      have bound := Nat.mul_le_mul_right (2^k) (upper_sound h i)
      have eq : (s.read base).toNat = s.sp.toNat + (env e j i).toNat * 2^k + d := by
        rw [hr,show env e j 33 = e.sp from rfl,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_sub,
          BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show depth < 2^64 by omega)]
        rw [show 2^64-depth+e.sp.toNat = s.sp.toNat+2^64 by omega,Nat.add_mod_right]
        repeat rw [Nat.mod_eq_of_lt (by omega)]
      rw [eq]
      refine ⟨?_, by omega, fun _ => by omega⟩
      rw [Image.access,Bool.or_eq_true]
      left
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,List.all_eq_true,List.mem_range]
      refine ⟨⟨by omega,by omega⟩,init.imp_right ?_⟩
      intro good r hr'
      simp [initializedRange] at good
      rw [show s.sp.toNat + (env e j i).toNat * 2^k + d + off + r =
          s.sp.toNat + (d+off+((env e j i).toNat * 2^k+r)) by omega]
      exact h.init _ (good _ (by omega))
    · rename_i name i k d hv
      rw [hv,Value.den] at hr
      obtain ⟨v,resolve,eq⟩ := hr
      simp [List.any_eq_true] at ok
      obtain ⟨l,hl,⟨rfl,fit⟩,write⟩ := ok
      obtain ⟨r,hm,rb,rl,live,free,perm,rw'⟩ := he.globals l hl
      rw [rb] at resolve
      cases resolve
      have := (wf.2.2.2 r hm).1
      have bound := Nat.mul_le_mul_right (2^k) (upper_sound h i)
      rw [eq,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
      repeat rw [Nat.mod_eq_of_lt (by omega)]
      refine fixed_span wf h hm live free ?_ (by omega) (by omega)
      intro hw
      have yes : l.write = true := by simp [hw] at write; exact write
      exact ⟨perm.trans yes,rw' yes⟩
    rename_i b low i k d hv
    rw [hv,Value.den] at hr
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨l,hl,⟨⟨⟨rfl',scale⟩,range'⟩,write⟩,diff⟩ := ok
    obtain ⟨hb,hc,_,r,hm,rb,rl,live,free,perm,rw'⟩ := he.slices l hl
    have nowrap := (wf.2.2.2 r hm).1
    have bound : (env e j low + env e j i).toNat + ((d+off+n+l.stride-1) / l.stride) ≤
        (env e j l.count.entryId).toNat := by
      split at diff
      · subst low
        simp only [show env e j 32 = 0#64 from rfl,BitVec.zero_add]
        exact proveDiffLe_sound _ _ _ _ _ h.edges diff
      · simp only [Bool.and_eq_true,decide_eq_true_eq] at diff
        obtain ⟨⟨⟨hlow,hcount⟩,order⟩,diff⟩ := diff
        have le := proveDiffLe_sound _ _ _ _ _ h.edges order
        have lt := proveDiffLe_sound _ _ _ _ _ h.edges diff
        rw [env_diff hcount hlow,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)] at lt
        rw [BitVec.toNat_add]
        have := Nat.mod_le ((env e j low).toNat + (env e j i).toNat) (2^64)
        omega
    rw [env_entry e j _ hc] at bound
    rw [rfl',env_entry e j _ hb,← rb] at hr
    have fit := Nat.mul_le_mul_right l.stride bound
    rw [Nat.add_mul,← rl] at fit
    have pad : d+off+n ≤ ((d+off+n+l.stride-1) / l.stride) * l.stride := by
      have pos : 0 < l.stride := scale ▸ (of_decide_eq_true range').1
      have mod := Nat.mod_lt (d+off+n+l.stride-1) pos
      have decomp := Nat.div_add_mod (d+off+n+l.stride-1) l.stride
      rw [Nat.mul_comm]
      omega
    have loc : (s.read base).toNat = r.base.toNat + (env e j low + env e j i).toNat * l.stride + d := by
      rw [hr,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (of_decide_eq_true range').2,scale,BitVec.toNat_ofNat]
      repeat rw [Nat.mod_eq_of_lt (by omega)]
    rw [loc]
    refine ⟨?_,by omega,?_⟩
    · rw [Image.access,Bool.or_eq_true]
      right
      apply List.any_eq_true.mpr
      refine ⟨r,hm,?_⟩
      cases wr
      · simp [live,free,-BitVec.toNat_add]; omega
      · have yes : l.write = true := by simpa using write
        have writable := perm.trans yes
        have fields := rw' yes
        simp [live,free,writable,fields,rawWriteOK,-BitVec.toNat_add]; omega
    · intro _
      have := (wf.2.2.2 r hm).2
      have := h.stack.1
      omega

theorem scaled_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e j a s)
    {base} {off : BitVec 12} {n wr} (nb : base ≠ Arm64Reg.xzr)
    (ok : addrOK p a base (off.toNat*n) n wr = true) :
    let pos := (s.read base).toNat + off.toNat*n
    address im s base (.scaled off) n wr = some pos ∧ Span im a s pos n wr := by
  have good := addr_sound wf he h ok
  refine ⟨?_,good⟩
  have hi := good.2.1
  simp [address,guard,nb,good.1,hi]

def width : Arm64Width → Width | .w32 => .w32 | .w64 => .w64

def Value.range (p : Arm64Policy) : Value → Interval × Tnum
  | .ref i => if i == 31 then (.full,.unknown) else p.bounds i
  | .lit k => (.singleton k,.const k)
  | .bits iv tn => (iv,tn)
  | _ => (.full,.unknown)

def excludes (p : Arm64Policy) (v : Value) (w : Arm64Width) (k : X) : Bool :=
  let (iv,tn) := v.range p
  (k &&& ~~~tn.mask) != clip w tn.val ||
    (iv.hi ≤ (width w).mask64 && (k < iv.lo || iv.hi < k))

theorem exclude_sound (he : Entry p im e) {v : Value} {x k w}
    (hv : v.den im (env e j) x) (ok : excludes p v w k = true) : clip w x ≠ k := by
  have rng : (v.range p).1.contains x ∧ (v.range p).2.contains x := by
    have full : Interval.full.contains x ∧ Tnum.unknown.contains x := by
      constructor
      · simp [Interval.full,Interval.contains,BitVec.le_def]; omega
      · change x &&& ~~~(BitVec.allOnes 64) = 0
        simp
    cases v <;> simp only [Value.den,Value.range] at hv ⊢ <;> try assumption
    · rename_i i
      split
      · exact full
      · rename_i hi
        simp at hi
        rw [hv]
        simpa [env,hi] using he.bounds i hi
    · subst x; simp [Interval.singleton,Interval.contains,Tnum.const,Tnum.contains]; exact BitVec.and_allOnes
  obtain ⟨⟨lo,hi⟩,bits⟩ := rng
  intro eq
  subst k
  simp only [excludes,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
  rcases ok with ne | ⟨cap,out⟩
  · apply ne
    unfold Tnum.contains at bits
    rw [← bits]
    cases w
    · change x &&& 0xffffffff#64 &&& _ = (x &&& _) &&& 0xffffffff#64
      rw [BitVec.and_assoc,BitVec.and_assoc,BitVec.and_comm (x := 0xffffffff#64)]
    · rfl
  · have id : clip w x = x := by
      cases w
      · apply BitVec.eq_of_toNat_eq
        have lim : x.toNat ≤ 2^32 - 1 := Nat.le_trans hi cap
        change (x &&& 0xffffffff#64).toNat = x.toNat
        rw [BitVec.toNat_and]
        exact (Nat.and_two_pow_sub_one_eq_mod _ 32).trans (Nat.mod_eq_of_lt (by omega))
      · rfl
    rw [id] at out
    rcases out with bad | bad
    · exact (Nat.not_lt_of_ge lo) bad
    · exact (Nat.not_lt_of_ge hi) bad

def minInt (w : Arm64Width) : X := 1 <<< (w.bits - 1)

def DivSafe (s : State) : Arm64Insn → Prop
  | .alu .udiv w _ _ m => clip w (s.read m) ≠ 0
  | .alu .sdiv w _ n m => clip w (s.read m) ≠ 0 ∧
    (clip w (s.read n) ≠ minInt w ∨ clip w (s.read m) ≠ (width w).mask64)
  | _ => True

def divOK (p : Arm64Policy) (a : Abs) (w : Arm64Width) (n m : R) : Alu → Bool
  | .udiv => excludes p (a.reg m) w 0
  | .sdiv => excludes p (a.reg m) w 0 && (excludes p (a.reg n) w (minInt w) ||
      excludes p (a.reg m) w (width w).mask64)
  | _ => true

theorem div_sound (he : Entry p im e) (h : Holds im e j a s)
    {op w n m} (d : R) (hn : n ≠ Arm64Reg.sp) (hm : m ≠ Arm64Reg.sp)
    (ok : divOK p a w n m op = true) :
    DivSafe s (.alu op w d n m) ∧
    (!(op == .udiv || op == .sdiv) || clip w (s.read m) != 0) = true := by
  cases op <;> simp [divOK,DivSafe] at ok ⊢
  · obtain ⟨nz,ex⟩ := ok
    have ne := exclude_sound he (h.reg m hm) nz
    exact ⟨⟨ne,ex.imp (exclude_sound he (h.reg n hn)) (exclude_sound he (h.reg m hm))⟩,ne⟩
  · have ne := exclude_sound he (h.reg m hm) ok
    exact ne

def sumVal (v w : Value) (shift : Nat) : Value :=
  match v,w with
  | .ref i,.ref l => .addr i 32 l (2^shift) 0
  | .ref i,.addr low 32 l 1 0 => .addr i low l (2^shift) 0
  | .ref i,.lit k => .plus i (k <<< shift)
  | .localAddr d 32 0 0,.ref i => .localAddr d i shift 0
  | .localAddr d 32 0 0,.lit k => .localAddr d (1120+k.toNat) shift 0
  | .dataAddr g 32 0 0,.ref i => .dataAddr g i shift 0
  | .dataAddr g 32 0 0,.lit k => .dataAddr g (1120+k.toNat) shift 0
  | _,_ => .top

theorem sum_sound {v w : Value} {x y : X}
    (hv : v.den im (env e j) x) (hw : w.den im (env e j) y) (k : Nat) :
    (sumVal v w k).den im (env e j) (x + (y <<< k)) := by
  have pow : BitVec.ofNat 64 (2^k) = BitVec.twoPow 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_twoPow]
  unfold sumVal
  split <;> simp [Value.den,pow,BitVec.mul_twoPow_eq_shiftLeft,show env e j 32 = 0 from rfl,env_const] at hv hw ⊢ <;>
    first | grind | skip

-- General layout strides are materialized in a register and used by MADD.
def maddVal (sub : Bool) (w : Arm64Width) (x y z : Value) : Value :=
  match sub,w,x,y,z with
  | false,.w64,.ref i,.lit k,.ref b => .addr b 32 i k.toNat 0
  | false,.w64,.addr low 32 i 1 0,.lit k,.ref b => .addr b low i k.toNat 0
  | _,_,_,_,_ => .top

theorem madd_sound {v w u : Value} {x y z : X}
    (hv : v.den im (env e j) x) (hw : w.den im (env e j) y) (hu : u.den im (env e j) z)
    (sub : Bool) (width : Arm64Width) :
    (maddVal sub width v w u).den im (env e j) (clip width (if sub then z-x*y else z+x*y)) := by
  cases sub <;> cases width <;> try exact True.intro
  change (maddVal false .w64 v w u).den im (env e j) (z+x*y)
  unfold maddVal
  split <;> simp [Value.den,show env e j 32 = 0 from rfl] at hv hw hu ⊢ <;> grind

def subVal (a b : Value) : Value :=
  match a,b with
  | .ref hi,.ref lo => if hi < 31 ∧ lo < 31 then .ref (diffId hi lo) else .top
  | _,_ => .top

theorem sub_sound {v w : Value} {x y : X}
    (hv : v.den im (env e j) x) (hw : w.den im (env e j) y) :
    (subVal v w).den im (env e j) (x-y) := by
  unfold subVal
  split
  · split
    · rename_i h
      simp [Value.den,env_diff h.1 h.2] at hv hw ⊢
      rw [hv,hw]
    · trivial
  · trivial

def aluVal (op : Alu) (w : Arm64Width) (x y : Value) : Value :=
  match op,w with
  | .add,.w64 => sumVal x y 0
  | .sub,.w64 => subVal x y
  | _,.w32 => .bits .u32Any .u32Any
  | _,_ => .top

theorem alu_sound {v z : Value} {x y : X}
    (hv : v.den im (env e j) x) (hz : z.den im (env e j) y) (op : Alu) (w : Arm64Width) :
    (aluVal op w v z).den im (env e j) (aluResult w x y op) := by
  cases w
  · have mask (r : X) : Value.den im (env e j) (clip .w32 r) (.bits .u32Any .u32Any) := by
      refine ⟨⟨Nat.zero_le _,?_⟩,?_⟩
      · change (r &&& 0xffffffff#64).toNat ≤ (0xffffffff#64).toNat
        rw [BitVec.toNat_and]
        exact Nat.and_le_right
      · change (r &&& 0xffffffff#64) &&& ~~~0xffffffff#64 = 0
        simp [BitVec.and_assoc]
    cases op <;> exact mask _
  · cases op <;> try trivial
    · simpa [aluResult,clip,aluVal] using sum_sound hv hz 0
    · exact sub_sound hv hz

def compare (x y : Value) : Option (Nat × X × Nat) :=
  match x,y with
  | .ref i,.lit k => some (i,0,1120+k.toNat)
  | .ref i,.ref l => some (i,0,l)
  | .plus i k,.ref l => some (i,k,l)
  | .lit k,.ref l => some (1120+k.toNat,0,l)
  | _,_ => none

theorem cmp_sound {v z : Value} {x y : X}
    (hv : v.den im (env e j) x) (hz : z.den im (env e j) y) :
    CmpDen (env e j) (flags .w64 false x y) (compare v z) := by
  unfold compare
  split <;> simp_all [Value.den,CmpDen,env_const]

def refineTaken (p : Arm64Policy) (a : Abs) (cmp : Option (Nat × X × Nat)) (c : Arm64Cond) : Abs :=
  match cmp with
  | none => a
  | some (i,k,l) =>
    if (c = .lo ∨ c = .ls) ∧ (k = 0 ∨
        (k.toNat < 2^63 ∧ (∃ sl ∈ p.slices, sl.count.entryId = l) ∧
          proveDiffLe i l 0 a.edges = true)) then
      {a with edges := ⟨i,l,k.toNat + if c = .lo then 1 else 0⟩ :: a.edges}
    else if k = 0 ∧ i ≠ 31 ∧ l ≠ 31 ∧ (∃ sl ∈ p.slices, sl.count.entryId = i ∨ sl.count.entryId = l) then
      -- An exported `requires` relates slice lengths on entry. Loop exits
      -- (ID 31) and unrelated comparisons add no fact, so paths still merge.
      if c = .eq then {a with edges := ⟨i,l,0⟩ :: ⟨l,i,0⟩ :: a.edges}
      else if c = .hs ∨ c = .hi then {a with edges := ⟨l,i,if c = .hi then 1 else 0⟩ :: a.edges}
      else a
    else a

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

theorem Holds.addEdge (h : Holds im e j a s) {d : DiffEdge} (hd : d.holds (env e j)) :
    Holds im e j {a with edges := d :: a.edges} s :=
  ⟨h.reg,h.cmp,fun _ hm => (List.mem_cons.mp hm).elim (· ▸ hd) (h.edges _),
   h.stack,h.depth,h.saved,h.ro,h.platform,h.init,h.caller,h.vec⟩

theorem refine_sound (he : Entry p im e) (h : Holds im e j a s)
    {c cmp f} (hc : CmpDen (env e j) f cmp) (t : f.holds c = true) :
    Holds im e j (refineTaken p a cmp c) s := by
  unfold refineTaken
  split
  · exact h
  rename_i i k l
  split
  · rename_i guard
    rw [CmpDen] at hc
    rw [hc] at t
    have cmp := unsigned_cmp guard.1 t
    have noWrap : (env e j i).toNat + k.toNat < 2^64 := by
      rcases guard.2 with rfl | ⟨hk,⟨sl,hl,rfl⟩,diff⟩
      · simp; exact (env e j i).isLt
      · have b := proveDiffLe_sound _ _ _ _ _ h.edges diff
        obtain ⟨_,hs,hi,_⟩ := he.slices sl hl
        rw [env_entry e j _ hs] at b
        omega
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt noWrap] at cmp
    exact h.addEdge (by simpa [DiffEdge.holds,Nat.add_assoc] using cmp)
  split
  · rename_i guard
    rw [CmpDen] at hc
    rw [hc,guard.1,show env e j i + 0 = env e j i by simp] at t
    split
    · subst c
      have eq := equal_cmp t
      exact (h.addEdge (d := ⟨l,i,0⟩) (by simp [DiffEdge.holds,eq])).addEdge (by simp [DiffEdge.holds,eq])
    split
    · rename_i hi
      exact h.addEdge (unsigned_ge hi t)
    · exact h
  · exact h

-- CSET captures a comparison even when a later CMP overwrites NZCV.
-- A nonzero branch can recover the implication after the first guard
-- of a short-circuit expression has established the no-wrap premise.
def refineNZ (p : Arm64Policy) (a : Abs) (n : R) : Abs :=
  match a.reg n with
  | .test cmp c => refineTaken p a cmp c
  | _ => a

theorem refineNZ_sound (he : Entry p im e) (h : Holds im e j a s)
    {n : R} {w} (hn : n ≠ .sp) (ne : clip w (s.read n) ≠ 0) :
    Holds im e j (refineNZ p a n) s := by
  unfold refineNZ
  split
  · rename_i cmp c eq
    have test := h.reg _ hn
    rw [eq,Value.den] at test
    obtain ⟨f,fc,yes⟩ := test (by intro z; apply ne; simp [z,clip])
    exact refine_sound he h fc yes
  · exact h

def narrow (byte : Bool) (v : Value) : Value :=
  match v with
  | .ref i => if i < 31 then .ref ((if byte then 65 else 34)+i) else .top
  | _ => .top

theorem narrow_sound {x : X} {v : Value} (hv : v.den im (env e j) x) (byte : Bool) :
    (narrow byte v).den im (env e j) (if byte then x &&& 255 else clip .w32 x) := by
  cases v <;> try trivial
  rename_i i
  simp only [narrow]
  by_cases hi : i < 31
  · simp only [hi,ite_true,Value.den] at hv ⊢
    subst x
    cases byte <;> simp [env,show i ≠ 31 by omega,show i ≠ 33 by omega,
      show ¬1120 ≤ i by omega,show ¬96 ≤ i by omega,show ¬65 ≤ i by omega,show ¬34 ≤ i by omega,
      show 34+i ≠ 31 by omega,show 34+i ≠ 33 by omega,show ¬1120 ≤ 34+i by omega,
      show ¬96 ≤ 34+i by omega,show ¬65 ≤ 34+i by omega,show 65+i ≠ 31 by omega,
      show 65+i ≠ 33 by omega,show ¬1120 ≤ 65+i by omega,show ¬96 ≤ 65+i by omega]
  · simp [hi,Value.den]

def displace (v : Value) (k : X) : Value :=
  match v with
  | .ref i => .plus i k
  | .addr b l i m off => .addr b l i m (off+k.toNat)
  | .localAddr d i m off => .localAddr d i m (off+k.toNat)
  | .dataAddr g i m off => .dataAddr g i m (off+k.toNat)
  | _ => .top

theorem displace_sound {x : X} {v : Value} (hv : v.den im (env e j) x) (k : X) :
    (displace v k).den im (env e j) (x+k) := by
  have eq (off : Nat) : BitVec.ofNat 64 (off+k.toNat) = BitVec.ofNat 64 off + k := by
    simp [BitVec.ofNat_add]
  unfold displace
  split <;> simp [Value.den,eq,BitVec.add_assoc] at hv ⊢ <;> grind

/-- Unsupported instructions, including unresolved calls, fail closed.
    This pass handles straight-line code. Branches and RET are below. -/
def advance (p : Arm64Policy) (a : Abs) : Arm64Insn → Option Abs
  | .alu op w d n m => do
    guard (n ≠ .sp ∧ m ≠ .sp ∧ divOK p a w n m op = true)
    put a d (aluVal op w (a.reg n) (a.reg m))
  | .addShift .w64 d n m k => do
    guard (n ≠ .sp ∧ m ≠ .sp)
    put a d (sumVal (a.reg n) (a.reg m) k.toNat)
  | .addImm sub .w64 d n k =>
    if d = .sp ∧ n = .sp then adjust p a sub (k.zeroExtend 64).toNat
    else if sub then none
    else if n = .sp then put a d (.localAddr (a.locals+a.pairs.length*16) 32 0 k.toNat)
    else put a d (displace (a.reg n) (k.zeroExtend 64))
  | .adrp d name => do
    guard (∃ g ∈ p.globals, g.name = name)
    put a d (.page name)
  | .addLo12 d n name => do
    guard (n ≠ .sp ∧ a.reg n = .page name)
    put a d (.dataAddr name 32 0 0)
  | .mov .w64 d n => do
    guard (n ≠ .sp)
    put a d (a.reg n)
  | .mov .w32 d n => do
    guard (n ≠ .sp)
    put a d (narrow false (a.reg n))
  | .extend op d n => do
    guard (n ≠ .sp)
    put a d (if op == .uxtb then narrow true (a.reg n) else .top)
  | .csel _ d .. => put a d .top
  | .cset _ d c => put a d (.test a.cmp c)
  | .movz w d k hw => put a d (.lit (clip w (BitVec.ofNat 64 k.toNat <<< (hw.toNat*16))))
  | .cmp .w64 n m => do
    guard (n ≠ .sp ∧ m ≠ .sp)
    return {a with cmp := compare (a.reg n) (a.reg m)}
  | .cmpImm .w64 n k => do
    guard (n ≠ .sp)
    return {a with cmp := compare (a.reg n) (.lit (k.zeroExtend 64))}
  | .mem op t n (.scaled k) => do
    guard (n ≠ .xzr ∧ addrOK p a n (k.toNat*op.shape.1) op.shape.1 op.shape.2.1 = true)
    if op.shape.2.1 then return mark a n (k.toNat*op.shape.1) op.shape.1 else put a t .top
  | .ldrQ t n (.scaled k) => do
    guard (n ≠ .xzr ∧ addrOK p a n (k.toNat*16) 16 false = true ∧ t ∉ savedV)
    return a
  | .strQ _ n (.scaled k) => do
    guard (n ≠ .xzr ∧ addrOK p a n (k.toNat*16) 16 true = true)
    return mark a n (k.toNat*16) 16
  | .memF w store t n (.scaled k) => do
    let size := w.bits/8
    guard (n ≠ .xzr ∧ addrOK p a n (k.toNat*size) size store = true ∧ (store = true ∨ t ∉ savedV))
    return if store then mark a n (k.toNat*size) size else a
  | .fromF _ d _ | .fcvtz _ _ _ d _ | .movk _ d .. | .mvn _ d _ | .bitOne _ d _ => put a d .top
  | .madd sub w d n m r => do
    guard (n ≠ .sp ∧ m ≠ .sp ∧ r ≠ .sp)
    put a d (maddVal sub w (a.reg n) (a.reg m) (a.reg r))
  | .fcmp .. | .tst .. | .tstByte .. => some {a with cmp := none}
  | .fp _ d _ | .neon _ d .. => if d ∈ savedV then none else some a
  | .stp u v => pushPair p a u v
  | .ldp u v => popPair a u v
  | _ => none

@[simp] theorem put_pc (s : State) (d : R) (x : X) : (s.put d x).pc = s.pc := by
  unfold State.put; split <;> try split <;> rfl
  rfl

set_option maxHeartbeats 1000000 in
theorem advance_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e j a s)
    {i : Arm64Insn} {b : Abs} (valid : i.valid = true) (ok : advance p a i = some b) :
    DivSafe s i ∧ ∃ t, step im s i = some t ∧ t.pc = s.pc + 4 ∧ Holds im e j b t := by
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
    obtain ⟨⟨hn,hm⟩,ok⟩ := ok
    refine ⟨trivial,_,?_,?_, ht.putX (sum_sound (h.reg _ hn) (h.reg _ hm) k.toNat) ok⟩
    · simp [step,guard,valid,clip]
    · simp
  case addImm sub w d n k =>
    cases w <;> simp only at ok <;> try contradiction
    split at ok
    · rename_i pair
      obtain ⟨rfl,rfl⟩ := pair
      refine ⟨trivial,_,?_,rfl,adjust_sound he ht ok⟩
      simp [step,guard,valid,clip,State.put,State.read]
    cases sub <;> simp at ok
    simp [DivSafe,step,guard,valid,clip]
    split at ok
    · subst n
      apply ht.putX _ ok
      have depth := h.depth
      have eq : e.sp - BitVec.ofNat 64 (a.locals + a.pairs.length * 16) = s.sp := by
        rw [BitVec.sub_eq_iff_eq_add]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
      simp [Value.den,show env e j 32 = 0 from rfl,show env e j 33 = e.sp from rfl,eq,State.read]
    · exact ht.putX (displace_sound (h.reg _ (by assumption)) _) ok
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
    rw [eq,show env e j 32 = 0 from rfl]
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
    exact narrow_sound (h.reg _ ok.1) true
  case mov w d n =>
    cases w <;> simp [guard,Option.bind_eq_some_iff] at ok
    · simp [DivSafe,step,guard,valid]
      exact ht.putX (narrow_sound (h.reg _ ok.1) false) ok.2
    · simp [DivSafe,step,guard,valid,clip]
      exact ht.putX (h.reg _ ok.1) ok.2
  case movz =>
    simp [DivSafe,step,guard,valid]
    exact ht.putX (v := .lit _) rfl ok
  case cset w d c =>
    simp [DivSafe,step,guard,valid]
    apply ht.putX _ ok
    intro ne
    refine ⟨s.nzcv,h.cmp,?_⟩
    cases test : s.nzcv.holds c
    · simp [test,clip] at ne
    · rfl
  case madd sub w d n m r =>
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨hn,hm,hr⟩,ok⟩ := ok
    simp [DivSafe,step,guard,valid]
    exact ht.putX (madd_sound (h.reg _ hn) (h.reg _ hm) (h.reg _ hr) sub w) ok
  case csel | fromF | fcvtz | movk | mvn | bitOne =>
    simp [DivSafe,step,guard,valid]
    exact ht.putX (v := .top) trivial ok
  case cmp w n m =>
    cases w <;> simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨hn,hm⟩,rfl⟩ := ok
    simp [DivSafe,step,guard,valid]
    exact ⟨h.reg,cmp_sound (h.reg _ hn) (h.reg _ hm),h.edges,h.stack,h.depth,h.saved,h.ro,h.platform,h.init,h.caller,h.vec⟩
  case cmpImm w n k =>
    cases w <;> simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hn,rfl⟩ := ok
    simp [DivSafe,step,guard,valid]
    exact ⟨h.reg,cmp_sound (h.reg _ hn) (z := .lit _) rfl,h.edges,h.stack,h.depth,h.saved,h.ro,h.platform,h.init,h.caller,h.vec⟩
  case fcmp | tst | tstByte =>
    simp at ok
    subst b
    simp [DivSafe,step,guard,valid]
    exact ⟨h.reg,trivial,h.edges,h.stack,h.depth,h.saved,h.ro,h.platform,h.init,h.caller,h.vec⟩
  case stp =>
    obtain ⟨lo,post⟩ := push_sound wf he ht ok
    refine ⟨trivial,_,?_,rfl,post⟩
    simp [step,guard,valid,show im.stackLo + 16 ≤ s.sp.toNat from lo,State.read]
  case ldp =>
    obtain ⟨hi,post⟩ := pop_sound he ht ok
    refine ⟨trivial,_,?_,by simp,post⟩
    simp [step,guard,valid,show s.sp.toNat + 16 ≤ im.stackHi from hi,State.load]
  case neon | fp =>
    split at ok
    · contradiction
    simp at ok
    subst b
    simp [DivSafe,step,guard,valid]
    exact ⟨rfl,ht.putQ (by assumption)⟩
  case mem op t n off =>
    cases off <;> simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨nb,good⟩,ok⟩ := ok
    have ⟨addr,span⟩ := scaled_sound wf he h nb good
    cases isStore : op.shape.2.1 <;> rw [isStore] at addr
    · simp [isStore] at ok
      simp only [step,guard,valid,ite_true,addr,pure,Option.bind_eq_bind,Option.bind_some,isStore, Bool.false_eq_true,ite_false]
      exact ⟨trivial,_,rfl,by simp,ht.putX (v := .top) trivial ok⟩
    · simp [isStore] at ok
      subst b
      rw [isStore] at span
      simp only [step,guard,valid,ite_true,addr,pure,Option.bind_eq_bind,Option.bind_some,isStore]
      exact ⟨trivial,_,rfl,rfl,ht.markStore wf he span⟩
  case memF w store t n off =>
    cases off <;> simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨nb,good,hd⟩,rfl⟩ := ok
    have ⟨addr,span⟩ := scaled_sound wf he h nb good
    cases store <;> simp [DivSafe,step,guard,valid,addr] at hd ⊢
    · exact ⟨rfl,ht.putQ hd⟩
    · exact ⟨rfl,ht.markStore wf he span⟩
  case ldrQ t n off =>
    cases off <;> simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨nb,good,hd⟩,rfl⟩ := ok
    have ⟨addr,_⟩ := scaled_sound wf he h nb good
    simp [DivSafe,step,guard,valid,addr]
    exact ⟨rfl,ht.putQ hd⟩
  case strQ t n off =>
    cases off <;> simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨nb,good⟩,rfl⟩ := ok
    have ⟨addr,span⟩ := scaled_sound wf he h nb good
    simp [DivSafe,step,guard,valid,addr,State.store]
    exact ht.markStore wf he span

structure Cut where
  pc : Nat
  index : R
  keep : List R

abbrev Arm64Cert := List Cut

-- At a loop head, forget temporaries, flags and loop-dependent edges and bind
-- ID 31 to the current counter. Never retain facts about the old counter.
def widen (cert : Arm64Cert) (pc : Nat) (a : Abs) : Abs :=
  match cert.find? (·.pc == pc) with
  | none => a
  | some cut =>
    {a with cmp := none, edges := a.edges.filter (fun d => d.lhs != 31 && d.rhs != 31), reg := fun r =>
      if r = cut.index then .ref 31 else
      if r ∈ cut.keep ∨ (r ∈ .x30 :: savedX ∧ ∀ pair ∈ a.pairs, r ≠ pair.1 ∧ r ≠ pair.2) then
        match a.reg r with
        | .ref i => if i = 31 then .top else .ref i
        | _ => .top
      else .top}

theorem widen_sound (h : Holds im e j a s) (cert pc) :
    ∃ k, Holds im e k (widen cert pc a) s := by
  unfold widen
  split
  · exact ⟨_,h⟩
  rename_i cut _
  refine ⟨s.read cut.index,?_,trivial,?_,h.stack,h.depth,h.saved,h.ro,h.platform,h.init,h.caller,h.vec⟩
  case refine_2 =>
    intro d hd
    simp at hd
    simpa [DiffEdge.holds,env,hd.2.1,hd.2.2] using h.edges d hd.1
  intro r hr
  have reg := h.reg r hr
  dsimp only
  split
  · subst r; rfl
  split
  · split <;> try trivial
    rename_i i eq
    split
    · trivial
    · rename_i ne
      simpa [eq,Value.den,env,ne] using reg
  · trivial

instance : DecidableEq Abs := fun a b => decidable_of_iff
    ((∀ r ∈ regs, a.reg r = b.reg r) ∧ a.cmp = b.cmp ∧ a.edges = b.edges ∧
     a.pairs = b.pairs ∧ a.locals = b.locals ∧ a.init = b.init) (by
  constructor
  · rintro ⟨hr,hc,he,hp,hl,hi⟩
    have eq := funext fun r => hr r (mem_regs r)
    cases a; cases b; simp_all
  · rintro rfl; simp)

def balanced (a : Abs) : Prop :=
  a.locals = 0 ∧ a.pairs = [] ∧ ∀ r ∈ Arm64Reg.x30 :: savedX, a.reg r = .ref r.entryId

instance (a : Abs) : Decidable (balanced a) := by unfold balanced; infer_instance

theorem restored (h : Holds im e j a s) (ok : balanced a) : Preserved e s := by
  obtain ⟨locals,pairs,regs'⟩ := ok
  have dep := h.depth
  simp [locals,pairs] at dep
  refine ⟨BitVec.eq_of_toNat_eq dep,h.pristine (r := .x30) (by decide) (regs' _ (by simp)),?_,h.vec⟩
  intro r hr
  have sp : r ≠ .sp := by rintro rfl; simp [savedX] at hr
  have zr : r ≠ .xzr := by rintro rfl; simp [savedX] at hr
  simpa [State.read,sp,zr] using h.pristine sp (regs' r (by simp [hr]))

-- Exact forwarding preserves the caller's physical region and its element
-- count. Writable aliases are ruled out on the symbolic origins as well.
def Borrow (p : Arm64Policy) (a : Abs) (q : ProcGrant) : Prop :=
  a.locals + a.pairs.length*16 + q.stackBytes ≤ p.stackBytes ∧
  (∀ arg ∈ q.args, arg.1+arg.2 ≤ a.locals ∧ ∀ i ∈ List.range arg.2, arg.1+i ∈ a.init) ∧
  (∀ l ∈ q.slices, l.base.code.toNat < 8 ∧ l.count.code.toNat < 8 ∧
    ∃ r ∈ p.slices, a.reg l.base = .ref r.base.entryId ∧ a.reg l.count = .ref r.count.entryId ∧
      r.stride = l.stride ∧ r.write = l.write) ∧
  (∀ l ∈ q.ptrs, l.base.code.toNat < 8 ∧ ∃ r ∈ p.ptrs, a.reg l.base = .ref r.base.entryId ∧
      r.size = l.size ∧ r.write = l.write) ∧
  ∀ l ∈ handles q.slices q.ptrs, ∀ r ∈ handles q.slices q.ptrs,
    l.1 ≠ r.1 → (l.2 = true ∨ r.2 = true) →
    ∃ x ∈ handles p.slices p.ptrs, ∃ y ∈ handles p.slices p.ptrs,
      x.1 ≠ y.1 ∧ (x.2 = true ∨ y.2 = true) ∧
      x.1 ≠ .sp ∧ y.1 ≠ .sp ∧ l.1.code.toNat < 8 ∧ r.1.code.toNat < 8 ∧
      a.reg l.1 = .ref x.1.entryId ∧ a.reg r.1 = .ref y.1.entryId

set_option synthInstance.maxSize 2048 in
instance (p a q) : Decidable (Borrow p a q) := by unfold Borrow; infer_instance

def callState (s : State) (addr : X) : State :=
  {s.put .x30 (BitVec.ofNat 64 (s.pc + 4)) with pc := addr.toNat}

theorem borrow_sound (he : Entry p im e) (h : Holds im e j a s)
    {q} {addr : X} (ok : Borrow p a q) (pc : addr.toNat = im.base + 4*q.start) :
    Entry (p.forProc q) im (callState s addr) := by
  have arg {r : R} (hr : r.code.toNat < 8) : r ≠ .sp ∧ (callState s addr).read r = s.read r := by
    have ns : r ≠ .sp := by rintro rfl; contradiction
    have nl : r ≠ .x30 := by rintro rfl; contradiction
    simp [callState,State.put,State.read,ns,nl]
  have fwd {r x : R} (hr : r.code.toNat < 8) (hx : x ≠ .sp) (reg : a.reg r = .ref x.entryId) :
      (callState s addr).read r = e.read x := by
    rw [(arg hr).2]
    simpa [reg,Value.den,env_entry e j x hx] using h.reg _ (arg hr).1
  obtain ⟨space,args,ss,ps,distinct⟩ := ok
  refine ⟨pc,he.linked,h.stack,?_,?_,?_,?_,?_,?_,he.globals⟩
  · change im.stackLo + q.stackBytes ≤ s.sp.toNat
    have := h.depth
    have := he.space
    omega
  · intro i _
    constructor
    · simp [Arm64Policy.forProc,Interval.full,Interval.contains,BitVec.le_def]; omega
    · change _ &&& ~~~(BitVec.allOnes 64) = 0
      simp
  · intro l hl r hr ne wr
    obtain ⟨x,hx,y,hy,neq,w,ns,nt,bl,br,h₁,h₂⟩ := distinct l hl r hr ne wr
    rw [fwd bl ns h₁,fwd br nt h₂]
    exact he.distinct x hx y hy neq w
  · intro l hl
    obtain ⟨hb,hc,r,hr,rb,rc,stride,wr⟩ := ss l hl
    obtain ⟨nb,nc,hc',mem⟩ := he.slices r hr
    refine ⟨(arg hb).1,(arg hc).1,?_⟩
    rw [fwd hb nb rb,fwd hc nc rc,← stride,← wr]
    exact ⟨hc',mem⟩
  · intro arg ha
    obtain ⟨fit,init⟩ := args arg ha
    have := h.depth
    have := he.stack.2.1
    change s.sp.toNat + arg.1 + arg.2 ≤ im.stackHi ∧ ∀ i < arg.2, s.initialized (s.sp.toNat + arg.1 + i) = true
    refine ⟨by omega,?_⟩
    intro i hi
    rw [Nat.add_assoc]
    exact h.init _ (init i (List.mem_range.mpr hi))
  · intro l hl
    obtain ⟨hb,r,hr,rb,size,wr⟩ := ps l hl
    obtain ⟨nb,mem⟩ := he.ptrs r hr
    refine ⟨(arg hb).1,?_⟩
    rw [fwd hb nb rb,← size,← wr]
    exact mem

def afterCall (a : Abs) : Abs :=
  {a with cmp := none, reg := fun r => if r ∈ savedX then a.reg r else .top}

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

theorem return_sound (he : Entry p im e) (h : Holds im e j a s) {addr u}
    (initBound : ∀ i ∈ a.init, i < a.locals) (post : Returned im (callState s addr) u) : Holds im e j (afterCall a) (resume u) := by
  obtain ⟨⟨sp,_,xs,vs⟩,ro,caller,platform⟩ := post
  change u.sp = s.sp at sp
  have dep := h.depth
  have top := he.stack.2.1
  have same (i) (lo : s.sp.toNat ≤ i) (hi : i < im.stackHi) :
      u.bytes i = s.bytes i ∧ (s.initialized i = true → u.initialized i = true) := caller i lo hi
  refine ⟨?_,trivial,h.edges,?_,?_,?_,h.ro.trans (s := s) ro,platform.trans h.platform,?_,?_,?_⟩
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
    simp only [resume,sp]
    exact (caller _ (by change s.sp.toNat ≤ _; omega) (by
      have := initBound i hi
      omega)).2 (h.init _ hi)
  · intro i lo hi
    have old := h.caller i lo hi
    have mid := same i (by omega) hi
    exact ⟨mid.1.trans old.1,mid.2 ∘ old.2⟩
  · intro r hr
    exact (vs r hr).trans (h.vec r hr)

abbrev Node := Nat × Abs
abbrev Graph := List Node

def node (cert : Arm64Cert) (pc : Nat) (a : Abs) : Node := (pc,widen cert pc a)

def knownOrder (a : Abs) (c : Arm64Cond) : Bool :=
  match a.cmp with
  | some (i,k,l) => c == .ls && k == 0 && proveDiffLe i l 0 a.edges
  | none => false

theorem knownOrder_sound (h : Holds im e j a s) {c} (ok : knownOrder a c = true) :
    s.nzcv.holds c = true := by
  have cmp := h.cmp
  unfold knownOrder at ok
  split at ok <;> try contradiction
  rename_i i k l eq
  simp at ok
  obtain ⟨⟨rfl,rfl⟩,bound⟩ := ok
  rw [eq,CmpDen] at cmp
  have le := proveDiffLe_sound _ _ _ _ _ h.edges bound
  rw [cmp]
  simp [flags,clip,NZCV.holds]
  rcases Nat.lt_or_eq_of_le (show (env e j i).toNat ≤ (env e j l).toNat by omega) with lt|same
  · exact .inl lt
  · exact .inr (by rw [BitVec.eq_of_toNat_eq same]; simp)

def edges (p : Arm64Policy) (cert : Arm64Cert) (pc : Nat) (a : Abs) (i : Arm64Insn) :
    Option Graph := do
  let fall := node cert (pc+1) a
  let jump := fun (d : Int) (b : Abs) => do
    guard (0 ≤ (pc : Int) + d)
    return node cert ((pc : Int)+d).toNat b
  match i with
  | .ret => guard (balanced a); return []
  | .brk k => guard (k ≠ proofTrap); return [] -- terminal: no fall-through edge
  | .bl name =>
    guard ((∀ i ∈ a.init, i < a.locals) ∧ ∃ q ∈ p.targets, q.name = name ∧ Borrow p a q)
    return [node cert (pc+1) (afterCall a)]
  | .b k => return [← jump k.toInt a]
  | .bCond c k =>
    let taken ← jump k.toInt (refineTaken p a a.cmp c)
    return if knownOrder a c then [taken] else [taken,fall]
  | .cbz _ n k => return [← jump k.toInt a,node cert (pc+1) (refineNZ p a n)]
  | .cbnz _ n k => return [← jump k.toInt (refineNZ p a n),fall]
  | _ => return [node cert (pc+1) (← advance p a i)]

def inspect (p : Arm64Policy) (cert : Arm64Cert) (code : Array Arm64Insn) (n : Node) :
    Option Graph := do
  let i ← code[n.1]?
  guard (i.valid && (p.stop == 0 || (p.start ≤ n.1 && n.1 < p.stop)))
  edges p cert n.1 n.2 i

/-- Only inference has a resource limit. Even a partial graph must pass
    the independent inductive closure check, which has no execution fuel. -/
def inferGraph (p : Arm64Policy) (cert : Arm64Cert) (code : Array Arm64Insn) :
    Nat → Graph → Graph → Graph
  | 0, seen, _ => seen
  | _+1, seen, [] => seen
  | fuel+1, seen, n::todo =>
    if n ∈ seen then inferGraph p cert code fuel seen todo
    else
      let next := (inspect p cert code n).getD []
      inferGraph p cert code fuel (n::seen) (next ++ todo)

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

theorem Holds.frameSafe (h : Holds im e j a s) (backed : Backed a) : FrameSafe e s := by
  refine ⟨h.vec,a.locals,a.pairs,h.depth,h.saved,?_⟩
  intro r hr
  have sp : r ≠ .sp := by rintro rfl; simp [savedX] at hr
  exact (backed r hr).imp_left (h.pristine sp)

def closed (p : Arm64Policy) (cert : Arm64Cert) (code : Array Arm64Insn) (g : Graph) : Bool :=
  decide (node cert p.start {} ∈ g) && (decide (∀ n ∈ g, Backed n.2) && g.all fun n =>
    match inspect p cert code n with
    | none => false
    | some next => next.all fun m => decide (m ∈ g))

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
  zeroedPrologue p code && closed p cert code (inferGraph p cert code (8 * code.size + 1) [] [node cert p.start {}])

def arm64_certify (p : Arm64Policy) (cert : Arm64Cert) (code : Array Arm64Insn) : Bool :=
  checkProc p cert code && p.targets.all fun q => checkProc (p.forProc q) cert code

def AtNode (im : Image) (e : State) (g : Graph) (s : State) : Prop :=
  ∃ pc a j, (pc,a) ∈ g ∧ s.pc = im.base + 4*pc ∧ Holds im e j a s

def Layout (im : Image) : Prop := im.base % 4 = 0 ∧ im.base + 4 * im.code.size < 2^64

theorem inspect_closed {cert g} (ok : closed p cert im.code g = true)
    {pc} (hn : (pc,a) ∈ g) :
    ∃ i next, im.code[pc]? = some i ∧ i.valid = true ∧ edges p cert pc a i = some next ∧
      ∀ n ∈ next, n ∈ g := by
  simp only [closed,Bool.and_eq_true,List.all_eq_true] at ok
  have all := ok.2.2 _ hn
  cases eq : inspect p cert im.code (pc,a) with
  | none => simp [eq] at all
  | some next =>
    simp [eq] at all
    simp [inspect,guard,Option.bind_eq_some_iff] at eq
    obtain ⟨i,hi,⟨hv,_⟩,hn⟩ := eq
    exact ⟨i,next,hi,hv,hn,fun n => all n.1 n.2⟩

theorem node_bound {cert g} (ok : closed p cert im.code g = true)
    {pc} (hn : node cert pc a ∈ g) : pc < im.code.size := by
  obtain ⟨_,_,hi,_⟩ := inspect_closed ok hn
  exact (Array.getElem?_eq_some_iff.mp hi).choose

theorem at_node {cert pc g} (hn : node cert pc a ∈ g)
    (hp : s.pc = im.base + 4*pc) (h : Holds im e j a s) : AtNode im e g s := by
  obtain ⟨k,hk⟩ := widen_sound h cert pc
  exact ⟨pc,_,k,hn,hp,hk⟩

theorem jump_sound {cert pc g} (ok : closed p cert im.code g = true)
    (layout : Layout im) (hp : s.pc = im.base + 4*pc) (h : Holds im e j a s)
    {take : Bool} {d : Int} (lo : 0 ≤ (pc : Int) + (if take then d else 1))
    (hn : node cert ((pc : Int) + (if take then d else 1)).toNat a ∈ g) :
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

theorem branch_pair {cert pc g} (ok : closed p cert im.code g = true)
    (layout : Layout im) (hp : s.pc = im.base + 4*pc)
    {take : Bool} {d : Int} {b f : Abs} (ht : take = true → Holds im e j b s)
    (hfall : take = false → Holds im e j f s)
    (lo : 0 ≤ (pc : Int) + d) (hn : node cert ((pc : Int) + d).toNat b ∈ g)
    (hf : node cert (pc+1) f ∈ g) :
    ∃ t, branch s take d = some t ∧ AtNode im e g t := by
  cases take
  · exact jump_sound ok layout hp (hfall rfl) (by simp; omega) (by simpa)
  · exact jump_sound ok layout hp (ht rfl) lo hn

set_option maxHeartbeats 700000 in
theorem progress (wf : MemWF im) (he : Entry p im e) (layout : Layout im)
    {cert pc g next i} (ok : closed p cert im.code g = true)
    (hp : s.pc = im.base + 4*pc) (h : Holds im e j a s) (valid : i.valid = true)
    (trans : edges p cert pc a i = some next) (sub : ∀ n ∈ next, n ∈ g) :
    Progress p im e g s i := by
  unfold edges at trans
  split at trans
  · right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff] at trans
    exact ⟨trivial,.inl ⟨rfl,restored h trans.1⟩⟩
  · exact .inr ⟨by simp,trivial,.inr (.inl ⟨_,rfl⟩)⟩
  · left
    simp [guard,Option.bind_eq_some_iff] at trans
    obtain ⟨⟨bound,q,hq,rfl,borrow⟩,rfl⟩ := trans
    obtain ⟨addr,resolve,dest⟩ := he.linked q hq
    refine ⟨q.name,callState s addr,q,rfl,?_,hq,borrow_sound he h borrow dest,?_⟩
    · simp [step,valid,guard,resolve,callState,State.put]
    · intro u post
      apply at_node (cert := cert) (pc := pc+1) (sub _ (by simp)) _ (return_sound he h bound post)
      have hi := node_bound ok (a := afterCall a) (pc := pc+1) (sub _ (by simp))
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
    cases known : knownOrder a c
    · simp [known] at sub
      exact branch_pair ok layout hp (refine_sound he h h.cmp) (fun _ => h) lo sub.1 sub.2
    · have yes := knownOrder_sound h known
      rw [yes]
      exact jump_sound ok layout hp (refine_sound he h h.cmp yes) lo (sub _ (by simp [known]))
  · right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr (.inr ⟨by simp,?_⟩)⟩
    simp [step,guard,valid]
    simp [Arm64Insn.valid] at valid
    rename_i w n k
    refine branch_pair (f := refineNZ p a n) ok layout hp (fun _ => h) ?_ lo (sub _ (by simp)) (sub _ (by simp))
    intro nz
    simp at nz
    exact refineNZ_sound he h valid nz
  · right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr (.inr ⟨by simp,?_⟩)⟩
    simp [step,guard,valid]
    simp [Arm64Insn.valid] at valid
    rename_i w n k
    refine branch_pair (b := refineNZ p a n) ok layout hp ?_ (fun _ => h) lo (sub _ (by simp)) (sub _ (by simp))
    intro nz
    simp at nz
    exact refineNZ_sound he h valid nz
  · right
    refine ⟨?_,?_⟩
    · intro name eq
      subst i
      simp_all
    simp [Option.bind_eq_some_iff] at trans
    obtain ⟨b,adv,rfl⟩ := trans
    obtain ⟨div,t,st,pos,ht⟩ := advance_sound wf he h valid adv
    have nr : i ≠ .ret := by rintro rfl; simp [advance] at adv
    exact ⟨div,.inr (.inr ⟨nr,t,st,at_node (cert := cert) (pc := pc+1) (sub _ (by simp)) (by omega) ht⟩)⟩

theorem node_progress (wf : MemWF im) (he : Entry p im e) (layout : Layout im)
    {cert g} (ok : closed p cert im.code g = true) (hs : AtNode im e g s) :
    stackOK im s ∧ ReadOnly im e s.bytes ∧ s.x .x18 = e.x .x18 ∧
    ∃ i, fetch im s = some i ∧ Progress p im e g s i := by
  obtain ⟨pc,a,j,hn,hp,h⟩ := hs
  obtain ⟨i,next,hi,valid,trans,sub⟩ := inspect_closed ok hn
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
      closed p cert im.code g = true →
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
  simp only [closed,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact at_node ok.1 he.pc (initial he)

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
    simp only [closed,Bool.and_eq_true,decide_eq_true_eq] at cl
    refine ⟨hs,h.frameSafe (cl.2.1 _ hg),ro.trans (s := entry) hr,hx'.trans hx,i,hi,?_⟩
    rcases post with ⟨_,t,_,rfl,st,_⟩ | ⟨_,div,⟨rfl,pres⟩ | ⟨k,rfl⟩ | ⟨ne,t,st,_⟩⟩
    · exact ⟨trivial,by simp,.inl ⟨t,st⟩⟩
    · exact ⟨div,fun _ => ⟨pres,hr,h.caller,hx'⟩,.inl ⟨_,rfl⟩⟩
    · exact ⟨trivial,by simp,.inr ⟨k,rfl⟩⟩
    · exact ⟨div,fun eq => False.elim (ne eq),.inl ⟨t,st⟩⟩

theorem Safe.immutable_slice (he : Entry p im e) (safe : Safe im e)
    {l} (hl : l ∈ p.slices) (ro : l.write = false) {entry fs} (reach : Reachable im e (entry::fs) s)
    {i : Nat} (hi : i < (e.read l.count).toNat * l.stride) :
    s.bytes ((e.read l.base).toNat+i) = e.bytes ((e.read l.base).toNat+i) := by
  obtain ⟨_,_,_,r,hr,base,len,_,_,perm,_⟩ := he.slices l hl
  exact (safe entry fs s reach).2.2.1 r hr (perm.trans ro) _ (by rw [base]; omega)
    (by rw [base,len]; omega)

end MallowCert.Arm64
