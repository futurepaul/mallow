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
  rcases h with ⟨lo, hi⟩ | ⟨r, hr, ⟨⟨⟨alive, owned⟩, lo⟩, hi⟩, hw⟩
  · exact .inl ⟨hs.1, lo, hi⟩
  · exact .inr ⟨r, hr, alive, owned, lo, hi, by cases write <;> simp_all⟩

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
    restoration obligation. No fall-through or exhausted fuel counts as return. -/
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

-- IDs 0..30 are immutable entry values. 31 is a fresh loop variable.
def env (e : State) (j : X) (i : Nat) : X :=
  if i == 31 then j else e.read (regs[i]?.getD .xzr)

def Arm64Reg.entryId (r : R) : Nat := if r = .xzr then 32 else r.code.toNat

theorem env_entry (e : State) (j : X) (r : R) (h : r ≠ .sp) :
    env e j r.entryId = e.read r := by cases r <;> first | rfl | contradiction

structure Slice where
  base : R
  count : R
  stride : Nat
  write : Bool

structure Arm64Policy where
  name : String := ""
  stackBytes : Nat
  slices : List Slice := []
  bounds : Nat → Interval × Tnum := fun _ => (.full, .unknown)

/-- The ABI contract is independent of the untrusted certificate. Slice
    lengths count elements. The signed object-size bound permits proving
    small positive index increments cannot wrap after a bounds check. -/
structure Entry (p : Arm64Policy) (im : Image) (e : State) : Prop where
  pc : e.pc = im.base
  stack : stackOK im e
  space : im.stackLo + p.stackBytes ≤ e.sp.toNat
  bounds : ∀ i, i ≠ 31 → (p.bounds i).1.contains (env e 0 i) ∧
    (p.bounds i).2.contains (env e 0 i)
  -- A writable contract cannot reuse one physical region for two
  -- arguments. MemWF then separates different regions by their full spans.
  distinct : p.slices.Pairwise fun l r =>
    (l.write = true ∨ r.write = true) → e.read l.base ≠ e.read r.base
  slices : ∀ l ∈ p.slices, l.base ≠ .sp ∧ l.count ≠ .sp ∧
    (e.read l.count).toNat < 2^63 ∧
    ∃ r ∈ im.regions, r.base = e.read l.base ∧ r.len = (e.read l.count).toNat * l.stride ∧
      r.alive = true ∧ r.inFlight = false ∧
      r.writable = l.write ∧ (l.write = true → r.fields = [])

def CmpDen (ρ : Nat → X) (f : NZCV) : Option (Nat × X × Nat) → Prop
  | none => True
  | some (i,k,l) => f = flags .w64 false (ρ i + k) (ρ l)

inductive Value where
  | top
  | ref (id : Nat)
  | lit (v : X)
  | plus (id : Nat) (k : X)
  | addr (base index shift : Nat)
  | test (cmp : Option (Nat × X × Nat)) (c : Arm64Cond)
  | bits (iv : Interval) (tn : Tnum)
  deriving DecidableEq

def Value.den (ρ : Nat → X) (x : X) : Value → Prop
  | .top => True
  | .ref i => x = ρ i
  | .lit v => x = v
  | .plus i k => x = ρ i + k
  | .addr b i k => x = ρ b + (ρ i <<< k)
  | .test cmp c => x ≠ 0 → ∃ f, CmpDen ρ f cmp ∧ f.holds c = true
  | .bits iv tn => iv.contains x ∧ tn.contains x

structure Abs where
  reg : R → Value := fun r => .ref r.entryId
  cmp : Option (Nat × X × Nat) := none
  edges : List DiffEdge := []
  pairs : List (R × R) := []
  locals : Nat := 0

def Saved (e : State) (bytes : Nat → UInt8) (pos : Nat) : List (R × R) → Prop
  | [] => True
  | (a,b) :: tail => loadBytes bytes pos 16 = e.read b ++ e.read a ∧ Saved e bytes (pos+16) tail

def ReadOnly (im : Image) (e : State) (bytes : Nat → UInt8) : Prop :=
  ∀ r ∈ im.regions, r.writable = false → ∀ i, r.base.toNat ≤ i → i < r.base.toNat + r.len →
    bytes i = e.bytes i

structure Holds (im : Image) (e : State) (j : X) (a : Abs) (s : State) : Prop where
  reg : ∀ r, r ≠ .sp → Value.den (env e j) (s.read r) (a.reg r)
  cmp : CmpDen (env e j) s.nzcv a.cmp
  edges : ∀ d ∈ a.edges, d.holds (env e j)
  stack : stackOK im s
  depth : s.sp.toNat + a.locals + a.pairs.length * 16 = e.sp.toNat
  saved : Saved e s.bytes (s.sp.toNat + a.locals) a.pairs
  ro : ReadOnly im e s.bytes
  platform : s.x .x18 = e.x .x18
  vec : ∀ r ∈ savedV, (s.v r).truncate 64 = (e.v r).truncate 64

variable {p : Arm64Policy} {im : Image} {e s : State} {j : X} {a : Abs}

theorem initial (he : Entry p im e) : Holds im e 0 {} e :=
  ⟨fun r hr => (env_entry e 0 r hr).symm, trivial, by simp, he.stack, by simp,
   trivial, fun _ _ _ _ _ _ => rfl, rfl, fun _ _ => rfl⟩

theorem Holds.atPc (h : Holds im e j a s) (pc : Nat) : Holds im e j a {s with pc} :=
  ⟨h.reg,h.cmp,h.edges,h.stack,h.depth,h.saved,h.ro,h.platform,h.vec⟩

def put (a : Abs) (d : R) (v : Value) : Option Abs :=
  if d = .sp ∨ d = .x18 then none else
  if d = .xzr then some a else some {a with reg := fun r => if r = d then v else a.reg r}

theorem Holds.putX {d : R} {x : X} {v : Value} {b : Abs}
    (h : Holds im e j a s) (hv : v.den (env e j) x) (ok : put a d v = some b) :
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
    refine ⟨?_,h.cmp,h.edges,h.stack,h.depth,h.saved,h.ro,?_,h.vec⟩
    · intro r hr
      by_cases eq : r = d
      · subst r
        simpa [State.read, hr, hz]
      · simpa [State.read, hr, eq] using h.reg r hr
    · simp [Ne.symm hd.2, h.platform]

theorem Holds.putQ {d : Arm64VReg} {x : Q} (h : Holds im e j a s) (hd : d ∉ savedV) :
    Holds im e j a (s.putV d x) := by
  refine ⟨h.reg,h.cmp,h.edges,h.stack,h.depth,h.saved,h.ro,h.platform,?_⟩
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
  return {a with pairs := (u,v) :: a.pairs}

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
  refine ⟨lo, ?_, h.cmp, h.edges, ?_, ?_, ?_, ?_, h.platform, h.vec⟩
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

def popPair (a : Abs) (u v : R) : Option Abs := do
  guard (a.locals = 0 ∧ a.pairs = (u,v) :: a.pairs.tail ∧ u ≠ .sp ∧ v ≠ .sp)
  let t ← put a u (.ref u.entryId)
  let b ← put t v (.ref v.entryId)
  return {b with pairs := a.pairs.tail}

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
  refine ⟨by omega, ?_,fin.cmp,fin.edges,?_,?_,?_,fin.ro,fin.platform,fin.vec⟩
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
  return {a with locals := if sub then a.locals+n else a.locals-n}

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
  refine ⟨?_,h.cmp,h.edges,eq.2,eq.1 ▸ ?_,?_,h.ro,h.platform,h.vec⟩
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
  refine ⟨h.reg,h.cmp,h.edges,h.stack,h.depth,?_,?_,h.platform,h.vec⟩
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

def addrOK (p : Arm64Policy) (a : Abs) (base : R) (off n : Nat) (wr : Bool) : Bool :=
  if base = .sp then decide (off+n ≤ a.locals)
  else match a.reg base with
  | .addr b i k => p.slices.any fun l =>
    b == l.base.entryId && 2^k == l.stride && (!wr || l.write) &&
    proveDiffLe i l.count.entryId ((off+n+l.stride-1) / l.stride) a.edges
  | _ => false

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
    simp [Span,State.read,Image.access]; omega
  · rename_i nb
    have hr := h.reg base nb
    split at ok <;> try contradiction
    rename_i b i k hv
    rw [hv,Value.den] at hr
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨l,hl,⟨⟨rfl',scale⟩,write⟩,diff⟩ := ok
    obtain ⟨hb,hc,_,r,hm,rb,rl,live,free,perm,rw'⟩ := he.slices l hl
    have nowrap := (wf.2.2.2 r hm).1
    have bound := proveDiffLe_sound _ _ _ _ _ h.edges diff
    rw [env_entry e j _ hc] at bound
    rw [rfl',env_entry e j _ hb,← rb] at hr
    have fit := Nat.mul_le_mul_right l.stride bound
    rw [Nat.add_mul,← rl] at fit
    have pad : off+n ≤ ((off+n+l.stride-1) / l.stride) * l.stride := by
      have pos : 0 < l.stride := scale ▸ Nat.two_pow_pos k
      have mod := Nat.mod_lt (off+n+l.stride-1) pos
      have decomp := Nat.div_add_mod (off+n+l.stride-1) l.stride
      rw [Nat.mul_comm]
      omega
    have loc : (s.read base).toNat = r.base.toNat + (env e j i).toNat * l.stride := by
      rw [hr, BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,scale,
        Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [loc]
    refine ⟨?_,by omega,?_⟩
    · rw [Image.access,Bool.or_eq_true]
      right
      apply List.any_eq_true.mpr
      refine ⟨r,hm,?_⟩
      cases wr
      · simp [live,free]; omega
      · have yes : l.write = true := by simpa using write
        have writable := perm.trans yes
        have fields := rw' yes
        simp [live,free,writable,fields,rawWriteOK]; omega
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
    (hv : v.den (env e j) x) (ok : excludes p v w k = true) : clip w x ≠ k := by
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
  | .ref i,.ref l => .addr i l shift
  | .ref i,.lit k => .plus i (k <<< shift)
  | _,_ => .top

theorem sum_sound {ρ : Nat → X} {v w : Value} {x y : X}
    (hv : v.den ρ x) (hw : w.den ρ y) (k : Nat) :
    (sumVal v w k).den ρ (x + (y <<< k)) := by
  cases v <;> cases w <;> simp_all [Value.den,sumVal]

def aluVal (op : Alu) (w : Arm64Width) (x y : Value) : Value :=
  match op,w with
  | .add,.w64 => sumVal x y 0
  | _,.w32 => .bits .u32Any .u32Any
  | _,_ => .top

theorem alu_sound {ρ : Nat → X} {v z : Value} {x y : X}
    (hv : v.den ρ x) (hz : z.den ρ y) (op : Alu) (w : Arm64Width) :
    (aluVal op w v z).den ρ (aluResult w x y op) := by
  cases w
  · have mask (r : X) : Value.den ρ (clip .w32 r) (.bits .u32Any .u32Any) := by
      refine ⟨⟨Nat.zero_le _,?_⟩,?_⟩
      · change (r &&& 0xffffffff#64).toNat ≤ (0xffffffff#64).toNat
        rw [BitVec.toNat_and]
        exact Nat.and_le_right
      · change (r &&& 0xffffffff#64) &&& ~~~0xffffffff#64 = 0
        simp [BitVec.and_assoc]
    cases op <;> exact mask _
  · cases op <;> try trivial
    simpa [aluResult,clip,aluVal] using sum_sound hv hz 0

def compare (x y : Value) : Option (Nat × X × Nat) :=
  match x,y with
  | .ref i,.ref l => some (i,0,l)
  | .plus i k,.ref l => some (i,k,l)
  | _,_ => none

theorem cmp_sound {ρ : Nat → X} {v z : Value} {x y : X}
    (hv : v.den ρ x) (hz : z.den ρ y) :
    CmpDen ρ (flags .w64 false x y) (compare v z) := by
  cases v <;> cases z <;> simp_all [compare,Value.den,CmpDen]

def refineTaken (p : Arm64Policy) (a : Abs) (cmp : Option (Nat × X × Nat)) (c : Arm64Cond) : Abs :=
  match cmp with
  | none => a
  | some (i,k,l) =>
    if (c = .lo ∨ c = .ls) ∧ (k = 0 ∨
        (k.toNat < 2^63 ∧ (∃ sl ∈ p.slices, sl.count.entryId = l) ∧
          proveDiffLe i l 0 a.edges = true)) then
      {a with edges := ⟨i,l,k.toNat + if c = .lo then 1 else 0⟩ :: a.edges}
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
    refine ⟨h.reg,h.cmp,?_,h.stack,h.depth,h.saved,h.ro,h.platform,h.vec⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · simpa [DiffEdge.holds,Nat.add_assoc] using cmp
    · exact h.edges _ hd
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

/-- Unsupported instructions, including unresolved calls, fail closed.
    This pass handles straight-line code. Branches and RET are below. -/
def advance (p : Arm64Policy) (a : Abs) : Arm64Insn → Option Abs
  | .alu op w d n m => do
    guard (n ≠ .sp ∧ m ≠ .sp ∧ divOK p a w n m op = true)
    put a d (aluVal op w (a.reg n) (a.reg m))
  | .addShift .w64 d n m k => do
    guard (n ≠ .sp ∧ m ≠ .sp)
    put a d (sumVal (a.reg n) (a.reg m) k.toNat)
  | .addImm sub .w64 .sp .sp k => adjust p a sub (k.zeroExtend 64).toNat
  | .mov .w64 d n => do
    guard (n ≠ .sp)
    put a d (a.reg n)
  | .mov .w32 d _ | .extend _ d _ | .csel _ d .. => put a d .top
  | .cset _ d c => put a d (.test a.cmp c)
  | .movz w d k hw => put a d (.lit (clip w (BitVec.ofNat 64 k.toNat <<< (hw.toNat*16))))
  | .cmp .w64 n m => do
    guard (n ≠ .sp ∧ m ≠ .sp)
    return {a with cmp := compare (a.reg n) (a.reg m)}
  | .cmpImm .. => some {a with cmp := none}
  | .mem op t n (.scaled k) => do
    guard (n ≠ .xzr ∧ addrOK p a n (k.toNat*op.shape.1) op.shape.1 op.shape.2.1 = true)
    if op.shape.2.1 then return a else put a t .top
  | .ldrQ t n (.scaled k) => do
    guard (n ≠ .xzr ∧ addrOK p a n (k.toNat*16) 16 false = true ∧ t ∉ savedV)
    return a
  | .strQ _ n (.scaled k) => do
    guard (n ≠ .xzr ∧ addrOK p a n (k.toNat*16) 16 true = true)
    return a
  | .neon _ d .. => if d ∈ savedV then none else some a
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
    split at ok <;> try contradiction
    rename_i eq
    cases eq
    refine ⟨trivial,_,?_,rfl,adjust_sound he ht ok⟩
    simp [step,guard,valid,clip,State.put,State.read]
  case mov w d n =>
    cases w <;> simp [guard,Option.bind_eq_some_iff] at ok
    · simp [DivSafe,step,guard,valid]
      exact ht.putX (v := .top) trivial ok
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
  case extend | csel =>
    simp [DivSafe,step,guard,valid]
    exact ht.putX (v := .top) trivial ok
  case cmp w n m =>
    cases w <;> simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨hn,hm⟩,rfl⟩ := ok
    simp [DivSafe,step,guard,valid]
    exact ⟨h.reg,cmp_sound (h.reg _ hn) (h.reg _ hm),h.edges,h.stack,h.depth,h.saved,h.ro,h.platform,h.vec⟩
  case cmpImm =>
    simp at ok
    subst b
    simp [DivSafe,step,guard,valid]
    exact ⟨h.reg,trivial,h.edges,h.stack,h.depth,h.saved,h.ro,h.platform,h.vec⟩
  case stp =>
    obtain ⟨lo,post⟩ := push_sound wf he ht ok
    refine ⟨trivial,_,?_,rfl,post⟩
    simp [step,guard,valid,show im.stackLo + 16 ≤ s.sp.toNat from lo,State.read]
  case ldp =>
    obtain ⟨hi,post⟩ := pop_sound he ht ok
    refine ⟨trivial,_,?_,by simp,post⟩
    simp [step,guard,valid,show s.sp.toNat + 16 ≤ im.stackHi from hi,State.load]
  case neon =>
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
      exact ⟨trivial,_,rfl,rfl,ht.store wf he span⟩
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
    exact ht.store wf he span

structure Cut where
  pc : Nat
  index : R
  keep : List R

abbrev Arm64Cert := List Cut

-- At a loop head, forget temporaries, flags and difference edges and bind
-- ID 31 to the current counter. Never retain facts about the old counter.
def widen (cert : Arm64Cert) (pc : Nat) (a : Abs) : Abs :=
  match cert.find? (·.pc == pc) with
  | none => a
  | some cut =>
    {a with cmp := none, edges := [], reg := fun r =>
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
  refine ⟨s.read cut.index,?_,trivial,by simp,h.stack,h.depth,h.saved,h.ro,h.platform,h.vec⟩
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
     a.pairs = b.pairs ∧ a.locals = b.locals) (by
  constructor
  · rintro ⟨hr,hc,he,hp,hl⟩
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

abbrev Node := Nat × Abs
abbrev Graph := List Node

def node (cert : Arm64Cert) (pc : Nat) (a : Abs) : Node := (pc,widen cert pc a)

def edges (p : Arm64Policy) (cert : Arm64Cert) (pc : Nat) (a : Abs) (i : Arm64Insn) :
    Option Graph := do
  let fall := node cert (pc+1) a
  let jump := fun (d : Int) (b : Abs) => do
    guard (0 ≤ (pc : Int) + d)
    return node cert ((pc : Int)+d).toNat b
  match i with
  | .ret => guard (balanced a); return []
  | .b k => return [← jump k.toInt a]
  | .bCond c k => return [← jump k.toInt (refineTaken p a a.cmp c),fall]
  | .cbz _ n k => return [← jump k.toInt a,node cert (pc+1) (refineNZ p a n)]
  | .cbnz _ n k => return [← jump k.toInt (refineNZ p a n),fall]
  | _ => return [node cert (pc+1) (← advance p a i)]

def inspect (p : Arm64Policy) (cert : Arm64Cert) (code : Array Arm64Insn) (n : Node) :
    Option Graph := do
  let i ← code[n.1]?
  guard i.valid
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
  decide (node cert 0 {} ∈ g) && (decide (∀ n ∈ g, Backed n.2) && g.all fun n =>
    match inspect p cert code n with
    | none => false
    | some next => next.all fun m => decide (m ∈ g))

def arm64_certify (p : Arm64Policy) (cert : Arm64Cert) (code : Array Arm64Insn) : Bool :=
  closed p cert code (inferGraph p cert code (8 * code.size + 1) [] [node cert 0 {}])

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
    obtain ⟨i,hi,hv,hn⟩ := eq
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

def Progress (im : Image) (e : State) (g : Graph) (s : State) (i : Arm64Insn) : Prop :=
  DivSafe s i ∧ ((i = .ret ∧ Preserved e s) ∨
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
    Progress im e g s i := by
  unfold edges at trans
  split at trans
  · simp [guard,Option.bind_eq_some_iff] at trans
    exact ⟨trivial,.inl ⟨rfl,restored h trans.1⟩⟩
  · simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr ⟨by simp,?_⟩⟩
    simp [step,guard,valid]
    exact jump_sound ok layout hp h lo (sub _ (by simp))
  · simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr ⟨by simp,?_⟩⟩
    simp [step,guard,valid]
    exact branch_pair ok layout hp (refine_sound he h h.cmp) (fun _ => h) lo (sub _ (by simp)) (sub _ (by simp))
  · simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr ⟨by simp,?_⟩⟩
    simp [step,guard,valid]
    simp [Arm64Insn.valid] at valid
    rename_i w n k
    refine branch_pair (f := refineNZ p a n) ok layout hp (fun _ => h) ?_ lo (sub _ (by simp)) (sub _ (by simp))
    intro nz
    simp at nz
    exact refineNZ_sound he h valid nz
  · simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr ⟨by simp,?_⟩⟩
    simp [step,guard,valid]
    simp [Arm64Insn.valid] at valid
    rename_i w n k
    refine branch_pair (b := refineNZ p a n) ok layout hp ?_ (fun _ => h) lo (sub _ (by simp)) (sub _ (by simp))
    intro nz
    simp at nz
    exact refineNZ_sound he h valid nz
  · simp [Option.bind_eq_some_iff] at trans
    obtain ⟨b,adv,rfl⟩ := trans
    obtain ⟨div,t,st,pos,ht⟩ := advance_sound wf he h valid adv
    have nr : i ≠ .ret := by rintro rfl; simp [advance] at adv
    exact ⟨div,.inr ⟨nr,t,st,at_node (cert := cert) (pc := pc+1) (sub _ (by simp)) (by omega) ht⟩⟩

theorem node_progress (wf : MemWF im) (he : Entry p im e) (layout : Layout im)
    {cert g} (ok : closed p cert im.code g = true) (hs : AtNode im e g s) :
    stackOK im s ∧ ReadOnly im e s.bytes ∧ s.x .x18 = e.x .x18 ∧
    ∃ i, fetch im s = some i ∧ Progress im e g s i := by
  obtain ⟨pc,a,j,hn,hp,h⟩ := hs
  obtain ⟨i,next,hi,valid,trans,sub⟩ := inspect_closed ok hn
  refine ⟨h.stack,h.ro,h.platform,i,?_,progress wf he layout ok hp h valid trans sub⟩
  have := layout.1
  simp [fetch,guard,show im.base ≤ s.pc by omega,show s.pc % 4 = 0 by omega,
    show (s.pc-im.base)/4 = pc by omega,hi]

/-- Reachability stops at the ABI return boundary. There is no bound on
    the number of steps, and no premise that execution terminates. -/
inductive Reachable (im : Image) (e : State) : State → Prop where
  | start : Reachable im e e
  | step {s t i} : Reachable im e s → fetch im s = some i → i ≠ .ret →
      Arm64.step im s i = some t → Reachable im e t

def Safe (im : Image) (e : State) : Prop :=
  ∀ s, Reachable im e s → stackOK im s ∧ FrameSafe e s ∧ ReadOnly im e s.bytes ∧ s.x .x18 = e.x .x18 ∧
    ∃ i, fetch im s = some i ∧ DivSafe s i ∧ (i = .ret → Preserved e s) ∧
      ∃ t, step im s i = some t

theorem arm64_certify_sound {cert} (ok : arm64_certify p cert im.code = true)
    (wf : MemWF im) (layout : Layout im) (he : Entry p im e) : Safe im e := by
  unfold arm64_certify at ok
  generalize inferGraph _ _ _ _ _ _ = g at ok
  have inv (s) (reach : Reachable im e s) : AtNode im e g s := by
    induction reach with
    | start =>
      have h0 := ok
      simp only [closed,Bool.and_eq_true,decide_eq_true_eq] at h0
      exact at_node h0.1 (by simp [he.pc]) (initial he)
    | step _ hf ne st ih =>
      obtain ⟨_,_,_,i,fi,_,post⟩ := node_progress wf he layout ok ih
      rw [hf] at fi
      cases fi
      rcases post with ⟨eq,_⟩ | ⟨_,t,ht,hn⟩
      · contradiction
      · rw [st] at ht; cases ht; exact hn
  intro s reach
  obtain ⟨hs,hr,hx,i,hi,div,post⟩ := node_progress wf he layout ok (inv s reach)
  have frame : FrameSafe e s := by
    obtain ⟨pc,a,j,hg,_,h⟩ := inv s reach
    have check := ok
    simp only [closed,Bool.and_eq_true,decide_eq_true_eq] at check
    exact h.frameSafe (check.2.1 _ hg)
  refine ⟨hs,frame,hr,hx,i,hi,div,?_⟩
  rcases post with ⟨rfl,rest⟩ | ⟨ne,t,st,_⟩
  · exact ⟨fun _ => rest,_,rfl⟩
  · exact ⟨fun eq => False.elim (ne eq),t,st⟩

theorem Safe.immutable_slice (he : Entry p im e) (safe : Safe im e)
    {l} (hl : l ∈ p.slices) (ro : l.write = false) (reach : Reachable im e s)
    {i : Nat} (hi : i < (e.read l.count).toNat * l.stride) :
    s.bytes ((e.read l.base).toNat+i) = e.bytes ((e.read l.base).toNat+i) := by
  obtain ⟨_,_,_,r,hr,base,len,_,_,perm,_⟩ := he.slices l hl
  exact (safe s reach).2.2.1 r hr (perm.trans ro) _ (by rw [base]; omega)
    (by rw [base,len]; omega)

end MallowCert.Arm64
