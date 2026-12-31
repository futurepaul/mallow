import MallowCert.Core.Abi
import MallowCert.Core.DiffGraph

/-! Pointer capabilities, stack slots and access checks, shared by every ISA.

    A register or slot carries a `ValId` and a `CoreCap`. Spilling and reloading keep both,
    so a bound proved before a spill still applies after the reload. The model leaves I/O
    ownership and protected pointer fields to the ISA layer. `Regions` should contain only
    the regions that code may touch at that point. -/
namespace MallowCert.Core

structure CoreRegion where
  base : BitVec 64
  len : Nat
  writable : Bool
  volatile : Bool := false

abbrev Regions := Nat → Option CoreRegion

inductive CoreCap where
  | scalar
  | ptr (rid size : Nat) (writable : Bool)
  /-- `lenVal` names the element count, wherever the count itself is stored. -/
  | sliceRegion (rid : Nat) (lenVal : ValId) (stride : Nat) (writable : Bool)
  deriving DecidableEq, Repr

/-- The bytes [addr, addr + n) lie in one region, without wraparound, and may be written if
    `write` is set. This is both what a capability promises and what an access needs. -/
def Grant (m : Regions) (rid : Nat) (addr : BitVec 64) (n : Nat) (write : Bool) : Prop :=
  ∃ r, m rid = some r ∧ r.base.toNat ≤ addr.toNat ∧ addr.toNat + n ≤ r.base.toNat + r.len ∧
    r.base.toNat + r.len < 2^64 ∧ (write = true → r.writable = true)

def CoreCap.Holds (m : Regions) (env : Env) (val : BitVec 64) : CoreCap → Prop
  | .scalar => True
  | .ptr rid size wr => Grant m rid val size wr
  | .sliceRegion rid lenVal stride wr => Grant m rid val ((env lenVal).toNat * stride) wr

/-- Part of a grant is a grant. -/
theorem Grant.part {m : Regions} {rid n k : Nat} {p off : BitVec 64} {wr write : Bool}
    (h : Grant m rid p n wr) (hk : off.toNat + k ≤ n) (hw : write = true → wr = true) :
    Grant m rid (p + off) k write := by
  obtain ⟨r, hr, lo, hi, wrap, hwr⟩ := h
  have : (p + off).toNat = p.toNat + off.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨r, hr, by omega, by omega, wrap, fun w => hwr (hw w)⟩

theorem Grant.size_lt {m : Regions} {rid n : Nat} {p : BitVec 64} {wr : Bool} (h : Grant m rid p n wr) :
    n < 2^64 := by
  obtain ⟨r, _, _, _, _, _⟩ := h; omega

def CoreCap.fresh (v : ValId) : CoreCap → Bool
  | .sliceRegion _ lenVal _ _ => lenVal != v
  | _ => true

theorem CoreCap.Holds.define {m : Regions} {env : Env} {val x : BitVec 64} {cap : CoreCap}
    (h : cap.Holds m env val) {v : ValId} (hv : cap.fresh v = true) :
    cap.Holds m (fun i => if i = v then x else env i) val := by
  cases cap <;> simp_all [CoreCap.Holds, CoreCap.fresh]

/-- `s[k..]`: the pointer moves up by `k` elements and `len'` counts what is left. -/
theorem CoreCap.Holds.subslice {m : Regions} {env : Env} {p : BitVec 64} {rid stride : Nat}
    {len len' k : ValId} {wr : Bool} (h : (CoreCap.sliceRegion rid len stride wr).Holds m env p)
    (hs : stride < 2^64) (hk : (env k).toNat + (env len').toNat ≤ (env len).toNat) :
    (CoreCap.sliceRegion rid len' stride wr).Holds m env (p + env k * BitVec.ofNat 64 stride) := by
  have size := h.size_lt
  have le := Nat.mul_le_mul_right stride hk
  rw [Nat.add_mul] at le
  refine Grant.part h ?_ id
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (by omega)]
  exact le

/-! ## Accesses -/

/-- `base + index * scale + disp`, touching `bytes` bytes. -/
structure Access where
  index : Option ValId := none
  scale : Nat := 1
  disp : Nat := 0
  bytes : Nat
  write : Bool := false
  deriving DecidableEq, Repr

def Access.offset (a : Access) (env : Env) : BitVec 64 :=
  match a.index with
  | some i => env i * BitVec.ofNat 64 a.scale + BitVec.ofNat 64 a.disp
  | none => BitVec.ofNat 64 a.disp

/-- The access stays inside `size` bytes for every index the graph allows. -/
def Access.fits (a : Access) (g : DiffGraph) (size : Nat) : Bool :=
  (match a.index with | some i => g.hi i * a.scale | none => 0) + a.disp + a.bytes ≤ size

theorem indexed_toNat {x : BitVec 64} {scale disp n : Nat} (hs : scale < 2^64) (hn : n < 2^64)
    (h : x.toNat * scale + disp ≤ n) :
    (x * BitVec.ofNat 64 scale + BitVec.ofNat 64 disp).toNat = x.toNat * scale + disp := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs,
    Nat.mod_eq_of_lt (a := disp) (by omega), Nat.mod_eq_of_lt (a := x.toNat * scale) (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem Access.fits_sound {a : Access} {g : DiffGraph} {env : Env} (h : g.Holds env) {size : Nat}
    (hs : a.scale < 2^64) (hn : size < 2^64) (ok : a.fits g size = true) :
    (a.offset env).toNat + a.bytes ≤ size := by
  simp only [fits, decide_eq_true_eq] at ok
  unfold offset
  cases hi : a.index with
  | none =>
    simp only [hi] at ok ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  | some i =>
    simp only [hi] at ok ⊢
    have := Nat.mul_le_mul_right a.scale (h.bounds i).2
    rw [indexed_toNat hs hn (by omega)]
    omega

/-- Elements covered by `n` bytes. -/
def elements (n stride : Nat) : Nat := (n + stride - 1) / stride

theorem elements_cover {n stride : Nat} (hs : 0 < stride) : n ≤ elements n stride * stride := by
  have hd := Nat.div_add_mod (n + stride - 1) stride
  have hm := Nat.mod_lt (n + stride - 1) hs
  rw [Nat.mul_comm] at hd
  unfold elements
  omega

/-- An element access through `len`, with the index scaled by the access or beforehand.
    A pre-scaled index comes from a multiply such as `madd`, for strides like 12. -/
def Access.element (a : Access) (g : DiffGraph) (scaled : List ScaledBy) (len : ValId) (stride : Nat) : Bool :=
  match a.index with
  | none => false
  | some i =>
    (a.scale == stride && g.proveDiffLe i len (elements (a.disp + a.bytes) stride)) ||
    (a.scale == 1 && scaled.any fun p => p.scaled == i && p.stride == stride &&
      p.extra + a.disp + a.bytes ≤ stride && g.proveDiffLe p.idx len 1)

theorem Access.element_sound {a : Access} {g : DiffGraph} {env : Env} (h : g.Holds env)
    {scaled : List ScaledBy} (hp : ∀ p ∈ scaled, p.holds env) {len : ValId} {stride : Nat}
    (h0 : 0 < stride) (hs : a.scale < 2^64) (hn : (env len).toNat * stride < 2^64)
    (ok : a.element g scaled len stride = true) :
    (a.offset env).toNat + a.bytes ≤ (env len).toNat * stride := by
  unfold element at ok
  unfold offset
  cases hi : a.index with
  | none => simp [hi] at ok
  | some i =>
    simp only [hi, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at ok ⊢
    rcases ok with ⟨hstride, bound⟩ | ⟨one, p, hm, ⟨⟨hv, hst⟩, field⟩, bound⟩
    · have le := Nat.mul_le_mul_right stride (DiffGraph.proveDiffLe_sound h bound)
      have cover := elements_cover (n := a.disp + a.bytes) h0
      rw [Nat.add_mul] at le
      rw [hstride] at hs ⊢
      rw [indexed_toNat hs hn (by omega)]
      omega
    · subst hv hst
      have := (ScaledBy.inBounds (hp p hm) (DiffGraph.proveDiffLe_sound h bound) field hn).2
      rw [one, indexed_toNat (by omega) hn (by omega)]
      omega

def accessInBounds (g : DiffGraph) (scaled : List ScaledBy) (cap : CoreCap) (a : Access) : Bool :=
  a.scale < 2^64 &&
  match cap with
  | .scalar => false
  | .ptr _ size wr => (!a.write || wr) && a.fits g size
  | .sliceRegion _ len stride wr =>
      (!a.write || wr) && 0 < stride &&
      (a.fits g (g.lowerBound len * stride) || a.element g scaled len stride)

def CoreCap.region : CoreCap → Nat
  | .scalar => 0
  | .ptr rid _ _ | .sliceRegion rid _ _ _ => rid

/-- An accepted access touches only bytes that the capability grants. -/
theorem accessInBounds_sound {g : DiffGraph} {env : Env} (h : g.Holds env) {scaled : List ScaledBy}
    (hp : ∀ p ∈ scaled, p.holds env) {m : Regions} {cap : CoreCap} {base : BitVec 64} {a : Access}
    (hc : cap.Holds m env base) (ok : accessInBounds g scaled cap a = true) :
    Grant m cap.region (base + a.offset env) a.bytes a.write := by
  simp only [accessInBounds, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hs, ok⟩ := ok
  have write : ∀ {wr : Bool}, (!a.write || wr) = true → a.write = true → wr = true := by
    intro wr hw w; simpa [w] using hw
  cases cap with
  | scalar => simp at ok
  | ptr rid size wr =>
    simp only [Bool.and_eq_true] at ok
    exact Grant.part hc (a.fits_sound h hs hc.size_lt ok.2) (write ok.1)
  | sliceRegion rid len stride wr =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true (a.fits _ _)] at ok
    obtain ⟨⟨hw, h0⟩, ok⟩ := ok
    refine Grant.part hc ?_ (write hw)
    have size : (env len).toNat * stride < 2^64 := Grant.size_lt hc
    rcases ok with ok | ok
    · have le := Nat.mul_le_mul_right stride (DiffGraph.lowerBound_sound h len)
      exact Nat.le_trans (a.fits_sound h hs (by omega) ok) le
    · exact a.element_sound h hp h0 hs size ok

/-- An access to a local array at frame offsets [off, off + len) stays inside the array, so it
    can neither leave the frame nor touch another slot. -/
theorem slotArray_inBounds {g : DiffGraph} {env : Env} (h : g.Holds env) {a : Access} {off len frame : Nat}
    (hs : a.scale < 2^64) (hf : off + len ≤ frame) (hn : frame < 2^64) (ok : a.fits g len = true) :
    let at_ := (BitVec.ofNat 64 off + a.offset env).toNat
    off ≤ at_ ∧ at_ + a.bytes ≤ off + len := by
  have := a.fits_sound h hs (by omega) ok
  dsimp only
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := off) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## Accepted patterns

    Soundness alone would allow a checker that rejects everything. These say which source
    patterns pass, for every size and offset. -/

/-- `c.h[i & mask]`, `tt[i & mask]` and `slot[i & mask]`. -/
theorem masked_index_fits (g : DiffGraph) (d i : ValId) {mask scale disp bytes size : Nat} (write : Bool)
    (h : mask * scale + disp + bytes ≤ size) :
    (Access.mk (some d) scale disp bytes write).fits (g.stepAndConst d i mask) size = true := by
  have hi : (g.stepAndConst d i mask).hi d ≤ mask :=
    Nat.le_trans (DiffGraph.hi_addRange _ _ _ _) (Nat.min_le_right _ _)
  have := Nat.mul_le_mul_right scale hi
  simp only [Access.fits, decide_eq_true_eq]
  omega

/-- `if i < n { c.h[i] }` where `n` is a constant. -/
theorem compared_index_fits (g : DiffGraph) (i n : ValId) {count scale disp bytes size : Nat} (write : Bool)
    (hne : i ≠ n) (hn : g.hi n ≤ count) (h : (count - 1) * scale + disp + bytes ≤ size) :
    (Access.mk (some i) scale disp bytes write).fits (g.refineCmp .lt i n true) size = true := by
  have hi : (g.refineCmp .lt i n true).hi i ≤ count - 1 := by
    have bound : ∀ v, g.hi v < 2^64 := fun v => (g.interval v).hi.isLt
    simp only [DiffGraph.refineCmp, bound, decide_true, Bool.and_self, ite_true, DiffGraph.assume,
      DiffGraph.assumeLe]
    have skip : ∀ (g : DiffGraph) (l u : Nat), (g.addRange n l u).hi i = g.hi i := by
      intro g l u
      simp [DiffGraph.hi, DiffGraph.interval, DiffGraph.addRange, beq_eq_false_iff_ne.mpr hne.symm]
    rw [skip]
    exact Nat.le_trans (DiffGraph.hi_addRange _ _ _ _) (by omega)
  have := Nat.mul_le_mul_right scale hi
  simp only [Access.fits, decide_eq_true_eq]
  omega

/-- `if i >= s.len { return } s[i]`, for any stride and any field inside the element. -/
theorem early_return_accepted (g : DiffGraph) (i len : ValId) {rid stride disp bytes : Nat}
    {wr write : Bool} (h0 : 0 < stride) (hs : stride < 2^64) (hb : disp + bytes ≤ stride)
    (hw : write = true → wr = true) :
    accessInBounds (g.refineCmp .ge i len false) [] (.sliceRegion rid len stride wr)
      ⟨some i, stride, disp, bytes, write⟩ = true := by
  have one : elements (disp + bytes) stride ≤ 1 := by
    unfold elements
    have := Nat.div_lt_of_lt_mul (show disp + bytes + stride - 1 < stride * 2 by omega)
    omega
  have bound : ∀ v, g.hi v < 2^64 := fun v => (g.interval v).hi.isLt
  have edge : (⟨i, len, 1⟩ : DiffFact) ∈ (g.refineCmp .ge i len false).diffs := by
    simp [DiffGraph.refineCmp, bound, DiffGraph.assume, DiffGraph.assumeLe, DiffGraph.addOrder,
      DiffGraph.addRange, DiffGraph.Cmp.neg]
  have up : (len, 1) ∈ (g.refineCmp .ge i len false).uppers i :=
    List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, edge, by simp⟩)
  have ok : (g.refineCmp .ge i len false).proveDiffLe i len (elements (disp + bytes) stride) = true := by
    have : (g.refineCmp .ge i len false).uppers i |>.any fun p =>
        ((g.refineCmp .ge i len false).gap len ((g.refineCmp .ge i len false).lowerBound len) p).any
          (elements (disp + bytes) stride ≤ ·) :=
      List.any_eq_true.mpr ⟨_, up, by simpa [DiffGraph.gap] using one⟩
    simp [DiffGraph.proveDiffLe, this]
  have hw' : (!write || wr) = true := by cases write <;> simp_all
  simp [accessInBounds, Access.element, ok, h0, hs, hw']

/-! ## Stack slots -/

structure StackSlotState where
  init : Bool
  valId : ValId
  cap : CoreCap
  deriving DecidableEq, Repr

structure FrameSlot where
  off : Nat
  bytes : Nat
  state : StackSlotState
  deriving DecidableEq, Repr

/-- What an ISA supplies: a zero-extended load of `n` bytes at a frame offset. It returns
    `none` if any of those bytes was never written. -/
abbrev StackRead := Nat → Nat → Option (BitVec 64)

def Apart (off n off' n' : Nat) : Prop := off + n ≤ off' ∨ off' + n' ≤ off

instance (off n off' n' : Nat) : Decidable (Apart off n off' n') := inferInstanceAs (Decidable (_ ∨ _))

/-- `read'` is the stack after a write to [off, off + n). -/
def OnlyWrites (read read' : StackRead) (off n : Nat) : Prop :=
  ∀ off' n', Apart off' n' off n → read' off' n' = read off' n'

/-- `read'` is the stack after storing the low `n` bytes of `v` at `off`. -/
structure Stored (read read' : StackRead) (off n : Nat) (v : BitVec 64) : Prop where
  value : v.toNat < 2^(8 * n) → read' off n = some v
  others : OnlyWrites read read' off n

def FrameSlot.Holds (m : Regions) (env : Env) (read : StackRead) (s : FrameSlot) : Prop :=
  s.state.init = true → read s.off s.bytes = some (env s.state.valId) ∧
    s.state.cap.Holds m env (env s.state.valId)

def FrameHolds (m : Regions) (env : Env) (read : StackRead) (slots : List FrameSlot) : Prop :=
  ∀ s ∈ slots, s.Holds m env read

/-- Forget every slot that a write to [off, off + n) may touch. -/
def clobber (slots : List FrameSlot) (off n : Nat) : List FrameSlot :=
  slots.filter fun s => Apart s.off s.bytes off n

/-- Store a value with its capability. A value too wide for the slot is not recorded. -/
def spill (g : DiffGraph) (slots : List FrameSlot) (off n : Nat) (v : ValId) (cap : CoreCap) : List FrameSlot :=
  if g.hi v < 2^(8 * n) then ⟨off, n, ⟨true, v, cap⟩⟩ :: clobber slots off n else clobber slots off n

/-- Load a value and its capability. Uninitialized and partial reads are rejected. -/
def reload (slots : List FrameSlot) (off n : Nat) : Option (ValId × CoreCap) :=
  (slots.find? fun s => s.off == off && s.bytes == n && s.state.init).map fun s => (s.state.valId, s.state.cap)

theorem clobber_sound {m : Regions} {env : Env} {read read' : StackRead} {slots : List FrameSlot}
    (h : FrameHolds m env read slots) {off n : Nat} (hw : OnlyWrites read read' off n) :
    FrameHolds m env read' (clobber slots off n) := by
  intro s hs init
  obtain ⟨hs, apart⟩ := List.mem_filter.mp hs
  obtain ⟨value, cap⟩ := h s hs init
  exact ⟨(hw _ _ (by simpa using apart)).trans value, cap⟩

/-- A store through a checked index changes nothing outside its array. -/
theorem OnlyWrites.widen {read read' : StackRead} {off n off' n' : Nat} (h : OnlyWrites read read' off n)
    (lo : off' ≤ off) (hi : off + n ≤ off' + n') : OnlyWrites read read' off' n' := by
  intro o k apart
  refine h o k ?_
  unfold Apart at apart ⊢
  omega

theorem spill_sound {m : Regions} {g : DiffGraph} {env : Env} (hg : g.Holds env) {read read' : StackRead}
    {slots : List FrameSlot} (h : FrameHolds m env read slots) {off n : Nat} {v : ValId} {cap : CoreCap}
    (hc : cap.Holds m env (env v)) (hw : Stored read read' off n (env v)) :
    FrameHolds m env read' (spill g slots off n v cap) := by
  have rest := clobber_sound h hw.others
  unfold spill
  split
  · have := hg.bounds v
    exact List.forall_mem_cons.mpr ⟨fun _ => ⟨hw.value (by omega), hc⟩, rest⟩
  · exact rest

theorem reload_sound {m : Regions} {env : Env} {read : StackRead} {slots : List FrameSlot}
    (h : FrameHolds m env read slots) {off n : Nat} {v : ValId} {cap : CoreCap}
    (ok : reload slots off n = some (v, cap)) :
    read off n = some (env v) ∧ cap.Holds m env (env v) := by
  obtain ⟨s, hs, heq⟩ := Option.map_eq_some_iff.mp ok
  have key := List.find?_some hs
  simp only [Bool.and_eq_true, beq_iff_eq] at key
  have := h s (List.mem_of_find?_eq_some hs) key.2
  cases heq
  rwa [key.1.1, key.1.2] at this

/-- A reload returns exactly the value and capability that were spilled. -/
theorem reload_spill (g : DiffGraph) (slots : List FrameSlot) (off n : Nat) {v : ValId} (cap : CoreCap)
    (fits : g.hi v < 2^(8 * n)) : reload (spill g slots off n v cap) off n = some (v, cap) := by
  simp [spill, reload, fits]

/-! ### A little-endian byte stack satisfies `Stored` -/

abbrev ByteStack := Nat → Option (Fin 256)

def ByteStack.load (s : ByteStack) (off : Nat) : Nat → Option Nat
  | 0 => some 0
  | n + 1 => do
      let b ← s off
      let rest ← ByteStack.load s (off + 1) n
      return b.val + 256 * rest

def ByteStack.store (s : ByteStack) (off n : Nat) (v : BitVec 64) : ByteStack := fun k =>
  if off ≤ k ∧ k < off + n then some ⟨v.toNat / 256^(k - off) % 256, Nat.mod_lt _ (by decide)⟩ else s k

def ByteStack.read (s : ByteStack) : StackRead := fun off n => (s.load off n).map (BitVec.ofNat 64)

theorem ByteStack.load_congr {s t : ByteStack} {off n : Nat} (h : ∀ k, off ≤ k → k < off + n → s k = t k) :
    s.load off n = t.load off n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    unfold load
    rw [h off (Nat.le_refl _) (by omega), ih fun k hl hh => h k (by omega) (by omega)]

theorem ByteStack.load_value {s : ByteStack} {off n x : Nat}
    (h : ∀ i, i < n → s (off + i) = some ⟨x / 256^i % 256, Nat.mod_lt _ (by decide)⟩) :
    s.load off n = some (x % 256^n) := by
  induction n generalizing off x with
  | zero => simp [load, Nat.mod_one]
  | succ n ih =>
    have rest := ih (off := off + 1) (x := x / 256) fun i hi => by
      have := h (i + 1) (by omega)
      rw [show off + 1 + i = off + (i + 1) by omega, this]
      simp only [Nat.pow_succ', Nat.div_div_eq_div_mul]
    have first := h 0 (by omega)
    simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one] at first
    simp only [load, first, rest, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Nat.pow_succ',
      Nat.mod_mul]

theorem ByteStack.stored (s : ByteStack) (off n : Nat) (v : BitVec 64) :
    Stored s.read (s.store off n v).read off n v where
  value fits := by
    have := load_value (s := s.store off n v) (off := off) (n := n) (x := v.toNat) fun i hi => by
      simp [store, hi]
    rw [show (256 : Nat) = 2^8 by decide, ← Nat.pow_mul, Nat.mod_eq_of_lt fits] at this
    simp [read, this]
  others off' n' apart := by
    unfold read
    rw [load_congr (t := s)]
    intro k hl hh
    unfold Apart at apart
    simp only [store]
    rw [ite_eq_right (by omega)]

/-! ## Arguments from the caller -/

/-- A parameter with its symbolic values. A slice's capability names its own length value,
    so the pair stays connected when the ABI puts one word in x7 and the other on the stack. -/
inductive CoreParam where
  | scalar (k : AbiScalarKind) (v : ValId)
  | ptr (v : ValId) (rid size : Nat) (writable : Bool)
  | slice (v len : ValId) (rid stride : Nat) (writable : Bool)
  deriving DecidableEq, Repr

def CoreParam.shape : CoreParam → AbiParamShape
  | .scalar k _ => .scalar k
  | .ptr .. => .ptr
  | .slice .. => .slice

def CoreParam.words : CoreParam → List (ValId × CoreCap)
  | .scalar _ v => [(v, .scalar)]
  | .ptr v rid size wr => [(v, .ptr rid size wr)]
  | .slice v len rid stride wr => [(v, .sliceRegion rid len stride wr), (len, .scalar)]

structure CallerCapSpec where
  abi : AbiKind
  params : List CoreParam
  deriving DecidableEq, Repr

/-- Where each argument word arrives, and what it is. -/
def CallerCapSpec.words (c : CallerCapSpec) : List (AbiArgLoc × ValId × CoreCap) :=
  (argLocs c.abi (c.params.map (·.shape))).zip (c.params.flatMap (·.words))

/-- Pairing locations with values drops neither. -/
theorem CallerCapSpec.words_length (c : CallerCapSpec) :
    (argLocs c.abi (c.params.map (·.shape))).length = (c.params.flatMap (·.words)).length := by
  rw [argLocs_length]
  induction c.params with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, ih]
    cases p <;> rfl

/-- Caller-stack arguments as initialized slots. `base` is the distance from the frame
    pointer in use to SP at the call, such as 8 for the return address on x86-64. -/
def CallerCapSpec.slots (c : CallerCapSpec) (base : Nat) : List FrameSlot :=
  c.words.filterMap fun w => match w.1 with
    | .stack off size _ => some ⟨base + off, size, ⟨true, w.2.1, w.2.2⟩⟩
    | _ => none

/-- What the caller promises on entry. -/
def CallerCapSpec.Entry (c : CallerCapSpec) (m : Regions) (env : Env) (gp : Nat → BitVec 64)
    (read : StackRead) (base : Nat) : Prop :=
  ∀ w ∈ c.words, w.2.2.Holds m env (env w.2.1) ∧ match w.1 with
    | .gpReg i => gp i = env w.2.1
    | .fpReg _ => True
    | .stack off size _ => read (base + off) size = some (env w.2.1)

theorem CallerCapSpec.slots_sound {c : CallerCapSpec} {m : Regions} {env : Env} {gp : Nat → BitVec 64}
    {read : StackRead} {base : Nat} (h : c.Entry m env gp read base) :
    FrameHolds m env read (c.slots base) := by
  intro s hs _
  obtain ⟨⟨loc, v, cap⟩, hw, heq⟩ := List.mem_filterMap.mp hs
  obtain ⟨hc, hl⟩ := h _ hw
  cases loc <;> cases heq
  exact ⟨hl, hc⟩

/-- Argument slots do not overlap, so overwriting one keeps the facts about the others. -/
theorem CallerCapSpec.slots_apart (c : CallerCapSpec) (base : Nat) :
    (c.slots base).Pairwise fun s t => Apart s.off s.bytes t.off t.bytes := by
  have ordered : c.words.Pairwise fun a b => a.1.Before b.1 := by
    have h : (argLocs c.abi (c.params.map (·.shape))).Pairwise AbiArgLoc.Before := by
      rw [argLocs_eq]; exact placeWords_ordered _ _ _
    rw [← List.pairwise_map (f := Prod.fst) (R := AbiArgLoc.Before)]
    unfold CallerCapSpec.words
    rwa [List.map_fst_zip (Nat.le_of_eq c.words_length)]
  refine List.Pairwise.filterMap _ ?_ ordered
  intro a b before s hs t ht
  obtain ⟨la, _⟩ := a
  obtain ⟨lb, _⟩ := b
  cases la <;> cases hs
  cases lb <;> cases ht
  simp only [AbiArgLoc.Before] at before
  exact .inl (by dsimp only; omega)

/-- Seven words and a slice on ARM64: the pointer is in x7 and the length on the stack.
    The reloaded length still bounds the pointer. -/
theorem arm64_split_slice_access {abi : AbiKind} (habi : abi = .linuxArm64 ∨ abi = .darwinArm64)
    {m : Regions} {env : Env} {gp : Nat → BitVec 64} {read : StackRead} {p len i rid stride base : Nat}
    {vs : Fin 7 → ValId} (h0 : 0 < stride) (hs : stride < 2^64)
    (h : CallerCapSpec.Entry ⟨abi, (List.ofFn fun j => .scalar .u64 (vs j)) ++ [.slice p len rid stride false]⟩
      m env gp read base)
    {n : BitVec 64} (load : read base 8 = some n) (guard : (env i).toNat < n.toNat) :
    Grant m rid (gp 7 + env i * BitVec.ofNat 64 stride) stride false := by
  have hp := h (.gpReg 7, p, .sliceRegion rid len stride false) (by
    rcases habi with rfl | rfl <;>
      simp [CallerCapSpec.words, List.ofFn_succ, CoreParam.words, CoreParam.shape, argLocs, placeParams, placeFrom,
        abiConfig, startCursor, placeParam, advanceParam, placeWord, advanceWord, inRegister, scalarIsFloat,
        AbiParamLoc.words])
  have hl := h (.stack 0 8 8, len, .scalar) (by
    rcases habi with rfl | rfl <;>
      simp [CallerCapSpec.words, List.ofFn_succ, CoreParam.words, CoreParam.shape, argLocs, placeParams, placeFrom,
        abiConfig, startCursor, placeParam, advanceParam, placeWord, advanceWord, inRegister, scalarIsFloat,
        AbiParamLoc.words, stackOffset, slotAlign, scalarBytes, Lang.alignUp])
  have same : n = env len := Option.some.inj (load.symm.trans hl.2)
  subst same
  rw [show gp 7 = env p from hp.2]
  have le := Nat.mul_le_mul_right stride (show (env i).toNat + 1 ≤ (env len).toNat from guard)
  have size : (env len).toNat * stride < 2^64 := Grant.size_lt hp.1
  rw [Nat.add_mul, Nat.one_mul] at le
  refine Grant.part hp.1 ?_ (by simp)
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (by omega)]
  exact le

end MallowCert.Core
