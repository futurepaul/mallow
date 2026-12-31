import MallowCert.Lang

/-! C calling conventions as executable tables. ExportAbiBlood lowers these definitions
    directly to `compiler/src/ir/abi_gen.blood`.

    A slice or pool is two consecutive words, a pointer and an element count, exactly as
    `bindgen --c` declares them. The words are placed independently, so a slice may be
    split between the last register and the stack.

    Stack offsets are relative to SP at the call instruction, before x86-64 pushes the
    return address. A callee on x86-64 therefore finds an argument 8 bytes higher.
    Variadic calls and aggregates passed by value are outside this model. -/
namespace MallowCert.Core
open Lang (alignUp alignUp_ge alignUp_dvd)

inductive AbiKind where
  | sysvX64 | linuxArm64 | darwinArm64 | win64X64
  deriving DecidableEq, Repr

inductive AbiScalarKind where
  | bool | u8 | i8 | u16 | i16 | u32 | i32 | u64 | i64 | f32 | f64 | ptr
  deriving DecidableEq, Repr

inductive AbiParamShape where
  | scalar (k : AbiScalarKind)
  | ptr
  | slice
  | pool
  deriving DecidableEq, Repr

/-- `size` is the number of meaningful bytes. On ABIs with 8-byte slots the rest of the
    slot is unspecified, so a callee must not load more than `size`. -/
inductive AbiArgLoc where
  | gpReg (idx : Nat)
  | fpReg (idx : Nat)
  | stack (byteOff size align : Nat)
  deriving DecidableEq, Repr

structure AbiParamLoc where
  primary : AbiArgLoc
  /-- The length word of a slice or pool. -/
  aux : Option AbiArgLoc
  deriving DecidableEq, Repr

structure AbiConfig where
  gpArgCount : Nat
  fpArgCount : Nat
  stackSlotMinBytes : Nat
  packNarrowStack : Bool
  shadowSpaceBytes : Nat
  stackAlign : Nat
  /-- Argument i uses register i of either class, as on Win64. -/
  sharedRegCounter : Bool
  deriving DecidableEq, Repr

def abiConfig (abi : AbiKind) : AbiConfig :=
  match abi with
  | .sysvX64 =>
      { gpArgCount := 6
        fpArgCount := 8
        stackSlotMinBytes := 8
        packNarrowStack := false
        shadowSpaceBytes := 0
        stackAlign := 16
        sharedRegCounter := false }
  | .linuxArm64 =>
      { gpArgCount := 8
        fpArgCount := 8
        stackSlotMinBytes := 8
        packNarrowStack := false
        shadowSpaceBytes := 0
        stackAlign := 16
        sharedRegCounter := false }
  | .darwinArm64 =>
      { gpArgCount := 8
        fpArgCount := 8
        stackSlotMinBytes := 1
        packNarrowStack := true
        shadowSpaceBytes := 0
        stackAlign := 16
        sharedRegCounter := false }
  | .win64X64 =>
      { gpArgCount := 4
        fpArgCount := 4
        stackSlotMinBytes := 8
        packNarrowStack := false
        shadowSpaceBytes := 32
        stackAlign := 16
        sharedRegCounter := true }

def scalarBytes (k : AbiScalarKind) : Nat :=
  match k with
  | .bool | .u8 | .i8 => 1
  | .u16 | .i16 => 2
  | .u32 | .i32 | .f32 => 4
  | .u64 | .i64 | .f64 | .ptr => 8

def scalarIsFloat (k : AbiScalarKind) : Bool :=
  match k with
  | .f32 | .f64 => true
  | .bool | .u8 | .i8 | .u16 | .i16 | .u32 | .i32 | .u64 | .i64 | .ptr => false

/-- The next free register of each class and the end of the stack arguments so far. -/
structure AbiCursor where
  gp : Nat
  fp : Nat
  stack : Nat
  deriving DecidableEq, Repr

def slotAlign (cfg : AbiConfig) (k : AbiScalarKind) : Nat :=
  if cfg.packNarrowStack then scalarBytes k else max (scalarBytes k) cfg.stackSlotMinBytes

def inRegister (cfg : AbiConfig) (c : AbiCursor) (k : AbiScalarKind) : Bool :=
  if scalarIsFloat k then decide (c.fp < cfg.fpArgCount) else decide (c.gp < cfg.gpArgCount)

def stackOffset (cfg : AbiConfig) (c : AbiCursor) (k : AbiScalarKind) : Nat :=
  alignUp c.stack (slotAlign cfg k)

def placeWord (cfg : AbiConfig) (c : AbiCursor) (k : AbiScalarKind) : AbiArgLoc :=
  if inRegister cfg c k then
    if scalarIsFloat k then .fpReg c.fp else .gpReg c.gp
  else .stack (stackOffset cfg c k) (scalarBytes k) (slotAlign cfg k)

def advanceWord (cfg : AbiConfig) (c : AbiCursor) (k : AbiScalarKind) : AbiCursor :=
  if inRegister cfg c k then
    { gp := if scalarIsFloat k && !cfg.sharedRegCounter then c.gp else c.gp + 1
      fp := if scalarIsFloat k || cfg.sharedRegCounter then c.fp + 1 else c.fp
      stack := c.stack }
  else
    { gp := c.gp, fp := c.fp
      stack := stackOffset cfg c k + max (scalarBytes k) (slotAlign cfg k) }

def placeParam (cfg : AbiConfig) (c : AbiCursor) (p : AbiParamShape) : AbiParamLoc :=
  match p with
  | .scalar k => { primary := placeWord cfg c k, aux := none }
  | .ptr => { primary := placeWord cfg c .ptr, aux := none }
  | .slice | .pool =>
      { primary := placeWord cfg c .ptr, aux := some (placeWord cfg (advanceWord cfg c .ptr) .u64) }

def advanceParam (cfg : AbiConfig) (c : AbiCursor) (p : AbiParamShape) : AbiCursor :=
  match p with
  | .scalar k => advanceWord cfg c k
  | .ptr => advanceWord cfg c .ptr
  | .slice | .pool => advanceWord cfg (advanceWord cfg c .ptr) .u64

def startCursor (cfg : AbiConfig) : AbiCursor := { gp := 0, fp := 0, stack := cfg.shadowSpaceBytes }

def placeFrom (cfg : AbiConfig) (c : AbiCursor) : List AbiParamShape → List AbiParamLoc
  | [] => []
  | p :: ps => placeParam cfg c p :: placeFrom cfg (advanceParam cfg c p) ps

def endFrom (cfg : AbiConfig) (c : AbiCursor) : List AbiParamShape → AbiCursor
  | [] => c
  | p :: ps => endFrom cfg (advanceParam cfg c p) ps

def placeParams (abi : AbiKind) (params : List AbiParamShape) : List AbiParamLoc :=
  placeFrom (abiConfig abi) (startCursor (abiConfig abi)) params

/-- Bytes the caller reserves below its frame for this call, including shadow space. -/
def frameBytes (abi : AbiKind) (params : List AbiParamShape) : Nat :=
  alignUp (endFrom (abiConfig abi) (startCursor (abiConfig abi)) params).stack (abiConfig abi).stackAlign

/-- FNV-1a over the executable tables above, independent of proofs and paths. -/
def abiSchemaFingerprint : UInt64 :=
  let source := include_str "Abi.lean"
  ((source.splitOn "/-- FNV-1a").headD "").toUTF8.data.foldl
    (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037

/-! ## One word at a time -/

/-- Machine words of a parameter, in the order they are placed. -/
def AbiParamShape.words : AbiParamShape → List AbiScalarKind
  | .scalar k => [k]
  | .ptr => [.ptr]
  | .slice | .pool => [.ptr, .u64]

def AbiParamLoc.words (l : AbiParamLoc) : List AbiArgLoc := l.primary :: l.aux.toList

/-- Every location used by a call, one per machine word. -/
def argLocs (abi : AbiKind) (params : List AbiParamShape) : List AbiArgLoc :=
  (placeParams abi params).flatMap (·.words)

def placeWords (cfg : AbiConfig) (c : AbiCursor) : List AbiScalarKind → List AbiArgLoc
  | [] => []
  | k :: ks => placeWord cfg c k :: placeWords cfg (advanceWord cfg c k) ks

theorem placeFrom_words (cfg : AbiConfig) (ps : List AbiParamShape) (c : AbiCursor) :
    (placeFrom cfg c ps).flatMap (·.words) = placeWords cfg c (ps.flatMap (·.words)) := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    simp only [placeFrom, List.flatMap_cons, ih]
    cases p <;> rfl

theorem endFrom_words (cfg : AbiConfig) (ps : List AbiParamShape) (c : AbiCursor) :
    endFrom cfg c ps = (ps.flatMap (·.words)).foldl (advanceWord cfg) c := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    simp only [endFrom, List.flatMap_cons, List.foldl_append, ih]
    cases p <;> rfl

theorem placeParams_length (abi : AbiKind) (ps : List AbiParamShape) :
    (placeParams abi ps).length = ps.length := by
  suffices ∀ cfg c, (placeFrom cfg c ps).length = ps.length from this _ _
  intro cfg
  induction ps with
  | nil => intro c; rfl
  | cons p ps ih => intro c; simp [placeFrom, ih]

theorem scalarBytes_pos (k : AbiScalarKind) : 0 < scalarBytes k := by cases k <;> decide

theorem slotAlign_ge (cfg : AbiConfig) (k : AbiScalarKind) : scalarBytes k ≤ slotAlign cfg k := by
  unfold slotAlign; split <;> omega

theorem slotAlign_pos (cfg : AbiConfig) (k : AbiScalarKind) : 0 < slotAlign cfg k :=
  Nat.lt_of_lt_of_le (scalarBytes_pos k) (slotAlign_ge cfg k)

/-- A location at or after a cursor, aligned and within the register file. -/
def AbiArgLoc.After (cfg : AbiConfig) (c : AbiCursor) : AbiArgLoc → Prop
  | .gpReg i => c.gp ≤ i ∧ i < cfg.gpArgCount
  | .fpReg i => c.fp ≤ i ∧ i < cfg.fpArgCount
  | .stack off size align => c.stack ≤ off ∧ align ∣ off ∧ 0 < size ∧ size ≤ align

theorem placeWord_after (cfg : AbiConfig) (c : AbiCursor) (k : AbiScalarKind) :
    (placeWord cfg c k).After cfg c := by
  have ge := alignUp_ge c.stack (slotAlign cfg k)
  have dvd := alignUp_dvd c.stack (slotAlign cfg k) (Nat.ne_of_gt (slotAlign_pos cfg k))
  unfold placeWord inRegister
  by_cases hf : scalarIsFloat k = true <;> simp only [hf, ite_true, Bool.false_eq_true, ite_false] <;>
    split <;> simp_all [AbiArgLoc.After, stackOffset, scalarBytes_pos, slotAlign_ge]

theorem advanceWord_le (cfg : AbiConfig) (c : AbiCursor) (k : AbiScalarKind) :
    c.gp ≤ (advanceWord cfg c k).gp ∧ c.fp ≤ (advanceWord cfg c k).fp ∧
      c.stack ≤ (advanceWord cfg c k).stack := by
  have ge := alignUp_ge c.stack (slotAlign cfg k)
  unfold advanceWord
  split <;> dsimp only [stackOffset]
  · refine ⟨?_, ?_, Nat.le_refl _⟩ <;> split <;> omega
  · exact ⟨Nat.le_refl _, Nat.le_refl _, by omega⟩

theorem placeWords_after (cfg : AbiConfig) (ks : List AbiScalarKind) (c : AbiCursor) :
    ∀ l ∈ placeWords cfg c ks, l.After cfg c := by
  induction ks generalizing c with
  | nil => simp [placeWords]
  | cons k ks ih =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact placeWord_after cfg c k
    · have h := ih _ l hl
      have le := advanceWord_le cfg c k
      cases l <;> simp only [AbiArgLoc.After] at h ⊢ <;> refine ⟨by omega, h.2⟩

/-- The first location comes strictly before the second. A stack argument owns its whole slot. -/
def AbiArgLoc.Before : AbiArgLoc → AbiArgLoc → Prop
  | .gpReg i, .gpReg j => i < j
  | .fpReg i, .fpReg j => i < j
  | .stack off size align, .stack off' _ _ => off + max size align ≤ off'
  | _, _ => True

theorem placeWord_before (cfg : AbiConfig) (c : AbiCursor) (k : AbiScalarKind) {l : AbiArgLoc}
    (h : l.After cfg (advanceWord cfg c k)) : (placeWord cfg c k).Before l := by
  unfold placeWord
  unfold advanceWord at h
  by_cases hr : inRegister cfg c k = true <;> by_cases hf : scalarIsFloat k = true <;>
    cases l <;> simp_all [AbiArgLoc.After, AbiArgLoc.Before] <;> omega

theorem placeWords_ordered (cfg : AbiConfig) (ks : List AbiScalarKind) (c : AbiCursor) :
    (placeWords cfg c ks).Pairwise AbiArgLoc.Before := by
  induction ks generalizing c with
  | nil => exact .nil
  | cons k ks ih =>
    exact .cons (fun l hl => placeWord_before cfg c k (placeWords_after cfg ks _ l hl)) (ih _)

/-! ## Properties of every placement -/

theorem argLocs_eq (abi : AbiKind) (ps : List AbiParamShape) :
    argLocs abi ps = placeWords (abiConfig abi) (startCursor (abiConfig abi)) (ps.flatMap (·.words)) :=
  placeFrom_words _ _ _

/-- Each machine word gets exactly one location. -/
theorem argLocs_length (abi : AbiKind) (ps : List AbiParamShape) :
    (argLocs abi ps).length = (ps.flatMap (·.words)).length := by
  suffices ∀ cfg ks c, (placeWords cfg c ks).length = ks.length by rw [argLocs_eq, this]
  intro cfg ks
  induction ks with
  | nil => intro c; rfl
  | cons k ks ih => intro c; simp [placeWords, ih]

theorem argLocs_after (abi : AbiKind) (ps : List AbiParamShape) {l : AbiArgLoc} (h : l ∈ argLocs abi ps) :
    l.After (abiConfig abi) (startCursor (abiConfig abi)) := by
  rw [argLocs_eq] at h
  exact placeWords_after _ _ _ l h

theorem argLocs_before (abi : AbiKind) (ps : List AbiParamShape) {i j : Nat} {a b : AbiArgLoc}
    (hij : i < j) (ha : (argLocs abi ps)[i]? = some a) (hb : (argLocs abi ps)[j]? = some b) :
    a.Before b := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  have h : (argLocs abi ps).Pairwise AbiArgLoc.Before := by
    rw [argLocs_eq]; exact placeWords_ordered _ _ _
  exact List.pairwise_iff_getElem.mp h i j hi hj hij

/-- Every stack argument is naturally aligned and lies inside its own slot. -/
theorem placeParams_aligned (abi : AbiKind) (ps : List AbiParamShape) {off size align : Nat}
    (h : .stack off size align ∈ argLocs abi ps) :
    off % align = 0 ∧ 0 < size ∧ size ≤ align := by
  obtain ⟨_, hd, hs⟩ := argLocs_after abi ps h
  exact ⟨Nat.mod_eq_zero_of_dvd hd, hs⟩

/-- Stack arguments never share a byte, and appear in parameter order. -/
theorem placeParams_no_overlap (abi : AbiKind) (ps : List AbiParamShape) {i j off size align off' size' align' : Nat}
    (hij : i < j) (hi : (argLocs abi ps)[i]? = some (.stack off size align))
    (hj : (argLocs abi ps)[j]? = some (.stack off' size' align')) : off + size ≤ off' := by
  have h : off + max size align ≤ off' := argLocs_before abi ps hij hi hj
  omega

theorem placeParams_gp_regs_disjoint (abi : AbiKind) (ps : List AbiParamShape) {i j r : Nat}
    (hi : (argLocs abi ps)[i]? = some (.gpReg r)) (hj : (argLocs abi ps)[j]? = some (.gpReg r)) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd (argLocs_before abi ps h hi hj) (Nat.lt_irrefl r)
  · exact h
  · exact absurd (argLocs_before abi ps h hj hi) (Nat.lt_irrefl r)

theorem placeParams_fp_regs_disjoint (abi : AbiKind) (ps : List AbiParamShape) {i j r : Nat}
    (hi : (argLocs abi ps)[i]? = some (.fpReg r)) (hj : (argLocs abi ps)[j]? = some (.fpReg r)) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd (argLocs_before abi ps h hi hj) (Nat.lt_irrefl r)
  · exact h
  · exact absurd (argLocs_before abi ps h hj hi) (Nat.lt_irrefl r)

theorem placeParams_in_bounds (abi : AbiKind) (ps : List AbiParamShape) :
    (∀ r, .gpReg r ∈ argLocs abi ps → r < (abiConfig abi).gpArgCount) ∧
    (∀ r, .fpReg r ∈ argLocs abi ps → r < (abiConfig abi).fpArgCount) :=
  ⟨fun _ h => (argLocs_after abi ps h).2, fun _ h => (argLocs_after abi ps h).2⟩

/-- Nothing is placed in the shadow space that Win64 reserves for the callee. -/
theorem placeParams_above_shadow (abi : AbiKind) (ps : List AbiParamShape) {off size align : Nat}
    (h : .stack off size align ∈ argLocs abi ps) : (abiConfig abi).shadowSpaceBytes ≤ off :=
  (argLocs_after abi ps h).1

theorem placeWords_end (cfg : AbiConfig) (ks : List AbiScalarKind) (c : AbiCursor) :
    c.stack ≤ (ks.foldl (advanceWord cfg) c).stack ∧
    ∀ off size align, .stack off size align ∈ placeWords cfg c ks →
      off + size ≤ (ks.foldl (advanceWord cfg) c).stack := by
  induction ks generalizing c with
  | nil => simp [placeWords]
  | cons k ks ih =>
    obtain ⟨le, mem⟩ := ih (advanceWord cfg c k)
    refine ⟨Nat.le_trans (advanceWord_le cfg c k).2.2 le, fun off size align h => ?_⟩
    rcases List.mem_cons.mp h with h | h
    · refine Nat.le_trans ?_ le
      unfold placeWord at h
      unfold advanceWord
      by_cases hr : inRegister cfg c k = true <;> simp only [hr, ite_true, Bool.false_eq_true, ite_false] at h ⊢
      · split at h <;> cases h
      · cases h; omega
    · exact mem off size align h

/-- The caller's reservation covers every stack argument and keeps SP aligned. -/
theorem placeParams_in_frame (abi : AbiKind) (ps : List AbiParamShape) :
    16 ∣ frameBytes abi ps ∧
    ∀ off size align, .stack off size align ∈ argLocs abi ps → off + size ≤ frameBytes abi ps := by
  constructor
  · cases abi <;> exact alignUp_dvd _ 16 (by decide)
  · intro off size align h
    rw [argLocs_eq] at h
    refine Nat.le_trans ((placeWords_end _ _ _).2 off size align h) ?_
    unfold frameBytes
    rw [endFrom_words]
    exact alignUp_ge _ _

/-- Win64 counts both register classes together, so argument i never leaves room for
    a second argument in the other class's register i. -/
theorem win64_regs_exclusive (ps : List AbiParamShape) {r : Nat}
    (hg : .gpReg r ∈ argLocs .win64X64 ps) (hf : .fpReg r ∈ argLocs .win64X64 ps) : False := by
  suffices ∀ (ks : List AbiScalarKind) (c : AbiCursor), c.gp = c.fp →
      .gpReg r ∈ placeWords (abiConfig .win64X64) c ks →
      .fpReg r ∈ placeWords (abiConfig .win64X64) c ks → False by
    rw [argLocs_eq] at hg hf
    exact this _ _ rfl hg hf
  intro ks
  induction ks with
  | nil => intro c _ h; cases h
  | cons k ks ih =>
    intro c hc h h'
    have hc' : (advanceWord (abiConfig .win64X64) c k).gp = (advanceWord (abiConfig .win64X64) c k).fp := by
      unfold advanceWord; split <;> simp [abiConfig, hc]
    have before : ∀ l ∈ placeWords (abiConfig .win64X64) (advanceWord (abiConfig .win64X64) c k) ks,
        l.After (abiConfig .win64X64) (advanceWord (abiConfig .win64X64) c k) := placeWords_after _ _ _
    simp only [placeWords, List.mem_cons] at h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · rw [← h] at h'; cases h'
    · have := before _ h'
      unfold placeWord at h
      unfold advanceWord at this
      split at h <;> first | cases h | (split at h <;> cases h)
      simp_all only [AbiArgLoc.After, abiConfig, ite_true, Bool.or_true, Bool.not_true,
        Bool.and_false, Bool.false_eq_true, ite_false]
      omega
    · have := before _ h
      unfold placeWord at h'
      unfold advanceWord at this
      split at h' <;> first | cases h' | (split at h' <;> cases h')
      simp_all only [AbiArgLoc.After, abiConfig, ite_true, Bool.or_true, Bool.not_true,
        Bool.and_false, Bool.false_eq_true, ite_false]
      omega
    · exact ih _ hc' h h'

/-! ## Reproducers from an Apple M4 and Linux -/

private def scalars (n : Nat) (k : AbiScalarKind) : List AbiParamShape := List.replicate n (.scalar k)

/-- Ten `u32`: the last two are packed on Darwin and take a slot each on Linux. -/
theorem darwinArm64_tenth_u32 :
    (placeParams .darwinArm64 (scalars 10 .u32)).drop 8 = [⟨.stack 0 4 4, none⟩, ⟨.stack 4 4 4, none⟩] ∧
    (placeParams .linuxArm64 (scalars 10 .u32)).drop 8 = [⟨.stack 0 4 8, none⟩, ⟨.stack 8 4 8, none⟩] := by
  decide

theorem darwinArm64_mixed_narrow :
    let ps := scalars 8 .u64 ++ [.scalar .u32, .scalar .u8, .scalar .bool]
    (placeParams .darwinArm64 ps).drop 8 =
      [⟨.stack 0 4 4, none⟩, ⟨.stack 4 1 1, none⟩, ⟨.stack 5 1 1, none⟩] ∧
    (placeParams .linuxArm64 ps).drop 8 =
      [⟨.stack 0 4 8, none⟩, ⟨.stack 8 1 8, none⟩, ⟨.stack 16 1 8, none⟩] := by
  decide

/-- The pointer takes x7 and the length goes to the stack, on both ARM64 systems. -/
theorem arm64_split_slice_x7 :
    let ps := scalars 7 .u64 ++ [.slice]
    (placeParams .linuxArm64 ps).drop 7 = [⟨.gpReg 7, some (.stack 0 8 8)⟩] ∧
    (placeParams .darwinArm64 ps).drop 7 = [⟨.gpReg 7, some (.stack 0 8 8)⟩] := by
  decide

theorem arm64_five_slices :
    let ps := List.replicate 5 .slice ++ [.scalar .u64]
    (placeParams .linuxArm64 ps).drop 4 =
      [⟨.stack 0 8 8, some (.stack 8 8 8)⟩, ⟨.stack 16 8 8, none⟩] ∧
    (placeParams .darwinArm64 ps).drop 4 =
      [⟨.stack 0 8 8, some (.stack 8 8 8)⟩, ⟨.stack 16 8 8, none⟩] ∧
    frameBytes .linuxArm64 ps = 32 ∧ frameBytes .darwinArm64 ps = 32 := by
  decide

end MallowCert.Core
