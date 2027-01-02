import Std

/-! Pure L0 formal model of Lean-certified Copy-and-Patch JIT stencil composition.

    A stencil catalog stores pre-certified x86-64 machine-code templates paired
    with explicit mutable operand holes (`imm32`, `imm64`, `rel32Target`).
    `checkAndStitch` validates a bytecode instruction sequence against the
    catalog, checks slot capacity, entry/terminator structure, abstract operand
    stack height across all CFG edges, immediate value bounds, forward/metered
    branch targets, and patches ONLY declared hole bytes while padding trailing
    slot bytes with `0xCC` (`INT3`).

    Every theorem below uses only standard Lean axioms (`propext`,
    `Classical.choice`, `Quot.sound`), 0 `sorry`, 0 `bv_decide`, and the
    default heartbeat budget. -/
namespace MallowCert.Core.Stencil

def INT3_BYTE : UInt8 := 0xcc
def INT32_MIN : Int := -2147483648
def INT32_MAX : Int := 2147483647
def INT64_MIN : Int := -9223372036854775808
def INT64_MAX : Int := 9223372036854775807

def SLOT_CAP_DEFAULT : Nat := 65536
def MAX_LOCALS : Nat := 64
def MAX_FUEL_CHARGE : Nat := 1000
def MAX_STACK_SLOTS : Nat := 64

/-- Kind of mutable operand hole inside a certified machine-code stencil. -/
inductive HoleKind where
  | imm32
  | imm64
  | rel32Target
  deriving DecidableEq, Repr, BEq

def HoleKind.expectedWidth : HoleKind → Nat
  | .imm32 => 4
  | .imm64 => 8
  | .rel32Target => 4

def HoleKind.code : HoleKind → Nat
  | .imm32 => 0
  | .imm64 => 1
  | .rel32Target => 2

/-- Declared mutable operand byte range inside a stencil template.
    Holes sharing `argSlot` receive the exact same operand value (e.g. both the
    dynamic bounds-check immediate and the array-index immediate). -/
structure PatchHole where
  offset : Nat
  width : Nat
  kind : HoleKind
  minVal : Int
  maxVal : Int
  argSlot : Nat := 0
  deriving DecidableEq, Repr, BEq

/-- One pre-certified x86-64 stencil template and its ABI/safety metadata. -/
structure StencilDef where
  id : Nat
  name : String
  bytes : ByteArray
  holes : List PatchHole
  stackDelta : Int
  maxStackNeed : Nat
  isEntry : Bool
  isTerminator : Bool
  readsMemBounded : Bool
  chargesFuel : Bool

/-- One bytecode instruction to instantiate from a stencil catalog. -/
structure StencilInst where
  stencilId : Nat
  immVal : Int := 0
  targetIdx : Nat := 0
  deriving DecidableEq, Repr, BEq

/-- Validation failures rejected before any byte is published to a slot. -/
inductive StitchError where
  | invalidCatalog
  | emptyProgram
  | badEntry
  | unknownStencil (pc id : Nat)
  | slotOverflow (totalBytes slotCap : Nat)
  | missingTerminator
  | immOutOfRange (pc holeIdx : Nat) (val minVal maxVal : Int)
  | badBranchTarget (pc targetIdx progLen : Nat)
  | unmeteredBackwardBranch (pc targetIdx : Nat)
  | rel32OutOfRange (pc : Nat) (disp : Int)
  | stackViolation (pc : Nat)
  deriving DecidableEq, Repr, BEq

/-- Output of `checkAndStitch`: stitched code, full `INT3`-padded slot image,
    and per-instruction byte start offsets. -/
structure StitchedOutput where
  code : ByteArray
  slotImage : ByteArray
  starts : List Nat
  totalBytes : Nat

/-! ### Pure-arithmetic little-endian encoding & decoding -/

def byteOfNat (u : Nat) (k : Nat) : UInt8 :=
  UInt8.ofNat ((u / 256 ^ k) % 256)

def encodeI32Bytes (v : Int) : List UInt8 :=
  let u : Nat := if 0 ≤ v then v.toNat else (v + 4294967296).toNat
  [byteOfNat u 0, byteOfNat u 1, byteOfNat u 2, byteOfNat u 3]

def decodeI32Bytes (b0 b1 b2 b3 : UInt8) : Int :=
  let u : Nat := b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat
  if u < 2147483648 then (u : Int) else (u : Int) - 4294967296

def encodeI64Bytes (v : Int) : List UInt8 :=
  let u : Nat := if 0 ≤ v then v.toNat else (v + 18446744073709551616).toNat
  [byteOfNat u 0, byteOfNat u 1, byteOfNat u 2, byteOfNat u 3,
   byteOfNat u 4, byteOfNat u 5, byteOfNat u 6, byteOfNat u 7]

def decodeI64Bytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : Int :=
  let u : Nat :=
    b0.toNat +
    256 * b1.toNat +
    65536 * b2.toNat +
    16777216 * b3.toNat +
    4294967296 * b4.toNat +
    1099511627776 * b5.toNat +
    281474976710656 * b6.toNat +
    72057594037927936 * b7.toNat
  if u < 9223372036854775808 then (u : Int) else (u : Int) - 18446744073709551616

theorem byteOfNat_toNat (u k : Nat) : (byteOfNat u k).toNat = (u / 256 ^ k) % 256 := by
  simp [byteOfNat]

theorem encodeI32Bytes_length (v : Int) : (encodeI32Bytes v).length = 4 := rfl

theorem encodeI64Bytes_length (v : Int) : (encodeI64Bytes v).length = 8 := rfl

theorem decodeI32_encodeI32 (v : Int) (hlo : INT32_MIN ≤ v) (hhi : v ≤ INT32_MAX) :
    let bs := encodeI32Bytes v
    decodeI32Bytes (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0) (bs.getD 3 0) = v := by
  simp only [encodeI32Bytes, decodeI32Bytes, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, byteOfNat_toNat, INT32_MIN, INT32_MAX] at *
  split <;> omega

theorem decodeI64_encodeI64 (v : Int) (hlo : INT64_MIN ≤ v) (hhi : v ≤ INT64_MAX) :
    let bs := encodeI64Bytes v
    decodeI64Bytes (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0) (bs.getD 3 0)
                   (bs.getD 4 0) (bs.getD 5 0) (bs.getD 6 0) (bs.getD 7 0) = v := by
  simp only [encodeI64Bytes, decodeI64Bytes, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, byteOfNat_toNat, INT64_MIN, INT64_MAX] at *
  split <;> omega

/-! ### Hole & catalog invariants -/

def holeCovers (h : PatchHole) (j : Nat) : Bool :=
  decide (h.offset ≤ j ∧ j < h.offset + h.width)

def inAnyHole (holes : List PatchHole) (j : Nat) : Bool :=
  holes.any (fun h => holeCovers h j)

def holesDisjoint (h1 h2 : PatchHole) : Bool :=
  decide (h1.offset + h1.width ≤ h2.offset ∨ h2.offset + h2.width ≤ h1.offset)

def pairwiseDisjoint : List PatchHole → Bool
  | [] => true
  | h :: hs => hs.all (holesDisjoint h) && pairwiseDisjoint hs

def holeValid (codeSize : Nat) (h : PatchHole) : Bool :=
  h.width == h.kind.expectedWidth &&
  decide (1 ≤ h.offset) &&
  decide (h.offset + h.width ≤ codeSize) &&
  decide (h.minVal ≤ h.maxVal) &&
  match h.kind with
  | .imm32 => decide (INT32_MIN ≤ h.minVal ∧ h.maxVal ≤ INT32_MAX)
  | .imm64 => decide (INT64_MIN ≤ h.minVal ∧ h.maxVal ≤ INT64_MAX)
  | .rel32Target => decide (INT32_MIN ≤ h.minVal ∧ h.maxVal ≤ INT32_MAX)

def stencilValid (expectedId : Nat) (s : StencilDef) : Bool :=
  s.id == expectedId &&
  decide (0 < s.bytes.size) &&
  s.readsMemBounded &&
  s.holes.all (holeValid s.bytes.size) &&
  pairwiseDisjoint s.holes &&
  (!s.chargesFuel || s.holes.any (fun h => h.kind == .imm32 && decide (1 ≤ h.minVal))) &&
  !(s.isEntry && s.isTerminator)

def catalogValid (cat : Array StencilDef) : Bool :=
  (List.range cat.size).all fun i =>
    match cat[i]? with
    | some s => stencilValid i s
    | none => false

theorem catalogValid_at {cat : Array StencilDef} (hcat : catalogValid cat = true)
    {i : Nat} (hi : i < cat.size) : stencilValid i cat[i] = true := by
  unfold catalogValid at hcat
  rw [List.all_eq_true] at hcat
  have hmem : i ∈ List.range cat.size := List.mem_range.mpr hi
  have h := hcat i hmem
  simp [Array.getElem?_eq_getElem hi] at h
  exact h

theorem holes_disjoint_and_in_bounds {cat : Array StencilDef} (hcat : catalogValid cat = true)
    {i : Nat} (hi : i < cat.size) :
    (∀ h ∈ cat[i].holes, 1 ≤ h.offset ∧ h.offset + h.width ≤ cat[i].bytes.size ∧
      h.width = h.kind.expectedWidth ∧ h.minVal ≤ h.maxVal) ∧
    pairwiseDisjoint cat[i].holes = true := by
  have hs := catalogValid_at hcat hi
  unfold stencilValid at hs
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hall⟩, hdisj⟩, _⟩, _⟩ := hs
  refine ⟨fun h hmem => ?_, hdisj⟩
  rw [List.all_eq_true] at hall
  have hv := hall h hmem
  unfold holeValid at hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  exact ⟨hv.1.1.1.2, hv.1.1.2, hv.1.1.1.1, hv.1.2⟩

/-! ### Functional byte-level patching, concatenation & slot padding -/

def patchByteAt (orig : UInt8) (j : Nat) : List (PatchHole × List UInt8) → UInt8
  | [] => orig
  | (h, bs) :: rest =>
      if h.offset ≤ j ∧ j < h.offset + h.width then
        bs.getD (j - h.offset) orig
      else
        patchByteAt orig j rest

theorem patchByteAt_outside (orig : UInt8) (j : Nat) (patches : List (PatchHole × List UInt8))
    (hout : inAnyHole (patches.map Prod.fst) j = false) :
    patchByteAt orig j patches = orig := by
  induction patches with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨h, bs⟩
      simp only [List.map_cons, inAnyHole, List.any_cons, Bool.or_eq_false_iff,
        holeCovers, decide_eq_false_iff_not] at hout
      simp only [patchByteAt, hout.1, ↓reduceIte]
      exact ih hout.2

theorem patchByteAt_inside (orig : UInt8) (patches : List (PatchHole × List UInt8))
    (hdisj : pairwiseDisjoint (patches.map Prod.fst) = true)
    {h : PatchHole} {bs : List UInt8} (hmem : (h, bs) ∈ patches)
    {r : Nat} (hr : r < h.width) :
    patchByteAt orig (h.offset + r) patches = bs.getD r orig := by
  induction patches with
  | nil => cases hmem
  | cons p rest ih =>
      rcases p with ⟨h0, bs0⟩
      simp only [List.map_cons, pairwiseDisjoint, Bool.and_eq_true] at hdisj
      rcases List.mem_cons.mp hmem with heq | htail
      · injection heq with hh hbs
        subst hh; subst hbs
        have hcond : h.offset ≤ h.offset + r ∧ h.offset + r < h.offset + h.width := by omega
        simp [patchByteAt, hcond]
      · have hmemFst : h ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(h, bs), htail, rfl⟩
        have hdisj0 : holesDisjoint h0 h = true := (List.all_eq_true.mp hdisj.1) h hmemFst
        unfold holesDisjoint at hdisj0
        rw [decide_eq_true_eq] at hdisj0
        have hnot : ¬ (h0.offset ≤ h.offset + r ∧ h.offset + r < h0.offset + h0.width) := by omega
        simp only [patchByteAt, hnot, ↓reduceIte]
        exact ih hdisj.2 htail

def patchStencilList (s : StencilDef) (patches : List (PatchHole × List UInt8)) : List UInt8 :=
  (List.range s.bytes.size).map fun j => patchByteAt (s.bytes.data.getD j 0) j patches

theorem patchStencilList_length (s : StencilDef) (patches : List (PatchHole × List UInt8)) :
    (patchStencilList s patches).length = s.bytes.size := by
  simp [patchStencilList]

theorem patchStencilList_get (s : StencilDef) (patches : List (PatchHole × List UInt8))
    {j : Nat} (hj : j < s.bytes.size) :
    (patchStencilList s patches)[j]'(by rw [patchStencilList_length]; exact hj) =
      patchByteAt (s.bytes.data[j]'hj) j patches := by
  simp [patchStencilList, Array.getD, hj]

def computeStartsAux (acc : Nat) : List Nat → List Nat
  | [] => []
  | len :: rest => acc :: computeStartsAux (acc + len) rest

def computeStarts (lens : List Nat) : List Nat :=
  computeStartsAux 0 lens

def sumLengths : List Nat → Nat
  | [] => 0
  | n :: ns => n + sumLengths ns

theorem computeStartsAux_length (acc : Nat) (lens : List Nat) :
    (computeStartsAux acc lens).length = lens.length := by
  induction lens generalizing acc with
  | nil => rfl
  | cons n ns ih => simp [computeStartsAux, ih]

theorem computeStarts_length (lens : List Nat) : (computeStarts lens).length = lens.length :=
  computeStartsAux_length 0 lens

theorem computeStartsAux_getElem (acc : Nat) (lens : List Nat) {k : Nat} (hk : k < lens.length) :
    (computeStartsAux acc lens)[k]'(by rw [computeStartsAux_length]; exact hk) =
      acc + (computeStarts lens)[k]'(by rw [computeStarts_length]; exact hk) := by
  induction lens generalizing acc k with
  | nil => cases hk
  | cons n ns ih =>
      cases k with
      | zero => simp [computeStarts, computeStartsAux]
      | succ k' =>
          have hk' : k' < ns.length := by simp at hk; omega
          have h1 := ih (acc + n) hk'
          have h2 := ih n hk'
          simp only [computeStarts, computeStartsAux, List.getElem_cons_succ, Nat.zero_add] at h1 h2 ⊢
          omega

theorem computeStarts_cons_succ (n : Nat) (ns : List Nat) {k : Nat} (hk : k < ns.length) :
    (computeStarts (n :: ns))[k + 1]'(by rw [computeStarts_length]; simp; omega) =
      n + (computeStarts ns)[k]'(by rw [computeStarts_length]; exact hk) := by
  simp only [computeStarts, computeStartsAux, List.getElem_cons_succ, Nat.zero_add]
  exact computeStartsAux_getElem n ns hk

theorem flatten_length (ps : List (List UInt8)) :
    ps.flatten.length = sumLengths (ps.map List.length) := by
  induction ps with
  | nil => rfl
  | cons p rest ih => simp [List.flatten, sumLengths, ih]

theorem flatten_getElem_at (ps : List (List UInt8))
    {k : Nat} (hk : k < ps.length)
    {j : Nat} (hj : j < ps[k].length) :
    let start := (computeStarts (ps.map List.length))[k]'(by rw [computeStarts_length, List.length_map]; exact hk)
    ∃ hlt : start + j < ps.flatten.length, ps.flatten[start + j]'hlt = ps[k][j]'hj := by
  induction ps generalizing k with
  | nil => cases hk
  | cons p rest ih =>
      cases k with
      | zero =>
          have hj0 : j < p.length := by simpa using hj
          refine ⟨?_, ?_⟩
          · simp only [computeStarts, computeStartsAux, List.map_cons, List.getElem_cons_zero,
              List.flatten_cons, List.length_append]
            omega
          · simp only [computeStarts, computeStartsAux, List.map_cons, List.getElem_cons_zero,
              Nat.zero_add, List.flatten_cons]
            exact List.getElem_append_left hj0
      | succ k' =>
          have hk' : k' < rest.length := by simp at hk; omega
          have hj' : j < rest[k'].length := by simpa using hj
          obtain ⟨hlt', heq'⟩ := ih hk' hj'
          have hshift := computeStarts_cons_succ p.length (rest.map List.length)
            (by rw [List.length_map]; exact hk')
          refine ⟨?_, ?_⟩
          · simp only [List.map_cons, hshift, List.flatten_cons, List.length_append]
            omega
          · simp only [List.map_cons, hshift, List.flatten_cons]
            have hge : p.length ≤ p.length +
                (computeStarts (rest.map List.length))[k']'(by
                  rw [computeStarts_length, List.length_map]; exact hk') + j := by omega
            rw [List.getElem_append_right hge]
            have hsub : p.length +
                (computeStarts (rest.map List.length))[k']'(by
                  rw [computeStarts_length, List.length_map]; exact hk') + j - p.length =
                (computeStarts (rest.map List.length))[k']'(by
                  rw [computeStarts_length, List.length_map]; exact hk') + j := by omega
            simp only [hsub]
            exact heq'

theorem start_plus_len_le_total (lens : List Nat) {k : Nat} (hk : k < lens.length) :
    (computeStarts lens)[k]'(by rw [computeStarts_length]; exact hk) + lens[k] ≤ sumLengths lens := by
  induction lens generalizing k with
  | nil => cases hk
  | cons n ns ih =>
      cases k with
      | zero => simp [computeStarts, computeStartsAux, sumLengths]
      | succ k' =>
          have hk' : k' < ns.length := by simp at hk; omega
          have h := ih hk'
          have hshift := computeStarts_cons_succ n ns hk'
          simp only [hshift, List.getElem_cons_succ, sumLengths]
          omega

def fillSlot (code : ByteArray) (slotCap : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn fun (i : Fin slotCap) =>
    if h : i.val < code.size then code.data[i.val]'h else INT3_BYTE)

theorem fillSlot_size (code : ByteArray) (slotCap : Nat) :
    (fillSlot code slotCap).size = slotCap := by
  simp only [fillSlot, ByteArray.size, Array.size_ofFn]

theorem fillSlot_get_code (code : ByteArray) (slotCap : Nat)
    {i : Nat} (hi : i < code.size) (hcap : i < slotCap) :
    (fillSlot code slotCap).data[i]'(by simp only [fillSlot, Array.size_ofFn]; exact hcap) =
      code.data[i]'hi := by
  simp only [fillSlot, Array.getElem_ofFn, hi, ↓reduceDIte]

theorem fillSlot_get_trailing (code : ByteArray) (slotCap : Nat)
    {i : Nat} (hge : code.size ≤ i) (hcap : i < slotCap) :
    (fillSlot code slotCap).data[i]'(by simp only [fillSlot, Array.size_ofFn]; exact hcap) =
      INT3_BYTE := by
  have hnot : ¬ (i < code.size) := by omega
  simp only [fillSlot, Array.getElem_ofFn, hnot, ↓reduceDIte]

/-! ### Abstract operand-stack CFG verifier -/

private def scanStackDepthsAux (cat : Array StencilDef) (d : Int) : List StencilInst → List Int
  | [] => []
  | inst :: rest =>
      let delta : Int := match cat[inst.stencilId]? with | some s => s.stackDelta | none => 0
      d :: scanStackDepthsAux cat (d + delta) rest

def scanStackDepths (cat : Array StencilDef) (ops : List StencilInst) : List Int :=
  scanStackDepthsAux cat 0 ops

theorem scanStackDepths_length (cat : Array StencilDef) (ops : List StencilInst) :
    (scanStackDepths cat ops).length = ops.length := by
  unfold scanStackDepths
  suffices ∀ d l, (scanStackDepthsAux cat d l).length = l.length from this 0 ops
  intro d l
  induction l generalizing d with
  | nil => rfl
  | cons inst rest ih => simp [scanStackDepthsAux, ih]

def checkStackAt (cat : Array StencilDef) (ops : List StencilInst) (depths : Array Int)
    (maxStackSlots : Nat) (pc : Nat) : Bool :=
  match ops[pc]? with
  | none => false
  | some inst =>
      match cat[inst.stencilId]?, depths[pc]? with
      | some s, some d =>
          let nextD := d + s.stackDelta
          let baseOk :=
            decide (0 ≤ d) &&
            decide (d ≤ (maxStackSlots : Int)) &&
            decide ((s.maxStackNeed : Int) ≤ d) &&
            decide (0 ≤ nextD) &&
            decide (nextD ≤ (maxStackSlots : Int))
          let fallOk :=
            if s.isTerminator then true
            else
              match depths[pc + 1]? with
              | some dNext => decide (dNext = nextD)
              | none => false
          let branchOk :=
            s.holes.all fun h =>
              if h.kind == .rel32Target then
                match depths[inst.targetIdx]? with
                | some dTgt => decide (dTgt = nextD)
                | none => false
              else true
          baseOk && fallOk && branchOk
      | _, _ => false

private def checkStackCFGAux (cat : Array StencilDef) (ops : List StencilInst) (depths : Array Int)
    (maxStackSlots : Nat) (pc : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
      if checkStackAt cat ops depths maxStackSlots pc then
        checkStackCFGAux cat ops depths maxStackSlots (pc + 1) rem
      else
        some pc

def checkStackCFG (cat : Array StencilDef) (ops : List StencilInst)
    (maxStackSlots : Nat) : Option Nat :=
  let depths := (scanStackDepths cat ops).toArray
  checkStackCFGAux cat ops depths maxStackSlots 0 ops.length

theorem checkStackCFG_none_at {cat : Array StencilDef} {ops : List StencilInst}
    {maxStackSlots : Nat} (hok : checkStackCFG cat ops maxStackSlots = none)
    {pc : Nat} (hpc : pc < ops.length) :
    checkStackAt cat ops (scanStackDepths cat ops).toArray maxStackSlots pc = true := by
  unfold checkStackCFG at hok
  suffices ∀ start rem, checkStackCFGAux cat ops (scanStackDepths cat ops).toArray maxStackSlots start rem = none →
      ∀ k, start ≤ k → k < start + rem →
        checkStackAt cat ops (scanStackDepths cat ops).toArray maxStackSlots k = true by
    exact this 0 ops.length hok pc (Nat.zero_le _) (by omega)
  intro start rem hgo
  induction rem generalizing start with
  | zero => intro k h1 h2; omega
  | succ r ih =>
      unfold checkStackCFGAux at hgo
      split at hgo
      · rename_i hcheck
        intro k h1 h2
        by_cases heq : k = start
        · subst heq; exact hcheck
        · exact ih (start + 1) hgo k (by omega) (by omega)
      · cases hgo

/-! ### Checked relocation and stitching (`checkAndStitch`) -/

def resolveHole (cat : Array StencilDef) (ops : List StencilInst) (starts : Array Nat)
    (pc : Nat) (s : StencilDef) (inst : StencilInst) (holeIdx : Nat) (h : PatchHole)
    : Except StitchError (PatchHole × List UInt8) :=
  match h.kind with
  | .imm32 =>
      if h.minVal ≤ inst.immVal ∧ inst.immVal ≤ h.maxVal then
        .ok (h, encodeI32Bytes inst.immVal)
      else
        .error (.immOutOfRange pc holeIdx inst.immVal h.minVal h.maxVal)
  | .imm64 =>
      if h.minVal ≤ inst.immVal ∧ inst.immVal ≤ h.maxVal then
        .ok (h, encodeI64Bytes inst.immVal)
      else
        .error (.immOutOfRange pc holeIdx inst.immVal h.minVal h.maxVal)
  | .rel32Target =>
      if inst.targetIdx < ops.length then
        match ops[inst.targetIdx]? with
        | none => .error (.badBranchTarget pc inst.targetIdx ops.length)
        | some tgtInst =>
            match cat[tgtInst.stencilId]?, starts[pc]?, starts[inst.targetIdx]? with
            | some tgtS, some pcStart, some tgtStart =>
                if tgtS.isEntry then
                  .error (.badBranchTarget pc inst.targetIdx ops.length)
                else if !s.chargesFuel && inst.targetIdx ≤ pc then
                  .error (.unmeteredBackwardBranch pc inst.targetIdx)
                else
                  let disp : Int := (tgtStart : Int) - ((pcStart + h.offset + 4 : Nat) : Int)
                  if h.minVal ≤ disp ∧ disp ≤ h.maxVal then
                    .ok (h, encodeI32Bytes disp)
                  else
                    .error (.rel32OutOfRange pc disp)
            | _, _, _ => .error (.badBranchTarget pc inst.targetIdx ops.length)
      else
        .error (.badBranchTarget pc inst.targetIdx ops.length)

private theorem resolveHole_props {cat ops starts pc s inst holeIdx h p}
    (hr : resolveHole cat ops starts pc s inst holeIdx h = .ok p) :
    p.1 = h ∧ p.2.length = h.kind.expectedWidth := by
  unfold resolveHole at hr
  cases hk : h.kind <;> simp only [hk] at hr ⊢
  · split at hr
    · cases hr; exact ⟨rfl, rfl⟩
    · cases hr
  · split at hr
    · cases hr; exact ⟨rfl, rfl⟩
    · cases hr
  · split at hr
    · cases ho : ops[inst.targetIdx]? with
      | none => simp only [ho] at hr; cases hr
      | some ti =>
          simp only [ho] at hr
          cases hc : cat[ti.stencilId]? with
          | none => simp only [hc] at hr; cases hr
          | some ts =>
              simp only [hc] at hr
              cases hp1 : starts[pc]? with
              | none => simp only [hp1] at hr; cases hr
              | some ps1 =>
                  simp only [hp1] at hr
                  cases hp2 : starts[inst.targetIdx]? with
                  | none => simp only [hp2] at hr; cases hr
                  | some ps2 =>
                      simp only [hp2] at hr
                      split at hr
                      · cases hr
                      · split at hr
                        · cases hr
                        · split at hr
                          · cases hr; exact ⟨rfl, rfl⟩
                          · cases hr
    · cases hr

def resolveHoles (cat : Array StencilDef) (ops : List StencilInst) (starts : Array Nat)
    (pc : Nat) (s : StencilDef) (inst : StencilInst) (holeIdx : Nat)
    : List PatchHole → Except StitchError (List (PatchHole × List UInt8))
  | [] => .ok []
  | h :: hs =>
      match resolveHole cat ops starts pc s inst holeIdx h with
      | .error e => .error e
      | .ok p =>
          match resolveHoles cat ops starts pc s inst (holeIdx + 1) hs with
          | .error e => .error e
          | .ok rest => .ok (p :: rest)

theorem resolveHoles_map_fst {cat ops starts pc s inst holeIdx holes patches}
    (hres : resolveHoles cat ops starts pc s inst holeIdx holes = .ok patches) :
    patches.map Prod.fst = holes := by
  induction holes generalizing holeIdx patches with
  | nil =>
      simp [resolveHoles] at hres
      subst hres; rfl
  | cons h hs ih =>
      unfold resolveHoles at hres
      cases hr : resolveHole cat ops starts pc s inst holeIdx h with
      | error e => rw [hr] at hres; cases hres
      | ok p =>
          rw [hr] at hres
          cases hrs : resolveHoles cat ops starts pc s inst (holeIdx + 1) hs with
          | error e => rw [hrs] at hres; cases hres
          | ok ps =>
              rw [hrs] at hres
              cases hres
              simp [(resolveHole_props hr).1, ih hrs]

theorem resolveHoles_mem {cat ops starts pc s inst holeIdx holes patches}
    (hres : resolveHoles cat ops starts pc s inst holeIdx holes = .ok patches)
    {h : PatchHole} (hmem : h ∈ holes) :
    ∃ (idx : Nat) (bs : List UInt8),
      (h, bs) ∈ patches ∧ resolveHole cat ops starts pc s inst idx h = .ok (h, bs) := by
  induction holes generalizing holeIdx patches with
  | nil => cases hmem
  | cons h0 hs ih =>
      unfold resolveHoles at hres
      cases hr : resolveHole cat ops starts pc s inst holeIdx h0 with
      | error e => rw [hr] at hres; cases hres
      | ok p =>
          rw [hr] at hres
          cases hrs : resolveHoles cat ops starts pc s inst (holeIdx + 1) hs with
          | error e => rw [hrs] at hres; cases hres
          | ok ps =>
              rw [hrs] at hres
              cases hres
              rcases List.mem_cons.mp hmem with rfl | htail
              · rcases p with ⟨ph, pbs⟩
                have hp := (resolveHole_props hr).1
                simp only at hp; subst hp
                exact ⟨holeIdx, pbs, List.mem_cons_self .., hr⟩
              · obtain ⟨idx, bs, hmemPs, hok⟩ := ih hrs htail
                exact ⟨idx, bs, List.mem_cons_of_mem _ hmemPs, hok⟩

def checkIdsAndLens (cat : Array StencilDef) (pc : Nat) : List StencilInst → Except StitchError (List Nat)
  | [] => .ok []
  | inst :: rest =>
      match cat[inst.stencilId]? with
      | none => .error (.unknownStencil pc inst.stencilId)
      | some s =>
          match checkIdsAndLens cat (pc + 1) rest with
          | .error e => .error e
          | .ok tail => .ok (s.bytes.size :: tail)

private theorem array_getElem?_some_lt {α : Type} {a : Array α} {i : Nat} {x : α}
    (h : a[i]? = some x) : ∃ hi : i < a.size, a[i]'hi = x := by
  by_cases hi : i < a.size
  · simp [Array.getElem?_eq_getElem hi] at h
    exact ⟨hi, h⟩
  · simp [Array.getElem?_eq_none (Nat.le_of_not_lt hi)] at h

theorem checkIdsAndLens_length {cat pc ops lens}
    (hok : checkIdsAndLens cat pc ops = .ok lens) : lens.length = ops.length := by
  induction ops generalizing pc lens with
  | nil => simp [checkIdsAndLens] at hok; subst hok; rfl
  | cons inst rest ih =>
      unfold checkIdsAndLens at hok
      cases hget : cat[inst.stencilId]? with
      | none => rw [hget] at hok; cases hok
      | some s =>
          rw [hget] at hok
          cases htail : checkIdsAndLens cat (pc + 1) rest with
          | error e => rw [htail] at hok; cases hok
          | ok tl => rw [htail] at hok; cases hok; simp [ih htail]

theorem checkIdsAndLens_spec {cat pc ops lens}
    (hok : checkIdsAndLens cat pc ops = .ok lens) :
    ∀ (k : Nat) (hk : k < ops.length),
      ∃ (hid : ops[k].stencilId < cat.size),
        lens[k]'(by rw [checkIdsAndLens_length hok]; exact hk) = cat[ops[k].stencilId].bytes.size := by
  induction ops generalizing pc lens with
  | nil => intro _ hk; cases hk
  | cons inst rest ih =>
      unfold checkIdsAndLens at hok
      cases hget : cat[inst.stencilId]? with
      | none => rw [hget] at hok; cases hok
      | some s =>
          rw [hget] at hok
          cases htail : checkIdsAndLens cat (pc + 1) rest with
          | error e => rw [htail] at hok; cases hok
          | ok tl =>
              rw [htail] at hok
              cases hok
              obtain ⟨hid0, hs0⟩ := array_getElem?_some_lt hget
              intro k hk
              cases k with
              | zero => exact ⟨hid0, by simp [hs0]⟩
              | succ k' =>
                  have hk' : k' < rest.length := by simp at hk; omega
                  exact ih htail k' hk'

def hasEntryStencil (cat : Array StencilDef) : Bool :=
  cat.toList.any (·.isEntry)

def checkEntryRules (cat : Array StencilDef) (ops : List StencilInst) : Bool :=
  if !hasEntryStencil cat then true
  else
    match ops with
    | [] => false
    | first :: rest =>
        let firstOk := match cat[first.stencilId]? with | some s => s.isEntry | none => false
        let restOk := rest.all fun inst =>
          match cat[inst.stencilId]? with | some s => !s.isEntry | none => false
        firstOk && restOk

def checkLastTerminator (cat : Array StencilDef) (ops : List StencilInst) : Bool :=
  match ops.getLast? with
  | none => false
  | some last =>
      match cat[last.stencilId]? with
      | some s => s.isTerminator
      | none => false

def stitchPieces (cat : Array StencilDef) (ops : List StencilInst) (starts : Array Nat) (pc : Nat)
    : List StencilInst → Except StitchError (List (List UInt8))
  | [] => .ok []
  | inst :: rest =>
      match cat[inst.stencilId]? with
      | none => .error (.unknownStencil pc inst.stencilId)
      | some s =>
          match resolveHoles cat ops starts pc s inst 0 s.holes with
          | .error e => .error e
          | .ok patches =>
              let piece := patchStencilList s patches
              match stitchPieces cat ops starts (pc + 1) rest with
              | .error e => .error e
              | .ok tail => .ok (piece :: tail)

theorem stitchPieces_length {cat ops starts pc cur pieces}
    (hok : stitchPieces cat ops starts pc cur = .ok pieces) :
    pieces.length = cur.length := by
  induction cur generalizing pc pieces with
  | nil => simp [stitchPieces] at hok; subst hok; rfl
  | cons inst rest ih =>
      unfold stitchPieces at hok
      cases hget : cat[inst.stencilId]? with
      | none => simp only [hget] at hok; cases hok
      | some s =>
          simp only [hget] at hok
          cases hr : resolveHoles cat ops starts pc s inst 0 s.holes with
          | error e => simp only [hr] at hok; cases hok
          | ok patches =>
              simp only [hr] at hok
              cases htail : stitchPieces cat ops starts (pc + 1) rest with
              | error e => simp only [htail] at hok; cases hok
              | ok tl => simp only [htail] at hok; cases hok; simp [ih htail]

theorem stitchPieces_spec {cat ops starts pc cur pieces}
    (hok : stitchPieces cat ops starts pc cur = .ok pieces) :
    ∀ (k : Nat) (hk : k < cur.length),
      ∃ (hid : cur[k].stencilId < cat.size) (patches : List (PatchHole × List UInt8)),
        resolveHoles cat ops starts (pc + k) cat[cur[k].stencilId] cur[k] 0 cat[cur[k].stencilId].holes = .ok patches ∧
        pieces[k]'(by rw [stitchPieces_length hok]; exact hk) = patchStencilList cat[cur[k].stencilId] patches := by
  induction cur generalizing pc pieces with
  | nil => intro _ hk; cases hk
  | cons inst rest ih =>
      unfold stitchPieces at hok
      cases hget : cat[inst.stencilId]? with
      | none => simp only [hget] at hok; cases hok
      | some s =>
          simp only [hget] at hok
          cases hr : resolveHoles cat ops starts pc s inst 0 s.holes with
          | error e => simp only [hr] at hok; cases hok
          | ok patches =>
              simp only [hr] at hok
              cases htail : stitchPieces cat ops starts (pc + 1) rest with
              | error e => simp only [htail] at hok; cases hok
              | ok tl =>
                  simp only [htail] at hok
                  cases hok
                  obtain ⟨hid0, hs0⟩ := array_getElem?_some_lt hget
                  intro k hk
                  cases k with
                  | zero =>
                      exact ⟨hid0, patches, by simpa [hs0] using hr, by simp [hs0]⟩
                  | succ k' =>
                      have hk' : k' < rest.length := by simp at hk; omega
                      obtain ⟨hid', p', hr', hp'⟩ := ih htail k' hk'
                      exact ⟨hid', p', by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hr', hp'⟩

/-- Checked code stitcher (without padding the full `slotCap` byte array). -/
def checkAndStitchCode (cat : Array StencilDef) (ops : List StencilInst)
    (slotCap : Nat := SLOT_CAP_DEFAULT) (maxStackSlots : Nat := MAX_STACK_SLOTS)
    : Except StitchError (ByteArray × List Nat × Nat) :=
  if !catalogValid cat then .error .invalidCatalog
  else if ops.isEmpty then .error .emptyProgram
  else
    match checkIdsAndLens cat 0 ops with
    | .error e => .error e
    | .ok lens =>
        if !checkEntryRules cat ops then .error .badEntry
        else if !checkLastTerminator cat ops then .error .missingTerminator
        else
          let totalBytes := sumLengths lens
          if totalBytes > slotCap then .error (.slotOverflow totalBytes slotCap)
          else
            let starts := computeStarts lens
            match stitchPieces cat ops starts.toArray 0 ops with
            | .error e => .error e
            | .ok pieces =>
                match checkStackCFG cat ops maxStackSlots with
                | some badPc => .error (.stackViolation badPc)
                | none =>
                    let code := ByteArray.mk pieces.flatten.toArray
                    .ok (code, starts, totalBytes)

/-- Main checked Copy-and-Patch stitcher producing both code and the full
    `INT3`-padded slot image of length `slotCap`. -/
def checkAndStitch (cat : Array StencilDef) (ops : List StencilInst)
    (slotCap : Nat := SLOT_CAP_DEFAULT) (maxStackSlots : Nat := MAX_STACK_SLOTS)
    : Except StitchError StitchedOutput :=
  match checkAndStitchCode cat ops slotCap maxStackSlots with
  | .error e => .error e
  | .ok (code, starts, totalBytes) =>
      .ok { code, slotImage := fillSlot code slotCap, starts, totalBytes }

/-! ### Core extraction helper & main safety theorems -/

private theorem checkAndStitch_parts {cat ops slotCap maxStackSlots out}
    (hok : checkAndStitch cat ops slotCap maxStackSlots = .ok out) :
    ∃ (lens : List Nat) (pieces : List (List UInt8)),
      catalogValid cat = true ∧
      ops.isEmpty = false ∧
      checkIdsAndLens cat 0 ops = .ok lens ∧
      checkEntryRules cat ops = true ∧
      checkLastTerminator cat ops = true ∧
      sumLengths lens ≤ slotCap ∧
      checkStackCFG cat ops maxStackSlots = none ∧
      stitchPieces cat ops (computeStarts lens).toArray 0 ops = .ok pieces ∧
      pieces.map List.length = lens ∧
      out = { code := ByteArray.mk pieces.flatten.toArray,
              slotImage := fillSlot (ByteArray.mk pieces.flatten.toArray) slotCap,
              starts := computeStarts lens,
              totalBytes := sumLengths lens } := by
  unfold checkAndStitch at hok
  cases hcode : checkAndStitchCode cat ops slotCap maxStackSlots with
  | error e => simp only [hcode] at hok; cases hok
  | ok res =>
      simp only [hcode] at hok
      rcases res with ⟨code, starts, totalBytes⟩
      cases hok
      unfold checkAndStitchCode at hcode
      split at hcode
      · cases hcode
      · rename_i hcatF
        have hcat : catalogValid cat = true := by simpa using hcatF
        split at hcode
        · cases hcode
        · rename_i hempF
          have hemp : ops.isEmpty = false := by simpa using hempF
          cases hlens : checkIdsAndLens cat 0 ops with
          | error e => simp only [hlens] at hcode; cases hcode
          | ok lens =>
              simp only [hlens] at hcode
              split at hcode
              · cases hcode
              · rename_i hentryF
                have hentry : checkEntryRules cat ops = true := by simpa using hentryF
                split at hcode
                · cases hcode
                · rename_i htermF
                  have hterm : checkLastTerminator cat ops = true := by simpa using htermF
                  split at hcode
                  · cases hcode
                  · rename_i hcapF
                    have hcap : sumLengths lens ≤ slotCap := by omega
                    cases hst : stitchPieces cat ops (computeStarts lens).toArray 0 ops with
                    | error e => simp only [hst] at hcode; cases hcode
                    | ok pieces =>
                        simp only [hst] at hcode
                        cases hstack : checkStackCFG cat ops maxStackSlots with
                        | some badPc => simp only [hstack] at hcode; cases hcode
                        | none =>
                            simp only [hstack] at hcode
                            cases hcode
                            have hllen := checkIdsAndLens_length hlens
                            have hlspec := checkIdsAndLens_spec hlens
                            have hplen := stitchPieces_length hst
                            have hpspec := stitchPieces_spec hst
                            have hmapLen : pieces.map List.length = lens := by
                              apply List.ext_getElem
                              · simp [hplen, hllen]
                              · intro k hk1 hk2
                                simp only [List.getElem_map]
                                have hk : k < ops.length := by simp [hplen] at hk1; exact hk1
                                obtain ⟨hid1, hlen1⟩ := hlspec k hk
                                obtain ⟨hid2, patches, _, hpiece⟩ := hpspec k hk
                                rw [hpiece, patchStencilList_length, hlen1]
                            exact ⟨lens, pieces, hcat, hemp, rfl, hentry, hterm, hcap, rfl, hst, hmapLen, rfl⟩

/-- Output code length equals exact sum of stitched stencil lengths and fits in `slotCap`. -/
theorem stitch_length_exact {cat ops slotCap maxStackSlots out}
    (hok : checkAndStitch cat ops slotCap maxStackSlots = .ok out) :
    out.code.size = out.totalBytes ∧
    out.totalBytes ≤ slotCap ∧
    out.slotImage.size = slotCap ∧
    out.starts.length = ops.length := by
  obtain ⟨lens, pieces, _, _, hlens, _, _, hcap, _, _, hmapLen, rfl⟩ := checkAndStitch_parts hok
  have hllen := checkIdsAndLens_length hlens
  refine ⟨?_, hcap, fillSlot_size _ _, ?_⟩
  · simp only [ByteArray.size, List.size_toArray, flatten_length, hmapLen]
  · rw [computeStarts_length, hllen]

/-- Every byte past `out.totalBytes` in the published slot image remains `0xCC` (`INT3`). -/
theorem stitch_trailing_int3 {cat ops slotCap maxStackSlots out}
    (hok : checkAndStitch cat ops slotCap maxStackSlots = .ok out)
    {i : Nat} (hge : out.totalBytes ≤ i) (hcap : i < slotCap) :
    out.slotImage.data[i]'(by rw [ByteArray.size_data, (stitch_length_exact hok).2.2.1]; exact hcap) =
      INT3_BYTE := by
  obtain ⟨lens, pieces, _, _, _, _, _, _, _, _, hmapLen, rfl⟩ := checkAndStitch_parts hok
  simp only at hge
  have hsz : (ByteArray.mk pieces.flatten.toArray).size = sumLengths lens := by
    simp only [ByteArray.size, List.size_toArray, flatten_length, hmapLen]
  exact fillSlot_get_trailing _ _ (by omega) hcap

/-- Byte-level lookup into `out.slotImage` for instruction `k`, offset `j`. -/
private theorem stitched_slot_byte {cat ops slotCap maxStackSlots out}
    (hok : checkAndStitch cat ops slotCap maxStackSlots = .ok out)
    {k : Nat} (hk : k < ops.length) :
    ∃ (hid : ops[k].stencilId < cat.size)
      (patches : List (PatchHole × List UInt8)),
      resolveHoles cat ops out.starts.toArray k cat[ops[k].stencilId] ops[k] 0 cat[ops[k].stencilId].holes = .ok patches ∧
      ∀ (j : Nat) (hj : j < cat[ops[k].stencilId].bytes.size),
        let pos := out.starts[k]'(by rw [(stitch_length_exact hok).2.2.2]; exact hk) + j
        ∃ (hpos : pos < out.slotImage.size),
          out.slotImage.data[pos]'(by rw [ByteArray.size_data]; exact hpos) =
            patchByteAt (cat[ops[k].stencilId].bytes.data[j]'hj) j patches := by
  obtain ⟨lens, pieces, _, _, hlens, _, _, hcap, _, hst, hmapLen, rfl⟩ := checkAndStitch_parts hok
  have hllen := checkIdsAndLens_length hlens
  have hplen := stitchPieces_length hst
  have hpspec := stitchPieces_spec hst
  obtain ⟨hid, patches, hres, hpiece⟩ := hpspec k hk
  refine ⟨hid, patches, by simpa using hres, fun j hj => ?_⟩
  have hkP : k < pieces.length := by omega
  have hjP : j < pieces[k].length := by rw [hpiece, patchStencilList_length]; exact hj
  obtain ⟨hltF, heqF⟩ := flatten_getElem_at pieces hkP hjP
  have hcodeSz : (ByteArray.mk pieces.flatten.toArray).size = pieces.flatten.length := by
    simp only [ByteArray.size, List.size_toArray]
  have hflatLen : pieces.flatten.length = sumLengths lens := by
    rw [flatten_length, hmapLen]
  have hstartEq : (computeStarts (pieces.map List.length))[k]'(by
      rw [computeStarts_length, List.length_map]; exact hkP) =
      (computeStarts lens)[k]'(by rw [computeStarts_length, hllen]; exact hk) := by
    simp [hmapLen]
  have hposCode : (computeStarts lens)[k]'(by rw [computeStarts_length, hllen]; exact hk) + j <
      (ByteArray.mk pieces.flatten.toArray).size := by
    rw [hcodeSz, ← hstartEq]; exact hltF
  have hposCap : (computeStarts lens)[k]'(by rw [computeStarts_length, hllen]; exact hk) + j < slotCap := by
    rw [hcodeSz, hflatLen] at hposCode; omega
  have hposSlot : (computeStarts lens)[k]'(by rw [computeStarts_length, hllen]; exact hk) + j <
      (fillSlot (ByteArray.mk pieces.flatten.toArray) slotCap).size := by
    rw [fillSlot_size]; exact hposCap
  refine ⟨hposSlot, ?_⟩
  have hfc := fillSlot_get_code (ByteArray.mk pieces.flatten.toArray) slotCap hposCode hposCap
  have hcalc : (ByteArray.mk pieces.flatten.toArray).data[(computeStarts lens)[k]'(by rw [computeStarts_length, hllen]; exact hk) + j]'hposCode =
      patchByteAt (cat[ops[k].stencilId].bytes.data[j]'hj) j patches := by
    simp only [List.getElem_toArray]
    calc
      pieces.flatten[(computeStarts lens)[k]'(by rw [computeStarts_length, hllen]; exact hk) + j]'(by
          rw [← hcodeSz]; exact hposCode)
        = pieces.flatten[(computeStarts (pieces.map List.length))[k]'(by
            rw [computeStarts_length, List.length_map]; exact hkP) + j]'hltF := by
              congr 1; exact congrArg (· + j) hstartEq.symm
      _ = pieces[k][j]'hjP := heqF
      _ = patchByteAt (cat[ops[k].stencilId].bytes.data[j]'hj) j patches := by
            simp only [hpiece]
            exact patchStencilList_get cat[ops[k].stencilId] patches hj
  exact hfc.trans hcalc

/-- **Immutability theorem:** Every non-hole byte of every stitched stencil in
    the published slot image is bit-identical to the certified template byte.
    The stitcher cannot forge opcodes, strip bounds checks, or inject syscalls. -/
theorem stitch_preserves_immutable_bytes {cat ops slotCap maxStackSlots out}
    (hok : checkAndStitch cat ops slotCap maxStackSlots = .ok out)
    {k : Nat} (hk : k < ops.length) :
    ∃ (hid : ops[k].stencilId < cat.size),
      ∀ (j : Nat) (hj : j < cat[ops[k].stencilId].bytes.size),
        inAnyHole cat[ops[k].stencilId].holes j = false →
        let pos := out.starts[k]'(by rw [(stitch_length_exact hok).2.2.2]; exact hk) + j
        ∃ (hpos : pos < out.slotImage.size),
          out.slotImage.data[pos]'(by rw [ByteArray.size_data]; exact hpos) =
            cat[ops[k].stencilId].bytes.data[j]'hj := by
  obtain ⟨hid, patches, hres, hbyte⟩ := stitched_slot_byte hok hk
  refine ⟨hid, fun j hj hout => ?_⟩
  obtain ⟨hpos, heq⟩ := hbyte j hj
  refine ⟨hpos, ?_⟩
  rw [heq]
  have hmap := resolveHoles_map_fst hres
  exact patchByteAt_outside _ _ patches (by rw [hmap]; exact hout)

/-- Helper to read a 4-byte signed little-endian integer from a `ByteArray`. -/
def readI32At (ba : ByteArray) (off : Nat) : Int :=
  decodeI32Bytes (ba.data.getD off 0) (ba.data.getD (off + 1) 0)
                 (ba.data.getD (off + 2) 0) (ba.data.getD (off + 3) 0)

/-- Helper to read an 8-byte signed little-endian integer from a `ByteArray`. -/
def readI64At (ba : ByteArray) (off : Nat) : Int :=
  decodeI64Bytes (ba.data.getD off 0) (ba.data.getD (off + 1) 0)
                 (ba.data.getD (off + 2) 0) (ba.data.getD (off + 3) 0)
                 (ba.data.getD (off + 4) 0) (ba.data.getD (off + 5) 0)
                 (ba.data.getD (off + 6) 0) (ba.data.getD (off + 7) 0)

private theorem stitched_hole_bytes {cat ops slotCap maxStackSlots out}
    (hok : checkAndStitch cat ops slotCap maxStackSlots = .ok out)
    {k : Nat} (hk : k < ops.length) :
    ∃ (hid : ops[k].stencilId < cat.size),
      ∀ {h : PatchHole}, h ∈ cat[ops[k].stencilId].holes →
        ∃ (idx : Nat) (bs : List UInt8),
          resolveHole cat ops out.starts.toArray k cat[ops[k].stencilId] ops[k] idx h = .ok (h, bs) ∧
          bs.length = h.width ∧
          ∀ (r : Nat), r < h.width →
            out.slotImage.data.getD (out.starts[k]'(by rw [(stitch_length_exact hok).2.2.2]; exact hk) + h.offset + r) 0 =
              bs.getD r 0 := by
  obtain ⟨_, _, hcat, _, _, _, _, _, _, _, _, _⟩ := checkAndStitch_parts hok
  obtain ⟨hid, patches, hres, hbyte⟩ := stitched_slot_byte hok hk
  obtain ⟨hbounds, hdisj⟩ := holes_disjoint_and_in_bounds hcat hid
  refine ⟨hid, fun {h} hmem => ?_⟩
  obtain ⟨idx, bs, hmemP, hresH⟩ := resolveHoles_mem hres hmem
  obtain ⟨_, hfit, hwid, _⟩ := hbounds h hmem
  have hbsLen : bs.length = h.width := by
    rw [(resolveHole_props hresH).2, hwid]
  refine ⟨idx, bs, hresH, hbsLen, fun r hr => ?_⟩
  have hj : h.offset + r < cat[ops[k].stencilId].bytes.size := by omega
  obtain ⟨hpos, heq⟩ := hbyte (h.offset + r) hj
  have hmap := resolveHoles_map_fst hres
  have hins := patchByteAt_inside (cat[ops[k].stencilId].bytes.data[h.offset + r]'hj)
    patches (by rw [hmap]; exact hdisj) hmemP hr
  have hgetD : bs.getD r (cat[ops[k].stencilId].bytes.data[h.offset + r]'hj) = bs.getD r 0 := by
    simp [List.getD, List.getElem?_eq_getElem (by omega : r < bs.length)]
  have hpos' : out.starts[k]'(by rw [(stitch_length_exact hok).2.2.2]; exact hk) + h.offset + r < out.slotImage.data.size := by
    rw [ByteArray.size_data]; omega
  simp only [Array.getD, hpos', ↓reduceDIte]
  calc
    out.slotImage.data[out.starts[k]'(by rw [(stitch_length_exact hok).2.2.2]; exact hk) + h.offset + r]'hpos'
      = out.slotImage.data[out.starts[k]'(by rw [(stitch_length_exact hok).2.2.2]; exact hk) + (h.offset + r)]'(by rw [ByteArray.size_data]; exact hpos) := by
          congr 1; omega
    _ = patchByteAt (cat[ops[k].stencilId].bytes.data[h.offset + r]'hj) (h.offset + r) patches := heq
    _ = bs.getD r (cat[ops[k].stencilId].bytes.data[h.offset + r]'hj) := hins
    _ = bs.getD r 0 := hgetD

/-- **Immediate range soundness:** Every patched `imm32` and `imm64` hole in the
    published slot image decodes back to the exact instruction operand, and lies
    within `[h.minVal, h.maxVal]`. -/
theorem stitch_imm_in_range {cat ops slotCap maxStackSlots out}
    (hok : checkAndStitch cat ops slotCap maxStackSlots = .ok out)
    {k : Nat} (hk : k < ops.length) :
    ∃ (hid : ops[k].stencilId < cat.size),
      ∀ {h : PatchHole}, h ∈ cat[ops[k].stencilId].holes →
        let off := out.starts[k]'(by rw [(stitch_length_exact hok).2.2.2]; exact hk) + h.offset
        (h.kind = .imm32 →
          readI32At out.slotImage off = ops[k].immVal ∧
          h.minVal ≤ ops[k].immVal ∧ ops[k].immVal ≤ h.maxVal) ∧
        (h.kind = .imm64 →
          readI64At out.slotImage off = ops[k].immVal ∧
          h.minVal ≤ ops[k].immVal ∧ ops[k].immVal ≤ h.maxVal) := by
  obtain ⟨_, _, hcat, _, _, _, _, _, _, _, _, _⟩ := checkAndStitch_parts hok
  obtain ⟨hid, hholes⟩ := stitched_hole_bytes hok hk
  have hsValid := catalogValid_at hcat hid
  unfold stencilValid at hsValid
  simp only [Bool.and_eq_true] at hsValid
  have hallValid := hsValid.1.1.1.2
  refine ⟨hid, fun {h} hmem => ?_⟩
  obtain ⟨idx, bs, hresH, hbsLen, hget⟩ := hholes hmem
  have hv := List.all_eq_true.mp hallValid h hmem
  unfold holeValid at hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  refine ⟨fun hk32 => ?_, fun hk64 => ?_⟩
  · unfold resolveHole at hresH
    simp only [hk32, decide_eq_true_eq] at hresH hv
    split at hresH
    · rename_i hrange
      simp only [Except.ok.injEq, Prod.mk.injEq] at hresH
      have hbs : bs = encodeI32Bytes ops[k].immVal := hresH.2.symm
      have hwid : h.width = 4 := hv.1.1.1.1
      have hlo : INT32_MIN ≤ ops[k].immVal := by omega
      have hhi : ops[k].immVal ≤ INT32_MAX := by omega
      have hb0 := hget 0 (by omega)
      have hb1 := hget 1 (by omega)
      have hb2 := hget 2 (by omega)
      have hb3 := hget 3 (by omega)
      simp only [readI32At, Nat.add_zero] at *
      rw [hb0, hb1, hb2, hb3, hbs]
      exact ⟨decodeI32_encodeI32 ops[k].immVal hlo hhi, hrange.1, hrange.2⟩
    · cases hresH
  · unfold resolveHole at hresH
    simp only [hk64, decide_eq_true_eq] at hresH hv
    split at hresH
    · rename_i hrange
      simp only [Except.ok.injEq, Prod.mk.injEq] at hresH
      have hbs : bs = encodeI64Bytes ops[k].immVal := hresH.2.symm
      have hwid : h.width = 8 := hv.1.1.1.1
      have hlo : INT64_MIN ≤ ops[k].immVal := by omega
      have hhi : ops[k].immVal ≤ INT64_MAX := by omega
      have hb0 := hget 0 (by omega)
      have hb1 := hget 1 (by omega)
      have hb2 := hget 2 (by omega)
      have hb3 := hget 3 (by omega)
      have hb4 := hget 4 (by omega)
      have hb5 := hget 5 (by omega)
      have hb6 := hget 6 (by omega)
      have hb7 := hget 7 (by omega)
      simp only [readI64At, Nat.add_zero] at *
      rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hbs]
      exact ⟨decodeI64_encodeI64 ops[k].immVal hlo hhi, hrange.1, hrange.2⟩
    · cases hresH

/-- **Linked-hole consistency theorem:** Any two `imm32` holes in the same
    stencil (e.g. bounds-check `cmp rcx, slot` and indexed access `mov r11d, slot`)
    decode to the EXACT SAME value in the published slot image. -/
theorem stitch_linked_holes_equal {cat ops slotCap maxStackSlots out}
    (hok : checkAndStitch cat ops slotCap maxStackSlots = .ok out)
    {k : Nat} (hk : k < ops.length) :
    ∃ (hid : ops[k].stencilId < cat.size),
      ∀ {h1 h2 : PatchHole},
        h1 ∈ cat[ops[k].stencilId].holes → h2 ∈ cat[ops[k].stencilId].holes →
        h1.kind = .imm32 → h2.kind = .imm32 →
        let st := out.starts[k]'(by rw [(stitch_length_exact hok).2.2.2]; exact hk)
        readI32At out.slotImage (st + h1.offset) = readI32At out.slotImage (st + h2.offset) := by
  obtain ⟨hid, hrange⟩ := stitch_imm_in_range hok hk
  refine ⟨hid, fun h1m h2m hk1 hk2 => ?_⟩
  dsimp only
  rw [(hrange h1m).1 hk1 |>.1, (hrange h2m).1 hk2 |>.1]

/-- **Branch target soundness + metered back-edge theorem:** Every patched
    `rel32Target` hole resolves back to the exact byte start `starts[targetIdx]`
    of a valid, non-entry stencil boundary `< totalBytes`, and any backward or
    self branch (`targetIdx ≤ k`) comes from a `chargesFuel` stencil. -/
theorem stitch_branch_targets_valid {cat ops slotCap maxStackSlots out}
    (hok : checkAndStitch cat ops slotCap maxStackSlots = .ok out)
    {k : Nat} (hk : k < ops.length) :
    ∃ (hid : ops[k].stencilId < cat.size),
      ∀ {h : PatchHole}, h ∈ cat[ops[k].stencilId].holes → h.kind = .rel32Target →
        ∃ (htgt : ops[k].targetIdx < ops.length)
          (htid : ops[ops[k].targetIdx].stencilId < cat.size),
          let kStart := out.starts[k]'(by rw [(stitch_length_exact hok).2.2.2]; exact hk)
          let tgtStart := out.starts[ops[k].targetIdx]'(by rw [(stitch_length_exact hok).2.2.2]; exact htgt)
          let disp := readI32At out.slotImage (kStart + h.offset)
          ((kStart + h.offset + 4 : Nat) : Int) + disp = (tgtStart : Int) ∧
          tgtStart < out.totalBytes ∧
          cat[ops[ops[k].targetIdx].stencilId].isEntry = false ∧
          (ops[k].targetIdx ≤ k → cat[ops[k].stencilId].chargesFuel = true) := by
  obtain ⟨lens, pieces, hcat, _, hlens, _, _, _, _, _, _, hout⟩ := checkAndStitch_parts hok
  have hllen := checkIdsAndLens_length hlens
  have hlspec := checkIdsAndLens_spec hlens
  obtain ⟨hid, hholes⟩ := stitched_hole_bytes hok hk
  have hsValid := catalogValid_at hcat hid
  unfold stencilValid at hsValid
  simp only [Bool.and_eq_true] at hsValid
  have hallValid := hsValid.1.1.1.2
  refine ⟨hid, fun {h} hmem hkRel => ?_⟩
  obtain ⟨idx, bs, hresH, hbsLen, hget⟩ := hholes hmem
  have hv := List.all_eq_true.mp hallValid h hmem
  unfold holeValid at hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hkRel] at hv
  unfold resolveHole at hresH
  simp only [hkRel] at hresH
  split at hresH
  · rename_i htgt
    have hopsTgt : ops[ops[k].targetIdx]? = some ops[ops[k].targetIdx] :=
      List.getElem?_eq_getElem htgt
    simp only [hopsTgt] at hresH
    obtain ⟨htid, htlen⟩ := hlspec ops[k].targetIdx htgt
    have hcatTgt : cat[ops[ops[k].targetIdx].stencilId]? = some cat[ops[ops[k].targetIdx].stencilId] :=
      Array.getElem?_eq_getElem htid
    have hstartsLen : out.starts.length = ops.length := (stitch_length_exact hok).2.2.2
    have hstartsArrLen : out.starts.toArray.size = ops.length := by
      simp only [List.size_toArray, hstartsLen]
    have hstK : out.starts.toArray[k]? = some (out.starts[k]'(by omega)) := by
      simp [Array.getElem?_eq_getElem (by omega : k < out.starts.toArray.size)]
    have hstT : out.starts.toArray[ops[k].targetIdx]? = some (out.starts[ops[k].targetIdx]'(by omega)) := by
      simp [Array.getElem?_eq_getElem (by omega : ops[k].targetIdx < out.starts.toArray.size)]
    simp only [hcatTgt, hstK, hstT] at hresH
    split at hresH
    · cases hresH
    · rename_i hnotEntry
      have hnotEntry' : cat[ops[ops[k].targetIdx].stencilId].isEntry = false := by
        simpa using hnotEntry
      split at hresH
      · cases hresH
      · rename_i hnotUnmetered
        split at hresH
        · rename_i hdispRange
          simp only [Except.ok.injEq, Prod.mk.injEq] at hresH
          let kStart := out.starts[k]'(by omega)
          let tgtStart := out.starts[ops[k].targetIdx]'(by omega)
          let dispVal : Int := (tgtStart : Int) - ((kStart + h.offset + 4 : Nat) : Int)
          have hbs : bs = encodeI32Bytes dispVal := hresH.2.symm
          have hwid : h.width = 4 := hv.1.1.1.1
          have hlo : INT32_MIN ≤ dispVal := by omega
          have hhi : dispVal ≤ INT32_MAX := by omega
          have hb0 := hget 0 (by omega)
          have hb1 := hget 1 (by omega)
          have hb2 := hget 2 (by omega)
          have hb3 := hget 3 (by omega)
          have hdec : readI32At out.slotImage (kStart + h.offset) = dispVal := by
            simp only [Nat.add_zero] at hb0
            simp only [readI32At, kStart]
            rw [hb0, hb1, hb2, hb3, hbs]
            exact decodeI32_encodeI32 dispVal hlo hhi
          have htPos : 0 < cat[ops[ops[k].targetIdx].stencilId].bytes.size := by
            have hsv := catalogValid_at hcat htid
            unfold stencilValid at hsv
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hsv
            exact hsv.1.1.1.1.1.2
          have htBound : tgtStart < out.totalBytes := by
            have hle := start_plus_len_le_total lens (by omega : ops[k].targetIdx < lens.length)
            have hstEq : tgtStart = (computeStarts lens)[ops[k].targetIdx]'(by
                rw [computeStarts_length]; omega) := by
              simp [tgtStart, hout]
            have htotEq : out.totalBytes = sumLengths lens := by simp [hout]
            rw [hstEq, htotEq]; omega
          refine ⟨htgt, htid, ?_, htBound, hnotEntry', ?_⟩
          · rw [hdec]; omega
          · intro hback
            cases hcf : cat[ops[k].stencilId].chargesFuel
            · simp [hcf, hback] at hnotUnmetered
            · rfl
        · cases hresH
  · cases hresH

/-- **Entry & terminator soundness:** Program is non-empty, ends with a
    terminator stencil, and (when the catalog defines an entry stencil) places
    entry exclusively at instruction 0. -/
theorem stitch_entry_and_terminator {cat ops slotCap maxStackSlots out}
    (hok : checkAndStitch cat ops slotCap maxStackSlots = .ok out) :
    ∃ (hpos : 0 < ops.length),
      (∃ (hlast : (ops[ops.length - 1]'(by omega)).stencilId < cat.size),
        cat[(ops[ops.length - 1]'(by omega)).stencilId].isTerminator = true) ∧
      (hasEntryStencil cat = true →
        ∃ (h0 : (ops[0]'hpos).stencilId < cat.size),
          cat[(ops[0]'hpos).stencilId].isEntry = true ∧
          ∀ (k : Nat) (hk : k < ops.length), 0 < k →
            ∃ (hkid : ops[k].stencilId < cat.size), cat[ops[k].stencilId].isEntry = false) := by
  obtain ⟨lens, _, _, hemp, hlens, hentry, hterm, _, _, _, _, _⟩ := checkAndStitch_parts hok
  have hlspec := checkIdsAndLens_spec hlens
  have hpos : 0 < ops.length := by
    cases ops with
    | nil => simp at hemp
    | cons _ _ => simp
  refine ⟨hpos, ?_, ?_⟩
  · have hlastIdx : ops.length - 1 < ops.length := by omega
    obtain ⟨hlid, _⟩ := hlspec (ops.length - 1) hlastIdx
    refine ⟨hlid, ?_⟩
    unfold checkLastTerminator at hterm
    have hgl : ops.getLast? = some (ops[ops.length - 1]'hlastIdx) := by
      rw [List.getLast?_eq_getElem?]
      exact List.getElem?_eq_getElem hlastIdx
    simp only [hgl, Array.getElem?_eq_getElem hlid] at hterm
    exact hterm
  · intro hhas
    unfold checkEntryRules at hentry
    rw [hhas] at hentry
    cases ops with
    | nil => simp at hpos
    | cons first rest =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hentry
        obtain ⟨hfirstOk, hrestOk⟩ := hentry
        obtain ⟨h0id, _⟩ := hlspec 0 (by simp)
        refine ⟨h0id, ?_, ?_⟩
        · have h0id' : first.stencilId < cat.size := by simpa using h0id
          simp only [Array.getElem?_eq_getElem h0id'] at hfirstOk
          simpa using hfirstOk
        · intro k hk hkpos
          obtain ⟨hkid, _⟩ := hlspec k hk
          refine ⟨hkid, ?_⟩
          cases k with
          | zero => omega
          | succ k' =>
              have hk' : k' < rest.length := by simp at hk; omega
              have hmem : rest[k']'hk' ∈ rest := List.getElem_mem hk'
              have hall := List.all_eq_true.mp hrestOk (rest[k']'hk') hmem
              have hkid' : rest[k'].stencilId < cat.size := by simpa using hkid
              simp only [Array.getElem?_eq_getElem hkid'] at hall
              simpa using hall

/-- **Abstract stack-safety theorem:** At every instruction `pc`, abstract stack
    depth stays within `[0, maxStackSlots]`, satisfies `maxStackNeed`, and agrees
    across every fallthrough and branch CFG edge. -/
theorem stitch_stack_safe {cat ops slotCap maxStackSlots out}
    (hok : checkAndStitch cat ops slotCap maxStackSlots = .ok out)
    {pc : Nat} (hpc : pc < ops.length) :
    checkStackAt cat ops (scanStackDepths cat ops).toArray maxStackSlots pc = true := by
  obtain ⟨_, _, _, _, _, _, _, _, hstack, _, _, _⟩ := checkAndStitch_parts hok
  exact checkStackCFG_none_at hstack hpc

/-! ### Negative soundness theorems -/

theorem stitch_rejects_invalid_catalog {cat ops slotCap maxStackSlots}
    (hbad : catalogValid cat = false) :
    checkAndStitch cat ops slotCap maxStackSlots = .error .invalidCatalog := by
  simp [checkAndStitch, checkAndStitchCode, hbad]

theorem stitch_rejects_empty {cat slotCap maxStackSlots}
    (hcat : catalogValid cat = true) :
    checkAndStitch cat [] slotCap maxStackSlots = .error .emptyProgram := by
  simp [checkAndStitch, checkAndStitchCode, hcat]

theorem stitch_rejects_bad_stencil_id {cat ops slotCap maxStackSlots}
    {k : Nat} (hk : k < ops.length) (hbad : cat.size ≤ ops[k].stencilId) :
    ∃ err, checkAndStitch cat ops slotCap maxStackSlots = .error err := by
  cases h : checkAndStitch cat ops slotCap maxStackSlots with
  | error e => exact ⟨e, rfl⟩
  | ok out =>
      obtain ⟨_, _, _, _, hlens, _, _, _, _, _, _, _⟩ := checkAndStitch_parts h
      obtain ⟨hid, _⟩ := checkIdsAndLens_spec hlens k hk
      omega

theorem stitch_rejects_overflow {cat ops slotCap maxStackSlots lens}
    (hids : checkIdsAndLens cat 0 ops = .ok lens)
    (hover : slotCap < sumLengths lens) :
    ∃ err, checkAndStitch cat ops slotCap maxStackSlots = .error err := by
  cases h : checkAndStitch cat ops slotCap maxStackSlots with
  | error e => exact ⟨e, rfl⟩
  | ok out =>
      obtain ⟨lens', _, _, _, hlens', _, _, hcap, _, _, _, _⟩ := checkAndStitch_parts h
      rw [hids] at hlens'
      cases hlens'
      omega

theorem stitch_rejects_missing_terminator {cat ops slotCap maxStackSlots}
    (hno : checkLastTerminator cat ops = false) :
    ∃ err, checkAndStitch cat ops slotCap maxStackSlots = .error err := by
  cases h : checkAndStitch cat ops slotCap maxStackSlots with
  | error e => exact ⟨e, rfl⟩
  | ok out =>
      obtain ⟨_, _, _, _, _, _, hterm, _, _, _, _, _⟩ := checkAndStitch_parts h
      rw [hno] at hterm; cases hterm

theorem stitch_rejects_bad_target {cat ops slotCap maxStackSlots}
    {k : Nat} (hk : k < ops.length) (hid : ops[k].stencilId < cat.size)
    {h : PatchHole} (hmem : h ∈ cat[ops[k].stencilId].holes) (hrel : h.kind = .rel32Target)
    (hbad : ops.length ≤ ops[k].targetIdx) :
    ∃ err, checkAndStitch cat ops slotCap maxStackSlots = .error err := by
  cases hr : checkAndStitch cat ops slotCap maxStackSlots with
  | error e => exact ⟨e, rfl⟩
  | ok out =>
      obtain ⟨_, hbr⟩ := stitch_branch_targets_valid hr hk
      obtain ⟨htgt, _, _⟩ := hbr hmem hrel
      omega

theorem stitch_rejects_unmetered_backward_branch {cat ops slotCap maxStackSlots}
    {k : Nat} (hk : k < ops.length) (hid : ops[k].stencilId < cat.size)
    {h : PatchHole} (hmem : h ∈ cat[ops[k].stencilId].holes) (hrel : h.kind = .rel32Target)
    (hnf : cat[ops[k].stencilId].chargesFuel = false)
    (hback : ops[k].targetIdx ≤ k) :
    ∃ err, checkAndStitch cat ops slotCap maxStackSlots = .error err := by
  cases hr : checkAndStitch cat ops slotCap maxStackSlots with
  | error e => exact ⟨e, rfl⟩
  | ok out =>
      obtain ⟨_, hbr⟩ := stitch_branch_targets_valid hr hk
      obtain ⟨_, _, _, _, _, hcf⟩ := hbr hmem hrel
      have htrue := hcf hback
      rw [hnf] at htrue; cases htrue

theorem stitch_rejects_oob_imm {cat ops slotCap maxStackSlots}
    {k : Nat} (hk : k < ops.length) (hid : ops[k].stencilId < cat.size)
    {h : PatchHole} (hmem : h ∈ cat[ops[k].stencilId].holes)
    (hkind : h.kind = .imm32 ∨ h.kind = .imm64)
    (hoob : ops[k].immVal < h.minVal ∨ h.maxVal < ops[k].immVal) :
    ∃ err, checkAndStitch cat ops slotCap maxStackSlots = .error err := by
  cases hr : checkAndStitch cat ops slotCap maxStackSlots with
  | error e => exact ⟨e, rfl⟩
  | ok out =>
      obtain ⟨_, hrange⟩ := stitch_imm_in_range hr hk
      rcases hkind with hk32 | hk64
      · have ⟨_, hlo, hhi⟩ := (hrange hmem).1 hk32; omega
      · have ⟨_, hlo, hhi⟩ := (hrange hmem).2 hk64; omega

theorem stitch_rejects_stack_violation {cat ops slotCap maxStackSlots}
    {pc : Nat} (hpc : pc < ops.length)
    (hbad : checkStackAt cat ops (scanStackDepths cat ops).toArray maxStackSlots pc = false) :
    ∃ err, checkAndStitch cat ops slotCap maxStackSlots = .error err := by
  cases hr : checkAndStitch cat ops slotCap maxStackSlots with
  | error e => exact ⟨e, rfl⟩
  | ok out =>
      have hok := stitch_stack_safe hr hpc
      rw [hbad] at hok; cases hok

/-! ### Lean-certified x86-64 VM stencil catalog (from `pkg/jit/stencils/vm_stencils.mlw`) -/

def STENCIL_PROLOGUE : Nat := 0
def STENCIL_LOAD_CONST : Nat := 1
def STENCIL_LOAD_LOCAL : Nat := 2
def STENCIL_STORE_LOCAL : Nat := 3
def STENCIL_ADD_I64 : Nat := 4
def STENCIL_SUB_I64 : Nat := 5
def STENCIL_MUL_I64 : Nat := 6
def STENCIL_XOR_I64 : Nat := 7
def STENCIL_ADD_IMM : Nat := 8
def STENCIL_CMP_LT_JMP : Nat := 9
def STENCIL_JMP_BACK_FUEL : Nat := 10
def STENCIL_LOAD_HEAP : Nat := 11
def STENCIL_STORE_HEAP : Nat := 12
def STENCIL_RET_ACC : Nat := 13

private def bytesOf (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def localHole (off : Nat) : PatchHole :=
  { offset := off, width := 4, kind := .imm32, minVal := 0, maxVal := (MAX_LOCALS - 1 : Int), argSlot := 0 }

private def fuelHole (off : Nat) : PatchHole :=
  { offset := off, width := 4, kind := .imm32, minVal := 1, maxVal := (MAX_FUEL_CHARGE : Int), argSlot := 0 }

private def rel32Hole (off : Nat) : PatchHole :=
  { offset := off, width := 4, kind := .rel32Target, minVal := INT32_MIN, maxVal := INT32_MAX, argSlot := 1 }

/-- Exact 14-stencil x86-64 catalog extracted from Lean-certified hermetic
    `pkg/jit/stencils/vm_stencils.mlw`. -/
def vmCatalog : Array StencilDef := #[
  -- 0: PROLOGUE (ThreeSlices -> pinned VM registers, pushes rbx once)
  { id := STENCIL_PROLOGUE
    name := "PROLOGUE"
    bytes := bytesOf [
      0x53, 0xbb, 0x40, 0x42, 0x0f, 0x00, 0x4d, 0x85,
      0xc9, 0x0f, 0x86, 0x07, 0x00, 0x00, 0x00, 0x45,
      0x31, 0xdb, 0x4b, 0x8b, 0x1c, 0xd8, 0x49, 0x89,
      0xd0, 0x48, 0x89, 0xfa, 0x31, 0xff, 0x49, 0x89,
      0xc9, 0x48, 0x89, 0xf1, 0x48, 0x89, 0xde
    ]
    holes := [{ offset := 2, width := 4, kind := .imm32, minVal := 1, maxVal := INT32_MAX, argSlot := 0 }]
    stackDelta := 0, maxStackNeed := 0
    isEntry := true, isTerminator := false, readsMemBounded := true, chargesFuel := false },

  -- 1: LOAD_CONST (movabs rdi, imm64)
  { id := STENCIL_LOAD_CONST
    name := "LOAD_CONST"
    bytes := bytesOf [
      0x48, 0xbf, 0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11
    ]
    holes := [{ offset := 2, width := 8, kind := .imm64, minVal := INT64_MIN, maxVal := INT64_MAX, argSlot := 0 }]
    stackDelta := 0, maxStackNeed := 0
    isEntry := false, isTerminator := false, readsMemBounded := true, chargesFuel := false },

  -- 2: LOAD_LOCAL (bounds-checked locals[slot] -> rdi)
  { id := STENCIL_LOAD_LOCAL
    name := "LOAD_LOCAL"
    bytes := bytesOf [
      0x31, 0xff, 0x48, 0x81, 0xf9, 0xe8, 0x03, 0x00,
      0x00, 0x0f, 0x86, 0x0a, 0x00, 0x00, 0x00, 0x41,
      0xbb, 0xe8, 0x03, 0x00, 0x00, 0x4a, 0x8b, 0x3c, 0xda
    ]
    holes := [localHole 5, localHole 17]
    stackDelta := 0, maxStackNeed := 0
    isEntry := false, isTerminator := false, readsMemBounded := true, chargesFuel := false },

  -- 3: STORE_LOCAL (bounds-checked locals[slot] := rdi)
  { id := STENCIL_STORE_LOCAL
    name := "STORE_LOCAL"
    bytes := bytesOf [
      0x48, 0x81, 0xf9, 0xe8, 0x03, 0x00, 0x00, 0x0f,
      0x86, 0x0a, 0x00, 0x00, 0x00, 0x41, 0xbb, 0xe8,
      0x03, 0x00, 0x00, 0x4a, 0x89, 0x3c, 0xda
    ]
    holes := [localHole 3, localHole 15]
    stackDelta := 0, maxStackNeed := 0
    isEntry := false, isTerminator := false, readsMemBounded := true, chargesFuel := false },

  -- 4: ADD_I64 (bounds-checked acc += locals[slot])
  { id := STENCIL_ADD_I64
    name := "ADD_I64"
    bytes := bytesOf [
      0x48, 0x81, 0xf9, 0xe8, 0x03, 0x00, 0x00, 0x0f,
      0x86, 0x0d, 0x00, 0x00, 0x00, 0x41, 0xbb, 0xe8,
      0x03, 0x00, 0x00, 0x4a, 0x8b, 0x1c, 0xda, 0x48,
      0x01, 0xdf
    ]
    holes := [localHole 3, localHole 15]
    stackDelta := 0, maxStackNeed := 0
    isEntry := false, isTerminator := false, readsMemBounded := true, chargesFuel := false },

  -- 5: SUB_I64 (bounds-checked acc -= locals[slot])
  { id := STENCIL_SUB_I64
    name := "SUB_I64"
    bytes := bytesOf [
      0x48, 0x81, 0xf9, 0xe8, 0x03, 0x00, 0x00, 0x0f,
      0x86, 0x0d, 0x00, 0x00, 0x00, 0x41, 0xbb, 0xe8,
      0x03, 0x00, 0x00, 0x4a, 0x8b, 0x1c, 0xda, 0x48,
      0x29, 0xdf
    ]
    holes := [localHole 3, localHole 15]
    stackDelta := 0, maxStackNeed := 0
    isEntry := false, isTerminator := false, readsMemBounded := true, chargesFuel := false },

  -- 6: MUL_I64 (bounds-checked acc *= locals[slot])
  { id := STENCIL_MUL_I64
    name := "MUL_I64"
    bytes := bytesOf [
      0x48, 0x81, 0xf9, 0xe8, 0x03, 0x00, 0x00, 0x0f,
      0x86, 0x0e, 0x00, 0x00, 0x00, 0x41, 0xbb, 0xe8,
      0x03, 0x00, 0x00, 0x4a, 0x8b, 0x1c, 0xda, 0x48,
      0x0f, 0xaf, 0xfb
    ]
    holes := [localHole 3, localHole 15]
    stackDelta := 0, maxStackNeed := 0
    isEntry := false, isTerminator := false, readsMemBounded := true, chargesFuel := false },

  -- 7: XOR_I64 (bounds-checked acc ^= locals[slot])
  { id := STENCIL_XOR_I64
    name := "XOR_I64"
    bytes := bytesOf [
      0x48, 0x81, 0xf9, 0xe8, 0x03, 0x00, 0x00, 0x0f,
      0x86, 0x0d, 0x00, 0x00, 0x00, 0x41, 0xbb, 0xe8,
      0x03, 0x00, 0x00, 0x4a, 0x8b, 0x1c, 0xda, 0x48,
      0x31, 0xdf
    ]
    holes := [localHole 3, localHole 15]
    stackDelta := 0, maxStackNeed := 0
    isEntry := false, isTerminator := false, readsMemBounded := true, chargesFuel := false },

  -- 8: ADD_IMM (add rdi, sign_ext(imm32))
  { id := STENCIL_ADD_IMM
    name := "ADD_IMM"
    bytes := bytesOf [0x48, 0x81, 0xc7, 0xe8, 0x03, 0x00, 0x00]
    holes := [{ offset := 3, width := 4, kind := .imm32, minVal := INT32_MIN, maxVal := INT32_MAX, argSlot := 0 }]
    stackDelta := 0, maxStackNeed := 0
    isEntry := false, isTerminator := false, readsMemBounded := true, chargesFuel := false },

  -- 9: CMP_LT_JMP (bounds-checked if acc < locals[slot] then forward goto target)
  { id := STENCIL_CMP_LT_JMP
    name := "CMP_LT_JMP"
    bytes := bytesOf [
      0x48, 0x81, 0xf9, 0xe8, 0x03, 0x00, 0x00, 0x0f,
      0x86, 0x13, 0x00, 0x00, 0x00, 0x41, 0xbb, 0xe8,
      0x03, 0x00, 0x00, 0x4a, 0x8b, 0x1c, 0xda, 0x48,
      0x39, 0xdf, 0x0f, 0x82, 0x0d, 0x00, 0x00, 0x00
    ]
    holes := [localHole 3, localHole 15, rel32Hole 28]
    stackDelta := 0, maxStackNeed := 0
    isEntry := false, isTerminator := false, readsMemBounded := true, chargesFuel := false },

  -- 10: JMP_BACK_FUEL (if fuel < charge then return acc else fuel -= charge; goto target)
  { id := STENCIL_JMP_BACK_FUEL
    name := "JMP_BACK_FUEL"
    bytes := bytesOf [
      0x48, 0x81, 0xfe, 0xe8, 0x03, 0x00, 0x00, 0x0f,
      0x82, 0x0c, 0x00, 0x00, 0x00, 0x48, 0x81, 0xee,
      0xe8, 0x03, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00,
      0x00, 0x48, 0x89, 0xf8, 0x5b, 0xc3
    ]
    holes := [fuelHole 3, fuelHole 16, rel32Hole 21]
    stackDelta := 0, maxStackNeed := 0
    isEntry := false, isTerminator := true, readsMemBounded := true, chargesFuel := true },

  -- 11: LOAD_HEAP (bounds-checked acc := if acc < heap.len then heap[acc] else 0)
  { id := STENCIL_LOAD_HEAP
    name := "LOAD_HEAP"
    bytes := bytesOf [
      0x31, 0xdb, 0x4c, 0x39, 0xcf, 0x0f, 0x83, 0x04,
      0x00, 0x00, 0x00, 0x49, 0x8b, 0x1c, 0xf8, 0x48,
      0x89, 0xdf
    ]
    holes := []
    stackDelta := 0, maxStackNeed := 0
    isEntry := false, isTerminator := false, readsMemBounded := true, chargesFuel := false },

  -- 12: STORE_HEAP (bounds-checked if locals[slot] < heap.len then heap[locals[slot]] := acc)
  { id := STENCIL_STORE_HEAP
    name := "STORE_HEAP"
    bytes := bytesOf [
      0x48, 0x81, 0xf9, 0xe8, 0x03, 0x00, 0x00, 0x0f,
      0x86, 0x17, 0x00, 0x00, 0x00, 0x41, 0xbb, 0xe8,
      0x03, 0x00, 0x00, 0x4a, 0x8b, 0x1c, 0xda, 0x4c,
      0x39, 0xcb, 0x0f, 0x83, 0x04, 0x00, 0x00, 0x00,
      0x49, 0x89, 0x3c, 0xd8
    ]
    holes := [localHole 3, localHole 15]
    stackDelta := 0, maxStackNeed := 0
    isEntry := false, isTerminator := false, readsMemBounded := true, chargesFuel := false },

  -- 13: RET_ACC (mov rax, rdi; pop rbx; ret)
  { id := STENCIL_RET_ACC
    name := "RET_ACC"
    bytes := bytesOf [0x48, 0x89, 0xf8, 0x5b, 0xc3]
    holes := []
    stackDelta := 0, maxStackNeed := 0
    isEntry := false, isTerminator := true, readsMemBounded := true, chargesFuel := false }
]

theorem vmCatalog_size : vmCatalog.size = 14 := rfl

theorem vmCatalog_valid : catalogValid vmCatalog = true := by decide

/-- Canonical golden program: sum `heap[0..locals[1]]` into `locals[2]` with loop
    index `locals[0]` and fuel check on every back-edge. Used for both Lean `#guard`
    witnesses and the Lean-to-Blood byte-for-byte golden fixture. -/
def goldenSumHeapProg : List StencilInst := [
  { stencilId := STENCIL_PROLOGUE, immVal := 1000000 },
  { stencilId := STENCIL_LOAD_LOCAL, immVal := 0 },
  { stencilId := STENCIL_CMP_LT_JMP, immVal := 1, targetIdx := 5 },
  { stencilId := STENCIL_LOAD_LOCAL, immVal := 2 },
  { stencilId := STENCIL_RET_ACC },
  { stencilId := STENCIL_LOAD_HEAP },
  { stencilId := STENCIL_ADD_I64, immVal := 2 },
  { stencilId := STENCIL_STORE_LOCAL, immVal := 2 },
  { stencilId := STENCIL_LOAD_LOCAL, immVal := 0 },
  { stencilId := STENCIL_ADD_IMM, immVal := 1 },
  { stencilId := STENCIL_STORE_LOCAL, immVal := 0 },
  { stencilId := STENCIL_JMP_BACK_FUEL, immVal := 1, targetIdx := 1 }
]

theorem goldenSumHeap_ok :
    (match checkAndStitchCode vmCatalog goldenSumHeapProg 4096 64 with
    | .ok (_, _, total) => total == 278
    | .error _ => false) = true := by
  decide

end MallowCert.Core.Stencil
