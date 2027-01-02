import Std

/-! Little-endian integer lanes. The carrier is a whole architectural register.
Results clear all bits above the active width. An index counts from the LSB. -/
namespace MallowCert.Core.Simd

inductive SimdWidth where
  | v128 | v256 | v512
  deriving DecidableEq, Repr

inductive LaneWidth where
  | b8 | w16 | d32 | q64
  deriving DecidableEq, Repr

def SimdWidth.bits : SimdWidth → Nat
  | .v128 => 128 | .v256 => 256 | .v512 => 512

def LaneWidth.bits : LaneWidth → Nat
  | .b8 => 8 | .w16 => 16 | .d32 => 32 | .q64 => 64

abbrev V := BitVec 512
abbrev Mask := BitVec 64
def count (w : SimdWidth) (l : LaneWidth) := w.bits / l.bits
def zeroExtend {n} (x : BitVec n) : V := x.zeroExtend 512
def lane (l : LaneWidth) (x : V) (i : Nat) : BitVec l.bits :=
  x.extractLsb' (i*l.bits) l.bits

def ofBits (n : Nat) (f : Nat → Bool) : BitVec n :=
  (BitVec.ofBoolListLE ((List.range n).map f)).cast (by simp)

theorem bit_ofBits {n i} (f : Nat → Bool) (h : i < n) : (ofBits n f).getLsbD i = f i := by
  simp only [ofBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp [List.getD,h]

def ofLanes (w : SimdWidth) (l : LaneWidth) (f : Nat → BitVec l.bits) : V :=
  zeroExtend (ofBits w.bits fun j => (f (j/l.bits)).getLsbD (j%l.bits))

variable (w : SimdWidth) (l : LaneWidth) (x y z : V)

theorem lane_ofLanes (f : Nat → BitVec l.bits) {i} (hi : i < count w l) :
    lane l (ofLanes w l f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h : i*l.bits+j < w.bits := by
    unfold count at hi
    cases w <;> cases l <;> simp only [LaneWidth.bits,SimdWidth.bits] at * <;> omega
  have h' : i*l.bits+j < 512 := Nat.lt_of_lt_of_le h (by cases w <;> decide)
  have hd : (i*l.bits+j)/l.bits = i := by cases l <;> simp only [LaneWidth.bits] at * <;> omega
  have hm : (i*l.bits+j)%l.bits = j := by cases l <;> simp only [LaneWidth.bits] at * <;> omega
  simp [lane,ofLanes,zeroExtend,hj,h',bit_ofBits _ h,hd,hm]

theorem ofLanes_congr {f g : Nat → BitVec l.bits}
    (eq : ∀ i, i < count w l → f i = g i) : ofLanes w l f = ofLanes w l g := by
  unfold ofLanes
  apply congrArg zeroExtend
  apply BitVec.eq_of_getLsbD_eq
  intro j h
  rw [bit_ofBits _ h,bit_ofBits _ h,eq _ (show j/l.bits < count w l by
    cases w <;> cases l <;> simp only [count,SimdWidth.bits,LaneWidth.bits] at * <;> omega)]

def zip (f : BitVec l.bits → BitVec l.bits → BitVec l.bits) (a b : V) :=
  ofLanes w l fun i => f (lane l a i) (lane l b i)

inductive Bin where
  | add | sub | and | andn | or | xor | cmpeq | cmpgtS | cmpgtU | minU | maxU | minS | maxS | mulLo | absDiff | satAddU | satSubU
  deriving DecidableEq, Repr

def Bin.scalar {n} (op : Bin) (a b : BitVec n) : BitVec n :=
  match op with
  | .add => a + b | .sub => a - b | .mulLo => a * b
  | .and => a &&& b | .andn => ~~~a &&& b | .or => a ||| b | .xor => a ^^^ b
  | .cmpeq => if a == b then .allOnes n else 0
  | .cmpgtS => if b.slt a then .allOnes n else 0
  | .cmpgtU => if b < a then .allOnes n else 0
  | .satAddU => if a + b < a then .allOnes n else a + b
  | .satSubU => if a < b then 0 else a - b
  | .absDiff => if a < b then b - a else a - b
  | .minU => if a < b then a else b | .maxU => if a < b then b else a
  | .minS => if a.slt b then a else b | .maxS => if a.slt b then b else a

def binary (op : Bin) (a b : V) := zip w l op.scalar a b

theorem lane_binary (op : Bin) {i} (hi : i < count w l) :
    lane l (binary w l op x y) i = op.scalar (lane l x i) (lane l y i) :=
  lane_ofLanes w l (fun j => op.scalar (lane l x j) (lane l y j)) hi

def splat (a : BitVec l.bits) := ofLanes w l fun _ => a
def broadcast (a : V) := splat w l (lane l a 0)

theorem lane_splat (a : BitVec l.bits) {i} (hi : i < count w l) :
    lane l (splat w l a) i = a := lane_ofLanes w l _ hi

def movemask (a : V) : Mask :=
  ofBits 64 fun i => i < count w .b8 && (lane .b8 a i).msb

def cmpEqMask (a b : V) : Mask :=
  ofBits 64 fun i => i < count w l && lane l a i == lane l b i

theorem movemask_bit {i} (hi : i < 64) :
    (movemask w x).getLsbD i = (i < count w .b8 && (lane .b8 x i).msb) :=
  bit_ofBits _ hi

theorem cmpEqMask_bit {i} (hi : i < 64) :
    (cmpEqMask w l x y).getLsbD i = (i < count w l && lane l x i == lane l y i) :=
  bit_ofBits _ hi

/-- A masked store merges into the old memory bytes. A masked load merges
into the old destination or clears disabled lanes. -/
def masked (k : Mask) (zeroing : Bool) (old incoming : V) :=
  ofLanes w l fun i => if k.getLsbD i then lane l incoming i else
    if zeroing then 0 else lane l old i

theorem lane_masked (k : Mask) (zeroing : Bool) {i} (hi : i < count w l) :
    lane l (masked w l k zeroing x y) i =
      if k.getLsbD i then lane l y i else if zeroing then 0 else lane l x i :=
  lane_ofLanes w l _ hi

def simdAdd := binary w l .add

theorem lane_simdAdd {i} (hi : i < count w l) :
    lane l (simdAdd w l x y) i = lane l x i + lane l y i :=
  lane_binary w l x y .add hi

theorem simdAdd_comm : simdAdd w l x y = simdAdd w l y x := by
  unfold simdAdd binary zip
  apply ofLanes_congr
  exact fun _ _ => BitVec.add_comm _ _

def simdSub := binary w l .sub

theorem lane_simdSub {i} (hi : i < count w l) :
    lane l (simdSub w l x y) i = lane l x i - lane l y i :=
  lane_binary w l x y .sub hi

def simdAnd := binary w l .and

theorem lane_simdAnd {i} (hi : i < count w l) :
    lane l (simdAnd w l x y) i = lane l x i &&& lane l y i :=
  lane_binary w l x y .and hi

theorem simdAnd_comm : simdAnd w l x y = simdAnd w l y x := by
  unfold simdAnd binary zip
  apply ofLanes_congr
  exact fun _ _ => BitVec.and_comm _ _

def simdOr := binary w l .or

theorem lane_simdOr {i} (hi : i < count w l) :
    lane l (simdOr w l x y) i = lane l x i ||| lane l y i :=
  lane_binary w l x y .or hi

theorem simdOr_comm : simdOr w l x y = simdOr w l y x := by
  unfold simdOr binary zip
  apply ofLanes_congr
  exact fun _ _ => BitVec.or_comm _ _

def simdXor := binary w l .xor

theorem lane_simdXor {i} (hi : i < count w l) :
    lane l (simdXor w l x y) i = lane l x i ^^^ lane l y i :=
  lane_binary w l x y .xor hi

theorem simdXor_comm : simdXor w l x y = simdXor w l y x := by
  unfold simdXor binary zip
  apply ofLanes_congr
  exact fun _ _ => BitVec.xor_comm _ _

def simdCmpEq := binary w l .cmpeq

theorem lane_simdCmpEq {i} (hi : i < count w l) :
    lane l (simdCmpEq w l x y) i = if lane l x i == lane l y i then BitVec.allOnes l.bits else 0 :=
  lane_binary w l x y .cmpeq hi

theorem simdAdd_assoc : simdAdd w l (simdAdd w l x y) z = simdAdd w l x (simdAdd w l y z) := by
  unfold simdAdd binary zip
  apply ofLanes_congr
  intro i hi
  rw [lane_ofLanes _ _ _ hi,lane_ofLanes _ _ _ hi]
  exact BitVec.add_assoc _ _ _

theorem simdXor_self : simdXor w l x x = 0 := by
  have eq : simdXor w l x x = splat w l 0 := by
    unfold simdXor binary zip splat
    apply ofLanes_congr
    intro i _
    simp [Bin.scalar]
  rw [eq]
  have h : ofBits w.bits (fun j => (0 : BitVec l.bits).getLsbD (j%l.bits)) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [bit_ofBits _ hi]
  unfold splat ofLanes
  rw [h]
  simp [zeroExtend]


theorem ofLanes_lane : ofLanes w l (lane l x) = zeroExtend (x.truncate w.bits) := by
  unfold ofLanes
  apply congrArg zeroExtend
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have pos : 0 < l.bits := by cases l <;> decide
  have eq : i / l.bits * l.bits + i % l.bits = i := by
    rw [Nat.mul_comm,Nat.div_add_mod]
  rw [bit_ofBits _ hi]
  simp [lane,Nat.mod_lt i pos,eq,hi]

theorem simdAdd_zero : simdAdd w l x 0 = zeroExtend (x.truncate w.bits) := by
  rw [← ofLanes_lane w l x]
  unfold simdAdd binary zip
  apply ofLanes_congr
  intro i _
  simp [Bin.scalar,lane]

/-- Packed shifts use the same count for every lane. Counts at least the
lane size saturate, unlike the masked counts of scalar instructions. -/
def shift (signed left : Bool) (k : Nat) (a : V) :=
  ofLanes w l fun i =>
    let t := lane l a i
    if left then t <<< k else if signed then t.sshiftRight k else t >>> k

def widenBytes (a : V) :=
  ofLanes w l fun i => (lane .b8 a i).zeroExtend l.bits

theorem lane_widenBytes {i} (hi : i < count w l) :
    lane l (widenBytes w l x) i = (lane .b8 x i).zeroExtend l.bits :=
  lane_ofLanes w l _ hi

def shuffle32 (k : Nat) (a : V) :=
  ofLanes w .d32 fun i => lane .d32 a (i/4*4 + (k >>> (2*(i%4)))%4)

/-- The CSV scan computes prefix parity with a carryless product of
selected 64-bit halves. The result fits in a single 128-bit register. -/
def carryless64 (a b : BitVec 64) : BitVec 128 :=
  (List.range 64).foldl (fun acc j =>
    if b.getLsbD j then acc ^^^ (a.zeroExtend 128 <<< j) else acc) 0

def product64 (k : Nat) (a b : V) : V :=
  zeroExtend (carryless64 (lane .q64 a (k%2)) (lane .q64 b (k/16%2)))

def chunk (a : V) (j : Nat) := zeroExtend (a.extractLsb' (128*j) 128)

theorem lane_chunk {i} (hi : i < 16) (j : Nat) :
    lane .b8 (chunk x j) i = lane .b8 x (16*j+i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change k < 8 at hk
  simp [lane,chunk,zeroExtend,LaneWidth.bits,show i*8+k < 512 by omega,
    show i*8+k < 128 by omega,show 128*j+(i*8+k) = (16*j+i)*8+k by omega]

/-- 16-byte lane-local byte LUT (`vpshufb`). If `idx_i[7] == 1` the output lane
is zeroed; otherwise it reads byte `idx_i & 0xF` from the same 128-bit lane of `tbl`. -/
def pshufb (w : SimdWidth) (tbl idx : V) : V :=
  ofLanes w .b8 fun i =>
    let b := lane .b8 idx i
    if b.msb then 0 else lane .b8 tbl ((i / 16) * 16 + b.toNat % 16)

theorem lane_pshufb (tbl idx : V) {i} (hi : i < count w .b8) :
    lane .b8 (pshufb w tbl idx) i =
      if (lane .b8 idx i).msb then 0
      else lane .b8 tbl ((i / 16) * 16 + (lane .b8 idx i).toNat % 16) :=
  lane_ofLanes w .b8 _ hi

theorem pshufb_high_bit_zero (tbl idx : V) {i} (hi : i < count w .b8)
    (hmsb : (lane .b8 idx i).msb = true) :
    lane .b8 (pshufb w tbl idx) i = 0 := by
  rw [lane_pshufb w tbl idx hi, hmsb]; rfl

theorem pshufb_lane_bounds (idx : V) {i} (hi : i < count w .b8) :
    let srcIdx := (i / 16) * 16 + (lane .b8 idx i).toNat % 16
    srcIdx < count w .b8 ∧ srcIdx / 16 = i / 16 := by
  have hm : (lane .b8 idx i).toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  cases w <;> simp only [count, SimdWidth.bits, LaneWidth.bits] at hi ⊢ <;> omega

theorem pshufb_lane_local (tbl idx : V) {j i} (hj : j < count w .b8 / 16) (hi : i < 16) :
    lane .b8 (pshufb w tbl idx) (16 * j + i) =
      lane .b8 (pshufb .v128 (chunk tbl j) (chunk idx j)) i := by
  have hlt : 16 * j + i < count w .b8 := by
    cases w <;> simp only [count, SimdWidth.bits, LaneWidth.bits] at hj ⊢ <;> omega
  have hdiv : (16 * j + i) / 16 = j := by omega
  have hdiv0 : i / 16 = 0 := by omega
  have hm : (lane .b8 idx (16 * j + i)).toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  rw [lane_pshufb w tbl idx hlt, lane_pshufb .v128 (chunk tbl j) (chunk idx j) hi,
      lane_chunk idx hi, hdiv, hdiv0, Nat.zero_mul, Nat.zero_add,
      lane_chunk tbl hm, Nat.mul_comm j 16]

/-- Full-width cross-lane byte LUT (`vpermb`, AVX-512 VBMI). -/
def permb (w : SimdWidth) (idx tbl : V) : V :=
  ofLanes w .b8 fun i => lane .b8 tbl ((lane .b8 idx i).toNat % count w .b8)

theorem lane_permb (idx tbl : V) {i} (hi : i < count w .b8) :
    lane .b8 (permb w idx tbl) i = lane .b8 tbl ((lane .b8 idx i).toNat % count w .b8) :=
  lane_ofLanes w .b8 _ hi

theorem permb_cross_lane (idx tbl : V) {i} (hi : i < count w .b8)
    (hb : (lane .b8 idx i).toNat < count w .b8) :
    lane .b8 (permb w idx tbl) i = lane .b8 tbl (lane .b8 idx i).toNat := by
  rw [lane_permb w idx tbl hi, Nat.mod_eq_of_lt hb]

theorem permb_id (tbl : V) :
    permb w (ofLanes w .b8 fun i => BitVec.ofNat LaneWidth.b8.bits i) tbl = zeroExtend (tbl.truncate w.bits) := by
  rw [← ofLanes_lane w .b8 tbl]
  unfold permb
  apply ofLanes_congr
  intro i hi
  rw [lane_ofLanes w .b8 _ hi]
  have h256 : i < 256 := by cases w <;> simp only [count, SimdWidth.bits, LaneWidth.bits] at hi <;> omega
  have hnat : (BitVec.ofNat LaneWidth.b8.bits i).toNat = i := by
    change (BitVec.ofNat 8 i).toNat = i
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h256]
  rw [hnat, Nat.mod_eq_of_lt hi]

theorem permb_comp (idx2 idx1 tbl : V) :
    permb w idx2 (permb w idx1 tbl) = permb w (permb w idx2 idx1) tbl := by
  unfold permb
  apply ofLanes_congr
  intro i hi
  have hpos : 0 < count w .b8 := by cases w <;> decide
  have hm : (lane .b8 idx2 i).toNat % count w .b8 < count w .b8 := Nat.mod_lt _ hpos
  rw [lane_ofLanes w .b8 _ hm, lane_ofLanes w .b8 _ hi]

/-- 2-register full-width byte LUT (`vpermi2b`, AVX-512 VBMI):
bit `log2(N)` selects `src1` vs `src2` and the low `log2(N)` bits index the byte. -/
def permi2b (w : SimdWidth) (src1 idx src2 : V) : V :=
  ofLanes w .b8 fun i =>
    let n := count w .b8
    let k := (lane .b8 idx i).toNat % (2 * n)
    if k < n then lane .b8 src1 k else lane .b8 src2 (k - n)

/-- ARM64 NEON 2-register 128-bit byte table lookup (`tbl2`). -/
def neonTbl2 (src1 src2 idx : V) : V :=
  ofLanes .v128 .b8 fun i =>
    let k := (lane .b8 idx i).toNat
    if k < 16 then lane .b8 src1 k
    else if k < 32 then lane .b8 src2 (k - 16)
    else 0

theorem lane_permi2b (src1 idx src2 : V) {i} (hi : i < count w .b8) :
    lane .b8 (permi2b w src1 idx src2) i =
      let k := (lane .b8 idx i).toNat % (2 * count w .b8)
      if k < count w .b8 then lane .b8 src1 k else lane .b8 src2 (k - count w .b8) :=
  lane_ofLanes w .b8 _ hi

theorem permi2b_eq_neonTbl2 (src1 idx src2 : V)
    (hin : ∀ i, i < 16 → (lane .b8 idx i).toNat < 32) :
    permi2b .v128 src1 idx src2 = neonTbl2 src1 src2 idx := by
  unfold permi2b neonTbl2
  apply ofLanes_congr
  intro i hi
  have hlt : (lane .b8 idx i).toNat < 32 := hin i hi
  change (if (lane .b8 idx i).toNat % 32 < 16 then lane .b8 src1 ((lane .b8 idx i).toNat % 32)
          else lane .b8 src2 ((lane .b8 idx i).toNat % 32 - 16)) =
         (if (lane .b8 idx i).toNat < 16 then lane .b8 src1 (lane .b8 idx i).toNat
          else if (lane .b8 idx i).toNat < 32 then lane .b8 src2 ((lane .b8 idx i).toNat - 16)
          else 0)
  rw [Nat.mod_eq_of_lt hlt]
  simp [hlt]

/-- Active lane positions `< n` in ascending order for opmask `mask`. -/
def activePositions (mask : Mask) (n : Nat) : List Nat :=
  (List.range n).filter mask.getLsbD

/-- Number of active bits in `mask` at positions `< n`. -/
def popcountLo (mask : Mask) (n : Nat) : Nat :=
  (activePositions mask n).length

theorem activePositions_succ (mask : Mask) (n : Nat) :
    activePositions mask (n + 1) =
      activePositions mask n ++ (if mask.getLsbD n then [n] else []) := by
  simp only [activePositions, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]

theorem popcountLo_le (mask : Mask) (n : Nat) : popcountLo mask n ≤ n := by
  unfold popcountLo activePositions
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem activePositions_mem {mask : Mask} {n j : Nat} :
    j ∈ activePositions mask n ↔ j < n ∧ mask.getLsbD j = true := by
  simp [activePositions]

theorem activePositions_pairwise (mask : Mask) (n : Nat) :
    (activePositions mask n).Pairwise (· < ·) := by
  induction n with
  | zero => simp [activePositions]
  | succ n ih =>
    rw [activePositions_succ]
    cases mask.getLsbD n
    · simpa using ih
    · simp only [↓reduceIte, List.pairwise_append, List.pairwise_singleton, List.mem_singleton,
        forall_eq]
      exact ⟨ih, trivial, fun a ha => (activePositions_mem.mp ha).1⟩

theorem activePositions_strictMono (mask : Mask) (n : Nat) {i₁ i₂ : Nat}
    (hlt : i₁ < i₂) (hi₂ : i₂ < (activePositions mask n).length) :
    (activePositions mask n)[i₁]'(Nat.lt_trans hlt hi₂) < (activePositions mask n)[i₂]'hi₂ :=
  List.pairwise_iff_getElem.mp (activePositions_pairwise mask n) i₁ i₂ (Nat.lt_trans hlt hi₂) hi₂ hlt

theorem popcountLo_at_active (mask : Mask) (n : Nat) {i : Nat}
    (hi : i < (activePositions mask n).length) :
    popcountLo mask ((activePositions mask n)[i]'hi) = i := by
  induction n with
  | zero => simp [activePositions] at hi
  | succ n ih =>
    have hsucc := activePositions_succ mask n
    cases hm : mask.getLsbD n
    · have hlen : i < (activePositions mask n).length := by
        rw [hsucc, hm] at hi; simpa using hi
      have heq : (activePositions mask (n + 1))[i]'hi = (activePositions mask n)[i]'hlen := by
        simp [hsucc, hm]
      rw [heq]
      exact ih hlen
    · by_cases hlt : i < (activePositions mask n).length
      · have heq : (activePositions mask (n + 1))[i]'hi = (activePositions mask n)[i]'hlt := by
          simp [hsucc, hm, List.getElem_append_left hlt]
        rw [heq]
        exact ih hlt
      · have heq_len : (activePositions mask (n + 1)).length = (activePositions mask n).length + 1 := by
          simp [hsucc, hm]
        have hi_eq : i = (activePositions mask n).length := by omega
        have heq : (activePositions mask (n + 1))[i]'hi = n := by
          simp [hsucc, hm, hi_eq]
        rw [heq, hi_eq]
        rfl

theorem activePositions_allOnes (n : Nat) (hn : n ≤ 64) :
    activePositions (BitVec.allOnes 64) n = List.range n := by
  unfold activePositions
  apply List.filter_eq_self.mpr
  intro j hj
  have hlt : j < 64 := Nat.lt_of_lt_of_le (List.mem_range.mp hj) hn
  simp only [BitVec.getLsbD_allOnes, hlt, decide_true]

/-- `AVX-512 VBMI2` `vpcompressb`: packs bytes of `src` where `mask` bit `j = 1`
contiguously into low lanes `0 .. popcount(mask)-1` and zeros or merges the rest. -/
def compressb (w : SimdWidth) (mask : Mask) (zeroing : Bool) (dst src : V) : V :=
  ofLanes w .b8 fun i =>
    match (activePositions mask (count w .b8))[i]? with
    | some j => lane .b8 src j
    | none => if zeroing then 0 else lane .b8 dst i

theorem lane_compressb_active (mask : Mask) (zeroing : Bool) (dst src : V) {i}
    (hi : i < popcountLo mask (count w .b8)) :
    lane .b8 (compressb w mask zeroing dst src) i =
      lane .b8 src ((activePositions mask (count w .b8))[i]'hi) := by
  have hlt : i < count w .b8 := Nat.lt_of_lt_of_le hi (popcountLo_le mask _)
  unfold compressb
  rw [lane_ofLanes w .b8 _ hlt, List.getElem?_eq_getElem hi]

theorem lane_compressb_tail (mask : Mask) (zeroing : Bool) (dst src : V) {i}
    (hi : i < count w .b8) (hge : popcountLo mask (count w .b8) ≤ i) :
    lane .b8 (compressb w mask zeroing dst src) i = if zeroing then 0 else lane .b8 dst i := by
  unfold compressb
  rw [lane_ofLanes w .b8 _ hi, List.getElem?_eq_none hge]

theorem compressb_order_preserving (mask : Mask) (zeroing : Bool) (dst src : V) {i₁ i₂}
    (hlt : i₁ < i₂) (hi₂ : i₂ < popcountLo mask (count w .b8)) :
    ∃ j₁ j₂, j₁ < j₂ ∧ j₂ < count w .b8 ∧ mask.getLsbD j₁ = true ∧ mask.getLsbD j₂ = true ∧
      lane .b8 (compressb w mask zeroing dst src) i₁ = lane .b8 src j₁ ∧
      lane .b8 (compressb w mask zeroing dst src) i₂ = lane .b8 src j₂ := by
  have hi₁ : i₁ < popcountLo mask (count w .b8) := Nat.lt_trans hlt hi₂
  refine ⟨(activePositions mask (count w .b8))[i₁]'hi₁,
          (activePositions mask (count w .b8))[i₂]'hi₂,
          activePositions_strictMono mask _ hlt hi₂,
          (activePositions_mem.mp (List.getElem_mem hi₂)).1,
          (activePositions_mem.mp (List.getElem_mem hi₁)).2,
          (activePositions_mem.mp (List.getElem_mem hi₂)).2,
          lane_compressb_active w mask zeroing dst src hi₁,
          lane_compressb_active w mask zeroing dst src hi₂⟩

theorem compressb_allOnes (zeroing : Bool) (dst src : V) :
    compressb w (BitVec.allOnes 64) zeroing dst src = zeroExtend (src.truncate w.bits) := by
  have hle : count w .b8 ≤ 64 := by cases w <;> decide
  rw [← ofLanes_lane w .b8 src]
  unfold compressb
  apply ofLanes_congr
  intro i hi
  rw [activePositions_allOnes _ hle, List.getElem?_range hi]

/-- `AVX-512 VBMI2` `vpexpandb`: scatters contiguous low lanes of `src` to active
lanes of `mask`, zeroing or merging inactive lanes. -/
def expandb (w : SimdWidth) (mask : Mask) (zeroing : Bool) (dst src : V) : V :=
  ofLanes w .b8 fun i =>
    if mask.getLsbD i then lane .b8 src (popcountLo mask i)
    else if zeroing then 0 else lane .b8 dst i

theorem lane_expandb (mask : Mask) (zeroing : Bool) (dst src : V) {i} (hi : i < count w .b8) :
    lane .b8 (expandb w mask zeroing dst src) i =
      if mask.getLsbD i then lane .b8 src (popcountLo mask i)
      else if zeroing then 0 else lane .b8 dst i :=
  lane_ofLanes w .b8 _ hi

theorem expandb_allOnes (zeroing : Bool) (dst src : V) :
    expandb w (BitVec.allOnes 64) zeroing dst src = zeroExtend (src.truncate w.bits) := by
  have hle : count w .b8 ≤ 64 := by cases w <;> decide
  rw [← ofLanes_lane w .b8 src]
  unfold expandb
  apply ofLanes_congr
  intro i hi
  have hi64 : i < 64 := Nat.lt_of_lt_of_le hi hle
  have hpc : popcountLo (BitVec.allOnes 64) i = i := by
    unfold popcountLo
    rw [activePositions_allOnes i (Nat.le_of_lt hi64), List.length_range]
  simp only [BitVec.getLsbD_allOnes, hi64, decide_true, ↓reduceIte, hpc]

theorem compressb_expandb_roundtrip (mask : Mask) (src : V) :
    compressb w mask true 0 (expandb w mask true 0 src) =
      ofLanes w .b8 fun i => if i < popcountLo mask (count w .b8) then lane .b8 src i else 0 := by
  unfold compressb
  apply ofLanes_congr
  intro i hi
  by_cases hact : i < (activePositions mask (count w .b8)).length
  · have hact' : i < popcountLo mask (count w .b8) := hact
    rw [List.getElem?_eq_getElem hact, ite_eq_left hact']
    dsimp only
    have hmem := activePositions_mem.mp (List.getElem_mem hact)
    rw [lane_expandb w mask true 0 src hmem.1, hmem.2, ite_eq_left rfl,
        popcountLo_at_active mask (count w .b8) hact]
  · have hact' : ¬(i < popcountLo mask (count w .b8)) := hact
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hact), ite_eq_right hact']
    rfl

theorem lane_compressb_expandb_roundtrip (mask : Mask) (src : V) {i}
    (hi : i < popcountLo mask (count w .b8)) :
    lane .b8 (compressb w mask true 0 (expandb w mask true 0 src)) i = lane .b8 src i := by
  have hlt : i < count w .b8 := Nat.lt_of_lt_of_le hi (popcountLo_le mask _)
  rw [compressb_expandb_roundtrip w mask src, lane_ofLanes w .b8 _ hlt, ite_eq_left hi]

/-- `vpmovb2m`: extracts the sign bit of each byte lane into opmask `k`, zeroing upper bits. -/
def movb2m (w : SimdWidth) (src : V) : Mask :=
  ofBits 64 fun i => i < count w .b8 && (lane .b8 src i).msb

theorem movb2m_bit (src : V) {i} (hi : i < 64) :
    (movb2m w src).getLsbD i = (i < count w .b8 && (lane .b8 src i).msb) :=
  bit_ofBits _ hi

theorem movb2m_eq_movemask (src : V) : movb2m w src = movemask w src := rfl

/-- `vpcmpeqb` / `vpcmpgtb` directly into opmask `k`, zeroing upper bits above `count w .b8`. -/
def cmpbMask (w : SimdWidth) (signedGt : Bool) (lhs rhs : V) : Mask :=
  ofBits 64 fun i => i < count w .b8 &&
    if signedGt then (lane .b8 rhs i).slt (lane .b8 lhs i)
    else lane .b8 lhs i == lane .b8 rhs i

theorem cmpbMask_bit (signedGt : Bool) (lhs rhs : V) {i} (hi : i < 64) :
    (cmpbMask w signedGt lhs rhs).getLsbD i =
      (i < count w .b8 &&
        if signedGt then (lane .b8 rhs i).slt (lane .b8 lhs i)
        else lane .b8 lhs i == lane .b8 rhs i) :=
  bit_ofBits _ hi

theorem cmpbMask_eq_cmpEqMask (lhs rhs : V) :
    cmpbMask w false lhs rhs = cmpEqMask w .b8 lhs rhs := rfl

theorem cmpbMask_eq_movb2m_binary (signedGt : Bool) (lhs rhs : V) :
    cmpbMask w signedGt lhs rhs =
      movb2m w (binary w .b8 (if signedGt then .cmpgtS else .cmpeq) lhs rhs) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [cmpbMask_bit w signedGt lhs rhs hi, movb2m_bit w _ hi]
  by_cases hlt : i < count w .b8
  · simp only [hlt, decide_true, Bool.true_and, lane_binary w .b8 lhs rhs _ hlt]
    cases signedGt <;> simp only [Bool.false_eq_true, ↓reduceIte, Bin.scalar]
    · by_cases heq : (lane .b8 lhs i == lane .b8 rhs i) = true
      · simp [heq]; rfl
      · simp [heq]
    · by_cases hgt : (lane .b8 rhs i).slt (lane .b8 lhs i) = true
      · simp [hgt]; rfl
      · simp [hgt]
  · simp [hlt]

/-- 16-byte lane-local byte slide (`vpalignr dst, hi, lo, imm`). -/
def palignr (w : SimdWidth) (hi lo : V) (imm : Nat) : V :=
  ofLanes w .b8 fun i =>
    let blk := i / 16
    let pos := i % 16 + imm
    if pos < 16 then lane .b8 lo (blk * 16 + pos)
    else if pos < 32 then lane .b8 hi (blk * 16 + (pos - 16))
    else 0

/-- ARM64 NEON 128-bit byte slide (`ext dst, lo, hi, #imm`). -/
def neonExt (hi lo : V) (imm : Nat) : V :=
  ofLanes .v128 .b8 fun i =>
    let pos := i + imm
    if pos < 16 then lane .b8 lo pos
    else if pos < 32 then lane .b8 hi (pos - 16)
    else 0

theorem lane_palignr (hi lo : V) (imm : Nat) {i} (hlt : i < count w .b8) :
    lane .b8 (palignr w hi lo imm) i =
      let blk := i / 16
      let pos := i % 16 + imm
      if pos < 16 then lane .b8 lo (blk * 16 + pos)
      else if pos < 32 then lane .b8 hi (blk * 16 + (pos - 16))
      else 0 :=
  lane_ofLanes w .b8 _ hlt

theorem palignr_v128_eq_neonExt (hi lo : V) (imm : Nat) (_himm : imm < 16) :
    palignr .v128 hi lo imm = neonExt hi lo imm := by
  unfold palignr neonExt
  apply ofLanes_congr
  intro i hlt
  change i < 16 at hlt
  have hd : i / 16 = 0 := by omega
  have hm : i % 16 = i := Nat.mod_eq_of_lt hlt
  simp [hd, hm]

/-- Every byte of a ZMM result agrees with its XMM chunk and with the
corresponding scalar calculation. Includes noncommutative operations. -/
theorem byte_chunks (op : Bin) {j i} (hj : j < 4) (hi : i < 16) :
    let a := lane .b8 (binary .v512 .b8 op x y) (16*j+i)
    a = lane .b8 (binary .v128 .b8 op (chunk x j) (chunk y j)) i ∧
    a = op.scalar (lane .b8 x (16*j+i)) (lane .b8 y (16*j+i)) := by
  have h : 16*j+i < count .v512 .b8 := by change 16*j+i < 64; omega
  simp only [lane_binary _ _ _ _ _ h,lane_binary .v128 .b8 _ _ _ hi,
    lane_chunk _ hi,true_and]


/-- Source operations are indexed by instruction PC, not byte offset. The
walker also checks the corresponding checkpoints on the actual CFG paths.
Reject additional packed instructions and duplicate claims. -/
def checkRows {I A : Type} [DecidableEq A] (view : I → Option A) (required : I → Bool)
    (code : Array I) (lo hi : Nat) (rows : List (Nat × A)) : Bool :=
  let pcs := Std.HashSet.ofList (rows.map Prod.fst)
  pcs.size == rows.length &&
  (rows.all fun (pc,a) => lo ≤ pc && pc < hi && decide ((code[pc]?.bind view) = some a)) &&
  (List.range (hi-lo)).all fun i =>
    pcs.contains (lo+i) || !(code[lo+i]?.any required)

theorem checkRows_at {I A : Type} [DecidableEq A] {view : I → Option A} {required code lo hi rows}
    (ok : checkRows view required code lo hi rows = true) {pc a} (h : (pc,a) ∈ rows) :
    ∃ ins, code[pc]? = some ins ∧ view ins = some a := by
  have m := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 _ h
  exact Option.bind_eq_some_iff.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp m).2)
end MallowCert.Core.Simd
