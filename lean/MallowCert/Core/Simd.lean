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
