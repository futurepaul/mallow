import Impl

/-! Each public specification states only the desired result. The implementation
    can change its lookup strategy, carry propagation or rounding algorithm. -/
namespace BumperCars
open Impl MallowCert MallowCert.Spec MallowCert.Tv

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- HTML ASCII whitespace, quotes, ampersand, slash and tag delimiters. -/
def isHtmlSpaceOrDelim (c : UInt8) : Bool :=
  c == 0x20 || c == 0x09 || c == 0x0a || c == 0x0c || c == 0x0d ||
  c == 0x22 || c == 0x26 || c == 0x27 || c == 0x2f || c == 0x3c || c == 0x3d || c == 0x3e

-- Exhaust all byte indices in the kernel, including the 244 negative cases.
theorem html_correct (c : UInt8) :
    html_classify_spec (byte c) = if isHtmlSpaceOrDelim c then 1 else 0 := by
  have table : ∀ i : Fin 256,
      html_classify_spec (byte (UInt8.ofFin i)) = if isHtmlSpaceOrDelim (UInt8.ofFin i) then 1 else 0 := by
    decide +kernel
  exact table c.toFin

-- The only requirements at entry are a byte argument and the normal
-- read-only image of the object. In particular the index is always in range.
theorem html_supplied (e : Env) (c : UInt8) (arg : e 0 = byte c) (ro : Loaded tables e) :
    Supplied html_classify_graph e (html_classify_inputs (byte c)) := by
  refine ⟨trivial,fun _ => ⟨⟨⟨arg,trivial⟩,?_⟩,by simp [html_classify_graph]⟩⟩
  let t := (tables.lookup 0).getD ByteArray.empty
  let off := wordOp .mul .w64 .unsigned (Lang.evalCast ⟨byte c⟩ .u64 .u8).toBitVec 1
  apply ro 0 t (by rfl) .w8 off
  have fits : ∀ i : Fin 256, (wordOp .mul .w64 .unsigned
      (Lang.evalCast ⟨byte (UInt8.ofFin i)⟩ .u64 .u8).toBitVec 1).toNat + 1 ≤ 256 := by
    decide +kernel
  exact fits c.toFin

theorem html_machine (ok : html_classify_proc.accepted) (c : UInt8) :
    Matches html_classify_proc (html_classify_inputs (byte c))
      (some (if isHtmlSpaceOrDelim c then 1 else 0, [])) := by
  rw [← html_correct]
  exact html_classify_matches_machine ok _

structure U256 where
  a : Word64
  b : Word64
  c : Word64
  d : Word64

def U256.input (x : U256) := StructState.words [x.a,x.b,x.c,x.d]

def U256.nat (x : U256) : Nat :=
  x.a.toNat + 2^64 * x.b.toNat + 2^128 * x.c.toNat + 2^192 * x.d.toNat

/-- No choice of carry algorithm occurs in this specification. -/
def addSpec (a b : U256) : Nat × Nat :=
  ((a.nat + b.nat) % 2^256, (a.nat + b.nat) / 2^256)

def output (r : Nat × Nat) : Output :=
  (BitVec.ofNat 64 r.2, [(2,24,.w64,BitVec.ofNat 64 (r.1 / 2^192)),
    (2,16,.w64,BitVec.ofNat 64 (r.1 / 2^128)), (2,8,.w64,BitVec.ofNat 64 (r.1 / 2^64)),
    (2,0,.w64,BitVec.ofNat 64 r.1)])

private def limb (x y k : Word64) : Word64 × Word64 :=
  let t := x + y
  (t + k, (if t < x then 1 else 0) ||| (if t + k < t then 1 else 0))

private theorem limb_ok (x y k : Word64) (bound : k.toNat ≤ 1) :
    (limb x y k).2.toNat ≤ 1 ∧
    (limb x y k).1.toNat + 2^64 * (limb x y k).2.toNat = x.toNat + y.toNat + k.toNat := by
  constructor
  · have bit : (limb x y k).2 = 0 ∨ (limb x y k).2 = 1 := by
      unfold limb
      bv_decide
    rcases bit with h | h <;> rw [h] <;> decide
  unfold limb
  dsimp only
  split <;> split <;> simp [BitVec.lt_def, BitVec.toNat_add] at * <;> omega

private def ripple (x y : U256) : Output :=
  let l := limb x.a y.a 0
  let m := limb x.b y.b l.2
  let n := limb x.c y.c m.2
  let h := limb x.d y.d n.2
  (h.2, [(2,24,.w64,h.1),(2,16,.w64,n.1),(2,8,.w64,m.1),(2,0,.w64,l.1)])

private theorem add_graph (x y : U256) (z : StructState) :
    add256_spec x.input y.input z = ripple x y := by
  simp only [add256_spec, add256_graph, TvSpec.eval, TvIrProc.value, add64_op, or64_op, lt64_op,
    List.map_cons, List.map_nil, Option.getD_some, readBits_w64, ripple, limb,
    show (1 : Word64) ≠ 0 by decide, show ∀ x : Word64, x + 0 = x from BitVec.add_zero,
    BitVec.lt_irrefl, ↓reduceIte, show ∀ x : Word64, x ||| 0 = x from fun _ => BitVec.or_zero]
  rfl

private theorem ripple_ok (x y : U256) : ripple x y = output (addSpec x y) := by
  have h0 := limb_ok x.a y.a 0 (by decide)
  have h1 := limb_ok x.b y.b _ h0.1
  have h2 := limb_ok x.c y.c _ h1.1
  have h3 := limb_ok x.d y.d _ h2.1
  rw [show (0 : Word64).toNat = 0 from rfl] at h0
  simp only [ripple, output, addSpec, U256.nat, Prod.mk.injEq, List.cons.injEq, and_true, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals apply BitVec.eq_of_toNat_eq
  all_goals simp only [BitVec.toNat_ofNat] <;> omega

theorem add256_correct (x y : U256) (z : StructState) :
    add256_spec x.input y.input z = output (addSpec x y) :=
  (add_graph x y z).trans (ripple_ok x y)

-- The output can initially contain any bytes. Its address and the addresses
-- of the two input buffers never enter the arithmetic specification.
theorem add256_supplied (e : Env) (x y : U256) (z : StructState)
    (a : ∀ i : Fin 4, e.field 0 (8 * i.val) .w64 = x.input (8 * i.val) .w64)
    (b : ∀ i : Fin 4, e.field 1 (8 * i.val) .w64 = y.input (8 * i.val) .w64) :
    Supplied add256_graph e (add256_inputs x.input y.input z) := by
  simp only [Supplied, add256_graph, Provides, List.mem_cons, List.not_mem_nil,
    forall_eq_or_imp, or_false, forall_eq, true_and]
  intro _
  repeat' first
    | constructor
    | exact a 0 | exact a 1 | exact a 2 | exact a 3
    | exact b 0 | exact b 1 | exact b 2 | exact b 3

theorem add256_machine (ok : add256_proc.accepted) (x y : U256) (z : StructState) :
    Matches add256_proc (add256_inputs x.input y.input z) (some (output (addSpec x y))) := by
  rw [← add256_correct x y z]
  exact add256_matches_machine ok _ _ _

/-- Exact rounded source-over for one premultiplied channel, saturated even
    when supplied a triple outside the premultiplied domain. -/
def srcOver (src dst sa : UInt8) : Nat :=
  min 255 (src.toNat + (dst.toNat * (255 - sa.toNat) + 127) / 255)

private def fastBlend (src dst sa : Word64) :=
  let t := dst * (255 - sa) + 128
  let v := src + ((t + (t >>> 8)) >>> 8)
  if 255 < v then 255 else v

private theorem blend_graph_eq (src dst sa : UInt8) :
    blend_spec (byte src) (byte dst) (byte sa) = fastBlend (byte src) (byte dst) (byte sa) := by
  have shr8 (v : Word64) : wordOp .shr .w64 .unsigned v 8 = v >>> 8 := shr64_op v 8
  let e := blend_inputs (byte src) (byte dst) (byte sa)
  have x : e (0 : Fin 256) = byte src := rfl
  have y : e (1 : Fin 256) = byte dst := rfl
  have z : e (2 : Fin 256) = byte sa := rfl
  change blend_graph.body.value e = _
  simp only [blend_graph, TvIrProc.value, x,y,z, byte_ok, add64_op, sub64_op, mul64_op,
    shr8, gt64_op, fastBlend]
  split <;> simp_all

-- Write p + 127 = 255*q + r. The inner shift produces either q or
-- q-1, with exactly the correction needed before the outer shift.
private theorem round255 (p : Nat) (hp : p ≤ 65025) :
    (p + 128 + (p + 128) / 256) / 256 = (p + 127) / 255 := by
  let q := (p + 127) / 255
  by_cases h : p + 128 ≥ 256 * q
  · have e : (p + 128) / 256 = q := by unfold q at *; omega
    rw [e]; unfold q at *; omega
  · have e : (p + 128) / 256 + 1 = q := by unfold q at *; omega
    unfold q at *; omega

private theorem rounded (p : Nat) (hp : p ≤ 65025) (s : Nat) (hs : s ≤ 255) :
    (s + (((p % 2^64 + 128) % 2^64 + (p % 2^64 + 128) % 2^64 / 2^8) % 2^64 / 2^8)) % 2^64 =
    s + (p + 127) / 255 := by
  rw [Nat.mod_eq_of_lt (show p < 2^64 by omega), Nat.mod_eq_of_lt (show p + 128 < 2^64 by omega),
    Nat.mod_eq_of_lt (show p + 128 + (p + 128) / 2^8 < 2^64 by omega)]
  rw [show (2:Nat)^8 = 256 by decide, round255 p hp, Nat.mod_eq_of_lt (by omega)]

theorem blend_correct (src dst sa : UInt8) :
    (blend_spec (byte src) (byte dst) (byte sa)).toNat = srcOver src dst sa := by
  rw [blend_graph_eq]
  have bound (x : UInt8) : x.toNat ≤ 255 := by have := x.toNat_lt; omega
  have widen (x : UInt8) : (byte x).toNat = x.toNat := by simp [byte]
  have hsa : byte sa ≤ 255 := by rw [BitVec.le_def, widen]; exact bound sa
  have product : dst.toNat * (255 - sa.toNat) ≤ 255 * 255 :=
    Nat.mul_le_mul (bound _) (Nat.sub_le ..)
  have srcBound := bound src
  unfold fastBlend srcOver
  dsimp only
  split <;> simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_sub_of_le hsa, widen,
    show (255 : Word64).toNat = 255 from rfl, show (128 : Word64).toNat = 128 from rfl,
    rounded _ product _ srcBound] at * <;> omega

theorem blend_supplied (e : Env) (src dst sa : UInt8)
    (s : e 0 = byte src) (d : e 1 = byte dst) (a : e 2 = byte sa) :
    Supplied blend_graph e (blend_inputs (byte src) (byte dst) (byte sa)) := by
  simp only [Supplied, blend_graph, Provides, List.not_mem_nil, false_implies,
    forall_const, and_true, true_and]
  intro _
  split <;> repeat' first | constructor | exact s | exact d | exact a

theorem blend_machine (ok : blend_proc.accepted) (src dst sa : UInt8) :
    Matches blend_proc (blend_inputs (byte src) (byte dst) (byte sa))
      (some (BitVec.ofNat 64 (srcOver src dst sa), [])) := by
  rw [← blend_correct, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact blend_matches_machine ok _ _ _

/-- The high and low halves together are the exact natural-number product,
    including at the maximal unsigned inputs. -/
theorem product_correct (a b : Word64) :
    (wordOp .mulhi .w64 .unsigned a b).toNat * 2^64 +
      (wordOp .mul .w64 .unsigned a b).toNat = a.toNat * b.toNat := by
  rw [mulhi64_op, mul64_op, mulhi_product]

def adlerStep (s : Nat × Nat) (b : UInt8) : Nat × Nat :=
  let a := (s.1 + b.toNat) % 65521
  (a, (s.2 + a) % 65521)

/-- The loop loads bytes by index. The specification only sees their list. -/
def adlerLoop (bytes : ByteArray) : Nat → Nat × Nat
  | 0 => (1, 0)
  | i+1 => adlerStep (adlerLoop bytes i) (bytes[i]?.getD 0)

theorem adler_correct (bytes : ByteArray) :
    adlerLoop bytes bytes.size = bytes.toList.foldl adlerStep (1,0) := by
  apply byteSlice_fold bytes adlerStep _ (adlerLoop bytes) rfl
  intro i hi
  rw [adlerLoop, getElem?_pos bytes i hi, Option.getD_some]

end BumperCars
