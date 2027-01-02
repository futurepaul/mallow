import Impl

/-! Each public specification states only the desired result. The implementation
    can change its lookup strategy, carry propagation or rounding algorithm. -/
namespace BumperCars
open Impl MallowCert MallowCert.Spec MallowCert.X86.Cfg MallowCert.Core.CfgTv

set_option maxRecDepth 4096

/-- HTML ASCII whitespace, quotes, ampersand, slash and tag delimiters. -/
def isHtmlSpaceOrDelim (c : UInt8) : Bool :=
  c == 0x20 || c == 0x09 || c == 0x0a || c == 0x0c || c == 0x0d ||
  c == 0x22 || c == 0x26 || c == 0x27 || c == 0x2f || c == 0x3c || c == 0x3d || c == 0x3e

def htmlEntry (c : UInt8) : Word64 :=
  byte (((tables.lookup 0).getD .empty)[c.toNat]?.getD 0)

-- Exhaust the actual authenticated table, including all 244 negative cases.
theorem html_correct (c : UInt8) :
    htmlEntry c = if isHtmlSpaceOrDelim c then 1 else 0 := by
  have table : ∀ i : Fin 256,
      htmlEntry (UInt8.ofFin i) = if isHtmlSpaceOrDelim (UInt8.ofFin i) then 1 else 0 := by
    decide +kernel
  exact table c.toFin

/-- The loader chooses the relocated base and supplies the authenticated byte. -/
theorem html_machine (ok : html_classify_proc.accepted) (c : UInt8) (base : Word64) :
    Matches html_classify_proc [byte c]
      (.effect (.reloc "0" false) [] base
        (.effect (.load 1 false 1 0) [base,byte c] (htmlEntry c)
          (.ret (some (if isHtmlSpaceOrDelim c then 1 else 0))))) := by
  rw [← html_correct]
  have h := html_classify_matches_machine ok 1 [byte c] (fun _ i => if i = 0 then base else htmlEntry c)
  change Matches _ _ (.effect (.reloc "0" false) [] base
    (.effect (.load 1 false 1 0) [base,readBits .w8 (byte c)] (htmlEntry c)
      (.ret (some (htmlEntry c))))) at h
  rwa [byte_ok] at h

structure U256 where
  a : Word64
  b : Word64
  c : Word64
  d : Word64

def U256.nat (x : U256) : Nat :=
  x.a.toNat + 2^64 * x.b.toNat + 2^128 * x.c.toNat + 2^192 * x.d.toNat

/-- No choice of carry algorithm occurs in this specification. -/
def addSpec (a b : U256) : Nat × Nat :=
  ((a.nat + b.nat) % 2^256, (a.nat + b.nat) / 2^256)

abbrev Output := Word64 × Word64 × Word64 × Word64 × Word64

def output (r : Nat × Nat) : Output :=
  (BitVec.ofNat 64 r.2, BitVec.ofNat 64 (r.1 / 2^192),
    BitVec.ofNat 64 (r.1 / 2^128), BitVec.ofNat 64 (r.1 / 2^64), BitVec.ofNat 64 r.1)

private def limb (x y k : Word64) : Word64 × Word64 :=
  let t := x + y
  (t + k, (if t < x then 1 else 0) ||| (if t + k < t then 1 else 0))

private theorem limb_ok (x y k : Word64) (bound : k.toNat ≤ 1) :
    (limb x y k).2.toNat ≤ 1 ∧
    (limb x y k).1.toNat + 2^64 * (limb x y k).2.toNat = x.toNat + y.toNat + k.toNat := by
  constructor
  · have bit : (limb x y k).2 = 0 ∨ (limb x y k).2 = 1 := by
      unfold limb
      dsimp only
      split <;> split <;> decide
    rcases bit with h | h <;> rw [h] <;> decide
  unfold limb
  dsimp only
  split <;> split <;> simp [BitVec.lt_def, BitVec.toNat_add] at * <;> omega

private def ripple (x y : U256) : Output :=
  let l := limb x.a y.a 0
  let m := limb x.b y.b l.2
  let n := limb x.c y.c m.2
  let h := limb x.d y.d n.2
  (h.2,h.1,n.1,m.1,l.1)

private theorem ripple_ok (x y : U256) : ripple x y = output (addSpec x y) := by
  have h0 := limb_ok x.a y.a 0 (by decide)
  have h1 := limb_ok x.b y.b _ h0.1
  have h2 := limb_ok x.c y.c _ h1.1
  have h3 := limb_ok x.d y.d _ h2.1
  rw [show (0 : Word64).toNat = 0 from rfl] at h0
  simp only [ripple, output, addSpec, U256.nat, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals apply BitVec.eq_of_toNat_eq
  all_goals simp only [BitVec.toNat_ofNat] <;> omega

/-- A store has no result in the IR. Quantify over every possible machine
    response at that position, independently of all input words. -/
def addReplies (x y : U256) (r : Nat → Word64) : Replies := fun _ i =>
  [x.a,y.a,r 0,x.b,y.b,r 1,x.c,y.c,r 2,x.d,y.d,r 3][i]?.getD 0

def addTrace (a b dst : Word64) (x y : U256) (r : Nat → Word64) (out : Output) : Trace :=
  let round (off : Nat) (u v z reply : Word64) (rest : Trace) :=
    Trace.effect (.load 8 false 1 off) [a,0] u
      (.effect (.load 8 false 1 off) [b,0] v (.effect (.store 8 1 off) [dst,0,z] reply rest))
  let (carry,w3,w2,w1,w0) := out
  round 0 x.a y.a w0 (r 0) <| round 8 x.b y.b w1 (r 1) <|
    round 16 x.c y.c w2 (r 2) <| round 24 x.d y.d w3 (r 3) (.ret (some carry))

-- Keep canonicalization opaque. mk_eval proves the value independently
-- of which operand the checker puts first.
private def plus (x y : E) := bin (.alu .add .w64) x y
private def carryBit (x y : E) := selectCC .w32 .ltU .w64 x y one zero

private theorem carryBit_eq (v r : Values) (x y : E) :
    (carryBit x y).eval eval v r = if x.eval eval v r < y.eval eval v r then 1 else 0 := by
  change (mk (.choose .w32) (bin (.cmp .ltU .w64) x y) one zero).eval eval v r = _
  simp only [bin, mk_eval, lt64_op]
  split <;> simp [one, zero, Term.eval, eval, writeBits]

private def step (x y k : E) : E × E :=
  let t := plus x y
  let z := plus t k
  (z, bin (.alu .or .w64) (carryBit t x) (carryBit z t))

private def addWords (x y : U256) (r v : Values) : Output :=
  let l := plus (.reply 0) (.reply 1)
  let m := step (.reply 3) (.reply 4) (carryBit l (.reply 0))
  let n := step (.reply 6) (.reply 7) m.2
  let h := step (.reply 9) (.reply 10) n.2
  let get := Term.eval eval v (addReplies x y r 0)
  (get h.2,get h.1,get n.1,get m.1,get l)

theorem add256_correct (x y : U256) (r v : Values) : addWords x y r v = output (addSpec x y) := by
  rw [← ripple_ok]
  simp only [addWords, step, plus, bin, mk_eval, carryBit_eq, Term.eval, add64_op, or64_op]
  simp [ripple, limb, addReplies]

theorem add256_machine (ok : add256_proc.accepted) (a b dst : Word64)
    (x y : U256) (r : Nat → Word64) :
    Matches add256_proc [a,b,dst] (addTrace a b dst x y r (output (addSpec x y))) := by
  rw [← add256_correct x y r (arguments add256_graph [a,b,dst])]
  exact add256_matches_machine ok 1 [a,b,dst] (addReplies x y r)

/-- Exact rounded source-over for one premultiplied channel, saturated even
    when supplied a triple outside the premultiplied domain. -/
def srcOver (src dst sa : UInt8) : Nat :=
  min 255 (src.toNat + (dst.toNat * (255 - sa.toNat) + 127) / 255)

private def fastBlend (src dst sa : Word64) :=
  let t := dst * (255 - sa) + 128
  let v := src + ((t + (t >>> 8)) >>> 8)
  if 255 < v then 255 else v

private def blendTerm : E :=
  let zx (i : Nat) := un (.zx .w8) (.input i)
  let shr (x : E) := bin (.alu .shr .w64) x (.lit 8)
  let t := plus (bin (.mul .w64) (zx 2) (bin (.alu .sub .w64) (.lit 255) (zx 4))) (.lit 128)
  plus (zx 0) (shr (plus t (shr t)))

private theorem blend_graph_eq (src dst sa : UInt8) (r : Replies) :
    blend_spec 2 [byte src, byte dst, byte sa] r =
      .ret (some (fastBlend (byte src) (byte dst) (byte sa))) := by
  let v := arguments blend_graph [byte src, byte dst, byte sa]
  let c := bin (.cmp .gtU .w64) blendTerm (.lit 255)
  change (if c.eval eval v (r 0) != 0 then Trace.ret (some 255)
    else Trace.ret (some (blendTerm.eval eval v (r 0)))) = _
  have zx (x : UInt8) (y z : Word64) : eval (.zx .w8) (byte x) y z = byte x := byte_ok x
  have shr8 (x z : Word64) : eval (.alu .shr .w64) x 8 z = x >>> 8 := shr64_op x 8 z
  have x : v 0 = byte src := rfl
  have y : v 2 = byte dst := rfl
  have z : v 4 = byte sa := rfl
  simp only [c, blendTerm, plus, bin, un, mk_eval, Term.eval, x,y,z,zx,
    add64_op, mul64_op, sub64_op, shr8, gt64_op, fastBlend]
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
    (fastBlend (byte src) (byte dst) (byte sa)).toNat = srcOver src dst sa := by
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

theorem blend_trace (src dst sa : UInt8) (r : Replies) :
    blend_spec 2 [byte src,byte dst,byte sa] r =
      .ret (some (BitVec.ofNat 64 (srcOver src dst sa))) := by
  rw [← blend_correct, BitVec.ofNat_toNat, BitVec.setWidth_eq, blend_graph_eq]

theorem blend_machine (ok : blend_proc.accepted) (src dst sa : UInt8) :
    Matches blend_proc [byte src,byte dst,byte sa]
      (.ret (some (BitVec.ofNat 64 (srcOver src dst sa)))) := by
  rw [← blend_correct, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← blend_graph_eq src dst sa (fun _ _ => 0)]
  exact blend_matches_machine ok _ _ _

/-- The two halves recover the entire unsigned product. -/
theorem product_correct (x y : Word64) :
    (eval .high x y 0).toNat * 2^64 + (eval (.mul .w64) x y 0).toNat = x.toNat * y.toNat := by
  have h : x.toNat * y.toNat < 2^64 * 2^64 :=
    Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
  rw [mul64_op, eval, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide)).mpr h), BitVec.toNat_mul, Nat.mul_comm]
  exact Nat.div_add_mod _ _

#print axioms html_machine
#print axioms add256_machine
#print axioms blend_machine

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

-- Quoted data and the public name are independently bound to the artifact.
#guard !({Impl.html_classify_proc with tables := []} : MallowCert.Spec.Proc).accepted
#guard !({Impl.add256_proc with graph := {Impl.add256_graph with ir := Impl.blend_graph.ir}} : MallowCert.Spec.Proc).accepted
#guard !({Impl.blend_proc with name := "missing"} : MallowCert.Spec.Proc).accepted

open Lean in
run_cmd do
  let env ← getEnv
  let modules := [`MallowCert.Spec, `Impl, env.header.mainModule]
  let mut seen : NameSet := {}
  let mut count := 0
  for (name, ci) in env.constants do
    let mod := if let some i := env.getModuleIdxFor? name then
        env.header.moduleNames[i.toNat]! else env.header.mainModule
    unless modules.contains mod do continue
    if ci matches .axiomInfo _ then throwError "Unexpected axiom {name}"
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete declaration {name}"
    if ci.isTheorem then
      seen := seen.insert mod
      count := count + 1
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
  for mod in modules do
    unless seen.contains mod do throwError "{mod} missing from specification audit"
  logInfo m!"Audited {count} specification and demo theorems, 0 forbidden axioms, 0 sorry"
