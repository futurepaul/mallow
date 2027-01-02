import RefWasm
import OracleX86
import OracleArm64
import OracleMachO

/-! The Rust module supplies the answers. The only hand-written expressions
below are intermediate reductions of the Wasm and native instruction streams. -/
namespace WasmOracle
open MallowCert MallowCert.Spec MallowCert.Wasm.Import RefWasm
set_option maxRecDepth 4096

-- Quote once to keep symbolic execution small. The kernel checks the equality
-- with the decoder applied to the actual embedded bytes, by reflexivity.
deriving instance Lean.ToExpr for MallowCert.Wasm.Import.Ty
deriving instance Lean.ToExpr for MallowCert.Wasm.Import.Val
deriving instance Lean.ToExpr for Sig
deriving instance Lean.ToExpr for Global
deriving instance Lean.ToExpr for Access
deriving instance Lean.ToExpr for Instr
deriving instance Lean.ToExpr for Func
deriving instance Lean.ToExpr for ByteArray
deriving instance Lean.ToExpr for MallowCert.Wasm.Import.Mem
deriving instance Lean.ToExpr for MallowCert.Wasm.Import.Module

def rust : Wasm.Import.Module := by
  run_tac
    let .ok m := decodeModule wasmBytes | throwError "invalid Rust module"
    Lean.Elab.Tactic.closeMainGoal `rust (Lean.toExpr m)

open Lean Elab Tactic Meta in
theorem decoded : decodeModule wasmBytes = .ok rust := by
  run_tac
    let target ← getMainTarget
    let refl ← mkEqRefl target.appArg!
    let lemmaName ← mkAuxLemma [] target refl
    closeMainGoal `decoded (mkConst lemmaName)

def arg (c : UInt8) : Word32 := c.toBitVec.zeroExtend 32
def args (s d a : UInt8) := [byte s, byte d, byte a]
def wasmArgs (s d a : UInt8) := [Val.i32 (arg s), .i32 (arg d), .i32 (arg a)]

def returned : Outcome → Option Val
  | .ok v _ => v
  | _ => none

def entry (c : UInt8) : UInt8 :=
  ((Impl.tables.lookup 0).getD .empty)[c.toNat]?.getD 0

theorem html_table (c : UInt8) :
    returned (html_classify_ref_wasm 64 [.i32 (arg c)]) = some (.i32 (arg (entry c))) := by
  unfold html_classify_ref_wasm
  rw [invoke_eq decoded]
  have table : ∀ i : Fin 256, let x := UInt8.ofFin i
      returned (evalExport rust "html_classify_ref" 64 [.i32 (arg x)]) =
        some (.i32 (arg (entry x))) := by decide +kernel
  exact table c.toFin

def htmlReplies (c : UInt8) (base : Word64) : Replies :=
  fun _ i => if i = 0 then base else byte (entry c)

def htmlResult (c b : UInt8) (base : Word64) : Trace :=
  .effect (.reloc "0" false) [] base
    (.effect (.load 1 false 1 0) [base,byte c] (byte (entry c)) (.ret (some (byte b))))

/-- An arbitrary relocation base, with the load answered by the embedded table. -/
theorem html_traces (c : UInt8) (base : Word64) :
    ∃ b : UInt8, returned (html_classify_ref_wasm 64 [.i32 (arg c)]) = some (.i32 (arg b)) ∧
      Impl.html_classify_spec 1 [byte c] (htmlReplies c base) = htmlResult c b base := by
  refine ⟨entry c, html_table c, ?_⟩
  change Trace.effect (.reloc "0" false) [] base
    (.effect (.load 1 false 1 0) [base,readBits .w8 (byte c)] (byte (entry c))
      (.ret (some (byte (entry c))))) = _
  rw [byte_ok]
  rfl

theorem html_matches_rust_wasm (ok : Impl.html_classify_proc.accepted) (c : UInt8) (base : Word64) :
    ∃ b : UInt8, returned (html_classify_ref_wasm 64 [.i32 (arg c)]) = some (.i32 (arg b)) ∧
      Matches Impl.html_classify_proc [byte c] (htmlResult c b base) := by
  obtain ⟨b, hw, hx⟩ := html_traces c base
  exact ⟨b, hw, hx ▸ Impl.html_classify_matches_machine ok 1 [byte c] (htmlReplies c base)⟩

-- rustc narrows the product, masks to 16 bits and divides by 255.
private def rustSum (s d a : UInt8) : Word64 :=
  let p := ((arg a ^^^ 255) * arg d + 127) &&& 65535
  (p / 255).zeroExtend 64 + (arg s).zeroExtend 64

private theorem rust_trace (s d a : UInt8) :
    blend_ref_wasm 64 (wasmArgs s d a) =
      .ok (some (.i64 (if rustSum s d a < 255 then rustSum s d a else 255))) rust.memory := by
  unfold blend_ref_wasm
  rw [invoke_eq decoded]
  let v := rustSum s d a
  change Outcome.ok (some (.i64 (if (if v.ult 255 then (1 : Word32) else 0) == 0
    then 255 else v))) rust.memory = _
  simp [v, BitVec.ult_eq_decide, BitVec.lt_def, ite_not, -Nat.not_lt]

private def nativeSum (s d a : Word64) :=
  let t := d * (255 - a) + 128
  s + ((t + (t >>> 8)) >>> 8)

private def nativeWord (s d a : UInt8) :=
  let v := nativeSum (byte s) (byte d) (byte a)
  if 255 < v then 255 else v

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

private theorem sum_eq (s d a : UInt8) :
    nativeSum (byte s) (byte d) (byte a) = rustSum s d a := by
  have bound (x : UInt8) : x.toNat ≤ 255 := by have := x.toNat_lt; omega
  have widen (x : UInt8) : (byte x).toNat = x.toNat := by simp [byte]
  have narrow (x : UInt8) : (arg x).toNat = x.toNat := by simp [arg]
  have inv : (arg a ^^^ 255).toNat = 255 - a.toNat := by
    have h : ∀ i : Fin 256, let x := UInt8.ofFin i
        (arg x ^^^ 255).toNat = 255 - x.toNat := by decide +kernel
    exact h a.toFin
  have hsa : byte a ≤ 255 := by rw [BitVec.le_def, widen]; exact bound a
  have product : d.toNat * (255 - a.toNat) ≤ 255 * 255 :=
    Nat.mul_le_mul (bound _) (Nat.sub_le ..)
  apply BitVec.eq_of_toNat_eq
  simp only [nativeSum, rustSum, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_sub_of_le hsa, widen, BitVec.toNat_setWidth,
    BitVec.toNat_udiv, BitVec.toNat_and, narrow, inv,
    show (255 : Word64).toNat = 255 from rfl, show (128 : Word64).toNat = 128 from rfl,
    show (255 : Word32).toNat = 255 from rfl, show (127 : Word32).toNat = 127 from rfl,
    show (65535 : Word32).toNat = 2^16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm (255 - a.toNat) d.toNat,
    rounded _ product _ (bound s)]
  have := bound s
  omega

private theorem wasm_eq (s d a : UInt8) :
    blend_ref_wasm 64 (wasmArgs s d a) = .ok (some (.i64 (nativeWord s d a))) rust.memory := by
  rw [rust_trace]
  unfold nativeWord
  rw [sum_eq]
  generalize rustSum s d a = v
  dsimp only
  congr 3
  split <;> split <;> apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.lt_def] at * <;> omega

namespace X64
open Impl X86.Cfg Core.CfgTv
private def plus (x y : E) := bin (.alu .add .w64) x y
private def blendTerm : E :=
  let zx (i : Nat) := un (.zx .w8) (.input i)
  let shr (x : E) := bin (.alu .shr .w64) x (.lit 8)
  let t := plus (bin (.mul .w64) (zx 2) (bin (.alu .sub .w64) (.lit 255) (zx 4))) (.lit 128)
  plus (zx 0) (shr (plus t (shr t)))

private theorem blend_graph_eq (src dst sa : UInt8) (r : Replies) :
    blend_spec 2 [byte src, byte dst, byte sa] r =
      .ret (some (nativeWord src dst sa)) := by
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
    add64_op, mul64_op, sub64_op, shr8, gt64_op, nativeWord, nativeSum]
  split <;> rename_i h <;> simp only [h,↓reduceIte] <;> rfl

end X64

private def result (s d a : UInt8) : Trace := .ret (some (nativeWord s d a))

private theorem result_eq (s d a : UInt8) :
    result s d a =
      let v := nativeSum (byte s) (byte d) (byte a)
      if 255 < v then .ret (some 255) else .ret (some v) := by
  simp only [result, nativeWord]
  split <;> rfl

namespace A64
open Arm64 Arm64.Cfg

private theorem hi (x : Word64) :
    eval (.cmp .hi) x 255 0 = if 255 < x then 1 else 0 := by
  simp [eval,flags,NZCV.holds,clip,BitVec.lt_def,BitVec.le_def,← BitVec.toNat_inj,BitVec.toNat_sub]
  split <;> split <;> first | rfl | omega

theorem trace (s d a : UInt8) (r : Replies) :
    Arm64Impl.blend_spec 2 (args s d a) r = result s d a := by
  let zx := fun x => eval (.ext .uxtb) x 0 0
  let bin := fun op x y => eval (.alu op .w64) x y 0
  let t := eval (.imm false .w64) (bin .mul (zx (byte d)) (bin .sub 255 (zx (byte a)))) 128 0
  let v := bin .add (zx (byte s)) (bin .lsr (bin .add t (bin .lsr t 8)) 8)
  change (if eval (.cmp .hi) v 255 0 != 0 then Trace.ret (some 255) else .ret (some v)) = _
  have ext (x : UInt8) : zx (byte x) = byte x := byte_ok x
  have eq : v = nativeSum (byte s) (byte d) (byte a) := by
    simp only [v,t,ext]
    rfl
  rw [eq,hi,result_eq]
  split <;> rename_i h <;> simp only [h,↓reduceIte] <;> rfl

theorem macho (s d a : UInt8) (r : Replies) :
    Arm64MachOImpl.blend_spec 2 (args s d a) r = result s d a := by
  have same : Arm64MachOImpl.blend_graph = Arm64Impl.blend_graph := rfl
  have elf := trace s d a r
  simp only [Arm64Impl.blend_spec,Arm64MachOImpl.blend_spec,Arm64Impl.blend_proc,
    Arm64MachOImpl.blend_proc,Arm64Proc.trace,same] at elf ⊢
  exact elf

end A64

theorem blend_traces (s d a : UInt8) (r : Replies) :
    ∃ v : Word64, blend_ref_wasm 64 (wasmArgs s d a) = .ok (some (.i64 v)) rust.memory ∧
      Impl.blend_spec 2 (args s d a) r = .ret (some v) ∧
      Arm64Impl.blend_spec 2 (args s d a) r = .ret (some v) ∧
      Arm64MachOImpl.blend_spec 2 (args s d a) r = .ret (some v) :=
  ⟨_, wasm_eq s d a, X64.blend_graph_eq s d a r, A64.trace s d a r, A64.macho s d a r⟩

theorem blend_matches_rust_wasm (x : Impl.blend_proc.accepted) (e : Arm64Impl.blend_proc.accepted)
    (m : Arm64MachOImpl.blend_proc.accepted) (s d a : UInt8) :
    ∃ v : Word64, blend_ref_wasm 64 (wasmArgs s d a) = .ok (some (.i64 v)) rust.memory ∧
      Matches Impl.blend_proc (args s d a) (.ret (some v)) ∧
      Arm64Proc.Matches Arm64Impl.blend_proc (args s d a) (.ret (some v)) ∧
      Arm64Proc.Matches Arm64MachOImpl.blend_proc (args s d a) (.ret (some v)) := by
  let r : Replies := fun _ _ => 0
  obtain ⟨v,hw,hx,he,hm⟩ := blend_traces s d a r
  exact ⟨v,hw,hx ▸ Impl.blend_matches_machine x 2 (args s d a) r,
    he ▸ Arm64Impl.blend_matches_machine e 2 (args s d a) r,
    hm ▸ Arm64MachOImpl.blend_matches_machine m 2 (args s d a) r⟩

#print axioms decoded
#print axioms html_matches_rust_wasm
#print axioms blend_matches_rust_wasm
end WasmOracle

open Lean in
run_cmd do
  let env ← getEnv
  let modules := [`MallowCert.Wasm.Import, `RefWasm, `OracleX86, `OracleArm64, `OracleMachO, env.header.mainModule]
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
  logInfo m!"Audited {count} Wasm oracle theorems, 0 forbidden axioms, 0 sorry"
