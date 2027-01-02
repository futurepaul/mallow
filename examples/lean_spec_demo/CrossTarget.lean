import BumperCars
import Arm64Impl
import Arm64MachOImpl
import WasmImpl

/-! Re-export demo.mlw with --only blend and --target arm64, --emit macho
    or --emit wasm. The default x86 export also contains the other demos.
    The four #guards in those modules check the binary acceptance premises.
    Below, equality of the executable traces is unconditional. -/
namespace CrossTarget
open MallowCert MallowCert.Spec BumperCars

set_option maxRecDepth 4096

def args (s d a : UInt8) := [byte s, byte d, byte a]
def result (s d a : UInt8) : Trace :=
  .ret (some (BitVec.ofNat 64 (srcOver s d a)))

private def rounded (s d a : Word64) :=
  let t := d * (255 - a) + 128
  s + ((t + (t >>> 8)) >>> 8)

private theorem result_eq (s d a : UInt8) :
    result s d a =
      let v := rounded (byte s) (byte d) (byte a)
      if 255 < v then .ret (some 255) else .ret (some v) := by
  unfold result
  rw [← blend_correct, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change Trace.ret (some (if 255 < rounded (byte s) (byte d) (byte a) then 255
    else rounded (byte s) (byte d) (byte a))) = _
  split <;> rename_i h <;> simp only [h,↓reduceIte] <;> rfl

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
  have eq : v = rounded (byte s) (byte d) (byte a) := by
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

namespace W32
open Wasm Wasm.Cfg

private theorem natWord (x : Nat) : bits (word .w64 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp [bits,word,Word.bits,Int.toNat_emod]

private theorem add (x y : Word64) : eval (.bin .w64 .add) x y 0 = x + y := by
  change bits (word .w64 (x.toNat + y.toNat : Nat)) = _
  rw [natWord,BitVec.ofNat_add]
  simp

private theorem mul (x y : Word64) : eval (.bin .w64 .mul) x y 0 = x * y := by
  change bits (word .w64 (x.toNat * y.toNat : Nat)) = _
  rw [natWord,BitVec.ofNat_mul]
  simp

private theorem sub (a : UInt8) : eval (.bin .w64 .sub) 255 (byte a) 0 = 255 - byte a := by
  have le : (byte a).toNat ≤ 255 := by simp [Spec.byte]; have := a.toNat_lt; omega
  change bits (word .w64 (↑(255 : Nat) - ↑(byte a).toNat)) = _
  rw [← Int.ofNat_sub le,natWord]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by exact le)]
  simp; omega

private theorem shr (x : Word64) : eval (.bin .w64 .shrU) x 8 0 = x >>> 8 := by
  change bits (word .w64 (x.toNat >>> 8 : Nat)) = _
  rw [natWord]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftRight_eq_div_pow]; have := x.isLt; omega

private theorem widen (x : UInt8) :
    eval (.un (.extend false)) (eval (.bin .w32 .and) (byte x) 255 0) 0 0 = byte x := by
  have all : ∀ i : Fin 256, let a := byte (UInt8.ofFin i)
    eval (.un (.extend false)) (eval (.bin .w32 .and) a 255 0) 0 0 = a := by decide +kernel
  exact all x.toFin

private theorem test (x : Word64) :
    eval (.cmp .w32 .ne) (eval (.cmp .w64 .gtU) x 255 0) 0 0 =
      if 255 < x then 1 else 0 := by
  simp [eval,bits,comparison,truth,BitVec.lt_def]
  split <;> simp

theorem trace (s d a : UInt8) (r : Replies) :
    WasmImpl.blend_spec 2 (args s d a) r = result s d a := by
  let zx := fun x => eval (.un (.extend false)) (eval (.bin .w32 .and) x 255 0) 0 0
  let bin := fun op x y => eval (.bin .w64 op) x y 0
  let t := bin .add (bin .mul (zx (byte d)) (bin .sub 255 (zx (byte a)))) 128
  let v := bin .add (zx (byte s)) (bin .shrU (bin .add t (bin .shrU t 8)) 8)
  let c := eval (.cmp .w32 .ne) (eval (.cmp .w64 .gtU) v 255 0) 0 0
  change (if c != 0 then Trace.ret (some 255) else .ret (some v)) = _
  have eq : v = rounded (byte s) (byte d) (byte a) := by
    simp only [v,t,zx,bin,widen,add,mul,sub,shr,rounded]
  unfold c
  rw [eq,test,result_eq]
  split <;> rename_i h <;> simp only [h,↓reduceIte] <;> rfl

end W32

/-- All 256³ byte triples. The same trace also holds on Mach-O because
    the two independently validated ARM64 graphs reduce to the same term. -/
theorem blend_bit_exact (s d a : UInt8) (r : Replies) :
    Impl.blend_spec 2 (args s d a) r = result s d a ∧
    Arm64Impl.blend_spec 2 (args s d a) r = result s d a ∧
    Arm64MachOImpl.blend_spec 2 (args s d a) r = result s d a ∧
    WasmImpl.blend_spec 2 (args s d a) r = result s d a :=
  ⟨blend_trace s d a r, A64.trace s d a r, A64.macho s d a r, W32.trace s d a r⟩

/-- Bind the extensional result to each actual artifact using exactly the
    four acceptance judgments evaluated in the generated modules. -/
theorem blend_machines (x : Impl.blend_proc.accepted) (e : Arm64Impl.blend_proc.accepted)
    (m : Arm64MachOImpl.blend_proc.accepted) (w : WasmImpl.blend_proc.accepted) (s d a : UInt8) :
    Matches Impl.blend_proc (args s d a) (result s d a) ∧
    Arm64Proc.Matches Arm64Impl.blend_proc (args s d a) (result s d a) ∧
    Arm64Proc.Matches Arm64MachOImpl.blend_proc (args s d a) (result s d a) ∧
    WasmProc.Matches WasmImpl.blend_proc (args s d a) (result s d a) := by
  let r : Replies := fun _ _ => 0
  obtain ⟨hx,he,hm,hw⟩ := blend_bit_exact s d a r
  exact ⟨hx ▸ Impl.blend_matches_machine x 2 (args s d a) r,
    he ▸ Arm64Impl.blend_matches_machine e 2 (args s d a) r,
    hm ▸ Arm64MachOImpl.blend_matches_machine m 2 (args s d a) r,
    hw ▸ WasmImpl.blend_matches_machine w 2 (args s d a) r⟩

#print axioms blend_bit_exact
#print axioms blend_machines
end CrossTarget

#guard !({Arm64Impl.blend_proc with name := "missing"} : MallowCert.Spec.Arm64Proc).accepted
#guard !({WasmImpl.blend_proc with graph := {WasmImpl.blend_graph with cuts := #[]}} :
  MallowCert.Spec.WasmProc).accepted


open Lean in
run_cmd do
  let env ← getEnv
  let modules := [`Arm64Impl, `Arm64MachOImpl, `WasmImpl, env.header.mainModule]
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
  logInfo m!"Audited {count} cross-target theorems, 0 forbidden axioms, 0 sorry"
