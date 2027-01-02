import Lean
import MallowCert.Wasm.Import
import MallowCert.Wasm.ImportFfi

namespace MallowCert.Wasm.Import

/-- A finite execution in the small-step semantics, independent of the fuel
chosen by a caller. The final transition must actually return the given word
and memory. -/
inductive Returns (m : Module) (v : Option Val) (mem : Mem) : State → Nat → Prop
  | done {s} (h : step m s = some (.inl (.ok v mem))) : Returns m v mem s 1
  | next {s s' n} (h : step m s = some (.inr s')) (tail : Returns m v mem s' n) :
      Returns m v mem s (n+1)

theorem run_sound {m s n v mem} (h : run m n s = .ok v mem) :
    ∃ k ≤ n, Returns m v mem s k := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [run] at h
    split at h
    · contradiction
    · subst_vars
      exact ⟨1, by omega, .done (by assumption)⟩
    · obtain ⟨k,hk,tail⟩ := ih h
      exact ⟨k+1, by omega, .next (by assumption) tail⟩

theorem Returns.complete {m s k v mem} (h : Returns m v mem s k) {n} (enough : k ≤ n) :
    run m n s = .ok v mem := by
  induction h generalizing n with
  | done h => cases n <;> first | omega | simp [run,h]
  | next h _ ih =>
    cases n with
    | zero => omega
    | succ n => simp only [run,h]; apply ih; omega

theorem evalExport_ok {m name args n v mem} :
    evalExport m name n args = .ok v mem ↔
      ∃ s k, start m name args = some s ∧ k ≤ n ∧ Returns m v mem s k := by
  constructor
  · unfold evalExport
    split
    · intro ok
      obtain ⟨k,hk,steps⟩ := run_sound ok
      exact ⟨_,k,by assumption,hk,steps⟩
    · intro impossible; contradiction
  · rintro ⟨s,k,hs,hk,steps⟩
    rw [evalExport,hs]
    exact steps.complete hk

theorem run_more {m s n out} (h : run m n s = out) (done : out ≠ .outOfFuel)
    {k} (enough : n ≤ k) : run m k s = out := by
  induction n generalizing k s with
  | zero => exact False.elim (done h.symm)
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [run] at h ⊢
      split at h <;> first | exact h | apply ih h; omega

/-- Even with different budgets, two completed calls agree, including traps. -/
theorem evalExport_deterministic {m name args n k x y}
    (hx : evalExport m name n args = x) (hy : evalExport m name k args = y)
    (tx : x ≠ .outOfFuel) (ty : y ≠ .outOfFuel) : x = y := by
  unfold evalExport at hx hy
  cases hs : start m name args <;> rw [hs] at hx hy
  · exact hx.symm.trans hy
  exact (run_more hx tx (Nat.le_max_left n k)).symm.trans (run_more hy ty (Nat.le_max_right n k))

theorem write_bounds {m : Mem} {addr bs m'} (ok : m.write addr bs = some m') :
    addr + bs.size ≤ m.size ∧ m'.size = m.size := by
  unfold Mem.write at ok
  split at ok
  · cases ok; exact ⟨by assumption,rfl⟩
  · contradiction

theorem load_oob {m : Mem} {a : Access} {base : BitVec 32}
    (oob : m.size < base.toNat + a.offset + a.bytes) : m.load a base = none := by
  simp [Mem.load, guard, Nat.not_le.mpr oob]

namespace Audit

def header : ByteArray := ⟨#[0,97,115,109,1,0,0,0]⟩

theorem empty_module : (decodeModule header).isOk = true := by decide +kernel
theorem wrong_version : (decodeModule ⟨#[0,97,115,109,2,0,0,0]⟩).isOk = false := by decide +kernel
theorem rejects_import : (decodeModule (header ++ ⟨#[2,1,1]⟩)).isOk = false := by decide +kernel
theorem leb_signed : (Decode.exactRead (Decode.leb 32 true) ⟨#[0x77]⟩).toOption = some (-9) := by decide +kernel

-- No dependency on Mallow's writer. A custom section and code before type,
-- with a single exported (i32) -> i32 function and optional other sections.
def fixture (ops : List UInt8) (extra : List UInt8 := []) : ByteArray :=
  let n := ops.length
  let code := [10,(n+4).toUInt8,1,(n+2).toUInt8,0] ++ ops ++ [11]
  header ++ ⟨(code ++ [0,2,1,120,7,5,1,1,102,0,0,3,2,1,0,1,6,1,96,1,127,1,127] ++ extra).toArray⟩

def test (ops : List UInt8) (x : BitVec 32) (extra : List UInt8 := []) : Option Val := do
  let .ok m := decodeModule (fixture ops extra) | none
  let .ok v _ := evalExport m "f" 100 [.i32 x] | none
  v

theorem add_wrap : test [0x20,0,0x41,1,0x6a] 0xffffffff = some (.i32 0) := by decide +kernel
theorem branch_table : test [2,0x7f,0x41,7,0x20,0,14,1,0,1,11,0x41,1,0x6a] 0 =
    some (.i32 8) := by decide +kernel

#guard test [2,0x7f,0x41,7,0x20,0,14,1,0,1,11,0x41,1,0x6a] 99 == some (.i32 7)
#guard test [32,0,4,127,65,1,5,65,2,11] 0 == some (.i32 2)
#guard test [32,0,4,127,65,1,5,65,2,11] 1 == some (.i32 1)
#guard test [3,64,32,0,65,1,107,34,0,13,0,11,32,0] 5 == some (.i32 0)
#guard test [32,0,4,127,32,0,65,1,107,16,0,65,2,106,5,65,1,11] 4 == some (.i32 9)
#guard test [32,0,36,0,35,0] 88 [6,6,1,127,1,65,0,11] == some (.i32 88)
#guard test [32,0,44,0,0] 1 [5,3,1,0,1,11,7,1,0,65,1,11,1,255] == some (.i32 0xffffffff)
#guard test [32,0,65,127,59,1,0,32,0,47,1,0] 65534 [5,3,1,0,1] == some (.i32 65535)
#guard test [32,0,40,2,0] 0 [4,4,1,112,0,1,9,7,1,0,65,0,11,1,0,5,3,1,0,1] == some (.i32 0)
#guard test [32,0,190,67,0,0,128,63,146,188] 0x3f800000 == some (.i32 0x40000000)
#guard binary 0x6d (.i32 0x80000000) (.i32 0xffffffff) == none
#guard binary 0x81 (.i64 2) (.i64 0) == none
#guard binary 0x81 (.i64 0x8000000000000000) (.i64 0xffffffffffffffff) == some (.i64 0)
#guard binary 0x77 (.i32 1) (.i32 63) == some (.i32 0x80000000)
#guard unary 0xc3 (.i64 65535) == some (.i64 0xffffffffffffffff)
#guard unary 0x9f (.f64 0x4010000000000000) == some (.f64 0x4000000000000000)
#guard unary 0x90 (.f32 0x40200000) == some (.f32 0x40000000)
#guard unary 0x8f (.f32 0xbf000000) == some (.f32 0x80000000)
#guard unary 0xa8 (.f32 0x7fc00000) == none
#guard unary 0xb1 (.f64 0x43f0000000000000) == none
#guard !(decodeModule (fixture [0x11])).isOk
#guard !(decodeModule (fixture [0x40])).isOk
#guard !(decodeModule (fixture [0xfe])).isOk
#guard !(decodeModule (fixture [0xfb])).isOk
#guard !(decodeModule (fixture [0x0c,1])).isOk
#guard !(decodeModule (fixture [0x20,1])).isOk
#guard !(decodeModule (fixture [0x20,0,0x7c])).isOk
#guard !(decodeModule (fixture [65,128,128,128,128,8])).isOk
#guard !(decodeModule (fixture [32,0] [5,3,1,0,0,11,7,1,0,65,0,11,1,0])).isOk

def traps (ops : List UInt8) (x : BitVec 32) : Bool :=
  match decodeModule (fixture ops [5,3,1,0,1]) with
  | .ok m => (evalExport m "f" 100 [.i32 x] matches .trap)
  | _ => false

#guard traps [32,0,40,2,0] 65533
#guard traps [32,0,65,0,59,1,0,32,0] 65535
#guard traps [32,0,45,0,1] 0xffffffff
#guard traps [32,0,65,0,110] 1
#guard traps [0] 0
#guard match decodeModule (fixture [32,0,16,0]) with
  | .ok m => (evalExport m "f" 30 [.i32 1] matches .outOfFuel)
  | _ => false

end Audit
#print axioms evalExport_ok
#print axioms evalExport_deterministic
end MallowCert.Wasm.Import
open Lean in
run_cmd do
  let env ← getEnv
  let modules := [`MallowCert.Wasm.ImportNumeric, `MallowCert.Wasm.ImportDecode,
    `MallowCert.Wasm.ImportFfi, `MallowCert.Wasm.Import, env.header.mainModule]
  let mut seen : List Name := []
  let mut total := 0
  let mut used : List Name := []
  for (name,ci) in env.constants do
    let mod := if let some i := env.getModuleIdxFor? name then
        env.header.moduleNames[i.toNat]! else env.header.mainModule
    unless modules.contains mod do continue
    if ci matches .axiomInfo _ then throwError "Unexpected Wasm import axiom {name}"
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete Wasm import declaration {name}"
    if ci.isTheorem then
      unless seen.contains mod do seen := mod :: seen
      total := total + 1
      for ax in ← collectAxioms name do
        unless [``propext,``Classical.choice,``Quot.sound].contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
        unless used.contains ax do used := ax :: used
  for mod in modules do
    unless seen.contains mod do throwError "{mod} missing from Wasm import audit"
  logInfo m!"Audited {total} Wasm import theorems, 0 native bv_decide checks, 0 forbidden axioms, 0 unexpected axioms, 0 sorry. Axioms used: {used}"
