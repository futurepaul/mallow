import Lean
import MallowCert.X86.CpuFeatures

open MallowCert.X86.CpuFeatures

/-! ## Automated Module Audit (0 sorry, 0 forbidden axioms, strict standard axioms) -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut stated := 0
  let mut used : List Name := []
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `MallowCert.X86.CpuFeatures do continue
    if ci matches .axiomInfo _ then throwError "Unexpected axiom {name}"
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete declaration {name}"
    if ci.isTheorem then
      total := total + 1
      if (← Elab.Command.liftCoreM (findDeclarationRanges? name)).isSome then stated := stated + 1
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
        unless used.contains ax do used := ax :: used
  unless stated > 0 do throwError "Missing CpuFeatures theorems"
  logInfo m!"Audited {total} CpuFeatures theorems ({stated} in source), 0 sorry, 0 forbidden axioms"
  logInfo m!"Axioms used {used}"

#print axioms procLocal_covers_insn
#print axioms baseline_proc_zero
#print axioms closure_fixed
#print axioms closure_covers_local
#print axioms closure_covers_callee
#print axioms closure_covers_reachable
#print axioms closure_least
#print axioms baseline_closure_zero

namespace MallowCert.X86.CpuFeatures.Audit

-- Pin the dispatch enum independently of the symbolic witnesses below.
#guard [featBaseline, featAvx2, featAvx512, featFma, featVl, featPopcnt, featCrc32,
  featBmi1, featLzcnt, featVbmi, featVbmi2] == [0, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]

private def x : Mach.VecOperand := ⟨.v0, .w128⟩
private def y : Mach.VecOperand := ⟨.v1, .w256⟩
private def z : Mach.VecOperand := ⟨.v2, .w512⟩
private def high : Mach.VecOperand := ⟨.v16, .w256⟩
private def addr : Mach.Address := ⟨some .rdi, none, 1, 0, none⟩

private def baseline : Proc := ⟨3, [.movReg .w64 .rax .rdi, .aluImm .add .w64 .rax 1,
  .scalarReg .bsr .w64 .rcx .rax, .vecPure (.sse .addsd x x), .ret]⟩
private def pop : MachInsn := .scalarReg .popcnt .w64 .rax .rdi
private def count : MachInsn := .scalarMem .lzcnt .rax ⟨addr, .w64⟩
private def shift : MachInsn := .shrx .w64 .rax .rdi .rcx

#guard moduleFeatures [baseline] 3 == 0
#guard moduleFeatures [⟨7, [pop, .ret]⟩] 7 == featPopcnt
#guard insnFeatures (.scalarReg .tzcnt .w32 .rax .rcx) == featBmi1
#guard insnFeatures (.scalarMem .crc32 .rax ⟨addr, .w32⟩) == featCrc32
#guard insnFeatures (.bzhi .w64 .rax .rdi .rcx) == featBmi2

private def ternary (op : Mach.VecRRROp) (v : Mach.VecOperand) :=
  insnFeatures (.vecPure (.rrr op v v v))

#guard ternary .vpermb z == (featAvx512 ||| featVbmi)
#guard ternary .vpermb y == (featAvx512 ||| featVl ||| featVbmi)
#guard ternary .vpermi2b x == (featAvx512 ||| featVl ||| featVbmi)
#guard ternary .vpdpbusd y == (featAvx512 ||| featVl ||| featVnni)
#guard insnFeatures (.vecAluMem .vpdpbusd z z ⟨addr, 4⟩) == (featAvx512 ||| featVnni)
#guard insnFeatures (.vecPure (.maskRR .vpcompressb y y .k1 true)) ==
  (featAvx512 ||| featVl ||| featVbmi2)
#guard insnFeatures (.vecPure (.maskRR .vpexpandb z z .k2 false)) == (featAvx512 ||| featVbmi2)
#guard ternary .vpaddd x == featAvx
#guard ternary .vpaddd y == featAvx2
#guard ternary .vpaddd z == featAvx512
#guard insnFeatures (.vecPure (.rrr .vpaddd y y high)) == (featAvx512 ||| featVl)
#guard insnFeatures (.vecAluMem .vpaddd y high ⟨addr, 32⟩) == (featAvx512 ||| featVl)
#guard ternary .vfmadd231ps x == featFma
#guard ternary .vfmadd231ps y == (featFma ||| featAvx2)
#guard ternary .vfmadd231ps high == (featFma ||| featAvx512 ||| featVl)
#guard insnFeatures (.vecAluMem .vfmadd231ps z z ⟨addr, 64⟩) == (featFma ||| featAvx512)
#guard insnFeatures (.vecPure (.rr .vpmovdb x z)) == featAvx512
#guard insnFeatures (.vecPure (.rri .vextracti64x4 y z 1)) == featAvx512
#guard insnFeatures (.vecLoad .vbroadcastss false y ⟨addr, 4⟩) == featAvx
#guard insnFeatures (.vecPure (.rr .vbroadcastss y x)) == featAvx2
#guard insnFeatures (.vecStoreMasked .vmovdqu8 z .k2 ⟨addr, 64⟩) == featAvx512
#guard insnFeatures (.maskAlu .kand .w16 .k1 .k2 .k3) == featAvx512
#guard insnFeatures (.vecToMask .k1 x) == (featAvx512 ||| featVl)
#guard insnFeatures (.vecPure (.rr .vcvtph2ps y x)) == (featAvx ||| featF16c)
#guard insnFeatures (.vecPure (.rr .vcvtph2ps z y)) == featAvx512
#guard insnFeatures (.vecPure (.sha .sha256msg1 x x)) == featSha
#guard ternary .vaesenc x == (featAvx ||| featAes)
#guard insnFeatures (.vecPure (.rrri .vpclmulqdq x x x 0)) == (featAvx ||| featPclmulqdq)

private def call (id : UInt32) : MachInsn := .callSafe id false #[] false
private def cycle : List Proc := [⟨10, [call 20]⟩, ⟨20, [count, call 10]⟩]

#guard moduleFeatures cycle 10 == featLzcnt
#guard moduleFeatures cycle 20 == featLzcnt

-- Only the last case needs POPCNT, and only the fallback needs BMI2.
private def table : MachInsn := .tailCallTable .rdi .r10 .r11 70 #[3, 50] false #[]
private def dispatch : List Proc :=
  [⟨40, [table]⟩, baseline, ⟨50, [pop]⟩, ⟨70, [shift]⟩, ⟨80, [count]⟩]

#guard moduleFeatures dispatch 40 == (featPopcnt ||| featBmi2)
#guard moduleFeatures dispatch 3 == 0
#guard moduleFeatures dispatch 50 == featPopcnt
#guard moduleFeatures dispatch 70 == featBmi2
#guard moduleFeatures dispatch 99 == 0
#guard moduleFeatures (⟨9, [.callSafe 40 false #[] true]⟩ :: dispatch) 9 == (featPopcnt ||| featBmi2)

-- A chain requiring the very last round. Local jump-table PCs are not callees.
#guard moduleFeatures [⟨8, [call 6]⟩, ⟨6, [call 5]⟩, ⟨5, [call 1]⟩, ⟨1, [pop]⟩] 8 == featPopcnt
#guard moduleFeatures [⟨8, [.jmpTable .rdi .r10 .r11 0 #[1]]⟩, ⟨1, [pop]⟩] 8 == 0
#guard moduleFeatures [⟨8, [call 8]⟩, ⟨1, [pop]⟩] 8 == 0

end MallowCert.X86.CpuFeatures.Audit
