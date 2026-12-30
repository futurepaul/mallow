import Lean
import MallowCert.WasmObject

namespace MallowCert.Wasm

private def scalar (args : List WasmValType) (ret : WasmValType) : Contract :=
  { sig := ⟨args, some ret⟩ }

private def simple (name : String) (c : Contract) : Policy :=
  { funcs := [c], exports := [(name,0)] }

private def readBytes : Grant := ⟨.slice 0 1 1, false⟩

private def findPolicy := simple "find_byte"
  { scalar [.i32,.i32,.i32,.i32] .i64 with grants := [readBytes] }

private def paethPolicy : Policy :=
  let sig := scalar [.i32,.i32,.i32] .i32
  { funcs := [sig,sig], exports := [("paeth",0)] }

private def testPolicy : Policy :=
  { funcs := [
      { scalar [.i32,.i32] .i64 with grants := [readBytes] },
      { scalar [.i32,.i32,.i64] .i32 with grants := [readBytes] },
      scalar [.i32,.i32] .i32, scalar [.i32,.i32,.i32] .i32, scalar [.f32,.f32] .f32,
      scalar [.i32,.i32] .i32, scalar [.i64,.i64] .i64,
      { scalar [.i32] .i32 with frame := 16, grants := [⟨.frame 16,true⟩] },
      { scalar [.i32] .i32 with grants := [⟨.static 1024 4,false⟩] },
      { scalar [.i32,.i32,.i32,.i32] .i32 with grants := [⟨.slice 0 1 8,false⟩,⟨.slice 2 3 4,true⟩] },
      scalar [.f32] .i32, scalar [.f32] .i64, scalar [.i32] .i32]
    exports := [("sum_window",0), ("read_word",1), ("scalar",2), ("choose",3), ("fp_math",4),
      ("quotient",5), ("remainder",6), ("frame",7), ("lookup",8), ("copy_word",9),
      ("truncate32",10), ("truncate64",11), ("call_scalar",12)]
    segments := [⟨1024,[11,22,33,44]⟩] }

private def simdPolicy := simple "twice"
  { sig := ⟨[.i32,.i32], none⟩, grants := [⟨.slice 0 1 16,true⟩] }

private def sample (code : List WasmInsn) : WasmModule :=
  ⟨16, [⟨⟨[],some .i32⟩, [.i32,.i32,.i32,.i64,.f32,.i64], code ++ [.end]⟩], [("sample",0)], []⟩

private def sampleOK (code : List WasmInsn) :=
  let p := simple "sample" (scalar [] .i32)
  let m := sample code
  checkWasmObject p m (encode m)

#guard sampleOK [.iconst .w32 10, .divConst .w32 .divU 2]
#guard !sampleOK [.iconst .w32 10, .divConst .w32 .divU 0]
#guard !sampleOK [.iconst .w32 (-2147483648), .divConst .w32 .divS (-1)]
#guard sampleOK [.iconst .w32 (-2147483648), .divConst .w32 .remS (-1)]
#guard !sampleOK [.iconst .w32 1, .iconst .w32 0, .quot .w32 .divU false]
#guard !sampleOK [.iconst .w32 0, .mem .load32 4294967295 none]
#guard !sampleOK [.iconst .w64 0]
#guard !sampleOK [.bin .w32 .add]
#guard !sampleOK [.loop, .br 1, .end, .iconst .w32 0]
#guard !checkAccess { scalar [.i32,.i32] .i32 with grants := [readBytes] } .store8 0 (some (readBytes.region,1))
#guard !checkAccess { scalar [.i32,.i32] .i32 with grants := [readBytes] } .load32 0 (some (readBytes.region,1))
#guard !checkAccess { scalar [.i32,.i32] .i32 with grants := [readBytes] } .load32 1 (some (readBytes.region,4))
#guard (readU.run [0x80,0]).isNone
#guard (readU.run [255,255,255,255,16]).isNone
#guard ((readS .w32).run [0xff,0x7f]).isNone
#guard ((readS .w64).run (sleb (-9223372036854775808))) == some (-9223372036854775808,[])

private def checkExecution (m : WasmModule) (name : String) (args : List Value)
    (expected : List Nat) (stored : Option Nat := none) : IO Unit := do
  let mem := (initialMemory m).store 4096 6 0x060504030201
  let result := do
    let s ← start m mem name args
    run m s 10000
  match result with
  | .error t => throw (IO.userError s!"{name}: unexpected trap {repr t}")
  | .ok none => throw (IO.userError s!"{name}: exhausted fuel")
  | .ok (some s) =>
    unless s.stack.map Value.bits == expected && s.mem.sp == mem.sp do
      throw (IO.userError s!"{name}: unexpected result {repr s.stack} or unbalanced frame")
    if let some n := stored then
      unless s.mem.load 4096 16 == n do throw (IO.userError s!"{name}: incorrect vector store")

private def i32 (n : Int) := word .w32 n

private def exerciseMachine (m : WasmModule) : IO Unit := do
  if (m.exports.lookup "find_byte").isSome then
    checkExecution m "find_byte" [i32 4096, i32 6, i32 4, i32 0] [3]
    checkExecution m "find_byte" [i32 4096, i32 6, i32 9, i32 0] [6]
  if (m.exports.lookup "paeth").isSome then
    checkExecution m "paeth" [i32 42, i32 10, i32 10] [42]
  if (m.exports.lookup "sum_window").isSome then
    checkExecution m "sum_window" [i32 4096, i32 6] [21]
    checkExecution m "read_word" [i32 4096, i32 6, word .w64 2] [0x06050403]
    checkExecution m "lookup" [i32 2] [33]
    checkExecution m "call_scalar" [i32 7] [14]
    checkExecution m "truncate32" [fpBits (-12.75)] [(i32 (-12)).bits]
    checkExecution m "truncate64" [fpBits (-0.75)] [0]
    checkExecution m "frame" [i32 147] [147]
    checkExecution m "quotient" [i32 (-13), i32 4] [(i32 (-3)).bits]
    checkExecution m "remainder" [word .w64 123, word .w64 10] [3]
    checkExecution m "fp_math" [fpBits 2.25, fpBits (-2)] [(fpBits (-7.5)).bits]
  if (m.exports.lookup "twice").isSome then
    checkExecution m "twice" [i32 4096, i32 1] [] (some 0x0c0a08060402)

/-- Repin the modified AST to rule out acceptance of a newly supplied,
    self-consistent certificate that omits a guard. -/
private def rejectUnsafe (p : Policy) (m : WasmModule) : IO Unit := do
  let strip : WasmInsn → WasmInsn := fun i =>
    if let .mem op off _ := i then .mem op off none
    else if let .quot w op _ := i then .quot w op false
    else i
  for (f,k) in m.funcs.zipIdx do
    let code := f.code.map strip
    if code != f.code then
      let changed := { m with funcs := m.funcs.set k { f with code } }
      let bytes := encode changed
      unless parse p bytes == some changed do throw (IO.userError "unguarded test did not decode")
      if checkWasmObject p changed bytes then throw (IO.userError s!"accepted unguarded function {k}")

/-- Pin once, then verify every bit flip and every proper prefix against
    that same module. The ABI and memory grants come from the fixtures. -/
def exercise (path : System.FilePath) (p : Policy) : IO Unit := do
  let bytes ← IO.FS.readBinFile path
  let some m := parse p bytes | throw (IO.userError s!"{path}: binary parse failed")
  let check := checkWasmObject p m
  unless check bytes do
    for (c,f) in p.funcs.zip m.funcs do
      unless checkFunc p c f do
        let mut t : Types := {}
        for i in f.code do
          let some next := transfer p c f t i |
            throw (IO.userError s!"{path}: invalid {repr i}, stack {repr t.stack}")
          t := next
        throw (IO.userError s!"{path}: rejected function {repr f.sig} vs {repr c}")
    throw (IO.userError s!"{path}: module mismatch {repr m.exports}, {repr m.segments}")
  exerciseMachine m
  rejectUnsafe p m
  if check (bytes.push 0) then throw (IO.userError "accepted trailing byte")
  if checkWasmObject { p with exports := [] } m bytes then throw (IO.userError "accepted wrong ABI")
  for h : i in [:bytes.size] do
    if check (bytes.extract 0 i) then throw (IO.userError s!"accepted truncation at {i}")
    for bit in [:8] do
      if check (bytes.set! i (bytes[i] ^^^ (1 <<< bit.toUInt8))) then
        throw (IO.userError s!"accepted mutation at {i}, bit {bit}")
  IO.println s!"{path}: {bytes.size} prefixes and {8*bytes.size} bit flips rejected"

def runFixtures (dir : System.FilePath) : IO Unit := do
  for (name,p) in [("find_byte",findPolicy), ("paeth_select",paethPolicy), ("suite",testPolicy),
                    ("simd",simdPolicy)] do
    exercise (dir / (name ++ ".wasm")) p
  IO.println "WASM_OBJECT_OK"

end MallowCert.Wasm

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected fixture directory")
  MallowCert.Wasm.runFixtures dir

open Lean in
run_cmd do
  let env ← getEnv
  let modules := [`MallowCert.WasmMach, `MallowCert.WasmMachine, `MallowCert.WasmCertify,
                  `MallowCert.WasmObject]
  let mut count := 0
  let mut native : NameSet := {}
  for (name, ci) in env.constants do
    let owned := match env.getModuleIdxFor? name with
      | some idx => modules.contains env.header.moduleNames[idx.toNat]!
      | none => (`MallowCert.Wasm).isPrefixOf (privateToUserName name)
    unless owned do continue
    if ci.isAxiom then throwError "Unexpected Wasm axiom {name}"
    unless ci.isTheorem do continue
    count := count + 1
    for ax in ← collectAxioms name do
      if [``propext, ``Classical.choice, ``Quot.sound].contains ax then continue
      -- As in Audit.lean, only the closed LRAT checks from Domain.lean
      -- are permitted. No native evaluations of the Wasm checker itself.
      let some (.axiomInfo ai) := env.find? ax | throwError "Forbidden dependency {ax}"
      let some src := env.getModuleIdxFor? ax | throwError "No owner for {ax}"
      unless env.header.moduleNames[src.toNat]! == `MallowCert.Domain &&
          !ai.isUnsafe && ax.getPrefix.getString! == "bv_decide" &&
          ax.getPrefix.getPrefix.getString! == "_native" && ax.getString!.startsWith "ax_" &&
          ai.type.isAppOfArity ``Eq 3 && ai.type.getAppArgs[0]! == mkConst ``Bool &&
          ai.type.getAppArgs[1]!.isAppOfArity ``Std.Tactic.BVDecide.Reflect.verifyBVExpr 2 &&
          ai.type.appArg! == mkConst ``Bool.true do
        throwError "{name} depends on forbidden axiom {ax}"
      native := native.insert ax
  if count == 0 then throwError "Wasm audit did not run"
  logInfo m!"Audited {count} Wasm theorems, {native.toList.length} Domain bv_decide checks, 0 forbidden axioms"
