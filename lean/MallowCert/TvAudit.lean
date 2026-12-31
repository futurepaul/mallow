import Lean
import MallowCert.Spec
import BumperCars

open MallowCert MallowCert.Tv

private def accepts (body : TvIrProc) (prog : Array Insn) := tvCheckProc {body} prog

private def mix (op : TvBinOp) : TvIrProc :=
  .bin op .w64 .unsigned (.cast .u32 (.param 0)) (.param 1)

private def mixedCode (op : AluOp) (w : Width) : Array Insn :=
  #[.movReg .w32 .rdi .rdi, .aluReg op w .rdi .rsi, .movReg .w64 .rax .rdi, .ret]

#guard accepts (mix .bitOr) (mixedCode .or .w64)
#guard accepts (mix .bitXor) (mixedCode .xor .w64)
#guard !accepts (mix .bitOr) (mixedCode .or .w32)
#guard !accepts (mix .bitXor) (mixedCode .xor .w32)

private def plus : TvIrProc := .bin .add .w64 .unsigned (.param 0) (.param 1)
#guard accepts plus #[.movReg .w64 .rax .rsi, .aluReg .add .w64 .rax .rdi, .ret]
#guard !accepts plus #[.movReg .w64 .rax .rdi, .aluReg .add .w64 .rax .rdi, .ret]
#guard accepts plus #[.lea .w64 .rax {base := some .rdi, index := some .rsi}, .ret]
#guard accepts plus #[.stackStore .rdi 0 true, .stackLoad .rax 0 true, .aluReg .add .w64 .rax .rsi, .ret]
#guard accepts (.cast .i8 (.param 0)) #[.movsxReg .w64 .w8 .rax .rdi, .ret]
#guard accepts (.cast .u8 (.param 0)) #[.movzxReg .w32 .w8 .rax .rdi, .ret]
#guard !accepts (.cast .i8 (.param 0)) #[.movzxReg .w32 .w8 .rax .rdi, .ret]
#guard !accepts (.bin .add .w64 .unsigned (.param 0) (.const 1))
  #[.movReg .w64 .rax .rdi, .aluImm .add .w64 .rax 2, .ret]
#guard !accepts (.bin .sar .w64 .unsigned (.param 0) (.const 3))
  #[.movReg .w64 .rax .rdi, .aluImm .shr .w64 .rax 3, .ret]
private def smaller : TvIrProc :=
  .branch (.bin .lt .w64 .unsigned (.param 0) (.param 1)) (.param 0) (.param 1)
#guard accepts smaller #[.cmpReg .w64 .rdi .rsi, .movReg .w64 .rax .rdi, .cmovReg .geU .w64 .rax .rsi, .ret]
#guard accepts smaller #[.cmpReg .w64 .rdi .rsi, .jcc .geU 4, .movReg .w64 .rax .rdi,
  .jmp 5, .movReg .w64 .rax .rsi, .ret]
#guard accepts (.bin .add .w64 .unsigned
    (.bin .add .w64 .unsigned (.param 0) (.bin .shl .w64 .unsigned (.param 1) (.const 2))) (.const 3))
  #[.lea .w64 .rax {base := some .rdi, index := some .rsi, scale := 4, disp := 3}, .ret]
#guard accepts (.bin .mul .w64 .unsigned (.param 0) (.param 1))
  #[.movReg .w64 .rax .rdi, .mul .w64 .rsi, .ret]
private def isLess : TvIrProc := .bin .lt .w64 .unsigned (.param 0) (.param 1)
#guard accepts isLess #[.cmpReg .w64 .rdi .rsi, .movImm .w32 .rax 0, .setcc .rax .ltU, .ret]
#guard accepts isLess #[.cmpReg .w64 .rdi .rsi, .setcc .rax .ltU, .movzxReg .w32 .w8 .rax .rax, .ret]
#guard !accepts isLess #[.cmpReg .w64 .rdi .rsi, .setcc .rax .ltU, .ret]

-- A failed `requires` clause must trap, on exactly the violating inputs.
private def atLeast2 : TvSpec where
  pre := .bin .ge .w64 .unsigned (.param 0) (.const 2)
  body := .param 0
private def guarded (imm : Int) (cc : Cond) (cold : Insn) : Array Insn :=
  #[.cmpImm .w64 .rdi imm, .jcc cc 4, .movReg .w64 .rax .rdi, .ret, cold, .ret]
#guard tvCheckProc atLeast2 (guarded 2 .ltU .trap)
#guard !tvCheckProc atLeast2 (guarded 1 .ltU .trap)
#guard !tvCheckProc atLeast2 (guarded 3 .ltU .trap)
#guard !tvCheckProc atLeast2 (guarded 2 .ltS .trap)
#guard !tvCheckProc atLeast2 (guarded 2 .geU .trap)
#guard !tvCheckProc atLeast2 (guarded 2 .ltU (.movImm .w32 .rax 0))
#guard !tvCheckProc atLeast2 #[.movReg .w64 .rax .rdi, .ret]
#guard !tvCheckProc atLeast2 #[.trap]
#guard !tvCheckProc {atLeast2 with body := .bin .add .w64 .unsigned (.param 0) (.const 1)} (guarded 2 .ltU .trap)
#guard !accepts (.param 0) (guarded 2 .ltU .trap)
#guard !accepts (.param 0) #[.trap]
#guard (decodeTvModule .empty).isNone
-- Distinct argument numbers do not suffice to prove separation.
private def afterStore : TvSpec :=
  {body := .memRead 1 0 .w64, writes := [(0,0,.w64,.param 2)]}
private def interleaved : Array Insn :=
  #[.storeReg .w64 {base := some .rdi} .rdx, .loadMem .w64 .rax {base := some .rsi}, .ret]
#guard !tvCheckProc afterStore interleaved
#guard !tvCheckProc afterStore interleaved (fun _ => .ptrRegion 0 32 true [])
#guard tvCheckProc afterStore interleaved (fun i => .ptrRegion i.val 32 true [])

-- Altering the generated graph or extracted table alone also fails, even
-- when the original artifact and witness still pass their own checks.
#guard !({Impl.html_classify_proc with tables := []} : Spec.AuthenticatedProc).accepted
#guard !({Impl.add256_proc with graph := {Impl.add256_graph with writes := []}} :
  Spec.AuthenticatedProc).accepted

open Lean in
run_cmd do
  let env ← getEnv
  let mut native : NameSet := {}
  let mut thms := #[]
  let mut core := 0
  let mut checks := 0
  let mut demoCount := 0
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let own := [`MallowCert.Tv, `MallowCert.TvFfi, `MallowCert.Spec].contains env.header.moduleNames[idx.toNat]!
    let demo := [`Impl, `BumperCars].contains env.header.moduleNames[idx.toNat]!
    unless own || demo || (`MallowCert).isPrefixOf (privateToUserName name) do continue
    if let .axiomInfo ai := ci then
      let id := privateToUserName name
      unless !ai.isUnsafe && id.getPrefix.getString! == "bv_decide" &&
          id.getPrefix.getPrefix.getString! == "_native" && id.getString!.startsWith "ax_" &&
          ai.type.isAppOfArity ``Eq 3 && ai.type.getAppArgs[0]! == mkConst ``Bool &&
          ai.type.getAppArgs[1]!.isAppOfArity ``Std.Tactic.BVDecide.Reflect.verifyBVExpr 2 &&
          ai.type.appArg! == mkConst ``Bool.true do
        throwError "Unexpected Tv axiom {name}"
      native := native.insert name
      if own then checks := checks + 1
    unless own || demo do continue
    if ci.isTheorem then
      thms := thms.push name
      if demo then demoCount := demoCount + 1
      if env.header.moduleNames[idx.toNat]! == `MallowCert.Tv then core := core + 1
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete Tv declaration {name}"
  for name in thms do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax || native.contains ax do
        throwError "{name} depends on forbidden axiom {ax}"
  logInfo m!"Audited {thms.size - demoCount} Tv theorems ({core} in Tv.lean), {demoCount} demo theorems, {checks} native bv_decide checks, 0 unexpected axioms, 0 forbidden axioms, 0 sorry"
