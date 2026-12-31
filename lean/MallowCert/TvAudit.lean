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

private def highProduct : TvIrProc := .bin .mulhi .w64 .unsigned (.param 0) (.param 1)
private def lowProduct : TvIrProc := .bin .mul .w64 .unsigned (.param 0) (.param 1)
private def mulCode : Array Insn :=
  #[.movReg .w64 .rax .rdi, .mul .w64 .rsi, .movReg .w64 .r9 .rdx, .movReg .w64 .rax .r9, .ret]
#guard accepts highProduct mulCode
#guard !accepts lowProduct mulCode
#guard !accepts highProduct #[.movReg .w64 .rax .rdi, .mul .w64 .rsi, .ret]
#guard !accepts highProduct #[.movReg .w64 .rax .rdi, .mul .w32 .rsi, .movReg .w64 .rax .rdx, .ret]
-- The same MUL must also supply the exact low word stored through the third parameter.
#guard tvCheckProc {body := highProduct, writes := [(2,0,.w64,lowProduct)]}
  #[.movReg .w64 .r8 .rdx, .movReg .w64 .rax .rdi, .mul .w64 .rsi,
    .storeReg .w64 {base := some .r8} .rax, .movReg .w64 .rax .rdx, .ret]

-- Specialize the audited concrete instruction theorem to the actual MUL above.
example (s t : MachineState) (pc : s.pc = 1) (n : Nat)
    (run : stepConcrete mulCode s n = .next t) :
    (t.regs.get .rdx).toNat * 2^64 + (t.regs.get .rax).toNat =
      (s.regs.get .rax).toNat * (s.regs.get .rsi).toNat :=
  (mul64_step (r := .rsi) (by rw [pc]; rfl) run).2.2

private def voidGraph : TvSpec :=
  {isVoid := true, writes := [(0,0,.w32,.bin .add .w32 .unsigned
    (.cast .u32 (.memRead 0 0 .w32)) (.const 1))]}
private def voidCode (imm : Int) (offset : Int) (rax : Int) : Array Insn :=
  #[.loadMem .w32 .r9 {base := some .rdi, width := .w32},
    .movImm .w32 .rax imm, .movReg .w32 .r8 .rax, .aluReg .add .w32 .r9 .r8,
    .storeReg .w32 {base := some .rdi, width := .w32, disp := offset} .r9,
    .movImm .w64 .rax rax, .ret]
#guard tvCheckProc voidGraph (voidCode 1 0 0)
#guard tvCheckProc voidGraph (voidCode 1 0 (-1))
#guard !tvCheckProc voidGraph (voidCode 2 0 0)
#guard !tvCheckProc voidGraph (voidCode 1 4 0)
#guard !tvCheckProc voidGraph #[.ret]
#guard !tvCheckProc voidGraph #[.trap]
#guard !tvCheckProc {voidGraph with isVoid := false} (voidCode 1 0 (-1))

private def boolGraph (op : TvBinOp) : TvIrProc :=
  let ab := TvIrProc.bin .le .w64 .unsigned (.param 0) (.param 1)
  let ac := TvIrProc.bin .le .w64 .unsigned (.param 0) (.param 2)
  .branch (.bin op .w32 .unsigned ab ac) (.param 0) (.param 1)

private def byteCode (op : AluOp) (branch : Bool) : Array Insn :=
  #[.cmpReg .w64 .rdi .rsi, .setcc .r8 .leU, .cmpReg .w64 .rdi .rdx, .setcc .r9 .leU,
    .aluReg op .w8 .r8 .r9, .movReg .w64 .rax .rsi] ++
  if branch then #[.jcc .eq 8, .movReg .w64 .rax .rdi, .ret]
  else #[.testReg .w8 .r8 .r8, .cmovReg .ne .w64 .rax .rdi, .ret]

#guard accepts (boolGraph .bitAnd) (byteCode .and false)
#guard accepts (boolGraph .bitOr) (byteCode .or false)
#guard accepts (boolGraph .bitXor) (byteCode .xor false)
#guard accepts (boolGraph .bitAnd) (byteCode .and true)
#guard accepts (boolGraph .bitOr) (byteCode .or true)
#guard accepts (boolGraph .bitXor) (byteCode .xor true)
#guard !accepts (boolGraph .bitOr) (byteCode .and false)
-- The upper 56 bits of R8 are still arbitrary. A full-register test is unsound.
#guard !accepts (boolGraph .bitAnd) ((byteCode .and false).set! 6 (.testReg .w64 .r8 .r8))

-- MOVZX followed by a 32-bit AND, with the allocator exchanging its inputs.
#guard accepts (.branch (.bin .bitAnd .w32 .unsigned
    (.bin .le .w32 .unsigned (.param 0) (.param 1))
    (.bin .le .w32 .unsigned (.param 0) (.param 2))) (.param 0) (.param 1))
  #[.cmpReg .w32 .rdi .rsi, .setcc .r8 .leU, .movzxReg .w32 .w8 .r8 .r8,
    .cmpReg .w32 .rdi .rdx, .setcc .r9 .leU, .movzxReg .w32 .w8 .r9 .r9,
    .aluReg .and .w32 .r9 .r8, .movReg .w64 .rax .rsi,
    .cmovReg .ne .w64 .rax .rdi, .ret]

-- A constant condition is folded on both sides of the refinement.
#guard tvCheckProc {pre := .bin .ge .w64 .unsigned (.const 4) (.const 1), body := .param 0}
  #[.movImm .w64 .rax 4, .cmpImm .w64 .rax 1, .jcc .ltU 5,
    .movReg .w64 .rax .rdi, .ret, .trap]

#guard tvCheckProc {pre := .bin .lt .w64 .unsigned (.const 4) (.const 1), body := .param 0}
  #[.movImm .w64 .rax 4, .cmpImm .w64 .rax 1, .jcc .geU 5,
    .movReg .w64 .rax .rdi, .ret, .trap]
#guard !tvCheckProc {pre := .const 0, isVoid := true}
  #[.storeImm .w64 {base := some .rdi} 1, .trap]

private def countCode (trips : Int) : Array Insn :=
  #[.movImm .w32 .rax 0, .cmpImm .w32 .rax trips, .jcc .geU 5,
    .incDec true .w32 .rax, .jmp 1, .ret]
#guard accepts (.const 10) (countCode 10)
#guard accepts (.const 64) (countCode 64)
#guard !accepts (.const 63) (countCode 64)

private def limbs (r : Reg) : MemOp :=
  { base := some r, index := some .r8, scale := 8, width := .w64 }

-- The register allocation, stack save, and both back/exit edges of loop4.mlw.
private def loopCode (bound : Int) : Array Insn :=
  #[.stackStore .rbx 0 true, .aluReg .xor .w32 .r9 .r9, .aluReg .xor .w32 .r8 .r8,
    .cmpImm .w64 .r8 bound, .jcc .geU 23,
    .loadMem .w64 .rcx (limbs .rdi), .loadMem .w64 .rbx (limbs .rsi),
    .aluReg .add .w64 .rcx .rbx, .movReg .w64 .rbx .rcx, .aluReg .add .w64 .rbx .r9,
    .loadMem .w64 .r9 (limbs .rdi), .cmpReg .w64 .rcx .r9,
    .movImm .w32 .r9 0, .movImm .w32 .r11 1, .cmovReg .ltU .w32 .r9 .r11,
    .cmpReg .w64 .rbx .rcx, .movImm .w32 .rcx 0, .movImm .w32 .r11 1,
    .cmovReg .ltU .w32 .rcx .r11, .aluReg .or .w64 .r9 .rcx,
    .storeReg .w64 (limbs .rdx) .rbx, .aluImm .add .w64 .r8 1, .jmp 3,
    .movReg .w64 .rax .r9, .stackLoad .rbx 0 true, .ret]

private def loopGraph : TvSpec :=
  (List.range 4).foldl (fun p i =>
    let a := TvIrProc.memRead 0 (8*i) .w64
    let t := TvIrProc.bin .add .w64 .unsigned a (.memRead 1 (8*i) .w64)
    let z := TvIrProc.bin .add .w64 .unsigned t p.body
    { body := .bin .bitOr .w64 .unsigned (.bin .lt .w64 .unsigned t a) (.bin .lt .w64 .unsigned z t)
      writes := (2,8*i,.w64,z)::p.writes }) {body := .const 0}

private def distinctLimbs : Shape := fun i => .ptrRegion i.val 32 true []
#guard tvCheckProc loopGraph (loopCode 4) distinctLimbs
#guard !tvCheckProc loopGraph (loopCode 3) distinctLimbs
#guard !tvCheckProc loopGraph (loopCode 5) distinctLimbs
#guard !tvCheckProc loopGraph (loopCode 4)
#guard !tvCheckProc {body := .const 0} #[.jmp 0]

private def u32le (n : Nat) : ByteArray := ⟨(Array.range 4).map fun i => (n >>> (8 * i)).toUInt8⟩

-- One procedure, "f", with params 0 and 1, precondition 1, and a binary node.
private def fixture (v2 : Bool) (op bits sign : UInt8) (body : Nat) : ByteArray :=
  (if v2 then "MWT2" else "MWT1").toUTF8 ++ Impl.artifact.tv.extract 4 12 ++
    u32le 1 ++ u32le 1 ++ "f".toUTF8 ++ u32le 4 ++
    ⟨#[1,0,1,1,0,1,0,0,0,0,0,0,0,4,op,bits,sign]⟩ ++ u32le 0 ++ u32le 1 ++
    u32le 2 ++ u32le body ++ if v2 then u32le 0 else .empty

#guard decodeTvModule (fixture false 2 64 0 3) = some #[("f",{body := lowProduct})]
#guard decodeTvModule (fixture true 19 64 0 3) = some #[("f",{body := highProduct})]
#guard decodeTvModule (fixture true 2 64 0 0xffffffff) = some #[("f",{isVoid := true})]
#guard (decodeTvModule (fixture false 19 64 0 3)).isNone
#guard (decodeTvModule (fixture false 2 64 0 0xffffffff)).isNone
#guard (decodeTvModule (fixture true 19 32 0 3)).isNone
#guard (decodeTvModule (fixture true 19 64 1 3)).isNone
#guard (decodeTvModule (fixture true 19 64 0 4)).isNone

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
