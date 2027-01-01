import MallowCert.X86.Infer

/-! Executable local inference regressions. Recheck each positive result and
    inspect the facts that make the nontrivial cases work. -/
namespace MallowCert.X86InferTest

private def entry : AbsState := {
  regVals := Reg.toNat, regCaps := fun _ => .scalar
  intervals := [], tnums := [], diffs := [], sums := [], scaledBy := []
  liveRegs := [], flags := .none, rdxSignExt := none
  spDelta := 0, slots := [], nextVal := 16 }

private def slice (write : Bool := true) : AbsState :=
  { entry with liveRegs := [0], regCaps := fun r =>
      if r == .rdi then .sliceRegion 0 Reg.rsi.toNat 8 write else .scalar }

private def cell : MemOp := { base := some .rdi, index := some .rcx, scale := 8 }

private def accepts (a : AbsState) (prog : Array Insn) (inspect : Certificate → Bool := fun _ => true)
    (args : List CallerArg := []) (arrays : List StackArray := []) (globals : List GlobalSpec := []) : Bool :=
  match inferProcCert 1 globals a args arrays prog with
  | none => false
  | some c => certifyProgram prog c && c.invs.all AbsState.bounded &&
      (c.invs[0]?.any (·.same a)) && inspect c

private def rejects (a : AbsState) (prog : Array Insn) (arrays : List StackArray := []) : Bool :=
  (inferProcCert 1 [] a [] arrays prog).isNone

#guard accepts entry #[.movImm .w64 .rax 3, .aluImm .add .w64 .rax 4, .ret] fun c =>
  c.invs[2]?.any fun a => a.getInterval (a.regVals .rax) == Interval.singleton 7

private def update : Array Insn := #[
  .cmpReg .w64 .rcx .rsi, .jcc .geU 5,
  .loadMem .w64 .rax cell, .aluImm .add .w64 .rax 1, .storeReg .w64 cell .rax, .ret]

#guard accepts (slice true) update

private def counted : Array Insn := #[
  .movImm .w64 .rcx 0, .cmpReg .w64 .rcx .rsi, .jcc .geU 8,
  .loadMem .w64 .rax cell, .aluImm .add .w64 .rax 1, .storeReg .w64 cell .rax,
  .incDec true .w64 .rcx, .jmp 1, .ret]

#guard accepts (slice true) counted fun c =>
  !c.fallRens[0]!.isEmpty && !c.branchRens[7]!.isEmpty &&
  c.invs[3]?.any fun a => checkSlack a (a.regVals .rcx) (a.regVals .rsi) 1

-- Initially the counter aliases the length. After decrementing, the
-- back-edge has to prove the non-strict relation through a dead counter.
#guard accepts (slice true) #[.movReg .w64 .rcx .rsi, .cmpImm .w64 .rcx 0,
  .jcc .eq 7, .incDec false .w64 .rcx, .loadMem .w64 .rax cell,
  .storeReg .w64 cell .rax, .jmp 1, .ret] fun c =>
    c.invs[1]?.any fun a => a.regVals .rcx != a.regVals .rsi &&
      checkSlack a (a.regVals .rcx) (a.regVals .rsi) 0

-- Each trip supplies a fresh upper bound for RSI. Retaining the previous
-- iteration's equally good dead witness would keep changing the loop head.
#guard accepts entry #[.movReg .w32 .rax .rdi, .cmpReg .w64 .rax .rsi,
  .jcc .ltU 6, .movReg .w32 .rax .rdx, .cmpReg .w64 .rax .rsi, .jcc .geU 3, .ret] fun c =>
    c.invs[3]?.any fun a =>
      checkSlack a (a.regVals .rsi) (a.regVals .rax) 0 &&
      a.diffs.all fun d => d.rhs < entry.nextVal || d.rhs == a.regVals .rax

-- The outer bound must survive the inner fixed point and both indexes widen.
private def nested : Array Insn := #[
  .movImm .w64 .rcx 0, .cmpReg .w64 .rcx .rsi, .jcc .geU 12,
  .movImm .w64 .rdx 0, .cmpReg .w64 .rdx .rsi, .jcc .geU 10,
  .loadMem .w64 .rax { cell with index := some .rdx }, .storeReg .w64 cell .rax,
  .incDec true .w64 .rdx, .jmp 4, .incDec true .w64 .rcx, .jmp 1, .ret]

#guard accepts (slice true) nested fun c =>
  !c.branchRens[9]!.isEmpty && !c.branchRens[11]!.isEmpty &&
  c.invs[6]?.any fun a => [Reg.rcx, .rdx].all fun r =>
    a.getInterval (a.regVals r) == Interval.full && checkSlack a (a.regVals r) (a.regVals .rsi) 1

#guard accepts entry #[.cmpImm .w64 .rcx 0, .jcc .eq 4,
  .movImm .w64 .rdx 0, .divU .w64 .rcx, .ret]

#guard accepts entry #[.cmpImm .w64 .rcx 0, .jcc .eq 5,
  .movImm .w64 .rax 42, .cqo .w64, .divS .w64 .rcx, .ret]

-- Restore both the slice and a callee-saved register after reusing their homes.
#guard accepts (slice true) #[.stackStore .rbx 0 true, .stackStore .rdi 0 true,
  .movImm .w64 .rdi 0, .movImm .w64 .rbx 12, .stackLoad .rdi 0 true,
  .stackLoad .rbx 0 true, .cmpReg .w64 .rcx .rsi, .jcc .geU 9, .loadMem .w64 .rax cell, .ret]

private def word : MemOp := { base := some .rsp, index := some .rcx, scale := 8 }

#guard accepts entry #[.adjRsp (-32), .stackZero 32, .movImm .w64 .rcx 3,
  .arrStore word (some .rax) 0, .arrLoad .w64 .rax word, .adjRsp 32, .ret]
  (arrays := [⟨-32, 32, 8⟩])

private def callerArg : CallerArg := ⟨⟨8, 16, .scalar⟩, false⟩

#guard accepts { entry with slots := [callerArg.slot], nextVal := 17 }
  #[.callerStackLoad .w64 .rax 0, .ret] (args := [callerArg]) (inspect := fun c =>
    c.invs[1]?.any fun a => a.regVals .rax == 16)

-- A private call returns a bounded scalar, clobbers the argument registers,
-- and leaves the saved registers alone.
#guard accepts (slice true) #[.adjRsp (-8),
  .callSafe "size" false [.sliceRegion .rdi .rsi 8 false] false (.atMost 31),
  .adjRsp 8, .ret] fun c =>
    c.invs[2]?.any fun a => Reg.saved.all (fun r => a.regVals r == r.toNat) &&
      a.regVals .rax != Reg.rax.toNat && a.regCaps .rdi == .scalar &&
      (a.getInterval (a.regVals .rax)).hi == 31

private def vec : VecMem := ⟨{ base := some .rdi }, .w128⟩

#guard accepts (slice true) #[.cmpImm .w64 .rsi 2, .jcc .ltU 5,
  .vecLoad false vec, .vecPure, .vecStore false vec, .ret]

#guard accepts { entry with liveRegs := [0] }
  #[.loadMem .w64 .rax { global := some 0 }, .ret]
  (globals := [⟨0, 8, false, 8, [], true⟩])

-- A rotated loop uses the latch's threshold when widening the array index.
#guard accepts entry #[.adjRsp (-32), .stackZero 32, .movImm .w64 .rcx 0,
  .arrLoad .w64 .rax word, .incDec true .w64 .rcx, .cmpImm .w64 .rcx 4,
  .jcc .ltU 3, .adjRsp 32, .ret] (arrays := [⟨-32, 32, 8⟩]) (inspect := fun c =>
    c.invs[3]?.any fun a => (a.getInterval (a.regVals .rcx)).hi == 3)

-- Both arms compute the same scale and sign extension with different IDs.
#guard accepts (slice true) #[.cmpReg .w64 .rcx .rsi, .jcc .geU 11,
  .cmpImm .w64 .rdx 0, .jcc .eq 7, .imulImm .w64 .rax .rcx 8,
  .movsxReg .w64 .w32 .r8 .rdx, .jmp 10, .movImm .w64 .r9 1,
  .imulImm .w64 .rax .rcx 8, .movsxReg .w64 .w32 .r8 .rdx,
  .loadMem .w64 .rdx { cell with index := some .rax, scale := 1 }, .ret] fun c =>
    c.invs[10]?.any fun a => a.sext32.contains (a.regVals .r8) &&
      a.scaledBy.any (fun p => p.scaled == a.regVals .rax && p.idx == a.regVals .rcx)

-- The two early branches reach the same join with distinct names. The
-- last input splits RAX and RCX. Both earlier hints must use the final IDs.
#guard accepts entry #[.cmpImm .w64 .rdx 0, .jcc .eq 7,
  .cmpImm .w64 .rdx 1, .jcc .eq 11,
  .movImm .w64 .rax 1, .movImm .w64 .rcx 2, .jmp 14,
  .movImm .w64 .rax 0, .movImm .w64 .rax 3, .movReg .w64 .rcx .rax, .jmp 14,
  .movImm .w64 .rcx 4, .movReg .w64 .rax .rcx, .jmp 14,
  .movImm .w64 .rdx 0, .divU .w64 .rcx, .ret] fun c =>
    c.invs[14]?.any fun a => a.regVals .rax != a.regVals .rcx &&
      [6, 10, 13].all fun pc => !c.branchRens[pc]!.isEmpty

-- Changing RAX on just one arm splits its entry ID. The corresponding
-- spill must get exactly the same new name and retain the nonzero bound.
#guard accepts entry #[.cmpImm .w64 .rax 0, .jcc .eq 4, .stackStore .rax 0 true,
  .jmp 6, .movImm .w64 .rax 2, .stackStore .rax 0 true, .stackLoad .rcx 0 true,
  .movImm .w64 .rdx 0, .divU .w64 .rcx, .ret] fun c =>
    c.invs[6]?.any fun a => a.slots.any fun s => s.vid == a.regVals .rax && s.vid >= 16

-- A below-argument result still refers to the old RSI after the call.
#guard accepts (slice true) #[.stackStore .rbx 0 true, .movReg .w64 .rbx .rdi,
  .callSafe "index" false [.sliceRegion .rdi .rsi 8 false] false (.below .rsi),
  .loadMem .w64 .rdx { cell with base := some .rbx, index := some .rax },
  .stackLoad .rbx 0 true, .ret]

-- The no-wrap difference and mask facts both survive an intervening join.
-- The masked access relies on count + index = length.
#guard accepts (slice true) #[.cmpReg .w64 .rcx .rsi, .jcc .geU 13,
  .movReg .w64 .rdx .rsi, .aluReg .sub .w64 .rdx .rcx,
  .cmpImm .w64 .rdx 8, .jcc .gtU 13, .movImm .w64 .rax (-1),
  .bzhi .w64 .r8 .rax .rdx, .kmovFromGpr .w64 .k1 .r8,
  .cmpImm .w64 .r9 0, .jcc .eq 12, .movImm .w64 .r9 1,
  .maskedMove true 8 0 .k1 false ⟨cell, .w512⟩, .ret] fun c =>
    c.invs[12]?.any fun a => !a.sums.isEmpty && a.maskPrefixes.any (·.k.isSome)

-- A redundant comparison must not replace the existing two-element bound
-- with zero on its impossible arm, even when both edges target the same PC.
#guard accepts (slice true) #[.cmpImm .w64 .rsi 2, .jcc .ltU 5,
  .cmpImm .w64 .rsi 0, .jcc .eq 4, .vecLoad false vec, .ret] fun c =>
    !c.fallRens[2]!.isEmpty && c.fallRens[0]!.isEmpty && c.branchRens[1]!.isEmpty

-- An impossible loop guard leaves a shadowed interval before exposeSlack and
-- splitCompared break structural equality with raw; both must prune first.
#guard accepts (slice true) #[
  .cmpImm .w64 .rsi 64, .jcc .ltU 13,
  .movReg .w64 .r9 .rsi, .aluImm .sub .w64 .r9 32, .aluReg .xor .w32 .r8 .r8,
  .aluReg .xor .w32 .rax .rax, .testReg .w64 .rax .rax, .jcc .eq 12,
  .cmpReg .w64 .r8 .r9, .jcc .geU 12,
  .cmpImm .w64 .rsi 1, .jcc .gtU 5,
  .ret, .ret]

-- Same shadowed interval before a non-cyclic splitCompared edge.
#guard accepts (slice true) #[
  .cmpImm .w64 .rsi 64, .jcc .ltU 7,
  .aluReg .xor .w32 .rax .rax, .testReg .w64 .rax .rax, .jcc .eq 7,
  .cmpImm .w64 .rsi 1, .jcc .ltU 7, .ret] fun c =>
    !c.fallRens[5]!.isEmpty

-- i < len - 7 proves i + 8 cannot wrap. The second guard supplies
-- the remaining eight bytes for the vector read.
private def bytes : AbsState :=
  { entry with liveRegs := [0], regCaps := fun r =>
      if r == .rdi then .sliceRegion 0 Reg.rsi.toNat 1 false else .scalar }

private def guardedVector (step : Int) : Array Insn := #[
  .cmpImm .w64 .rsi 16, .jcc .ltU 11,
  .movReg .w64 .rax .rsi, .aluImm .sub .w64 .rax 7,
  .cmpReg .w64 .rcx .rax, .jcc .geU 11,
  .movReg .w64 .rdx .rcx, .aluImm .add .w64 .rdx step,
  .cmpReg .w64 .rdx .rax, .jcc .geU 11,
  .vecLoad false ⟨{ base := some .rdi, index := some .rcx }, .w128⟩, .ret]

#guard accepts bytes (guardedVector 8)
#guard rejects bytes (guardedVector 7)
#guard rejects bytes (guardedVector 9)

-- The first incoming arm supplies an invalid sentinel. Once the second
-- arm reaches the join, the guard must narrow the actual index.
#guard accepts { entry with liveRegs := [0], regCaps := fun r =>
    if r == .rdi then .ptrRegion 0 64 false [] else .scalar } #[
  .movImm .w32 .rax (-1), .cmpImm .w64 .rcx 0, .jcc .eq 6,
  .nop, .nop, .movReg .w32 .rax .rdx,
  .cmpImm .w64 .rax 8, .jcc .geU 9,
  .loadMem .w64 .rcx { cell with index := some .rax }, .ret]

-- More writes than maxFacts should require only a small live set.
#guard accepts entry ((Array.replicate (maxFacts + 1) (.movImm .w64 .rax 1)).push .ret)
  fun c => c.invs.all fun a => a.intervals.length <= 32 && a.tnums.length <= 32

-- One past the end, missing nonzero guard, and a proven in-bounds but
-- unauthorized write must each fail the closed checker.
#guard rejects (slice true) #[.movReg .w64 .rcx .rsi, .loadMem .w64 .rax cell, .ret]
#guard rejects entry #[.movImm .w64 .rdx 0, .divU .w64 .rcx, .ret]
#guard rejects (slice false) update
#guard rejects entry #[.cqo .w64, .divS .w64 .rcx, .ret]
#guard rejects entry #[.jmp 2, .ret]
#guard rejects entry #[.nop]
#guard rejects entry #[.jmp 2, .unsafeOp, .ret]
#guard rejects entry #[.adjRsp (-8), .jmp 0]
#guard rejects entry #[.adjRsp (-32), .movImm .w64 .rcx 0, .arrLoad .w64 .rax word,
  .adjRsp 32, .ret] [⟨-32, 32, 8⟩]
#guard rejects entry #[.movImm .w64 .rbx 1, .ret]
#guard rejects entry #[]

end MallowCert.X86InferTest
