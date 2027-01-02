import MallowCert.X86.Simd

/-! Instruction checker, invariant reconstruction and the common preservation rule. -/
namespace MallowCert

/-- Pure per-target renaming witness for multi-way jump tables.
    Untrusted: `subsumes_sound` holds for any renaming list. -/
private def tableRen (pinned : Nat) (src tgt : AbsState) : List (ValId × ValId) := Id.run do
  let lenIds : RegCap → List ValId := fun | .sliceRegion _ n .. => [n] | _ => []
  let flagIds : FlagFact → List ValId := fun
    | .cmpVals _ x y => [x, y]
    | .cmpImm _ x _ | .testSelf _ x => [x]
    | .none => []
  let mut ren := []
  for r in Reg.all do
    ren := (tgt.regVals r, src.regVals r) :: ren
    ren := (lenIds (tgt.regCaps r)).zip (lenIds (src.regCaps r)) ++ ren
  for t in tgt.slots do
    if let some s := src.slots.find? (·.off == t.off) then
      ren := (t.vid, s.vid) :: (lenIds t.cap).zip (lenIds s.cap) ++ ren
  ren := ren ++ (flagIds tgt.flags).zip (flagIds src.flags)
  return (ren.filter fun (x, y) => x != y && x ≥ pinned).eraseDups

/-- Check a single instruction at `pc` against the certificate `cert`. -/
def checkInsn (prog : Array Insn) (cert : Certificate) (pc : Nat) (ins : Insn) : Bool :=
  match cert.invs[pc]? with
  | none => false
  | some abs =>
      if !abs.wf then false
      else if !ins.validWidths then false
      else if !ins.stackSafe then false
      else
        let fallRen := cert.fallRens.getD pc []
        let brRen := cert.branchRens.getD pc []
        let checkNext (targetPc : Nat) (post : AbsState) (ren : List (ValId × ValId)) : Bool :=
          match cert.invs[targetPc]? with
          | none => false
          | some tgt => decide (targetPc < prog.size) && subsumes post tgt ren
        match ins with
        | .assertFact f => checkAssertFact abs f && checkNext (pc + 1) abs fallRen
        | .nop => checkNext (pc + 1) abs fallRen
        | .movReg w dst src =>
            if dst == .rsp then false
            else
              let post :=
                if w == .w64 then abs.copyReg dst (abs.regVals src) (abs.regCaps src)
                else
                  let iv := (abs.getInterval (abs.regVals src)).truncateBits w
                  let tn := (abs.getTnum (abs.regVals src)).truncateBits w
                  truncPost abs w src (abs.writeFresh dst iv tn (abs.regCaps src).derived true)
              checkNext (pc + 1) post fallRen
        | .movImm w dst imm =>
            if dst == .rsp then false
            else
              let v := BitVec.ofInt 64 imm
              let iv := (Interval.singleton v).truncateBits w
              let tn := (Tnum.const v).truncateBits w
              let post := abs.writeFresh dst iv tn .scalar true
              checkNext (pc + 1) post fallRen
        | .movzxReg dstW srcW dst src =>
            if dst == .rsp then false
            else
              checkNext (pc + 1) (abs.writeFresh dst (movzxRegIv abs dstW srcW src) (movzxRegTnum abs dstW srcW src) (abs.regCaps src).derived true) fallRen
        | .movzxMem dstW dst memOp =>
            if dst == .rsp then false
            else if !checkMemAccess cert.maxRid cert.globals abs memOp false then false
            else
              checkNext (pc + 1) (abs.writeFresh dst (movzxMemIv dstW memOp.width) (movzxMemTnum dstW memOp.width) .scalar true) fallRen
        | .movsxReg dstW srcW dst src =>
            if dst == .rsp then false
            else checkNext (pc + 1) (movsxPost abs dstW srcW dst src) fallRen
        | .movsxMem dstW dst memOp =>
            if dst == .rsp then false
            else if !checkMemAccess cert.maxRid cert.globals abs memOp false then false
            else
              let iv := if dstW == .w32 then Interval.u32Any else Interval.full
              let tn := if dstW == .w32 then Tnum.u32Any else Tnum.unknown
              checkNext (pc + 1) (abs.writeFresh dst iv tn .scalar true) fallRen
        | .cmovReg cond w dst src =>
            if dst == .rsp then false
            else
              let ivDst := (refineCond abs cond false).getInterval (abs.regVals dst)
              let ivSrc := (refineCond abs cond true).getInterval (abs.regVals src)
              let iv := (ivDst.join ivSrc).truncateBits w
              let tn := (((refineCond abs cond false).getTnum (abs.regVals dst)).join ((refineCond abs cond true).getTnum (abs.regVals src))).truncateBits w
              let base := abs.writeFresh dst iv tn ((abs.regCaps dst).derived (abs.regCaps src)) true
              checkNext (pc + 1) (cmovPost abs w cond dst src base) fallRen
        | .loadMem w dst memOp =>
            if dst == .rsp then false
            else if !checkMemAccess cert.maxRid cert.globals abs memOp false then false
            else
              let iv := if w == .w32 then Interval.u32Any else Interval.full
              let tn := if w == .w32 then Tnum.u32Any else Tnum.unknown
              checkNext (pc + 1) (abs.writeFresh dst iv tn .scalar true) fallRen
        | .storeReg _ memOp src =>
            if !checkMemAccess cert.maxRid cert.globals abs memOp true then false
            else abs.regCaps src == .scalar && checkNext (pc + 1) abs fallRen
        | .storeImm _ memOp _ =>
            if !checkMemAccess cert.maxRid cert.globals abs memOp true then false
            else checkNext (pc + 1) abs fallRen
        | .lea w dst memOp =>
            if dst == .rsp then false
            else
              let cap := leaCap cert.globals abs w memOp
              let iv := if w == .w32 then Interval.u32Any else Interval.full
              let tn := if w == .w32 then Tnum.u32Any else Tnum.unknown
              checkNext (pc + 1) (abs.writeFresh dst iv tn cap true) fallRen
        | .aluReg op w dst src =>
            if dst == .rsp then false
            else checkNext (pc + 1) (stepAluRegAbs abs op w dst src) fallRen
        | .aluImm op w dst imm =>
            if dst == .rsp then false
            else checkNext (pc + 1) (stepAluImmAbs abs op w dst imm) fallRen
        | .imulReg w dst src =>
            if dst == .rsp then false
            else
              let iv := if w == .w32 then Interval.u32Any else Interval.full
              let tn := if w == .w32 then Tnum.u32Any else Tnum.unknown
              checkNext (pc + 1) (abs.writeFresh dst iv tn ((abs.regCaps dst).derived (abs.regCaps src)) false) fallRen
        | .imulImm w dst src imm =>
            if dst == .rsp then false
            else
              let iv := (abs.getInterval (abs.regVals src)).mulConstBits (BitVec.ofInt 64 imm) w
              let tn := if w == .w32 then Tnum.u32Any else Tnum.unknown
              let base := abs.writeFresh dst iv tn (abs.regCaps src).derived false
              let post := if w == .w64 then recordScale abs base src (BitVec.ofInt 64 imm).toNat else base
              checkNext (pc + 1) post fallRen
        | .incDec isInc w dst =>
            if dst == .rsp then false
            else
              let op := if isInc then AluOp.add else AluOp.sub
              checkNext (pc + 1) (stepAluImmAbs abs op w dst 1) fallRen
        | .cmpMem _ memOp _ =>
            if !checkMemAccess cert.maxRid cert.globals abs memOp false then false
            else checkNext (pc + 1) { abs with flags := .none } fallRen
        | .setcc d _ =>
            d != .rsp && checkNext (pc+1) (abs.writeFresh d (.range 0 1) .unknown .scalar true) fallRen
        | .adcReg _ _ d r =>
            d != .rsp && checkNext (pc+1) (abs.writeFresh d .full .unknown
              ((abs.regCaps d).derived (abs.regCaps r)) false) fallRen
        | .rotateCL _ w dst =>
            if dst == .rsp then false
            else checkNext (pc+1) (abs.writeFresh dst (aluRegIv w)
              (if w == .w32 then Tnum.u32Any else Tnum.unknown) ((abs.regCaps dst).derived (abs.regCaps .rcx)) false) fallRen
        | .mul _ src => checkNext (pc+1) (abs.writePair .rax .rdx src) fallRen
        | .xchg _ l r => checkNext (pc+1) (abs.writePair l r r) fallRen
        | .neg _ dst | .unary64 dst _ =>
            if dst == .rsp then false
            else checkNext (pc+1) (abs.writeFresh dst Interval.full Tnum.unknown (abs.regCaps dst).derived false) fallRen
        | .cmpReg w lhs rhs =>
            let post := { abs with flags := .cmpVals w (abs.regVals lhs) (abs.regVals rhs) }
            checkNext (pc + 1) post fallRen
        | .cmpImm w lhs imm =>
            let post := { abs with flags := .cmpImm w (abs.regVals lhs) (BitVec.ofInt 64 imm) }
            checkNext (pc + 1) post fallRen
        | .testReg w lhs rhs =>
            let fl := if lhs == rhs then FlagFact.cmpImm w (abs.regVals lhs) 0#64 else .none
            checkNext (pc + 1) { abs with flags := fl } fallRen
        | .cqo w =>
            if w != .w32 && w != .w64 then false
            else
              let iv := if w == .w32 then Interval.u32Any else Interval.full
              let tn := if w == .w32 then Tnum.u32Any else Tnum.unknown
              let post := { abs.writeFresh .rdx iv tn .scalar true with rdxSignExt := some w }
              checkNext (pc + 1) post fallRen
        | .divU w divisor =>
            let vDiv := abs.regVals divisor
            let vRdx := abs.regVals .rdx
            let ivDiv := abs.getInterval vDiv
            let tnDiv := abs.getTnum vDiv
            let ivRdx := abs.getInterval vRdx
            let safe : Bool :=
              match w with
              | .w64 =>
                  (ivDiv.lo ≥ 1#64 || tnDiv.isNonZero) &&
                  (ivRdx.hi < ivDiv.lo || ivRdx.hi == 0#64 || proveDiffLe vRdx vDiv 1 abs.diffs)
              | .w32 =>
                  ivDiv.fitsInBits .w32 && ivRdx.fitsInBits .w32 &&
                  (ivDiv.lo ≥ 1#64 || tnDiv.isNonZero) &&
                  (ivRdx.hi < ivDiv.lo || ivRdx.hi == 0#64 || proveDiffLe vRdx vDiv 1 abs.diffs)
              | _ => false
            if !safe then false
            else
              let iv := if w == .w32 then Interval.u32Any else Interval.full
              let tn := if w == .w32 then Tnum.u32Any else Tnum.unknown
              let post1 := abs.writeFresh .rax iv tn (abs.divCap divisor) false
              let post2 := post1.writeFresh .rdx iv tn (abs.divCap divisor) false
              checkNext (pc + 1) (remPost abs post2 divisor) fallRen
        | .divS w divisor =>
            if !abs.divSignedSafe w divisor then false
            else
              let iv := if w == .w32 then Interval.u32Any else Interval.full
              let tn := if w == .w32 then Tnum.u32Any else Tnum.unknown
              let post1 := abs.writeFresh .rax iv tn (abs.divCap divisor) false
              let post2 := post1.writeFresh .rdx iv tn (abs.divCap divisor) false
              checkNext (pc + 1) post2 fallRen
        | .jmp target =>
            checkNext target abs brRen
        | .jcc cond target =>
            let postTaken := refineCond abs cond true
            let postFall  := refineCond abs cond false
            checkNext target postTaken brRen && checkNext (pc + 1) postFall fallRen
        | .jmpTable idx scratch base defaultPc targets =>
            let post := abs.writeScalars scratch base
            let pinned := (cert.invs[0]?.map (·.nextVal)).getD 0
            let checkTgt (t : Nat) : Bool :=
              match cert.invs[t]? with
              | none => false
              | some tgt => decide (t < prog.size) && subsumes post tgt (tableRen pinned post tgt)
            idx != .rsp && scratch != .rsp && base != .rsp &&
            idx != scratch && idx != base && scratch != base &&
            decide (0 < targets.size ∧ targets.size ≤ 4096) &&
            checkTgt defaultPc && targets.toList.all checkTgt
        | .stackStore r disp push =>
            let sp := if push then abs.spDelta - 8 else abs.spDelta
            let addr := sp + disp
            if disp < 0 || disp % 8 != 0 || addr + 8 > 0 then false else
            let slots := ⟨addr, abs.regVals r, abs.regCaps r⟩ :: abs.slots.filter (·.off != addr)
            checkNext (pc+1) { abs with spDelta := sp, initBytes := if push then 0 else abs.initBytes, slots } fallRen
        | .stackLoad r disp pop =>
            let addr := abs.spDelta + disp
            let sp := if pop then abs.spDelta + 8 else abs.spDelta
            if invalidStackLoad r disp addr pop then false else
            (decide (addr + 8 ≤ 0) || cert.callerArgs.any (·.slot.off == addr)) &&
            match abs.slots.find? (·.off == addr) with
            | none => false
            | some p =>
              checkNext (pc+1) { abs.copyReg r p.vid p.cap with
                spDelta := sp, initBytes := if pop then 0 else abs.initBytes, slots := abs.slots.filter (fun q => sp ≤ q.off) } fallRen
        | .callerStackLoad w dst off =>
            let addr : Int := 8 + off.toNat
            if invalidStackLoad dst (addr - abs.spDelta) addr false then false else
            cert.callerArgs.any (·.slot.off == addr) &&
            match abs.slots.find? (·.off == addr) with
            | none => false
            | some p =>
              -- A full load retains the caller's value ID (notably slice lengths).
              -- Truncation needs a fresh value and cannot preserve a pointer.
              let post := if w == .w64 then abs.copyReg dst p.vid p.cap else
                abs.writeFresh dst (aluRegIv w)
                  (if w == .w32 then Tnum.u32Any else Tnum.unknown) p.cap.derived true
              checkNext (pc+1) post fallRen
        | .arrLoad w dst m =>
            dst != .rsp && checkArray (initializedArrays cert.arrays abs) abs m &&
            checkNext (pc+1) (abs.writeFresh dst (movzxMemIv w m.width) (movzxMemTnum w m.width)) fallRen
        | .arrStore m src _ =>
            src.all (fun r => abs.regCaps r == .scalar) &&
            checkArray cert.arrays abs m && checkNext (pc+1) abs fallRen
        | .stackZero n =>
            decide (0 < n ∧ n ≤ 4096 ∧ n % 8 = 0 ∧ abs.spDelta + n ≤ 0) &&
            abs.slots.all (fun q => decide (q.off + 8 ≤ abs.spDelta ∨ abs.spDelta + n ≤ q.off)) &&
            checkNext (pc+1) { abs.writeFresh .r11 Interval.full Tnum.unknown .scalar false with initBytes := n } fallRen
        | .adjRsp delta =>
            let sp := abs.spDelta + delta
            checkNext (pc+1) { abs with spDelta := sp, initBytes := 0, flags := .none, slots := abs.slots.filter (fun q => max sp abs.spDelta ≤ q.off) } fallRen
        | .bswap w dst =>
            dst != .rsp && (w == .w32 || w == .w64) &&
              checkNext (pc+1) (abs.writeFresh dst (aluRegIv w)
                (if w == .w32 then Tnum.u32Any else Tnum.unknown) (abs.regCaps dst).derived true) fallRen
        | .count op dst src =>
            dst != .rsp && (src.width == .w32 || src.width == .w64) &&
              checkScalar cert.maxRid cert.globals abs src && (!op.isScan || scanNonZero abs src) &&
              checkNext (pc+1) (abs.writeFresh dst (countInterval op src.width) Tnum.u8Any .scalar false) fallRen
        | .crc32 dst src =>
            dst != .rsp && checkScalar cert.maxRid cert.globals abs src &&
              checkNext (pc+1) (abs.writeFresh dst Interval.u32Any Tnum.u32Any .scalar true) fallRen
        | .aluMem _ dst m =>
            dst != .rsp && checkScalar cert.maxRid cert.globals abs (.mem m) &&
              checkNext (pc+1) (abs.writeFresh dst (aluRegIv m.width)
                (if m.width == .w32 then Tnum.u32Any else Tnum.unknown) (abs.regCaps dst).derived false) fallRen
        | .ucomis .. => checkNext (pc+1) { abs with flags := .none } fallRen
        | .vecPure => checkNext (pc+1) abs fallRen
        | .gprToVec src =>
            src != .rsp && abs.regCaps src == .scalar && checkNext (pc+1) abs fallRen
        | .vecLoad aligned m =>
            checkVecAccess cert.maxRid cert.globals abs false aligned m &&
              checkNext (pc+1) abs fallRen
        | .vecStore aligned m =>
            checkVecAccess cert.maxRid cert.globals abs true aligned m &&
              checkNext (pc+1) (vecStorePost abs m) fallRen
        | .vecPtest aligned m =>
            m.all (checkVecAccess cert.maxRid cert.globals abs false aligned) &&
              checkNext (pc+1) { abs with flags := .none } fallRen
        | .vecToGpr dst w bits =>
            dst != .rsp && (w == .w32 || w == .w64) && decide (bits.bits ≤ w.bits) &&
              checkNext (pc+1) (abs.writeFresh dst (movzxMemIv w bits) (movzxMemTnum w bits) .scalar true) fallRen
        | .bzhi w d r c =>
            d != .rsp && checkNext (pc+1) (bzhiPost abs w d r c) fallRen
        | .kmovFromGpr w k r => checkNext (pc+1) (kmovPost abs w k r) fallRen
        | .kmovToGpr w dst _ =>
            let dstW := if w == .w64 then Width.w64 else .w32
            dst != .rsp &&
              checkNext (pc+1) (abs.writeFresh dst (movzxMemIv dstW w.width) (movzxMemTnum dstW w.width) .scalar true) fallRen
        | .maskAlu _ _ dst _ _ | .vecToMask dst => checkNext (pc+1) (clearMask abs dst) fallRen
        | .maskedMove wr lane _ k _ m =>
            checkMasked abs wr lane k m && checkNext (pc+1) abs fallRen
        | .shrx w dst src count =>
            let k := abs.getInterval (abs.regVals count)
            let iv := if k.lo == k.hi then (abs.getInterval (abs.regVals src)).shrConstBits k.lo w
                      else aluRegIv w
            dst != .rsp && (w == .w32 || w == .w64) &&
              checkNext (pc+1) (abs.writeFresh dst iv
                (if w == .w32 then Tnum.u32Any else Tnum.unknown) ((abs.regCaps src).derived (abs.regCaps count)) true) fallRen
        | .shlx w dst src count =>
            let k := abs.getInterval (abs.regVals count)
            let iv := if k.lo == k.hi then (abs.getInterval (abs.regVals src)).shlConstBits k.lo w
                      else aluRegIv w
            dst != .rsp && (w == .w32 || w == .w64) &&
              checkNext (pc+1) (abs.writeFresh dst iv
                (if w == .w32 then Tnum.u32Any else Tnum.unknown) ((abs.regCaps src).derived (abs.regCaps count)) true) fallRen
        | .sarx w dst src count =>
            dst != .rsp && (w == .w32 || w == .w64) &&
              checkNext (pc+1) (abs.writeFresh dst (aluRegIv w)
                (if w == .w32 then Tnum.u32Any else Tnum.unknown) ((abs.regCaps src).derived (abs.regCaps count)) true) fallRen
        | .callSafe _ io argChecks _ bound =>
            if !(argChecks.all (checkCallArg cert.maxRid abs)) then false
            else
              let clobberPost :=
                Reg.all.foldl (fun st r =>
                  if bound.clobbers r then st.writeFresh r Interval.full Tnum.unknown .scalar false
                  else st) { abs with maskPrefixes := [], flags := .none, rdxSignExt := none, liveRegs := callLive abs io argChecks, pending := callPending abs io argChecks }
              checkNext (pc + 1) (returnPost abs clobberPost bound) fallRen
        | .tailCallTable idx scratch base _ targets _ argChecks =>
            idx != .rsp && scratch != .rsp && base != .rsp &&
            idx != scratch && idx != base && scratch != base &&
            (scratch == .rax || scratch == .r10 || scratch == .r11) &&
            (base == .rax || base == .r10 || base == .r11) &&
            !targets.isEmpty && targets.size ≤ 4096 &&
            abs.regCaps idx == .scalar &&
            abs.spDelta == 0 && Reg.saved.all (fun r => abs.regVals r == r.toNat) &&
            argChecks.all (checkCallArg cert.maxRid abs)
        | .ioSubmit r =>
            let ridOpt : Option RegionId :=
              match abs.regCaps r with
              -- Ownership changes require a unique base, even for empty buffers.
              | .ptrRegion rid _ true _ | .sliceRegion rid _ _ true _ => some rid
              | _ => none
            match ridOpt with
            | none => false
            | some rid =>
                if !abs.liveRegs.contains rid then false
                else
                  let post := { abs with liveRegs := abs.liveRegs.filter (· != rid), pending := rid :: abs.pending }
                  checkNext (pc + 1) post fallRen
        | .ioReclaim r =>
            let ridOpt : Option RegionId :=
              match abs.regCaps r with
              -- Ownership changes require a unique base, even for empty buffers.
              | .ptrRegion rid _ true _ | .sliceRegion rid _ _ true _ => some rid
              | _ => none
            match ridOpt with
            | none => false
            | some rid =>
                if !abs.pending.contains rid then false else
                let post := { abs with liveRegs := rid :: abs.liveRegs, pending := abs.pending.filter (· != rid) }
                checkNext (pc + 1) post fallRen
        | .trap => true
        | .ret => abs.spDelta == 0 && Reg.saved.all (fun r => abs.regVals r == r.toNat)
        | .unsafeOp => false

/-- A sparse certificate can omit thousands of consecutive states. Keep the
    current register tables so each single-register write copies two small
    arrays instead of evaluating all 32 map entries again. -/
private structure RegTables where
  vals : Array ValId
  caps : Array RegCap

private def RegTables.read (a : AbsState) : RegTables :=
  ⟨Reg.all.toArray.map a.regVals, Reg.all.toArray.map a.regCaps⟩

private def RegTables.install (t : RegTables) (a : AbsState) : AbsState :=
  { a with regVals := fun r => t.vals.getD r.toNat 0, regCaps := fun r => t.caps.getD r.toNat .scalar }

def AbsState.flatten (a : AbsState) : AbsState := (RegTables.read a).install a

theorem AbsState.flatten_eq (a : AbsState) : a.flatten = a := by
  cases a
  simp only [AbsState.flatten, RegTables.read, RegTables.install, AbsState.mk.injEq, and_self, and_true]
  constructor <;> funext r <;> cases r <;> simp [Reg.toNat, Reg.all]

/-- Untrusted transfer state shared by sparse expansion and inference.
    Start with just the state whenever the register maps change externally. -/
structure Expanded where
  state : AbsState
  tables : Option RegTables := none

private def refresh (post : AbsState) : Option Expanded :=
  let t := RegTables.read post
  some ⟨t.install post, some t⟩

private def Expanded.write (prev : Expanded) (dst : Reg) (post : AbsState) : Option Expanded :=
  match prev.tables with
  | none => refresh post
  | some t =>
    let t' : RegTables := ⟨t.vals.setIfInBounds dst.toNat (post.regVals dst),
      t.caps.setIfInBounds dst.toNat (post.regCaps dst)⟩
    some ⟨t'.install post, some t'⟩

/-- The state after falling through `ins`, or none if it cannot fall through.
    Sparse expansion and inference both propose invariants this way.
    checkInsn independently checks each against its own postcondition. -/
private def fallPost (globals : List GlobalSpec) (prev : Expanded) (ins : Insn) : Option Expanded :=
  let abs := prev.state
  let keep (post : AbsState) := some { prev with state := post }
  let write := prev.write
  let wordIv (w : Width) := if w == .w32 then Interval.u32Any else Interval.full
  let wordTn (w : Width) := if w == .w32 then Tnum.u32Any else Tnum.unknown
  let word (w : Width) (dst : Reg) (cap : RegCap) (keep : Bool) :=
    abs.writeFresh dst (wordIv w) (wordTn w) cap keep
  let shift (w : Width) (dst src count : Reg) (iv : Interval) :=
    abs.writeFresh dst iv (wordTn w) ((abs.regCaps src).derived (abs.regCaps count)) true
  let owned (r : Reg) : Option RegionId :=
    match abs.regCaps r with
    | .ptrRegion rid _ true _ | .sliceRegion rid _ _ true _ => some rid
    | _ => none
  match ins with
  | .assertFact _ | .nop | .storeReg .. | .storeImm .. | .arrStore .. | .vecPure | .gprToVec _
  | .vecLoad .. | .maskedMove .. => some prev
  | .movReg w dst src =>
      if w == .w64 then write dst (abs.copyReg dst (abs.regVals src) (abs.regCaps src))
      else write dst <| truncPost abs w src <| abs.writeFresh dst
        ((abs.getInterval (abs.regVals src)).truncateBits w)
        ((abs.getTnum (abs.regVals src)).truncateBits w) (abs.regCaps src).derived true
  | .movImm w dst imm =>
      let v := BitVec.ofInt 64 imm
      write dst (abs.writeFresh dst ((Interval.singleton v).truncateBits w) ((Tnum.const v).truncateBits w) .scalar true)
  | .movzxReg dstW srcW dst src =>
      write dst (abs.writeFresh dst (movzxRegIv abs dstW srcW src) (movzxRegTnum abs dstW srcW src) (abs.regCaps src).derived true)
  | .movzxMem dstW dst m => write dst (abs.writeFresh dst (movzxMemIv dstW m.width) (movzxMemTnum dstW m.width) .scalar true)
  | .movsxReg dstW srcW dst src => write dst (movsxPost abs dstW srcW dst src)
  | .movsxMem w dst _ | .loadMem w dst _ => write dst (word w dst .scalar true)
  | .cmovReg cond w dst src =>
      let f := refineCond abs cond false
      let t := refineCond abs cond true
      let iv := ((f.getInterval (abs.regVals dst)).join (t.getInterval (abs.regVals src))).truncateBits w
      let tn := ((f.getTnum (abs.regVals dst)).join (t.getTnum (abs.regVals src))).truncateBits w
      write dst (cmovPost abs w cond dst src
        (abs.writeFresh dst iv tn ((abs.regCaps dst).derived (abs.regCaps src)) true))
  | .lea w dst m => write dst (word w dst (leaCap globals abs w m) true)
  | .aluReg op w dst src => write dst (stepAluRegAbs abs op w dst src)
  | .aluImm op w dst imm => write dst (stepAluImmAbs abs op w dst imm)
  | .imulReg w dst src => write dst (word w dst ((abs.regCaps dst).derived (abs.regCaps src)) false)
  | .imulImm w dst src imm =>
      let k := BitVec.ofInt 64 imm
      let base := abs.writeFresh dst ((abs.getInterval (abs.regVals src)).mulConstBits k w) (wordTn w)
        (abs.regCaps src).derived false
      write dst (if w == .w64 then recordScale abs base src k.toNat else base)
  | .incDec isInc w dst => write dst (stepAluImmAbs abs (if isInc then .add else .sub) w dst 1)
  | .cmpMem .. | .ucomis .. | .vecPtest .. => keep { abs with flags := .none }
  | .rotateCL _ w dst => write dst (abs.writeFresh dst (aluRegIv w) (wordTn w)
      ((abs.regCaps dst).derived (abs.regCaps .rcx)) false)
  | .mul _ src => refresh (abs.writePair .rax .rdx src)
  | .xchg _ l r => refresh (abs.writePair l r r)
  | .neg _ dst | .unary64 dst _ =>
      write dst (abs.writeFresh dst Interval.full Tnum.unknown (abs.regCaps dst).derived false)
  | .cmpReg w lhs rhs => keep { abs with flags := .cmpVals w (abs.regVals lhs) (abs.regVals rhs) }
  | .cmpImm w lhs imm => keep { abs with flags := .cmpImm w (abs.regVals lhs) (BitVec.ofInt 64 imm) }
  | .testReg w lhs rhs =>
      keep { abs with flags := if lhs == rhs then FlagFact.cmpImm w (abs.regVals lhs) 0#64 else .none }
  | .cqo w => write .rdx { word w .rdx .scalar true with rdxSignExt := some w }
  | .divU w d | .divS w d =>
      let post := (word w .rax (abs.divCap d) false).writeFresh .rdx (wordIv w) (wordTn w) (abs.divCap d) false
      refresh (if let .divU .. := ins then remPost abs post d else post)
  | .jcc cond _ => refresh (refineCond abs cond false)
  | .stackStore r disp push =>
      let sp := if push then abs.spDelta - 8 else abs.spDelta
      let addr := sp + disp
      let slots := ⟨addr, abs.regVals r, abs.regCaps r⟩ :: abs.slots.filter (·.off != addr)
      keep { abs with spDelta := sp, initBytes := if push then 0 else abs.initBytes, slots }
  | .stackLoad r disp pop => do
      let sp := if pop then abs.spDelta + 8 else abs.spDelta
      let p ← abs.slots.find? (·.off == abs.spDelta + disp)
      write r { abs.copyReg r p.vid p.cap with
        spDelta := sp, initBytes := if pop then 0 else abs.initBytes, slots := abs.slots.filter (fun q => sp ≤ q.off) }
  | .callerStackLoad w dst off => do
      let addr : Int := 8 + off.toNat
      let p ← abs.slots.find? (·.off == addr)
      write dst <| if w == .w64 then abs.copyReg dst p.vid p.cap
        else abs.writeFresh dst (aluRegIv w) (wordTn w) p.cap.derived true
  | .arrLoad w dst m => write dst (abs.writeFresh dst (movzxMemIv w m.width) (movzxMemTnum w m.width))
  | .stackZero n => write .r11 { abs.writeFresh .r11 Interval.full Tnum.unknown .scalar false with initBytes := n }
  | .adjRsp delta =>
      let sp := abs.spDelta + delta
      keep { abs with spDelta := sp, initBytes := 0, flags := .none, slots := abs.slots.filter (fun q => max sp abs.spDelta ≤ q.off) }
  | .bswap w dst => write dst (abs.writeFresh dst (aluRegIv w) (wordTn w) (abs.regCaps dst).derived true)
  | .count op dst src => write dst (abs.writeFresh dst (countInterval op src.width) Tnum.u8Any .scalar false)
  | .crc32 dst _ => write dst (abs.writeFresh dst Interval.u32Any Tnum.u32Any .scalar true)
  | .aluMem _ dst m => write dst (abs.writeFresh dst (aluRegIv m.width) (wordTn m.width) (abs.regCaps dst).derived false)
  | .vecStore _ m => keep (vecStorePost abs m)
  | .vecToGpr dst w bits => write dst (abs.writeFresh dst (movzxMemIv w bits) (movzxMemTnum w bits) .scalar true)
  | .bzhi w d r c => write d (bzhiPost abs w d r c)
  | .kmovFromGpr w k r => keep (kmovPost abs w k r)
  | .kmovToGpr w dst _ =>
      let dstW := if w == .w64 then Width.w64 else .w32
      write dst (abs.writeFresh dst (movzxMemIv dstW w.width) (movzxMemTnum dstW w.width) .scalar true)
  | .maskAlu _ _ dst _ _ | .vecToMask dst => keep (clearMask abs dst)
  | .shrx w dst src count =>
      let k := abs.getInterval (abs.regVals count)
      write dst (shift w dst src count (if k.lo == k.hi then (abs.getInterval (abs.regVals src)).shrConstBits k.lo w else aluRegIv w))
  | .shlx w dst src count =>
      let k := abs.getInterval (abs.regVals count)
      write dst (shift w dst src count (if k.lo == k.hi then (abs.getInterval (abs.regVals src)).shlConstBits k.lo w else aluRegIv w))
  | .sarx w dst src count => write dst (shift w dst src count (aluRegIv w))
  | .callSafe _ io args _ bound =>
      refresh <| returnPost abs (Reg.all.foldl (fun st r =>
        if bound.clobbers r then st.writeFresh r Interval.full Tnum.unknown .scalar false else st)
        { abs with maskPrefixes := [], flags := .none, rdxSignExt := none, liveRegs := callLive abs io args, pending := callPending abs io args }) bound
  | .ioSubmit r => do
      let rid ← owned r
      keep { abs with liveRegs := abs.liveRegs.filter (· != rid), pending := rid :: abs.pending }
  | .ioReclaim r => do
      let rid ← owned r
      keep { abs with liveRegs := rid :: abs.liveRegs, pending := abs.pending.filter (· != rid) }
  | .setcc d _ => write d (abs.writeFresh d (.range 0 1) .unknown .scalar true)
  | .adcReg _ _ d r => write d (abs.writeFresh d .full .unknown ((abs.regCaps d).derived (abs.regCaps r)) false)
  | .jmp _ | .jmpTable .. | .tailCallTable .. | .trap | .ret | .unsafeOp => none

/-- Advance one instruction while retaining the register cache. -/
def Expanded.fallStep (prev : Expanded) (globals : List GlobalSpec) (ins : Insn) : Option Expanded :=
  fallPost globals prev ins

def maxFacts : Nat := 4096

def AbsState.bounded (a : AbsState) : Bool :=
  a.intervals.length ≤ maxFacts && a.tnums.length ≤ maxFacts && a.diffs.length ≤ maxFacts &&
  a.sums.length ≤ maxFacts && a.scaledBy.length ≤ maxFacts && a.maskPrefixes.length ≤ maxFacts &&
  a.sext32.length ≤ maxFacts && a.slots.length ≤ maxFacts

/-- Rebuild the dense invariant array from a sparse one. A missing entry is
    the fall-through postcondition of the previous PC. This fails if there is
    none, or if the facts outgrow the limit on explicit states. -/
def expandInvs (globals : List GlobalSpec) (prog : Array Insn)
    (sparse : Array (Option AbsState)) : Option (Array AbsState) := do
  let mut invs := Array.emptyWithCapacity sparse.size
  let mut prev : Option Expanded := none
  for a in sparse, pc in [0:sparse.size] do
    let next ← match a with
      | some a => pure { state := a }
      | none => do
        let post ← fallPost globals (← prev) (← prog[pc - 1]?)
        guard post.state.bounded
        pure post
    invs := invs.push next.state
    prev := some next
  return invs

/-- Check a single procedure. Module.lean separately verifies its incoming and outgoing contracts.
    Also enforces the 4096-byte (1 OS guard page) stack frame budget at every PC (`-4096 ≤ spDelta ≤ 0`). -/
def certifyProgram (prog : Array Insn) (cert : Certificate) : Bool :=
  decide (prog.size > 0) &&
  decide (cert.invs.size == prog.size) &&
  (List.range prog.size).all (fun pc =>
    match prog[pc]?, cert.invs[pc]? with
    | some ins, some abs =>
        decide (-4096 ≤ abs.spDelta ∧ abs.spDelta ≤ 0) && checkInsn prog cert pc ins
    | _, _ => false)

/-- Every certified register store outside qword spills and every GPR-to-vector move
    reads a scalar in the invariant at that instruction. -/
theorem certifyProgram_scalar_source {prog : Array Insn} {cert : Certificate}
    (h : certifyProgram prog cert = true) {pc : Nat} {a : AbsState} {src : Reg}
    (hp : pc < prog.size) (ha : cert.invs[pc]? = some a)
    (hi : (∃ w m, prog[pc] = .storeReg w m src) ∨ prog[pc] = .gprToVec src ∨
        (∃ m imm, prog[pc] = .arrStore m (some src) imm)) :
    a.regCaps src = .scalar := by
  have hc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 pc (List.mem_range.mpr hp)
  rw [Array.getElem?_eq_getElem hp, ha] at hc
  have chk : checkInsn prog cert pc prog[pc] = true := (Bool.and_eq_true_iff.mp hc).2
  have scalar : (a.regCaps src == .scalar) = true := by
    by_cases hs : (a.regCaps src == .scalar) = true
    · exact hs
    · rcases hi with ⟨w, m, hi⟩ | hi | ⟨m, imm, hi⟩ <;> simp [hi, checkInsn, ha, hs] at chk
  cases hr : a.regCaps src <;> rw [hr] at scalar <;> first | rfl | cases scalar

/-- Proof dispatch only. Each family proves the same preservation rule independently. -/
inductive StepFamily where
  | data | scalar | effects

def Insn.stepFamily : Insn → StepFamily
  | .assertFact .. | .nop | .movReg .. | .movImm .. | .movzxReg ..
  | .movzxMem .. | .movsxReg .. | .movsxMem .. | .cmovReg .. | .loadMem ..
  | .storeReg .. | .storeImm .. | .lea .. | .stackStore .. | .stackLoad ..
  | .callerStackLoad .. | .arrLoad .. | .arrStore .. | .stackZero .. | .adjRsp .. => .data
  | .aluReg .. | .aluImm .. | .imulReg .. | .imulImm .. | .incDec ..
  | .cmpMem .. | .adcReg .. | .setcc .. | .rotateCL .. | .mul .. | .xchg ..
  | .neg .. | .unary64 .. | .cmpReg .. | .cmpImm .. | .testReg ..
  | .cqo .. | .divU .. | .divS .. | .jmp .. | .jcc .. | .jmpTable ..
  | .bswap .. | .count .. | .crc32 .. | .aluMem .. | .shrx ..
  | .shlx .. | .sarx .. => .scalar
  | .ucomis .. | .vecPure | .gprToVec .. | .vecLoad .. | .vecPtest ..
  | .vecToGpr .. | .vecStore .. | .bzhi .. | .kmovFromGpr .. | .kmovToGpr .. | .maskAlu .. | .vecToMask .. | .maskedMove ..
  | .callSafe .. | .tailCallTable .. | .ioSubmit .. | .ioReclaim .. | .trap | .ret
  | .unsafeOp => .effects

def StepRule (ins : Insn) : Prop :=
  ∀ (prog : Array Insn) (cert : Certificate) (s : MachineState) (abs : AbsState) (env : ValId → BitVec 64),
    prog[s.pc]? = some ins → cert.invs[s.pc]? = some abs → Satisfies cert.maxRid cert.globals s abs env →
    abs.wf = true → ins.validWidths = true → ins.stackSafe = true → checkInsn prog cert s.pc ins = true →
    match stepConcrete prog s cert.maxRid with
    | .fault => False
    | .halted => True
    | .trap => True
    | .next s' => s'.pc < prog.size ∧
        ∃ abs' env', cert.invs[s'.pc]? = some abs' ∧ Satisfies cert.maxRid cert.globals s' abs' env'

theorem finishNext {prog : Array Insn} {cert : Certificate} : ∀ {s' : MachineState} {post : AbsState} {ren : List (ValId × ValId)} {env' : ValId → BitVec 64},
    (match cert.invs[s'.pc]? with
     | none => false
     | some tgt => decide (s'.pc < prog.size) && subsumes post tgt ren) = true →
    Satisfies cert.maxRid cert.globals s' post env' →
    s'.pc < prog.size ∧ ∃ abs' env'', cert.invs[s'.pc]? = some abs' ∧ Satisfies cert.maxRid cert.globals s' abs' env'' := by
  intro s' post ren env' hc hsp
  cases ht : cert.invs[s'.pc]? with
  | none => simp [ht] at hc
  | some tgt =>
      simp only [ht, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨env'', sat⟩ := subsumes_sound hc.2 hsp
      exact ⟨hc.1, tgt, env'', rfl, sat⟩

/-! Bounded procedures reserve RBP across the whole body. The save and
    initialization are the first two instructions. Only the final pop before
    RET may restore RBP. Calls are handled separately by the module rule.
    stackZero contains a hidden loop outside the single-instruction model. -/
def isTailCallTable : Insn → Bool
  | .tailCallTable .. => true
  | _ => false

def fuelRegular : Insn → Bool
  | .movReg _ d _ | .movImm _ d _ | .movzxReg _ _ d _ | .movzxMem _ d _
  | .movsxReg _ _ d _ | .movsxMem _ d _ | .cmovReg _ _ d _ | .loadMem _ d _
  | .lea _ d _ | .aluReg _ _ d _ | .aluImm _ _ d _ | .imulReg _ d _
  | .imulImm _ d _ _ | .neg _ d | .incDec _ _ d | .unary64 d _ | .rotateCL _ _ d
  | .stackLoad d .. | .callerStackLoad _ d _ | .arrLoad _ d _ | .bswap _ d
  | .count _ d _ | .crc32 d _ | .aluMem _ d _ | .vecToGpr d _ _ | .kmovToGpr _ d _
  | .adcReg _ _ d _ | .setcc d _ | .bzhi _ d .. | .shrx _ d .. | .shlx _ d .. | .sarx _ d .. => decide (.rbp ≠ d)
  | .xchg _ l r => decide (.rbp ≠ l ∧ .rbp ≠ r)
  | .jmpTable _ scratch base _ _ => decide (.rbp ≠ scratch ∧ .rbp ≠ base)
  | .nop | .storeReg .. | .storeImm .. | .mul .. | .cmpMem .. | .cmpReg .. | .cmpImm ..
  | .testReg .. | .cqo .. | .divU .. | .divS .. | .jmp .. | .jcc .. | .stackStore ..
  | .arrStore .. | .vecLoad .. | .vecStore .. | .vecPure | .ucomis .. | .vecPtest ..
  | .gprToVec .. | .kmovFromGpr .. | .maskAlu .. | .vecToMask .. | .maskedMove .. | .adjRsp .. | .ret => true
  | .callSafe .. | .tailCallTable .. | .trap | .ioSubmit .. | .ioReclaim .. | .unsafeOp | .assertFact ..
  | .stackZero .. => false

def fuelSucc (pc : Nat) : Insn → List Nat
  | .jmp t => [t]
  | .jcc _ t => [t, pc+1]
  | .jmpTable _ _ _ d ts => d :: ts.toList
  | .ret | .tailCallTable .. => []
  | _ => [pc+1]

def fuelSub := Insn.aluImm .sub .w64 .rbp 1

/-- Topologically order the graph cut immediately after each debit. This
    handles nested loops, continue, hot/cold layout and multiple latches.
    This algorithm is untrusted: checkFuelAt independently checks each edge. -/
def fuelRanks (prog : Array Insn) (cutDebits : Bool := true) : Array Nat := Id.run do
  let n := prog.size
  let mut degree := Array.replicate n 0
  let mut ready := #[]
  let mut ranks := Array.replicate n n
  for ins in prog, pc in [:n] do
    if !cutDebits || ins != fuelSub then
      for t in fuelSucc pc ins do
        if h : t < degree.size then degree := degree.set t (degree[t] + 1)
  for d in degree, pc in [:n] do
    if d == 0 then ready := ready.push pc
  for k in [:n] do
    let some pc := ready[k]? | break
    ranks := ranks.set! pc k
    let some ins := prog[pc]? | break
    if !cutDebits || ins != fuelSub then
      for t in fuelSucc pc ins do
        if h : t < degree.size then
          if degree[t] == 1 then ready := ready.push t
          degree := degree.set t (degree[t] - 1)
  return ranks

def fuelRestore (prog : Array Insn) (pc : Nat) : Nat → Bool
  | 0 => false
  | k+1 => match prog[pc]? with
    | some .ret => true
    | some (.adjRsp _) => fuelRestore prog (pc+1) k
    | some (.vecLoad _ m) => m.stack && fuelRestore prog (pc+1) k
    | some (.stackLoad r 0 true) => r != .rax && r != .rsp && fuelRestore prog (pc+1) k
    | _ => false

def fuelGuard (prog : Array Insn) (pc : Nat) : Bool :=
  match prog[pc-2]?, prog[pc-1]? with
  | some (.cmpImm .w64 .rbp 0), some (.jcc .eq exitPc) =>
    decide (pc < exitPc) && decide (prog[exitPc]? = some (.movImm .w32 .rax 0)) &&
      fuelRestore prog (exitPc+1) 32
  | _, _ => false

def fuelCall : Insn → Bool
  | .callSafe _ false _ false _ => true
  | .tailCallTable _ _ _ _ _ false _ => true
  | _ => false

def checkFuelAt (src : Reg) (prog : Array Insn) (ranks : Array Nat)
    (pc : Nat) (ins : Insn) (a : AbsState) (calls : Bool := false) : Bool :=
  let rank := fun i => ranks.getD i prog.size
  decide (rank pc < prog.size) &&
    (if pc == 0 then decide (ins = .stackStore .rbp 0 true)
     else if pc == 1 then decide (ins = .movReg .w64 .rbp src)
     else if ins = fuelSub then
       decide (0 < (a.getInterval (a.regVals .rbp)).lo.toNat) && fuelGuard prog pc
     else if ins = .stackLoad .rbp 0 true then
       match prog[pc+1]? with
       | some .ret => true
       | some (.tailCallTable ..) => calls && checkSlack a (a.regVals src) (a.regVals .rbp) 1
       | _ => false
     else fuelRegular ins || (calls && fuelCall ins)) &&
    (fuelSucc pc ins).all fun t =>
      decide ((pc < 2 ∨ 2 ≤ t) ∧ (ins = fuelSub ∨ rank pc < rank t) ∧
        (ins = .stackLoad .rbp 0 true ∨ prog[t]?.any isTailCallTable = false))

def checkFuelProgram (src : Reg) (prog : Array Insn) (invs : Array AbsState)
    (calls : Bool := false) : Bool :=
  let ranks := fuelRanks prog
  [.rdi, .rsi, .rdx, .rcx, .r8, .r9].contains src &&
    (List.range prog.size).all fun pc =>
      match prog[pc]?, invs[pc]? with
      | some i, some a => checkFuelAt src prog ranks pc i a calls
      | _, _ => false

/-- Helpers may use the full callee-saved register set. No instruction,
    even a subtraction from RBP, cuts an edge of their control-flow graph. -/
def acyclicInsn : Insn → Bool
  | .trap | .unsafeOp | .ioSubmit .. | .ioReclaim .. | .stackZero .. | .assertFact .. | .tailCallTable .. => false
  | .callSafe _ io .. => !io
  | _ => true

def checkAcyclicProgram (prog : Array Insn) : Bool :=
  let ranks := fuelRanks prog false
  let rank := fun pc => ranks.getD pc prog.size
  (List.range prog.size).all fun pc =>
    match prog[pc]? with
    | some i => acyclicInsn i && decide (rank pc < prog.size) &&
        (fuelSucc pc i).all fun t => decide (rank pc < rank t)
    | none => false

end MallowCert
