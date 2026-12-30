import MallowCert.Module

namespace MallowCert

/-! ## Parsing Helpers -/

def parseReg (s : String) : Option Reg :=
  match s with
  | "rax" => some .rax | "rbx" => some .rbx | "rcx" => some .rcx | "rdx" => some .rdx
  | "rsi" => some .rsi | "rdi" => some .rdi | "rbp" => some .rbp | "rsp" => some .rsp
  | "r8"  => some .r8  | "r9"  => some .r9  | "r10" => some .r10 | "r11" => some .r11
  | "r12" => some .r12 | "r13" => some .r13 | "r14" => some .r14 | "r15" => some .r15
  | _ => none

def parseMask : String → Option MaskReg
  | "0" => some .k0 | "1" => some .k1 | "2" => some .k2 | "3" => some .k3
  | "4" => some .k4 | "5" => some .k5 | "6" => some .k6 | "7" => some .k7
  | _ => none

def parseMaskWidth : String → Option MaskWidth
  | "16" => some .w16 | "32" => some .w32 | "64" => some .w64 | _ => none

def parseWidth (s : String) : Option Width :=
  match s with
  | "w8"  | "8"  => some .w8
  | "w16" | "16" => some .w16
  | "w32" | "32" => some .w32
  | "w64" | "64" => some .w64
  | _ => none

def parseAluOp (s : String) : Option AluOp :=
  match s with
  | "add" => some .add | "sub" => some .sub | "and" => some .and | "or"  => some .or
  | "xor" => some .xor | "shl" => some .shl | "shr" => some .shr | "sar" => some .sar
  | _ => none

def parseCond (s : String) : Option Cond :=
  match s with
  | "sign" => some .sign | "notSign" => some .notSign
  | "eq"  => some .eq  | "ne"  => some .ne
  | "ltU" => some .ltU | "geU" => some .geU | "gtU" => some .gtU | "leU" => some .leU
  | "ltS" => some .ltS | "geS" => some .geS | "gtS" => some .gtS | "leS" => some .leS
  | _ => none

def parseBool01 (s : String) : Bool := s == "1" || s == "true"

def parseNat? (s : String) : Option Nat := s.toNat?

def parseInt? (s : String) : Option Int :=
  if s.startsWith "-" then
    (s.drop 1).toNat?.map fun n => -Int.ofNat n
  else
    s.toNat?.map Int.ofNat

def parseBv64? (s : String) : Option (BitVec 64) :=
  (parseNat? s).map (BitVec.ofNat 64)

/-- Parse MemOp from 6 tokens: `<base|-> <index|-> <scale> <disp> <globalRid|-> <width>`. -/
def parseMemOp (toks : List String) : Option MemOp :=
  match toks with
  | [bTok, ixTok, scTok, dTok, gTok, wTok] => do
      let base := if bTok == "-" then none else parseReg bTok
      if bTok != "-" && base.isNone then none
      let index := if ixTok == "-" then none else parseReg ixTok
      if ixTok != "-" && index.isNone then none
      let scale ← parseNat? scTok
      let disp ← parseInt? dTok
      let global := if gTok == "-" then none else parseNat? gTok
      if gTok != "-" && global.isNone then none
      let width ← parseWidth wTok
      some { base, index, scale, disp, global, width }
  | _ => none

def parseVecMem : List String → Option VecMem
  | [b, i, sc, d, g, w] => do
    let size ← match w with
      | "w128" => some VecWidth.w128
      | "w256" => some VecWidth.w256
      | "w512" => some VecWidth.w512
      | _ => VecWidth.narrow <$> parseWidth w
    let addr ← parseMemOp [b, i, sc, d, g, "w64"]
    return { addr, size }
  | _ => none

def parseBit : String → Option Bool
  | "0" => some false | "1" => some true | _ => none

def parseScalarInsn (op d : String) (src : ScalarSrc) : Option Insn := do
  let dst ← parseReg d
  match op with
  | "crc32" => return .crc32 dst src
  | "popcnt" => return .count .popcnt dst src
  | "tzcnt" => return .count .tzcnt dst src
  | "lzcnt" => return .count .lzcnt dst src
  | "bsf" => return .count .bsf dst src
  | "bsr" => return .count .bsr dst src
  | _ => none

def parseFields (text : String) (size : Nat) : Option FieldSpans := do
  if text == "-" then return []
  (text.splitOn ",").mapM fun token => do
    let [lo, stop] := token.splitOn "-" | none
    let l ← parseNat? lo
    let h ← parseNat? stop
    guard (l < h && h ≤ size)
    return (l, h)

def parseFactReg (w r : String) : Option FactReg := do
  let reg ← parseReg r
  guard (reg != .rsp)
  return ⟨← parseWidth w, reg⟩

def parseFact : List String → Option AssertFact
  | ["ltUnsigned", lw, l, rw, r] => do return .ltUnsigned (← parseFactReg lw l) (← parseFactReg rw r)
  | ["leUnsigned", lw, l, rw, r] => do return .leUnsigned (← parseFactReg lw l) (← parseFactReg rw r)
  | ["ltConst", w, r, n] => do return .ltConst (← parseFactReg w r) (← parseNat? n)
  | ["geConst", w, r, n] => do return .geConst (← parseFactReg w r) (← parseNat? n)
  | ["nonZero", w, r] => do return .nonZero (← parseFactReg w r)
  | ["aligned", w, r, n] => do
      let align ← parseNat? n
      guard (align < 2^64)
      return .aligned (← parseFactReg w r) (BitVec.ofNat 64 align)
  | _ => none

def parseCallArg (s : String) : Option CallArgCheck :=
  let parts := s.splitOn ":"
  match parts with
  | ["scalar"] => some .scalar
  | ["ptr", rTok, minTok, wrTok, fs] => do
      let r ← parseReg rTok
      let minB ← parseNat? minTok
      some (.ptrRegion r minB (← parseBit wrTok) (← parseFields fs minB))
  | ["slice", prTok, lrTok, esTok, wrTok] => do
      let pr ← parseReg prTok
      let lr ← parseReg lrTok
      let es ← parseNat? esTok
      some (.sliceRegion pr lr es (parseBool01 wrTok))
  | _ => none

def parseInsn (toks : List String) : Option Insn :=
  match toks with
  | ["nop"] => some .nop
  | "assertFact" :: fact => .assertFact <$> parseFact fact
  | ["movReg", w, d, s] => do some (.movReg (← parseWidth w) (← parseReg d) (← parseReg s))
  | ["movImm", w, d, imm] => do some (.movImm (← parseWidth w) (← parseReg d) (← parseInt? imm))
  | ["movzxReg", dw, sw, d, s] => do
      some (.movzxReg (← parseWidth dw) (← parseWidth sw) (← parseReg d) (← parseReg s))
  | "movzxMem" :: dw :: d :: rest => do
      let w ← parseWidth dw
      let dst ← parseReg d
      let m ← parseMemOp rest
      if m.base == some .rsp && m.global.isNone then
        guard (m.width.bits < w.bits)
        return .arrLoad w dst m
      return .movzxMem w dst m
  | ["movsxReg", dw, sw, d, s] => do
      some (.movsxReg (← parseWidth dw) (← parseWidth sw) (← parseReg d) (← parseReg s))
  | "movsxMem" :: dw :: d :: rest => do
      some (.movsxMem (← parseWidth dw) (← parseReg d) (← parseMemOp rest))
  | ["cmovReg", c, w, d, s] => do
      some (.cmovReg (← parseCond c) (← parseWidth w) (← parseReg d) (← parseReg s))
  | "loadMem" :: w :: d :: rest => do
      let w ← parseWidth w
      let dst ← parseReg d
      let m ← parseMemOp rest
      if m.base == some .rsp && m.global.isNone then
        guard (w == m.width)
        return .arrLoad w dst m
      return .loadMem w dst m
  | "storeReg" :: w :: s :: rest => do
      let w ← parseWidth w
      let src ← parseReg s
      let m ← parseMemOp rest
      if m.base == some .rsp && m.global.isNone then
        guard (w == m.width)
        return .arrStore m (some src) 0
      return .storeReg w m src
  | "storeImm" :: w :: imm :: rest => do
      let w ← parseWidth w
      let val ← parseInt? imm
      let m ← parseMemOp rest
      if m.base == some .rsp && m.global.isNone then
        guard (w == m.width)
        return .arrStore m none val
      return .storeImm w m val
  | "lea" :: w :: d :: rest => do
      some (.lea (← parseWidth w) (← parseReg d) (← parseMemOp rest))
  | ["aluReg", op, w, d, s] => do
      some (.aluReg (← parseAluOp op) (← parseWidth w) (← parseReg d) (← parseReg s))
  | ["aluImm", op, w, d, imm] => do
      some (.aluImm (← parseAluOp op) (← parseWidth w) (← parseReg d) (← parseInt? imm))
  | ["imulReg", w, d, s] => do
      some (.imulReg (← parseWidth w) (← parseReg d) (← parseReg s))
  | ["imulImm", w, d, s, imm] => do
      some (.imulImm (← parseWidth w) (← parseReg d) (← parseReg s) (← parseInt? imm))
  | ["incDec", isInc, w, d] => do
      some (.incDec (parseBool01 isInc) (← parseWidth w) (← parseReg d))
  | "cmpMem" :: r :: rev :: rest => do some (.cmpMem (← parseReg r) (← parseMemOp rest) (parseBool01 rev))
  | ["not64", r] => do some (.unary64 (← parseReg r) none)
  | ["setcc", r, c] => do some (.setcc (← parseReg r) (← parseCond c))
  | ["rolCL", w, r] => do some (.rotateCL false (← parseWidth w) (← parseReg r))
  | ["rorCL", w, r] => do some (.rotateCL true (← parseWidth w) (← parseReg r))
  | ["rol64", r, n] => do some (.unary64 (← parseReg r) (some (← parseNat? n)))
  | ["cmpReg", w, l, r] => do
      some (.cmpReg (← parseWidth w) (← parseReg l) (← parseReg r))
  | ["cmpImm", w, l, imm] => do
      some (.cmpImm (← parseWidth w) (← parseReg l) (← parseInt? imm))
  | ["testReg", w, l, r] => do
      some (.testReg (← parseWidth w) (← parseReg l) (← parseReg r))
  | ["cqo", w] => do some (.cqo (← parseWidth w))
  | ["divU", w, r] => do some (.divU (← parseWidth w) (← parseReg r))
  | ["divS", w, r] => do some (.divS (← parseWidth w) (← parseReg r))
  | ["jmp", tgt] => do some (.jmp (← parseNat? tgt))
  | ["jcc", c, tgt] => do some (.jcc (← parseCond c) (← parseNat? tgt))
  | ["stackStore", r, d, b] => do some (.stackStore (← parseReg r) (← parseInt? d) (parseBool01 b))
  | ["stackLoad", r, d, b] => do some (.stackLoad (← parseReg r) (← parseInt? d) (parseBool01 b))
  | ["callerStackLoad", w, d, off] => do
      let n ← parseNat? off
      guard (n < 2^32)
      return .callerStackLoad (← parseWidth w) (← parseReg d) n.toUInt32
  | ["xchg", w, l, r] => do return .xchg (← parseWidth w) (← parseReg l) (← parseReg r)
  | ["mul", w, r] => do return .mul (← parseWidth w) (← parseReg r)
  | ["neg", w, r] => do return .neg (← parseWidth w) (← parseReg r)
  | ["bswap", w, d] => do return .bswap (← parseWidth w) (← parseReg d)
  | "scalarMem" :: op :: d :: rest => do parseScalarInsn op d (.mem (← parseMemOp rest))
  | "aluMem" :: op :: d :: rest => do return .aluMem (← parseAluOp op) (← parseReg d) (← parseMemOp rest)
  | ["ucomis", dbl, lhs, rhs] => do
      let l ← parseNat? lhs
      let r ← parseNat? rhs
      if hl : l < 16 then
        if hr : r < 16 then return .ucomis (← parseBit dbl) ⟨l, by omega⟩ ⟨r, by omega⟩
        else failure
      else failure
  | ["vecPure"] => some .vecPure
  | ["gprToVec", r] => do return .gprToVec (← parseReg r)
  | ["vecToGpr", r, w, bits] => do return .vecToGpr (← parseReg r) (← parseWidth w) (← parseWidth bits)
  | "vecLoad" :: a :: rest => do return .vecLoad (← parseBit a) (← parseVecMem rest)
  | "vecStore" :: a :: rest => do return .vecStore (← parseBit a) (← parseVecMem rest)
  | ["vecPtest"] => some (.vecPtest false none)
  | "vecPtest" :: a :: rest => do return .vecPtest (← parseBit a) (some (← parseVecMem rest))
  | ["bzhi", w, d, r, c] => do return .bzhi (← parseWidth w) (← parseReg d) (← parseReg r) (← parseReg c)
  | ["kmov", w, k, r] => do return .kmovFromGpr (← parseMaskWidth w) (← parseMask k) (← parseReg r)
  | "maskedMove" :: wr :: lane :: reg :: k :: z :: rest => do
      let v ← parseNat? reg
      if h : v < 32 then
        return .maskedMove (← parseBit wr) (← parseNat? lane) ⟨v,h⟩ (← parseMask k) (← parseBit z) (← parseVecMem rest)
      else none
  | ["shrx", d, s, c] => do some (.shrx .w64 (← parseReg d) (← parseReg s) (← parseReg c))
  | ["shrx32", d, s, c] => do some (.shrx .w32 (← parseReg d) (← parseReg s) (← parseReg c))
  | ["shlx", d, s, c] => do some (.shlx .w64 (← parseReg d) (← parseReg s) (← parseReg c))
  | ["shlx32", d, s, c] => do some (.shlx .w32 (← parseReg d) (← parseReg s) (← parseReg c))
  | ["sarx", d, s, c] => do some (.sarx .w64 (← parseReg d) (← parseReg s) (← parseReg c))
  | ["sarx32", d, s, c] => do some (.sarx .w32 (← parseReg d) (← parseReg s) (← parseReg c))
  | ["stackZero", n] => do some (.stackZero (← parseNat? n))
  | ["adjRsp", d] => do some (.adjRsp (← parseInt? d))
  | ["ioSubmit", r] => do some (.ioSubmit (← parseReg r))
  | ["ioReclaim", r] => do some (.ioReclaim (← parseReg r))
  | ["trap"] => some .trap
  | ["ret"] => some .ret
  | ["unsafeOp"] => some .unsafeOp
  | ["scalarReg", op, w, d, r] => do parseScalarInsn op d (.reg (← parseWidth w) (← parseReg r))
  | kind :: name :: io :: args => do
      guard (kind == "callSafe" || kind == "tailSafe")
      guard (io == "0" || io == "1")
      let parsed ← args.mapM parseCallArg
      some (.callSafe name (parseBool01 io) parsed (kind == "tailSafe"))
  | _ => none

#guard parseInsn ["callerStackLoad", "w32", "rax", "8"] == some (.callerStackLoad .w32 .rax 8)
#guard parseInsn ["callerStackLoad", "w64", "rax", "8"] == some (.callerStackLoad .w64 .rax 8)
#guard parseInsn ["callerStackLoad", "w64", "rax", "4294967296"] == none

def parseRegCap (s : String) : Option RegCap :=
  let parts := s.splitOn ":"
  match parts with
  | ["scalar"] => some .scalar
  | ["rawPtr"] => some .rawPtr
  | ["opt", ridTok, minTok, wrTok, fs] => do
      let n ← parseNat? minTok
      some (.optPtr (← parseNat? ridTok) n (← parseBit wrTok) (← parseFields fs n))
  | ["ptr", ridTok, minTok, wrTok, fs] => do
      let n ← parseNat? minTok
      some (.ptrRegion (← parseNat? ridTok) n (← parseBit wrTok) (← parseFields fs n))
  | ["slice", ridTok, lenTok, esTok, wrTok] => do
      some (.sliceRegion (← parseNat? ridTok) (← parseNat? lenTok) (← parseNat? esTok) (parseBool01 wrTok))
  | _ => none

def parseFlagFact (toks : List String) : Option FlagFact :=
  match toks with
  | ["none"] => some .none
  | ["cmpVals", w, l, r] => do some (.cmpVals (← parseWidth w) (← parseNat? l) (← parseNat? r))
  | ["cmpImm", w, l, imm] => do some (.cmpImm (← parseWidth w) (← parseNat? l) (← parseBv64? imm))
  | ["testSelf", w, v] => do some (.testSelf (← parseWidth w) (← parseNat? v))
  | _ => none

def parseRenPair (s : String) : Option (ValId × ValId) :=
  match s.splitOn "=" with
  | [a, b] => do some (← parseNat? a, ← parseNat? b)
  | _ => none

def trimWS (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

def splitWS (line : String) : List String :=
  ((trimWS line).splitOn " ").filter (· != "")

/-! ## Text certificates

Optional PROC records before PROG, with byte offsets relative to entry RSP:

* `CALLER_ARG <offset> <id> <type>` declares an immutable aligned qword
  at +8 or above on an exported entry. Use `u64`, `i64`, `u32` (caller
  guarantees zero extension), or a CAPS token. Slice length IDs can refer
  to a scalar register or another argument. Reserve IDs 16 through 16+n-1
  and set entry nextVal to 16+n. SLOT and u32 IV facts are implicit at
  every PC. Use `callerStackLoad <w> <dst> <offset - 8>` for a width-specific load.
* `STACK_ARR <base> <bytes> <elementBytes>` reserves a negative local
  range. Use loadMem, movzxMem, storeReg or storeImm with ordinary MemOp
  tokens, e.g. `storeReg w32 rsi rsp rcx 4 8 - w32` for array base -256
  at spDelta -264. The access width must match the element size.
-/

def emptyAbs : AbsState :=
  { regVals    := fun r => r.toNat
    regCaps    := fun _ => .scalar
    intervals  := []
    tnums      := []
    diffs      := []
    sums       := []
    scaledBy   := []
    liveRegs   := []
    flags      := .none
    rdxSignExt := none
    spDelta    := 0
    slots      := []
    nextVal    := 16 }

def parseCertFile (content : String) : Except String ProgramModule := do
  let lines := content.splitOn "\n"
  let mut stackBound? : Option Nat := none
  let mut stack? : Option (Nat × Nat × Nat) := none
  let mut imports := []
  let mut publicGlobals : List GlobalSpec := []
  let mut bundles : List ProcBundle := []
  let mut inProc := false
  let mut procName := ""
  let mut io := false
  let mut exported := false
  let mut result : RetBound := .none
  let mut transfers := false
  let mut retained := []
  let mut maxRid : Nat := 16
  let mut globals : List GlobalSpec := []
  let mut callerArgs : List CallerArg := []
  let mut arrays : List StackArray := []
  let mut prog : Array Insn := #[]
  let mut invs : Array AbsState := #[]
  let mut fallRens : Array (List (ValId × ValId)) := #[]
  let mut branchRens : Array (List (ValId × ValId)) := #[]
  let mut inInv := false
  let mut nextInsn := 0
  let mut nextInv := 0
  let mut haveRegs := false
  let mut haveCaps := false
  let mut curPc : Nat := 0
  let mut curAbs : AbsState := emptyAbs
  let mut curFallRen : List (ValId × ValId) := []
  let mut curBranchRen : List (ValId × ValId) := []

  for rawLine in lines do
    let line := trimWS rawLine
    if line.isEmpty || line.startsWith "#" then
      continue
    let toks := splitWS line
    let token := toks.headD ""
    if !inProc && !["STACKBOUND", "PROC", "EXTERN", "PUBLIC"].contains token then throw s!"outside PROC: {line}"
    let invField := ["REGS","CAPS","IV","TN","DIFF","SUM","SCALED","PREFIX","INIT","SEXT32","LIVE","PENDING","SLOT","FREN","BREN","ENDINV"].contains token
    if invField != inInv then throw s!"misplaced certificate record: {line}"
    match toks with
    | ["STACKBOUND", bound] =>
        if inProc || stackBound?.isSome || !bundles.isEmpty then throw "invalid STACKBOUND"
        let some n := parseNat? bound | throw "bad STACKBOUND"
        stackBound? := some n
    | ["PUBLIC", ridTok, szTok, wrTok, alignTok, fs] =>
        if inProc || !bundles.isEmpty || !["0","1"].contains wrTok then throw "invalid PUBLIC"
        match parseNat? ridTok, parseNat? szTok, parseNat? alignTok with
        | some rid, some size, some align =>
            if publicGlobals.any (·.rid == rid) then throw "duplicate PUBLIC"
            let some fields := parseFields fs size | throw "invalid PUBLIC fields"
            publicGlobals := { rid, size, align, fields, writable := parseBool01 wrTok } :: publicGlobals
        | _, _, _ => throw s!"bad PUBLIC: {line}"
    | ["EXTERN", name, ioTok] =>
        if inProc || !bundles.isEmpty || !["0","1"].contains ioTok then throw "invalid EXTERN"
        imports := (name, parseBool01 ioTok) :: imports
    | ["PROC", name, ioTok, exportTok, transferTok] =>
        if ![ioTok, exportTok, transferTok].all (["0","1"].contains ·) then throw "invalid PROC flags"
        result := .none
        transfers := parseBool01 transferTok
        retained := []
        if inProc || bundles.any (·.name == name) then throw s!"invalid or duplicate PROC {name}"
        io := parseBool01 ioTok
        exported := parseBool01 exportTok
        nextInsn := 0
        nextInv := 0
        inProc := true
        procName := name
        stack? := none
        maxRid := 16
        globals := []
        callerArgs := []
        arrays := []
        prog := #[]
        invs := #[]
        fallRens := #[]
        branchRens := #[]
    | ["RESULT", "max", k] =>
        let some v := parseBv64? k | throw "bad result bound"
        result := .atMost v
    | ["RESULT", "below", arg] =>
        let some r := (parseNat? arg).bind Reg.ofNat? | throw "bad result register"
        result := .below r
    | ["STACK", localTok, totalTok, rankTok] =>
        if stack?.isSome then throw "duplicate STACK"
        match parseNat? localTok, parseNat? totalTok, parseNat? rankTok with
        | some l, some t, some rank => stack? := some (l, t, rank)
        | _, _, _ => throw s!"bad STACK: {line}"
    | ["MAXRID", nTok] =>
        match parseNat? nTok with
        | some n => maxRid := n
        | none => throw s!"bad MAXRID: {nTok}"
    | ["RETAIN", ridTok] =>
        match parseNat? ridTok with
        | some rid => retained := rid :: retained
        | none => throw "bad RETAIN"
    | ["GLOBAL", ridTok, szTok, wrTok, alignTok, fs] =>
        if !["0","1"].contains wrTok then throw "invalid GLOBAL"
        match parseNat? ridTok, parseNat? szTok, parseNat? alignTok with
        | some rid, some sz, some align =>
            let some fields := parseFields fs sz | throw "invalid GLOBAL fields"
            globals := { rid, size := sz, align, fields, writable := parseBool01 wrTok } :: globals
        | _, _, _ => throw s!"bad GLOBAL: {line}"
    | ["CALLER_ARG", offTok, idTok, typeTok] =>
        if !prog.isEmpty then throw "CALLER_ARG must precede PROG"
        let some off := parseInt? offTok | throw "bad caller offset"
        let some vid := parseNat? idTok | throw "bad caller value ID"
        let some cap := (if ["u32", "u64", "i64"].contains typeTok then some RegCap.scalar
                         else parseRegCap typeTok) | throw "bad caller type"
        callerArgs := ⟨⟨off, vid, cap⟩, typeTok == "u32"⟩ :: callerArgs
    | ["STACK_ARR", baseTok, lenTok, elemTok] =>
        if !prog.isEmpty then throw "STACK_ARR must precede PROG"
        let some base := parseInt? baseTok | throw "bad array base"
        let some len := parseNat? lenTok | throw "bad array length"
        let some elem := parseNat? elemTok | throw "bad element size"
        arrays := ⟨base, len, elem⟩ :: arrays
    | ["PROG", nTok] =>
        if !prog.isEmpty then throw "duplicate PROG"
        match parseNat? nTok with
        | some n =>
            prog := Array.replicate n Insn.unsafeOp
            invs := Array.replicate n emptyAbs
            fallRens := Array.replicate n []
            branchRens := Array.replicate n []
        | none => throw s!"bad PROG: {nTok}"
    | "INSN" :: pcTok :: rest =>
        match parseNat? pcTok, parseInsn rest with
        | some pc, some ins =>
            if pc != nextInsn || pc >= prog.size then throw s!"unexpected INSN pc: {pc}"
            nextInsn := nextInsn + 1
            prog := prog.set! pc ins
        | _, _ => throw s!"bad INSN: {line}"
    | "INV" :: pcTok :: spTok :: nvTok :: rdxTok :: flToks =>
        match parseNat? pcTok, parseInt? spTok, parseNat? nvTok, parseFlagFact flToks with
        | some pc, some sp, some nv, some fl =>
            if nextInsn != prog.size || pc != nextInv || pc >= prog.size then throw s!"unexpected INV pc: {pc}"
            if !["w32","w64","none"].contains rdxTok then throw s!"bad sign extension: {rdxTok}"
            haveRegs := false
            haveCaps := false
            let rdxOpt : Option Width := match rdxTok with
              | "w32" => some .w32 | "w64" => some .w64 | _ => none
            inInv := true
            curPc := pc
            curFallRen := []
            curBranchRen := []
            -- Immutable stack inputs reserve their IDs across every CFG edge.
            curAbs := { emptyAbs with
              spDelta := sp, nextVal := nv, rdxSignExt := rdxOpt, flags := fl
              slots := callerArgs.map CallerArg.slot }
        | _, _, _, _ => throw s!"bad INV header: {line}"
    | "REGS" :: rest =>
        if rest.length != 16 then throw s!"REGS expects 16 ValIds, got {rest.length}"
        if haveRegs then throw "duplicate REGS"
        haveRegs := true
        let some vals := rest.mapM parseNat? | throw "invalid register value ID"
        let arr := vals.toArray
        curAbs := { curAbs with regVals := fun r => arr.getD r.toNat 0 }
    | "CAPS" :: rest =>
        if haveCaps then throw "duplicate CAPS"
        haveCaps := true
        if rest.length != 16 then throw s!"CAPS expects 16 caps, got {rest.length}"
        let parsed ← rest.mapM (fun t => match parseRegCap t with | some c => pure c | none => throw s!"bad cap: {t}")
        let arr := parsed.toArray
        curAbs := { curAbs with regCaps := fun r => arr.getD r.toNat .scalar }
    | ["IV", vTok, loTok, hiTok] =>
        match parseNat? vTok, parseBv64? loTok, parseBv64? hiTok with
        | some v, some lo, some hi =>
            curAbs := { curAbs with intervals := (v, ⟨lo, hi⟩) :: curAbs.intervals }
        | _, _, _ => throw s!"bad IV: {line}"
    | ["TN", vTok, valTok, maskTok] =>
        match parseNat? vTok, parseBv64? valTok, parseBv64? maskTok with
        | some v, some vl, some mk =>
            curAbs := { curAbs with tnums := (v, ⟨vl, mk⟩) :: curAbs.tnums }
        | _, _, _ => throw s!"bad TN: {line}"
    | ["DIFF", lTok, rTok, offTok] =>
        match parseNat? lTok, parseNat? rTok, parseNat? offTok with
        | some l, some r, some off =>
            curAbs := { curAbs with diffs := ⟨l, r, off⟩ :: curAbs.diffs }
        | _, _, _ => throw s!"bad DIFF: {line}"
    | ["SUM", aTok, bTok, sTok] =>
        match parseNat? aTok, parseNat? bTok, parseNat? sTok with
        | some a, some b, some sm =>
            curAbs := { curAbs with sums := ⟨a, b, sm⟩ :: curAbs.sums }
        | _, _, _ => throw s!"bad SUM: {line}"
    | ["SCALED", vTok, iTok, kTok, eTok] =>
        let some extra := parseNat? eTok | throw "bad byte offset"
        match parseNat? vTok, parseNat? iTok, parseNat? kTok with
        | some v, some i, some k =>
            curAbs := { curAbs with scaledBy := ⟨v, i, k, extra⟩ :: curAbs.scaledBy }
        | _, _, _ => throw s!"bad SCALED: {line}"
    | ["PREFIX", key, v, c, n] =>
        let some k := (if key == "-" then some none else (parseMask key).map some) | throw s!"bad PREFIX: {line}"
        let some vid := parseNat? v | throw s!"bad PREFIX: {line}"
        let some count := parseNat? c | throw s!"bad PREFIX: {line}"
        let some bits := parseNat? n | throw s!"bad PREFIX: {line}"
        curAbs := { curAbs with maskPrefixes := ⟨k,vid,count,bits⟩ :: curAbs.maskPrefixes }
    | ["INIT", n] =>
        let some bytes := parseNat? n | throw s!"bad INIT: {line}"
        curAbs := { curAbs with initBytes := bytes }
    | ["SEXT32", vTok] =>
        let some v := parseNat? vTok | throw s!"bad SEXT32: {line}"
        curAbs := { curAbs with sext32 := v :: curAbs.sext32 }
    | "LIVE" :: rest =>
        let rids ← rest.mapM (fun t => match parseNat? t with | some n => pure n | none => throw s!"bad LIVE: {t}")
        curAbs := { curAbs with liveRegs := rids }
    | "PENDING" :: rest =>
        let ids ← rest.mapM (fun t => match parseNat? t with | some n => pure n | none => throw s!"bad PENDING: {t}")
        curAbs := { curAbs with pending := ids }
    | ["SLOT", offTok, vTok, capTok] =>
        match parseInt? offTok, parseNat? vTok, parseRegCap capTok with
        | some off, some v, some c =>
            if off >= 0 then throw "positive slots require CALLER_ARG"
            curAbs := { curAbs with slots := ⟨off, v, c⟩ :: curAbs.slots }
        | _, _, _ => throw s!"bad SLOT: {line}"
    | "FREN" :: rest =>
        let pairs ← rest.mapM (fun t => match parseRenPair t with | some p => pure p | none => throw s!"bad FREN: {t}")
        curFallRen := curFallRen ++ pairs
    | "BREN" :: rest =>
        let pairs ← rest.mapM (fun t => match parseRenPair t with | some p => pure p | none => throw s!"bad BREN: {t}")
        curBranchRen := curBranchRen ++ pairs
    | ["ENDINV"] =>
        if !haveRegs || !haveCaps then throw "incomplete invariant"
        nextInv := nextInv + 1
        if inInv && curPc < invs.size then
          invs := invs.set! curPc curAbs
          fallRens := fallRens.set! curPc curFallRen
          branchRens := branchRens.set! curPc curBranchRen
        inInv := false
    | ["ENDPROC"] =>
        if nextInv != prog.size || prog.isEmpty then throw "incomplete procedure"
        if inProc then
          let cert : Certificate := { maxRid, globals, invs, fallRens, branchRens, callerArgs, arrays }
          let some (localStackBound, totalStackBound, rank) := stack? | throw "missing STACK"
          bundles := bundles ++ [{ name := procName, io, exported, transfers, retained, prog, cert,
                                    localStackBound, totalStackBound, rank, result }]
          inProc := false
    | _ => throw s!"unrecognized line: {line}"
  if inProc || inInv then throw "truncated certificate"
  let some stackBound := stackBound? | throw "missing STACKBOUND"
  let m : ProgramModule := { imports, publicGlobals, procs := bundles, stackBound }
  return { m with procs := bundles.map fun b => { b with prog := annotateCalls m.resultOf b.prog } }

/-- Retain the parsed module for the CLI's per-procedure diagnostics. -/
def certifyText (content : String) : Except String (ProgramModule × Bool) := do
  let m ← parseCertFile content
  return (m, certifyModule m)

end MallowCert
