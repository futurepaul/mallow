import MallowCert.CfgTvWire
import MallowCert.Core.Abi
import MallowCert.Arm64.CfgTv
import MallowCert.Arm64Ffi

namespace MallowCert.Arm64.Cfg
open Core.CfgTv WireReader CfgTvWire

/- A6T1. All counts and IDs are LE u32. Each source value gets two IDs
   (pointer and optional length). Physical locations never supply an IR
   operand, opcode, edge or ABI argument. -/
private def count (limit := 65536) : WireDecode Nat := do
  let n := (← u32).toNat
  guard (n ≤ limit && n ≤ (← get).remaining)
  return n

private def name : WireDecode String := do
  let n ← count 65535
  let s ← get
  let some str := String.fromUTF8? (s.bytes.extract s.pos (s.pos+n)) | failure
  guard (n > 0 && !str.contains '\x00')
  set {s with pos := s.pos+n}
  return str

private def idField (n : Nat) : WireDecode Nat := do
  let i := (← u32).toNat
  guard (i < n)
  return i

private def ids (n : Nat) (limit := 65536) : WireDecode (List Nat) := do
  let mut xs := []
  for _ in [:(← count limit)] do xs := (← idField n) :: xs
  return xs.reverse

-- Eight registers in each bank plus A6P1's one-byte stack count.
private def maxWords := 16 + 255

private def scalar : UInt8 → Core.AbiScalarKind
  | tyU8 => .u8 | tyI8 => .i8 | tyU16 => .u16 | tyI16 => .i16 | tyU32 => .u32 | tyI32 => .i32
  | tyBool => .bool | tyI64 => .i64 | tyF32 => .f32 | tyF64 | armTyV128 => .f64 | _ => .u64

-- A V128 takes an FP register but its uninitialized lease
-- declaration is not a scalar constant or an FMOV.
private def fp (t : UInt8) := t == tyF32 || t == tyF64

private def gpWords (ts : Array UInt8) (ids : List Nat) := ids.filter fun id => !Core.scalarIsFloat (scalar ts[id]!)

/-- The scalar projection already splits slices and pools into two words.
    AAPCS64 reserves eight bytes but only the declared width may be read. -/
private def stackParams (fmt : Format) (ts : Array UInt8) (params : List Nat) :=
  let cfg := Core.abiConfig (if fmt == .elf then .linuxArm64 else .darwinArm64)
  let kinds := params.map fun id => scalar ts[id]!
  let words := Core.placeWords cfg (Core.startCursor cfg) kinds
  (words.zip kinds).filterMap fun
    | (.stack off size _,kind) => some (Core.scalarIsFloat kind,off,size)
    | _ => none

/-- Only a hint for non-entry cuts. The symbolic execution of STP and SUB
    must establish each suggested home, starting at the original SP. -/
private def frameDepth (code : Array Arm64Insn) (lo hi : Nat) : Nat := Id.run do
  let mut depth := 0
  for pc in [lo:hi] do
    match code[pc]? with
    | some (.stp ..) => depth := depth + 16
    | some (.addImm false .w64 .x29 .sp _) | some (.mov .w64 .x29 .sp) => continue
    | some (.addImm true .w64 .sp .sp k) => return depth + k.toNat
    | _ => break
  return depth

private def home (depth : Nat) (t : UInt8) : WireDecode (Option H) := do
  let x := (← u32).toNat
  if x == homeAbsent.toNat then return none
  if x == homeImm.toNat then return some (.imm (BitVec.ofNat 64 (← u64).toNat))
  if x < 29 then return some (.reg (← regs[x]?))
  guard (homeFrame.toNat ≤ x && x < armHomeCaller.toNat + 255*8)
  if x < armHomeCaller.toNat then return some (.frameSlot (slotId (8*(x-homeFrame.toNat)) 8))
  return some (.frameSlot (slotId (depth+(x-armHomeCaller.toNat)) (Core.scalarBytes (scalar t))))

private def edge (n blocks : Nat) : WireDecode Edge := do
  let dest ← idField blocks
  let mut moves := []
  for _ in [:(← count)] do moves := (← idField n,← idField n) :: moves
  return ⟨dest,moves.reverse⟩

private def exitField (ts : Array UInt8) (n blocks : Nat) : WireDecode Exit := do
  match ← byte with
  | exitVoid => return .ret none
  | exitValue => return .ret (some (← idField n))
  | exitBr => return .br (← edge n blocks)
  | exitCondBr => return .condBr (← idField n) (← edge n blocks) (← edge n blocks)
  | exitUnreachable => return .unreachable
  | exitSwitch =>
    let idx ← idField n
    let defEdge ← edge n blocks
    let k ← count 4096
    guard (0 < k)
    let mut cases := []
    for _ in [:k] do cases := (← edge n blocks) :: cases
    return .switch idx defEdge cases.reverse
  | exitTailCallTable =>
    let idx ← idField n
    let defName ← name
    let k ← count 4096
    guard (0 < k)
    let mut tgs := []
    for _ in [:k] do tgs := (← name) :: tgs
    -- The tail event observes X0..X7 only. Never drop a second ABI bank.
    let args ← ids n 8
    guard (gpWords ts args == args)
    return .tailCallTable idx defName tgs.reverse args
  | _ => failure

abbrev U := IrOp Op

private def width (t : UInt8) := if t == tyU32 || t == tyI32 || t == tyF32 then Arm64Width.w32 else .w64
private def isSigned (t : UInt8) := t == tyI8 || t == tyI16 || t == tyI32 || t == tyI64
private def bits (t : UInt8) := if t == tyBool then 1 else if t == tyU64 then 64 else 8 * 2^((t.toNat-1)/2)

private def normalize (t : UInt8) (d a : Nat) : U :=
  match t with
  | tyU8 => .cast d (.ext .uxtb) a
  | tyI8 => .cast d (.ext .sxtb) a
  | tyU16 => .cast d (.ext .uxth) a
  | tyI16 => .cast d (.ext .sxth) a
  | tyU32 => .cast d .narrow a
  | tyI32 => .cast d (.ext .sxtw) a
  | tyBool => .cast d (.tst .ne) a
  | _ => .copy d a

private def finish (t : UInt8) (d : Nat) (op : U) : List U :=
  if t == tyU64 || t == tyU32 || t == tyI64 then [op] else [op, normalize t d d]

private def binary (ts : Array UInt8) (homes : Array (Option H)) (tag : UInt8) (d a b : Nat) : Option (List U) := do
  let ty := ts[d]!
  let w := width ty
  let sx := isSigned ts[a]! || isSigned ts[b]!
  if fp ts[a]! then
    guard (ts[a]! == ts[b]!)
    if fp ty then
      guard (ty == ts[a]!)
      let op ← match tag with
        | binAdd => pure ScalarFP.fadd
        | binSub => pure .fsub
        | binMul => pure .fmul
        | binDiv => pure .fdiv
        | _ => failure
      return [.call none (binaryFP w op) []]
    -- Ordered comparisons must retain the unordered (NaN) case.
    guard (ty == tyBool)
    let cc ← match tag with
      | binEq => pure Arm64Cond.eq
      | binNe => pure .ne
      | binLt => pure .mi
      | binLe => pure .ls
      | binGt => pure .gt
      | binGe => pure .ge
      | _ => failure
    let test := if homes[d]?.join.isSome then Op.fpTest else Op.fpFlagsOf
    return [.call (some d) (compareFP (width ts[a]!) true) [], .unop d (test cc) d]
  if tag ≥ binEq then
    if tag == binAnd then return [.binop d .andThen a b]
    if tag == binOr then return [.binop d .orElse a b]
    let c ← match tag with
      | binEq => pure Arm64Cond.eq
      | binNe => pure .ne
      | binLt => pure (if sx then .lt else .lo)
      | binLe => pure (if sx then .le else .ls)
      | binGt => pure (if sx then .gt else .hi)
      | binGe => pure (if sx then .ge else .hs)
      | _ => failure
    -- A deferred comparison is evaluated by the branch/select itself.
    -- A CSET result instead denotes a word which can be tested again.
    let cmp := if homes[d]?.join.isSome then Op.cmp else Op.flagsOf
    return [.binop d (cmp c) a b]
  let op ← match tag with
    | binAdd => pure Alu.add
    | binSub => pure .sub
    | binMul => pure .mul
    | binDiv | binRem => pure (if isSigned ty then .sdiv else .udiv)
    | binBitAnd => pure .and
    | binBitOr => pure .orr
    | binBitXor => pure .eor
    | binShl => pure .lsl
    | binShr => pure (if isSigned ty then .asr else .lsr)
    | _ => failure
  if tag == binRem then
    let tmp := ts.size + 1
    return .binop tmp (.alu op w) a b :: finish ty d (.select d (.combine true w) tmp b a)
  return finish ty d (.binop d (.alu op w) a b)

/-- Place both banks before projecting the GP arguments. In particular,
    the ninth FP argument can precede a packed GP stack byte. The policy
    supplies the callee's declared widths even for wider source values. -/
private def readCall (fmt : Format) (targets : List ProcGrant) (ts : Array UInt8) :
    WireDecode (String × List (Nat × Nat) × List U) := do
  let n := ts.size
  let x := (← u32).toNat
  guard (x == noResult.toNat || x < n)
  let f ← name
  let allArgs ← ids n maxWords
  let layout := stackParams fmt ts allArgs
  let grants := outgoing targets f
  guard (layout.length == grants.length)
  let slots := (layout.zip grants).filterMap fun (loc,slot) => if loc.1 then none else some slot
  let args := gpWords ts allArgs
  guard (args.length - 8 == slots.length)
  let mut casts := []
  let mut words := (args.take 8).reverse
  for id in args.drop 8, slot in slots, i in [:slots.length] do
    if let some op := lowOp slot.2 then
      let tmp := 2*n+4+i
      casts := IrOp.cast tmp op id :: casts
      words := tmp :: words
    else words := id :: words
  let d := if x == noResult.toNat then none else some x
  let call := IrOp.call d f words.reverse
  return (f,slots,casts.reverse ++ (if d.isSome then [call,normalize ts[x]! x x] else [call]))

private def operation (ts : Array UInt8)
    (homes : Array (Option H)) (tag : UInt8) : WireDecode (List U) := do
  let n := ts.size
  let val := idField n
  match tag with
  | opNop => return []
  | opGuard => return [.guard (← val)]
  | opConst =>
    let d ← val
    let k := BitVec.ofNat 64 (← u64).toNat
    if fp ts[d]! then
      let some ops := fpLiteral (width ts[d]!) d k | failure
      return ops
    return [.const d k,normalize ts[d]! d d]
  | opBinop =>
    let kind ← byte
    let d ← val
    let a ← val
    let b ← val
    let some ops := binary ts homes kind d a b | failure
    return ops
  | opSelect =>
    let d ← val
    let c ← val
    let a ← val
    let b ← val
    if fp ts[d]! then
      return [.unop (n+1) .fpCondition c, .call none (selectFP (width ts[d]!)) [n+1]]
    return [.select d .choose c a b]
  | opAddOvf | opSubOvf | opMulOvf | opAddCarry | opSubBorrow =>
    let d ← val
    let f ← val
    let a ← val
    let b ← val
    let t := ts[d]!
    guard ([tyU32,tyU64,tyI32,tyI64].contains t && ts[a]! == t && ts[b]! == t && ts[f]! == tyBool)
    let w := width t
    let sub := tag == opSubOvf || tag == opSubBorrow
    let chain := tag == opAddCarry || tag == opSubBorrow
    let sx := isSigned t
    if tag == opMulOvf then
      if w == .w32 then
        let op := if sx then Alu.smull else .umull
        let wide := [IrOp.binop (n+1) (.alu op .w64) a b,normalize t d (n+1)]
        if sx then return wide ++ [.binop f (.cmp .ne) (n+1) d]
        return wide ++ [.const (n+2) 32,.binop (n+2) (.alu .lsr .w64) (n+1) (n+2),.binop f (.cmp .ne) (n+2) n]
      let op := if sx then Alu.smulh else .umulh
      let lo := [IrOp.binop d (.alu .mul .w64) a b,.binop (n+1) (.alu op .w64) a b]
      if sx then
        return lo ++ [.const (n+2) 63,.binop (n+2) (.alu .asr .w64) d (n+2),.binop f (.cmp .ne) (n+1) (n+2)]
      return lo ++ [.binop f (.cmp .ne) (n+1) n]
    let c := if sx then Arm64Cond.vs else if sub then .lo else .hs
    if chain then
      let i ← val
      guard (!sx && ts[i]! == tyBool)
      let op := if w == .w32 then (if sub then Carry.sbcs32 else .adcs32) else (if sub then .sbcs else .adcs)
      let setup : List U := [.unop (n+1) (.carryIn sub) i]
      return setup ++ [.select d (.carry op none) a b (n+1), .select f (.carry op (some c)) a b (n+1)]
    let op := if w == .w32 then (if sub then Carry.subs32 else .adds32) else (if sub then .subs else .adds)
    return finish t d (.binop d (.carry op none) a b) ++ [.binop f (.carry op (some c)) a b]
  | opMulHi => return [.binop (← val) (.alu .umulh .w64) (← val) (← val)]
  | _ => failure

-- A page relocation and its low twelve bits must both name the IR symbol.
private def globalAddress (d tmp : Nat) (sym : String) : List U :=
  [.reloc d sym false,.reloc tmp sym true,.binop d (.alu .add .w64) d tmp]

private def memory (ts : Array UInt8) (tag : UInt8) : WireDecode (List U) := do
  let n := ts.size
  let d ← idField n
  let store := tag == opStore || tag == opStoreGlobal
  let mut setup := []
  let mut a := n+1
  let mut sx := isSigned ts[d]!
  if tag ≥ opLoadGlobal then
    setup := globalAddress a (n+2) (← name)
    let flag ← byte
    guard (flag == flagUnsigned || flag == flagSigned)
    sx := flag == flagSigned
  else a ← idField n
  let j := (← u32).toNat
  guard (j ≤ n)
  let size := (← byte).toNat
  let stride := (← u32).toNat
  let off := (← u32).toNat
  guard ([1,2,4,8].contains size && stride > 0)
  if fp ts[d]! then
    guard (size == (width ts[d]!).bits/8)
    let addr := n+3
    let tagged := setup ++ [.unop addr .fpAddress a]
    if store then return tagged ++ [.store size addr j stride off n]
    return tagged ++ [.load (n+2) size false addr j stride off]
  if store then return setup ++ [.store size a j stride off d]
  let load : U := .load d size (size < 8 && sx) a j stride off
  return setup ++ (if ts[d]! == tyBool then [load,normalize tyBool d d] else [load])

private def readOp (ts : Array UInt8) (homes : Array (Option H)) (tag : UInt8) : WireDecode (List U) := do
  let n := ts.size
  let val := idField n
  if tag == armOpFloat then
    let d ← val
    guard (fp ts[d]!)
    let w := width ts[d]!
    let kind ← byte
    if kind == armFpFma then return [.call none (fmaFP w) []]
    let op ← match kind with
      | armFpSqrt => pure FPUnary.sqrt
      | armFpFloor => pure .floor
      | armFpCeil => pure .ceil
      | armFpTrunc => pure .trunc
      | _ => failure
    return [.call none (unaryFP w op) []]
  if tag == opSimdLoad || tag == opSimdStore then
    let a ← val
    let j := (← u32).toNat
    let size ← byte
    let stride := (← u32).toNat
    let off := (← u32).toNat
    let mask ← byte
    let lane ← byte
    guard (j ≤ n && size == 16 && stride > 0 && mask == noMask && lane == noMask)
    -- No scalar binding for the 128-bit payload.
    if tag == opSimdStore then return [.store 16 a j stride off n]
    return [.load (n+1) 16 false a j stride off]
  if tag == opSimdFromGpr then
    let a ← val
    return [.call none (toV (width ts[a]!)) [a]]
  if tag == opSimdToGpr then
    let d ← val
    let bytes ← byte
    guard (bytes == 4 || bytes == 8)
    return [.call (some d) (fromV (if bytes == 4 then .w32 else .w64)) []]
  if tag == opCopy || tag == opCast then
    let d ← val
    let a ← val
    let t := ts[d]!
    let u := ts[a]!
    if fp t && fp u then
      if t == u then return []
      return [.call none (unaryFP (width t) .convert) []]
    if fp t then return [.call none (convert true (width t) (width u) (!isSigned u)) [a]]
    if fp u then
      if t == tyBool then return [.call (some d) (compareFP (width u) false) [],.unop d (.fpTest .ne) d]
      return finish t d (.call (some d) (convert false (width u) (width t) (!isSigned t)) [])
    if tag == opCopy then
      if t == tyBool && u != tyBool then return [.cast d (.bit false) a]
      if bits t < bits u then return [normalize t d a]
      return [.copy d a]
    if t == tyBool && u != tyBool then return [.cast d .toBool a]
    if bits t == 64 || u == tyBool ||
        (if isSigned u then isSigned t && bits t ≥ bits u
         else bits t > bits u || (bits t == bits u && !isSigned t)) then return [.copy d a]
    return [normalize t d a]
  if tag == opUnop then
    let kind ← byte
    let d ← val
    let a ← val
    let t := ts[d]!
    if fp t && kind == unNeg then return [.call none (unaryFP (width t) .neg) []]
    match kind with
    | unNeg => return finish t d (.unop d (.minus (width t)) a)
    | unNot => return [.unop d .neg a]
    | unBitNot =>
      if t == tyBool || ts[a]! == tyBool then return [.unop d (.bit true) a]
      return finish t d (.unop d (.inv (width t)) a)
    | _ => failure
  if tag == opLoad || tag == opStore || tag == opLoadGlobal || tag == opStoreGlobal then return ← memory ts tag
  if tag == opCopyPair then
    let d ← val
    let a ← val
    guard (d%2 == 0 && a%2 == 0 && d+1 < n && a+1 < n)
    return [.copy d a,.copy (d+1) (a+1)]
  if tag == opBit then
    let kind ← byte
    let width ← byte
    guard (width == 32 || width == 64)
    let w := if width == 32 then Arm64Width.w32 else .w64
    let d ← val
    let a ← val
    let bits := fun op => IrOp.unop d (Op.bitop op w) a
    let ops ← match kind with
      | bitSwap => pure [bits .rev]
      | bitRev16 => pure [bits .rev16]
      | bitRbit => pure [bits .rbit]
      | bitClz => pure [bits .clz]
      | bitCtz => pure [bits .rbit,.unop d (.bitop .clz w) d]
      | bitPopcnt => pure [.call none (toV w) [a],if width == 32 then .cast d .narrow a else .copy d a,
          .unop d (.lanes .cnt) d,.unop d (.lanes .addv) d,.cast d .narrow d]
      | _ => failure
    return if width == 32 && ts[d]! != tyU32 then ops ++ [normalize ts[d]! d d] else ops
  if tag == opGlobalAddr then return globalAddress (← val) (n+2) (← name)
  if tag == opMin || tag == opMax then
    let d ← val
    let a ← val
    let b ← val
    if fp ts[d]! then
      let w := width ts[d]!
      let cc := if tag == opMin then Arm64Cond.mi else .gt
      let op := if tag == opMin then ScalarFP.fmin else .fmax
      return [.call (some d) (compareFP w true) [],.unop d (.fpTest cc) d,
        .call none (binaryFP w op) [],.call none (selectFP w) [d]]
    let sx := isSigned ts[d]! || isSigned ts[a]! || isSigned ts[b]!
    let cc : Arm64Cond := if tag == opMin then (if sx then .lt else .lo) else (if sx then .gt else .hi)
    return [.binop d (.minmax cc) a b]
  operation ts homes tag

private def dependencies : U → Option Nat × List Nat
  | .record d _ => (none,[d])
  | .const d _ | .reloc d .. => (some d,[])
  | .copy d a | .unop d _ a | .cast d _ a => (some d,[a])
  | .binop d _ a b => (some d,[a,b])
  | .select d _ a b c => (some d,[a,b,c])
  | .load d _ _ a b .. => (some d,[a,b])
  | .store _ a b _ _ c => (none,[a,b,c])
  | .call d _ xs => (d,xs)

private def edges : Exit → List Edge
  | .br e => [e]
  | .condBr _ t f => [t,f]
  | .switch _ d cs => d :: cs
  | _ => []

private def mapEdges (f : Edge → Option Edge) : Exit → Option Exit
  | .br e => do pure (.br (← f e))
  | .condBr c t n => do pure (.condBr c (← f t) (← f n))
  | .switch x d cs => do pure (.switch x (← f d) (← cs.mapM f))
  | other => some other

/-- Inlined returns can leave an empty unreachable join. Project the CFG
    from the entry, following *all* successors independent of the machine
    code. An `.unreachable` terminator on a live path still fails. -/
private def reachable (ir : Proc) (pcs : Array Nat) : Option (Proc × Array Nat) := do
  -- Validate arity and order even for arguments that will be discarded.
  for b in ir.blocks do
    for e in edges b.exit do
      let target ← ir.blocks[e.target]?
      guard (e.moves.map Prod.fst == target.params)
  let mut seen : Std.HashSet Nat := {}
  let mut queued : Std.HashSet Nat := ({} : Std.HashSet Nat).insert 0
  let mut todo := #[0]
  -- Each block is pushed at most once.
  for _ in [:ir.blocks.size + 1] do
    let some i := todo.back? | break
    todo := todo.pop
    if seen.contains i then continue
    seen := seen.insert i
    let b ← ir.blocks[i]?
    for e in edges b.exit do
      if !queued.contains e.target then
        queued := queued.insert e.target
        todo := todo.push e.target
  guard todo.isEmpty
  if seen.size == ir.blocks.size then return (ir,pcs)
  let mut ren : Std.HashMap Nat Nat := {}
  let mut starts := #[]
  for i in [:ir.blocks.size] do
    if seen.contains i then
      ren := ren.insert i starts.size
      starts := starts.push (← pcs[i]?)
  let edge := fun (e : Edge) => do pure {e with target := ← ren[e.target]?}
  let mut blocks := #[]
  for i in [:ir.blocks.size] do
    if !seen.contains i then continue
    let b ← ir.blocks[i]?
    let tail ← mapEdges edge b.exit
    blocks := blocks.push {b with exit := tail}
  return ({ir with blocks},starts)

/-- Demand each half of a fat copy independently. A rename consumed only
    by dead edge arguments cannot require a physical move. Propagate demand
    through cycles before looking at any allocation hints. -/
private def pruneRenames (ir : Proc) : Option Proc := do
  let mut deps : Std.HashMap Nat (List Nat) := {}
  let mut todo := #[]
  let mut used : Std.HashSet Nat := {}
  for b in ir.blocks do
    for op in b.ops do
      match op with
      | .copy d a | .cast d _ a =>
        if d != a then deps := deps.insert d (a :: deps.getD d [])
      | .record _ (.home _) => pure ()
      | _ => for id in (dependencies op).2 do todo := todo.push id
    match b.exit with
    | .condBr id .. | .switch id .. | .ret (some id) => todo := todo.push id
    | .tailCallTable id _ _ xs =>
      todo := todo.push id
      for a in xs do todo := todo.push a
    | _ => pure ()
    for e in edges b.exit do
      for (d,a) in e.moves do deps := deps.insert d (a :: deps.getD d [])
  for _ in [:4194304] do
    let some id := todo.back? | break
    todo := todo.pop
    if used.contains id then continue
    used := used.insert id
    for u in deps.getD id [] do todo := todo.push u
  guard todo.isEmpty
  let keep := fun (op : U) => match op with
    | .copy d a | .cast d _ a => d == a || used.contains d
    | .record d (.home _) => !deps.contains d || used.contains d
    | _ => true
  return {ir with blocks := ir.blocks.map fun b => {b with ops := b.ops.filter keep}}

/-- Propose literal bindings across cuts, including casts with no physical
    home. Every incoming edge still has to establish each literal. -/
private def literals (ir : Proc) : Std.HashMap Nat X := Id.run do
  let mut known : Std.HashMap Nat X := {}
  for b in ir.blocks do
    for op in b.ops do
      let some d := (dependencies op).1 | continue
      let k := match op with
        | .const _ k => some k
        | .copy _ a => known[a]?
        | .cast _ f a | .unop _ f a => if foldable f then (known[a]?).map (fun x => eval f x 0 0) else none
        | _ => none
      known := if let some k := k then known.insert d k else known.erase d
  return known

/-- Infer imports independently of the allocator. Each (block,value) is
    propagated once. A missing hint supplies no fact: a demanded operand
    then makes the symbolic summary or an incoming edge fail. -/
private def imports (ir : Proc) (physical := false) : Option (Array (Std.HashSet Nat)) := do
  let n := ir.blocks.size
  let mut defs : Array (Std.HashSet Nat) := #[]
  let mut pred : Array (List (Nat × Edge)) := Array.replicate n []
  let mut seen : Array (Std.HashSet Nat) := Array.replicate n {}
  let mut todo := #[]
  for bi in [:n] do
    let some b := ir.blocks[bi]? | continue
    let mut localDefs : Std.HashSet Nat := {}
    for op in b.ops do
      let (d,uses) := dependencies op
      if !(physical && (match op with | .call _ f _ => !f.contains '\x00' | _ => false)) then
        for u in uses do
          if !localDefs.contains u then todo := todo.push (bi,u)
      if let some id := d then localDefs := localDefs.insert id
    defs := defs.push localDefs
    match b.exit with
    | .ret (some x) => if !physical then todo := todo.push (bi,x)
    | .condBr x .. | .switch x .. => todo := todo.push (bi,x)
    | .tailCallTable x _ _ xs =>
      todo := todo.push (bi,x)
      if !physical then for a in xs do todo := todo.push (bi,a)
    | _ => pure ()
    for e in edges b.exit do pred := pred.modify e.target ((bi,e) :: ·)
  -- Bound total work even for adversarial graphs. Exhaustion rejects the
  -- witness instead of accepting a partially propagated set of imports.
  for _ in [:4194304] do
    let some (bi,u) := todo.back? | break
    todo := todo.pop
    if bi == 0 || seen[bi]!.contains u || defs[bi]!.contains u then continue
    seen := seen.modify bi (·.insert u)
    for (fromBlock,e) in pred[bi]! do
      let arg := e.moves.lookup u
      if !physical || arg.isNone then todo := todo.push (fromBlock,arg.getD u)
  guard todo.isEmpty
  return seen

/-- Mallow may pass unused values around a cycle even though they have no
    allocation. Project out only parameters with no IR use on any downstream
    path. Perform this before assigning live imports to their homes. -/
private def project (ir : Proc) (live : Array (Std.HashSet Nat)) : Option Proc := do
  let edge := fun (e : Edge) =>
    some {e with moves := e.moves.filter (fun p => live[e.target]!.contains p.1)}
  let mut blocks := #[]
  for bi in [:ir.blocks.size] do
    let b ← ir.blocks[bi]?
    let tail ← mapEdges edge b.exit
    let params := b.params.filter (live[bi]!.contains ·)
    blocks := blocks.push {b with params, exit := tail}
  return {ir with blocks}

-- Decode the source arrangement independently through the same Lean
-- instruction table that generates the assembler's accepted forms.
private def vectorTable : Std.HashMap String VectorOp :=
  Std.HashMap.ofList (vectorForms.map fun f => (String.intercalate "." (f.name :: f.lanes),f.op))

private def action (key : String) (xs : List Nat) : Option VectorAction := do
  let vr := fun (i : Nat) => vecRegs[i]?
  if key == "ldr" then return .load (← vr (← xs.head?))
  if key == "str" then return .store (← vr (← xs.head?))
  let d :: n :: rest := xs | failure
  let d ← vr d
  let n ← vr n
  match ← vectorTable[key]?,rest with
  | .neon .tbl2 arr,[s,m] =>
    guard (s == (n.code.toNat+1)%32)
    return .neon .tbl2 arr d n (← vr m)
  | .neon op arr,[m] => return .neon op arr d n (← vr m)
  | .moveV arr,[] => return .neon .orr arr d n n
  | .extract full,[m,k] =>
    guard (k < (if full then 16 else 8))
    return .extract full d n (← vr m) (.ofNat 4 k)
  | .shift .uxtl bits,[] => return .shift .uxtl d n (.ofNat 7 bits)
  | .shift op bits,[k] =>
    guard (if op.left then k < bits else 0 < k && k ≤ bits)
    return .shift op d n (.ofNat 7 (if op.left then bits+k else 2*bits-k))
  | .crypto2 op,[] => return .crypto2 op d n
  | .crypto3 op,[m] => return .crypto3 op d n (← vr m)
  | .vec8 op,[] => return .vec8 op d n
  | _,_ => failure

private def readSimd (start stop : Nat) : WireDecode (Nat × VectorAction) := do
  let tail := (← byte).toNat
  guard (tail ≤ 1 && start + tail < stop)
  let key ← name
  let n := (← byte).toNat
  guard (n ≤ 4)
  let mut args := []
  for _ in [:n] do args := (← byte).toNat :: args
  let some op := action key args.reverse | failure
  return (stop-tail-1,op)

structure Witness where
  name : String
  ir : Proc
  cert : Cert
  lanes : LaneRows
  scalars : Core.ScalarFp.Rows

private def readProc (fmt : Format) (q : Arm64Policy) (code : Array Arm64Insn) : WireDecode Witness := do
  let lo := q.start
  let hi := q.stop
  let depth := frameDepth code lo hi
  let n ← count 524288
  guard (n % 2 == 0 && lo < hi)
  let mut ts := #[]
  let mut homes := #[]
  for _ in [:n] do
    let t ← byte
    guard (t ≤ armTyV128)
    ts := ts.push t
    homes := homes.push (← home depth t)
  let allParams ← ids n maxWords
  guard allParams.Nodup
  let layout := stackParams fmt ts allParams
  guard (layout.map (fun (isFP,off,size) => (off,if fmt == .elf && !isFP then 8 else size)) == q.args.reverse)
  let params := gpWords ts allParams
  let incoming := layout.filterMap fun (isFP,slot) => if isFP then none else some slot
  let mut calls : Std.HashMap String (List (Nat × Nat)) := {}
  -- Signed and boolean caller-stack homes are reloaded in later blocks.
  -- Carry their unextended input across cuts, as on x86-64.
  let raw := fun id => match homes[id]?.join with
    | some (.frameSlot j) =>
      if depth ≤ slotOff j && [tyI8,tyI16,tyI32,tyBool].contains ts[id]! then n+4+id else id
    | _ => id
  let args := params.map raw
  let nb ← count 65536
  guard (nb > 0)
  let mut lanes := []
  let mut scalars := []
  let mut pcs := #[]
  let mut blocks := #[]
  for bi in [:nb] do
    let pc := lo + (← u32).toNat
    guard (pc ≤ hi && (bi != 0 || pc == lo))
    pcs := pcs.push pc
    let ps ← ids n
    guard (ps.length == (Std.HashSet.ofList ps).size)
    let mut ops := [IrOp.const (O := Op) n 0]
    for id in params, i in [:params.length] do
      if bi == 0 || raw id != id then
        -- An unsigned stack load is already zero-extended to 64 bits.
        let t := ts[id]!
        if i < 8 || [tyI8,tyI16,tyI32,tyBool].contains t then ops := normalize t id (raw id) :: ops
    -- A shared expression DAG can denote an exponentially large tree
    -- (e.g. x := x+x). Bound structural comparison work before expanding it.
    let mut sizes : Std.HashMap Nat Nat := {}
    let mut budget := 4194304
    -- Deferred comparisons run at each consumer, after any effects in
    -- the SELECT arms. Keep their replies local to this block.
    let mut pending : Std.HashMap Nat (List U) := {}
    let mut prev := pc
    for _ in [:(← count 32768)] do
      let atPC := lo + (← u32).toNat
      guard (prev ≤ atPC && atPC ≤ hi)
      let first ← byte
      if first == opScalarFp then
        let some op := Core.ScalarFp.Op.parse (← name) | failure
        let dbl ← byte
        guard (dbl ≤ 1 && prev < atPC)
        let row : Core.ScalarFp.Row := ⟨op,dbl == 1,(← byte).toNat,(← byte).toNat,(← byte).toNat,(← byte).toNat⟩
        -- Allocation may surround the arithmetic with moves or spills.
        -- Only the PC comes from the code. The source supplies every operand.
        let pos := ((List.range (atPC-prev)).find? fun j =>
          (code[prev+j]?.bind fpView).isSome).getD 0
        scalars := (prev+pos,row) :: scalars
      if first == opSimd then
        let row ← readSimd prev atPC
        lanes := row :: lanes
        ops := .record n row.1 :: ops
      prev := atPC
      let tag ← if first == opSimd || first == opScalarFp then byte else pure first
      let mut seq := []
      if tag == opCall then
        let (f,slots,body) ← readCall fmt q.targets ts
        guard (calls.getD f slots == slots)
        calls := calls.insert f slots
        seq := body
      else seq ← readOp ts homes tag
      if let [.call _ _ _,.unop d (.fpFlagsOf _) _] := seq then
        pending := pending.insert d seq
        continue
      if let some first := seq.head? then
        for id in (dependencies first).2 do
          if let some cmp := pending[id]? then seq := cmp ++ seq
      for op in seq do
        let (d,uses) := dependencies op
        let cost := uses.foldl (fun k id => k + sizes.getD id 1) 1
        guard (cost ≤ budget)
        budget := budget - cost
        if let some id := d then
          let leaf := match op with
            | .load .. | .call .. | .reloc .. => true
            | _ => false
          sizes := sizes.insert id (if leaf then 1 else cost)
        ops := op :: ops
      if first == opScalarFp then ops := .record n atPC :: ops
      if let [.copy d _, .copy _ _] := seq then
        if homes[d]?.join.isSome then ops := .record d atPC :: ops
      if let some op := seq.getLast? then
        if let some d := (dependencies op).1 then
          if homes[d]?.join.isSome then
            if let .binop _ o a b := op then
              if o == .andThen || o == .orElse then
                ops := .binop (n+1) (.cmp .ne) a n :: ops
                ops := .binop (n+2) (.cmp .ne) b n :: ops
                ops := .binop d (.alu (if o == .andThen then .and else .orr) .w64) (n+1) (n+2) :: ops
            if let .unop _ .neg a := op then ops := .binop d (.cmp .eq) a n :: ops
            ops := .record d atPC :: ops
    let tail ← exitField ts n nb
    if let .condBr id .. := tail then
      if let some cmp := pending[id]? then ops := cmp.reverse ++ ops
    blocks := blocks.push (Block.mk ps ops.reverse tail)
  let some (ir,starts) := reachable ⟨args,blocks⟩ pcs | failure
  let some ir := pruneRenames ir | failure
  let known := literals ir
  let some live := imports ir | failure
  let some ir := project ir live | failure
  -- The move scheduler can recreate small constants for argument moves,
  -- returns and edge substitutions. Require the register as well wherever
  -- an instruction reads it directly. Both forms are proved on entry.
  let some physical := imports ir true | failure
  let mut cuts := #[]
  for bi in [:ir.blocks.size] do
    let mut hs := []
    if bi == 0 then hs := args.zip (passed incoming args.length)
    else
      let ids := live[bi]!.toList
      let location := fun id => homes[if id ≥ n+4 then id-(n+4) else id]?.join
      -- A rematerialized constant can share its original register with a
      -- later live word. Keep the literal obligation on every incoming
      -- edge, but let the live word own the register. Any subsequent
      -- register use must still match the actual machine computation.
      let mut occupied : Std.HashSet UInt32 := {}
      for id in ids do
        if let some (.reg r) := location id then
          if !known.contains id then occupied := occupied.insert r.code
      for id in ids do
        let loc := location id
        let literal := known[id]?
        if let some h := loc then
          let reused := match h with
            | .reg r => occupied.contains r.code
            | _ => false
          if (physical[bi]!.contains id && !reused) || !(literal.any fun k => k.toNat ≤ 65535) ||
              (h matches .imm _) then hs := (id,h) :: hs
        if let some k := literal then
          if !(loc matches some (.imm _)) then hs := (id,.imm k) :: hs
    cuts := cuts.push (Core.CfgTv.Cut.mk starts[bi]! hs)
  let cert : Cert := ⟨⟨lo,hi,cuts,homes.push (some (.imm 0))⟩,incoming,q.targets⟩
  -- Even the omitted FP slots must be disjoint from surviving GP homes.
  for (f,_) in calls do guard (callApart cert (outgoing q.targets f))
  let targets := q.targets.map fun t =>
    if let some slots := calls[t.name]? then {t with args := slots.reverse} else t
  return ⟨q.name,ir,{cert with targets},lanes.reverse,scalars.reverse⟩

private def readModule (fmt : Format) (p : Arm64Policy) (o : ObjectSpec) : WireDecode (List Witness) := do
  guard ((← u32) == armMagic)
  let ps := policies p o
  guard ((← count) == ps.length)
  let mut checked := []
  for q in ps do
    let nm ← name
    guard (nm == q.name)
    let reason ← byte
    -- Stack arguments are checked on ARM64. Reject the retired skip code.
    guard ([checkedRow,skipUnsafe,skipFuel,skipGuard,skipStorage,skipType,
      skipAsm,skipIntrinsic,skipExtended,armSkipShortCircuitFp].contains reason)
    if reason == checkedRow then checked := (← readProc fmt q o.code) :: checked
  guard ((← get).remaining == 0)
  return checked.reverse

def decode (tv : ByteArray) (fmt : Format) (p : Arm64Policy) (o : ObjectSpec) : Option (List Witness) :=
  ((readModule fmt p o).run ⟨tv,0⟩).map Prod.fst

def valid (o : ObjectSpec) (w : Witness) :=
  checkLanes o.code w.cert w.lanes && checkFp o.code w.cert.start w.cert.stop w.scalars &&
    checkArm64CfgTv w.ir o.code w.cert

@[export mw_lean_check_arm64_cfg_tv]
def status (tv policy cert bytes : ByteArray) : UInt32 :=
  match decodeArm64Policy policy,decodeArm64Cert cert with
  | some (f,p),some (o,c) =>
    match decode tv f p o with
    | some ws => if arm64_checkObject f p c o bytes && ws.all (valid o) then 0 else 1
    | _ => 2
  | _,_ => 2

/-- The success code exported through the C bridge entails both object
    safety and translation validation for every checked policy row. -/
theorem status_sound {tv policy cert bytes} (ok : status tv policy cert bytes = 0) :
    ∃ f p o c ws, decodeArm64Policy policy = some (f,p) ∧ decodeArm64Cert cert = some (o,c) ∧
      decode tv f p o = some ws ∧ arm64_checkObject f p c o bytes = true ∧
      ∀ w ∈ ws, valid o w = true := by
  unfold status at ok
  split at ok
  · rename_i f p o c hp hc
    split at ok
    · rename_i ws hw
      split at ok
      · rename_i accept
        obtain ⟨file,checked⟩ := Bool.and_eq_true_iff.mp accept
        exact ⟨f,p,o,c,ws,hp,hc,hw,file,List.all_eq_true.mp checked⟩
      · contradiction
    · contradiction
  · contradiction

theorem status_guarantees {tv policy cert bytes f p o c ws}
    (ok : status tv policy cert bytes = 0)
    (hp : decodeArm64Policy policy = some (f,p)) (hc : decodeArm64Cert cert = some (o,c))
    (hw : decode tv f p o = some ws) {w} (checked : w ∈ ws) :
    canonical f o = some bytes ∧
    (∃ parsed, parse f bytes = some parsed ∧ WordMatch bytes parsed o) ∧
    ∀ (im : Image), im.code = o.code → ∀ n v s,
      s.pc = im.base + 4*w.cert.start →
      (∀ arg ∈ w.ir.params.zip (passed w.cert.incoming w.ir.params.length), value s arg.2 = v arg.1) →
      Simulates (model im w.cert) w.ir im.code w.cert.toBlockHomeCert n 0 v s := by
  obtain ⟨f',p',o',c',ws',hp',hc',hw',file,all⟩ := status_sound ok
  rw [hp] at hp'
  rw [hc] at hc'
  cases hp'; cases hc'
  rw [hw] at hw'
  cases hw'
  exact arm64_checkObject_cfg_tv_sound file (Bool.and_eq_true_iff.mp (all w checked)).2

@[export mw_lean_explain_arm64_cfg_tv]
def explain (tv policy cert bytes : ByteArray) : String := Id.run do
  let some (f,p) := decodeArm64Policy policy | return "ARM64 CFG-TV malformed policy"
  let some (o,c) := decodeArm64Cert cert | return "ARM64 CFG-TV malformed certificate"
  let some ws := decode tv f p o | return "ARM64 CFG-TV malformed A6T1 or policy mismatch"
  if !arm64_checkObject f p c o bytes then return explainArm64Object policy cert bytes
  for w in ws do
    if valid o w then continue
    for (pc,row) in w.lanes do
      if o.code[pc]?.bind vectorView != some row then
        return s!"ARM64 CFG-TV '{w.name}' PC {pc}: SIMD {repr row} mismatch"
    if !checkLanes o.code w.cert w.lanes then return s!"ARM64 CFG-TV '{w.name}': unexpected SIMD instruction"
    if !checkFp o.code w.cert.start w.cert.stop w.scalars then return s!"ARM64 CFG-TV '{w.name}': scalar FP operand or opcode mismatch"
    for b in [:w.ir.blocks.size] do
      if !checkBlock (model emptyImage w.cert) w.ir o.code w.cert.toBlockHomeCert b then
        let pc := (w.cert.cuts[b]?.map (·.pc)).getD 0
        return s!"ARM64 CFG-TV '{w.name}' block {b}, PC {pc}: value, call or edge mismatch"
    return s!"ARM64 CFG-TV '{w.name}': invalid entry or block table"
  return "ARM64 CFG-TV rejected"

end MallowCert.Arm64.Cfg
