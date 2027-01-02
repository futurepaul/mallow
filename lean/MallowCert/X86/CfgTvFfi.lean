import MallowCert.CfgTvWire
import MallowCert.X86.CfgTv
import MallowCert.Ffi

namespace MallowCert.X86.Cfg
open Core.CfgTv WireReader CfgTvWire

/- X6T1. All counts and IDs are LE u32. Each source value gets two IDs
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

private def home : WireDecode (Option H) := do
  let x := (← u32).toNat
  if x == homeAbsent.toNat then return none
  if x == homeImm.toNat then return some (.imm (BitVec.ofNat 64 (← u64).toNat))
  if x < 16 && x != 7 then return some (.reg (← Reg.ofNat? x))
  guard (homeFrame.toNat ≤ x && x < x86HomeCaller.toNat + x86MaxWords.toNat)
  return some (.frameSlot (x-homeFrame.toNat))

private def edge (n blocks : Nat) : WireDecode Edge := do
  let dest ← idField blocks
  let mut moves := []
  for _ in [:(← count)] do moves := (← idField n,← idField n) :: moves
  return ⟨dest,moves.reverse⟩

private def exitField (n blocks : Nat) (ren : Std.HashMap String String) : WireDecode Exit := do
  match ← byte with
  | exitVoid => return .ret none
  | exitValue => return .ret (some (← idField n))
  | exitBr => return .br (← edge n blocks)
  | exitCondBr => return .condBr (← idField n) (← edge n blocks) (← edge n blocks)
  | exitSwitch =>
    let idx ← idField n
    let defEdge ← edge n blocks
    let k ← count 4096
    guard (0 < k)
    let mut cs := []
    for _ in [:k] do cs := (← edge n blocks) :: cs
    return .switch idx defEdge cs.reverse
  | exitTailCallTable =>
    let idx ← idField n
    let defRaw ← name
    let defName := ren.getD defRaw defRaw
    let k ← count 4096
    guard (0 < k)
    let mut ts := []
    for _ in [:k] do
      let raw ← name
      ts := (ren.getD raw raw) :: ts
    let args ← ids n 6
    return .tailCallTable idx defName ts.reverse args
  | exitUnreachable => return .unreachable
  | _ => failure

abbrev U := IrOp Op

private def width (t : UInt8) := if t == tyU32 || t == tyI32 then Width.w32 else .w64
private def isSigned (t : UInt8) := t == tyI8 || t == tyI16 || t == tyI32 || t == tyI64
private def bits (t : UInt8) := if t == tyBool then 1 else if t == tyU64 then 64 else 8 * 2^((t.toNat-1)/2)

-- The ABI defines only the low byte of a boolean. A cast from an
-- integer, in contrast, tests the entire word.
private def normalize (t : UInt8) (d a z : Nat) : List U :=
  match t with
  | tyU8 => [.cast d (.zx .w8) a]
  | tyI8 => [.cast d (.sx .w8) a]
  | tyU16 => [.cast d (.zx .w16) a]
  | tyI16 => [.cast d (.sx .w16) a]
  | tyU32 => [.cast d (.zx .w32) a]
  | tyI32 => [.cast d (.sx .w32) a]
  | tyBool => [.cast d (.zx .w8) a,.binop d (.boolOf .ne .w32) d z]
  | _ => [.copy d a]

private def narrow (t : UInt8) (d a n : Nat) : List U :=
  let k := n+3
  match t with
  | tyU8 | tyU16 => [.const k (if t == tyU8 then 255 else 65535),.binop d (.alu .and .w64) a k]
  | tyI8 | tyI16 => [.const k (if t == tyI8 then 56 else 48),.binop d (.alu .shl .w64) a k,
               .binop d (.alu .sar .w64) d k]
  | tyBool => [.binop d (.boolOf .ne .w64) a n]
  | _ => normalize t d a n

private def finish (t : UInt8) (d n : Nat) (op : U) : List U :=
  if t == tyU64 || t == tyU32 || t == tyI64 then [op] else op :: narrow t d d n

-- XMM values do not enter scalar expressions.
-- Private FP spills use MOVQ through a GPR, so their eight-byte words
-- must survive exactly the same slot and clobber checks as integer spills.
private def fp (t : UInt8) := t == tyF32 || t == tyF64
private def fpBytes (t : UInt8) := if t == tyF64 then 8 else 4
private def intoVec (a : Nat) : U := .call none inputTag [a]
private def fromVec (d : Nat) (bytes := 8) : U := .call (some d) (outputTag bytes) []
private def reload (hs : Array (Option H)) (a : Nat) : List U :=
  if hs[a]?.join.isSome then [intoVec a] else []
private def spill (hs : Array (Option H)) (d : Nat) : List U :=
  if hs[d]?.join.isSome then [fromVec d] else []
private def bitsIn (hs : Array (Option H)) (a tmp : Nat) : List U :=
  if hs[a]?.join.isSome then [.copy tmp a] else [fromVec tmp]
private def bitsOut (hs : Array (Option H)) (d tmp : Nat) : List U :=
  if hs[d]?.join.isSome then [.copy d tmp] else [intoVec tmp]

-- Match the actual CMOV conditions, including the unordered correction
-- for equality. LT/LE reverse the opaque operands before UCOMIS.
private def fpCompare (n d : Nat) (t kind : UInt8) : List U :=
  let first := if kind ≤ binNe then Cond.eq else if kind == binLt || kind == binGt then .gtU else .ltU
  let inv := kind == binLe || kind == binGe
  let init : List U := [.call (some (n+1)) (compareTag (t == tyF64)) [],
    .const (n+2) 1,.unop (n+3) (.fpCond first) (n+1),
    .select d (.choose .w32) (n+3) (if inv then n else n+2) (if inv then n+2 else n)]
  if kind > binNe then init else
    init ++ [.unop (n+3) (.fpCond .ltU) (n+1),.select d (.choose .w32) (n+3) n d] ++
      (if kind == binNe then [.binop d (.alu .xor .w32) d (n+2)] else [])

private def fpCast (ts : Array UInt8) (hs : Array (Option H)) (d a : Nat) : List U :=
  let n := ts.size
  let t := ts[d]!
  let u := ts[a]!
  if fp u && fp t then
    if t != u then reload hs a ++ spill hs d
    else if hs[a]?.join.isSome then bitsOut hs d a else spill hs d
  else if fp u then
    let start := reload hs a ++ [fromVec d (if t == tyI32 then 4 else 8)]
    if t != tyU64 then start ++ normalize t d d n else
    -- Unsigned conversion selects the corrected upper-half candidate.
    start ++ [.const (n+1) (if u == tyF64 then 0x43e0000000000000 else 0x5f000000),
      intoVec (n+1),fromVec (n+1),.const (n+2) 0x8000000000000000,
      .binop (n+1) (.alu .xor .w64) (n+1) (n+2),
      .call (some (n+2)) (compareTag (u == tyF64)) [],.unop (n+2) (.fpCond .ltU) (n+2),
      .select d (.choose .w64) (n+2) d (n+1)]
  else if u == tyU64 then
    [intoVec a,.const (n+1) 1,.binop (n+2) (.alu .shr .w64) a (n+1),
      .binop (n+1) (.alu .and .w64) a (n+1),.binop (n+2) (.alu .or .w64) (n+2) (n+1),
      intoVec (n+2),fromVec (n+1) (fpBytes t),fromVec (n+2) (fpBytes t),
      .binop (n+3) (.cmp .sign .w64) a n,.select (n+1) (.choose .w64) (n+3) (n+2) (n+1)] ++
      bitsOut hs d (n+1)
  else (if u == tyU32 then [.cast (n+1) (.zx .w32) a,intoVec (n+1)] else [intoVec a]) ++ spill hs d

-- SSE2 rounding crosses the bank several times. Check sign restoration,
-- the exponent threshold and both conditional moves on the returned bits.
private def fpRound (hs : Array (Option H)) (n d a : Nat) (t : UInt8) (adjust : Bool) : List U :=
  let dbl := t == tyF64
  let w := if dbl then Width.w64 else .w32
  let bytes := fpBytes t
  let x := n+1
  let y := n+2
  let z := n+3
  let correction : List U := if !adjust then [] else
    [.const z (if dbl then 0x3ff0000000000000 else 0x3f800000),intoVec z,
      .call (some z) (compareTag dbl) [],fromVec y bytes,
      .unop z (.fpCond .gtU) z,.select x (.choose w) z y x]
  reload hs a ++ [fromVec x,intoVec x,fromVec x bytes] ++ correction ++
    [fromVec y bytes,.const z (if dbl then 0x8000000000000000 else 0x80000000),
     .binop z (.alu .and w) z y,.binop x (.alu .or w) x z,
     if dbl then .copy z y else .cast z (.zx .w32) y,
     .const d 1,.binop z (.alu .shl w) z d,.const d (if dbl then 53 else 24),
     .binop z (.alu .shr w) z d,.const d (if dbl then 1075 else 150),
     .binop z (.cmp .ltU w) z d,.select x (.choose w) z x y] ++ bitsOut hs d x

private def binary (ts : Array UInt8) (homes : Array (Option H)) (tag : UInt8) (d a b : Nat) : Option (List U) := do
  let t := ts[d]!
  let n := ts.size
  if fp ts[a]! then
    guard (ts[a]! == ts[b]! && (tag ≤ binDiv || (binEq ≤ tag && tag ≤ binGe)))
    let inputs := reload homes a ++ reload homes b
    return inputs ++ (if tag ≤ binDiv then spill homes d else fpCompare n d ts[a]! tag)
  let w := width t
  let sx := isSigned ts[a]! || isSigned ts[b]!
  let live := homes[d]?.join.isSome
  if tag == binAnd || tag == binOr then
    if !live then return [.binop d (if tag == binAnd then .andThen else .orElse) a b]
    return [.binop (n+1) (.boolOf .ne .w64) a n,.binop (n+2) (.boolOf .ne .w64) b n,
      .binop d (.alu (if tag == binAnd then .and else .or) .w32) (n+1) (n+2)]
  if tag ≥ binEq then
    let cc ← match tag with
      | binEq => pure Cond.eq
      | binNe => pure .ne
      | binLt => pure (if sx then .ltS else .ltU)
      | binLe => pure (if sx then .leS else .leU)
      | binGt => pure (if sx then .gtS else .gtU)
      | binGe => pure (if sx then .geS else .geU)
      | _ => failure
    if live then return [.binop d (.boolOf cc .w64) a b]
    -- Only a rematerialized immediate can change operand order. A word
    -- computed from constants may still have a normal register home.
    let imm := fun i => match homes[i]?.join with
      | some (.imm x) => fitsImm (.lit x)
      | _ => false
    if imm a && !imm b then return [.binop d (.flagsOf (mirror cc)) b a]
    return [.binop d (.flagsOf cc) a b]
  if tag == binDiv || tag == binRem then
    let hi := if sx then IrOp.unop (n+1) (Op.sign w) a else .const (n+1) 0
    return hi :: finish t d n (.select d (.divide sx (tag == binRem) w) a (n+1) b)
  let right := if isSigned ts[a]! || isSigned t then AluOp.sar else .shr
  let o ← match tag with
    | binAdd => pure (Op.alu .add w)
    | binSub => pure (.alu .sub w)
    | binMul => pure (.mul w)
    | binBitAnd => pure (.alu .and w)
    | binBitOr => pure (.alu .or w)
    | binBitXor => pure (.alu .xor w)
    | binShl => pure (.alu .shl w)
    | binShr => pure (.alu right w)
    | _ => failure
  let op := IrOp.binop d o a b
  return if tag ≤ binMul || tag == binShl || t == tyI32 then finish t d n op else [op]

private def memory (ts : Array UInt8) (hs : Array (Option H)) (tag : UInt8) (baseRid : Nat) : WireDecode (List U) := do
  let n := ts.size
  let d ← idField n
  let store := tag == opStore || tag == opStoreGlobal || tag == x86OpStoreLayout || tag == x86OpStoreFloat
  let mut setup := []
  let mut a := n+1
  let mut sx := isSigned ts[d]!
  if tag == opLoadGlobal || tag == opStoreGlobal then
    let gid := baseRid + (← u32).toNat
    setup := [IrOp.reloc a (toString gid) false]
    let flag ← byte
    guard (flag == flagUnsigned || flag == flagSigned)
    sx := flag == flagSigned
  else a ← idField n
  let mut j := (← u32).toNat
  guard (j ≤ n)
  let size := (← byte).toNat
  let mut stride := (← u32).toNat
  let off := (← u32).toNat
  guard ([1,2,4,8].contains size && stride > 0)
  -- A rematerialized index can remove the SIB even for a large stride.
  -- The hint selects the shape only. The IR still supplies the index.
  if tag == x86OpLoadLayout && fp ts[d]! then
    if let some (.imm k) := hs[j]?.join then
      let disp := k.toInt * stride + off
      if -2147483648 ≤ disp && disp ≤ 2147483647 then
        guard (size == fpBytes ts[d]!)
        return foldedLayoutLoad n a j size stride off ++ spill hs d
  if ![1,2,4,8].contains stride then
    if tag ≥ x86OpLoadLayout && stride != 2^stride.log2 then
      -- Binary expansion of a layout stride. The high bit represents the
      -- initial index, each following bit doubles it and optionally adds j.
      let mut prev := j
      let mut shift := 0
      for i in [:stride.log2] do
        let pos := stride.log2 - i - 1
        shift := shift + 1
        if pos == 0 || stride.testBit pos then
          setup := setup ++ [.const (n+3) (BitVec.ofNat 64 shift),
            .binop (n+2) (.alu .shl .w64) prev (n+3)]
          if stride.testBit pos then setup := setup ++ [.binop (n+2) (.alu .add .w64) (n+2) j]
          prev := n+2
          shift := 0
    else
      let shift := stride == 2^stride.log2
      let k := if shift then stride.log2 else stride
      let op := if shift then Op.alu .shl .w64 else .mul .w64
      setup := setup ++ [.const (n+2) (BitVec.ofNat 64 k),.binop (n+2) op j (n+2)]
    j := n+2
    stride := 1
  if fp ts[d]! then
    guard (size == fpBytes ts[d]!)
    -- Slices use MOVSS/MOVSD. Struct stores and global accesses go
    -- through a scalar register, so retain their ordinary memory events.
    if tag == x86OpStoreFloat || (!store && tag != opLoadGlobal) then
      let scale : U := .const (n+1) (BitVec.ofNat 64 stride)
      let folded := j < n && hs[j]?.join.isNone && off == 0
      let addr : List U := if folded then
          [.unop (n+2) (.sib false) j,.unop (n+3) (.sib true) j,
            .binop (n+3) (.mul .w64) (n+3) (n+1)]
        else [.const (n+3) (BitVec.ofNat 64 off)]
      let req := scale :: addr ++ [.call none (vecTag store size 0 0) [a,if folded then n+2 else j,n+1,n+3]]
      return setup ++ (if store then reload hs d ++ req else req ++ spill hs d)
    if store then return setup ++ bitsIn hs d (n+3) ++ [.store size a j stride off (n+3)]
    return setup ++ [.load (n+3) size false a j stride off] ++ bitsOut hs d (n+3)
  guard (tag != x86OpStoreFloat)
  if store then return setup ++ [.store size a j stride off d]
  let load : U := .load d size (size < 8 && sx) a j stride off
  return setup ++ (if ts[d]! == tyBool then load :: normalize tyBool d d n else [load])

private def readOp (ts : Array UInt8) (homes : Array (Option H)) (baseRid : Nat)
    (ren : Std.HashMap String String) (tag : UInt8) : WireDecode (List U) := do
  let n := ts.size
  let val := idField n
  match tag with
  | opNop => return []
  | opGuard => return [.guard (← val)]
  | opSimdLoad | opSimdStore =>
    let a ← val
    let j := (← u32).toNat
    let bytes := (← byte).toNat
    let stride := (← u32).toNat
    let off := (← u32).toNat
    let mask := (← byte).toNat
    let lane := (← byte).toNat
    guard (j ≤ n && [1,2,4,8,16,32,64].contains bytes && [1,2,4,8].contains stride &&
      off < 2^31 && mask ≤ 7 && (if mask == noMask.toNat then lane == noMask.toNat else [1,4,8].contains lane))
    return [.const (n+1) (BitVec.ofNat 64 stride),.const (n+2) (BitVec.ofNat 64 off),
      .call none (vecTag (tag == opSimdStore) bytes mask lane) [a,j,n+1,n+2]]
  | opSimdFromGpr => return [.call none inputTag [← val]]
  | opSimdToGpr =>
    let d ← val
    let bytes := (← byte).toNat
    guard ([1,2,4,8].contains bytes)
    return [.call (some d) (outputTag bytes) []]
  | x86OpPrefixMask =>
    let src ← val
    let mask := (← byte).toNat
    let bits := (← byte).toNat
    guard (noMask.toNat < mask && mask ≤ 7 && [16,32,64].contains bits)
    return [.const (n+1) (BitVec.allOnes 64),.binop (n+2) (.bzhi .w64) (n+1) src,
      .call none (maskTag mask bits) [n+2]]
  | x86OpMaskFromGpr =>
    let src ← val
    let mask := (← byte).toNat
    let bits := (← byte).toNat
    guard (noMask.toNat < mask && mask ≤ 7 && [16,32,64].contains bits)
    return [.call none (maskTag mask bits) [src]]
  | x86OpMaskToGpr =>
    let d ← val
    let mask := (← byte).toNat
    let bits := (← byte).toNat
    guard (noMask.toNat < mask && mask ≤ 7 && [16,32,64].contains bits)
    return [.call (some d) (maskOutTag mask bits) []]
  | x86OpSpillArgs => return (← ids n 8).map (fun d => fromVec d)
  | x86OpReload => return [intoVec (← val)]
  | x86OpFromBits | x86OpToBits | x86OpSqrt | x86OpRound | x86OpTrunc =>
    let d ← val
    let a ← val
    if tag ≥ x86OpRound then return fpRound homes n d a ts[d]! (tag == x86OpRound)
    if tag == x86OpFromBits then return [intoVec a] ++ spill homes d
    if tag == x86OpToBits then return reload homes a ++ [fromVec d (fpBytes ts[a]!)]
    return reload homes a ++ spill homes d
  | opConst =>
    let d ← val
    let x := BitVec.ofNat 64 (← u64).toNat
    if fp ts[d]! && homes[d]?.join.isNone then return [.const (n+1) x,intoVec (n+1)]
    return [.const d x]
  | opCopy | opCast | opRawCopy =>
    let d ← val
    let a ← val
    let t := ts[d]!
    if fp t || fp ts[a]! then return fpCast ts homes d a
    if tag == opCast then return narrow t d a n
    if tag == opCopy && bits t < bits ts[a]! then
      if t == tyBool then return [.const (n+1) 1,.binop d (.alu .and .w32) a (n+1)]
      return normalize t d a n
    return [.copy d a]
  | opUnop =>
    let kind ← byte
    let d ← val
    let a ← val
    let t := ts[d]!
    if fp t then
      guard (kind == unNeg)
      return bitsIn homes a (n+1) ++ [.const (n+2) (if t == tyF64 then 0x8000000000000000 else 0x80000000),
        .binop (n+1) (.alu .xor .w64) (n+1) (n+2)] ++ bitsOut homes d (n+1)
    match kind with
    | unNeg => return finish t d n (.unop d (.minus (width t)) a)
    | unNot =>
      if homes[d]?.join.isNone then return [.unop d .neg a]
      return [.binop d (.boolOf .eq .w64) a n]
    | unBitNot =>
      if t == tyBool || ts[a]! == tyBool then return [.const (n+1) 1,.binop d (.alu .xor .w32) a (n+1)]
      let op : U := .unop d .inv a
      return if [tyU8,tyU16,tyU32].contains t then op :: narrow t d d n else [op]
    | _ => failure
  | opBinop =>
    let kind ← byte
    let some ops := binary ts homes kind (← val) (← val) (← val) | failure
    return ops
  | opSelect =>
    let d ← val
    let w := if ts[d]! == tyU32 || ts[d]! == tyBool then Width.w32 else .w64
    let c ← val
    let x ← val
    let y ← val
    if fp ts[d]! then
      if x == y then return fpCast ts homes d x
      return bitsIn homes y (n+1) ++ bitsIn homes x (n+2) ++
        [.select (n+1) (.select w) c (n+2) (n+1)] ++ bitsOut homes d (n+1)
    return [.select d (.select w) c x y]
  | opLoad | opStore | opLoadGlobal | opStoreGlobal | x86OpLoadLayout | x86OpStoreLayout | x86OpStoreFloat => memory ts homes tag baseRid
  | opCall | x86OpCallReload =>
    let mut before : List U := []
    if tag == x86OpCallReload then
      for id in ← ids (n+1) 8 do
        -- A parallel XMM permutation saves one word in a scratch GPR
        -- per cycle. The same reply must be moved back into the bank.
        before := before ++ (if id == n then [fromVec (n+1),intoVec (n+1)] else [intoVec id])
    let x := (← u32).toNat
    guard (x == noResult.toNat || x < n)
    let sym ← name
    let f := ren.getD sym sym
    let args ← ids n x86MaxWords.toNat
    if x == noResult.toNat then return before ++ [.call none f args]
    if fp ts[x]! then return before ++ [.call none f args,fromVec x]
    return before ++ (.call (some x) f args :: normalize ts[x]! x x n)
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
    let c := if isSigned t then Cond.overflow else .ltU
    if chain then
      let i ← val
      guard (!isSigned t && ts[i]! == tyBool)
      return [.binop (n+1) (.cmp .ltU .w64) n i,
              .select d (.adc sub w none) a b (n+1), .select f (.adc sub w (some c)) a b (n+1)]
    if tag == opMulOvf then
      let op := if isSigned t then Op.mul w else .lowU w
      return finish t d n (.binop d op a b) ++ [.binop f (.mulCC (isSigned t) w c) a b]
    let op := if sub then AluOp.sub else .add
    let value := if sub then Op.flaggedSub w else .alu .add w
    return finish t d n (.binop d value a b) ++ [.binop f (.aluCC op w c) a b]
  | opMulHi => return [.binop (← val) .high (← val) (← val)]
  | opMin | opMax | opMinU64 | opMaxU64 =>
    let d ← val
    let a ← val
    let b ← val
    if fp ts[d]! then return reload homes a ++ reload homes b ++ spill homes d
    let sx := tag < opMinU64 && (isSigned ts[a]! || isSigned ts[b]!)
    let c := if tag == opMin || tag == opMinU64 then (if sx then Cond.gtS else .gtU) else (if sx then .ltS else .ltU)
    let op : U := .binop d (.minmax c) a b
    return if tag < opMinU64 then [op] else op :: normalize ts[d]! d d n
  | opCopyPair =>
    let d ← val
    let a ← val
    guard (d%2 == 0 && a%2 == 0 && d+1 < n && a+1 < n)
    return [.copy d a,.copy (d+1) (a+1)]
  | opGlobalAddr => return [.reloc (← val) (toString (baseRid + (← u32).toNat)) false]
  | opBit =>
    let kind ← byte
    let bits ← byte
    guard (bits == 32 || bits == 64)
    let w := if bits == 32 then Width.w32 else .w64
    let op ← match kind with
      | bitSwap => pure (Op.swap w)
      | bitClz => pure (.count .lzcnt w)
      | bitCtz => pure (.count .tzcnt w)
      | bitPopcnt => pure (.count .popcnt w)
      | _ => failure
    return [.unop (← val) op (← val)]
  | _ => failure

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
  | .switch idx d cs => do pure (.switch idx (← f d) (← cs.mapM f))
  | other => some other

/-- Inlined returns can leave an empty unreachable join. Project the CFG
    from the entry, following *both* successors independent of the machine
    code. An `.unreachable` terminator on a live path still fails. -/
private def reachable (ir : Proc) (pcs : Array Nat) (empty : Array Bool) (zeroId : Nat) : Option (Proc × Array Nat) := do
  -- Validate arity and order even for arguments that will be discarded.
  for b in ir.blocks do
    for e in edges b.exit do
      let target ← ir.blocks[e.target]?
      guard (e.moves.map Prod.fst == target.params)
  -- A conditional with an empty true arm and the same continuation
  -- on both sides emits no comparison. Inspect the source edge and its
  -- substitution as well as the PC, since equal PCs alone prove nothing.
  let forwards := fun (e f : Edge) => Id.run do
    -- A coalesced XMM copy has no scalar events but still requires
    -- the original branch. Only a source block with no ops can forward.
    if empty[e.target]? != some true || !e.moves.isEmpty || pcs[e.target]? != pcs[f.target]? then return false
    let some b := ir.blocks[e.target]? | return false
    let [.const d 0] := b.ops | return false
    let .br g := b.exit | return false
    return d == zeroId && g.target == f.target && g.moves == f.moves
  let ir : Proc := {ir with blocks := ir.blocks.map fun (b : Block Op) =>
    match b.exit with
    | .condBr _ t f => if forwards t f then {b with exit := .br f}
                       else if forwards f t then {b with exit := .br t} else b
    | _ => b}
  let mut seen : Std.HashSet Nat := {}
  let mut queued : Std.HashSet Nat := Std.HashSet.ofList [0]
  let mut todo := #[0]
  -- Each block is queued at most once.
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
  -- Coalesced trampolines can precede a block with a smaller source
  -- index. Topologically order only equal-PC fallthroughs. This satisfies
  -- Core's strict progress test without deleting any edge or assumption.
  let mut degree := Array.replicate ir.blocks.size 0
  let mut next : Std.HashMap Nat Nat := {}
  for i in seen do
    let some b := ir.blocks[i]? | failure
    if let .br e := b.exit then
      if e.target != 0 && pcs[i]? == pcs[e.target]? then
        degree := degree.modify e.target (·+1)
        next := next.insert i e.target
  let mut order := #[0]
  for i in [1:ir.blocks.size] do
    if seen.contains i && degree[i]! == 0 then order := order.push i
  for i in [:seen.size] do
    let some b := order[i]? | break
    if let some t := next[b]? then
      degree := degree.modify t (·-1)
      if degree[t]! == 0 then order := order.push t
  -- A real self jump (or cycle) must still take an instruction.
  for i in [1:ir.blocks.size] do
    if degree[i]! > 0 then order := order.push i
  let mut ren : Std.HashMap Nat Nat := {}
  let mut starts := #[]
  for i in order do
    ren := ren.insert i starts.size
    starts := starts.push (← pcs[i]?)
  let edge := fun (e : Edge) => do pure {e with target := ← ren[e.target]?}
  let mut blocks := #[]
  for i in order do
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

/-- Infer imports independently of the allocator. Each (block,value) is
    propagated once. A missing hint supplies no fact: a demanded operand
    then makes the symbolic summary or an incoming edge fail. -/
private def imports (ir : Proc) : Option (Array (Std.HashSet Nat)) := do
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
      for u in uses do
        if !localDefs.contains u then todo := todo.push (bi,u)
      if let some id := d then localDefs := localDefs.insert id
    defs := defs.push localDefs
    match b.exit with
    | .ret (some x) => todo := todo.push (bi,x)
    | .condBr x .. | .switch x .. => todo := todo.push (bi,x)
    | .tailCallTable x _ _ xs =>
      todo := todo.push (bi,x)
      for a in xs do todo := todo.push (bi,a)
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
      todo := todo.push (fromBlock,arg.getD u)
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

private def readSimd (start stop : Nat) : WireDecode (Nat × Mach.SimdRow) := do
  let form ← match ← byte with
    | opNop => pure Mach.Form.pure
    | opSimdLoad => pure .load
    | opSimdStore => pure .store
    | opSimdFromGpr => pure .input
    | opSimdToGpr => pure .output
    | _ => failure
  let tail := (← byte).toNat
  guard (tail ≤ 1 && (tail == 0 || form == .output) && start + tail < stop)
  let op ← name
  let k := (← byte).toNat
  if hk : k < 8 then
    let z ← WireField.read (α := Bool)
    let n := (← byte).toNat
    guard (n ≤ 4)
    let mut args := []
    for _ in [:n] do
      let a := (← byte).toNat
      let w := (← byte).toNat
      guard (w == 0 || (a < 32 && [16,32,64].contains w))
      args := (a,w) :: args
    return (stop-tail-1,⟨form,op,args.reverse,⟨k,hk⟩,z⟩)
  else failure

structure Witness where
  name : String
  ir : Proc
  cert : Cert

-- The integer projection preserves the GPR effects but erases the
-- distinction between reinterpreting bits and converting a number.
inductive Conversion where
  | fromInt (dbl : Bool) (width : Width) (src : Reg)
  | toInt (dbl : Bool) (width : Width) (dst : Reg)
  deriving DecidableEq

def conversion : MachInsn → Option Conversion
  | .gprToVec .cvtsi2sd _ r w => some (.fromInt true w r)
  | .gprToVec .cvtsi2ss _ r w => some (.fromInt false w r)
  | .vecToGpr .cvttsd2si r _ w _ => some (.toInt true w r)
  | .vecToGpr .cvttss2si r _ w _ => some (.toInt false w r)
  | _ => none

private def conversions (tag dst src : UInt8) : List Conversion :=
  let dbl := dst == tyF64 || src == tyF64
  if tag == x86OpRound || tag == x86OpTrunc then
    [.toInt dbl .w64 .rax,.fromInt dbl .w64 .rax]
  else if fp dst && !fp src then
    [.fromInt dbl (if src == tyI32 then .w32 else .w64) .rax] ++
      (if src == tyU64 then [.fromInt dbl .w64 .r10] else [])
  else if !fp dst && fp src then
    [.toInt dbl (if dst == tyI32 then .w32 else .w64) .rax] ++
      (if dst == tyU64 then [.toInt dbl .w64 .r10] else [])
  else []

def checkConversions (code : Array MachInsn) (rows : List (Nat × Conversion)) :=
  Core.Simd.checkRows conversion (fun i => (conversion i).isSome) code 0 code.size rows

-- Preserve the scalar Spec quotation API. Validation always consumes
-- the complete witness, including its register-level source operations.
structure NativeWitness extends Witness where
  lanes : LaneRows
  scalars : Core.ScalarFp.Rows
  casts : List (Nat × Conversion)

private def readProc (nm : String) (lo hi : Nat) (code : Array MachInsn) : WireDecode NativeWitness := do
  let baseRid := (← u32).toNat
  let mut ren : Std.HashMap String String := {}
  for _ in [:(← count)] do
    let original ← name
    let linked ← name
    guard (linked.endsWith ("." ++ original) && !ren.contains original)
    ren := ren.insert original linked
  let n ← count 524288
  guard (n % 2 == 0 && lo < hi)
  let mut ts := #[]
  let mut homes := #[]
  for _ in [:n] do
    let t ← byte
    guard (t ≤ tyF64)
    ts := ts.push t
    homes := homes.push (← home)
  let params ← ids n x86MaxWords.toNat
  guard params.Nodup
  -- A rematerialized narrow stack argument has two meanings: the raw
  -- entry word carried unchanged around the CFG and the normalized value
  -- produced whenever the caller slot is read. Keep those IDs distinct.
  let raw := fun id => match homes[id]?.join with
    | some (.frameSlot j) => if incoming ≤ j && ts[id]! != tyU64 && ts[id]! != tyI64 then n+4+id else id
    | _ => id
  let args := params.map raw
  let nb ← count 65536
  guard (nb > 0)
  let mut lanes := []
  let mut scalars := []
  let mut casts := []
  let mut pcs := #[]
  let mut empty := #[]
  let mut blocks := #[]
  let mut extra : Array (Nat × Block Op) := #[]
  for bi in [:nb] do
    let pc := lo + (← u32).toNat
    guard (pc ≤ hi && (bi != 0 || pc == lo))
    pcs := pcs.push pc
    let ps ← ids n
    guard (ps.length == (Std.HashSet.ofList ps).size)
    let mut ops := [IrOp.const (O := Op) n 0]
    for id in params do
      if bi == 0 || raw id != id then ops := (normalize ts[id]! id (raw id) n).reverse ++ ops
    let mut first := true
    let mut start := pc
    -- A shared expression DAG can denote an exponentially large tree
    -- (e.g. x := x+x). Bound structural comparison work before expanding it.
    let mut sizes : Std.HashMap Nat Nat := {}
    let mut budget := 4194304
    let mut prev := pc
    let opCount ← count 32768
    empty := empty.push (opCount == 0 && ps.isEmpty)
    for _ in [:opCount] do
      let atPC := lo + (← u32).toNat
      guard (prev ≤ atPC && atPC ≤ hi)
      let tag ← byte
      let mut subtag := tag
      let mut after := none
      if tag == opScalarFp then
        let some op := Core.ScalarFp.Op.parse (← name) | failure
        let dbl ← byte
        guard (dbl ≤ 1 && prev < atPC)
        let row : Core.ScalarFp.Row := ⟨op,dbl == 1,(← byte).toNat,(← byte).toNat,(← byte).toNat,(← byte).toNat⟩
        -- Allocation may surround the arithmetic with moves or spills.
        -- Only the PC comes from the code. The source supplies every operand.
        let pos := ((List.range (atPC-prev)).find? fun j =>
          (code[prev+j]?.bind Mach.fpRow).isSome).getD 0
        scalars := (prev+pos,row) :: scalars
        subtag ← byte
      if tag == opSimd then
        let row ← readSimd prev atPC
        lanes := row :: lanes
        -- Explicit AVX scalar operations already carry all three physical
        -- operands in the SIMD witness. Only scalar register forms qualify.
        if let [(d,16),(a,16),(b,16)] := row.2.args then
          if ["vaddss","vsubss","vmulss","vdivss","vminss","vmaxss"].contains row.2.name then
            let some op := Core.ScalarFp.Op.parse ((row.2.name.drop 1).dropEnd 2).toString | failure
            scalars := (row.1,⟨op,false,d,a,b,0⟩) :: scalars
        subtag ← byte
        -- A scalar XMM home needs two effects at the same end PC.
        -- The vector input follows the first extraction. All other
        -- operations start at the checkpoint, before their scalar effect.
        if (row.2.form == .input && subtag == opSimdToGpr) || subtag == x86OpReload then
          after := some row.1
        else ops := .record n row.1 :: ops
      if subtag == opCast || subtag == x86OpRound || subtag == x86OpTrunc then
        let cursor ← get
        let d ← idField n
        let a ← idField n
        set cursor
        let expected := conversions subtag ts[d]! ts[a]!
        if !expected.isEmpty then
          let positions := (List.range (atPC-prev)).filter fun j => (code[prev+j]?.bind conversion).isSome
          for (c,k) in expected.zipIdx do
            casts := ((positions[k]?.map (prev + ·)).getD hi,c) :: casts
      prev := atPC
      let seq ← readOp ts homes baseRid ren subtag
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
      if let some pos := after then ops := .record n pos :: ops
      if tag == opScalarFp then ops := .record n atPC :: ops
      if let [.copy d _, .copy _ _] := seq then
        if homes[d]?.join.isSome then ops := .record d atPC :: ops
      if let some op := seq.getLast? then
        if let some d := (dependencies op).1 then
          if homes[d]?.join.isSome then
            ops := .record d atPC :: ops
            -- Cut long arithmetic chains at an actual value checkpoint
            -- before structural comparison of a shared DAG becomes costly.
            -- Imports on the new edge are inferred and checked just like
            -- those of source blocks, with no extra assumptions.
            if budget < 4194304 - 32768 && start < atPC && atPC < hi then
              let next := nb + extra.size + (if first then 0 else 1)
              let piece := Block.mk (if first then ps else []) ops.reverse (.br ⟨next,[]⟩)
              if first then blocks := blocks.push piece else extra := extra.push (start,piece)
              first := false
              start := atPC
              ops := [.const n 0]
              sizes := {}
              budget := 4194304
    let piece := Block.mk (if first then ps else []) ops.reverse (← exitField n nb ren)
    if first then blocks := blocks.push piece else extra := extra.push (start,piece)
  guard (blocks.size + extra.size ≤ 131072)
  for (pc,b) in extra do
    pcs := pcs.push pc
    blocks := blocks.push b
  -- Rotation duplicates a header comparison after the latch moves. Copy the
  -- *source* header and retarget only the stated back edge, retaining the
  -- original parameter substitution and both successors at the second cut.
  for _ in [:(← count nb)] do
    let body ← idField nb
    let pc := (← u32).toNat
    guard (pc < hi)
    let some b := blocks[body]? | failure
    let .br e := b.exit | failure
    let some header := blocks[e.target]? | failure
    let .condBr .. := header.exit | failure
    let dest := blocks.size
    blocks := blocks.modify body (fun _ => {b with exit := .br {e with target := dest}})
    -- Only home checkpoints refer to PCs in the original header.
    let ops := header.ops.filter fun op => !(op matches .record _ (.home _))
    blocks := blocks.push {header with ops}
    pcs := pcs.push pc
  let some (ir,starts) := reachable ⟨args,blocks⟩ pcs empty n | failure
  let some ir := pruneRenames ir | failure
  let some live := imports ir | failure
  let some ir := project ir live | failure
  let mut cuts := #[]
  for bi in [:ir.blocks.size] do
    let mut hs := []
    if bi == 0 then hs := args.zip (passed args.length)
    else
      for id in live[bi]!.toList do
        let homeId := if id ≥ n+4 then id-(n+4) else id
        let some loc := homes[homeId]?.join | failure
        hs := (id,loc) :: hs
    cuts := cuts.push (Core.CfgTv.Cut.mk starts[bi]! hs)
  return ⟨⟨nm,ir,⟨lo,hi,cuts,homes.push (some (.imm 0))⟩⟩,lanes.reverse,scalars.reverse,casts.reverse⟩

private def readModule (m : WireMachModule) : WireDecode (List NativeWitness) := do
  guard ((← u32) == x86Magic && (← count) == m.procs.length)
  let mut checked := []
  for b in m.procs do
    let nm ← name
    guard (nm == b.name)
    let reason ← byte
    guard ([checkedRow,skipUnsafe,skipFuel,skipGuard,skipStorage,skipType,skipStackArgs,
      skipAsm,skipIntrinsic,skipExtended,x86SkipGuardedEnd,x86SkipStackFp].contains reason)
    if reason == checkedRow then checked := (← readProc nm 0 b.insns.size b.insns) :: checked
  guard ((← get).remaining == 0)
  return checked.reverse

def decodeNative (tv : ByteArray) (m : WireMachModule) : Option (List NativeWitness) :=
  ((readModule m).run ⟨tv,0⟩).map Prod.fst

def decode (tv : ByteArray) (m : WireMachModule) : Option (List Witness) :=
  (decodeNative tv m).map (List.map NativeWitness.toWitness)

def valid (m : WireMachModule) (w : NativeWitness) : Bool :=
  match m.procs.find? (·.name == w.name) with
  | some b => checkLanes b.insns w.lanes && checkFp b.insns 0 b.insns.size w.scalars &&
      checkConversions b.insns w.casts && checkX86CfgTv w.ir (b.toBundle m).prog w.cert b.cert.maxRid
  | none => false

/-- Reuse the object checker's decoded module for both checks. -/
@[export mw_lean_check_x86_cfg_tv]
def status (tv policy cert elf : ByteArray) : UInt32 :=
  match decodeX86Policy policy, decodeWireMachModule cert with
  | some p, some m =>
    match decodeNative tv m with
    | some ws => if validateElfAgainstModule p.base.toPublicPolicy m elf && checkX86Module p m &&
        ws.all (valid m) then 0 else 1
    | none => 2
  | _,_ => 2

theorem status_lanes_sound {tv policy cert elf} (ok : status tv policy cert elf = 0) :
    checkObjectWithPolicy policy cert elf = 0 ∧
    ∃ m ws, decodeWireMachModule cert = some m ∧ decodeNative tv m = some ws ∧
      ∀ w ∈ ws, ∃ b ∈ m.procs, b.name = w.name ∧
        ((checkLanes b.insns w.lanes = true ∧ checkFp b.insns 0 b.insns.size w.scalars = true) ∧
          checkConversions b.insns w.casts = true) ∧
        checkX86CfgTv w.ir (b.toBundle m).prog w.cert b.cert.maxRid = true := by
  unfold status at ok
  split at ok
  · rename_i p m hp hm
    split at ok
    · rename_i ws hw
      split at ok
      · rename_i accept
        obtain ⟨obj,all⟩ := Bool.and_eq_true_iff.mp accept
        refine ⟨?_,m,ws,hm,hw,?_⟩
        · unfold validateElfAgainstModule at obj
          simp only [checkObjectWithPolicy,hp,hm]
          split <;> rename_i ho <;> simp_all
        intro w h
        have chk := List.all_eq_true.mp all w h
        unfold valid at chk
        split at chk
        · rename_i b hb
          exact ⟨b,List.mem_of_find?_eq_some hb,by simpa using List.find?_some hb,by simpa only [Bool.and_eq_true] using chk⟩
        · contradiction
      · contradiction
    · contradiction
  · contradiction

theorem status_sound {tv policy cert elf} (ok : status tv policy cert elf = 0) :
    checkObjectWithPolicy policy cert elf = 0 ∧
    ∃ m ws, decodeWireMachModule cert = some m ∧ decode tv m = some ws ∧
      ∀ w ∈ ws, ∃ b ∈ m.procs, b.name = w.name ∧
        checkX86CfgTv w.ir (b.toBundle m).prog w.cert b.cert.maxRid = true := by
  obtain ⟨file,m,ws,hm,hw,all⟩ := status_lanes_sound ok
  refine ⟨file,m,ws.map NativeWitness.toWitness,hm,by simp [decode,hw],?_⟩
  intro w h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  obtain ⟨b,hb,nm,_,checked⟩ := all v hv
  exact ⟨b,hb,nm,checked⟩

@[export mw_lean_explain_x86_cfg_tv]
def explain (tv policy cert elf : ByteArray) : String := Id.run do
  if checkObjectWithPolicy policy cert elf != 0 then return explainObjectWithPolicy policy cert elf
  let some m := decodeWireMachModule cert | return "x86 CFG-TV malformed certificate"
  let some ws := decodeNative tv m | return "x86 CFG-TV malformed X6T1 or symbol mismatch"
  for w in ws do
    if valid m w then continue
    let some b := m.procs.find? (·.name == w.name) | return "x86 CFG-TV missing symbol"
    for (pc,row) in w.lanes do
      if b.insns[pc]?.bind MachInsn.simdRow != some row then
        return s!"x86 CFG-TV '{w.name}' PC {pc}: SIMD {row.name} operand or opcode mismatch"
    if !checkLanes b.insns w.lanes then return s!"x86 CFG-TV '{w.name}': unexpected SIMD instruction"
    if !checkFp b.insns 0 b.insns.size w.scalars then return s!"x86 CFG-TV '{w.name}': scalar FP operand or opcode mismatch"
    if !checkConversions b.insns w.casts then return s!"x86 CFG-TV '{w.name}': FP conversion mismatch"
    let code := (b.toBundle m).prog
    for bi in [:w.ir.blocks.size] do
      if !checkBlock (model code b.cert.maxRid) w.ir code w.cert bi then
        let pc := (w.cert.cuts[bi]?.map (·.pc)).getD 0
        return s!"x86 CFG-TV '{w.name}' block {bi}, PC {pc}: value, effect or edge mismatch"
    return s!"x86 CFG-TV '{w.name}': invalid entry or block table"
  return "x86 CFG-TV rejected"

end MallowCert.X86.Cfg
