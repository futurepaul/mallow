import MallowCert.CfgTvWire
import MallowCert.Wasm.CfgTv
import MallowCert.WasmFfi
import MallowCert.WireReader

namespace MallowCert.Wasm

/-- The existing policy-aware Wasm object ABI. -/
abbrev checkWasmObjectWithPolicy := checkWasmObjectStatus

namespace Cfg
open Core.CfgTv WireReader CfgTvWire

/- W3T1 uses LE u32 counts and IDs. Each IR value has a primary ID and
an optional length ID. Only cuts and checkpoints consult local homes.
The IR carries the source types, linked function IDs and static placement.
Temporary IDs above the source range express ABI conversions and i32
linear-memory arithmetic explicitly in the shared language. -/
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

private def edge (n blocks : Nat) : WireDecode Edge := do
  let dest ← idField blocks
  let mut moves := []
  for _ in [:(← count)] do moves := (← idField n,← idField n) :: moves
  return ⟨dest,moves.reverse⟩

abbrev U := IrOp Op

private def readType : WireDecode UInt8 := do
  let t ← WireReader.byte
  guard (t ≤ wasmTyF64)
  return t

-- Wasm has a separate void type and raw f32 and f64 payloads.
private def floating (t : UInt8) := t == wasmTyF32 || t == wasmTyF64
private def width (t : UInt8) : Width := if t == tyU64 || t == tyI64 || t == wasmTyF64 then .w64 else .w32
private def valType (t : UInt8) := if floating t then (width t).fty else (width t).ty
private def sign (t : UInt8) := [tyI8,tyI16,tyI32,tyI64].contains t
private def storage (t : UInt8) :=
  if t == tyBool then 8 else if t == tyU64 || t == tyI64 then 64 else 8 * 2^((t.toNat-1)/2)

private def coerce (fromW toW : Width) (signed : Bool) (d a : Nat) : List U :=
  if fromW == toW then [.copy d a]
  else [.cast d (.un (if toW == .w32 then .wrap else .extend signed)) a]

private def unaryOp (d : Nat) (o : Unary) (a : Nat) : U :=
  if fpUnary o then .call (some d) (unaryTag o) [a] else .unop d (.un o) a

private def floatOp (d : Nat) (w : Width) (o : FBin) (a b : Nat) : U :=
  .binop d (.fp w o) a b

private def convert (src dst : UInt8) (signed : Bool) (d a : Nat) : List U :=
  let x := width src
  let y := width dst
  if floating src && floating dst then
    if x == y then [.copy d a] else [unaryOp d (if y == .w64 then .promote else .demote) a]
  else if floating src then [unaryOp d (.sat y x signed) a]
  else if floating dst then [unaryOp d (.convert y x signed) a]
  else coerce x y signed d a

private def asType (ts : Array UInt8) (a d : Nat) (t : UInt8) : List U :=
  convert ts[a]! t (if floating ts[a]! then sign t else sign ts[a]!) d a

private def asWord (ts : Array UInt8) (a d : Nat) (w : Width) : List U :=
  asType ts a d (if w == .w64 then tyU64 else tyU32)

private def narrow (t : UInt8) (d n : Nat) : List U :=
  match t with
  | tyU8 | tyU16 => [.const (n+1) (if t == tyU8 then 255 else 65535),.binop d (.bin .w32 .and) d (n+1)]
  | tyI8 | tyI16 => [.const (n+1) (if t == tyI8 then 24 else 16),.binop d (.bin .w32 .shl) d (n+1),
              .binop d (.bin .w32 .shrS) d (n+1)]
  | tyBool => [.binop d (.cmp .w32 .ne) d n]
  | _ => []

private def truthOp (ts : Array UInt8) (d a : Nat) : U :=
  if floating ts[a]! then floatOp d (width ts[a]!) .ne a ts.size
  else .binop d (.cmp (width ts[a]!) .ne) a ts.size

private def binary (ts : Array UInt8) (tag : UInt8) (d a b : Nat) : Option (List U) := do
  let n := ts.size
  let x := n+2
  let y := n+3
  let t := ts[d]!
  let dst := width t
  let sx := sign ts[a]! || (sign ts[b]! && tag != binShr)
  if tag == binAnd || tag == binOr then
    return [truthOp ts x a,truthOp ts y b,.binop d (.bin .w32 (if tag == binAnd then .and else .or)) x y] ++
      coerce .w32 dst false d d
  let work := if tag < binEq then t else max ts[a]! ts[b]!
  if floating work then
    let op ← match tag with
      | binAdd => pure FBin.add
      | binSub => pure .sub
      | binMul => pure .mul
      | binDiv => pure .div
      | binEq => pure .eq
      | binNe => pure .ne
      | binLt => pure .lt
      | binLe => pure .le
      | binGt => pure .gt
      | binGe => pure .ge
      | _ => failure
    return asType ts a x work ++ asType ts b y work ++ [floatOp d (width work) op x y] ++
      (if tag ≥ binEq then coerce .w32 dst false d d else [])
  let w := if tag < binEq then dst else
    if width ts[a]! == .w64 || width ts[b]! == .w64 then Wasm.Word.w64 else .w32
  let setup := asWord ts a x w ++ asWord ts b y w
  if tag ≥ binEq then
    let cmp ← match tag with
      | binEq => pure Cmp.eq
      | binNe => pure .ne
      | binLt => pure (if sx then .ltS else .ltU)
      | binLe => pure (if sx then .leS else .leU)
      | binGt => pure (if sx then .gtS else .gtU)
      | binGe => pure (if sx then .geS else .geU)
      | _ => failure
    return setup ++ [.binop d (.cmp w cmp) x y] ++ coerce .w32 dst false d d
  let op ← match tag with
    | binAdd => pure (Op.bin w .add)
    | binSub => pure (.bin w .sub)
    | binMul => pure (.bin w .mul)
    | binDiv => pure (.quot w (if sx then .divS else .divU) true)
    | binRem => pure (.quot w (if sx then .remS else .remU) true)
    | binBitAnd => pure (.bin w .and)
    | binBitOr => pure (.bin w .or)
    | binBitXor => pure (.bin w .xor)
    | binShl => pure (.bin w .shl)
    | binShr => pure (.bin w (if sx then .shrS else .shrU))
    | _ => failure
  return setup ++ [.binop d op x y] ++ narrow t d n

private def unaryOps (ts : Array UInt8) (tag : UInt8) (d a : Nat) : Option (List U) := do
  let n := ts.size
  let t := ts[d]!
  let w := width t
  let x := n+2
  match tag with
  | unNeg =>
    if floating t then return convert ts[a]! t true x a ++ [unaryOp d (.fp w .neg) x]
    return coerce (width ts[a]!) w true x a ++ [.binop d (.bin w .sub) n x] ++ narrow t d n
  | unNot => return [truthOp ts x a,.unop d (.un (.eqz .w32)) x] ++ coerce .w32 w false d d
  | unBitNot =>
    if t == tyBool || ts[a]! == tyBool then
      return asWord ts a x .w32 ++ [.const (n+1) 1,.binop x (.bin .w32 .xor) x (n+1),
        .binop d (.bin .w32 .and) x (n+1)] ++ coerce .w32 w false d d
    return coerce (width ts[a]!) w false x a ++ [.const (n+1) (bits (word w (-1))),
      .binop d (.bin w .xor) x (n+1)] ++ narrow t d n
  | _ => failure

private def swapLanes (n d a : Nat) (w : Width) (mask shift : W) : List U :=
  [.const (n+1) mask,.const (n+2) shift,.binop (n+3) (.bin w .and) a (n+1),
   .binop (n+3) (.bin w .shl) (n+3) (n+2),.binop (n+4) (.bin w .shrU) a (n+2),
   .binop (n+4) (.bin w .and) (n+4) (n+1),.binop d (.bin w .or) (n+3) (n+4)]

private def bitOps (ts : Array UInt8) (tag : UInt8) (size d a : Nat) : Option (List U) := do
  guard (size == 32 || size == 64 || (size == 16 && tag == bitSwap))
  let n := ts.size
  let w := if size == 64 then Wasm.Word.w64 else .w32
  let mut ops := asWord ts a d w
  if tag == bitSwap then
    let mask : W := if size == 16 then 255 else if size == 32 then 0xff00ff else 0xff00ff00ff00ff
    ops := ops ++ swapLanes n d d w mask 8
    if size == 64 then ops := ops ++ swapLanes n d d w 0xffff0000ffff 16
    if size != 16 then ops := ops ++ [.const (n+1) (if size == 64 then 32 else 16),
      .binop d (.bin w .rotl) d (n+1)]
  else
    let kind ← match tag with
      | bitClz => pure BitCount.clz
      | bitCtz => pure .ctz
      | bitPopcnt => pure .popcnt
      | _ => failure
    ops := ops ++ [.unop d (.un (.count w kind)) d]
  return ops ++ coerce w (width ts[d]!) false d d ++ narrow ts[d]! d n

abbrev Statics := Std.HashMap Nat Nat

private def memory (ts : Array UInt8) (statics : Statics) (tag : UInt8) : WireDecode (List U) := do
  let n := ts.size
  let d ← idField n
  let addr := n+2
  let idx := n+3
  let k := n+1
  let mut setup : List U := []
  let mut signed := sign ts[d]!
  if tag == opLoadGlobal || tag == opStoreGlobal then
    let some base := statics[(← u32).toNat]? | failure
    setup := [.const addr (BitVec.ofNat 64 base)]
    let flag ← WireReader.byte
    guard (flag == flagUnsigned || flag == flagSigned)
    signed := flag == flagSigned
  else
    let a ← idField n
    setup := asWord ts a addr .w32
  let j := (← u32).toNat
  let size := (← WireReader.byte).toNat
  let stride := (← u32).toNat
  let off := (← u32).toNat
  guard (j ≤ n && [1,2,4,8].contains size)
  if j < n then
    setup := setup ++ asWord ts j idx .w32
    if stride > 1 then
      setup := setup ++ [.const k (BitVec.ofNat 64 stride),.binop idx (.bin .w32 .mul) idx k]
    setup := setup ++ [.binop addr (.bin .w32 .add) addr idx]
  if off != 0 then
    setup := setup ++ [.const k (BitVec.ofNat 64 off),.binop addr (.bin .w32 .add) addr k]
  -- Both float widths use ordinary memory effects. A store checks the
  -- payload's provenance in addition to address, displacement and size.
  let t := ts[d]!
  let memTy := if floating t && (width t).bits == size*8 then t else if size == 8 then tyU64 else tyU32
  if tag == opStore || tag == opStoreGlobal then
    return setup ++ asType ts d idx memTy ++ [.store size addr n 0 0 idx]
  return setup ++ [.load d size (signed && size < 4) addr n 0 0] ++
    convert memTy t signed d d ++ (if t == tyBool then narrow tyBool d n else [])

private def readCall (ts : Array UInt8) : WireDecode (List U) := do
  let n := ts.size
  let d := (← u32).toNat
  guard (d == noResult.toNat || d < n)
  let callee ← u32
  let args ← ids n
  let rt ← readType
  -- The scalar and FP argument lists are stable projections. Reassemble
  -- them in ABI order before matching the concrete Wasm stack.
  let types ← args.mapM fun _ => readType
  let (ints,floats) := args.splitAt (types.countP fun t => !floating t)
  let mut scalars := ints
  let mut payloads := floats
  let mut setup := #[]
  let mut actuals := []
  for t in types, i in [:types.length] do
    guard (t != wasmTyVoid)
    let some a := (if floating t then payloads else scalars).head? | failure
    if floating t then payloads := payloads.tail else scalars := scalars.tail
    let x := n+5+i
    for op in asType ts a x t ++ narrow t x n do setup := setup.push op
    actuals := x :: actuals
  let dest := if d == noResult.toNat || rt == wasmTyVoid then none else some d
  let call : U := .call dest (toString callee.toNat) actuals.reverse
  if dest.isNone then return setup.toList ++ [call]
  return setup.toList ++ [call] ++ convert rt ts[d]! (sign rt) d d

private def readOp (ts : Array UInt8) (statics : Statics) : WireDecode (List U) := do
  let n := ts.size
  let val := idField n
  let tag ← WireReader.byte
  match tag with
  | opNop => return []
  | opGuard =>
    let a ← val
    return [truthOp ts (n+2) a,.guard (n+2)]
  | opConst =>
    let d ← val
    return [.const d (bits (word (width ts[d]!) (← u64).toNat))]
  | opCopy | opCast | opRawCopy =>
    let d ← val
    let a ← val
    let t := ts[d]!
    if tag == opCast && t == tyBool then return [truthOp ts d a]
    if tag != opCast && (floating t || floating ts[a]!) then
      return convert ts[a]! t (sign ts[a]!) d a
    let setup := asType ts a d t
    if tag == opCopy && t == tyBool && ts[a]! != tyBool then
      return setup ++ [.const (n+1) 1,.binop d (.bin .w32 .and) d (n+1)]
    if tag == opCast || (tag == opCopy && storage t < storage ts[a]!) then return setup ++ narrow t d n
    return setup
  | opUnop =>
    let some ops := unaryOps ts (← WireReader.byte) (← val) (← val) | failure
    return ops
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
    let sx := sign t
    let x := n+1
    let y := n+2
    let k := n+3
    let l := n+4
    if tag == opMulOvf then
      let mul : U := .binop d (.bin w .mul) a b
      if w == .w32 then
        return [mul,.cast x (.un (.extend sx)) a,.cast y (.un (.extend sx)) b,
          .binop x (.bin .w64 .mul) x y,.cast y (.un (.extend sx)) d,.binop f (.cmp .w64 .ne) x y]
      -- t = ah*bl + high32(al*bl). Neither mixed product plus its incoming
      -- half word can overflow. Correct the high word for signed operands.
      let al := n+5
      let bl := n+6
      let ah := n+7
      let bh := n+8
      let hi : List U := [.const k 32,.const l 0xffffffff,
        .binop al (.bin w .and) a l,.binop bl (.bin w .and) b l,
        .binop ah (.bin w .shrU) a k,.binop bh (.bin w .shrU) b k,
        .binop x (.bin w .mul) ah bl,.binop y (.bin w .mul) al bl,
        .binop y (.bin w .shrU) y k,.binop x (.bin w .add) x y,
        .binop y (.bin w .mul) ah bh,.binop d (.bin w .shrU) x k,
        .binop y (.bin w .add) y d,.binop d (.bin w .mul) al bh,
        .binop x (.bin w .and) x l,.binop d (.bin w .add) d x,
        .binop d (.bin w .shrU) d k,.binop y (.bin w .add) y d]
      if !sx then return hi ++ [mul,.const x 0,.binop f (.cmp w .ne) y x]
      return hi ++ [.const k 63,.binop x (.bin w .shrS) a k,.binop x (.bin w .and) x b,
        .binop y (.bin w .sub) y x,.binop x (.bin w .shrS) b k,.binop x (.bin w .and) x a,
        .binop y (.bin w .sub) y x,mul,.binop x (.bin w .shrS) d k,.binop f (.cmp w .ne) y x]
    let op := Op.bin w (if sub then .sub else .add)
    let first : U := .binop d op a b
    if sx then
      guard (!chain)
      return [first,.binop x (.bin w .xor) a d,.binop y (.bin w .xor) (if sub then a else b) (if sub then b else d),
        .binop x (.bin w .and) x y,.const k 0,.binop f (.cmp w .ltS) x k]
    let cf : U := if sub then .binop f (.cmp w .ltU) a b else .binop f (.cmp w .ltU) d a
    if !chain then return [first,cf]
    let i ← val
    guard (ts[i]! == tyBool)
    return [first,cf,.const k 0,.binop x (.cmp .w32 .ne) i k] ++ coerce .w32 w false x x ++
      [.binop y op d x,if sub then .binop k (.cmp w .ltU) d x else .binop k (.cmp w .ltU) y d,
       .binop f (.bin .w32 .or) f k,.copy d y]
  | opBinop =>
    let some ops := binary ts (← WireReader.byte) (← val) (← val) (← val) | failure
    return ops
  | opSelect =>
    let d ← val
    let c ← val
    let x ← val
    let y ← val
    let t := ts[d]!
    return asType ts x (n+2) t ++ asType ts y (n+3) t ++ asWord ts c (n+1) .w32 ++
      [.select d .select (n+1) (n+2) (n+3)]
  | opLoad | opStore | opLoadGlobal | opStoreGlobal => memory ts statics tag
  | opCall => readCall ts
  | opMin | opMax | opMinU64 | opMaxU64 =>
    let d ← val
    let a ← val
    let b ← val
    if floating ts[d]! then
      let t := ts[d]!
      let op := if tag == opMin || tag == opMinU64 then FBin.min else .max
      return asType ts a (n+2) t ++ asType ts b (n+3) t ++ [floatOp d (width t) op (n+2) (n+3)]
    let sx := tag < opMinU64 && (sign ts[d]! || sign ts[a]! || sign ts[b]!)
    let cmp := if tag == opMin || tag == opMinU64 then (if sx then Cmp.ltS else .ltU)
               else (if sx then Cmp.gtS else .gtU)
    let w := if tag ≥ opMinU64 then Wasm.Word.w64 else width ts[d]!
    let x := n+2
    let y := n+3
    return asWord ts a x w ++ asWord ts b y w ++ [.binop (n+1) (.cmp w cmp) x y,
      .select d .select (n+1) x y] ++ coerce w (width ts[d]!) sx d d ++
      (if tag ≥ opMinU64 then narrow ts[d]! d n else [])
  | opCopyPair =>
    let d ← val
    let a ← val
    guard (d%2 == 0 && a%2 == 0 && d+1 < n && a+1 < n)
    return [.copy d a,.copy (d+1) (a+1)]
  | opGlobalAddr =>
    let d ← val
    let some base := statics[(← u32).toNat]? | failure
    return [.const d (BitVec.ofNat 64 base)] ++ coerce .w32 (width ts[d]!) false d d
  | opBit =>
    let some ops := bitOps ts (← WireReader.byte) (← WireReader.byte).toNat (← val) (← val) | failure
    return ops
  | wasmOpFloat =>
    let kind ← WireReader.byte
    let d ← val
    let a ← val
    let w := width ts[a]!
    let op ← match kind with
      | wasmFpSqrt => pure (Unary.fp w .sqrt)
      | wasmFpCeil => pure (.fp w .ceil)
      | wasmFpFloor => pure (.fp w .floor)
      | wasmFpTrunc => pure (.fp w .trunc)
      | wasmFpF32ToBits => pure (.reinterpret .w32 false)
      | wasmFpF64ToBits => pure (.reinterpret .w64 false)
      | wasmFpF32FromBits => pure (.reinterpret .w32 true)
      | wasmFpF64FromBits => pure (.reinterpret .w64 true)
      | _ => failure
    guard (op.types == (valType ts[a]!, valType ts[d]!))
    return [unaryOp d op a]
  | _ => failure

-- Edge conversions are simultaneous. Keep the true and false arms'
-- temporaries separate even when they have the same destination.
private def convertEdge (ts : Array UInt8) (base : Nat) (e : Edge) : Option (List U × Edge) := do
  let mut ops := []
  let mut moves := []
  for (d,a) in e.moves do
    -- A same-width integer and float are not interchangeable. Any FP
    -- conversion must have its own request before the parallel copy.
    guard (ts[d]! == ts[a]! || (!floating ts[d]! && !floating ts[a]!))
    if width ts[d]! == width ts[a]! then moves := (d,a) :: moves
    else
      let temp := base+d
      ops := asWord ts a temp (width ts[d]!) ++ ops
      moves := (d,temp) :: moves
  return (ops,{e with moves := moves.reverse})

private def readExit (ts : Array UInt8) (rt : UInt8) (n blocks : Nat) : WireDecode (List U × Exit) := do
  match ← WireReader.byte with
  | exitVoid =>
    guard (rt == wasmTyVoid)
    return ([], .ret none)
  | exitValue =>
    guard (rt != wasmTyVoid)
    let x ← idField n
    return (asType ts x (n+2) rt ++ narrow rt (n+2) n, .ret (some (n+2)))
  | exitBr =>
    let some (ops, j) := convertEdge ts (n+5) (← edge n blocks) | failure
    return (ops, .br j)
  | exitCondBr =>
    let x ← idField n
    let a ← edge n blocks
    let b ← edge n blocks
    let some (left, y) := convertEdge ts (n+5) a | failure
    let some (right, z) := convertEdge ts (2*n+5) b | failure
    return (truthOp ts (n+2) x :: left ++ right, .condBr (n+2) y z)
  | exitUnreachable => return ([], .unreachable)
  | exitSwitch =>
    let idx ← idField n
    let defEdge ← edge n blocks
    let k ← count 4096
    let mut cs := []
    for _ in [:k] do cs := (← edge n blocks) :: cs
    let some (defOps, d') := convertEdge ts (n+5) defEdge | failure
    let mut ops := asWord ts idx (n+2) .w64 ++ defOps
    let mut cs' := []
    let mut i := 0
    for c in cs.reverse do
      let some (cOps, c') := convertEdge ts ((i+2)*n+5) c | failure
      ops := ops ++ cOps
      cs' := c' :: cs'
      i := i + 1
    return (ops, .switch (n+2) d' cs'.reverse)
  | exitTailCallTable =>
    let idx ← idField n
    let defCallee ← u32
    let k ← count 4096
    let mut targets := []
    for _ in [:k] do targets := toString (← u32).toNat :: targets
    let args ← ids n
    let types ← args.mapM fun _ => readType
    let (ints, floats) := args.splitAt (types.countP fun t => !floating t)
    let mut scalars := ints
    let mut payloads := floats
    let mut setup := #[]
    let mut actuals := []
    for op in asWord ts idx (n+2) .w64 do setup := setup.push op
    for t in types, i in [:types.length] do
      guard (t != wasmTyVoid)
      let some a := (if floating t then payloads else scalars).head? | failure
      if floating t then payloads := payloads.tail else scalars := scalars.tail
      let x := n+5+i
      for op in asType ts a x t ++ narrow t x n do setup := setup.push op
      actuals := x :: actuals
    return (setup.toList, .tailCallTable (n+2) (toString defCallee.toNat) targets.reverse actuals.reverse)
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
  | .switch x d cs => do pure (.switch x (← f d) (← cs.mapM f))
  | other => some other

/-- Inlined returns can leave an empty unreachable join. Project the CFG
    from the entry, following *all* successors independent of the machine
    code. An `.unreachable` terminator on a live path still fails. -/
private def reachable (ir : Proc) (pcs : Array Nat) : Option (Proc × Array Nat) := do
  -- Validate the original substitution before any block renumbering.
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
  let order := (Array.range ir.blocks.size).filter seen.contains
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
    -- Wasm pushes the entire parallel copy, including parameters that
    -- are unused after the jump. Check every input to that copy.
    for id in b.params do todo := todo.push (bi,id)
    let mut localDefs : Std.HashSet Nat := {}
    for op in b.ops do
      let (d,uses) := dependencies op
      for u in uses do
        if !localDefs.contains u then todo := todo.push (bi,u)
      if let some id := d then localDefs := localDefs.insert id
    defs := defs.push localDefs
    match b.exit with
    | .ret (some x) => todo := todo.push (bi,x)
    | .condBr x .. => todo := todo.push (bi,x)
    | .switch x .. => todo := todo.push (bi,x)
    | .tailCallTable x _ _ xs =>
      todo := todo.push (bi, x)
      for a in xs do todo := todo.push (bi, a)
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

structure Witness where
  name : String
  index : Nat
  ir : Proc
  cert : Cert

private def offsets (f : Func) : Std.HashMap Nat Nat := Id.run do
  let mut pos := 0
  let mut pcs : Std.HashMap Nat Nat := {}
  let fp := f.fp
  for i in f.code do
    pcs := pcs.insert pos pcs.size
    pos := pos + (encodeInsn fp i).length
  return pcs.insert pos pcs.size

private def readPC (pcs : Std.HashMap Nat Nat) : WireDecode Nat := do
  let some pc := pcs[(← u32).toNat]? | failure
  return pc

private def readProc (nm : String) (index : Nat) (f : Func) (contract : Contract) : WireDecode Witness := do
  guard (f.fuel?.isNone && contract.frame == 0)
  let mut statics : Statics := {}
  for _ in [:(← count)] do
    let gid := (← u32).toNat
    let addr := (← u32).toNat
    guard (!statics.contains gid && contract.grants.any (fun g => match g.region with
      | .static base _ => base == addr
      | _ => false))
    statics := statics.insert gid addr
  let rt ← readType
  guard (f.sig.result == if rt == wasmTyVoid then none else some (valType rt))
  let n ← count 524288
  guard (n % 2 == 0)
  let mut ts := #[]
  let mut homes : Array (Option H) := #[]
  let fp := f.fp
  for _ in [:n] do
    ts := ts.push (← readType)
    let k := (← u32).toNat
    guard (k == homeAbsent.toNat || k < fp)
    homes := homes.push (if k == homeAbsent.toNat then none else some (.reg k))
  let args ← ids n
  guard (args.Nodup && args.map (fun a => valType ts[a]!) == f.sig.args)
  let nb ← count 65536
  guard (nb > 0)
  let table := offsets f
  let mut pcs := #[]
  let mut blocks := #[]
  let mut extra : Array (Nat × Block Op) := #[]
  for bi in [:nb] do
    let pc ← readPC table
    guard (bi != 0 || pc == 0)
    pcs := pcs.push pc
    let ps ← ids n
    guard (ps.length == (Std.HashSet.ofList ps).size)
    let mut ops : List U := [.const n 0]
    if bi == 0 then
      for a in args do ops := (narrow ts[a]! a n).reverse ++ ops
    let mut start := pc
    let mut first := true
    let mut prev := pc
    let mut sizes : Std.HashMap Nat Nat := {}
    let mut budget := 0
    for _ in [:(← count 32768)] do
      let atPC ← readPC table
      guard (prev ≤ atPC)
      prev := atPC
      let seq ← readOp ts statics
      for op in seq do
        let (d,uses) := dependencies op
        let size := uses.foldl (fun k id => k + sizes.getD id 1) 1
        budget := budget + size
        guard (budget ≤ 4194304)
        if let some id := d then
          let leaf := op matches .load .. | .call ..
          sizes := sizes.insert id (if leaf then 1 else size)
        ops := op :: ops
      if let [.copy d _, .copy _ _] := seq then ops := .record d atPC :: ops
      if let some op := seq.getLast? then
        if let some d := (dependencies op).1 then
          guard (d < n)
          ops := .record d atPC :: ops
          -- Bound tree equality work on shared DAGs by cutting only after
          -- a checked assignment. Every live import is re-established.
          if budget > 32768 && start < atPC then
            let next := nb + extra.size + (if first then 0 else 1)
            let piece := Block.mk (if first then ps else []) ops.reverse (.br ⟨next,[]⟩)
            if first then blocks := blocks.push piece else extra := extra.push (start,piece)
            first := false
            start := atPC
            ops := [.const n 0]
            sizes := {}
            budget := 0
    let (endOps,tail) ← readExit ts rt n nb
    let piece := Block.mk (if first then ps else []) (ops.reverse ++ endOps) tail
    if first then blocks := blocks.push piece else extra := extra.push (start,piece)
  guard (blocks.size + extra.size ≤ 131072)
  for (pc,b) in extra do
    pcs := pcs.push pc
    blocks := blocks.push b
  let some (ir,starts) := reachable ⟨args,blocks⟩ pcs | failure
  let some live := imports ir | failure
  let mut cuts := #[]
  for bi in [:ir.blocks.size] do
    let mut hs := []
    if bi == 0 then hs := abi args
    else
      for id in live[bi]!.toList do
        let some loc := homes[id]?.join | failure
        hs := (id,loc) :: hs
    cuts := cuts.push (Core.CfgTv.Cut.mk starts[bi]! hs)
  return ⟨nm,index,ir,⟨0,f.code.length,cuts,homes⟩⟩

private def readModule (p : WasmPolicy) (m : WasmModule) : WireDecode (List Witness) := do
  guard ((← u32) == wasmMagic && (← count) == m.funcs.length && p.funcs.length == m.funcs.length)
  let mut checked := []
  for f in m.funcs, contract in p.funcs, k in [:m.funcs.length] do
    let nm ← name
    guard (m.exports.all fun row => row.2 != k || row.1 == nm)
    let reason ← WireReader.byte
    guard ([checkedRow,skipUnsafe,skipFuel,skipGuard,skipStorage,wasmSkipEdgeCast,
      wasmSkipVector,wasmSkipIntrinsic,wasmSkipPoolIndex,skipExtended].contains reason)
    if reason == checkedRow then checked := (← readProc nm k f contract) :: checked
  guard ((← get).remaining == 0)
  return checked.reverse

def decode (tv : ByteArray) (p : WasmPolicy) (m : WasmModule) : Option (List Witness) :=
  ((readModule p m).run ⟨tv,0⟩).map Prod.fst

def valid (m : WasmModule) (w : Witness) : Bool :=
  match m.funcs[w.index]? with
  | some f => checkWasmCfgTv m f w.ir w.cert
  | none => false

@[export mw_lean_check_wasm_cfg_tv]
def status (tv policy cert wasm : ByteArray) : UInt32 :=
  match decodeWasmPolicy policy with
  | none => 2
  | some p =>
    match decodeWasmCert p cert with
    | none => 2
    | some m =>
      match decode tv p m with
      | none => 2
      | some ws => if checkWasmObject p m wasm && ws.all (valid m) then 0 else 1

theorem status_sound {tv policy cert wasm} (ok : status tv policy cert wasm = 0) :
    checkWasmObjectWithPolicy policy cert wasm = 0 ∧
    ∃ p m ws, decodeWasmPolicy policy = some p ∧ decodeWasmCert p cert = some m ∧
      decode tv p m = some ws ∧ checkWasmObject p m wasm = true ∧
      ∀ w ∈ ws, ∃ f, m.funcs[w.index]? = some f ∧ checkWasmCfgTv m f w.ir w.cert = true := by
  unfold status at ok
  split at ok
  · contradiction
  rename_i p hp
  split at ok
  · contradiction
  rename_i m hm
  split at ok
  · contradiction
  rename_i ws hw
  split at ok
  · rename_i yes
    obtain ⟨obj,all⟩ := Bool.and_eq_true_iff.mp yes
    refine ⟨by simp [checkWasmObjectWithPolicy,checkWasmObjectStatus,hp,hm,obj],p,m,ws,hp,hm,hw,obj,?_⟩
    intro w mem
    have chk := List.all_eq_true.mp all w mem
    unfold valid at chk
    split at chk
    · exact ⟨_,by assumption,chk⟩
    · contradiction
  · contradiction

@[export mw_lean_explain_wasm_cfg_tv]
def explain (tv policy cert wasm : ByteArray) : String := Id.run do
  if checkWasmObjectStatus policy cert wasm != 0 then return explainWasmObject policy cert wasm
  let some p := decodeWasmPolicy policy | return "wasm32 CFG-TV malformed policy"
  let some m := decodeWasmCert p cert | return "wasm32 CFG-TV malformed certificate"
  let some ws := decode tv p m | return "wasm32 CFG-TV malformed W3T1 or function mismatch"
  for w in ws do
    if valid m w then continue
    let some f := m.funcs[w.index]? | return "wasm32 CFG-TV missing function"
    let mach := model m (context f)
    for bi in [:w.ir.blocks.size] do
      if !checkBlock mach w.ir f.code.toArray w.cert bi then
        let pc := (w.cert.cuts[bi]?.map (·.pc)).getD 0
        return s!"wasm32 CFG-TV '{w.name}' block {bi}, PC {pc}: value, effect or edge mismatch"
    return s!"wasm32 CFG-TV '{w.name}': invalid entry or block table"
  return "wasm32 CFG-TV rejected"

end Cfg
open Core.CfgTv Cfg

/-- The very same module is recovered by parsing the object and by
decoding the certificate. Every comparison is for its indexed body. -/
theorem wasm_checkObject_cfg_tv_sound {tv policy cert wasm}
    (ok : Cfg.status tv policy cert wasm = 0) :
    checkWasmObjectWithPolicy policy cert wasm = 0 ∧
    ∃ p m ws, decodeWasmPolicy policy = some p ∧ decodeWasmCert p cert = some m ∧
      parse p wasm = some m ∧ Cfg.decode tv p m = some ws ∧
      ∀ w ∈ ws, ∃ f, m.funcs[w.index]? = some f ∧
        ∀ n v (s : WasmMachine), s.todo = f.code → s.labels = [] →
          (∀ arg ∈ abi w.ir.params, value s arg.2 = v arg.1) →
          Simulates (model m (context f)) w.ir f.code.toArray w.cert n 0 v s := by
  obtain ⟨safe,p,m,ws,hp,hm,hw,obj,all⟩ := Cfg.status_sound ok
  simp only [checkWasmObject,Bool.and_eq_true,decide_eq_true_eq] at obj
  refine ⟨safe,p,m,ws,hp,hm,obj.1.1.2,hw,?_⟩
  intro w mem
  obtain ⟨f,hf,checked⟩ := all w mem
  exact ⟨f,hf,wasm_entry_simulation checked⟩

end MallowCert.Wasm
