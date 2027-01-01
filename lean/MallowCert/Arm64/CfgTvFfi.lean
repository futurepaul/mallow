import MallowCert.Core.Abi
import MallowCert.Arm64.CfgTv
import MallowCert.Arm64Ffi

namespace MallowCert.Arm64.Cfg
open Core.CfgTv WireReader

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

private def scalar : Nat → Core.AbiScalarKind
  | 1 => .u8 | 2 => .i8 | 3 => .u16 | 4 => .i16 | 5 => .u32 | 6 => .i32
  | 7 => .bool | 8 => .i64 | 9 => .f32 | 10 | 11 => .f64 | _ => .u64

-- A V128 (tag 11) takes an FP register but its uninitialized lease
-- declaration is not a scalar constant or an FMOV.
private def fp (t : Nat) := t == 9 || t == 10

private def gpWords (ts : Array Nat) (ids : List Nat) := ids.filter fun id => !Core.scalarIsFloat (scalar ts[id]!)

/-- The scalar projection already splits slices and pools into two words.
    AAPCS64 reserves eight bytes but only the declared width may be read. -/
private def stackParams (fmt : Format) (ts : Array Nat) (params : List Nat) :=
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

private def home (depth t : Nat) : WireDecode (Option H) := do
  let x := (← u32).toNat
  if x == 0xffffffff then return none
  if x == 0xfffffffe then return some (.imm (BitVec.ofNat 64 (← u64).toNat))
  if x < 29 then return some (.reg (← regs[x]?))
  guard (32 ≤ x && x < 4128 + 255*8)
  if x < 4128 then return some (.frameSlot (slotId (8*(x-32)) 8))
  return some (.frameSlot (slotId (depth+(x-4128)) (Core.scalarBytes (scalar t))))

private def edge (n blocks : Nat) : WireDecode Edge := do
  let dest ← idField blocks
  let mut moves := []
  for _ in [:(← count)] do moves := (← idField n,← idField n) :: moves
  return ⟨dest,moves.reverse⟩

private def exitField (n blocks : Nat) : WireDecode Exit := do
  match ← byte with
  | 0 => return .ret none
  | 1 => return .ret (some (← idField n))
  | 2 => return .br (← edge n blocks)
  | 3 => return .condBr (← idField n) (← edge n blocks) (← edge n blocks)
  | 4 => return .unreachable
  | _ => failure

abbrev U := IrOp Op

private def width (t : Nat) := if t == 5 || t == 6 || t == 9 then Arm64Width.w32 else .w64
private def isSigned (t : Nat) := t == 2 || t == 4 || t == 6 || t == 8
private def bits (t : Nat) := if t == 7 then 1 else if t == 0 then 64 else 8 * 2^((t-1)/2)

private def normalize (t d a : Nat) : U :=
  match t with
  | 1 => .cast d (.ext .uxtb) a
  | 2 => .cast d (.ext .sxtb) a
  | 3 => .cast d (.ext .uxth) a
  | 4 => .cast d (.ext .sxth) a
  | 5 => .cast d .narrow a
  | 6 => .cast d (.ext .sxtw) a
  | 7 => .cast d (.tst .ne) a
  | _ => .copy d a

private def finish (t d : Nat) (op : U) : List U :=
  if t == 0 || t == 5 || t == 8 then [op] else [op, normalize t d d]

private def binary (ts : Array Nat) (homes : Array (Option H)) (tag d a b : Nat) : Option (List U) := do
  let ty := ts[d]!
  let w := width ty
  let sx := isSigned ts[a]! || isSigned ts[b]!
  if fp ts[a]! then
    guard (ts[a]! == ts[b]!)
    if fp ty then
      guard (ty == ts[a]!)
      let op ← #[ScalarFP.fadd,.fsub,.fmul,.fdiv][tag]?
      return [.call none (binaryFP w op) []]
    -- Ordered comparisons must retain the unordered (NaN) case.
    guard (tag ≥ 10 && ty == 7)
    let cc ← #[Arm64Cond.eq,.ne,.mi,.ls,.gt,.ge][tag-10]?
    let test := if homes[d]?.join.isSome then Op.fpTest else Op.fpFlagsOf
    return [.call (some d) (compareFP (width ts[a]!) true) [], .unop d (test cc) d]
  if tag ≥ 10 then
    let ops : Array Op := #[.cmp .eq,.cmp .ne,.cmp (if sx then .lt else .lo),
      .cmp (if sx then .le else .ls),.cmp (if sx then .gt else .hi),.cmp (if sx then .ge else .hs),
      .andThen,.orElse]
    let op ← ops[tag-10]?
    let .cmp c := op | return [.binop d op a b]
    -- A deferred comparison is evaluated by the branch/select itself.
    -- A CSET result instead denotes a word which can be tested again.
    let cmp := if homes[d]?.join.isSome then Op.cmp else Op.flagsOf
    return [.binop d (cmp c) a b]
  let div := if isSigned ty then Alu.sdiv else .udiv
  let ops := #[Alu.add,.sub,.mul,div,div,.and,.orr,.eor,.lsl,if isSigned ty then .asr else .lsr]
  let op ← ops[tag]?
  if tag == 4 then
    let tmp := ts.size + 1
    return .binop tmp (.alu op w) a b :: finish ty d (.select d (.combine true w) tmp b a)
  return finish ty d (.binop d (.alu op w) a b)

/-- Place both banks before projecting the GP arguments. In particular,
    the ninth FP argument can precede a packed GP stack byte. The policy
    supplies the callee's declared widths even for wider source values. -/
private def readCall (fmt : Format) (targets : List ProcGrant) (ts : Array Nat) :
    WireDecode (String × List (Nat × Nat) × List U) := do
  let n := ts.size
  let x := (← u32).toNat
  guard (x == 0xffffffff || x < n)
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
  let d := if x == 0xffffffff then none else some x
  let call := IrOp.call d f words.reverse
  return (f,slots,casts.reverse ++ (if d.isSome then [call,normalize ts[x]! x x] else [call]))

private def operation (ts : Array Nat)
    (homes : Array (Option H)) (tag : Nat) : WireDecode (List U) := do
  let n := ts.size
  let val := idField n
  match tag with
  | 0 => return []
  | 1 =>
    let d ← val
    let k := BitVec.ofNat 64 (← u64).toNat
    if fp ts[d]! then return [.const d k,.call none (toV (width ts[d]!)) [d]]
    return [.const d k,normalize ts[d]! d d]
  | 5 =>
    let kind := (← byte).toNat
    let d ← val
    let a ← val
    let b ← val
    let some ops := binary ts homes kind d a b | failure
    return ops
  | 6 =>
    let d ← val
    let c ← val
    let a ← val
    let b ← val
    if fp ts[d]! then
      return [.unop (n+1) .fpCondition c, .call none (selectFP (width ts[d]!)) [n+1]]
    return [.select d .choose c a b]
  | 10 => return [.binop (← val) (.alu .umulh .w64) (← val) (← val)]
  | _ => failure

-- A page relocation and its low twelve bits must both name the IR symbol.
private def globalAddress (d tmp : Nat) (sym : String) : List U :=
  [.reloc d sym false,.reloc tmp sym true,.binop d (.alu .add .w64) d tmp]

private def memory (ts : Array Nat) (tag : Nat) : WireDecode (List U) := do
  let n := ts.size
  let d ← idField n
  let store := tag == 8 || tag == 16
  let mut setup := []
  let mut a := n+1
  let mut sx := isSigned ts[d]!
  if tag ≥ 15 then
    setup := globalAddress a (n+2) (← name)
    let flag ← byte
    guard (flag ≤ 1)
    sx := flag == 1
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
  return setup ++ (if ts[d]! == 7 then [load,normalize 7 d d] else [load])

private def readOp (ts : Array Nat) (homes : Array (Option H)) (tag : Nat) : WireDecode (List U) := do
  let n := ts.size
  let val := idField n
  if tag == 28 then
    let d ← val
    guard (fp ts[d]!)
    let w := width ts[d]!
    let kind := (← byte).toNat
    if kind == 4 then return [.call none (fmaFP w) []]
    let some op := #[FPUnary.sqrt,.floor,.ceil,.trunc][kind]? | failure
    return [.call none (unaryFP w op) []]
  if tag == 23 || tag == 24 then
    let a ← val
    let j := (← u32).toNat
    let size ← byte
    let stride := (← u32).toNat
    let off := (← u32).toNat
    let mask ← byte
    let lane ← byte
    guard (j ≤ n && size == 16 && stride > 0 && mask == 0 && lane == 0)
    -- No scalar binding for the 128-bit payload.
    if tag == 24 then return [.store 16 a j stride off n]
    return [.load (n+1) 16 false a j stride off]
  if tag == 25 then
    let a ← val
    return [.call none (toV (width ts[a]!)) [a]]
  if tag == 26 then
    let d ← val
    let bytes ← byte
    guard (bytes == 4 || bytes == 8)
    return [.call (some d) (fromV (if bytes == 4 then .w32 else .w64)) []]
  if tag == 2 || tag == 3 then
    let d ← val
    let a ← val
    let t := ts[d]!
    let u := ts[a]!
    if fp t && fp u then
      if t == u then return []
      return [.call none (unaryFP (width t) .convert) []]
    if fp t then return [.call none (convert true (width t) (width u) (!isSigned u)) [a]]
    if fp u then
      if t == 7 then return [.call (some d) (compareFP (width u) false) [],.unop d (.fpTest .ne) d]
      return finish t d (.call (some d) (convert false (width u) (width t) (!isSigned t)) [])
    if tag == 2 then
      if t == 7 && u != 7 then return [.cast d (.bit false) a]
      if bits t < bits u then return [normalize t d a]
      return [.copy d a]
    if t == 7 && u != 7 then return [.cast d .toBool a]
    if bits t == 64 || u == 7 ||
        (if isSigned u then isSigned t && bits t ≥ bits u
         else bits t > bits u || (bits t == bits u && !isSigned t)) then return [.copy d a]
    return [normalize t d a]
  if tag == 4 then
    let kind ← byte
    let d ← val
    let a ← val
    let t := ts[d]!
    if fp t && kind == 0 then return [.call none (unaryFP (width t) .neg) []]
    match kind with
    | 0 => return finish t d (.unop d (.minus (width t)) a)
    | 1 => return [.unop d .neg a]
    | 2 =>
      if t == 7 || ts[a]! == 7 then return [.unop d (.bit true) a]
      return finish t d (.unop d (.inv (width t)) a)
    | _ => failure
  if tag == 7 || tag == 8 || tag == 15 || tag == 16 then return ← memory ts tag
  if tag == 13 then
    let d ← val
    let a ← val
    guard (d%2 == 0 && a%2 == 0 && d+1 < n && a+1 < n)
    return [.copy d a,.copy (d+1) (a+1)]
  if tag == 17 then
    let kind ← byte
    let width ← byte
    guard (width == 32 || width == 64)
    let w := if width == 32 then Arm64Width.w32 else .w64
    let d ← val
    let a ← val
    let bits := fun op => IrOp.unop d (Op.bitop op w) a
    let ops ← match kind with
      | 0 => pure [bits .rev]
      | 1 => pure [bits .rev16]
      | 2 => pure [bits .rbit]
      | 3 => pure [bits .clz]
      | 4 => pure [bits .rbit,.unop d (.bitop .clz w) d]
      | 5 => pure [.call none (toV w) [a],if width == 32 then .cast d .narrow a else .copy d a,
          .unop d (.lanes .cnt) d,.unop d (.lanes .addv) d,.cast d .narrow d]
      | _ => failure
    return if width == 32 && ts[d]! != 5 then ops ++ [normalize ts[d]! d d] else ops
  if tag == 14 then return globalAddress (← val) (n+2) (← name)
  if tag == 11 || tag == 12 then
    let d ← val
    let a ← val
    let b ← val
    if fp ts[d]! then
      let w := width ts[d]!
      let cc := if tag == 11 then Arm64Cond.mi else .gt
      let op := if tag == 11 then ScalarFP.fmin else .fmax
      return [.call (some d) (compareFP w true) [],.unop d (.fpTest cc) d,
        .call none (binaryFP w op) [],.call none (selectFP w) [d]]
    let sx := isSigned ts[d]! || isSigned ts[a]! || isSigned ts[b]!
    let cc : Arm64Cond := if tag == 11 then (if sx then .lt else .lo) else (if sx then .gt else .hi)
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
  | _ => []

private def mapEdges (f : Edge → Option Edge) : Exit → Option Exit
  | .br e => do pure (.br (← f e))
  | .condBr c t n => do pure (.condBr c (← f t) (← f n))
  | other => some other

/-- Inlined returns can leave an empty unreachable join. Project the CFG
    from the entry, following *both* successors independent of the machine
    code. An `.unreachable` terminator on a live path still fails. -/
private def reachable (ir : Proc) (pcs : Array Nat) : Option (Proc × Array Nat) := do
  -- Validate arity and order even for arguments that will be discarded.
  for b in ir.blocks do
    for e in edges b.exit do
      let target ← ir.blocks[e.target]?
      guard (e.moves.map Prod.fst == target.params)
  let mut seen : Std.HashSet Nat := {}
  let mut todo := #[0]
  -- Each visited block adds at most two successors.
  for _ in [:2 * ir.blocks.size + 1] do
    let some i := todo.back? | break
    todo := todo.pop
    if seen.contains i then continue
    seen := seen.insert i
    let b ← ir.blocks[i]?
    for e in edges b.exit do todo := todo.push e.target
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
      | .record .. => pure ()
      | _ => for id in (dependencies op).2 do todo := todo.push id
    match b.exit with
    | .condBr id .. | .ret (some id) => todo := todo.push id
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
    | .record d _ => !deps.contains d || used.contains d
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
    | .condBr x .. => todo := todo.push (bi,x)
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

structure Witness where
  name : String
  ir : Proc
  cert : Cert

private def readProc (fmt : Format) (q : Arm64Policy) (code : Array Arm64Insn) : WireDecode Witness := do
  let lo := q.start
  let hi := q.stop
  let depth := frameDepth code lo hi
  let n ← count
  guard (n % 2 == 0 && lo < hi)
  let mut ts := #[]
  let mut homes := #[]
  for _ in [:n] do
    let t := (← byte).toNat
    guard (t ≤ 11)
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
      if depth ≤ slotOff j && [2,4,6,7].contains ts[id]! then n+4+id else id
    | _ => id
  let args := params.map raw
  let nb ← count 8192
  guard (nb > 0)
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
        if i < 8 || [2,4,6,7].contains t then ops := normalize t id (raw id) :: ops
    -- A shared expression DAG can denote an exponentially large tree
    -- (e.g. x := x+x). Bound structural comparison work before expanding it.
    let mut sizes : Std.HashMap Nat Nat := {}
    let mut budget := 4194304
    -- Deferred comparisons run at each consumer, after any effects in
    -- the SELECT arms. Keep their replies local to this block.
    let mut pending : Std.HashMap Nat (List U) := {}
    let mut prev := pc
    for _ in [:(← count 8192)] do
      let atPC := lo + (← u32).toNat
      guard (prev ≤ atPC && atPC ≤ hi)
      prev := atPC
      let tag := (← byte).toNat
      let mut seq := []
      if tag == 9 then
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
    let tail ← exitField n nb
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
  let cert : Cert := ⟨⟨lo,hi,cuts,homes⟩,incoming,q.targets⟩
  -- Even the omitted FP slots must be disjoint from surviving GP homes.
  for (f,_) in calls do guard (callApart cert (outgoing q.targets f))
  let targets := q.targets.map fun t =>
    if let some slots := calls[t.name]? then {t with args := slots.reverse} else t
  return ⟨q.name,ir,{cert with targets}⟩

private def readModule (fmt : Format) (p : Arm64Policy) (o : ObjectSpec) : WireDecode (List Witness) := do
  guard ((← u32) == 0x31543641)
  let ps := policies p o
  guard ((← count) == ps.length)
  let mut checked := []
  for q in ps do
    let nm ← name
    guard (nm == q.name)
    let reason ← byte
    guard (reason ≤ 10 && reason != 6)
    if reason == 0 then checked := (← readProc fmt q o.code) :: checked
  guard ((← get).remaining == 0)
  return checked.reverse

def decode (tv : ByteArray) (fmt : Format) (p : Arm64Policy) (o : ObjectSpec) : Option (List Witness) :=
  ((readModule fmt p o).run ⟨tv,0⟩).map Prod.fst

def valid (o : ObjectSpec) (w : Witness) := checkArm64CfgTv w.ir o.code w.cert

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
      ∀ w ∈ ws, checkArm64CfgTv w.ir o.code w.cert = true := by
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
  exact arm64_checkObject_cfg_tv_sound file (all w checked)

@[export mw_lean_explain_arm64_cfg_tv]
def explain (tv policy cert bytes : ByteArray) : String := Id.run do
  let some (f,p) := decodeArm64Policy policy | return "ARM64 CFG-TV malformed policy"
  let some (o,c) := decodeArm64Cert cert | return "ARM64 CFG-TV malformed certificate"
  let some ws := decode tv f p o | return "ARM64 CFG-TV malformed A6T1 or policy mismatch"
  if !arm64_checkObject f p c o bytes then return explainArm64Object policy cert bytes
  for w in ws do
    if valid o w then continue
    for b in [:w.ir.blocks.size] do
      if !checkBlock (model emptyImage w.cert) w.ir o.code w.cert.toBlockHomeCert b then
        let pc := (w.cert.cuts[b]?.map (·.pc)).getD 0
        return s!"ARM64 CFG-TV '{w.name}' block {b}, PC {pc}: value, call or edge mismatch"
    return s!"ARM64 CFG-TV '{w.name}': invalid entry or block table"
  return "ARM64 CFG-TV rejected"

end MallowCert.Arm64.Cfg
