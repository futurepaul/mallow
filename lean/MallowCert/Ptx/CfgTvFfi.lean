import MallowCert.Ptx.CfgTv
import MallowCert.PtxFfi
import MallowCert.CfgTvWire

namespace MallowCert.Ptx.Cfg
open Core.CfgTv WireReader CfgTvWire

/- PXT1: one policy-bound kernel. PCs count decoded instructions (labels
included). Value 2*i names an IR word or buffer pointer, 2*i+1 its length.
Only the PC hints come from emission. Source operations, argument names,
types, strides and simultaneous substitutions are independent of the PTX. -/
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

private def exitField (n blocks : Nat) : WireDecode Exit := do
  match ← WireReader.byte with
  | exitVoid => return .ret none
  | exitValue => return .ret (some (← idField n))
  | exitBr => return .br (← edge n blocks)
  | exitCondBr => return .condBr (← idField n) (← edge n blocks) (← edge n blocks)
  | exitUnreachable => return .unreachable
  | _ => failure

abbrev U := IrOp Fn
abbrev Types := Array PtxType

private def scalar (t : PtxType) := t != .f16 && t.bytes ≤ 8
private def wide (t : PtxType) := t.bytes == 8
private def regTy : PtxType → PtxType
  | .u8 | .u16 => .u32
  | .s8 | .s16 => .s32
  | t => t

private def low (d x : Nat) : U := .unop d .low x
private def bin (d : Nat) (op : Bin) (x y : Nat) : U := .binop d (.bin op) x y
private def getInput (d : Nat) (tag : String) : U := .call (some d) tag []

private def narrow (d n : Nat) (t : PtxType) : List U :=
  if t == .u8 || t == .u16 then [.const n (bits (t.modulus-1)),bin d .band d n] else []

private def coerce (ts : Types) (x d : Nat) (dst : PtxType) (move := false) : List U :=
  let src := regTy ts[x]!
  let t := regTy dst
  let n := ts.size + 10
  if !scalar t then []
  else if src == .f32 && t == .f32 then [if move && x != d then low d x else .copy d x]
  else if src == .f32 then [.unop d (.toInt (wide t) t.signed) x]
  else if t == .f32 then [.unop d (.fromInt (wide src) src.signed) x]
  else if src == .pred && t != .pred then
    [.const n 1,.const (n+1) 0,.select d (.tri (if wide t then .sel64 else .sel)) n (n+1) x]
  else if src == t && (!move || t == .pred || wide t) then [.copy d x]
  else if wide src && wide t then [.copy d x]
  else if src == .s32 && t == .s64 then
    [.const n 2147483648,bin d .xor32 x n,bin d .sub64 d n]
  else [low d x]

private def compare (ts : Types) (d a b : Nat) (cmp : Cmp) : List U := Id.run do
  let l := ts[a]!
  let r := ts[b]!
  if l.floating || r.floating then
    let n := ts.size
    return coerce ts a n .f32 ++ coerce ts b (n+1) .f32 ++ [.binop d (.compare cmp) n (n+1)]
  let signed := l.signed || r.signed
  let w := wide l || wide r
  let t : PtxType := if w then (if signed then .s64 else .u64) else if signed then .s32 else .u32
  let x := ts.size
  let y := x + 1
  let mut ops := coerce ts a x t ++ coerce ts b y t
  if signed then
    let flip := if w then Bin.xor64 else Bin.xor32
    ops := ops ++ [.const (x+2) (bits (t.modulus/2)),bin x flip x (x+2),bin y flip y (x+2)]
  else if !w then ops := ops ++ [low x x,low y y]
  let op : Bin := match cmp with
    | .lt | .gt => .lt
    | .le | .ge => .le
    | .eq => .eq
    | _ => .ne
  return ops ++ [if cmp == .gt || cmp == .ge then bin d op y x else bin d op x y]

private def binary (ts : Types) (d a b : Nat) (tag : UInt8) : Option (List U) := do
  let t := ts[d]!
  let x := ts.size
  let y := x+1
  let w := wide t
  if !scalar t then return []
  if t == .f32 then
    let op ← match tag with
      | binAdd => pure Core.ScalarFp.Op.add | binSub => pure .sub
      | binMul => pure .mul | binDiv => pure .div | _ => failure
    return coerce ts a x t ++ coerce ts b y t ++ [.binop d (.fp op false) x y]
  let op ← match tag with
    | binEq => return compare ts d a b .eq
    | binNe => return compare ts d a b (if ts[a]!.floating || ts[b]!.floating then .neu else .ne)
    | binLt => return compare ts d a b .lt
    | binLe => return compare ts d a b .le
    | binGt => return compare ts d a b .gt
    | binGe => return compare ts d a b .ge
    | binAdd => pure (if w then Bin.add64 else .add32)
    | binSub => pure (if w then .sub64 else .sub32)
    | binMul => pure (if w then .mul64 else .mul32)
    | binDiv => pure .div32
    | binRem => pure .rem32
    | binBitAnd | binAnd => pure .band
    | binBitOr | binOr => pure .bor
    | binBitXor => pure .xor32
    | binShl => pure .shl
    | binShr => pure .shr
    | _ => failure
  let rhsTy := if tag == binShl || tag == binShr then PtxType.u32 else t
  return coerce ts a x t ++ coerce ts b y rhsTy ++ [bin d op x y] ++ narrow d x t

private def memory (ts : Types) (w : Bool) : WireDecode (List U) := do
  let n := ts.size
  let d ← idField n
  let a ← idField n
  let j ← idField n
  let stride := (← u32).toNat
  let off := (← u32).toNat
  let space ← name
  let ty ← name
  let shared := space == "shared"
  let base := if shared then n+1 else a
  let some sp := Space.parse space | failure
  let gather := ty == "ldmatrix"
  let some t := PtxType.parse (if gather then "v4.u32" else ty) | failure
  guard (stride > 0 && (!gather || (shared && !w)))
  let mut ops : List U := []
  if shared then ops := [getInput base ("shared." ++ (← name))]
  let long := wide ts[j]!
  if stride == 1 then ops := ops ++ [if long then .copy n j else low n j]
  else ops := ops ++ [.const (n+2) (bits stride),bin n (if long then .mul64 else .wide) j (n+2)]
  if off > 0 then ops := ops ++ [.const (n+2) (bits off),bin n .add64 n (n+2)]
  ops := ops ++ [bin n .add64 base n]
  let tag := if gather then ldmatrixText else memTag w sp t
  if !scalar t then return ops ++ [.call none tag [n]]
  if w then return ops ++ coerce ts d (n+3) t ++ [.call none tag [n,n+3]]
  return ops ++ [.call (some d) tag [n]]

private def intrinsic (ts : Types) (d : Nat) (nm : String) (args : List Nat) : Option (List U) := do
  let n := ts.size
  if let [builtin,axis] := nm.splitOn "." then
    guard (args.isEmpty && ["x","y","z"].contains axis)
    match builtin with
    | "local_id" => return [getInput d ("tid." ++ axis)]
    | "group_id" => return [getInput d ("ctaid." ++ axis)]
    | "workgroup_size" => return [getInput d ("ntid." ++ axis)]
    | "global_id" => return [getInput n ("ctaid." ++ axis),getInput (n+1) ("ntid." ++ axis),
        getInput (n+2) ("tid." ++ axis),bin n .mul32 n (n+1),bin d .add32 n (n+2)]
    | _ => failure
  match nm,args with
  | "warp_shfl_down",[x,y] =>
    let data := low n x
    return coerce ts y (n+1) .u32 ++ [data,.call (some n) "shfl.down" [n,n+1]] ++
      (if scalar ts[d]! then [low d n] else [])
  | "min",[x,y] | "max",[x,y] =>
    if !scalar ts[d]! then return []
    let op := if ts[d]! == .f32 then Fn.fp (if nm == "min" then .min else .max) false
      else Fn.bin (if nm == "min" then .min32 else .max32)
    return coerce ts x n ts[d]! ++ coerce ts y (n+1) ts[d]! ++ [.binop d op n (n+1)]
  | "f32_to_bits",[x] | "f32_from_bits",[x] => return [low d x]
  | "fma",[x,y,z] | "fma_f32",[x,y,z] => return [.select d (.fp .fma false) x y z]
  | "sqrt_f32",[x] => return coerce ts x n .f32 ++ [.unop d (.fp .sqrt false) n]
  | _,[x] =>
    let op ← match nm with
      | "rsqrt_f32" => pure Op.rsqrt_approx | "rcp_f32" => pure .rcp_approx
      | "sin_f32" => pure .sin_approx | "cos_f32" => pure .cos_approx
      | "exp2_f32" => pure .ex2_approx | _ => failure
    return coerce ts x n .f32 ++ [.call (some d) ("opaque." ++ op.text ++ ".f32") [n]]
  | "dp4a_i32",[x,y,z] | "dp4a_u32",[x,y,z] =>
    return [.select d (.tri (if nm == "dp4a_i32" then .dotS else .dotU)) x y z]
  | "mma_m16n8k16_s8",_ => return [.call none Mma.k16_s8.text []]
  | "mma_m16n8k16_u8",_ => return [.call none Mma.k16_u8.text []]
  | "mma_m16n8k32_s8",_ => return [.call none Mma.k32_s8.text []]
  | "mma_m16n8k32_u8",_ => return [.call none Mma.k32_u8.text []]
  | _,_ => failure

private def readOp (ts : Types) : WireDecode (List U) := do
  let n := ts.size
  let id := idField n
  let tag ← byte
  match tag with
  | opNop => return []
  | opLoad | opStore => memory ts (tag == opStore)
  | opConst =>
    let d ← id
    let k ← u64
    let t := ts[d]!
    if !scalar t then return []
    let lit : U := .const d (bits k.toNat)
    if t == .pred then return [lit,low d d,.const n 0,low n n,bin d .ne d n]
    return [lit] ++ (if wide t then [] else [low d d]) ++ narrow d n t
  | opCopy | opCast =>
    let d ← id
    let a ← id
    let t := ts[d]!
    if !scalar t then return []
    if t == .pred && ts[a]! == .f32 then
      return [.const n 0,.binop d (.compare .neu) a n]
    if t == .pred && ts[a]! != .pred then
      return [low d a,.const n 0,low n n,bin d .ne d n]
    return coerce ts a d t true ++
      (if tag == opCast || t != ts[a]! then narrow d n t else [])
  | opRawCopy => return [.copy (← id) (← id)]
  | opUnop =>
    let d ← id
    let x ← id
    let op ← byte
    if !scalar ts[d]! then return []
    if ts[d]! == .f32 then
      guard (op == unNeg)
      return coerce ts x n .f32 ++ [.unop d (.fp .neg false) n]
    if ts[x]! == .pred then return [.const n 0,bin d .eq x n]
    if op == unBitNot then return [.call (some d) "not.b32" [x]]
    guard (op == unNot)
    return [low d x,.const n 0,low n n,bin d .eq d n]
  | opBinop =>
    let some ops := binary ts (← id) (← id) (← id) (← byte) | failure
    return ops
  | opSelect =>
    let d ← id
    let c ← id
    let a ← id
    let b ← id
    let t := ts[d]!
    if !scalar t then return []
    let t' := if t == .pred then PtxType.u32 else t
    return coerce ts a n t' ++ coerce ts b (n+1) t' ++
      [.select d (.tri (if wide t then .sel64 else .sel)) n (n+1) c] ++
      (if t == .pred then [low d d,.const n 0,low n n,bin d .ne d n] else [])
  | opCall =>
    let nm ← name
    if nm == "barrier" then return [.call none "bar.sync" []]
    let some ops := intrinsic ts (← id) nm (← ids n 8) | failure
    return ops
  | opSimdToGpr =>
    let d ← id
    let a ← id
    let lane ← idField 4
    return [getInput d s!"lane.{a/2}.{lane}"]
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
  | _ => []

private def mapEdges (f : Edge → Option Edge) : Exit → Option Exit
  | .br e => do pure (.br (← f e))
  | .condBr c t n => do pure (.condBr c (← f t) (← f n))
  | other => some other

/-- Inlined returns can leave an empty unreachable join. Project the CFG
    from the entry, following *both* successors independent of the machine
    code. An `.unreachable` terminator on a live path still fails. -/
private def reachable (ir : Proc) (pcs : Array Nat) : Option (Proc × Array Nat) := do
  -- Validate the original substitution before any block renumbering.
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
    -- Check every incoming word of each simultaneous substitution.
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
  ir : Proc
  cert : Cert

-- An edge's word moves truncate to their declared width. Compute all
-- conversions into fresh names before applying the parallel substitution.
private def edgeOps (ts : Types) (e : Edge) (start : Nat) : Option (List U × Edge) := do
  let mut ops := []
  let mut moves := []
  for (d,x) in e.moves, j in [:e.moves.length] do
    guard (ts[d]! == ts[x]! && scalar ts[d]!)
    if d != x && !wide ts[d]! && ts[d]! != .pred then
      ops := low (start+j) x :: ops
      moves := (d,start+j) :: moves
    else moves := (d,x) :: moves
  return (ops.reverse,{e with moves := moves.reverse})

private def finish (ts : Types) (tail : Exit) : Option (List U × Exit) := do
  let n := ts.size+16
  match tail with
  | .br e =>
    let (ops,edge) ← edgeOps ts e n
    return (ops,.br edge)
  | .condBr c y z =>
    let (a,yes) ← edgeOps ts y n
    let (b,no) ← edgeOps ts z (n+y.moves.length)
    guard (ts[c]! == .pred)
    return (a ++ b,.condBr c yes no)
  | .ret none | .unreachable => return ([],tail)
  | _ => failure

private def readBody (m : PtxModule) : WireDecode Witness := do
  let mut ts := #[]
  let mut homes : Array (Option H) := #[]
  for i in [:(← count 262144)] do
    let ty ← name
    let fat := ty == "buffer"
    let some t := PtxType.parse (if fat then "u64" else ty) | failure
    ts := (ts.push t).push PtxType.u64
    homes := (homes.push (some (.reg (if fat then .ptr i else .r i)))).push
      (if fat then some (.reg (.len i)) else none)
  let n := ts.size
  let mut params : List U := []
  let mut abi := []
  for _ in [:(← count 256)] do
    let d ← idField n
    let nm := "param_" ++ (← name)
    guard (d % 2 == 0)
    if homes[d+1]?.join |>.isSome then
      abi := (.u64,nm ++ "_len") :: (.u64,nm ++ "_ptr") :: abi
      params := getInput (d+1) ("param.u64." ++ nm ++ "_len") ::
        getInput d ("param.u64." ++ nm ++ "_ptr") :: params
    else
      let t := ts[d]!
      let ty := if t == .pred then PtxType.u32 else regTy t
      abi := (ty,nm) :: abi
      params := getInput d ("param." ++ ty.text ++ "." ++ nm) :: params
      if t == .pred then
        params := bin d .ne d n :: low n n :: .const n 0 :: low d d :: params
      params := (narrow d n t).reverse ++ params
  guard (abi.reverse == m.params)
  let nb ← count 65536
  let mut blocks := #[]
  let mut pcs := #[]
  let mut extra : Array (Nat × Block Fn) := #[]
  for bi in [:nb] do
    let pc ← idField m.code.size
    pcs := pcs.push pc
    let ps ← ids n
    guard (ps.length == (Std.HashSet.ofList ps).size)
    let mut ops := if bi == 0 then params else []
    let mut start := pc
    let mut first := true
    let mut prev := pc
    let mut sizes : Std.HashMap Nat Nat := {}
    let mut budget := 0
    for _ in [:(← count 32768)] do
      let atPC ← idField (m.code.size+1)
      guard (prev ≤ atPC)
      prev := atPC
      let seq ← readOp ts
      for op in seq do
        let (d,uses) := dependencies op
        let cost := uses.foldl (fun k id => k + sizes.getD id 1) 1
        budget := budget + cost
        guard (budget ≤ 4194304)
        if let some id := d then
          sizes := sizes.insert id (if op matches .call .. then 1 else cost)
        ops := op :: ops
      if let some last := seq.getLast? then
        if let some d := (dependencies last).1 then
          if d < n && scalar ts[d]! then
            ops := .record d atPC :: ops
            -- Bound structural term equality on long unrolled reductions.
            if budget > 4096 && start < atPC then
              let dest := nb + extra.size + (if first then 0 else 1)
              let part := Block.mk (if first then ps else []) ops.reverse (.br ⟨dest,[]⟩)
              if first then blocks := blocks.push part else extra := extra.push (start,part)
              first := false
              start := atPC
              sizes := {}
              budget := 0
              ops := []
    let some (moves,tail) := finish ts (← exitField n nb) | failure
    let part := Block.mk (if first then ps else []) (ops.reverse ++ moves) tail
    if first then blocks := blocks.push part else extra := extra.push (start,part)
  guard (blocks.size + extra.size ≤ 131072)
  for (pc,b) in extra do
    blocks := blocks.push b
    pcs := pcs.push pc
  let some (ir,starts) := reachable ⟨[],blocks⟩ pcs | failure
  let some live := imports ir | failure
  let mut cuts := #[]
  for i in [:ir.blocks.size] do
    let mut hs := []
    for id in live[i]!.toList do
      let some loc := homes[id]?.join | failure
      hs := (id,loc) :: hs
    cuts := cuts.push (Core.CfgTv.Cut.mk starts[i]! hs)
  return ⟨ir,⟨0,m.code.size,cuts,homes⟩⟩

def decode (tv : ByteArray) (m : PtxModule) : Option Witness := do
  let parse : WireDecode Witness := do
    guard ((← u32) == ptxMagic && (← name) == m.name)
    readBody m
  let (w,r) ← parse.run ⟨tv,0⟩
  guard (r.remaining == 0)
  return w

/-- No skip row can satisfy this ABI. The caller runs checkPtx alone for
unsupported procedures and keeps them out of the compared count. -/
@[export mw_lean_check_ptx_cfg_tv]
def status (tv policy cert ptx : ByteArray) : UInt32 :=
  match decodePtxPolicy policy, decodePtxCert cert with
  | some p,some m =>
    if (renderPtx m).toUTF8 == ptx && certify m p then
      match decode tv m with
      | some w => if checkPtxCfgTv m w.ir w.cert then 0 else 1
      | none => 2
    else 1
  | _,_ => 2

theorem status_sound {tv policy cert ptx} (ok : status tv policy cert ptx = 0) :
    checkPtx policy cert ptx = 0 ∧
    ∃ p m w, decodePtxPolicy policy = some p ∧ decodePtxCert cert = some m ∧
      (renderPtx m).toUTF8 = ptx ∧ certify m p ∧ decode tv m = some w ∧
      checkPtxCfgTv m w.ir w.cert := by
  unfold status at ok
  split at ok <;> try contradiction
  rename_i p m hp hm
  split at ok <;> try contradiction
  rename_i safety
  split at ok <;> try contradiction
  rename_i w hw
  split at ok <;> try contradiction
  obtain ⟨text,safe⟩ := Bool.and_eq_true_iff.mp safety
  exact ⟨by simp only [checkPtx,hp,hm,safety,↓reduceIte],p,m,w,hp,hm,beq_iff_eq.mp text,safe,hw,by assumption⟩

@[export mw_lean_explain_ptx_cfg_tv]
def explain (tv policy cert ptx : ByteArray) : String := Id.run do
  if checkPtx policy cert ptx != 0 then return explainPtx policy cert ptx
  let some m := decodePtxCert cert | return "malformed PTX certificate"
  let some w := decode tv m | return s!"PTX CFG-TV '{m.name}': malformed PXT1 or ABI mismatch"
  let rows := code m
  for i in [:w.ir.blocks.size] do
    if !checkBlock model w.ir rows w.cert i then
      let pc := (w.cert.cuts[i]?.map (·.pc)).getD 0
      return s!"PTX CFG-TV '{m.name}' block {i}, PC {pc}: value, effect or edge mismatch"
  return s!"PTX CFG-TV '{m.name}': invalid entry or block table"

end MallowCert.Ptx.Cfg

namespace MallowCert.Ptx
open Core.CfgTv Cfg

theorem ptx_checkObject_cfg_tv_sound {tv policy cert ptx} (ok : Cfg.status tv policy cert ptx = 0) :
    checkPtx policy cert ptx = 0 ∧
    ∃ p m w, decodePtxPolicy policy = some p ∧ decodePtxCert cert = some m ∧
      (renderPtx m).toUTF8 = ptx ∧ certify m p ∧ Cfg.decode tv m = some w ∧
      ∀ n regs, Simulates model w.ir (code m) w.cert n 0 (fun _ => 0) ⟨0,regs⟩ := by
  obtain ⟨safe,p,m,w,hp,hm,text,certified,hw,tv⟩ := status_sound ok
  exact ⟨safe,p,m,w,hp,hm,text,certified,hw,ptx_check_cfg_tv_sound tv⟩

end MallowCert.Ptx
