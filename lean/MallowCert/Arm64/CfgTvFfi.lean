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

private def home : WireDecode (Option H) := do
  let x := (← u32).toNat
  if x == 0xffffffff then return none
  if x == 0xfffffffe then return some (.imm (BitVec.ofNat 64 (← u64).toNat))
  if x < 29 then return some (.reg (← regs[x]?))
  guard (32 ≤ x && x < 4128)
  return some (.frameSlot (x-32))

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

private def width (t : Nat) := if t == 5 || t == 6 then Arm64Width.w32 else .w64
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

private def binary (ts : Array Nat) (tag d a b : Nat) : Option (List U) := do
  let ty := ts[d]!
  let w := width ty
  let sx := isSigned ts[a]! || isSigned ts[b]!
  if tag ≥ 10 then
    let ops : Array Op := #[.cmp .eq,.cmp .ne,.cmp (if sx then .lt else .lo),
      .cmp (if sx then .le else .ls),.cmp (if sx then .gt else .hi),.cmp (if sx then .ge else .hs),
      .andThen,.orElse]
    return [.binop d (← ops[tag-10]?) a b]
  let div := if isSigned ty then Alu.sdiv else .udiv
  let ops := #[Alu.add,.sub,.mul,div,div,.and,.orr,.eor,.lsl,if isSigned ty then .asr else .lsr]
  let op ← ops[tag]?
  if tag == 4 then
    let tmp := ts.size + 1
    return .binop tmp (.alu op w) a b :: finish ty d (.select d (.combine true w) tmp b a)
  return finish ty d (.binop d (.alu op w) a b)

private def operation (ts : Array Nat) (tag : Nat) : WireDecode (List U) := do
  let n := ts.size
  let val := idField n
  match tag with
  | 0 => return []
  | 1 =>
    let d ← val
    return [.const d (BitVec.ofNat 64 (← u64).toNat),normalize ts[d]! d d]
  | 5 =>
    let kind := (← byte).toNat
    let d ← val
    let a ← val
    let b ← val
    let some ops := binary ts kind d a b | failure
    return ops
  | 6 => return [.select (← val) .choose (← val) (← val) (← val)]
  | 9 =>
    let x := (← u32).toNat
    guard (x == 0xffffffff || x < n)
    let f ← name
    let args ← ids n 8
    if x == 0xffffffff then return [.call none f args]
    return [.call (some x) f args,normalize ts[x]! x x]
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
  let mut j := (← u32).toNat
  guard (j ≤ n)
  let size := (← byte).toNat
  let mut stride := (← u32).toNat
  let off := (← u32).toNat
  guard ([1,2,4,8].contains size && stride > 0)
  -- A pool access needs a separate address expression when its stride or
  -- displacement cannot be represented in one register-offset instruction.
  if j != n && (off != 0 || (stride != 1 && stride != size)) then
    let dest := n+3
    if stride == 1 then setup := setup ++ [.binop dest (.alu .add .w64) a j]
    else if stride == 2^stride.log2 then setup := setup ++ [.binop dest (.addShift stride.log2) a j]
    else setup := setup ++ [.const (n+4) (BitVec.ofNat 64 stride),.select dest (.combine false .w64) j (n+4) a]
    a := dest
    j := n
    stride := 1
  if store then return setup ++ [.store size a j stride off d]
  let load : U := .load d size (size < 8 && sx) a j stride off
  return setup ++ (if ts[d]! == 7 then [load,normalize 7 d d] else [load])

private def readOp (ts : Array Nat) : WireDecode (List U) := do
  let tag := (← byte).toNat
  let n := ts.size
  let val := idField n
  if tag == 2 || tag == 3 then
    let d ← val
    let a ← val
    let t := ts[d]!
    let u := ts[a]!
    if tag == 2 then
      if t == 7 && u != 7 then return [.cast d (.bit false) a]
      if bits t < bits u then return [normalize t d a]
      return [.copy d a]
    if t == 7 && u != 7 then return [.binop d (.cmp .ne) a n]
    if bits t == 64 || u == 7 ||
        (if isSigned u then isSigned t && bits t ≥ bits u
         else bits t > bits u || (bits t == bits u && !isSigned t)) then return [.copy d a]
    return [normalize t d a]
  if tag == 4 then
    let kind ← byte
    let d ← val
    let a ← val
    let t := ts[d]!
    match kind with
    | 0 => return finish t d (.binop d (.alu .sub (width t)) n a)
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
      | 5 => pure [if width == 32 then .cast d .narrow a else .copy d a,
          .unop d (.lanes .cnt) d,.unop d (.lanes .addv) d,.cast d .narrow d]
      | _ => failure
    return if width == 32 && ts[d]! != 5 then ops ++ [normalize ts[d]! d d] else ops
  if tag == 14 then return globalAddress (← val) (n+2) (← name)
  if tag == 11 || tag == 12 then
    let d ← val
    let a ← val
    let b ← val
    let sx := isSigned ts[d]! || isSigned ts[a]! || isSigned ts[b]!
    let cc : Arm64Cond := if tag == 11 then (if sx then .lt else .lo) else (if sx then .gt else .hi)
    return [.binop (n+1) (.cmp cc) a b,.select d .choose (n+1) a b]
  operation ts tag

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
    | .ret (some x) | .condBr x .. => todo := todo.push (bi,x)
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
      todo := todo.push (fromBlock,(e.moves.lookup u).getD u)
  guard todo.isEmpty
  return seen

/-- Mallow may pass unused values around a cycle even though they have no
    allocation. Project out only parameters with no IR use on any downstream
    path. Perform this before consulting the homes, and validate the original
    arity and order even for the discarded arguments. -/
private def project (ir : Proc) (live : Array (Std.HashSet Nat)) : Option Proc := do
  let edge := fun (e : Edge) => do
    let target ← ir.blocks[e.target]?
    guard (e.moves.map Prod.fst == target.params)
    return {e with moves := e.moves.filter (fun p => live[e.target]!.contains p.1)}
  let mut blocks := #[]
  for bi in [:ir.blocks.size] do
    let b ← ir.blocks[bi]?
    let tail ← match b.exit with
      | .br e => do pure (Exit.br (← edge e))
      | .condBr c t f => do pure (Exit.condBr c (← edge t) (← edge f))
      | other => pure other
    let params := b.params.filter (live[bi]!.contains ·)
    blocks := blocks.push {b with params, exit := tail}
  return {ir with blocks}

structure Witness where
  name : String
  ir : Proc
  cert : Cert

private def readProc (nm : String) (lo hi : Nat) : WireDecode Witness := do
  let n ← count
  guard (n % 2 == 0 && lo < hi)
  let mut ts := #[]
  let mut homes := #[]
  for _ in [:n] do
    let t := (← byte).toNat
    guard (t ≤ 8)
    ts := ts.push t
    homes := homes.push (← home)
  let args ← ids n 8
  guard args.Nodup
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
    if bi == 0 then
      for id in args do ops := normalize ts[id]! id id :: ops
    -- A shared expression DAG can denote an exponentially large tree
    -- (e.g. x := x+x). Bound structural comparison work before expanding it.
    let mut sizes : Std.HashMap Nat Nat := {}
    let mut budget := 4194304
    let mut prev := pc
    for _ in [:(← count 8192)] do
      let atPC := lo + (← u32).toNat
      guard (prev ≤ atPC && atPC ≤ hi)
      prev := atPC
      let seq ← readOp ts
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
    blocks := blocks.push (Block.mk ps ops.reverse (← exitField n nb))
  let ir : Proc := ⟨args,blocks⟩
  let some live := imports ir | failure
  let some ir := project ir live | failure
  let mut cuts := #[]
  for bi in [:nb] do
    let mut hs := []
    if bi == 0 then hs := args.zip ((passed args.length).map Home.reg)
    else
      for id in live[bi]!.toList do
        if let some h := homes[id]?.join then hs := (id,h) :: hs
    cuts := cuts.push (Core.CfgTv.Cut.mk pcs[bi]! hs)
  return ⟨nm,ir,⟨lo,hi,cuts,homes⟩⟩

private def readModule (p : Arm64Policy) (o : ObjectSpec) : WireDecode (List Witness) := do
  guard ((← u32) == 0x31543641)
  let ps := policies p o
  guard ((← count) == ps.length)
  let mut checked := []
  for q in ps do
    let nm ← name
    guard (nm == q.name)
    let reason ← byte
    guard (reason ≤ 9)
    if reason == 0 then checked := (← readProc nm q.start q.stop) :: checked
  guard ((← get).remaining == 0)
  return checked.reverse

def decode (tv : ByteArray) (p : Arm64Policy) (o : ObjectSpec) : Option (List Witness) :=
  ((readModule p o).run ⟨tv,0⟩).map Prod.fst

def valid (o : ObjectSpec) (w : Witness) := checkArm64CfgTv w.ir o.code w.cert

@[export mw_lean_check_arm64_cfg_tv]
def status (tv policy cert bytes : ByteArray) : UInt32 :=
  match decodeArm64Policy policy,decodeArm64Cert cert with
  | some (f,p),some (o,c) =>
    match decode tv p o with
    | some ws => if arm64_checkObject f p c o bytes && ws.all (valid o) then 0 else 1
    | _ => 2
  | _,_ => 2

/-- The success code exported through the C bridge entails both object
    safety and translation validation for every checked policy row. -/
theorem status_sound {tv policy cert bytes} (ok : status tv policy cert bytes = 0) :
    ∃ f p o c ws, decodeArm64Policy policy = some (f,p) ∧ decodeArm64Cert cert = some (o,c) ∧
      decode tv p o = some ws ∧ arm64_checkObject f p c o bytes = true ∧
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
    (hw : decode tv p o = some ws) {w} (checked : w ∈ ws) :
    canonical f o = some bytes ∧
    (∃ parsed, parse f bytes = some parsed ∧ WordMatch bytes parsed o) ∧
    ∀ (im : Image), im.code = o.code → ∀ n v s,
      s.pc = im.base + 4*w.cert.start →
      (∀ arg ∈ w.ir.params.zip (passed w.ir.params.length), s.read arg.2 = v arg.1) →
      Simulates (model im w.cert) w.ir im.code w.cert n 0 v s := by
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
  let some ws := decode tv p o | return "ARM64 CFG-TV malformed A6T1 or policy mismatch"
  if !arm64_checkObject f p c o bytes then return explainArm64Object policy cert bytes
  for w in ws do
    if valid o w then continue
    for b in [:w.ir.blocks.size] do
      if !checkBlock (model emptyImage w.cert) w.ir o.code w.cert b then
        let pc := (w.cert.cuts[b]?.map (·.pc)).getD 0
        return s!"ARM64 CFG-TV '{w.name}' block {b}, PC {pc}: value, call or edge mismatch"
    return s!"ARM64 CFG-TV '{w.name}': invalid entry or block table"
  return "ARM64 CFG-TV rejected"

end MallowCert.Arm64.Cfg
