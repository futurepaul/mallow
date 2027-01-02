import MallowCert.WasmMachine

/-! Canonical instruction streams. The object and certificate readers both
    use this decoder, including the policy-dependent guard expansions. -/
namespace MallowCert.Wasm

private def leb (signed : Bool) (v : Int) : Nat → Bytes
  | 0 => []
  | fuel+1 =>
    let b := (v % 128).toNat
    let next := v / 128
    if (next == 0 && (!signed || b < 64)) || (signed && next == -1 && b ≥ 64)
    then [b.toUInt8]
    else (b+128).toUInt8 :: leb signed next fuel

def uleb (n : Nat) := leb false n 5
def sleb (n : Int) := leb true n 10

private def readLocal (i : Nat) : Bytes := Op.localGet :: uleb i
private def writeLocal (i : Nat) : Bytes := Op.localSet :: uleb i
private def iconst (w : Word) (n : Int) : Bytes := (if w == .w32 then Op.i32Const else Op.i64Const) :: sleb n
def addrConst (n : Nat) : Bytes := iconst .w32 (signed 32 n)
private def release (fp n : Nat) := [Op.nop] ++ readLocal fp ++ addrConst n ++ [Bin.opcode .w32 .add, Op.globalSet, 0]

private def guardBytes (fp : Nat) (mode : Option (Signature × Nat)) (entering := false) : Bytes :=
  match mode with
  | none => [Op.ifThen, emptyBlock, Op.unreachable, Op.endBlock]
  | some (sig,n) =>
    let zero := match sig.result with
      | none => []
      | some .i64 => iconst .w64 0
      | _ => iconst .w32 0
    [Op.ifThen, emptyBlock] ++ zero ++ (if entering || n == 0 then [] else release fp n) ++ [Op.ret, Op.endBlock]

/-- Check the final effective address after any i32 arithmetic. Both end
    points are widened before addition. A u32 count times a u32 stride
    plus a u32 base always fits in 64 bits. -/
private def memGuard (trapIf : Bytes) (fp : Nat) (op : MemOp) (r : Region) (width : Nat) : Bytes :=
  let extend := Unary.opcode (.extend false)
  let (base, len) := match r with
    | .slice b n scale => (readLocal b, readLocal n ++ [extend] ++ iconst .w64 scale ++ [Bin.opcode .w64 .mul])
    | .ptr b size => (readLocal b, iconst .w64 size)
    | .static b size => (addrConst b, iconst .w64 size)
    | .frame size => (readLocal fp, iconst .w64 size)
  let tmp := scratch fp op.ty
  [Op.nop] ++ (if op.write then writeLocal tmp else []) ++ [Op.localTee] ++ uleb (fp+1) ++
    base ++ [Cmp.opcode .w32 .ltU] ++ readLocal (fp+1) ++ [extend] ++ iconst .w64 width ++
    [Bin.opcode .w64 .add] ++ base ++ [extend] ++ len ++
    [Bin.opcode .w64 .add, Cmp.opcode .w64 .gtU, Bin.opcode .w32 .or] ++ trapIf ++
    readLocal (fp+1) ++ (if op.write then readLocal tmp else [])

private def divGuard (trapIf : Bytes) (fp : Nat) (w : Word) (op : DivOp) : Bytes :=
  let a := lhsScratch fp w
  let b := scratch fp w.ty
  let eq := Cmp.opcode w .eq
  [Op.nop] ++ writeLocal b ++ writeLocal a ++ readLocal b ++ unaryCode (.eqz w) ++ trapIf ++
    (if op == .divS then
      readLocal a ++ iconst w (-(2^(w.bits-1))) ++ [eq] ++ readLocal b ++
      iconst w (-1) ++ [eq, Bin.opcode .w32 .and] ++ trapIf else []) ++ readLocal a ++ readLocal b

private def fconst (x : UInt32) : Bytes :=
  Op.f32Const :: (List.range 4).map fun i => (x.toNat >>> (8*i)).toUInt8

private def viewGuard (trapIf : Bytes) (fp len : Nat) : Bytes :=
  let a := fp+3
  let b := fp+5
  let c := fp+7
  let d := fp+8
  let gt := fun i j => readLocal i ++ readLocal j ++ [Cmp.opcode .w64 .gtU]
  let bad := fun i j => gt i j ++ readLocal j ++ readLocal len ++
    [Unary.opcode (.extend false), Cmp.opcode .w64 .gtU, Bin.opcode .w32 .or]
  [Op.nop, Op.nop, Op.nop] ++ writeLocal d ++ writeLocal c ++ writeLocal b ++ writeLocal a ++
    bad a b ++ bad c d ++ [Bin.opcode .w32 .or] ++ gt b c ++ gt d a ++ [Bin.opcode .w32 .and, Bin.opcode .w32 .or] ++ trapIf

def encodeOp (mode : Option (Signature × Nat)) (fp : Nat) : WasmInsn → Bytes
  | .unreachable => [Op.unreachable]
  | .block => [Op.block, emptyBlock] | .loop => [Op.loop, emptyBlock] | .ifThen => [Op.ifThen, emptyBlock]
  | .otherwise => [Op.otherwise] | .end => [Op.endBlock] | .br d => Op.br :: uleb d | .brIf d => Op.brIf :: uleb d
  | .brTable ds d => Op.brTable :: uleb ds.length ++ ds.flatMap uleb ++ uleb d
  | .ret => [Op.ret] | .call i => Op.call :: uleb i
  | .returnCallIndirect i => Op.returnCallIndirect :: uleb i ++ [0]
  | .drop => [Op.drop] | .select => [Op.select]
  | .get i => readLocal i | .set i => writeLocal i | .tee i => Op.localTee :: uleb i
  | .globalGet => [Op.globalGet, 0] | .globalSet => [Op.globalSet, 0]
  | .iconst w x => iconst w x
  | .fconst x => fconst x
  | .dconst x => Op.f64Const :: (List.range 8).map fun i => (x.toNat >>> (8*i)).toUInt8
  | .bin w op => [Bin.opcode w op]
  | .cmp w op => [Cmp.opcode w op]
  | .unary op => unaryCode op
  | .float w op => [FBin.opcode w op]
  | .vector op => Op.simd :: uleb op.opcode
  | .quot w op g => (if g then divGuard (guardBytes fp mode) fp w op else []) ++ [DivOp.opcode w op]
  | .divConst w op k => [Op.nop] ++ iconst w k ++ [DivOp.opcode w op]
  | .views len => viewGuard (guardBytes fp mode) fp len
  | .mem op off bound =>
    (match bound with
      | none => []
      | some (r, width) => memGuard (guardBytes fp mode) fp op r width) ++ memCode op ++ uleb op.align ++ uleb off
  | .enter n floor =>
    [Op.nop, Op.globalGet, 0] ++ addrConst n ++ [Cmp.opcode .w32 .ltU, Op.globalGet, 0] ++
    addrConst n ++ [Bin.opcode .w32 .sub, Op.localTee] ++ uleb fp ++ addrConst floor ++
    [Cmp.opcode .w32 .ltU, Bin.opcode .w32 .or] ++ guardBytes fp mode true ++ readLocal fp ++ [Op.globalSet, 0]
  | .zeroFrame n => [Op.nop, Op.nop] ++ readLocal fp ++ addrConst 0 ++ addrConst n ++ [Op.misc, Op.memoryFill, 0]
  | .leave n => release fp n

def encodeInsn := encodeOp none

abbrev Reader := StateT Bytes Option

def byte : Reader UInt8 := do
  let b :: rest ← get | failure
  set rest
  return b

def expect (bs : Bytes) : Reader Unit := do
  for b in bs do guard ((← byte) == b)

private def readLeb (sign : Bool) (bits : Nat) : Reader Int := do
  let mut n := 0
  let mut scale := 1
  let mut raw : Bytes := []
  for _i in [:(bits+6)/7] do
    let b ← byte
    raw := b :: raw
    n := n + (b.toNat % 128) * scale
    scale := scale * 128
    if b < 128 then
      let x := if sign && b ≥ 64 then (n : Int) - scale else (n : Int)
      if sign then
        guard (-(2^(bits-1)) ≤ x && x < 2^(bits-1) && sleb x == raw.reverse)
      else guard (n < 2^bits && uleb n == raw.reverse)
      return x
  failure

def readU : Reader Nat := do return (← readLeb false 32).toNat
def readS (w : Word) := readLeb true w.bits

def full {α} (r : Reader α) (bs : Bytes) : Option α := do
  let (x, []) ← r.run bs | none
  return x

def many {α} (n : Nat) (r : Reader α) : Reader (List α) := do
  let mut xs := []
  for _i in [:n] do xs := (← r) :: xs
  return xs.reverse

private def words := [Word.w32, .w64]
private def divs := [DivOp.divS, .divU, .remS, .remU]
private def memOps := [MemOp.load8S, .load8U, .load16S, .load16U, .load32, .load64, .loadF,
  .loadD, .storeD, .loadV, .store8, .store16, .store32, .store64, .storeF, .storeV]

/-- Instructions with no variable operands, including fixed multi-byte encodings. -/
def fixedInsns : List WasmInsn :=
  [.unreachable, .block, .loop, .ifThen, .otherwise, .end, .ret, .drop, .select, .globalGet, .globalSet,
   .unary .promote, .unary .demote, .unary .wrap, .unary (.extend true), .unary (.extend false)] ++
  [.and, .or, .xor, .add32, .sub32, .mul32, .addF, .subF, .mulF, .divF].map WasmInsn.vector ++
  words.flatMap fun w =>
    [.unary (.eqz w), .unary (.reinterpret w true), .unary (.reinterpret w false)] ++
    (words.flatMap fun src => [.unary (.convert w src true), .unary (.convert w src false),
      .unary (.sat w src true), .unary (.sat w src false)]) ++
    [.neg, .sqrt, .ceil, .floor, .trunc].map (fun op => WasmInsn.unary (.fp w op)) ++
    [.add, .sub, .mul, .div, .min, .max, .eq, .ne, .lt, .gt, .le, .ge].map (WasmInsn.float w) ++
    [.add, .sub, .mul, .and, .or, .xor, .shl, .shrS, .shrU, .rotl].map (WasmInsn.bin w) ++
    [.clz, .ctz, .popcnt].map (fun op => WasmInsn.unary (.count w op)) ++
    [.eq, .ne, .ltS, .ltU, .gtS, .gtU, .leS, .leU, .geS, .geU].map (WasmInsn.cmp w) ++
    divs.map fun d => .quot w d false

private def fixedTable := fixedInsns.map fun i => (encodeInsn 0 i, i)

def guardMode (meter : Bool) (c : Contract) : Option (Signature × Nat) :=
  if meter then some (c.sig,c.frame) else none

private def macros (meter : Bool) (p : Policy) (c : Contract) (fp : Nat) : List (Bytes × WasmInsn) :=
  let xs : List WasmInsn := [.enter c.frame p.floor, .leave c.frame] ++
    (words.flatMap fun w => divs.map fun d => WasmInsn.quot w d true) ++
    c.grants.flatMap fun g =>
      (match g.region with | .slice _ n _ => [.views n] | _ => []) ++
      memOps.map fun op => WasmInsn.mem op 0 (some (g.region, op.bytes))
  let mode := guardMode meter c
  xs.map fun i => (encodeOp mode fp i, i)

private def lookupInsn (table : List (Bytes × WasmInsn)) : Reader WasmInsn := do
  let xs ← get
  let some (bs,i) := table.find? (fun x => x.1.isPrefixOf xs) | failure
  set (xs.drop bs.length)
  return i

private def readInsn (fp : Nat) (ms : List (Bytes × WasmInsn)) : Reader WasmInsn := do
  let xs ← get
  let b ← byte
  if b == Op.br then return .br (← readU)
  if b == Op.brIf then return .brIf (← readU)
  if b == Op.brTable then
    let n ← readU
    guard (n ≤ 4096)
    let ds ← many n readU
    return .brTable ds (← readU)
  if b == Op.call then return .call (← readU)
  if b == Op.returnCallIndirect then
    let idx ← readU
    guard ((← byte) == 0)
    return .returnCallIndirect idx
  if b == Op.localGet then return .get (← readU)
  if b == Op.localSet then return .set (← readU)
  if b == Op.localTee then return .tee (← readU)
  if b == Op.i32Const then return .iconst .w32 (← readS .w32)
  if b == Op.i64Const then return .iconst .w64 (← readS .w64)
  if b == Op.f32Const then
    let bs ← many 4 byte
    return .fconst (bs.foldr (fun x n => x.toUInt32 + (n <<< 8)) 0)
  if b == Op.f64Const then
    let bs ← many 8 byte
    return .dconst (bs.foldr (fun x n => x.toUInt64 + (n <<< 8)) 0)
  if b == Op.nop then
    -- Decode the actual fill count independently. A short fill is a
    -- well-formed instruction that must fail definite initialization.
    if xs[1]? == some Op.nop && xs[2]? == some Op.localGet then
      expect ([Op.nop] ++ readLocal fp ++ addrConst 0 ++ [Op.i32Const])
      let n := (word .w32 (← readS .w32)).bits
      expect [Op.misc, Op.memoryFill, 0]
      return .zeroFrame n
    let next := xs[1]?
    if next == some Op.i32Const || next == some Op.i64Const then
      let w := if (← byte) == Op.i32Const then Word.w32 else .w64
      let k ← readS w
      let op ← byte
      let some d := divs.find? (fun d => DivOp.opcode w d == op) | failure
      return .divConst w d k
    set xs
    lookupInsn ms
  else
    set xs
    if let some op := memOps.find? (fun op => (memCode op).isPrefixOf xs) then
      expect (memCode op)
      guard ((← readU) == op.align)
      return .mem op (← readU) none
    lookupInsn fixedTable

def readCode (p : Policy) (c : Contract) (fp : Nat) (meter : Bool) : Reader (List WasmInsn) := do
  let ms := macros meter p c fp
  let mut code := []
  for _i in [:(← get).length] do
    if (← get).isEmpty then break
    code := (← readInsn fp ms) :: code
  return code.reverse

def encodeCode (mode : Option (Signature × Nat)) (fp : Nat) (code : List WasmInsn) : Bytes :=
  code.flatMap (encodeOp mode fp)

/-- As in the object checker, require the inverse on the full byte stream.
    Unchecked ASTs have unbounded immediates, and the bytes of a guard
    alone do not identify its grant independently of the contract. -/
def CanonicalCode (p : Policy) (c : Contract) (fp : Nat) (meter : Bool) (xs : List WasmInsn) : Prop :=
  full (readCode p c fp meter) (encodeCode (guardMode meter c) fp xs) = some xs

variable {p : Policy} {c : Contract} {fp : Nat} {meter : Bool} {xs ys : List WasmInsn}

theorem wasm_decode_unique (hx : CanonicalCode p c fp meter xs) (hy : CanonicalCode p c fp meter ys)
    (eq : encodeCode (guardMode meter c) fp xs = encodeCode (guardMode meter c) fp ys) :
    xs = ys := by
  unfold CanonicalCode at hx hy
  rw [eq, hy] at hx
  exact (Option.some.inj hx).symm

/-- The machine fetches from the entire continuation. This includes branch
    targets and the guard-return decision, and covers trapping steps. -/
theorem wasm_encode_eq_imp_step_eq (hx : CanonicalCode p c fp meter xs)
    (hy : CanonicalCode p c fp meter ys)
    (eq : encodeCode (guardMode meter c) fp xs = encodeCode (guardMode meter c) fp ys) :
    ∀ m (s : WasmMachine), step m { s with todo := xs } = step m { s with todo := ys } := by
  rw [wasm_decode_unique hx hy eq]
  exact fun _ _ => rfl

theorem wasm_opcode_eq_imp_execute_eq {i j : WasmInsn}
    (hi : CanonicalCode p c fp meter [i]) (hj : CanonicalCode p c fp meter [j])
    (eq : encodeOp (guardMode meter c) fp i = encodeOp (guardMode meter c) fp j) :
    ∀ m s, execute m s i = execute m s j := by
  have h := wasm_decode_unique hi hj (by simp only [encodeCode, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, eq])
  cases h
  exact fun _ _ => rfl

/- Check the decoder's actual fixed table in the kernel. In particular,
   multi-byte SIMD and saturation encodings cannot hide a shorter opcode. -/
set_option maxRecDepth 4096 in
private theorem fixed_prefix :
    ∀ i ∈ fixedInsns, ∀ j ∈ fixedInsns, (encodeInsn 0 i).isPrefixOf (encodeInsn 0 j) → i = j := by
  have checked : (fixedTable.all fun a => fixedTable.all fun b =>
      decide (a.1.isPrefixOf b.1 → a.2 = b.2)) = true := by decide +kernel
  simpa only [fixedTable, List.all_map, Function.comp_apply, List.all_eq_true, decide_eq_true_eq] using checked

theorem wasm_fixed_decode_unique {i j : WasmInsn} {a b : Bytes}
    (hi : i ∈ fixedInsns) (hj : j ∈ fixedInsns)
    (eq : encodeInsn 0 i ++ a = encodeInsn 0 j ++ b) : i = j ∧ a = b := by
  have h := List.prefix_append (encodeInsn 0 i) a
  rw [eq] at h
  have ij : i = j := by
    rcases List.prefix_or_prefix_of_prefix h (List.prefix_append _ _) with h | h
    · exact fixed_prefix i hi j hj (List.isPrefixOf_iff_prefix.mpr h)
    · exact (fixed_prefix j hj i hi (List.isPrefixOf_iff_prefix.mpr h)).symm
  subst j
  exact ⟨rfl, List.append_cancel_left eq⟩

private theorem fixed_nonempty : ∀ i ∈ fixedInsns, encodeInsn 0 i ≠ [] := by
  decide +kernel

/-- For streams drawn entirely from the fixed table, no inverse check
    or assumption about a policy, grant or immediate is needed. -/
theorem wasm_fixed_stream_unique (hx : ∀ i ∈ xs, i ∈ fixedInsns)
    (hy : ∀ i ∈ ys, i ∈ fixedInsns)
    (eq : encodeCode none 0 xs = encodeCode none 0 ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons j ys =>
      exact absurd (List.append_eq_nil_iff.mp eq.symm).1 (fixed_nonempty j (hy j (by simp)))
  | cons i xs ih =>
    have hi := hx i (by simp)
    cases ys with
    | nil => exact absurd (List.append_eq_nil_iff.mp eq).1 (fixed_nonempty i hi)
    | cons j ys =>
      have ⟨ij, tail⟩ := wasm_fixed_decode_unique (a := encodeCode none 0 xs)
        (b := encodeCode none 0 ys) hi (hy j (by simp)) eq
      subst j
      exact congrArg (List.cons i) (ih (fun k h => hx k (List.mem_cons_of_mem _ h))
        (fun k h => hy k (List.mem_cons_of_mem _ h)) tail)

end MallowCert.Wasm
