import MallowCert.WasmCertify

namespace MallowCert.Wasm

abbrev Bytes := List UInt8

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

private def val : WasmValType → UInt8
  | .i32 => 0x7f
  | .i64 => 0x7e
  | .f32 => 0x7d
  | .f64 => 0x7c
  | .v128 => 0x7b

private def iop (w : Word) (b : UInt8) : UInt8 := if w == .w32 then b else b+0x12

private def binCode : Bin → UInt8
  | .add => 0x6a | .sub => 0x6b | .mul => 0x6c
  | .and => 0x71 | .or => 0x72 | .xor => 0x73
  | .shl => 0x74 | .shrS => 0x75 | .shrU => 0x76 | .rotl => 0x77

private def cmpCode : Cmp → UInt8
  | .eq => 0x46 | .ne => 0x47 | .ltS => 0x48 | .ltU => 0x49
  | .gtS => 0x4a | .gtU => 0x4b | .leS => 0x4c | .leU => 0x4d
  | .geS => 0x4e | .geU => 0x4f

private def unaryCode : Unary → Bytes
  | .eqz .w32 => [0x45] | .eqz .w64 => [0x50]
  | .wrap => [0xa7]
  | .extend s => [if s then 0xac else 0xad]
  | .fp w op =>
    let code : UInt8 := match op with
      | .neg => 0x8c | .sqrt => 0x91 | .ceil => 0x8d | .floor => 0x8e | .trunc => 0x8f
    [if w == .w32 then code else code+14]
  | .convert d w sign =>
    [(if d == .w32 then 0xb2 else 0xb7) + (if w == .w32 then 0 else 2) + (if sign then 0 else 1)]
  | .sat d w sign =>
    [0xfc, (if d == .w32 then 0 else 4) + (if w == .w32 then 0 else 2) + (if sign then 0 else 1)]
  | .count w op => [iop w (match op with | .clz => 0x67 | .ctz => 0x68 | .popcnt => 0x69)]
  | .promote => [0xbb]
  | .demote => [0xb6]
  | .reinterpret w toFloat => [(if toFloat then 0xbe else 0xbc) + (if w == .w32 then 0 else 1)]

private def fop : FBin → UInt8
  | .add => 0x92 | .sub => 0x93 | .mul => 0x94 | .div => 0x95
  | .min => 0x96 | .max => 0x97 | .eq => 0x5b | .ne => 0x5c
  | .lt => 0x5d | .gt => 0x5e | .le => 0x5f | .ge => 0x60

private def vop : VecBin → Nat
  | .and => 78 | .or => 80 | .xor => 81 | .add32 => 174 | .sub32 => 177
  | .mul32 => 181 | .addF => 228 | .subF => 229 | .mulF => 230 | .divF => 231

private def memCode : MemOp → Bytes
  | .load8S => [0x2c] | .load8U => [0x2d] | .load16S => [0x2e] | .load16U => [0x2f]
  | .load32 => [0x28] | .load64 => [0x29] | .loadF => [0x2a] | .loadV => [0xfd,0]
  | .store8 => [0x3a] | .store16 => [0x3b] | .store32 => [0x36] | .store64 => [0x37]
  | .loadD => [0x2b] | .storeD => [0x39]
  | .storeF => [0x38] | .storeV => [0xfd,11]

private def divCode : DivOp → UInt8
  | .divS => 0x6d | .divU => 0x6e | .remS => 0x6f | .remU => 0x70

private def readLocal (i : Nat) : Bytes := 0x20 :: uleb i
private def writeLocal (i : Nat) : Bytes := 0x21 :: uleb i
private def iconst (w : Word) (n : Int) : Bytes := (if w == .w32 then 0x41 else 0x42) :: sleb n
private def addrConst (n : Nat) : Bytes := iconst .w32 (signed 32 n)
private def trapIf : Bytes := [4,0x40,0,11]

/-- Check the final effective address after any i32 arithmetic. Both end
    points are widened before addition. A u32 count times a u32 stride
    plus a u32 base always fits in 64 bits. -/
private def memGuard (fp : Nat) (op : MemOp) (r : Region) (width : Nat) : Bytes :=
  let (base, len) := match r with
    | .slice b n scale => (readLocal b, readLocal n ++ [0xad] ++ iconst .w64 scale ++ [0x7e])
    | .ptr b size => (readLocal b, iconst .w64 size)
    | .static b size => (addrConst b, iconst .w64 size)
    | .frame size => (readLocal fp, iconst .w64 size)
  let tmp := scratch fp op.ty
  [1] ++ (if op.write then writeLocal tmp else []) ++ [0x22] ++ uleb (fp+1) ++
    base ++ [0x49] ++ readLocal (fp+1) ++ [0xad] ++ iconst .w64 width ++ [0x7c] ++
    base ++ [0xad] ++ len ++ [0x7c,0x56,0x72] ++ trapIf ++ readLocal (fp+1) ++
    (if op.write then readLocal tmp else [])

private def divGuard (fp : Nat) (w : Word) (op : DivOp) : Bytes :=
  let a := lhsScratch fp w
  let b := scratch fp w.ty
  let eq : UInt8 := if w == .w32 then 0x46 else 0x51
  [1] ++ writeLocal b ++ writeLocal a ++ readLocal b ++ [eq-1] ++ trapIf ++
    (if op == .divS then
      readLocal a ++ iconst w (-(2^(w.bits-1))) ++ [eq] ++ readLocal b ++
      iconst w (-1) ++ [eq,0x71] ++ trapIf else []) ++ readLocal a ++ readLocal b

private def fconst (x : UInt32) : Bytes :=
  0x43 :: (List.range 4).map fun i => (x.toNat >>> (8*i)).toUInt8

private def viewGuard (fp len : Nat) : Bytes :=
  let a := fp+3
  let b := fp+5
  let c := fp+7
  let d := fp+8
  let gt := fun i j => readLocal i ++ readLocal j ++ [0x56]
  let bad := fun i j => gt i j ++ readLocal j ++ readLocal len ++ [0xad,0x56,0x72]
  [1,1,1] ++ writeLocal d ++ writeLocal c ++ writeLocal b ++ writeLocal a ++
    bad a b ++ bad c d ++ [0x72] ++ gt b c ++ gt d a ++ [0x71,0x72] ++ trapIf

def encodeInsn (fp : Nat) : WasmInsn → Bytes
  | .unreachable => [0] | .block => [2,0x40] | .loop => [3,0x40] | .ifThen => [4,0x40]
  | .otherwise => [5] | .end => [11] | .br d => 12 :: uleb d | .brIf d => 13 :: uleb d
  | .ret => [15] | .call i => 16 :: uleb i | .drop => [26] | .select => [27]
  | .get i => readLocal i | .set i => writeLocal i | .tee i => 0x22 :: uleb i
  | .globalGet => [0x23,0] | .globalSet => [0x24,0]
  | .iconst w x => iconst w x
  | .fconst x => fconst x
  | .dconst x => 0x44 :: (List.range 8).map fun i => (x.toNat >>> (8*i)).toUInt8
  | .bin w op => [iop w (binCode op)]
  | .cmp w op => [cmpCode op + (if w == .w32 then 0 else 11)]
  | .unary op => unaryCode op
  | .float .w32 op => [fop op]
  | .float .w64 op => [fop op + (if fop op < 0x80 then 6 else 14)]
  | .vector op => 0xfd :: uleb (vop op)
  | .quot w op g => (if g then divGuard fp w op else []) ++ [iop w (divCode op)]
  | .divConst w op k => [1] ++ iconst w k ++ [iop w (divCode op)]
  | .views len => viewGuard fp len
  | .mem op off bound =>
    (match bound with
      | none => []
      | some (r, width) => memGuard fp op r width) ++ memCode op ++ uleb op.align ++ uleb off
  | .enter n floor =>
    [1,0x23,0] ++ addrConst n ++ [0x49,0x23,0] ++ addrConst n ++ [0x6b,0x22] ++
    uleb fp ++ addrConst floor ++ [0x49,0x72] ++ trapIf ++ readLocal fp ++ [0x24,0]
  | .zeroFrame n => [1,1] ++ readLocal fp ++ addrConst 0 ++ addrConst n ++ [0xfc,11,0]
  | .leave n => [1] ++ readLocal fp ++ addrConst n ++ [0x6a,0x24,0]

private def sized (bs : Bytes) := uleb bs.length ++ bs
private def vec {α} (xs : List α) (enc : α → Bytes) := uleb xs.length ++ xs.flatMap enc
private def encodeSection (id : UInt8) (bs : Bytes) := id :: sized bs
private def magic : Bytes := [0,97,115,109,1,0,0,0]
private def initExpr (n : Nat) := addrConst n ++ [11]
private def memoryExport := sized "memory".toUTF8.toList ++ [2,0]

def encodeBodies (fs : List Func) : Bytes :=
  vec fs fun f =>
    sized (vec f.locals (fun t => [1,val t]) ++ f.code.flatMap (encodeInsn f.fp))

def encode (m : WasmModule) : ByteArray :=
  let fs := m.funcs
  let ts := vec fs fun f =>
    [0x60] ++ vec f.sig.args (fun t => [val t]) ++ vec f.sig.result.toList (fun t => [val t])
  let ex := uleb (m.exports.length+1) ++ memoryExport ++ m.exports.flatMap fun (name, i) =>
    sized name.toUTF8.toList ++ [0] ++ uleb i
  let code := encodeBodies fs
  let ds := vec m.segments fun d => [0] ++ initExpr d.addr ++ sized d.bytes
  let bs := magic ++ encodeSection 1 ts ++ encodeSection 3 (vec (List.range fs.length) uleb) ++
    encodeSection 5 ([1,0] ++ uleb m.pages) ++ encodeSection 6 ([1,0x7f,1] ++ initExpr (m.pages*65536)) ++
    encodeSection 7 ex ++ encodeSection 10 code ++ (if m.segments.isEmpty then [] else encodeSection 11 ds)
  ⟨bs.toArray⟩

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

def readChunk : Reader Bytes := do
  let n ← readU
  let xs ← get
  let data := xs.take n
  guard (data.length == n)
  set (xs.drop n)
  return data

def full {α} (r : Reader α) (bs : Bytes) : Option α := do
  let (x, []) ← r.run bs | none
  return x

def sub {α} (r : Reader α) : Reader α := do
  let some x := full r (← readChunk) | failure
  return x

private def sec {α} (id : UInt8) (r : Reader α) : Reader α := do
  expect [id]
  sub r

private def many {α} (n : Nat) (r : Reader α) : Reader (List α) := do
  let mut xs := []
  for _i in [:n] do xs := (← r) :: xs
  return xs.reverse

def readVec {α} (r : Reader α) : Reader (List α) := do many (← readU) r

private def readVal : Reader WasmValType := do
  let b ← byte
  let some t := [WasmValType.i32, .i64, .f32, .f64, .v128].find? (fun t => val t == b) | failure
  return t

def readSig : Reader Signature := do
  expect [0x60]
  let args ← readVec readVal
  let results ← readVec readVal
  guard (results.length ≤ 1)
  return ⟨args, results.head?⟩

private def readInit : Reader Nat := do
  expect [0x41]
  let x ← readS .w32
  expect [11]
  return (word .w32 x).bits

private def words := [Word.w32, .w64]
private def divs := [DivOp.divS, .divU, .remS, .remU]
private def memOps := [MemOp.load8S, .load8U, .load16S, .load16U, .load32, .load64, .loadF,
  .loadD, .storeD, .loadV, .store8, .store16, .store32, .store64, .storeF, .storeV]

private def fixed : List WasmInsn :=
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

private def fixedTable := fixed.map fun i => (encodeInsn 0 i, i)

private def macros (p : Policy) (c : Contract) (fp : Nat) : List (Bytes × WasmInsn) :=
  let xs : List WasmInsn := [.enter c.frame p.floor, .leave c.frame] ++
    (words.flatMap fun w => divs.map fun d => WasmInsn.quot w d true) ++
    c.grants.flatMap fun g =>
      (match g.region with | .slice _ n _ => [.views n] | _ => []) ++
      memOps.map fun op => WasmInsn.mem op 0 (some (g.region, op.bytes))
  xs.map fun i => (encodeInsn fp i, i)

private def lookupInsn (table : List (Bytes × WasmInsn)) : Reader WasmInsn := do
  let xs ← get
  let some (bs,i) := table.find? (fun x => x.1.isPrefixOf xs) | failure
  set (xs.drop bs.length)
  return i

private def readInsn (fp : Nat) (ms : List (Bytes × WasmInsn)) : Reader WasmInsn := do
  let xs ← get
  let b ← byte
  if b == 12 then return .br (← readU)
  if b == 13 then return .brIf (← readU)
  if b == 16 then return .call (← readU)
  if b == 32 then return .get (← readU)
  if b == 33 then return .set (← readU)
  if b == 34 then return .tee (← readU)
  if b == 65 then return .iconst .w32 (← readS .w32)
  if b == 66 then return .iconst .w64 (← readS .w64)
  if b == 67 then
    let bs ← many 4 byte
    return .fconst (bs.foldr (fun x n => x.toUInt32 + (n <<< 8)) 0)
  if b == 68 then
    let bs ← many 8 byte
    return .dconst (bs.foldr (fun x n => x.toUInt64 + (n <<< 8)) 0)
  if b == 1 then
    -- Decode the actual fill count independently. A short fill is a
    -- well-formed instruction that must fail definite initialization.
    if xs[1]? == some 1 && xs[2]? == some 0x20 then
      expect ([1] ++ readLocal fp ++ addrConst 0 ++ [0x41])
      let n := (word .w32 (← readS .w32)).bits
      expect [0xfc,11,0]
      return .zeroFrame n
    let next := xs[1]?
    if next == some 65 || next == some 66 then
      let w := if (← byte) == 65 then Word.w32 else .w64
      let k ← readS w
      let op ← byte
      let some d := divs.find? (fun d => iop w (divCode d) == op) | failure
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

def readBody (p : Policy) (c : Contract) (sig : Signature) : Reader Func := do
  let locals ← readVec (do expect [1]; readVal)
  let f : Func := ⟨sig, locals, []⟩
  let ms := macros p c f.fp
  let mut code := []
  for _i in [:(← get).length] do
    if (← get).isEmpty then break
    code := (← readInsn f.fp ms) :: code
  return { f with code := code.reverse }

private def readExports : Reader (List (String × Nat)) := do
  let count ← readU
  guard (count > 0)
  expect memoryExport
  many (count-1) do
    let some name := String.fromUTF8? ⟨(← readChunk).toArray⟩ | failure
    expect [0]
    return (name, ← readU)

private def readModule (p : Policy) : Reader WasmModule := do
  expect magic
  let ts ← sec 1 (readVec readSig)
  guard (ts.length == p.funcs.length)
  guard ((← sec 3 (readVec readU)) == List.range ts.length)
  let pages ← sec 5 (do expect [1,0]; readU)
  guard ((← sec 6 (do expect [1,0x7f,1]; readInit)) == pages*65536)
  let exports ← sec 7 readExports
  let funcs ← sec 10 do
    guard ((← readU) == ts.length)
    (p.funcs.zip ts).mapM fun (c,sig) => sub (readBody p c sig)
  let segments ← if (← get).isEmpty then pure [] else sec 11 do
    let ds ← readVec (do expect [0]; return Segment.mk (← readInit) (← readChunk))
    guard (!ds.isEmpty)
    return ds
  return { pages, funcs, exports, segments }

def parse (p : Policy) (bytes : ByteArray) : Option WasmModule :=
  full (readModule p) bytes.toList

/-- Neither a syntactically valid replacement nor an alternative encoding
    of the same instructions is accepted. The caller supplies both the
    source policy and the independently pinned module. -/
def checkWasmObject (p : Policy) (m : WasmModule) : ByteArray → Bool :=
  let canonical := encode m
  fun bytes => decide (bytes = canonical) && decide (parse p bytes = some m) && certify p m

theorem checkWasmObject_sound {p m bytes} (h : checkWasmObject p m bytes = true) :
    bytes = encode m ∧ parse p bytes = some m ∧ SafeWasmModule p m := by
  simp only [checkWasmObject, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, certify_sound h.2⟩

/-! ## Byte-level consequences of the execution invariant -/

section
variable {p : Policy} {m : WasmModule} {s z : WasmMachine} {i : WasmInsn}
  {limits : List (Span × Bool)} {root : Nat} {result : List WasmValType}

private theorem bind_ok {α β : Type} {v : Exec α} {k : α → Exec β} {z : β} :
    (v >>= k) = .ok z ↔ ∃ a, v = .ok a ∧ k a = .ok z := by
  cases v <;> simp [bind,Except.bind]

private theorem pure_ok {α : Type} {a b : α} : (pure a : Exec α) = .ok b ↔ a = b :=
  by simp [pure,Except.pure]

def writes : WasmInsn → Bool
  | .mem op _ _ => op.write
  | .zeroFrame _ => true
  | _ => false

set_option maxHeartbeats 1500000 in
theorem execute_read (ok : execute m s i = .ok z) (ro : writes i = false) :
    z.mem.read = s.mem.read := by
  cases i <;> simp only [writes] at ro <;> try contradiction
  all_goals
    simp only [execute,branch,finish,bind_ok,pure_ok] at ok
    repeat' first
      | rfl
      | simp only [bind_ok,pure_ok,access,ro] at ok
      | obtain ⟨_,_,ok⟩ := ok
      | subst z; rfl
      | contradiction
      | split at ok

theorem execute_changes {j : Nat} (ok : execute m s i = .ok z)
    (safe : AccessWithin p limits root s i) (changed : z.mem.read j ≠ s.mem.read j) :
    ∃ addr n, InBounds p limits root addr n true ∧ addr ≤ j ∧ j < addr+n := by
  have wr : writes i = true := by
    cases h : writes i
    · exact False.elim (changed (congrFun (execute_read ok h) j))
    · rfl
  have store {m : Memory} {addr n data : Nat}
      (diff : (m.store addr n data).read j ≠ m.read j) : addr ≤ j ∧ j < addr+n := by
    by_cases h : addr ≤ j ∧ j < addr+n
    · exact h
    · simp [Memory.store,h] at diff
  cases i <;> simp only [writes] at wr <;> try contradiction
  case zeroFrame n =>
    simp only [execute] at ok
    split at ok
    · contradiction
    · cases ok
      exact ⟨_,_,safe,store changed⟩
  case mem op off cap =>
    simp only [execute,bind_ok,wr,ite_true] at ok
    obtain ⟨addr,h,data,_,ok⟩ := ok
    cases e : s.stack[1]? <;> simp [fetch,e] at h
    subst addr
    simp only [AccessWithin,wr,ite_true,e,Option.map_some,Option.getD_some] at safe
    refine ⟨_,_,safe,?_⟩
    simp only [access,wr,ite_true] at ok
    repeat' first | contradiction | (cases ok; exact store changed) | split at ok

/-- Even when fuel expires inside a callee, every changed byte belongs to
    a writable export grant or the private stack arena. -/
theorem WasmSafeExec.changed_byte {n j : Nat}
    (safe : WasmSafeExec p m limits root result n s) (exec : steps m s n = .ok z)
    (diff : z.mem.read j ≠ s.mem.read j) :
    ∃ addr size, InBounds p limits root addr size true ∧ addr ≤ j ∧ j < addr+size := by
  induction safe with
  | fuel =>
    cases exec
    contradiction
  | @done s n done _ _ _ =>
    have stable : ∀ k, steps m s k = .ok s := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have h : step m s = .ok s := by simp [step,done,pure,Except.pure]
        simp [steps,h,bind,Except.bind,ih]
    rw [stable] at exec
    cases exec
    contradiction
  | trap _ trap => simp [steps,trap,bind,Except.bind] at exec
  | @more s t n live next effects _ ih =>
    simp only [steps,next,bind,Except.bind] at exec
    by_cases h : t.mem.read j = s.mem.read j
    · exact ih exec (by rwa [h])
    · obtain ⟨i,head,inside,_⟩ := effects
      have ok : execute m {s with todo := s.todo.tail} i = .ok t := by
        simpa [step,live,head,fetch,bind,Except.bind] using next
      apply execute_changes ok _ h
      cases i <;> exact inside

/-- Read-only slices, pointers and static grants retain every byte across
    the whole trace. This includes prefixes ending inside a nested call. -/
theorem WasmSafeExec.readonly {n j : Nat} {c : Contract} {g : Grant}
    (safe : WasmSafeExec p m (c.grants.filterMap (authority s)) root result n s)
    (wf : MemWF p c.external s) (exec : steps m s n = .ok z)
    (grant : g ∈ c.external.grants) (ro : g.writable = false) (idx : j < (g.region.span s).len) :
    z.mem.read ((g.region.span s).base+j) = s.mem.read ((g.region.span s).base+j) := by
  apply Classical.byContradiction
  intro diff
  obtain ⟨addr,size,⟨_,allowed⟩,lo,hi⟩ := safe.changed_byte exec diff
  rcases allowed with stack | ⟨r,w,mem,write,perm⟩
  · have := wf.external_bounds grant
    omega
  · obtain ⟨a,ha,eq⟩ := List.mem_filterMap.mp mem
    simp [authority] at eq
    obtain ⟨ext,rfl,rfl⟩ := eq
    have writable := write rfl
    have sep := wf.distinct (List.mem_filter.mpr ⟨ha,ext⟩) grant
      (by rintro rfl; simp [ro] at writable) (.inl writable)
    simp only [Span.permits,Bool.and_eq_true,decide_eq_true_eq] at perm
    unfold Span.disjoint at sep
    omega

end

/-- Every policy-conforming invocation starts, and every finite execution
    prefix respects the original grants. The concrete interpreter may
    exhaust fuel, return with a balanced stack, or explicitly trap. -/
theorem wasm_export_safe {p m bytes name args mem c}
    (ok : checkWasmObject p m bytes = true) (entry : WasmPolicyEntry p name args mem c) :
    ∃ s, start m mem name args = .ok s ∧ MemWF p c.external s ∧ ∀ n,
      WasmSafeExec p m (c.grants.filterMap (authority s)) mem.sp c.sig.result.toList n s ∧
      SafeResult p mem.sp c.sig.result.toList (run m s n) := by
  have layout := (checkWasmObject_sound ok).2.2
  obtain ⟨s,started,wf,state⟩ := layout.start_safe entry
  refine ⟨s,started,wf,fun n => ?_⟩
  have safe := state.execute_safe layout n
  exact ⟨safe,safe.run_safe⟩

theorem wasm_checkObject_sound {p m bytes} (ok : checkWasmObject p m bytes = true) :
    bytes = encode m ∧ parse p bytes = some m ∧
      ∀ name args mem c, WasmPolicyEntry p name args mem c →
        ∃ s, start m mem name args = .ok s ∧ MemWF p c.external s ∧ ∀ n,
          WasmSafeExec p m (c.grants.filterMap (authority s)) mem.sp c.sig.result.toList n s ∧
          SafeResult p mem.sp c.sig.result.toList (run m s n) := by
  obtain ⟨canonical,parsed,_⟩ := checkWasmObject_sound ok
  exact ⟨canonical,parsed,fun _ _ _ _ => wasm_export_safe ok⟩

theorem reject_changed_bytes {p m bytes other}
    (ok : checkWasmObject p m bytes = true) (diff : other ≠ bytes) :
    checkWasmObject p m other = false := by
  have eq := (checkWasmObject_sound ok).1
  simp [checkWasmObject, show other ≠ encode m by rwa [← eq]]

end MallowCert.Wasm
