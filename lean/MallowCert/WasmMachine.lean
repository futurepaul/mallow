import MallowCert.Core.Requires
import MallowCert.WasmMach

namespace MallowCert.Wasm

/-- The original MWP contract remains the authority for ordinary safety.
    V2 decorates it per function, using flattened parameter indices. -/
structure WasmGrant extends Grant where
  volatile : Bool := false
  deriving Repr, DecidableEq, BEq

structure Protection where
  fuel : Option Nat := none
  shared : List Nat := []
  secret : List Nat := []
  deriving Repr, DecidableEq, BEq

structure WasmPolicy extends Policy where
  hermetic : Bool := false
  protection : List Protection := []
  predicates : List (List Core.RequiresPred) := []
  deriving Repr, DecidableEq, BEq

def WasmPolicy.mode (p : WasmPolicy) (k : Nat) := p.protection[k]?.getD {}

def WasmPolicy.shared (p : WasmPolicy) : Bool :=
  p.protection.any fun a => !a.shared.isEmpty

def Region.param : Region → Option Nat
  | .slice b .. | .ptr b .. => some b
  | _ => none

def Protection.grant (a : Protection) (g : Grant) : WasmGrant :=
  { toGrant := g, volatile := g.region.param.any (a.shared.contains ·) }

/-- A reserved i64 immediately below fp distinguishes the metered prologue
    from legacy dispatchers, whose last local before fp is an i32 PC. -/
def Func.counter (f : Func) := f.fp - 1

def Func.fuel? (f : Func) : Option Nat := do
  let .get k :: .set r :: _ := f.code | none
  guard (r == f.counter && f.sig.args.length ≤ r && r < f.fp &&
    (f.sig.args ++ f.locals)[r]? == some .i64)
  return k

def Func.frameBytes (f : Func) : Nat :=
  (f.code.findSome? fun i => match i with
    | .enter n _ => some n
    | _ => none).getD 0

def zeroCode (sig : Signature) : List WasmInsn :=
  match sig.result with
  | none => []
  | some .i64 => [.iconst .w64 0]
  | _ => [.iconst .w32 0]

def zeroReturn (sig : Signature) (frame : Nat) : List WasmInsn :=
  zeroCode sig ++ (if frame = 0 then [] else [.leave frame]) ++ [.ret]

def fuelHeader (r : Nat) (sig : Signature) (frame : Nat) : List WasmInsn :=
  [.get r,.unary (.eqz .w64),.ifThen] ++ zeroReturn sig frame ++
    [.end,.get r,.iconst .w64 1,.bin .w64 .sub,.set r]

structure Value where
  ty : WasmValType
  bits : Nat
  deriving Repr

def word (w : Word) (n : Int) : Value := ⟨w.ty, (n % (2 ^ w.bits)).toNat⟩
def truth (p : Bool) : Value := ⟨.i32, if p then 1 else 0⟩
def signed (bits x : Nat) : Int := if x < 2^(bits-1) then x else (x : Int) - 2^bits
def fpValue (x : Nat) := Float32.ofBits x.toUInt32
def fpBits (x : Float32) : Value := ⟨.f32, x.toBits.toNat⟩

def doubleValue (x : Nat) := Float.ofBits x.toUInt64
def doubleBits (x : Float) : Value := ⟨.f64, x.toBits.toNat⟩

structure Span where
  base : Nat
  len : Nat
  deriving Repr

def Span.disjoint (a b : Span) : Prop :=
  a.base + a.len ≤ b.base ∨ b.base + b.len ≤ a.base

structure Memory where
  size : Nat
  read : Nat → UInt8
  sp : Nat

def Memory.load (m : Memory) (addr n : Nat) :=
  (List.range n).foldr (fun i acc => (m.read (addr+i)).toNat + 256 * acc) 0

def Memory.store (m : Memory) (addr n x : Nat) : Memory :=
  { m with read := fun i =>
      if addr ≤ i ∧ i < addr+n then (x >>> (8*(i-addr))).toUInt8 else m.read i }

structure Label where
  restart : Option (List WasmInsn)
  after : List WasmInsn

structure Activation where
  f : Func
  locals : List Value
  stack : List Value := []
  labels : List Label := []
  -- Length of the definitely initialized prefix of this activation's frame.
  frameSize : Nat := 0
  initialized : Nat := 0
  todo : List WasmInsn

structure WasmMachine extends Activation where
  mem : Memory
  calls : List Activation := []
  done : Bool := false

def WasmMachine.localBits (s : WasmMachine) (i : Nat) : Nat :=
  (s.locals[i]?.map Value.bits).getD 0

def Region.span (s : WasmMachine) : Region → Span
  | .slice b n stride => ⟨s.localBits b, s.localBits n * stride⟩
  | .ptr b n => ⟨s.localBits b, n⟩
  | .frame n => ⟨s.localBits s.f.fp, n⟩
  | .static b n => ⟨b, n⟩

/-- Caller obligations are physical. Read-only handles may alias, but
    a writable handle may not overlap another grant or immutable data. -/
structure MemWF (p : Policy) (c : Contract) (s : WasmMachine) : Prop where
  size : s.mem.size = p.pages * 65536
  sp : p.floor ≤ s.mem.sp ∧ s.mem.sp ≤ s.mem.size
  bounds : ∀ g ∈ c.grants, let r := g.region.span s
    r.base + r.len ≤ s.mem.size
  stack : ∀ g ∈ c.grants, let r := g.region.span s
    match g.region with
    | .frame n => r.base = s.mem.sp ∧ n = c.frame
    | .ptr _ _ | .slice _ _ _ | .static _ _ => r.base + r.len ≤ p.floor
  separate : c.grants.Pairwise (fun a b =>
    a.writable = false ∧ b.writable = false ∨ (a.region.span s).disjoint (b.region.span s))
  rodata : ∀ d ∈ p.segments, ∀ i h, s.mem.read (d.addr+i) = d.bytes[i]'h
  protectedData : ∀ g ∈ c.grants, g.writable = true → ∀ d ∈ p.segments,
    (g.region.span s).disjoint ⟨d.addr, d.bytes.length⟩

inductive Trap where
  | explicit | bounds | zero | overflow | uninitialized | malformed
  deriving Repr, DecidableEq

abbrev Exec := Except Trap

def alu (w : Word) (op : Bin) (x y : Nat) : Value :=
  let k := y % w.bits
  word w <| match op with
  | .add => ↑(x+y)
  | .sub => (x : Int) - y
  | .mul => ↑(x*y)
  | .and => ↑(x &&& y)
  | .or => ↑(x ||| y)
  | .xor => ↑(x ^^^ y)
  | .shl => ↑(x <<< k)
  | .shrS => signed w.bits x / 2^k
  | .shrU => ↑(x >>> k)
  | .rotl => ↑((x <<< k) ||| ((x % 2^w.bits) >>> (w.bits-k)))

def comparison (w : Word) (op : Cmp) (x y : Nat) : Value :=
  let a := signed w.bits x
  let b := signed w.bits y
  truth <| match op with
  | .eq => x == y
  | .ne => x != y
  | .ltS => a < b
  | .gtS => a > b
  | .leS => a ≤ b
  | .geS => a ≥ b
  | .ltU => x < y
  | .gtU => x > y
  | .leU => x ≤ y
  | .geU => x ≥ y

def divFault (w : Word) (op : DivOp) (x y : Nat) : Bool :=
  y == 0 || (op == .divS && x == 2^(w.bits-1) && y == 2^w.bits-1)

def divide (w : Word) (op : DivOp) (guarded : Bool) (x y : Nat) : Exec Value := do
  if guarded && divFault w op x y then throw .explicit
  if y == 0 then throw .zero
  if divFault w op x y then throw .overflow
  let a := signed w.bits x
  let b := signed w.bits y
  return word w <| match op with
    | .divS => a.tdiv b
    | .remS => a.tmod b
    | .divU => ↑(x/y)
    | .remU => ↑(x%y)

def floatBin (op : FBin) (a b : Float32) : Value :=
  match op with
  | .add => fpBits (a+b)
  | .sub => fpBits (a-b)
  | .mul => fpBits (a*b)
  | .div => fpBits (a/b)
  | .eq => truth (a == b)
  | .ne => truth (a != b)
  | .lt => truth (a < b)
  | .le => truth (a ≤ b)
  | .gt => truth (a > b)
  | .ge => truth (a ≥ b)
  | .min | .max =>
    if a.isNaN || b.isNaN then fpBits (a+b)
    else if a == b then
      ⟨.f32, (if op == .min then a.toBits ||| b.toBits else a.toBits &&& b.toBits).toNat⟩
    else fpBits (if (a < b) == (op == .min) then a else b)

def doubleBin (op : FBin) (a b : Float) : Value :=
  match op with
  | .add => doubleBits (a+b)
  | .sub => doubleBits (a-b)
  | .mul => doubleBits (a*b)
  | .div => doubleBits (a/b)
  | .eq => truth (a == b)
  | .ne => truth (a != b)
  | .lt => truth (a < b)
  | .le => truth (a ≤ b)
  | .gt => truth (a > b)
  | .ge => truth (a ≥ b)
  | .min | .max =>
    if a.isNaN || b.isNaN then doubleBits (a+b)
    else if a == b then
      ⟨.f64, (if op == .min then a.toBits ||| b.toBits else a.toBits &&& b.toBits).toNat⟩
    else doubleBits (if (a < b) == (op == .min) then a else b)

/-- Wasm trunc_sat. Widening binary32 is exact. The Lean fixed-width
    conversions clamp infinities and out-of-range values and truncate toward zero. -/
def saturate (d : Word) (sign : Bool) (x : Float) : Value :=
  if x.isNaN then word d 0 else
  word d <| match d, sign with
    | .w32, true => x.toInt32.toInt
    | .w32, false => x.toUInt32.toNat
    | .w64, true => x.toInt64.toInt
    | .w64, false => x.toUInt64.toNat

def count (w : Word) (op : BitCount) (x : Nat) : Value :=
  let v := BitVec.ofNat w.bits x
  ⟨w.ty, (match op with | .clz => v.clz | .ctz => v.ctz | .popcnt => v.cpop).toNat⟩

def unary (op : Unary) (x : Nat) : Value :=
  let f := fpValue x
  let d := doubleValue x
  match op with
  | .eqz _ => truth (x == 0)
  | .wrap => word .w32 x
  | .extend sign => word .w64 (if sign then signed 32 x else x)
  | .count w op => count w op x
  | .fp w .neg => ⟨w.fty, x ^^^ (1 <<< (w.bits-1))⟩
  | .fp .w32 .sqrt => fpBits f.sqrt
  | .fp .w32 .ceil => fpBits f.ceil
  | .fp .w32 .floor => fpBits f.floor
  | .fp .w32 .trunc => fpBits (if f < 0 then f.ceil else f.floor)
  | .fp .w64 .sqrt => doubleBits d.sqrt
  | .fp .w64 .ceil => doubleBits d.ceil
  | .fp .w64 .floor => doubleBits d.floor
  | .fp .w64 .trunc => doubleBits (if d < 0 then d.ceil else d.floor)
  | .promote => doubleBits f.toFloat
  | .demote => fpBits d.toFloat32
  | .reinterpret w toFloat => ⟨if toFloat then w.fty else w.ty, x⟩
  | .convert .w32 w sign =>
    fpBits (if sign then (signed w.bits x).toInt64.toFloat32 else x.toUInt64.toFloat32)
  | .convert .w64 w sign =>
    doubleBits (if sign then (signed w.bits x).toInt64.toFloat else x.toUInt64.toFloat)
  | .sat w src sign => saturate w sign (if src == .w32 then f.toFloat else d)

def vector (op : VecBin) (x y : Nat) : Value :=
  let lane := fun (a b : Nat) =>
    match op with
    | .and => a &&& b
    | .or => a ||| b
    | .xor => a ^^^ b
    | .add32 => a+b
    | .sub32 => a+2^32-b
    | .mul32 => a*b
    | .addF => (floatBin .add (fpValue a) (fpValue b)).bits
    | .subF => (floatBin .sub (fpValue a) (fpValue b)).bits
    | .mulF => (floatBin .mul (fpValue a) (fpValue b)).bits
    | .divF => (floatBin .div (fpValue a) (fpValue b)).bits
  ⟨.v128, (List.range 4).foldr (fun i acc =>
    let part := fun (n : Nat) => (n >>> (32*i)) % 2^32
    lane (part x) (part y) % 2^32 + (acc <<< 32)) 0⟩

def Span.permits (r : Span) (addr n : Nat) : Bool :=
  r.base ≤ addr && addr + n ≤ r.base + r.len

/-- Bounds use full-width unsigned indices before any i32 address calculation. -/
def validViews (len lo hi lo' hi' : Nat) : Bool :=
  lo ≤ hi && hi ≤ len && lo' ≤ hi' && hi' ≤ len && (hi ≤ lo' || hi' ≤ lo)

def initializedRead (s : WasmMachine) (cap : Option (Region × Nat)) (addr n : Nat) : Bool :=
  match cap with
  | some (.frame _, _) => (Span.mk (s.localBits s.f.fp) s.initialized).permits addr n
  | _ =>
    -- Even uncertified raw loads cannot bypass the uninitialized suffix
    -- by omitting the frame annotation.
    let fp := s.localBits s.f.fp
    s.frameSize ≤ s.initialized || addr + n ≤ fp + s.initialized || fp + s.frameSize ≤ addr

def zeroFrame (s : WasmMachine) (n : Nat) : WasmMachine :=
  { s with initialized := n, mem := s.mem.store (s.localBits s.f.fp) n 0 }

def access (s : WasmMachine) (op : MemOp) (off : Nat) (cap : Option (Region × Nat))
    (addr data : Nat) : Exec WasmMachine := do
  if let some (r, slack) := cap then
    unless (r.span s).permits addr slack do throw .explicit
  if addr + off + op.bytes > s.mem.size then throw .bounds
  if op.write then return { s with mem := s.mem.store (addr+off) op.bytes data }
  unless initializedRead s cap (addr+off) op.bytes do throw .uninitialized
  let x := s.mem.load (addr+off) op.bytes
  let v := if op == .load8S || op == .load16S then word .w32 (signed (8*op.bytes) x)
           else ⟨op.ty, x⟩
  return { s with stack := v :: s.stack }

/-- The depth is relative to the innermost label being opened. Keep the
    matching end itself as the false continuation of an if without an else. -/
def scan : List WasmInsn → Nat → Option (List WasmInsn × List WasmInsn)
  | [], _ => none
  | i :: xs, depth =>
    if i = .end then
      if depth = 0 then some (.end :: xs, xs) else scan xs (depth-1)
    else if i = .otherwise ∧ depth = 0 then
      (scan xs depth).map fun (_, rest) => (xs, rest)
    else scan xs (if i = .block ∨ i = .loop ∨ i = .ifThen then depth+1 else depth)

def delimit (xs : List WasmInsn) := scan xs 0

def fetch {α} (a : Option α) : Exec α := match a with
  | some v => .ok v
  | none => .error .malformed

def branch (s : WasmMachine) (d : Nat) : Exec WasmMachine := do
  let l ← fetch s.labels[d]?
  match l.restart with
  | some body => return { s with todo := body, labels := s.labels.drop d }
  | none => return { s with todo := l.after, labels := s.labels.drop (d+1) }

def finish (s : WasmMachine) : Exec WasmMachine := do
  let values := s.stack.take s.f.sig.result.toList.length
  match s.calls with
  | [] => return { s with done := true, stack := values }
  | a :: rest => return { toActivation := { a with stack := values ++ a.stack }, mem := s.mem, calls := rest }

def callState (s : WasmMachine) (f : Func) : WasmMachine :=
  let n := f.sig.args.length
  let a := { s.toActivation with stack := s.stack.drop n }
  let locals := (s.stack.take n).reverse ++ f.locals.map (fun t => Value.mk t 0)
  { f, locals, todo := f.code, mem := s.mem, calls := a :: s.calls }

/-- Operand stack is top-first. The certified subset uses empty block
    signatures, empty stacks at branches and a single mutable global. -/
def execute (m : WasmModule) (s : WasmMachine) (i : WasmInsn) : Exec WasmMachine := do
  let push := fun v => { s with stack := v :: s.stack }
  let x := s.stack.head?
  let y := s.stack[1]?
  let bin := fun v => { s with stack := v :: s.stack.drop 2 }
  match i with
  | .unreachable => throw .explicit
  | .block | .loop | .ifThen =>
    let (alt, afterBody) ← fetch (delimit s.todo)
    let l := Label.mk (if i == .loop then some s.todo else none) afterBody
    let s := { s with labels := l :: s.labels }
    if i != .ifThen then return s
    return { s with stack := s.stack.tail, todo := if (← fetch x).bits == 0 then alt else s.todo }
  | .otherwise => branch s 0
  | .end => if s.labels.isEmpty then finish s else return { s with labels := s.labels.tail }
  | .br d => branch s d
  | .brIf d =>
    let s := { s with stack := s.stack.tail }
    if (← fetch x).bits == 0 then return s else branch s d
  | .ret => finish s
  | .call idx => return callState s (← fetch m.funcs[idx]?)
  | .drop => return { s with stack := s.stack.tail }
  | .select =>
    let v ← fetch (if (← fetch x).bits == 0 then y else s.stack[2]?)
    return { s with stack := v :: s.stack.drop 3 }
  | .get k => return push (← fetch s.locals[k]?)
  | .set k | .tee k =>
    return { s with locals := s.locals.set k (← fetch x),
                    stack := if i = .set k then s.stack.tail else s.stack }
  | .globalGet => return push (word .w32 s.mem.sp)
  | .globalSet => return { s with mem.sp := (← fetch x).bits, stack := s.stack.tail }
  | .iconst w n => return push (word w n)
  | .fconst bits => return push ⟨.f32, bits.toNat⟩
  | .dconst bits => return push ⟨.f64, bits.toNat⟩
  | .unary op => return { s with stack := (unary op (← fetch x).bits) :: s.stack.tail }
  | .bin w op => return bin (alu w op (← fetch y).bits (← fetch x).bits)
  | .cmp w op => return bin (comparison w op (← fetch y).bits (← fetch x).bits)
  | .quot w op g => return bin (← divide w op g (← fetch y).bits (← fetch x).bits)
  | .divConst w op k =>
    let v ← divide w op false (← fetch x).bits (word w k).bits
    return { s with stack := v :: s.stack.tail }
  | .float .w64 op => return bin (doubleBin op (doubleValue (← fetch y).bits) (doubleValue (← fetch x).bits))
  | .float .w32 op => return bin (floatBin op (fpValue (← fetch y).bits) (fpValue (← fetch x).bits))
  | .vector op => return bin (vector op (← fetch y).bits (← fetch x).bits)
  | .views len =>
    unless validViews (s.localBits len) (← fetch s.stack[3]?).bits
        (← fetch s.stack[2]?).bits (← fetch y).bits (← fetch x).bits do throw .explicit
    return { s with stack := s.stack.drop 4 }
  | .mem op off cap =>
    let addr ← fetch (if op.write then y else x)
    let rest := s.stack.drop (if op.write then 2 else 1)
    access { s with stack := rest } op off cap addr.bits (← fetch x).bits
  | .enter size floor =>
    if s.mem.sp < size + floor then throw .explicit
    let sp := s.mem.sp-size
    return { s with frameSize := size, initialized := 0, mem.sp := sp, locals := s.locals.set s.f.fp (word .w32 sp) }
  | .zeroFrame size =>
    if s.localBits s.f.fp + size > s.mem.size then throw .bounds
    return zeroFrame s size
  | .leave size => return { s with mem.sp := s.localBits s.f.fp + size }

def rawStep (m : WasmModule) (s : WasmMachine) : Exec WasmMachine := do
  if s.done then return s
  execute m { s with todo := s.todo.tail } (← fetch s.todo.head?)

/-- The canonical guard expansion in a metered function exits instead of
    executing unreachable. Before allocation frameSize is zero. After the
    prologue fp = sp and frameSize is the exact immediate of the release.
    The instruction which failed its guard performs no memory access. -/
def guardSP (s : WasmMachine) : Nat :=
  if s.frameSize = 0 then s.mem.sp else s.localBits s.f.fp + s.frameSize

def guardReturn (s : WasmMachine) : Exec WasmMachine :=
  finish { s with mem.sp := guardSP s,
                  stack := s.f.sig.result.toList.map (fun ty => ⟨ty,0⟩) }

/-- A literal unreachable is always a trap, even in a malformed module.
    Only the checked macro expansions have a return-on-failure form. -/
def returningGuard (s : WasmMachine) :=
  s.f.fuel?.isSome && decide (s.todo.head? ≠ some .unreachable)

def resolveGuard (s : WasmMachine) (e : Exec WasmMachine) : Exec WasmMachine :=
  match e with
  | .error .explicit => if returningGuard s then guardReturn s else .error .explicit
  | other => other

def step (m : WasmModule) (s : WasmMachine) : Exec WasmMachine :=
  resolveGuard s (rawStep m s)

def initialMemory (m : WasmModule) : Memory :=
  let size := m.pages*65536
  m.segments.foldl (fun mem seg =>
    { mem with read := fun i =>
        if i < seg.addr then mem.read i else seg.bytes[i-seg.addr]?.getD (mem.read i) })
    ⟨size, fun _i => 0, size⟩

def start (m : WasmModule) (mem : Memory) (name : String) (args : List Value) : Exec WasmMachine := do
  let idx ← fetch (m.exports.lookup name)
  let f ← fetch m.funcs[idx]?
  unless args.map Value.ty == f.sig.args do throw .malformed
  return { f, locals := args ++ f.locals.map (fun t => ⟨t,0⟩), todo := f.code, mem }

/-- A finite run may finish, trap, or exhaust its fuel. -/
def run (m : WasmModule) (s : WasmMachine) : Nat → Exec (Option WasmMachine)
  | 0 => .ok (if s.done then some s else none)
  | fuel+1 => do
    if s.done then return some s
    run m (← step m s) fuel

/-! ### Bit counts -/

private theorem ofNat_testBit {w : Word} {x i : Nat} (h : x < 2^w.bits) :
    (BitVec.ofNat w.bits x).getLsbD i = x.testBit i := by
  rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem ofNat_ne_zero {w : Word} {x : Nat} (h : x < 2^w.bits) (nz : x ≠ 0) :
    BitVec.ofNat w.bits x ≠ 0#w.bits := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  simp at this
  exact nz this

private theorem width_cast (w : Word) : ((w.bits : Nat) : BitVec w.bits).toNat = w.bits := by
  cases w <;> rfl

theorem count_zero (w : Word) :
    (count w .clz 0).bits = w.bits ∧ (count w .ctz 0).bits = w.bits ∧
    (count w .popcnt 0).bits = 0 := by
  cases w <;> decide

/-- `clz` brackets a nonzero operand between adjacent powers of two. -/
theorem clz_exact {w : Word} {x : Nat} (h : x < 2^w.bits) (nz : x ≠ 0) :
    let n := (count w .clz x).bits
    n < w.bits ∧ 2^(w.bits-1-n) ≤ x ∧ x < 2^(w.bits-n) := by
  have ne := ofNat_ne_zero h nz
  have pos : 0 < w.bits := by cases w <;> decide
  have lo := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero pos ne
  have hi := BitVec.toNat_lt_two_pow_sub_clz (x := BitVec.ofNat w.bits x)
  have lt := BitVec.lt_def.mp (BitVec.clz_lt_iff_ne_zero.mpr ne)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, width_cast] at lo hi lt
  exact ⟨lt, lo, hi⟩

/-- `ctz` is the index of the lowest set bit. -/
theorem ctz_exact {w : Word} {x : Nat} (h : x < 2^w.bits) (nz : x ≠ 0) :
    let n := (count w .ctz x).bits
    x.testBit n = true ∧ ∀ i < n, x.testBit i = false := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [← ofNat_testBit h]
    exact BitVec.getLsbD_true_ctz_of_ne_zero (ofNat_ne_zero h nz)
  · rw [← ofNat_testBit h]
    exact BitVec.getLsbD_false_of_lt_ctz hi

private theorem cpopNatRec_countP {n : Nat} (x : BitVec n) (k : Nat) :
    x.cpopNatRec k 0 = (List.range k).countP x.getLsbD := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, ih, List.range_succ, List.countP_append]
    cases h : x.getLsbD k <;> simp [h]

theorem popcnt_exact {w : Word} {x : Nat} (h : x < 2^w.bits) :
    (count w .popcnt x).bits = (List.range w.bits).countP x.testBit := by
  simp only [count, BitVec.toNat_cpop, cpopNatRec_countP]
  congr 1
  funext i
  exact ofNat_testBit h

theorem count_le (w : Word) (op : BitCount) (x : Nat) : (count w op x).bits ≤ w.bits := by
  cases op with
  | clz =>
    have := BitVec.le_def.mp (BitVec.clz_le (x := BitVec.ofNat w.bits x))
    rwa [width_cast] at this
  | ctz =>
    have := BitVec.le_def.mp (BitVec.clz_le (x := (BitVec.ofNat w.bits x).reverse))
    rwa [← BitVec.ctz_eq_reverse_clz, width_cast] at this
  | popcnt => exact BitVec.toNat_cpop_le _

private theorem nat_emod (n b : Nat) : ((n : Int) % ((2 : Int) ^ b)).toNat = n % 2^b := by
  have : ((2 : Int) ^ b) = ((2^b : Nat) : Int) := by simp
  rw [this, ← Int.natCast_emod, Int.toNat_natCast]

theorem rotl_exact (w : Word) (x y : Nat) :
    alu w .rotl x y = ⟨w.ty, ((BitVec.ofNat w.bits x).rotateLeft y).toNat⟩ := by
  have pos : 0 < w.bits := by cases w <;> decide
  simp only [alu, word, nat_emod, Value.mk.injEq, true_and]
  apply Nat.eq_of_testBit_eq
  intro i
  have k : y % w.bits < w.bits := Nat.mod_lt _ pos
  rw [← BitVec.getLsbD, BitVec.getLsbD_rotateLeft]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, BitVec.getLsbD_ofNat]
  by_cases hi : i < w.bits <;> by_cases lo : i < y % w.bits
  · have a : ¬ i ≥ y % w.bits := by omega
    have b : w.bits - y % w.bits + i < w.bits := by omega
    simp [hi, lo, a, b]
  · have a : i ≥ y % w.bits := by omega
    have b : ¬ w.bits - y % w.bits + i < w.bits := by omega
    have c : i - y % w.bits < w.bits := by omega
    simp [hi, lo, a, b, c]
  all_goals simp [hi, lo]; try omega

theorem alu_lt (w : Word) (op : Bin) (x y : Nat) : (alu w op x y).bits < 2^w.bits := by
  have pos : (0 : Int) < 2^w.bits := Int.pow_pos (by decide)
  have := Int.emod_lt_of_pos (b := 2^w.bits) (a := (match op with
    | .add => ↑(x+y)
    | .sub => (x : Int) - y
    | .mul => ↑(x*y)
    | .and => ↑(x &&& y)
    | .or => ↑(x ||| y)
    | .xor => ↑(x ^^^ y)
    | .shl => ↑(x <<< (y % w.bits))
    | .shrS => signed w.bits x / 2^(y % w.bits)
    | .shrU => ↑(x >>> (y % w.bits))
    | .rotl => ↑((x <<< (y % w.bits)) ||| ((x % 2^w.bits) >>> (w.bits-(y % w.bits)))))) pos
  simp only [alu, word]
  have cast : ((2^w.bits : Nat) : Int) = 2^w.bits := by simp
  omega

/-! ### Byte order -/

/-- Byte 0 of the operand becomes the most significant of `n` bytes. -/
def reverseBytes (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^8 * reverseBytes x n + (x >>> (8*n)) % 2^8

def Memory.loadBig (m : Memory) (addr : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^8 * m.loadBig addr n + (m.read (addr+n)).toNat

private theorem load_cons (m : Memory) (addr n : Nat) :
    m.load addr (n+1) = (m.read addr).toNat + 256 * m.load (addr+1) n := by
  simp only [Memory.load, List.range_succ_eq_map, List.foldr_cons, List.foldr_map, Nat.add_zero]
  congr 3
  funext i acc
  rw [show addr + (i+1) = addr + 1 + i by omega]

/-- A little-endian load exposes exactly the addressed bytes. No alignment
    is assumed: the address may be any byte offset. -/
theorem Memory.load_byte (m : Memory) (addr : Nat) {n i : Nat} (h : i < n) :
    (m.load addr n >>> (8*i)) % 2^8 = (m.read (addr+i)).toNat := by
  induction n generalizing addr i with
  | zero => omega
  | succ n ih =>
    have byte := (m.read addr).toNat_lt
    rw [load_cons]
    cases i with
    | zero => simp
    | succ i =>
      have := ih (addr+1) (i := i) (by omega)
      rw [show addr + (i+1) = addr + 1 + i by omega, ← this, show 8*(i+1) = 8 + 8*i by omega,
        Nat.shiftRight_add]
      congr 2
      rw [Nat.shiftRight_eq_div_pow]
      omega

/-- Reversing a little-endian load yields the big-endian value in memory. -/
theorem Memory.reverse_load (m : Memory) (addr n : Nat) :
    reverseBytes (m.load addr n) n = m.loadBig addr n := by
  have go : ∀ k ≤ n, reverseBytes (m.load addr n) k = m.loadBig addr k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => simp only [reverseBytes, loadBig, ih (by omega), m.load_byte addr (n := n) (i := k) (by omega)]
  exact go n (Nat.le_refl n)

/-- `(x & mask) << shift | (x >> shift) & mask`, reading `x` from a local. -/
def swapLanes (w : Word) (k mask shift : Nat) : List WasmInsn :=
  [.get k, .iconst w mask, .bin w .and, .iconst w shift, .bin w .shl,
   .get k, .iconst w shift, .bin w .shrU, .iconst w mask, .bin w .and, .bin w .or]

/-- Wasm has no byte swap. These are the sequences the compiler emits. -/
def swap16 (src : Nat) := swapLanes .w32 src 0xff 8
def swap32 (src : Nat) := swapLanes .w32 src 0xff00ff 8 ++ [.iconst .w32 16, .bin .w32 .rotl]
def swap64 (src tmp : Nat) :=
  swapLanes .w64 src 0xff00ff00ff00ff 8 ++ [.set tmp] ++
  swapLanes .w64 tmp 0xffff0000ffff 16 ++ [.iconst .w64 32, .bin .w64 .rotl]

def steps (m : WasmModule) (s : WasmMachine) : Nat → Exec WasmMachine
  | 0 => .ok s
  | n+1 => do steps m (← step m s) n

theorem steps_add (m : WasmModule) (s : WasmMachine) (a b : Nat) :
    steps m s (a+b) = (steps m s a >>= fun t => steps m t b) := by
  induction a generalizing s with
  | zero => simp [steps, bind, Except.bind]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, steps, steps]
    cases step m s with
    | error e => rfl
    | ok t => exact ih t

def lanes (w : Word) (x mask shift : Nat) : Nat :=
  (alu w .or (alu w .shl (alu w .and x (word w mask).bits).bits (word w shift).bits).bits
    (alu w .and (alu w .shrU x (word w shift).bits).bits (word w mask).bits).bits).bits

private theorem swapLanes_steps {m : WasmModule} {s : WasmMachine} {w k mask shift rest v}
    (live : s.done = false) (code : s.todo = swapLanes w k mask shift ++ rest)
    (src : s.locals[k]? = some v) :
    steps m s 11 = .ok { s with todo := rest, stack := ⟨w.ty, lanes w v.bits mask shift⟩ :: s.stack } := by
  simp [steps, step, resolveGuard, rawStep, execute, fetch, code, swapLanes, live, src, bind, Except.bind, pure, Except.pure, lanes, alu, word]


private theorem small {b i x : Nat} (h : x < 2^b) (hi : b ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))

private theorem reverse_lt (x n : Nat) : reverseBytes x n < 2^(8*n) := by
  induction n with
  | zero => simp [reverseBytes]
  | succ n ih =>
    have := Nat.mod_lt (x >>> (8*n)) (show 0 < 2^8 by decide)
    rw [reverseBytes, show 8*(n+1) = 8*n+8 by omega, Nat.pow_add]
    omega

private theorem reverse_testBit (x : Nat) {n i : Nat} (hi : i < 8*n) :
    (reverseBytes x n).testBit i = x.testBit (8*(n-1-i/8) + i%8) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [reverseBytes, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide))]
    split
    · next h =>
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      simp [h, show i/8 = 0 by omega, Nat.mod_eq_of_lt h]
    · rw [ih (by omega), show n-1-(i-8)/8 = n+1-1-i/8 by omega, show (i-8)%8 = i%8 by omega]

private theorem mask16 : ∀ i < 32, Nat.testBit 0xff i = decide (i < 8) := by decide
private theorem mask32 : ∀ i < 32, Nat.testBit 0xff00ff i = decide (i % 16 < 8) := by decide
private theorem mask64 : ∀ i < 64, Nat.testBit 0xff00ff00ff00ff i = decide (i % 16 < 8) := by decide
private theorem mask64' : ∀ i < 64, Nat.testBit 0xffff0000ffff i = decide (i % 32 < 16) := by decide

private theorem word_nat (w : Word) (n : Nat) : (word w n).bits = n % 2^w.bits := nat_emod _ _

private theorem lanes_testBit (w : Word) (x mask : Nat) {shift i : Nat} (hs : shift < w.bits)
    (hm : mask < 2^w.bits) (hi : i < w.bits) :
    (lanes w x mask shift).testBit i =
      (decide (shift ≤ i) && (x.testBit (i-shift) && mask.testBit (i-shift)) ||
        x.testBit (shift+i) && mask.testBit i) := by
  have lt : shift < 2^w.bits := Nat.lt_trans hs Nat.lt_two_pow_self
  have inner : i - shift < w.bits := by omega
  simp only [lanes, word_nat, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt hm]
  simp only [alu, word_nat, Nat.mod_eq_of_lt hs, Nat.testBit_mod_two_pow, Nat.testBit_or,
    Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hi, inner]
  simp

private theorem round32 (x : Nat) {i : Nat} (hi : i < Word.bits .w32) :
    (lanes .w32 x 0xff00ff 8).testBit i = x.testBit (if i % 16 < 8 then 8 + i else i - 8) := by
  rw [lanes_testBit _ _ _ (by decide) (by decide) hi, mask32 _ hi, mask32 _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi)]
  split
  · next h =>
    have no : 8 ≤ i → ¬ (i-8) % 16 < 8 := by omega
    by_cases le : 8 ≤ i
    · simp [h, no le]
    · simp [h, le]
  · next h => simp [h, show 8 ≤ i by omega, show (i-8) % 16 < 8 by omega]

private theorem round64 (x : Nat) {i : Nat} (hi : i < Word.bits .w64) :
    (lanes .w64 x 0xff00ff00ff00ff 8).testBit i = x.testBit (if i % 16 < 8 then 8 + i else i - 8) := by
  rw [lanes_testBit _ _ _ (by decide) (by decide) hi, mask64 _ hi, mask64 _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi)]
  split
  · next h =>
    have no : 8 ≤ i → ¬ (i-8) % 16 < 8 := by omega
    by_cases le : 8 ≤ i
    · simp [h, no le]
    · simp [h, le]
  · next h => simp [h, show 8 ≤ i by omega, show (i-8) % 16 < 8 by omega]

private theorem round64' (x : Nat) {i : Nat} (hi : i < Word.bits .w64) :
    (lanes .w64 x 0xffff0000ffff 16).testBit i = x.testBit (if i % 32 < 16 then 16 + i else i - 16) := by
  rw [lanes_testBit _ _ _ (by decide) (by decide) hi, mask64' _ hi, mask64' _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi)]
  split
  · next h =>
    have no : 16 ≤ i → ¬ (i-16) % 32 < 16 := by omega
    by_cases le : 16 ≤ i
    · simp [h, no le]
    · simp [h, le]
  · next h => simp [h, show 16 ≤ i by omega, show (i-16) % 32 < 16 by omega]

private theorem rotl_testBit (w : Word) {x k i : Nat} (hk : k < w.bits) (hi : i < w.bits) :
    (alu w .rotl x (word w k).bits).bits.testBit i =
      if i < k then x.testBit (w.bits-k+i) else x.testBit (i-k) := by
  have lt : k < 2^w.bits := Nat.lt_trans hk Nat.lt_two_pow_self
  simp only [alu, word_nat, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt hk, Nat.testBit_mod_two_pow,
    Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hi]
  split
  · have a : ¬ k ≤ i := by omega
    have b : w.bits - k + i < w.bits := by omega
    simp [a, b]
  · have a : k ≤ i := by omega
    have b : ¬ w.bits - k + i < w.bits := by omega
    simp [a, b]

theorem swap16_exact (x : Nat) : lanes .w32 x 0xff 8 = reverseBytes x 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · rw [lanes_testBit _ _ _ (by decide) (by decide) hi, mask16 _ hi, mask16 _ (by omega)]
    by_cases top : i < 16
    · rw [reverse_testBit x top]
      iterate 16 (rcases i with _ | i; · simp)
      omega
    · rw [small (reverse_lt x 2) (by omega)]
      simp [show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega]
  · rw [small (reverse_lt x 2) (by omega)]
    exact small (alu_lt ..) (by simp [Word.bits]; omega)

theorem swap32_exact (x : Nat) :
    (alu .w32 .rotl (lanes .w32 x 0xff00ff 8) (word .w32 16).bits).bits = reverseBytes x 4 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · refine (rotl_testBit .w32 (k := 16) (by decide) hi).trans ?_
    rw [reverse_testBit x hi]
    simp only [Word.bits]
    split <;> rw [round32 x (by simp only [Word.bits]; omega)] <;> congr 1 <;> split <;> omega
  · rw [small (reverse_lt x 4) (by omega)]
    exact small (alu_lt ..) (by simp [Word.bits]; omega)

theorem swap64_exact (x : Nat) :
    (alu .w64 .rotl (lanes .w64 (lanes .w64 x 0xff00ff00ff00ff 8) 0xffff0000ffff 16)
      (word .w64 32).bits).bits = reverseBytes x 8 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · refine (rotl_testBit .w64 (k := 32) (by decide) hi).trans ?_
    rw [reverse_testBit x hi]
    simp only [Word.bits]
    split <;> rw [round64' _ (by simp only [Word.bits]; omega),
      round64 x (by simp only [Word.bits]; split <;> omega)] <;>
      congr 1 <;> split <;> split <;> omega
  · rw [small (reverse_lt x 8) (by omega)]
    exact small (alu_lt ..) (by simp [Word.bits]; omega)

/-- Executing the emitted sequence pushes the reversed bytes and touches
    no memory, label or call state. This holds for any register contents. -/
theorem swap16_steps {m : WasmModule} {s : WasmMachine} {k rest v}
    (live : s.done = false) (code : s.todo = swap16 k ++ rest) (src : s.locals[k]? = some v) :
    steps m s 11 = .ok { s with todo := rest, stack := ⟨.i32, reverseBytes v.bits 2⟩ :: s.stack } := by
  rw [swapLanes_steps live code src, swap16_exact]; rfl

private theorem rotl_steps {m : WasmModule} {s : WasmMachine} (w : Word) (n : Nat) (rest : List WasmInsn)
    (v : Value) (live : s.done = false) :
    steps m { s with todo := [.iconst w n, .bin w .rotl] ++ rest, stack := v :: s.stack } 2 =
      .ok { s with todo := rest, stack := alu w .rotl v.bits (word w n).bits :: s.stack } := by
  simp [steps, step, resolveGuard, rawStep, execute, fetch, live, bind, Except.bind, pure, Except.pure]

private theorem alu_eta (w : Word) (op : Bin) (x y : Nat) :
    alu w op x y = ⟨w.ty, (alu w op x y).bits⟩ := rfl

theorem swap32_steps {m : WasmModule} {s : WasmMachine} {k rest v}
    (live : s.done = false) (code : s.todo = swap32 k ++ rest) (src : s.locals[k]? = some v) :
    steps m s 13 = .ok { s with todo := rest, stack := ⟨.i32, reverseBytes v.bits 4⟩ :: s.stack } := by
  rw [swap32, List.append_assoc] at code
  rw [show 13 = 11 + 2 from rfl, steps_add, swapLanes_steps live code src]
  simp only [bind, Except.bind]
  refine (rotl_steps .w32 16 rest _ live).trans ?_
  rw [alu_eta]
  exact congrArg (fun n => Except.ok { s with todo := rest, stack := ⟨.i32, n⟩ :: s.stack })
    (swap32_exact v.bits)

/-- The 64-bit form also leaves its first round in the destination local. -/
theorem swap64_steps {m : WasmModule} {s : WasmMachine} {k tmp rest v}
    (live : s.done = false) (code : s.todo = swap64 k tmp ++ rest) (src : s.locals[k]? = some v)
    (dst : tmp < s.locals.length) :
    ∃ x, steps m s 25 = .ok { s with todo := rest, locals := s.locals.set tmp x,
                                     stack := ⟨.i64, reverseBytes v.bits 8⟩ :: s.stack } := by
  let x : Value := ⟨.i64, lanes .w64 v.bits 0xff00ff00ff00ff 8⟩
  refine ⟨x, ?_⟩
  simp only [swap64, List.append_assoc] at code
  rw [show 25 = 11 + (1 + (11 + 2)) from rfl, steps_add, swapLanes_steps live code src]
  simp only [bind, Except.bind]
  rw [steps_add]
  have reload : (s.locals.set tmp x)[tmp]? = some x := by simp [dst]
  let tail : List WasmInsn := [.iconst .w64 32, .bin .w64 .rotl] ++ rest
  let t : WasmMachine := { s with todo := swapLanes .w64 tmp 0xffff0000ffff 16 ++ tail,
                                  locals := s.locals.set tmp x }
  have one : steps m { s with todo := [.set tmp] ++ t.todo, stack := x :: s.stack } 1 = .ok t := by
    simp [steps, step, resolveGuard, rawStep, execute, fetch, live, bind, Except.bind, pure, Except.pure, t]
  refine (congrArg (· >>= _) one).trans ?_
  simp only [bind, Except.bind]
  rw [steps_add]
  refine (congrArg (· >>= _) (swapLanes_steps (s := t) (rest := tail) live rfl reload)).trans ?_
  simp only [bind, Except.bind]
  refine (rotl_steps (s := t) .w64 32 rest _ live).trans ?_
  rw [alu_eta]
  exact congrArg (fun n => Except.ok { t with todo := rest, stack := ⟨.i64, n⟩ :: s.stack })
    (swap64_exact v.bits)

end MallowCert.Wasm
