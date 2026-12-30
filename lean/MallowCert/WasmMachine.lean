import MallowCert.WasmMach

namespace MallowCert.Wasm

structure Value where
  ty : WasmValType
  bits : Nat
  deriving Repr

def word (w : Word) (n : Int) : Value := ⟨w.ty, (n % (2 ^ w.bits)).toNat⟩
def truth (p : Bool) : Value := ⟨.i32, if p then 1 else 0⟩
def signed (bits x : Nat) : Int := if x < 2^(bits-1) then x else (x : Int) - 2^bits
def fpValue (x : Nat) := Float32.ofBits x.toUInt32
def fpBits (x : Float32) : Value := ⟨.f32, x.toBits.toNat⟩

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
  | explicit | bounds | zero | overflow | badConversion | malformed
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

def unary (op : Unary) (x : Nat) : Exec Value := do
  let f := fpValue x
  match op with
  | .eqz _ => return truth (x == 0)
  | .wrap => return word .w32 x
  | .extend sign => return word .w64 (if sign then signed 32 x else x)
  | .neg => return ⟨.f32, x ^^^ 0x80000000⟩
  | .sqrt => return fpBits f.sqrt
  | .convert w sign =>
    return fpBits (if sign then (signed w.bits x).toInt64.toFloat32 else x.toUInt64.toFloat32)
  | .trunc w sign =>
    let limit : Float32 := (2 : Float32) ^ ((w.bits - (if sign then 1 else 0)).toUInt64.toFloat32)
    if f.isNaN || f ≥ limit || (if sign then f < -limit else f ≤ -1) then throw .badConversion
    return word w (if sign then f.toInt64.toInt else f.toUInt64.toNat)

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

def access (s : WasmMachine) (op : MemOp) (off : Nat) (cap : Option (Region × Nat))
    (addr data : Nat) : Exec WasmMachine := do
  if let some (r, slack) := cap then
    unless (r.span s).permits addr slack do throw .explicit
  if addr + off + op.bytes > s.mem.size then throw .bounds
  if op.write then return { s with mem := s.mem.store (addr+off) op.bytes data }
  let x := s.mem.load (addr+off) op.bytes
  let v := if op == .load8S || op == .load16S then word .w32 (signed (8*op.bytes) x)
           else ⟨op.ty, x⟩
  return { s with stack := v :: s.stack }

/-- Find the matching else/end without interpreting nested delimiters. -/
def delimit (xs : List WasmInsn) : Option (List WasmInsn × List WasmInsn) := do
  let mut depth := 0
  let mut alt := []
  let mut tail := xs
  for i in xs do
    tail := tail.tail
    if i == .block || i == .loop || i == .ifThen then depth := depth+1
    if i == .otherwise && depth == 0 then alt := tail
    if i == .end then
      if depth == 0 then return (if alt.isEmpty then .end :: tail else alt, tail)
      depth := depth-1
  none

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

/-- Operand stack is top-first. The certified subset uses empty block
    signatures, empty stacks at branches and a single mutable global. -/
def step (m : WasmModule) (s : WasmMachine) : Exec WasmMachine := do
  if s.done then return s
  let i ← fetch s.todo.head?
  let s := { s with todo := s.todo.tail }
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
  | .call idx =>
    let f ← fetch m.funcs[idx]?
    let n := f.sig.args.length
    let a := { s.toActivation with stack := s.stack.drop n }
    let locals := (s.stack.take n).reverse ++ f.locals.map (fun t => Value.mk t 0)
    return { f, locals, todo := f.code, mem := s.mem, calls := a :: s.calls }
  | .drop => return { s with stack := s.stack.tail }
  | .select =>
    let v ← fetch (if (← fetch x).bits == 0 then y else s.stack[2]?)
    return { s with stack := v :: s.stack.drop 3 }
  | .get k => return push (← fetch s.locals[k]?)
  | .set k | .tee k =>
    return { s with locals := s.locals.set k (← fetch x),
                    stack := if i == .set k then s.stack.tail else s.stack }
  | .globalGet => return push (word .w32 s.mem.sp)
  | .globalSet => return { s with mem.sp := (← fetch x).bits, stack := s.stack.tail }
  | .iconst w n => return push (word w n)
  | .fconst bits => return push ⟨.f32, bits.toNat⟩
  | .unary op => return { s with stack := (← unary op (← fetch x).bits) :: s.stack.tail }
  | .bin w op => return bin (alu w op (← fetch y).bits (← fetch x).bits)
  | .cmp w op => return bin (comparison w op (← fetch y).bits (← fetch x).bits)
  | .quot w op g => return bin (← divide w op g (← fetch y).bits (← fetch x).bits)
  | .checkedTrunc w sign =>
    let x ← fetch x
    match unary (.trunc w sign) x.bits with
    | .error _ => throw .explicit
    | .ok v => return { s with stack := v :: s.stack.tail }
  | .divConst w op k =>
    let v ← divide w op false (← fetch x).bits (word w k).bits
    return { s with stack := v :: s.stack.tail }
  | .float op => return bin (floatBin op (fpValue (← fetch y).bits) (fpValue (← fetch x).bits))
  | .vector op => return bin (vector op (← fetch y).bits (← fetch x).bits)
  | .mem op off cap =>
    let addr ← fetch (if op.write then y else x)
    let rest := s.stack.drop (if op.write then 2 else 1)
    access { s with stack := rest } op off cap addr.bits (← fetch x).bits
  | .enter size floor =>
    if s.mem.sp < size + floor then throw .explicit
    let sp := s.mem.sp-size
    return { s with mem.sp := sp, locals := s.locals.set s.f.fp (word .w32 sp) }
  | .leave size => return { s with mem.sp := s.localBits s.f.fp + size }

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

end MallowCert.Wasm
