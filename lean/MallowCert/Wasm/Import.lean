import MallowCert.Wasm.ImportDecode

/-! A deterministic small-step interpreter. One fuel unit executes one
instruction or closes one frame. Calls and loop back edges share the same
budget. Every invocation starts from the decoded instance. -/
namespace MallowCert.Wasm.Import

inductive Outcome where
  | ok (value : Option Val) (memory : Mem)
  | trap
  | outOfFuel

def Mem.load (m : Mem) (a : Access) (base : BitVec 32) : Option Val := do
  let addr := base.toNat + a.offset
  guard (addr + a.bytes ≤ m.size)
  let mut n := 0
  for i in [:a.bytes] do n := n + ((m.byte (addr+i)).toNat <<< (8*i))
  let x := BitVec.ofNat (8*a.bytes) n
  if a.signed then
    match a.ty with
    | .i32 => return .i32 (x.signExtend 32)
    | .i64 => return .i64 (x.signExtend 64)
    | _ => none
  else return a.ty.val n

def Mem.store (m : Mem) (a : Access) (base : BitVec 32) (v : Val) : Option Mem := do
  guard (v.ty == a.ty)
  let mut bytes := ByteArray.empty
  for i in [:a.bytes] do bytes := bytes.push (v.nat >>> (8*i)).toUInt8
  m.write (base.toNat + a.offset) bytes

structure Label where
  result : Option Ty
  rest : List Instr
  saved : List Val
  restart : Option (List Instr)

structure Frame where
  result : Option Ty
  locals : List Val
  todo : List Instr
  stack : List Val := []
  labels : List Label := []

structure State where
  frame : Frame
  callers : List Frame := []
  globals : List Global
  mem : Mem

def enter (fn : Func) (args : List Val) : Option Frame := do
  guard (args.map Val.ty == fn.sig.params)
  return { result := fn.sig.result, locals := args ++ fn.locals.map (·.val 0), todo := fn.body }

private def resultOf (result : Option Ty) (stack : List Val) : Option (Option Val) := do
  let some t := result | return none
  let v ← stack.head?
  guard (v.ty == t)
  return some v

abbrev Step := Option (Sum Outcome State)

private def resume (s : State) (f : Frame) : Step := some (.inr {s with frame := f})

private def leave (s : State) : Step := do
  let v ← resultOf s.frame.result s.frame.stack
  match s.callers with
  | [] => return .inl (.ok v s.mem)
  | f::fs => return .inr {s with frame := {f with stack := v.toList ++ f.stack}, callers := fs}

private def closeLabel (s : State) (l : Label) (ls : List Label) : Step := do
  let v ← resultOf l.result s.frame.stack
  resume s {s.frame with stack := v.toList ++ l.saved, todo := l.rest, labels := ls}

private def branch (s : State) (d : Nat) : Step := do
  let f := s.frame
  let l::ls := f.labels.drop d | if d == f.labels.length then leave s else none
  if let some body := l.restart then
    resume s {f with todo := body, stack := [], labels := l::ls}
  else closeLabel s l ls

private def selectVal (c : BitVec 32) (a b : Val) : Option Val :=
  match a,b with
  | .i32 x,.i32 y => some (.i32 (if c == 0 then y else x))
  | .i64 x,.i64 y => some (.i64 (if c == 0 then y else x))
  | .f32 x,.f32 y => some (.f32 (if c == 0 then y else x))
  | .f64 x,.f64 y => some (.f64 (if c == 0 then y else x))
  | _,_ => none

def step (m : Module) (s : State) : Step := do
  let f := s.frame
  let i::rest := f.todo | match f.labels with
    | [] => leave s
    | l::ls => closeLabel s l ls
  let f := {f with todo := rest}
  let next := fun xs => resume s {f with stack := xs}
  match i, f.stack with
  | .nop, xs => next xs
  | .block loop t body, xs =>
    resume s {f with todo := body, stack := [], labels := ⟨t,rest,xs,if loop then some body else none⟩ :: f.labels}
  | .ite t yes no, .i32 c::xs =>
    resume s {f with todo := if c == 0 then no else yes, stack := [], labels := ⟨t,rest,xs,none⟩ :: f.labels}
  | .br d, _ => branch s d
  | .brIf d, .i32 c::xs =>
    if c == 0 then next xs else branch {s with frame := {f with stack := xs}} d
  | .brTable ds fallback, .i32 c::xs =>
    branch {s with frame := {f with stack := xs}} (ds[c.toNat]?.getD fallback)
  | .ret, _ => leave s
  | .call idx, xs =>
    let fn ← m.funcs[idx]?
    let (args,ys) := xs.splitAt fn.sig.params.length
    let callee ← enter fn args.reverse
    return .inr {s with frame := callee, callers := {f with stack := ys} :: s.callers}
  | .drop, _::xs => next xs
  | .select, .i32 c::b::a::xs => next ((← selectVal c a b)::xs)
  | .getLocal j, xs => next ((← f.locals[j]?)::xs)
  | .setLocal j tee, x::xs =>
    guard ((← f.locals[j]?).ty == x.ty)
    resume s {f with locals := f.locals.set j x, stack := if tee then x::xs else xs}
  | .getGlobal j, xs => next ((← s.globals[j]?).value::xs)
  | .setGlobal j, x::xs =>
    let g ← s.globals[j]?
    guard (g.writable && g.value.ty == x.ty)
    return .inr {s with frame := {f with stack := xs}, globals := s.globals.set j {g with value := x}}
  | .load a, .i32 base::xs => next ((← s.mem.load a base)::xs)
  | .store a, v::.i32 base::xs =>
    return .inr {s with frame := {f with stack := xs}, mem := ← s.mem.store a base v}
  | .memSize, xs => next (.i32 (BitVec.ofNat 32 (s.mem.size/65536))::xs)
  | .const v, xs => next (v::xs)
  | .un op, x::xs => next ((← unary op x)::xs)
  | .bin op, y::x::xs => next ((← binary op x y)::xs)
  | _, _ => none

def run (m : Module) : Nat → State → Outcome
  | 0, _ => .outOfFuel
  | n+1, s =>
    match step m s with
    | none => .trap
    | some (.inl out) => out
    | some (.inr s') => run m n s'

def start (m : Module) (name : String) (args : List Val) : Option State := do
  let idx ← m.exports.lookup name
  let fn ← m.funcs[idx]?
  return {frame := ← enter fn args, globals := m.globals, mem := m.memory}

def evalExport (m : Module) (name : String) (fuel : Nat) (args : List Val) : Outcome :=
  match start m name args with
  | some s => run m fuel s
  | none => .trap

end MallowCert.Wasm.Import
