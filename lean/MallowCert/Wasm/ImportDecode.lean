import MallowCert.Wasm.ImportNumeric

/-! A reader for closed scalar Wasm32 modules. Unlike the certificate reader it
does not compare against Mallow's encoding. Section and body lengths bound each
reader independently. Control frames validate operands while assembling blocks. -/
namespace MallowCert.Wasm.Import

structure Sig where
  params : List Ty
  result : Option Ty
  deriving Repr

structure Global where
  writable : Bool
  value : Val
  deriving Repr

-- Sparse, newest segment first. Instantiation never allocates the declared
-- address space, which may span the full 4 GiB even for a tiny module.
structure Mem where
  size : Nat := 0
  segments : List (Nat × ByteArray) := []

def Mem.write (m : Mem) (addr : Nat) (bs : ByteArray) : Option Mem :=
  if addr + bs.size ≤ m.size then some { m with segments := (addr,bs) :: m.segments }
  else none

def Mem.byte (m : Mem) (addr : Nat) : UInt8 :=
  (m.segments.findSome? fun (base,bs) =>
    if base ≤ addr then bs[addr-base]? else none).getD 0

structure Access where
  ty : Ty
  bytes : Nat
  signed : Bool := false
  offset : Nat := 0
  deriving Repr

inductive Instr where
  | unreachable | nop
  | block (loop : Bool) (result : Option Ty) (body : List Instr)
  | ite (result : Option Ty) (yes no : List Instr)
  | br (depth : Nat) | brIf (depth : Nat) | brTable (depths : List Nat) (fallback : Nat)
  | ret | call (idx : Nat) | drop | select
  | getLocal (idx : Nat) | setLocal (idx : Nat) (tee : Bool)
  | getGlobal (idx : Nat) | setGlobal (idx : Nat)
  | load (a : Access) | store (a : Access) | memSize
  | const (v : Val) | un (op : Nat) | bin (op : Nat)
  deriving Repr

structure Func where
  sig : Sig
  locals : List Ty
  body : List Instr
  deriving Repr

structure Module where
  funcs : List Func := []
  globals : List Global := []
  exports : List (String × Nat) := []
  memory : Mem := {}

namespace Decode
abbrev Check := Except String
structure Cursor where
  bytes : ByteArray
  pos : Nat := 0
abbrev Read := StateT Cursor Check

def exactRead (read : Read α) (b : ByteArray) : Check α := do
  let (x,s) ← read.run ⟨b,0⟩
  unless s.pos == b.size do throw "trailing section or function bytes"
  return x

def remaining : Read Nat := do
  let s ← get
  return s.bytes.size - s.pos

def octet : Read Nat := fun s =>
  match s.bytes[s.pos]? with
  | some b => .ok (b.toNat, {s with pos := s.pos+1})
  | none => .error "unexpected end of wasm"

def takeBytes (n : Nat) : Read ByteArray := do
  let s ← get
  unless n ≤ s.bytes.size - s.pos do throw "truncated wasm payload"
  set { s with pos := s.pos+n }
  return s.bytes.extract s.pos (s.pos+n)

-- Accept padded LEBs (LLVM relocations), checking unused high bits as well.
def leb (width : Nat) (signed : Bool) : Read Int := do
  let mut n := 0
  for i in [:(width+6)/7] do
    let b ← octet
    n := n + ((b % 128) <<< (7*i))
    if b < 128 then
      let x := if signed && b ≥ 64 then (n : Int) - 2^(7*(i+1)) else (n : Int)
      let bound : Int := 2^(width - signed.toNat)
      unless -bound ≤ x && x < bound do throw "out of range LEB128"
      return x
  throw "unterminated LEB128"

def u32 : Read Nat := do return (← leb 32 false).toNat

def vector (r : Read α) : Read (List α) := do
  let n ← u32
  unless n ≤ (← remaining) do throw "truncated wasm vector"
  let mut xs := []
  for _ in [:n] do xs := (← r) :: xs
  return xs.reverse

def name : Read String := do
  let some s := String.fromUTF8? (← takeBytes (← u32)) | throw "invalid UTF-8 export name"
  return s

def ty (b : Nat) : Read Ty :=
  match b with
  | 0x7f => pure .i32 | 0x7e => pure .i64 | 0x7d => pure .f32 | 0x7c => pure .f64
  | _ => throw "expected scalar Wasm value type (no SIMD, references or GC)"

def signature : Read Sig := do
  unless (← octet) == 0x60 do throw "expected function type (no GC)"
  let args ← vector (octet >>= ty)
  match ← vector (octet >>= ty) with
  | [] => return ⟨args,none⟩
  | [t] => return ⟨args,some t⟩
  | _ => throw "multiple results unsupported"

def little (n : Nat) : Read Nat := do
  let mut x := 0
  for i in [:n] do x := x + ((← octet) <<< (8*i))
  return x

def constant (op : Nat) : Read Val := do
  match op with
  | 0x41 => return .i32 (BitVec.ofInt 32 (← leb 32 true))
  | 0x42 => return .i64 (BitVec.ofInt 64 (← leb 64 true))
  | 0x43 => return .f32 (BitVec.ofNat 32 (← little 4))
  | 0x44 => return .f64 (BitVec.ofNat 64 (← little 8))
  | _ => throw "expected scalar constant"

def initExpr (t : Ty) : Read Val := do
  let x ← constant (← octet)
  unless x.ty == t && (← octet) == 11 do throw "invalid constant expression"
  return x

def global : Read Global := do
  let t ← ty (← octet)
  let mutability ← octet
  unless mutability ≤ 1 do throw "invalid global mutability"
  return ⟨mutability == 1, ← initExpr t⟩

def limits (cap : Nat) : Read Nat := do
  let flags ← octet
  unless flags ≤ 1 do throw "shared memory, threads or memory64 unsupported"
  let lo ← u32
  let hi ← if flags == 1 then u32 else pure cap
  unless lo ≤ hi && hi ≤ cap do throw "invalid limits"
  return lo

def table : Read Nat := do
  unless (← octet) == 0x70 do throw "only funcref tables supported"
  limits (2^32-1)

def active : Read Nat := do
  let mode ← u32
  if mode == 2 then
    unless (← u32) == 0 do throw "invalid segment index"
  else unless mode == 0 do throw "passive segments unsupported"
  return (← initExpr .i32).nat

def access (op : Nat) : Access :=
  match op with
  | 0x28 | 0x36 => ⟨.i32,4,false,0⟩ | 0x29 | 0x37 => ⟨.i64,8,false,0⟩
  | 0x2a | 0x38 => ⟨.f32,4,false,0⟩ | 0x2b | 0x39 => ⟨.f64,8,false,0⟩
  | 0x2c | 0x2d | 0x3a => ⟨.i32,1,op == 0x2c,0⟩
  | 0x2e | 0x2f | 0x3b => ⟨.i32,2,op == 0x2e,0⟩
  | 0x30 | 0x31 | 0x3c => ⟨.i64,1,op == 0x30,0⟩
  | 0x32 | 0x33 | 0x3d => ⟨.i64,2,op == 0x32,0⟩
  | _ => ⟨.i64,4,op == 0x34,0⟩

-- Return the operand type, number of operands and result type.
private def numeric (op : Nat) : Ty × Bool × Ty :=
  if op ≤ 0x4f then (.i32,op != 0x45,.i32)
  else if op ≤ 0x5a then (.i64,op != 0x50,.i32)
  else if op ≤ 0x60 then (.f32,true,.i32)
  else if op ≤ 0x66 then (.f64,true,.i32)
  else if op ≤ 0x78 then (.i32,op ≥ 0x6a,.i32)
  else if op ≤ 0x8a then (.i64,op ≥ 0x7c,.i64)
  else if op ≤ 0x98 then (.f32,op ≥ 0x92,.f32)
  else if op ≤ 0xa6 then (.f64,op ≥ 0xa0,.f64)
  else match op with
  | 0xa7 => (.i64,false,.i32)
  | 0xa8 | 0xa9 | 0xbc => (.f32,false,.i32)
  | 0xaa | 0xab => (.f64,false,.i32)
  | 0xac | 0xad => (.i32,false,.i64)
  | 0xae | 0xaf => (.f32,false,.i64)
  | 0xb0 | 0xb1 | 0xbd => (.f64,false,.i64)
  | 0xb2 | 0xb3 | 0xbe => (.i32,false,.f32)
  | 0xb4 | 0xb5 => (.i64,false,.f32)
  | 0xb6 => (.f64,false,.f32)
  | 0xb7 | 0xb8 => (.i32,false,.f64)
  | 0xb9 | 0xba | 0xbf => (.i64,false,.f64)
  | 0xbb => (.f32,false,.f64)
  | 0xc0 | 0xc1 => (.i32,false,.i32)
  | _ => (.i64,false,.i64)

structure Context where
  sigs : List Sig
  globals : List Global
  memory : Bool

-- The stack is polymorphic below an unreachable instruction. A select on two
-- unknown operands may itself push an unknown type.
structure Frame where
  kind : Nat
  result : Option Ty
  yes : Option (List Instr) := none
  code : List Instr := []
  stack : List (Option Ty) := []
  dead : Bool := false

def Frame.pop (f : Frame) (expected : Option Ty := none) : Read (Option Ty × Frame) := do
  match f.stack with
  | [] =>
    unless f.dead do throw "operand stack underflow"
    return (expected,f)
  | t::ts =>
    if t.isSome && expected.isSome && t != expected then throw "operand type mismatch"
    return (t <|> expected,{f with stack := ts})

def Frame.consume (f : Frame) (t : Option Ty) : Read Frame := do
  if t.isNone then return f
  return (← f.pop t).2

def Frame.emit (f : Frame) (i : Instr) (t : Option Ty := none) : Frame :=
  {f with code := i::f.code, stack := if t.isSome then t::f.stack else f.stack}

def Frame.jump (f : Frame) (i : Instr) : Frame :=
  {f with code := i::f.code, stack := [], dead := true}

def Frame.label (f : Frame) (outer : List Frame) (d : Nat) : Read (Option Ty) := do
  let some target := (f::outer)[d]? | throw "invalid branch depth"
  return if target.kind == 3 then none else target.result

private def simple (ctx : Context) (locals : List Ty) (result : Option Ty)
    (outer : List Frame) (f : Frame) (op : Nat) : Read Frame := do
  match op with
  | 0 => return f.jump .unreachable
  | 1 => return f.emit .nop
  | 12 | 13 =>
    let d ← u32
    let t ← f.label outer d
    if op == 12 then return (← f.consume t).jump (.br d)
    let s ← f.consume (some .i32)
    -- A non-taken branch restores its operands with the label's type,
    -- even when checking a stack-polymorphic unreachable suffix.
    return (← s.consume t).emit (.brIf d) t
  | 14 =>
    let ds ← vector u32
    let d ← u32
    let t ← f.label outer d
    for k in ds do
      unless (← f.label outer k) == t do throw "br_table label type mismatch"
    return (← (← f.consume (some .i32)).consume t).jump (.brTable ds d)
  | 15 => return (← f.consume result).jump .ret
  | 16 =>
    let i ← u32
    let some sig := ctx.sigs[i]? | throw "invalid call index"
    let mut s := f
    for t in sig.params.reverse do s ← s.consume t
    return s.emit (.call i) sig.result
  | 17 => throw "call_indirect unsupported"
  | 0x1a => return (← f.pop).2.emit .drop
  | 0x1b =>
    let (b,s) ← (← f.consume (some .i32)).pop
    let (a,s) ← s.pop b
    return {(s.emit .select) with stack := a :: s.stack}
  | 0x20 | 0x21 | 0x22 =>
    let i ← u32
    let some t := locals[i]? | throw "invalid local index"
    if op == 0x20 then return f.emit (.getLocal i) t
    return (← f.consume t).emit (.setLocal i (op == 0x22)) (if op == 0x22 then some t else none)
  | 0x23 | 0x24 =>
    let i ← u32
    let some g := ctx.globals[i]? | throw "invalid global index"
    if op == 0x23 then return f.emit (.getGlobal i) g.value.ty
    unless g.writable do throw "write to immutable global"
    return (← f.consume g.value.ty).emit (.setGlobal i)
  | 0x3f =>
    unless ctx.memory && (← octet) == 0 do throw "invalid memory.size"
    return f.emit .memSize (some .i32)
  | 0x40 => throw "memory.grow unsupported"
  | 0x41 | 0x42 | 0x43 | 0x44 =>
    let v ← constant op
    return f.emit (.const v) v.ty
  | _ =>
    if 0x28 ≤ op && op ≤ 0x3e then
      let a := access op
      unless ctx.memory && (← u32) ≤ a.bytes.log2 do throw "invalid memory or alignment"
      let a := {a with offset := ← u32}
      if op < 0x36 then return (← f.consume (some .i32)).emit (.load a) a.ty
      return (← (← f.consume a.ty).consume (some .i32)).emit (.store a)
    if 0x45 ≤ op && op ≤ 0xc4 then
      let (arg,two,res) := numeric op
      let s ← f.consume arg
      if two then return (← s.consume arg).emit (.bin op) res
      return s.emit (.un op) res
    throw s!"unsupported opcode {op} (no GC, threads, exceptions, bulk memory or SIMD)"

def function (ctx : Context) (sig : Sig) : Read Func := do
  let groups ← vector (do return (← u32, ← ty (← octet)))
  let mut locals := []
  let mut total := sig.params.length
  for (n,t) in groups do
    total := total+n
    unless total ≤ 65536 do throw "too many locals"
    locals := List.replicate n t ++ locals
  locals := locals.reverse
  let all := sig.params ++ locals
  let mut f : Frame := {kind := 0, result := sig.result}
  let mut outer : List Frame := []
  for _ in [:(← remaining)] do
    let op ← octet
    if 2 ≤ op && op ≤ 4 then
      let b ← octet
      let t ← if b == 0x40 then pure none else some <$> ty b
      if op == 4 then f ← f.consume (some .i32)
      outer := f :: outer
      f := {kind := op,result := t}
    else if op == 5 || op == 11 then
      unless (← f.consume f.result).stack.isEmpty do throw "extra operands at end"
      let body := f.code.reverse
      if op == 5 then
        unless f.kind == 4 && f.yes.isNone do throw "unexpected else"
        f := {kind := 4, result := f.result, yes := some body}
      else
        let parent :: rest := outer | return ⟨sig,locals,body⟩
        let mut i := Instr.block (f.kind == 3) f.result body
        if f.kind == 4 then
          if f.yes.isNone && f.result.isSome then throw "missing else for result"
          i := .ite f.result (f.yes.getD body) (if f.yes.isSome then body else [])
        f := parent.emit i f.result
        outer := rest
    else f ← simple ctx all sig.result outer f op
  throw "missing function end"

abbrev Sections := List (Nat × ByteArray)

def sections : Read Sections := do
  for b in [0,97,115,109,1,0,0,0] do
    unless (← octet) == b do throw "invalid wasm magic or version"
  let mut ss := []
  for _ in [:(← remaining)] do
    if (← remaining) == 0 then break
    let id ← octet
    let payload ← takeBytes (← u32)
    if id == 0 then continue
    if id == 8 then throw "start function unsupported"
    if id > 11 then throw "unsupported section (no bulk memory or exceptions)"
    if (ss.lookup id).isSome then throw "duplicate section"
    ss := (id,payload)::ss
  return ss

def entries (ss : Sections) (id : Nat) (r : Read α) : Check (List α) :=
  match ss.lookup id with
  | none => pure []
  | some b => exactRead (vector r) b

def assemble (ss : Sections) : Check Module := do
  if let some b := ss.lookup 2 then
    exactRead (do unless (← u32) == 0 do throw "host imports unsupported") b
  let types ← entries ss 1 signature
  let sigs ← (← entries ss 3 u32).mapM fun i => do
    let some s := types[i]? | throw "invalid type index"
    return s
  let tables ← entries ss 4 table
  let memories ← entries ss 5 (limits 65536)
  if tables.length > 1 || memories.length > 1 then throw "multiple tables or memories"
  let globals ← entries ss 6 global
  let ctx := Context.mk sigs globals (!memories.isEmpty)
  let mut exports := []
  let mut names := []
  for (n,k,i) in ← entries ss 7 (do return (← name, ← octet, ← u32)) do
    if names.contains n then throw "duplicate export name"
    names := n :: names
    let some count := [sigs.length,tables.length,memories.length,globals.length][k]?
      | throw "unknown export kind"
    unless i < count do throw "invalid export index"
    if k == 0 then exports := (n,i)::exports
  -- MVP active element segments. Tables cannot be observed by the evaluator.
  for (offset,indices) in ← entries ss 9 (do
      unless (← u32) == 0 do throw "expected active MVP element segment"
      return ((← initExpr .i32).nat, ← vector u32)) do
    let some size := tables.head? | throw "missing table"
    unless offset + indices.length ≤ size && indices.all (· < sigs.length) do
      throw "invalid element segment"
  let bodies ← entries ss 10 (u32 >>= takeBytes)
  unless sigs.length == bodies.length do throw "function and code counts differ"
  let funcs ← (sigs.zip bodies).mapM fun (s,b) => exactRead (function ctx s) b
  let mut mem : Mem := {size := (memories.head?.getD 0) * 65536}
  for (addr,bs) in ← entries ss 11 (do return (← active, ← u32 >>= takeBytes)) do
    unless ctx.memory do throw "missing memory"
    let some next := mem.write addr bs | throw "out of bounds data segment"
    mem := next
  return ⟨funcs,globals,exports.reverse,mem⟩

end Decode

def decodeModule (bytes : ByteArray) : Except String Module :=
  Decode.exactRead Decode.sections bytes >>= Decode.assemble

end MallowCert.Wasm.Import
