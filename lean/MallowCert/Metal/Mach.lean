import MallowCert.Spirv.Object

/-! MSL and WGSL share the typed, structured compute instruction witness.
    The witness decoder checks dominance, types, field selection, bounded
    shifts and loop structure. It allocates fresh names. No user-supplied
    source fragments, macros, arbitrary lvalues or pointer arithmetic.

    The two text grammars below use a predictive parser. The witness picks
    productions, but the parser must consume each actual source line, both
    delimiters of every scope, and exactly one final newline. -/
namespace MallowCert.ShaderText
open Spirv

abbrev Row := List UInt8

inductive Doc where
  | empty
  | line (text : String)
  | seq (a b : Doc)
  | scope (first : String) (body : Doc) (last : String)

def row (s : String) : Row := s.toUTF8.data.toList

def Doc.rows : Doc → List Row
  | .empty => []
  | .line s => [row s]
  | .seq a b => a.rows ++ b.rows
  | .scope first body last => row first :: body.rows ++ [row last]

def readRow (s : String) : List Row → Option (List Row)
  | [] => none
  | x::xs => if x = row s then some xs else none

def Doc.consume : Doc → List Row → Option (List Row)
  | .empty, xs => some xs
  | .line s, xs => readRow s xs
  | .seq a b, xs => (a.consume xs).bind b.consume
  | .scope first body last, xs => do
    let rest ← readRow first xs
    readRow last (← body.consume rest)

theorem readRow_iff {s xs tail} : readRow s xs = some tail ↔ xs = row s :: tail := by
  cases xs <;> simp [readRow]

theorem Doc.consume_iff (d : Doc) (xs tail : List Row) :
    d.consume xs = some tail ↔ xs = d.rows ++ tail := by
  induction d generalizing xs tail with
  | empty => simp [consume,rows]
  | line => simp [consume,rows,readRow_iff]
  | seq a b ih jh => simp [consume,rows,Option.bind_eq_some_iff,ih,jh]
  | scope first body last ih => simp [consume,rows,Option.bind_eq_some_iff,readRow_iff,ih]

def Doc.render (d : Doc) : ByteArray := ⟨([10].intercalate (d.rows ++ [[]])).toArray⟩

def Doc.parse (d : Doc) (m : Module) (src : ByteArray) : Option Module :=
  if d.consume (src.data.toList.splitOn 10) = some [[]] then some m else none

theorem Doc.render_parse {d : Doc} {m src out} (h : d.parse m src = some out) :
    out = m ∧ src = d.render := by
  unfold parse at h
  split at h <;> try contradiction
  rename_i read
  have lines := (d.consume_iff ..).mp read
  refine ⟨(Option.some.inj h).symm, ?_⟩
  unfold render
  rw [← lines, List.intercalate_splitOn]

theorem Doc.parse_render {d : Doc} (m : Module) (clean : ∀ r ∈ d.rows, 10 ∉ r) :
    d.parse m d.render = some m := by
  have noLF : ∀ r ∈ d.rows ++ [[]], 10 ∉ r := by
    intro r hr
    simp only [List.mem_append,List.mem_singleton] at hr
    rcases hr with h | rfl
    · exact clean r h
    · simp
  simp [parse,render,consume_iff,List.splitOn_intercalate _ noLF (by simp)]

def lines (xs : List String) := xs.foldr (fun s t => Doc.seq (.line s) t) .empty

/-- Only the format tag differs from the shared little-endian witness. -/
def payload (tag base : String) (b : ByteArray) : Except String ByteArray := do
  unless b.size ≤ 32768 && b.extract 0 4 == tag.toUTF8 do throw "bad wire tag or size"
  return base.toUTF8 ++ b.extract 4 b.size

def entry (p : Policy) : String :=
  String.ofList (((p.name.flatMap pack).takeWhile (· != 0)).map (Char.ofNat ·.toNat))

-- The entry point is a user identifier in the same module scope as the
-- uniform declaration. Keep both generated names distinct even for a
-- kernel named params or ScalarParams.
def paramName (p : Policy) := if entry p == "params" then "params_" else "params"
def paramType (p : Policy) := if entry p == "ScalarParams" then "ScalarParams_" else "ScalarParams"

def policy (tag : String) (b : ByteArray) : Except String Policy := do
  let p ← Spirv.decodePolicy (← payload tag "SPP1" b)
  let name := entry p
  unless name.toList.head?.any (fun c => c.isAlpha || c == '_') &&
      name.toList.all (fun c => c.isAlphanum || c == '_') && !name.startsWith "__" do
    throw "invalid shader identifier"
  return p

def witness (tag : String) (p : Policy) (b : ByteArray) : Except String Module := do
  Spirv.decodeCert p (← payload tag "SPC1" b)

def symbol : Bin → String
  | .add | .fadd => "+"
  | .sub | .fsub => "-"
  | .mul | .fmul => "*"
  | .fdiv | .udiv => "/"
  | .band => "&"
  | .bor => "|"
  | .xor => "^"
  | .shl => "<<"
  | .shr => ">>"
  | .eq | .feq => "=="
  | .ne | .fne => "!="
  | .lt | .flt => "<"
  | .le | .fle => "<="
  | .gt | .fgt => ">"
  | .ge | .fge => ">="

/-- Atomic qualification is per storage member, including ordinary accesses
    to the same member. Other members stay plain scalars. -/
abbrev AtomicFields := List (Nat × Nat)

def atomicFields : Code → AtomicFields
  | .access _ ⟨false,k,f,_,_,.atomic ..⟩ => [(k,f)]
  | .seq a b | .branch _ _ a b _ => atomicFields a ++ atomicFields b
  | .loop _ _ _ _ b => atomicFields b
  | _ => []

structure Context where
  p : Policy
  atoms : AtomicFields

def address (c : Context) (a : Access) : String :=
  let k := a.binding
  let sub := s!"[v{a.index.id}]"
  if a.shared then s!"sh{k}" ++ sub else
    s!"b{k}" ++ sub ++ if (c.p.buffers[k]?.getD default).record then s!".f{a.field}" else ""

/-- All profiled fields have size and alignment four. Preserve interior
    holes *and* tail padding, so element i starts at i times the ABI stride. -/
def members (b : Binding) (field : Nat → Ty → String) (pad : Nat → Nat → String) :
    List String := Id.run do
  let mut xs := []
  let mut pos := 0
  for (f,j) in b.fields.zipIdx do
    if pos < f.offset then xs := pad j ((f.offset-pos)/4) :: xs
    xs := field j f.ty :: xs
    pos := f.offset + 4
  if pos < b.stride then xs := pad b.fields.length ((b.stride-pos)/4) :: xs
  return xs.reverse

structure SyntaxProfile where
  literal : Nat → Ty → Nat → String
  letVal : Nat → Ty → String → String
  varVal : Nat → Ty → String → String
  axis : Nat → String
  length : Nat → String
  access : Context → Nat → Access → Doc
  barrier : String

def statement (s : SyntaxProfile) (c : Context) : Code → Doc
  | .done => .empty
  | .seq a b => .seq (statement s c a) (statement s c b)
  | .calc d (.literal ty n) => .line (s.literal d ty n)
  | .calc d (.builtin n) => .line (s.letVal d .u (s.axis n))
  | .calc d (.param i t) => .line (s.letVal d (.ofScalar t) s!"{paramName c.p}.f{i}")
  | .calc d (.length k) => .line (s.letVal d .u (s.length k))
  | .calc d (.bin op x y) => .line (s.letVal d op.result s!"v{x.id} {symbol op} v{y.id}")
  | .access d a => s.access c d a
  | .sync _ => .line s.barrier
  | .branch _ cond yes no phis =>
    let decls := lines (phis.map fun f => s.varVal f.id f.yes.ty
      (if f.yes.ty == .f then "0.0f" else "0u"))
    let arm := fun (body : Doc) (pick : Phi → Value) =>
      Doc.seq body (lines (phis.map fun f => s!"v{f.id} = v{(pick f).id};"))
    .seq decls (.scope (s!"if (v{cond.id}) " ++ "{")
      (.seq (arm (statement s c yes) Phi.yes)
        (.seq (.line "} else {") (arm (statement s c no) Phi.no))) "}")
  | .loop d lo hi carry body =>
    let pre := s.varVal d .u s!"v{lo.id}"
    let (init,step) := match carry with
      | none => (Doc.empty,Doc.empty)
      | some a => (.line (s.varVal (d+1) a.initial.ty s!"v{a.initial.id}"),
                   .line s!"v{d+1} = v{a.next.id};")
    .seq (.line pre) (.seq init (.scope (s!"for (; v{d} < v{hi.id}; v{d} += 1u) " ++ "{")
      (.seq (statement s c body) step) "}"))

end MallowCert.ShaderText

namespace MallowCert.Metal
open Spirv ShaderText

private def scalar : Ty → String
  | .u => "uint"
  | .f => "float"
  | .pred => "bool"

private def member (c : Context) (k j : Nat) (ty : Ty) :=
  if c.atoms.contains (k,j) then "atomic_uint" else scalar ty

private def record (c : Context) (k : Nat) (b : Binding) : Doc :=
  if !b.record then .empty else
  .scope (s!"struct Record{k} " ++ "{") (lines (members b
    (fun j t => s!"  {member c k j t} f{j};") (fun j n => s!"  uint gap{j}[{n}];"))) "};"

private def buffer (c : Context) (k : Nat) (b : Binding) : String :=
  let t := if b.record then s!"Record{k}" else member c k 0 (b.fields.headD default).ty
  let qual := if b.writable then "" else "const "
  s!"  device {qual}{t}* b{k} [[buffer({k})]],"

private def letVal (d : Nat) (t : Ty) (rhs : String) := s!"const {scalar t} v{d} = {rhs};"
private def varVal (d : Nat) (t : Ty) (rhs : String) := s!"{scalar t} v{d} = {rhs};"

private def access (c : Context) (d : Nat) (a : Access) : Doc :=
  let addr := address c a
  let atomic := !a.shared && c.atoms.contains (a.binding,a.field)
  match a.effect with
  | .load =>
    .line (letVal d a.ty (if atomic then s!"atomic_load_explicit(&{addr}, memory_order_relaxed)" else addr))
  | .store x =>
    .line (if atomic then s!"atomic_store_explicit(&{addr}, v{x.id}, memory_order_relaxed);"
      else s!"{addr} = v{x.id};")
  | .atomic .cas x y =>
    -- A failed weak CAS updates expected. Retry only a spurious failure.
    let call := s!"atomic_compare_exchange_weak_explicit(&{addr}, &v{d}, v{y.id}, memory_order_relaxed, memory_order_relaxed)"
    .seq (.line (varVal d .u s!"v{x.id}"))
      (.scope (s!"while (!{call} && v{d} == v{x.id}) " ++ "{") .empty "}")
  | .atomic op x _ =>
    let fn := match op with
      | .add => "add" | .umin => "min" | .umax => "max" | .bor => "or" | .cas => "compare_exchange"
    .line (letVal d .u s!"atomic_fetch_{fn}_explicit(&{addr}, v{x.id}, memory_order_relaxed)")

private def syntaxMSL : SyntaxProfile where
  literal d t n := letVal d t (if t == .f then s!"as_type<float>({n}u)" else s!"{n}u")
  letVal := letVal
  varVal := varVal
  axis n := ["gid","tid","bid"][n]?.getD "gid"
  length k := s!"len{k}"
  access := access
  barrier := "threadgroup_barrier(mem_flags::mem_threadgroup);"

private def scalarBlock (p : Policy) : Doc :=
  if p.scalars.fields.isEmpty then .empty else
  .scope (s!"struct {paramType p} " ++ "{") (lines (p.scalars.fields.zipIdx.map fun (t,i) =>
    s!"  {scalar (.ofScalar t)} f{i};")) "};"

/-- Device pointers occupy slots 0..B-1, u32 element counts B..2B-1.
    The optional constant scalar block occupies slot 2B.
    Launch exactly the declared number of threads along x. -/
def program (p : Policy) (m : Module) : Doc :=
  let c := Context.mk p (atomicFields m.code)
  let decls := p.buffers.zipIdx.foldr (fun (b,k) t => Doc.seq (record c k b) t) (scalarBlock p)
  let args := p.buffers.zipIdx.map (fun (b,k) => buffer c k b) ++
    (List.range p.buffers.length).map (fun k =>
      s!"  constant uint& len{k} [[buffer({p.buffers.length+k})]],") ++
    (if p.scalars.fields.isEmpty then [] else
      [s!"  constant {paramType p}& {paramName p} [[buffer({Core.GpuScalar.binding p.buffers.length true})]],"]) ++
    ["  uint gid [[thread_position_in_grid]],", "  uint tid [[thread_position_in_threadgroup]],",
     "  uint bid [[threadgroup_position_in_grid]])"]
  let arrays := p.shared.zipIdx.map fun (n,k) => s!"threadgroup uint sh{k}[{n}];"
  .seq (lines ["#include <metal_stdlib>", "using namespace metal;"]) (.seq decls
    (.seq (lines (s!"[[max_total_threads_per_threadgroup({p.threads})]]" ::
      s!"kernel void {entry p}(" :: args))
      (.scope "{" (.seq (lines arrays) (statement syntaxMSL c m.code)) "}")))

def render (p : Policy) (m : Module) := (program p m).render
def parse (p : Policy) (m : Module) := (program p m).parse m

theorem render_parse {p m src out} (h : parse p m src = some out) :
    out = m ∧ src = render p m := Doc.render_parse h

theorem parse_render {p m} (clean : ∀ r ∈ (program p m).rows, 10 ∉ r) :
    parse p m (render p m) = some m := Doc.parse_render m clean

end MallowCert.Metal
