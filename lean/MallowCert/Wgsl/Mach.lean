import MallowCert.Metal.Mach

/-! WebGPU compute profile. Share only the typed witness, scalar expressions,
    structured statement grammar and line decoder with MSL. Resource types,
    bindings, lengths, builtins and atomic operations are WGSL productions. -/
namespace MallowCert.Wgsl
open Spirv ShaderText

private def scalar : Ty → String
  | .u => "u32"
  | .f => "f32"
  | .pred => "bool"

private def member (c : Context) (k j : Nat) (ty : Ty) :=
  if c.atoms.contains (k,j) then "atomic<u32>" else scalar ty

private def buffer (c : Context) (k : Nat) (b : Binding) : Doc :=
  let record := if !b.record then Doc.empty else
    .scope (s!"struct Record{k} " ++ "{") (lines (members b
      (fun j t => s!"  f{j} : {member c k j t},")
      (fun j n => s!"  gap{j} : array<u32, {n}>,"))) "}"
  let t := if b.record then s!"Record{k}" else member c k 0 (b.fields.headD default).ty
  let mode := if b.writable then "read_write" else "read"
  .seq record (.line s!"@group(0) @binding({k}) var<storage, {mode}> b{k} : array<{t}>;")

private def letVal (d : Nat) (t : Ty) (rhs : String) := s!"let v{d} : {scalar t} = {rhs};"
private def varVal (d : Nat) (t : Ty) (rhs : String) := s!"var v{d} : {scalar t} = {rhs};"

private def access (c : Context) (d : Nat) (a : Access) : Doc :=
  let addr := address c a
  let atomic := !a.shared && c.atoms.contains (a.binding,a.field)
  match a.effect with
  | .load => .line (letVal d a.ty (if atomic then s!"atomicLoad(&{addr})" else addr))
  | .store x => .line (if atomic then s!"atomicStore(&{addr}, v{x.id});" else s!"{addr} = v{x.id};")
  | .atomic .cas x y =>
    -- Keep the old value, including on a genuine comparison failure.
    .seq (.line (varVal d .u s!"v{x.id}")) (.scope "loop {" (lines [
      s!"let r{d} = atomicCompareExchangeWeak(&{addr}, v{x.id}, v{y.id});",
      s!"v{d} = r{d}.old_value;",
      s!"if (r{d}.exchanged || v{d} != v{x.id}) " ++ "{ break; }"]) "}")
  | .atomic op x _ =>
    let fn := match op with
      | .add => "atomicAdd" | .umin => "atomicMin" | .umax => "atomicMax"
      | .bor => "atomicOr" | .cas => "atomicCompareExchangeWeak"
    .line (letVal d .u s!"{fn}(&{addr}, v{x.id})")

private def syntaxWGSL : SyntaxProfile where
  literal d t n := letVal d t (if t == .f then s!"bitcast<f32>({n}u)" else s!"{n}u")
  letVal := letVal
  varVal := varVal
  axis n := ["gid.x","tid.x","bid.x"][n]?.getD "gid.x"
  length k := s!"arrayLength(&b{k})"
  access := access
  barrier := "workgroupBarrier();"

private def scalarBlock (p : Policy) : Doc :=
  if p.scalars.fields.isEmpty then .empty else
  let k := Core.GpuScalar.binding p.buffers.length false
  .seq (.scope (s!"struct {paramType p} " ++ "{") (lines (p.scalars.fields.zipIdx.map fun (t,i) =>
    s!"  f{i} : {scalar (.ofScalar t)},")) "}")
    (.line s!"@group(0) @binding({k}) var<uniform> {paramName p} : {paramType p};")

def program (p : Policy) (m : Module) : Doc :=
  let c := Context.mk p (atomicFields m.code)
  let decls := p.buffers.zipIdx.foldr (fun (b,k) t => Doc.seq (buffer c k b) t) (scalarBlock p)
  let arrays := p.shared.zipIdx.map fun (n,k) => s!"var<workgroup> sh{k} : array<u32, {n}>;"
  let header := [s!"@compute @workgroup_size({p.threads}) fn {entry p}(",
    "  @builtin(global_invocation_id) gid : vec3<u32>,",
    "  @builtin(local_invocation_id) tid : vec3<u32>,",
    "  @builtin(workgroup_id) bid : vec3<u32>"]
  .seq decls (.seq (lines (arrays ++ header))
    (.scope ") {" (statement syntaxWGSL c m.code) "}"))

def render (p : Policy) (m : Module) := (program p m).render
def parse (p : Policy) (m : Module) := (program p m).parse m

theorem render_parse {p m src out} (h : parse p m src = some out) :
    out = m ∧ src = render p m := Doc.render_parse h

theorem parse_render {p m} (clean : ∀ r ∈ (program p m).rows, 10 ∉ r) :
    parse p m (render p m) = some m := Doc.parse_render m clean

end MallowCert.Wgsl
