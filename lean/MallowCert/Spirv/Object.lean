import MallowCert.Spirv.Certify

/-! SPP1 and SPC1 consist entirely of little-endian u32s. SPP1, supplied
    separately from the object, fixes the entry, LocalSize, set-zero ABI,
    layout, length dependencies, permissions, shared arrays and scalar fields.
    SPC1 is a compact structured instruction witness with local value names.
    Physical IDs are assigned here, never taken on trust from the witness. -/
namespace MallowCert.Spirv

private structure Cursor where
  words : List Nat
  next : Nat := 512

private abbrev Read := StateT Cursor (Except String)

private def word : Read Nat := do
  let s ← get
  let w::ws := s.words | throw "truncated word stream"
  set { s with words := ws }
  return w

private def require (ok : Bool) (msg : String) : Read Unit := do
  unless ok do throw msg

private def full {α} (tag : Nat) (read : Read α) (bytes : ByteArray) : Except String α := do
  if bytes.size > 32768 then throw "SPIR-V wire size limit"
  let some (w::ws) := unpack bytes.toList | throw "invalid word stream"
  unless w == tag do throw "invalid wire magic"
  let (x,s) ← read.run { words := ws }
  unless s.words.isEmpty do throw "trailing words"
  return x

private def scalarKind : Read Core.GpuScalar.Kind := do
  match ← word with
  | 0 => return .u32
  | 1 => return .f32
  | _ => throw "expected u32 or f32"

private def scalar : Read Ty := Ty.ofScalar <$> scalarKind

private def flag : Read Bool := do
  let w ← word
  require (w ≤ 1) "invalid flag"
  return w == 1

private def readBinding (count : Nat) : Read Binding := do
  let writable ← flag
  let atLeast ← word
  let stride ← word
  let record ← flag
  let n ← word
  require (atLeast < count && stride % 4 == 0 && 0 < n && n ≤ 32) "invalid buffer layout"
  let mut fields := []
  let mut stop := 0
  for _ in [:n] do
    let ty ← scalar
    let off ← word
    require (stop ≤ off && off % 4 == 0 && off+4 ≤ stride) "misaligned or overlapping field"
    fields := Field.mk ty off :: fields
    stop := off+4
  require (record || (n == 1 && stride == 4)) "invalid scalar stride"
  return ⟨stride,fields.reverse,record,writable,atLeast⟩

-- An optional nonempty trailer keeps buffer-only policies byte-identical.
-- Only the independent policy can supply a scalar-to-length requirement.
private def readScalars (count : Nat) : Read Core.GpuScalar.Layout := do
  if (← get).words.isEmpty then return ⟨[],[]⟩
  let n ← word
  require (0 < n && n ≤ 32) "expected 1..32 scalar parameters"
  let fields ← (List.range n).mapM fun _ => scalarKind
  let size ← word
  require (size ≤ count * n) "too many scalar bounds"
  let bounds ← (List.range size).mapM fun _ => do
    let i ← word
    let k ← word
    require (fields[i]? == some .u32 && k < count) "invalid scalar bound"
    pure (i,k)
  return ⟨fields,bounds⟩

private def readPolicy : Read Policy := do
  let size ← word
  require (0 < size && size ≤ 255) "invalid entry length"
  let mut name : Array UInt8 := #[]
  for _ in [:size] do
    let c ← word
    require (c == 95 || (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122))
      "invalid entry name"
    name := name.push c.toUInt8
  let some packed := unpack (name.toList ++ List.replicate (4-size%4) 0) | throw "invalid name"
  let threads ← word
  require (0 < threads && threads ≤ 1024) "invalid LocalSize"
  let count ← word
  require (count ≤ 32) "too many bindings"
  let bs ← (List.range count).mapM fun _ => readBinding count
  let n ← word
  require (n ≤ 32) "too many shared arrays"
  let arrays ← (List.range n).mapM fun _ => word
  require (arrays.sum ≤ 12288 && arrays.all (· > 0)) "invalid workgroup storage"
  return ⟨packed,threads,bs,arrays,← readScalars count⟩

def decodePolicy := full 0x31505053 readPolicy

private abbrev Locals := List (Nat × Value)

private def define (env : Locals) (key : Nat) (v : Value) : Read Locals := do
  require (!(env.any (·.1 == key))) "duplicate SSA definition"
  require (v.cost ≤ 1024) "expression expansion limit"
  return (key,v)::env

private def operand (env : Locals) : Read Value := do
  let id ← word
  let some (_,v) := env.find? (·.1 == id) | throw s!"undefined or out-of-scope SSA value {id}"
  return v

private def typed (env : Locals) (ty : Ty) : Read Value := do
  let v ← operand env
  require (v.ty == ty) "SSA type mismatch"
  return v

private def readBin (ty : Ty) (tag : Nat) : Read Bin := do
  let ops : List (Option Bin) := match ty with
    | .u => [.some .add,.some .sub,.some .mul,.some .band,.some .bor,.some .xor,.some .shl,
             .some .shr,.some .eq,.some .ne,.some .lt,.some .le,.some .gt,.some .ge,.some .udiv]
    | .f => [.some .fadd,.some .fsub,.some .fmul,none,none,none,none,none,.some .feq,
             .some .fne,.some .flt,.some .fle,.some .fgt,.some .fge,.some .fdiv]
    | .pred => []
  let some (some op) := ops[tag]? | throw "invalid typed binary operation"
  return op

private def readAccess (p : Policy) (env : Locals) (d : Nat) : Read (Code × Locals) := do
  let kind ← word
  let key ← word
  let r ← word
  let field ← word
  let idx ← typed env .u
  let sh := decide (32 ≤ r)
  let k := if sh then r-32 else r
  let ty ← if sh then do
      require (k < p.shared.length && field == 0) "invalid workgroup array"
      pure Ty.u
    else do
      let some b := p.buffers[k]? | throw "unknown storage binding"
      let some f := b.fields[field]? | throw "unknown struct member"
      pure f.ty
  let effect ← if kind == 0 then pure Effect.load
    else if kind == 1 then do
      let some (_,v) := env.find? (·.1 == key) | throw "undefined store value"
      require (v.ty == ty) "store type mismatch"
      pure (.store v)
    else do
      require (!sh && ty == .u) "atomics require storage u32"
      let ops : List Atomic := [.add,.umin,.umax,.bor,.cas]
      let some op := ops[kind-2]? | throw "unknown atomic"
      let x ← typed env .u
      let y ← if op == .cas then typed env .u else pure x
      pure (.atomic op x y)
  let out ← if kind == 1 then pure env else define env key { id := d, ty, term := .unknown d }
  return (.access d ⟨sh,k,field,idx,ty,effect⟩,out)

private def simple (p : Policy) (env : Locals) (tag d : Nat) : Read (Code × Locals) := do
  match tag with
  | 1 =>
    let key ← word
    let t ← scalar
    let n ← word
    return (.calc d (.literal t n),← define env key { id := d, ty := t, term := .num n })
  | 2 =>
    let key ← word
    let axis ← word
    let some t := [Term.gid,.tid,.group][axis]? | throw "unknown compute builtin"
    return (.calc d (.builtin axis),← define env key { id := d, ty := .u, term := t })
  | 3 =>
    let key ← word
    let k ← word
    require (k < p.buffers.length) "invalid OpArrayLength binding"
    return (.calc d (.length k),← define env key { id := d, ty := .u, term := .len k })
  | 4 =>
    let key ← word
    let kind ← word
    let x ← operand env
    let y ← typed env x.ty
    let op ← readBin x.ty kind
    let t := if x.ty == .f then Term.unknown d else .bin op x.term y.term
    return (.calc d (.bin op x y), ← define env key ⟨d,op.result,t,x.cost + y.cost + 1⟩)
  | 5 => readAccess p env d
  | 6 => return (.sync d,env)
  | 9 =>
    let key ← word
    return (.done,← define env key (← operand env))
  | 11 =>
    let key ← word
    let i ← word
    let some t := p.scalars.fields[i]? | throw "unknown scalar parameter"
    return (.calc d (.param i t),← define env key { id := d, ty := .ofScalar t, term := .param i })
  | _ => throw "unsupported SPC1 instruction"

-- Every block ends in 0. Selections (7) have two lexical children. Loop
-- (8) carries an induction variable and optionally one scalar accumulator.
-- References outside their dominance scope fail before any code is emitted.
private def block (p : Policy) (env : Locals) : Nat → Read (Code × Locals)
  | 0 => throw "control-flow depth limit"
  | fuel+1 => do
    let tag ← word
    if tag == 0 then return (.done,env)
    let d := (← get).next
    require (d < 16384) "instruction budget exhausted"
    modify fun s => { s with next := d+8 }
    let (head,after_) ← if tag == 7 || tag == 10 then do
        let c ← typed env .pred
        let (x,left) ← block p env fuel
        let (y,right) ← block p env fuel
        -- Each incoming value must dominate its own predecessor. The join
        -- exposes only fresh results, opaque to the safety projection.
        let n ← if tag == 10 then word else pure 0
        require (n ≤ 1024) "too many selection results"
        let mut phis := []
        let mut joined := env
        for _ in [:n] do
          let key ← word
          let a ← operand left
          let b ← typed right a.ty
          require (a.ty != .pred) "expected scalar selection result"
          let id := (← get).next
          require (id < 16384) "instruction budget exhausted"
          modify fun s => {s with next := id+1}
          joined ← define joined key {id, ty := a.ty, term := .unknown id}
          phis := Phi.mk id a b :: phis
        pure (Code.branch d c x y phis.reverse,joined)
      else if tag == 8 then do
        let key ← word
        let lo ← typed env .u
        let hi ← typed env .u
        let loopEnv ← define env key { id := d, ty := .u, term := .unknown d }
        let hasAcc ← flag
        let (inner,acc) ← if hasAcc then do
            let accKey ← word
            let init ← operand env
            require (init.ty != .pred) "expected scalar loop data"
            let more ← define loopEnv accKey { id := d+1, ty := init.ty, term := .unknown (d+1) }
            pure (more,some init)
          else pure (loopEnv,none)
        let (body,back) ← block p inner fuel
        let carry ← acc.mapM fun init => do
          let next ← typed back init.ty
          pure (Carry.mk init next)
        pure (.loop d lo hi carry body,inner)
      else simple p env tag d
    let (tail,out) ← block p after_ fuel
    return (.seq head tail,out)

def decodeCert (p : Policy) := full 0x31435053 do
  let (code,_) ← block p [] 1024
  return Module.mk (← get).next code

/-- The witness gives a typed parse of the *entire* independent binary
    decoder result. Both the raw bytes and the decoded operands are pinned. -/
def checkSpirvObject (policyBytes certBytes spvBytes : ByteArray) : Except String Unit :=
  match decodePolicy policyBytes with
  | .error e => .error ("SPP1: " ++ e)
  | .ok p =>
    match decodeCert p certBytes with
    | .error e => .error ("SPC1: " ++ e)
    | .ok m =>
      if spvBytes.size > 131072 then .error "SPIR-V size limit"
      else if spvBytes.size % 4 ≠ 0 then .error "truncated SPIR-V word stream"
      else if spvBytes.extract 0 4 != ByteArray.mk #[3,2,35,7] then .error "invalid SPIR-V magic"
      else if spvBytes ≠ encode p m then .error "SPIR-V opcode or operand differs from SPC1"
      else if decodeBinary spvBytes ≠ some (m.bound,m.instructions p) then .error "SPIR-V decode"
      else checkKernel p m "zero LocalSize"

theorem spirv_checkObject_races {policy cert spv}
    (ok : checkSpirvObject policy cert spv = .ok ()) :
    ∃ p m, decodePolicy policy = .ok p ∧ decodeCert p cert = .ok m ∧
      spv = encode p m ∧ decodeBinary spv = some (m.bound,m.instructions p) ∧ SafeModule p m ∧ RaceFree p m := by
  unfold checkSpirvObject at ok
  split at ok <;> try contradiction
  rename_i p hp
  split at ok <;> try contradiction
  rename_i m hm
  iterate 5 split at ok <;> try contradiction
  rename_i raw parsed
  have checked := checkKernel_sound ok
  exact ⟨p,m,hp,hm,Classical.byContradiction raw,Classical.byContradiction parsed,checked.1,checked.2.1⟩

theorem spirv_checkObject_defined {policy cert spv}
    (ok : checkSpirvObject policy cert spv = .ok ()) :
    ∃ p m, decodePolicy policy = .ok p ∧ decodeCert p cert = .ok m ∧
      ∀ a (u : Spirv.Input), Spirv.Conforms p a → u.lane < p.threads → Spirv.Defined p a u m.code := by
  unfold checkSpirvObject at ok
  split at ok <;> try contradiction
  rename_i p hp
  split at ok <;> try contradiction
  rename_i m hm
  iterate 5 split at ok <;> try contradiction
  exact ⟨p,m,hp,hm,fun _ _ v lane => checkKernel_defined ok v lane⟩

theorem spirv_checkObject_sound {policy cert spv}
    (ok : checkSpirvObject policy cert spv = .ok ()) :
    ∃ p m, decodePolicy policy = .ok p ∧ decodeCert p cert = .ok m ∧
      spv = encode p m ∧ decodeBinary spv = some (m.bound,m.instructions p) ∧ SafeModule p m := by
  obtain ⟨p,m,hp,hm,bytes,parsed,safe,_⟩ := spirv_checkObject_races ok
  exact ⟨p,m,hp,hm,bytes,parsed,safe⟩

theorem reject_changed_object {policy cert spv other}
    (ok : checkSpirvObject policy cert spv = .ok ()) (diff : other ≠ spv) :
    checkSpirvObject policy cert other ≠ .ok () := by
  intro changed
  obtain ⟨p,m,hp,hm,eq,_⟩ := spirv_checkObject_sound ok
  obtain ⟨q,n,hq,hn,eq',_⟩ := spirv_checkObject_sound changed
  rw [hp] at hq
  cases hq
  rw [hm] at hn
  cases hn
  exact diff (eq'.trans eq.symm)

end MallowCert.Spirv
