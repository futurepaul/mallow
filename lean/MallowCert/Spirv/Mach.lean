import MallowCert.Core.GpuScalar

/-! Canonical Vulkan compute profile. Words are unsigned and little endian.
    The certificate is a typed decoding witness. The decoder must consume
    *every* instruction and match all operands, including labels and decorations.
    No embedded assembler, extra entry points, pointer casts or extension ops. -/
namespace MallowCert.Spirv

def magic := 0x07230203
def version := 0x00010300

def pack (n : Nat) : List UInt8 :=
  [n.toUInt8, (n / 256).toUInt8, (n / 65536).toUInt8, (n / 16777216).toUInt8]

def unpack : List UInt8 → Option (List Nat)
  | [] => some []
  | a::b::c::d::xs => do
    return (a.toNat + 256*b.toNat + 65536*c.toNat + 16777216*d.toNat) :: (← unpack xs)
  | _ => none

theorem unpack_pack (xs : List Nat) (h : ∀ n ∈ xs, n < 2^32) :
    unpack (xs.flatMap pack) = some xs := by
  induction xs with
  | nil => rfl
  | cons n ns ih =>
    have hn := h n (by simp)
    simp [pack, unpack, ih (fun i hi => h i (by simp [hi])), Nat.toUInt8]
    omega

structure Inst where
  op : Nat
  args : List Nat
  deriving DecidableEq, BEq, Repr

def Inst.words (i : Inst) := ((i.args.length+1)*65536+i.op) :: i.args

def readInst : List Nat → Option (Inst × List Nat)
  | [] => none
  | w :: xs =>
    let n := w / 65536
    if n > 0 ∧ n ≤ xs.length+1 then some (⟨w%65536,xs.take (n-1)⟩,xs.drop (n-1))
    else none

theorem readInst_words (i : Inst) (rest : List Nat) (h : i.op < 65536) :
    readInst (i.words ++ rest) = some (i,rest) := by
  have div : ((i.args.length+1)*65536+i.op)/65536 = i.args.length+1 := by omega
  have rem : ((i.args.length+1)*65536+i.op)%65536 = i.op := by omega
  simp [Inst.words, readInst, div, rem]

def decodeStream : Nat → List Nat → Option (List Inst)
  | _, [] => some []
  | 0, _::_ => none
  | n+1, w::ws => do
    let (i,rest) ← readInst (w::ws)
    return i :: (← decodeStream n rest)

theorem decodeStream_words (xs : List Inst) (h : ∀ i ∈ xs, i.op < 65536)
    (n : Nat) (enough : xs.length ≤ n) :
    decodeStream n (xs.flatMap Inst.words) = some xs := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons i is ih =>
    cases n with
    | zero => simp at enough
    | succ n =>
      rw [List.flatMap_cons]
      have eq := readInst_words i (is.flatMap Inst.words) (h i (by simp))
      simp only [Inst.words, List.cons_append] at eq ⊢
      rw [decodeStream, eq]
      simp [ih (fun j hj => h j (by simp [hj])) n (by simpa using enough)]

def header (bound : Nat) := [magic,version,0,bound,0]

/-- Validate binary grammar before matching SSA IDs and types against the
    witness. In particular, a word-count change cannot smuggle in an extra
    operand or silently turn a memory instruction into a different form. -/
def Inst.inProfile (i : Inst) : Bool :=
  match i.op, i.args with
  | 17, [1] | 14, [0,1] | 15, 5::_::_::_::_::_::_
  | 16, [_,17,_,1,1] | 71, [_,2] | 71, [_,24]
  | 71, [_,6,_] | 71, [_,11,_] | 71, [_,33,_] | 71, [_,34,_]
  | 72, [_,_,35,_] | 19, [_] | 20, [_] | 21, [_,32,0] | 22, [_,32]
  | 23, [_,_,3] | 28, [_,_,_] | 29, [_,_] | 30, _::_::_ | 32, [_,_,_]
  | 33, [_,_] | 43, [_,_,_] | 54, [_,_,0,_] | 56, [] | 59, [_,_,_]
  | 61, [_,_,_] | 62, [_,_] | 65, [_,_,_,_] | 65, [_,_,_,_,_]
  | 65, [_,_,_,_,_,_] | 68, [_,_,_,0] | 81, [_,_,_,0]
  | 224, [_,_,_] | 230, [_,_,_,_,_,_,_,_] | 245, [_,_,_,_,_,_]
  | 246, [_,_,0] | 247, [_,0] | 248, [_] | 249, [_] | 250, [_,_,_] | 253, [] => true
  | op, [_,_,_,_,_,_] => [234,237,239,241].contains op
  | op, [_,_,_,_] => [128,129,130,131,132,133,134,136,170,171,172,174,176,178,
      180,183,184,186,188,190,194,196,197,198,199].contains op
  | _, _ => false

def decodeBinary (bytes : ByteArray) : Option (Nat × List Inst) := do
  let m::v::0::b::0::ws ← unpack bytes.data.toList | none
  guard (m == magic && v == version && 0 < b && b ≤ 65536)
  let is ← decodeStream ws.length ws
  guard (is.all Inst.inProfile)
  return (b,is)

theorem decoder_header {bytes bound is} (ok : decodeBinary bytes = some (bound,is)) :
    ∃ ws, unpack bytes.data.toList = some (header bound ++ ws) ∧
      decodeStream ws.length ws = some is ∧ ∀ i ∈ is, i.inProfile := by
  unfold decodeBinary at ok
  simp [Option.bind_eq_some_iff] at ok
  obtain ⟨ws,raw,rest⟩ := ok
  split at rest
  · simp [Option.bind_eq_some_iff] at rest
    obtain ⟨⟨_,g⟩,is,dec,⟨_,gi⟩,rfl,rfl⟩ := rest
    unfold guard at g
    split at g
    · rename_i h
      obtain ⟨⟨⟨rfl,rfl⟩,_⟩,_⟩ := h
      refine ⟨_,raw,dec,?_⟩
      unfold guard at gi
      split at gi <;> first | assumption | contradiction
    · contradiction
  · contradiction

inductive Ty where
  | u | f | pred
  deriving DecidableEq, BEq, Inhabited, Repr

def Ty.ofScalar : Core.GpuScalar.Kind → Ty | .u32 => .u | .f32 => .f

def Ty.id : Ty → Nat | .u => 2 | .f => 3 | .pred => 4
def Ty.ptr : Ty → Nat | .u => 11 | .f => 12 | .pred => 0

structure Field where
  ty : Ty
  offset : Nat
  deriving Inhabited

structure Binding where
  stride : Nat
  fields : List Field
  record : Bool
  writable : Bool
  atLeast : Nat
  deriving Inhabited

structure Policy where
  name : List Nat
  threads : Nat
  buffers : List Binding
  shared : List Nat
  scalars : Core.GpuScalar.Layout

inductive Bin where
  | add | sub | mul | udiv | band | bor | xor | shl | shr | eq | ne | lt | le | gt | ge
  | fadd | fsub | fmul | fdiv | feq | fne | flt | fle | fgt | fge
  deriving DecidableEq, BEq, Repr

def Bin.opcode : Bin → Nat
  | .add => 128 | .sub => 130 | .mul => 132 | .udiv => 134 | .band => 199 | .bor => 197 | .xor => 198
  | .shl => 196 | .shr => 194 | .eq => 170 | .ne => 171 | .lt => 176 | .le => 178
  | .gt => 172 | .ge => 174 | .fadd => 129 | .fsub => 131 | .fmul => 133 | .fdiv => 136
  | .feq => 180 | .fne => 183 | .flt => 184 | .fle => 188 | .fgt => 186 | .fge => 190

def Bin.result (op : Bin) : Ty :=
  if 170 ≤ op.opcode && op.opcode ≤ 191 then .pred
  else if [.fadd,.fsub,.fmul,.fdiv].contains op then .f else .u

/-- SSA operands keep their defining expression. Reads (including the old
    value returned by an atomic), float results and loop-carried data range
    independently over all words at every dynamic instance. -/
inductive Term where
  | num (n : Nat)
  | gid | tid | group
  | len (binding : Nat)
  | param (slot : Nat)
  | unknown (id : Nat)
  | bin (op : Bin) (x y : Term)
  deriving DecidableEq, BEq, Repr, Inhabited

structure Value where
  id : Nat
  ty : Ty
  term : Term
  cost : Nat := 1
  deriving Inhabited

inductive Atomic where
  | add | umin | umax | bor | cas
  deriving BEq, Repr

def Atomic.opcode : Atomic → Nat
  | .add => 234 | .umin => 237 | .umax => 239 | .bor => 241 | .cas => 230

inductive Effect where
  | load
  | store (v : Value)
  | atomic (op : Atomic) (x y : Value)

def Effect.writes : Effect → Bool | .load => false | _ => true

structure Access where
  shared : Bool
  binding : Nat
  field : Nat
  index : Value
  ty : Ty
  effect : Effect

inductive Calc where
  | literal (ty : Ty) (n : Nat)
  | builtin (axis : Nat)
  | length (binding : Nat)
  | param (slot : Nat) (kind : Core.GpuScalar.Kind)
  | bin (op : Bin) (x y : Value)

structure Phi where
  id : Nat
  yes : Value
  no : Value

structure Carry where
  initial : Value
  next : Value

/-- One compute entry, structured by construction. A loop has one unsigned
    induction phi, an optional data phi and a unique unit-step back edge. -/
inductive Code where
  | done
  | seq (a b : Code)
  | calc (d : Nat) (rhs : Calc)
  | access (d : Nat) (a : Access)
  | sync (d : Nat)
  | branch (d : Nat) (cond : Value) (yes no : Code) (phis : List Phi)
  | loop (d : Nat) (start bound : Value) (acc : Option Carry) (body : Code)

def bufId (k : Nat) := 64 + k*8
def sharedId (k : Nat) := 320 + k*4

private def decorate (k : Nat) (b : Binding) : List Inst :=
  let v := bufId k
  [⟨71,[v,34,0]⟩,⟨71,[v,33,k]⟩,⟨71,[v+1,6,b.stride]⟩,⟨71,[v+2,2]⟩,⟨72,[v+2,0,35,0]⟩] ++
  (if b.writable then [] else [⟨71,[v,24]⟩]) ++
  (if b.record then b.fields.zipIdx.map fun (f,j) => ⟨72,[v+4,j,35,f.offset]⟩ else [])

private def bufferDecl (k : Nat) (b : Binding) : List Inst :=
  let v := bufId k
  let elem := if b.record then v+4 else (b.fields.headD default).ty.id
  (if b.record then [⟨30,(v+4) :: b.fields.map (·.ty.id)⟩] else []) ++
  [⟨29,[v+1,elem]⟩,⟨30,[v+2,v+1]⟩,⟨32,[v+3,12,v+2]⟩,⟨59,[v+3,v,12]⟩]

private def sharedDecl (k n : Nat) : List Inst :=
  let v := sharedId k
  [⟨43,[2,v+1,n]⟩,⟨28,[v+2,2,v+1]⟩,⟨32,[v+3,4,v+2]⟩,⟨59,[v+3,v,4]⟩]

-- IDs 20..24 are the Block struct, Uniform block pointer, variable and
-- two Uniform member pointer types. IDs 32..63 are constant field indices.
private def scalarDecorations (p : Policy) : List Inst :=
  if p.scalars.fields.isEmpty then [] else
  [⟨71,[20,2]⟩,⟨71,[22,34,0]⟩,⟨71,[22,33,Core.GpuScalar.binding p.buffers.length false]⟩] ++
  p.scalars.fields.zipIdx.map fun (_,i) => ⟨72,[20,i,35,Core.GpuScalar.offset i]⟩

private def scalarDecl (p : Policy) : List Inst :=
  if p.scalars.fields.isEmpty then [] else
  [⟨30,20 :: p.scalars.fields.map (fun t => (Ty.ofScalar t).id)⟩,
   ⟨32,[21,2,20]⟩,⟨32,[23,2,2]⟩,⟨32,[24,2,3]⟩,⟨59,[21,22,2]⟩]

/-- Shader, Logical/GLSL450, GLCompute, LocalSize. Only Input variables
    occur in the SPIR-V 1.3 entry interface. Set zero in source ABI order. -/
def preludeRows (p : Policy) : List Inst :=
  [⟨17,[1]⟩,⟨14,[0,1]⟩,⟨15,[5,18] ++ p.name ++ [8,9,10]⟩,⟨16,[18,17,p.threads,1,1]⟩,
   ⟨71,[8,11,28]⟩,⟨71,[9,11,27]⟩,⟨71,[10,11,26]⟩] ++
  p.buffers.zipIdx.flatMap (fun (b,k) => decorate k b) ++ scalarDecorations p ++
  [⟨19,[1]⟩,⟨21,[2,32,0]⟩,⟨22,[3,32]⟩,⟨20,[4]⟩,⟨33,[5,1]⟩,⟨23,[6,2,3]⟩,
   ⟨32,[7,1,6]⟩,⟨32,[11,12,2]⟩,⟨32,[12,12,3]⟩,⟨32,[13,4,2]⟩,
   ⟨59,[7,8,1]⟩,⟨59,[7,9,1]⟩,⟨59,[7,10,1]⟩,⟨43,[2,14,264]⟩] ++
  (List.range 32).map (fun i => ⟨43,[2,32+i,i]⟩) ++
  p.buffers.zipIdx.flatMap (fun (b,k) => bufferDecl k b) ++ scalarDecl p ++
  p.shared.zipIdx.flatMap (fun (n,k) => sharedDecl k n)

def Access.rows (p : Policy) (d : Nat) (a : Access) : List Inst :=
  let indices := if a.shared then [13,d+1,sharedId a.binding,a.index.id]
    else [a.ty.ptr,d+1,bufId a.binding,32,a.index.id] ++
      if (p.buffers[a.binding]?.getD default).record then [32+a.field] else []
  let op : Inst := match a.effect with
    | .load => ⟨61,[a.ty.id,d,d+1]⟩
    | .store v => ⟨62,[d+1,v.id]⟩
    | .atomic kind x y =>
      -- Device scope, relaxed. CompareExchange takes value before comparator.
      ⟨kind.opcode,[2,d,d+1,33,32] ++ if kind == .cas then [32,y.id,x.id] else [x.id]⟩
  [⟨65,indices⟩,op]

def Code.constants : Code → List Inst
  | .seq a b | .branch _ _ a b _ => a.constants ++ b.constants
  | .loop _ _ _ _ body => body.constants
  | .calc d (.literal t n) => [⟨43,[t.id,d,n]⟩]
  | _ => []

/-- The second component is the actual predecessor label for the next phi. -/
def Code.rows (p : Policy) (prev : Nat) : Code → List Inst × Nat
  | .done | .calc _ (.literal ..) => ([],prev)
  | .calc d (.builtin n) => ([⟨61,[6,d+1,8+n]⟩,⟨81,[2,d,d+1,0]⟩],prev)
  | .calc d (.param i t) =>
    let ptr := if t == .u32 then 23 else 24
    ([⟨65,[ptr,d+1,22,32+i]⟩,⟨61,[(Ty.ofScalar t).id,d,d+1]⟩],prev)
  | .calc d (.length k) => ([⟨68,[2,d,bufId k,0]⟩],prev)
  | .calc d (.bin op x y) => ([⟨op.opcode,[op.result.id,d,x.id,y.id]⟩],prev)
  | .access d a => (a.rows p d,prev)
  | .sync _ => ([⟨224,[34,34,14]⟩],prev)
  | .seq a b =>
    let (xs,mid) := a.rows p prev
    let (ys,last) := b.rows p mid
    (xs ++ ys,last)
  | .branch d c a b phis =>
    let (xs,l) := a.rows p d
    let (ys,r) := b.rows p (d+1)
    ([⟨247,[d+2,0]⟩,⟨250,[c.id,d,d+1]⟩,⟨248,[d]⟩] ++ xs ++
     [⟨249,[d+2]⟩,⟨248,[d+1]⟩] ++ ys ++ [⟨249,[d+2]⟩,⟨248,[d+2]⟩] ++
     phis.map (fun f => ⟨245,[f.yes.ty.id,f.id,f.yes.id,l,f.no.id,r]⟩),d+2)
  | .loop d start bound acc body =>
    let phi := match acc with
      | none => []
      | some a => [Inst.mk 245 [a.initial.ty.id,d+1,a.initial.id,prev,a.next.id,d+4]]
    ([⟨249,[d+2]⟩,⟨248,[d+2]⟩,⟨245,[2,d,start.id,prev,d+6,d+4]⟩] ++ phi ++
     [⟨176,[4,d+7,d,bound.id]⟩,⟨246,[d+5,d+4,0]⟩,⟨250,[d+7,d+3,d+5]⟩,⟨248,[d+3]⟩] ++
     (body.rows p (d+3)).1 ++ [⟨249,[d+4]⟩,⟨248,[d+4]⟩,⟨128,[2,d+6,d,33]⟩,
     ⟨249,[d+2]⟩,⟨248,[d+5]⟩],d+5)

structure Module where
  bound : Nat
  code : Code

def Module.instructions (p : Policy) (m : Module) : List Inst :=
  preludeRows p ++ m.code.constants ++ [⟨54,[1,18,0,5]⟩,⟨248,[19]⟩] ++
  (m.code.rows p 19).1 ++ [⟨253,[]⟩,⟨56,[]⟩]

def binary (bound : Nat) (is : List Inst) : ByteArray :=
  ⟨((header bound ++ is.flatMap Inst.words).flatMap pack).toArray⟩

def encode (p : Policy) (m : Module) := binary m.bound (m.instructions p)

theorem binary_roundtrip {bound : Nat} {is : List Inst}
    (lo : 0 < bound) (hi : bound ≤ 65536)
    (profile : is.all Inst.inProfile) (ops : ∀ i ∈ is, i.op < 65536)
    (fit : ∀ w ∈ is.flatMap Inst.words, w < 2^32) :
    decodeBinary (binary bound is) = some (bound,is) := by
  have hw : ∀ w ∈ header bound ++ is.flatMap Inst.words, w < 2^32 := by
    intro w h
    rcases List.mem_append.mp h with he | he
    · simp [header,magic,version] at he; omega
    · exact fit w he
  have size : is.length ≤ (is.flatMap Inst.words).length := by
    clear ops profile fit hw
    induction is with
    | nil => exact Nat.le_refl _
    | cons i is ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Inst.words] at *
      omega
  unfold decodeBinary binary
  simp only [unpack_pack _ hw]
  simp [-List.length_flatMap,-List.all_eq_true,header,lo,hi,decodeStream_words is ops _ size,profile,guard]

end MallowCert.Spirv
