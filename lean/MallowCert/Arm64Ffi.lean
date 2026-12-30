import MallowCert.Arm64Object
import MallowCert.WireReader

namespace MallowCert.Arm64

private def vecRegs : List Arm64VReg :=
  [.v0,.v1,.v2,.v3,.v4,.v5,.v6,.v7,.v8,.v9,.v10,.v11,.v12,.v13,.v14,.v15,
   .v16,.v17,.v18,.v19,.v20,.v21,.v22,.v23,.v24,.v25,.v26,.v27,.v28,.v29,.v30,.v31]

private def conds : List Arm64Cond :=
  [.eq,.ne,.hs,.lo,.mi,.pl,.vs,.vc,.hi,.ls,.ge,.lt,.gt,.le]

/-- Reuse the encoder as the final opcode and reserved-bit check. The
    register-31 interpretation is specific to each candidate. No fallback
    for unknown words or relocation placeholders. -/
def decodeArm64Word (word : UInt32) : Option Arm64Insn := Id.run do
  let bits := fun (start : Nat) => word.toNat >>> start
  let g := fun (start : Nat) => (regs[(bits start) % 32]?).getD .xzr
  let x := fun (start : Nat) => if g start == .sp then Arm64Reg.xzr else g start
  let v := fun (start : Nat) => (vecRegs[(bits start) % 32]?).getD .v0
  let cc := fun (i : Nat) => (conds[i%16]?).getD .eq
  let w := if bits 31 == 1 then Arm64Width.w64 else .w32
  let d := x 0
  let n := x 5
  let m := x 16
  let imm := BitVec.ofNat 12 (bits 10)
  let off := Offset.scaled imm
  let delta := BitVec.ofNat 19 (bits 5)
  -- Prefer MOV over ORR with XZR and ADD over its shifted-by-zero
  -- alias so the abstract transfer keeps the most precise facts.
  let basic : List Arm64Insn := [
    .ret, .stp d (x 10), .ldp d (x 10), .mov w d m,
    .movz w d (bits 5).toUInt16 (BitVec.ofNat 2 (bits 21)),
    .cmp w n m, .cmpImm w (g 5) imm, .csel w d n m (cc (bits 12)),
    .cset w d (cc (bits 12 ^^^ 1)), .alu .add w d n m, .addShift w d n m (BitVec.ofNat 6 (bits 10)),
    .addImm true w (g 0) (g 5) imm, .addImm false w (g 0) (g 5) imm,
    .b (BitVec.ofNat 26 word.toNat), .bCond (cc word.toNat) delta,
    .cbz w d delta, .cbnz w d delta, .ldrQ (v 0) (g 5) off, .strQ (v 0) (g 5) off]
  let alu := [Alu.sub,.and,.orr,.eor,.mul,.udiv,.sdiv,.lsl,.lsr,.asr]
  let ext := [Ext.uxtb,.uxth,.sxtb,.sxth,.sxtw]
  let mem := [Access.ldr .w64,.ldr .w32,.str .w64,.str .w32,.ldrb,.strb,.ldrh,.strh,.ldrsb,.ldrsh,.ldrsw]
  let neon := [Neon.add16b,.add4s,.fadd4s,.fmin4s,.fmax4s,.fmul4s,.fmla4s]
  let candidates := basic ++ alu.map (fun op => .alu op w d n m) ++
    ext.map (fun op => .extend op d n) ++ mem.map (fun op => .mem op d (g 5) off) ++
    neon.map (fun op => .neon op (v 0) (v 5) (v 16))
  return candidates.find? fun i => encodeArm64 i == word && i.valid

/- Version 1 uses little endian scalars, u16-sized UTF-8 names, and u8
   counts except where indicated. The policy and certificate are separate.
   A6P1: format:u8, entry, stack:u32, slices:[base,count,stride,write],
         bounds:[id,lo:u64,hi:u64,value:u64,mask:u64].
   A6C1: words:[u32] (u32 count), symbols:[name,public,offset:u32,size:u32],
         cuts:[pc:u32,index,keep:[reg]]. PCs are word indices, symbol offsets
         and sizes are bytes. This wire subset accepts text-only leaf objects
   with one exported entry at byte zero and at most 4096 instructions. -/

open WireReader

private def nameField : WireDecode String := do
  let len := (← u16).toNat
  let r ← get
  guard (0 < len && len ≤ r.remaining)
  let some name := String.fromUTF8? (r.bytes.extract r.pos (r.pos+len)) | failure
  guard (!name.contains '\x00')
  set {r with pos := r.pos+len}
  return name

private def regField : WireDecode R := do
  let id := (← byte).toNat
  guard (id < 31)
  let some r := regs[id]? | failure
  return r

private def policyFields : WireDecode (Format × Arm64Policy) := do
  guard ((← u32) == 0x31503641)
  let f ← match ← byte with
    | 0 => pure Format.elf
    | 1 => pure Format.macho
    | _ => failure
  let name ← nameField
  let stackBytes := (← u32).toNat
  let mut slices := []
  for _ in [:(← byte).toNat] do
    let base ← regField
    let count ← regField
    let stride := (← byte).toNat
    guard (stride > 0)
    let write : Bool ← WireField.read
    slices := (⟨base,count,stride,write⟩ : Slice) :: slices
  let mut limits : List (Nat × Interval × Tnum) := []
  for _ in [:(← byte).toNat] do
    let id := (← regField).entryId
    let iv : Interval := ⟨(← u64).toBitVec,(← u64).toBitVec⟩
    let tn : Tnum := ⟨(← u64).toBitVec,(← u64).toBitVec⟩
    guard (iv.lo ≤ iv.hi && tn.val &&& tn.mask == 0 && !(limits.any (·.1 == id)))
    limits := (id,iv,tn) :: limits
  return (f,{name,stackBytes,slices,bounds := fun i => (limits.lookup i).getD (.full,.unknown)})

private def certFields : WireDecode (ObjectSpec × Arm64Cert) := do
  guard ((← u32) == 0x31433641)
  let n := (← u32).toNat
  guard (0 < n && n ≤ 4096 && 4*n ≤ (← get).remaining)
  let mut code := #[]
  for _ in [:n] do
    let some i := decodeArm64Word (← u32) | failure
    code := code.push i
  let mut symbols := []
  for _ in [:(← byte).toNat] do
    let name ← nameField
    let exported : Bool ← WireField.read
    symbols := (⟨name,exported,1,(← u32).toNat,(← u32).toNat⟩ : Symbol) :: symbols
  let mut cuts : Arm64Cert := []
  for _ in [:(← byte).toNat] do
    let pc := (← u32).toNat
    let index ← regField
    guard (pc < n && !cuts.any (·.pc == pc))
    let mut keep := []
    for _ in [:(← byte).toNat] do keep := (← regField) :: keep
    cuts := ⟨pc,index,keep⟩ :: cuts
  return ({code,symbols := symbols.reverse},cuts)

private def exactDecode (reader : WireDecode α) (bytes : ByteArray) : Option α := do
  let (a,r) ← reader.run ⟨bytes,0⟩
  guard (r.pos == bytes.size)
  return a

def decodeArm64Policy := exactDecode policyFields
def decodeArm64Cert := exactDecode certFields

/-- ABI status: 0 accepted, 1 rejected, 2 malformed policy or certificate. -/
@[export mw_lean_check_arm64_object]
def checkArm64ObjectStatus (policy cert object : ByteArray) : UInt32 :=
  match decodeArm64Policy policy, decodeArm64Cert cert with
  | some (f,p), some (o,c) => if arm64_checkObject f p c o object then 0 else 1
  | _, _ => 2

theorem checkArm64ObjectStatus_sound {policy cert bytes}
    (ok : checkArm64ObjectStatus policy cert bytes = 0) :
    ∃ f p o c, decodeArm64Policy policy = some (f,p) ∧ decodeArm64Cert cert = some (o,c) ∧
      canonical f o = some bytes ∧
      ∀ im e, im.code = o.code → MemWF im → Layout im → Entry p im e → Safe im e := by
  unfold checkArm64ObjectStatus at ok
  split at ok
  · rename_i f p o c hp hc
    split at ok
    · rename_i accept
      obtain ⟨_,file,_,safe⟩ := arm64_checkObject_sound accept
      exact ⟨f,p,o,c,hp,hc,file,safe⟩
    · contradiction
  · contradiction

@[export mw_lean_explain_arm64_object]
def explainArm64Object (policy cert object : ByteArray) : String := Id.run do
  let some (f,p) := decodeArm64Policy policy | return "arm64 policy decode: malformed A6P1"
  let some (o,c) := decodeArm64Cert cert | do
    if cert.extract 0 4 != "A6C1".toUTF8 then return "arm64 wire decode: malformed A6C1 header"
    if let some (n,r) := WireReader.u32.run ⟨cert,4⟩ then
      let mut reader := r
      for pc in [:min n.toNat 4096] do
        let some (w,next) := WireReader.u32.run reader | break
        if (decodeArm64Word w).isNone then
          return s!"arm64 A6C1 proc '{p.name}', PC {pc}: unsupported instruction word {w}"
        reader := next
    return s!"arm64 wire decode: malformed A6C1 for '{p.name}'"
  if !entrySymbol p o then return s!"arm64 entry mismatch: expected sole export '{p.name}' at byte 0"
  if !verifyObject f o object then
    let some bytes := canonical f o | return "arm64 object: invalid symbol or section layout"
    for i in [:max bytes.size object.size] do
      if bytes[i]? != object[i]? then return s!"arm64 object '{p.name}' differs at byte {i}"
    return "arm64 object parse or instruction correspondence failed"
  let g := inferGraph p c o.code (8 * o.code.size + 1) [] [node c 0 {}]
  for n in g.reverse do
    let loc := s!"arm64 proc '{p.name}', PC {n.1}"
    let some i := o.code[n.1]? | return loc ++ ": control flow outside code"
    if ¬ Backed n.2 then return loc ++ ": callee-saved register not backed up"
    let some next := inspect p c o.code n | do
      let op := (((reprStr i).replace "MallowCert.Arm64.Arm64Insn." "").takeWhile (fun c : Char => !c.isWhitespace)).toString
      let reason := match i with
        | .ret => "unbalanced stack or callee-saved registers"
        | .mem .. | .ldrQ .. | .strQ .. => "memory bounds or permission not proven"
        | .alu .udiv .. | .alu .sdiv .. => "division guard not proven"
        | .stp .. | .ldp .. | .addImm .. => "stack budget, alignment or register preservation failed"
        | _ => "invalid control flow or register transfer"
      return s!"{loc} ({op}): {reason}"
    if !next.all (fun k => decide (k ∈ g)) then return loc ++ ": successor missing from inferred graph"
  return s!"arm64 proc '{p.name}': entry invariant missing"

end MallowCert.Arm64
