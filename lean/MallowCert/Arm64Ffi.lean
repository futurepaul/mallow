import MallowCert.PolicyRequires
import MallowCert.Arm64Object
import MallowCert.WireReader

namespace MallowCert.Arm64

/- Version 1 uses little endian scalars, u16-sized UTF-8 names, and u8
   counts except where indicated. The policy and certificate are separate.
   A6P1: format:u8, entry, stack:u32, slices:[base,count,stride,write],
         bounds:[id,lo:u64,hi:u64,value:u64,mask:u64].
   Bit 3 requests hermetic checks. Bit 4 adds requires predicates.
   Format bits 6, 5 and 7 add independent trailers, in that order.
   Bit 6: one fuel argument register per procedure (0..7, or 255 for none).
   Bit 5: one strict boolean per memory grant, slices then pointers in
   source order within each procedure. Bit 7: the existing u64 privMask
   per procedure. Each trailer visits procedures in declaration order.
   No certificate can set these options.
   A6C1: words:[u32] (u32 count), symbols:[name,public,offset:u32,size:u32],
         cuts:[pc:u32,index,keep:[reg]]. PCs are word indices, symbol offsets
         and sizes are bytes.
   Format 2/3 selects a module policy: procedures with linkage, stack and
   grants (base, count or 255 for ptr, stride:u32, write), stack arguments
   (offset:u32, width), and arrays (u32 count, offset:u32, size:u32).
   A grant byte below 8 is an argument register, and 128+k is the caller
   stack word at byte offset 8k, which the stack arguments must declare.
   Stack arguments ascend without overlap at their natural alignment. ELF
   gives each an eight-byte slot, and Darwin packs them.
   Module data grants (name, size:u32, write) follow the procedures.
   The high bit of the A6C1 count adds the instruction schema fingerprint
   before the words and a section byte to symbols, followed by alignments,
   bss and ro sizes, ro bytes and sorted (pc,kind,symbol) relocation sites
   before the cuts. Tags 4/5 widen the procedure and global counts to u32. Bit 30
   of the extended A6C1 header widens symbol count, relocation symbol
   indices and cut count to u32. Legacy leaf and module wires remain readable. -/

open WireReader PolicyWire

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

private def argLoc (b : Nat) : Option Loc :=
  if b < armArgRegs.toNat then (regs[b]?).map .reg
  else if armStackBase.toNat ≤ b ∧ b < armStackEnd.toNat then
    some (.stack (armWidth64.toNat * (b - armStackBase.toNat)))
  else none

private def countField (wide : Bool) : WireDecode Nat := do
  if wide then return (← u32).toNat else return (← byte).toNat

private def moduleFields (f : Format) (wide : Bool) : WireDecode (Format × Arm64Policy) := do
  let mut targets : List ProcGrant := []
  let mut names : List String := []
  for _ in [:(← countField wide)] do
    let name ← nameField
    guard (!names.contains name)
    names := name :: names
    let visibility ← byte
    guard (visibility ≤ 2)
    let exported := visibility == 1
    let cold := visibility == 2
    let stackBytes := (← u32).toNat
    let mut slices : List Slice := []
    let mut ptrs : List PtrGrant := []
    let mut used : List Loc := []
    for _ in [:(← byte).toNat] do
      let some base := argLoc (← byte).toNat | failure
      guard (!used.contains base)
      used := base :: used
      let aux := (← byte).toNat
      let size := (← u32).toNat
      guard (size > 0)
      let perm ← byte
      if aux == armAbsent.toNat then
        let write ← match perm with
          | flagOff => pure false
          | flagOn => pure true
          | _ => failure
        ptrs := ⟨base,size,write,false⟩ :: ptrs
      else
        let (write, guarded) ← match perm with
          | flagOff => pure (false, false)
          | flagOn => pure (true, false)
          | armGuardedRead => do guard ([1, 2, 4, 8].contains size); pure (false, true)
          | armGuardedWrite => do guard ([1, 2, 4, 8].contains size); pure (true, true)
          | _ => failure
        let some count := argLoc aux | failure
        guard (!used.contains count)
        used := count :: used
        slices := ⟨base,count,size,write,false,guarded⟩ :: slices
    let mut args : List (Nat × Nat) := []
    let mut stop := 0
    for _ in [:(← byte).toNat] do
      let off := (← u32).toNat
      let width ← byte
      guard ([armWidth8, armWidth16, armWidth32, armWidth64].contains width)
      let slot := if f == .elf then armWidth64.toNat else width.toNat
      guard (off % slot == 0 && stop ≤ off)
      guard (f != .elf || width ≥ armWidth32)
      stop := off + slot
      args := (off,width.toNat) :: args
    guard (used.all fun l => match l with | .stack off => args.contains (off,armWidth64.toNat) | _ => true)
    let mut arrays := []
    let count := (← u32).toNat
    guard (count ≤ armMaxArrays.toNat)
    for _ in [:count] do
      let off := (← u32).toNat
      let size := (← u32).toNat
      guard (off % armWidth64.toNat == 0 && size > 0 && off + size ≤ stackBytes)
      arrays := (off,size) :: arrays
    targets := {name,exported,cold,stackBytes,slices,ptrs,args,arrays := arrays.reverse} :: targets
  let mut globals : List DataGrant := []
  for _ in [:(← countField wide)] do
    let name ← nameField
    guard (!names.contains name)
    names := name :: names
    let size := (← u32).toNat
    let write : Bool ← WireField.read
    globals := ⟨name,size,write⟩ :: globals
  let some first := targets.find? (·.exported) | failure
  return (f,{name := first.name, stackBytes := first.stackBytes,targets := targets.reverse,globals})

private def policyBody (tag : UInt8) : WireDecode (Format × Arm64Policy) := do
  if tag == armModuleElf then return ← moduleFields .elf false
  if tag == armModuleMachO then return ← moduleFields .macho false
  if tag == armWideElf then return ← moduleFields .elf true
  if tag == armWideMachO then return ← moduleFields .macho true
  let f ← match tag with
    | armLeafElf => pure Format.elf
    | armLeafMachO => pure Format.macho
    | _ => failure
  let name ← nameField
  let stackBytes := (← u32).toNat
  let mut slices := []
  for _ in [:(← byte).toNat] do
    let base ← regField
    let count ← regField
    let stride := (← byte).toNat
    guard (stride > 0)
    let (write, guarded) ← match ← byte with
      | flagOff => pure (false, false)
      | flagOn => pure (true, false)
      | armGuardedRead => do guard ([1, 2, 4, 8].contains stride); pure (false, true)
      | armGuardedWrite => do guard ([1, 2, 4, 8].contains stride); pure (true, true)
      | _ => failure
    slices := (⟨.reg base,.reg count,stride,write,false,guarded⟩ : Slice) :: slices
  let mut limits : List (Nat × Interval × Tnum) := []
  for _ in [:(← byte).toNat] do
    let id := (← regField).code.toNat
    let iv : Interval := ⟨(← u64).toBitVec,(← u64).toBitVec⟩
    let tn : Tnum := ⟨(← u64).toBitVec,(← u64).toBitVec⟩
    guard (iv.lo ≤ iv.hi && tn.val &&& tn.mask == 0 && !(limits.any (·.1 == id)))
    limits := (id,iv,tn) :: limits
  return (f,{name,stackBytes,slices,bounds := fun i => (limits.lookup i).getD (.full,.unknown)})

private def fuelField (slices : List Slice) (ptrs : List PtrGrant) : WireDecode (Option R) := do
  let id := (← byte).toNat
  if id == armAbsent.toNat then return none
  guard (id < armArgRegs.toNat)
  let some r := regs[id]? | failure
  guard (!slices.any (fun l => l.base == .reg r || l.count == .reg r) &&
         !ptrs.any (fun l => l.base == .reg r))
  return some r

private def volatileFields (slices : List Slice) (ptrs : List PtrGrant) :
    WireDecode (List Slice × List PtrGrant) := do
  -- The body decoder conses each kind of grant in reverse source order.
  let ss ← slices.reverse.mapM fun l => do return {l with volatile := ← WireField.read}
  let ps ← ptrs.reverse.mapM fun l => do return {l with volatile := ← WireField.read}
  return (ss.reverse,ps.reverse)

private def policyFields : WireDecode (Format × Arm64Policy) := do
  guard ((← u32) == armMagic)
  let raw ← byte
  let (f,base) ← policyBody (raw &&& armFormatMask)
  let mut p := {base with hermetic := raw &&& armHermetic != 0}
  if raw &&& armRequires != 0 then
    let targets ← p.targets.mapM fun q => do
      let predicates ← readRequires
      guard (q.exported || predicates.isEmpty)
      return {q with predicates}
    guard (targets.any fun q => !q.predicates.isEmpty)
    p := {p with targets}
  if raw &&& armFuel != 0 then
    if p.targets.isEmpty then
      let some r ← fuelField p.slices p.ptrs | failure
      p := {p with fuelReg := some r}
    else
      let targets ← p.targets.mapM fun q => do
        return {q with fuelReg := ← fuelField q.slices q.ptrs}
      guard (targets.any (·.fuelReg.isSome))
      p := {p with targets}
  if raw &&& armVolatile != 0 then
    let any := fun (ss : List Slice) (ps : List PtrGrant) => ss.any (·.volatile) || ps.any (·.volatile)
    if p.targets.isEmpty then
      let (slices,ptrs) ← volatileFields p.slices p.ptrs
      guard (any slices ptrs)
      p := {p with slices,ptrs}
    else
      let targets ← p.targets.mapM fun q => do
        let (slices,ptrs) ← volatileFields q.slices q.ptrs
        return {q with slices,ptrs}
      guard (targets.any fun q => any q.slices q.ptrs)
      p := {p with targets}
  if raw &&& armConstTime == 0 then return (f,p)
  if p.targets.isEmpty then return (f,{p with constTime := true,privMask := (← u64).toNat})
  -- A module writes one row per procedure. Zero pads an unmarked helper
  -- when a different export has secret parameters. The leaf format above
  -- also supports an explicit all-public CT check.
  let targets ← p.targets.mapM fun q => do
    let mask := (← u64).toNat
    return {q with constTime := mask != 0, privMask := mask}
  return (f,{p with targets})

private def relocated (w : UInt32) (kind : UInt8) (sym : Symbol) : Option Arm64Insn := do
  let target ← match kind with
    | 0 => pure (Relocation.call sym.name)
    | 1 => pure (.page sym.name)
    | 2 => pure (.lo12 sym.name)
    | _ => none
  guard ((kind == 0) == (sym.shndx == 1))
  decodeWithRelocation w (some target)

private def certFields : WireDecode (ObjectSpec × Arm64Cert) := do
  guard ((← u32) == 0x31433641)
  let raw ← u32
  let extended := raw ≥ 0x80000000
  if extended then guard ((← u64) == arm64SchemaFingerprint)
  guard (extended || raw < 0x40000000)
  let wide := raw ≥ 0xc0000000
  let n := (raw &&& 0x3fffffff).toNat
  guard (0 < n && n ≤ 1048576 && 4*n ≤ (← get).remaining)
  let mut words := #[]
  for _ in [:n] do words := words.push (← u32)
  let mut symbols := #[]
  for _ in [:(← countField wide)] do
    let name ← nameField
    let exported : Bool ← WireField.read
    let sh ← if extended then byte else pure 1
    guard (1 ≤ sh && sh ≤ 3)
    symbols := symbols.push (⟨name,exported,sh.toNat,(← u32).toNat,(← u32).toNat⟩ : Symbol)
  let mut roAlign := 1
  let mut bssAlign := 1
  let mut bss := 0
  let mut ro := ByteArray.empty
  let mut sites : Array (Option Arm64Insn) := Array.replicate n none
  if extended then
    roAlign := (← u32).toNat
    bssAlign := (← u32).toNat
    bss := (← u32).toNat
    let len := (← u32).toNat
    let r ← get
    guard (len ≤ r.remaining)
    ro := r.bytes.extract r.pos (r.pos+len)
    set {r with pos := r.pos+len}
    let count := (← u32).toNat
    guard (count ≤ n)
    let mut next := 0
    for _ in [:count] do
      let pc := (← u32).toNat
      guard (next ≤ pc && pc < n)
      next := pc+1
      let kind ← byte
      let some sym := symbols[← countField wide]? | failure
      let some word := words[pc]? | failure
      let some i := relocated word kind sym | failure
      sites := sites.set! pc (some i)
  let mut code := #[]
  for pc in [:n] do
    let some word := words[pc]? | failure
    let some i := sites[pc]!.orElse (fun _ => decodeArm64Word word) | failure
    code := code.push i
  let mut cuts : Arm64Cert := []
  let cutCount ← countField wide
  guard (cutCount ≤ n)
  for _ in [:cutCount] do
    let pc := (← u32).toNat
    let index ← regField
    guard (pc < n && !cuts.any (·.pc == pc))
    let mut keep := []
    for _ in [:(← byte).toNat] do keep := (← regField) :: keep
    cuts := ⟨pc,index,keep⟩ :: cuts
  return ({code,symbols := symbols.toList,ro,roAlign,bssAlign,bss},cuts)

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
      ∀ q ∈ policies p o, ∀ im e, im.code = o.code → MemWF im → Layout im → Entry q im e → Safe im e := by
  unfold checkArm64ObjectStatus at ok
  split at ok
  · rename_i f p o c hp hc
    split at ok
    · rename_i accept
      obtain ⟨_,file,_,safe⟩ := arm64_checkObject_sound accept
      exact ⟨f,p,o,c,hp,hc,file,safe⟩
    · contradiction
  · contradiction

/-- The ABI flags and argument locations come only from A6P1. A6C1
    supplies the decoded words, which must match the actual file. -/
theorem checkArm64ObjectStatus_guarantees {policy cert bytes f p o c}
    (ok : checkArm64ObjectStatus policy cert bytes = 0)
    (hp : decodeArm64Policy policy = some (f,p)) (hc : decodeArm64Cert cert = some (o,c))
    {q} (hq : q ∈ policies p o) {im : Image} {e : State}
    (code : im.code = o.code) (wf : MemWF im) (layout : Layout im) (he : Entry q im e) :
    Arm64ConcurrentSafe im e (q.shared e) ∧
    ∀ r, q.fuelReg = some r → ReturnsWithin im e (((e.read r).toNat + 1) * moduleStepBound q o.code.size) e := by
  simp only [checkArm64ObjectStatus,hp,hc] at ok
  split at ok
  · rename_i accepted
    exact ⟨(arm64_export_safe_concurrent accepted hq code wf layout he).2.2,
      fun _ fuel => (arm64_bounded_export_terminates accepted hq fuel code wf layout he).2.2⟩
  · contradiction

/-- The FFI checks the bitmap in the independent policy and the word
    stream decoded from the certificate against the supplied file. -/
theorem checkArm64ObjectStatus_const_time {policy cert bytes f p o c}
    (ok : checkArm64ObjectStatus policy cert bytes = 0)
    (hp : decodeArm64Policy policy = some (f,p)) (hc : decodeArm64Cert cert = some (o,c))
    {q} (hq : q ∈ policies p o) (ct : q.requiresCT = true) {im : Image} {s t : State}
    (code : im.code = o.code) (wf : MemWF im) (layout : Layout im) (hs : Entry q im s)
    (ht : Entry q im t) (agree : Ct.PublicInputs q im s t) : Ct.Noninterference q im s t := by
  simp only [checkArm64ObjectStatus,hp,hc] at ok
  split at ok
  · rename_i accepted
    exact (arm64_checkObject_const_time_sound accepted hq ct code wf layout hs ht agree).2.2
  · contradiction

@[export mw_lean_explain_arm64_object]
def explainArm64Object (policy cert object : ByteArray) : String := Id.run do
  let some (f,p) := decodeArm64Policy policy | return "arm64 policy decode: malformed A6P1"
  let some (o,c) := decodeArm64Cert cert | do
    if cert.extract 0 4 != "A6C1".toUTF8 then return "arm64 wire decode: malformed A6C1 header"
    if let some (n,r) := WireReader.u32.run ⟨cert,4⟩ then
      let mut reader := r
      if n ≥ 0x80000000 then
        let some (schema,next) := WireReader.u64.run r | return "arm64 wire decode: truncated A6C1 header"
        if schema != arm64SchemaFingerprint then return "arm64 wire decode: A6C1 instruction schema mismatch"
        reader := next
      for pc in [:min (n &&& 0x3fffffff).toNat 1048576] do
        let some (w,next) := WireReader.u32.run reader | break
        if (decodeArm64Word w).isNone && w != 0x94000000 && w &&& 0xffffffe0 != 0x90000000 then
          return s!"arm64 A6C1 proc '{p.name}', PC {pc}: unsupported instruction word {w}"
        reader := next
    return s!"arm64 wire decode: malformed A6C1 for '{p.name}'"
  if !entrySymbol p o then return s!"arm64 entry mismatch: symbols or ABI for '{p.name}'"
  if !verifyObject f o object then
    let some bytes := canonical f o | return "arm64 object: invalid symbol or section layout"
    for i in [:max bytes.size object.size] do
      if bytes[i]? != object[i]? then return s!"arm64 object '{p.name}' differs at byte {i}"
    return "arm64 object parse or instruction correspondence failed"
  for p in policies p o do
    if !checkArm64ModuleFuel p o.code then return s!"arm64 proc '{p.name}': bounded fuel check failed"
    if (Guards.guardEnd p o.code).isNone then return s!"arm64 proc '{p.name}': invalid requires guard"
    if !checkEntry p o.code then return s!"arm64 proc '{p.name}': missing array zero initialization"
    let p := safetyPolicy p
    if checkProc p c o.code then continue
    if p.requiresCT && !checkArm64ConstTime p o.code (inferGraph p c o.code) then
      return s!"arm64 proc '{p.name}': constant-time flow or spill erasure not proven"
    let g := inferGraph p c o.code
    for n in g.pcs.flatMap (fun pc => (states g pc).map fun f => (pc,f.1)) do
      let loc := s!"arm64 proc '{p.name}', PC {n.1}"
      let some i := o.code[n.1]? | return loc ++ ": control flow outside code"
      if ¬ Backed n.2 p.cold then return loc ++ ": callee-saved register not backed up"
      let some next := inspect p o.code n | do
        let op := (((reprStr i).replace "MallowCert.Arm64.Arm64Insn." "").takeWhile (fun c : Char => !c.isWhitespace)).toString
        let reason := match i with
          | .ret => "unbalanced stack or callee-saved registers"
          | .mem .. | .memF .. | .ldrQ .. | .strQ .. => "memory bounds, initialization or permission not proven"
          | .brk _ => "view separation or guard operand not proven"
          | .bl .. => "invalid call target, stack budget or overlapping memory grants"
          | .alu .udiv .. | .alu .sdiv .. => "division guard not proven"
          | .stp .. | .ldp .. | .addImm .. => "stack budget, alignment or register preservation failed"
          | _ => "invalid control flow or register transfer"
        return s!"{loc} ({op}): {reason}"
      if !next.all (covers g) then return loc ++ ": successor missing from inferred graph"
  return s!"arm64 proc '{p.name}': entry invariant missing"

end MallowCert.Arm64
