import MallowCert.Arm64Object
import MallowCert.WireReader

namespace MallowCert.Arm64

private def conds : List Arm64Cond :=
  [.eq,.ne,.hs,.lo,.mi,.pl,.vs,.vc,.hi,.ls,.ge,.lt,.gt,.le]

/-- Reuse the encoder as the final opcode and reserved-bit check. The
    register-31 interpretation is specific to each candidate. No fallback
    for unknown words or relocation placeholders. -/
private def decodeBase (word : UInt32) : Option Arm64Insn := Id.run do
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
  let index := Offset.index m (bits 12 % 2 == 1)
  let delta := BitVec.ofNat 19 (bits 5)
  let shift := fun (op : Alu) (k : Nat) => Arm64Insn.shiftImm op w d n (BitVec.ofNat 6 k)
  -- Prefer MOV over ORR with XZR and ADD over its shifted-by-zero
  -- alias so the abstract transfer keeps the most precise facts.
  let basic : List Arm64Insn := [
    .ret, .stp d (x 10), .ldp d (x 10), .mov w d m,
    .movk w d (bits 5).toUInt16 (BitVec.ofNat 2 (bits 21)),
    .mvn w d m, .bitOne false d n, .bitOne true d n, .tstByte n, .tst w n m,
    .brk (bits 5).toUInt16, .tbnz63 d (BitVec.ofNat 14 (bits 5)),
    .tb (bits 24 % 2 == 1) d (BitVec.ofNat 6 (bits 19 % 32 + 32 * bits 31)) (BitVec.ofNat 14 (bits 5)),
    .adjustSP false m, .adjustSP true m,
    .movz w d (bits 5).toUInt16 (BitVec.ofNat 2 (bits 21)),
    .cmp w n m, .cmpImm w (g 5) imm, .csel w d n m (cc (bits 12)),
    .cset w d (cc (bits 12 ^^^ 1)), .alu .add w d n m, .addShift w d n m (BitVec.ofNat 6 (bits 10)),
    .addImm true w (g 0) (g 5) imm, .addImm false w (g 0) (g 5) imm,
    .b (BitVec.ofNat 26 word.toNat), .bCond (cc word.toNat) delta,
    .cbz w d delta, .cbnz w d delta]
  let alu := [Alu.sub,.and,.orr,.eor,.mul,.umulh,.udiv,.sdiv,.lsl,.lsr,.asr]
  let ext := [Ext.uxtb,.uxth,.sxtb,.sxth,.sxtw]
  let mem := [Access.ldr .w64,.ldr .w32,.str .w64,.str .w32,.ldrb,.strb,.ldrh,.strh,.ldrsb,.ldrsh,.ldrsw]
  let fp : List Arm64Insn := [Arm64Width.w32,.w64].flatMap fun fw =>
    let unary := [FPUnary.mov,.neg,.sqrt,.floor,.ceil,.trunc,.convert]
    let binary := [ScalarFP.fadd,.fsub,.fmul,.fdiv,.fmin,.fmax]
    [.memF fw false (v 0) (g 5) off,.memF fw true (v 0) (g 5) off,
     .memF fw false (v 0) (g 5) index,.memF fw true (v 0) (g 5) index,
     .fp fw (v 0) (.select (v 5) (v 16) (cc (bits 12))),
     .fp fw (v 0) (.bits n),.fromF fw d (v 5),
     .fp fw (v 0) (.int true w n),.fp fw (v 0) (.int false w n),
     .fcvtz fw w false d (v 5),.fcvtz fw w true d (v 5),
     .fcmp fw (v 5) none,.fcmp fw (v 5) (some (v 16)),.fp fw (v 0) (.fma (v 5) (v 16) (v 10))] ++
     unary.map (fun op => .fp fw (v 0) (.unary op (v 5))) ++
     binary.map (fun op => .fp fw (v 0) (.binary op (v 5) (v 16)))
  let candidates := basic ++ alu.map (fun op => .alu op w d n m) ++
    [shift .lsr (bits 16),shift .asr (bits 16),shift .lsl (w.bits - 1 - bits 10 % 64)] ++
    ext.map (fun op => .extend op d n) ++ mem.map (fun op => .mem op d (g 5) off) ++
    mem.map (fun op => .mem op d (g 5) index) ++
    fp ++
    [.madd true w d n m (x 10),.madd false w d n m (x 10)] ++
    [BitOp.rbit,.rev16,.rev,.clz].map (fun op => .bitop op w d n) ++
    [Vec8.cnt,.addv].map (fun op => .vec8 op (v 0) (v 5))
  return candidates.find? fun i => encodeArm64 i == word && i.valid

/-- SUBS XZR,Xn,Xm is CMP. Preserve the comparison facts used by
    the existing branch refinement and bounds proofs. -/
def preferCompare : Arm64Insn → Arm64Insn
  | .carry .subs .xzr n m => .cmp .w64 n m
  | i => i

private theorem preferCompare_sound {i : Arm64Insn} (ok : i.valid = true) :
    encodeArm64 (preferCompare i) = encodeArm64 i ∧ (preferCompare i).valid = true := by
  unfold preferCompare
  split
  · simp [Arm64Insn.valid] at ok
    exact ⟨rfl,by simp [Arm64Insn.valid,Ne.symm ok.1,Ne.symm ok.2]⟩
  · exact ⟨rfl,ok⟩

def decodeArm64Word (word : UInt32) : Option Arm64Insn :=
  match decodeExtension word with
  | some i => some (preferCompare i)
  | none => decodeBase word

/-- A decoded instruction re-encodes to exactly the checked word. -/
theorem decode_sound {word : UInt32} {i : Arm64Insn} (h : decodeArm64Word word = some i) :
    encodeArm64 i = word ∧ i.valid = true := by
  unfold decodeArm64Word at h
  split at h
  · cases h
    rename_i he
    unfold decodeExtension at he
    have info := (Option.filter_eq_some_iff.mp he).2
    simp only [Bool.and_eq_true,beq_iff_eq] at info
    obtain ⟨enc,valid⟩ := preferCompare_sound info.2
    exact ⟨enc.trans info.1,valid⟩
  · simpa using List.find?_some h

theorem decode_crypto2 (op d n) :
    decodeArm64Word (encodeArm64 (.crypto2 op d n)) = some (.crypto2 op d n) := by
  simp [decodeArm64Word,crypto2_roundtrip,preferCompare]

theorem decode_crypto3 (op d n m) :
    decodeArm64Word (encodeArm64 (.crypto3 op d n m)) = some (.crypto3 op d n m) := by
  simp [decodeArm64Word,crypto3_roundtrip,preferCompare]

theorem decode_q_index (t n m b) (hn : n ≠ Arm64Reg.xzr) (hm : m ≠ Arm64Reg.sp) :
    let off := Offset.index m b
    decodeArm64Word (encodeArm64 (.ldrQ t n off)) = some (.ldrQ t n off) ∧
    decodeArm64Word (encodeArm64 (.strQ t n off)) = some (.strQ t n off) := by
  simp [decodeArm64Word,q_index_roundtrip t n m b hn hm,preferCompare]

theorem decode_q_scaled (t n k) (hn : n ≠ Arm64Reg.xzr) :
    let off := Offset.scaled k
    decodeArm64Word (encodeArm64 (.ldrQ t n off)) = some (.ldrQ t n off) ∧
    decodeArm64Word (encodeArm64 (.strQ t n off)) = some (.strQ t n off) := by
  simp [decodeArm64Word,q_scaled_roundtrip t n k hn,preferCompare]

theorem decode_neon (op : Neon) (a : Lanes) (d n m) (h : op.valid a = true) :
    decodeArm64Word (encodeArm64 (.neon op a d n m)) = some (.neon op a d n m) := by
  simp [decodeArm64Word,neon_roundtrip op a d n m h,preferCompare]

theorem decode_extractV (full : Bool) (d n m) (k : BitVec 4) (h : (full || k.toNat < 8) = true) :
    decodeArm64Word (encodeArm64 (.extractV full d n m k)) = some (.extractV full d n m k) := by
  simp [decodeArm64Word,extract_roundtrip full d n m k h,preferCompare]

theorem decode_shiftV (op : VShift) (d n) (i : BitVec 6) (h : op.valid i = true) :
    decodeArm64Word (encodeArm64 (.shiftV op d n i)) = some (.shiftV op d n i) := by
  simp [decodeArm64Word,shiftV_roundtrip op d n i h,preferCompare]

theorem decode_carry (op d n m) (hd : d ≠ .sp) (hn : n ≠ .sp) (hm : m ≠ .sp) :
    decodeArm64Word (encodeArm64 (.carry op d n m)) = some (preferCompare (.carry op d n m)) := by
  simp [decodeArm64Word,carry_roundtrip op d n m hd hn hm]

/-- Top opcode byte. It separates BRK from every candidate tried before it. -/
private def top (x : UInt32) : Nat := x.toNat >>> 24

private theorem top_or (x y : UInt32) : top (x ||| y) = top x ||| top y := by
  simp [top, Nat.shiftRight_or_distrib]

private theorem top_reg (r : R) : top r.code = 0 ∧ top (r.code <<< 5) = 0 ∧
    top (r.code <<< 10) = 0 ∧ top (r.code <<< 16) = 0 := by
  cases r <;> decide

private theorem top_hw (k : BitVec 2) : top (k.toNat.toUInt32 <<< 21) = 0 := by
  revert k; decide

private theorem imm_nat (k : UInt16) : (k.toUInt32 <<< 5).toNat = k.toNat * 32 := by
  have := k.toNat_lt
  simp [Nat.shiftLeft_eq]; omega

private theorem top_imm (k : UInt16) : top (k.toUInt32 <<< 5) = 0 := by
  have := k.toNat_lt
  rw [top, imm_nat, Nat.shiftRight_eq_div_pow]; omega

private theorem brk_imm (k : UInt16) : ((encodeArm64 (.brk k)).toNat >>> 5).toUInt16 = k := by
  apply UInt16.toNat_inj.mp
  have := k.toNat_lt
  rw [encodeArm64, UInt32.toNat_or, imm_nat, Nat.shiftRight_or_distrib]
  rw [Nat.shiftRight_eq_div_pow (k.toNat * 32), show k.toNat * 32 / 2^5 = k.toNat by omega]
  change ((0x6a10000 ||| k.toNat) % 2^16) = k.toNat
  rw [Nat.or_mod_two_pow]
  simp

private theorem top_brk (k : UInt16) : top (encodeArm64 (.brk k)) = 0xd4 := by
  rw [encodeArm64, top_or, top_imm]; decide

/-- The candidates tried before BRK, for arbitrary operands. -/
private theorem top_earlier : top (encodeArm64 .ret) ≠ 0xd4 ∧
    (∀ a b, top (encodeArm64 (.stp a b)) ≠ 0xd4 ∧ top (encodeArm64 (.ldp a b)) ≠ 0xd4) ∧
    (∀ w a b, top (encodeArm64 (.mov w a b)) ≠ 0xd4 ∧ top (encodeArm64 (.mvn w a b)) ≠ 0xd4 ∧
      top (encodeArm64 (.tst w a b)) ≠ 0xd4) ∧
    (∀ w a k hw, top (encodeArm64 (.movk w a k hw)) ≠ 0xd4) ∧
    (∀ x a b, top (encodeArm64 (.bitOne x a b)) ≠ 0xd4) ∧ ∀ a, top (encodeArm64 (.tstByte a)) ≠ 0xd4 := by
  simp only [encodeArm64, r3, wide, top_or, top_reg, top_hw, top_imm]
  refine ⟨by decide,fun _ _ => by decide,?_,fun w _ _ _ => by cases w <;> decide,
    fun x _ _ => by cases x <;> decide,fun _ => by decide⟩
  intro w a b
  refine ⟨?_,by cases w <;> decide⟩
  split <;> simp only [top_or, top_reg] <;> cases w <;> decide

/-- Every immediate survives the wire: the decoder returns exactly the BRK
    whose word the encoder produced, never an earlier alias. -/
theorem brk_roundtrip (k : UInt16) :
    decodeArm64Word (encodeArm64 (.brk k)) = some (.brk k) := by
  have skip {i : Arm64Insn} {rest} (h : top (encodeArm64 i) ≠ 0xd4) :
      (i :: rest).find? (fun i => encodeArm64 i == encodeArm64 (.brk k) && i.valid) =
        rest.find? (fun i => encodeArm64 i == encodeArm64 (.brk k) && i.valid) := by
    have : encodeArm64 i ≠ encodeArm64 (.brk k) := fun eq => h (eq ▸ top_brk k)
    simp [this]
  have skipExt : decodeExtension (encodeArm64 (.brk k)) = none := by
    exact decodeExtension_brk (top_brk k)
  simp only [decodeArm64Word, skipExt]
  unfold decodeBase
  simp only [Id.run, pure, List.cons_append]
  iterate 10 refine (skip (by simp [top_earlier])).trans ?_
  rw [brk_imm, List.find?_cons_of_pos (by simp [Arm64Insn.valid])]

/- Version 1 uses little endian scalars, u16-sized UTF-8 names, and u8
   counts except where indicated. The policy and certificate are separate.
   A6P1: format:u8, entry, stack:u32, slices:[base,count,stride,write],
         bounds:[id,lo:u64,hi:u64,value:u64,mask:u64].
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

private def argLoc (b : Nat) : Option Loc :=
  if b < 8 then (regs[b]?).map .reg else if 128 ≤ b ∧ b < 248 then some (.stack (8*(b-128))) else none

private def countField (wide : Bool) : WireDecode Nat := do
  if wide then return (← u32).toNat else return (← byte).toNat

private def moduleFields (f : Format) (wide : Bool) : WireDecode (Format × Arm64Policy) := do
  let mut targets : List ProcGrant := []
  let mut names : List String := []
  for _ in [:(← countField wide)] do
    let name ← nameField
    guard (!names.contains name)
    names := name :: names
    let exported : Bool ← WireField.read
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
      let write : Bool ← WireField.read
      if aux == 255 then ptrs := ⟨base,size,write,false⟩ :: ptrs
      else
        let some count := argLoc aux | failure
        guard (!used.contains count)
        used := count :: used
        slices := ⟨base,count,size,write,false⟩ :: slices
    let mut args : List (Nat × Nat) := []
    let mut stop := 0
    for _ in [:(← byte).toNat] do
      let off := (← u32).toNat
      let width := (← byte).toNat
      guard ([1,2,4,8].contains width && off % (if f == .elf then 8 else width) == 0 && stop ≤ off)
      guard (f != .elf || width ≥ 4)
      stop := off + (if f == .elf then 8 else width)
      args := (off,width) :: args
    guard (used.all fun l => match l with | .stack off => args.contains (off,8) | _ => true)
    let mut arrays := []
    let count := (← u32).toNat
    guard (count ≤ 512)
    for _ in [:count] do
      let off := (← u32).toNat
      let size := (← u32).toNat
      guard (off % 8 == 0 && size > 0 && off + size ≤ stackBytes)
      arrays := (off,size) :: arrays
    targets := {name,exported,stackBytes,slices,ptrs,args,arrays := arrays.reverse} :: targets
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
  if 2 ≤ tag && tag ≤ 5 then return ← moduleFields (if tag % 2 == 0 then .elf else .macho) (tag ≥ 4)
  let f ← match tag with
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
    slices := (⟨.reg base,.reg count,stride,write,false⟩ : Slice) :: slices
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
  if id == 255 then return none
  guard (id < 8)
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
  guard ((← u32) == 0x31503641)
  let raw ← byte
  let (f,base) ← policyBody (raw &&& 31)
  let mut p := base
  if raw &&& 64 != 0 then
    if p.targets.isEmpty then
      let some r ← fuelField p.slices p.ptrs | failure
      p := {p with fuelReg := some r}
    else
      let targets ← p.targets.mapM fun q => do
        return {q with fuelReg := ← fuelField q.slices q.ptrs}
      guard (targets.any (·.fuelReg.isSome))
      p := {p with targets}
  if raw &&& 32 != 0 then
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
  if raw < 128 then return (f,p)
  if p.targets.isEmpty then return (f,{p with constTime := true,privMask := (← u64).toNat})
  let targets ← p.targets.mapM fun q => do
    return {q with constTime := true,privMask := (← u64).toNat}
  return (f,{p with targets})

private def relocated (w : UInt32) (kind : UInt8) (sym : Symbol) : Option Arm64Insn := do
  let d ← regs[w.toNat % 32]?
  let n ← regs[(w.toNat >>> 5) % 32]?
  let i ← match kind with
    | 0 => pure (Arm64Insn.bl sym.name)
    | 1 => pure (.adrp d sym.name)
    | 2 => pure (.addLo12 d n sym.name)
    | _ => none
  guard (i.valid && encodeArm64 i == w && ((kind == 0) == (sym.shndx == 1)))
  return i

private def certFields : WireDecode (ObjectSpec × Arm64Cert) := do
  guard ((← u32) == 0x31433641)
  let raw ← u32
  let extended := raw ≥ 0x80000000
  if extended then guard ((← u64) == arm64SchemaFingerprint)
  guard (extended || raw < 0x40000000)
  let wide := raw ≥ 0xc0000000
  let n := (raw &&& 0x3fffffff).toNat
  guard (0 < n && n ≤ 262144 && 4*n ≤ (← get).remaining)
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
    ∀ r, q.fuelReg = some r → ReturnsWithin im e (((e.read r).toNat + 1) * o.code.size) e := by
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
      for pc in [:min (n &&& 0x3fffffff).toNat 262144] do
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
    if !checkArm64Fuel p o.code then return s!"arm64 proc '{p.name}': bounded fuel check failed"
    if !zeroedPrologue p o.code then return s!"arm64 proc '{p.name}': missing array zero initialization"
    if checkProc p c o.code then continue
    if p.requiresCT && !checkArm64ConstTime p o.code then
      return s!"arm64 proc '{p.name}': constant-time flow or spill erasure not proven"
    let g := inferGraph p c o.code
    for n in g.pcs.flatMap (fun pc => (states g pc).map fun f => (pc,f.1)) do
      let loc := s!"arm64 proc '{p.name}', PC {n.1}"
      let some i := o.code[n.1]? | return loc ++ ": control flow outside code"
      if ¬ Backed n.2 then return loc ++ ": callee-saved register not backed up"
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
