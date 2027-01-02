import MallowCert.Arm64.Requires
import MallowCert.Arm64Certify
import MallowCert.Arm64.EncodeSound
import MallowCert.Arm64.Bounded

/- Canonical relocatable objects, before linking. Symbol addresses and
   execution of linked code remain the responsibility of the linker/loader. -/
namespace MallowCert.Arm64

inductive Format where
  | elf | macho
  deriving BEq, Repr

structure Symbol where
  name : String
  exported : Bool
  shndx : Nat -- undefined, text, constants, zero-fill
  value : Nat
  size : Nat

structure ObjectSpec where
  code : Array Arm64Insn
  ro : ByteArray := .empty
  bss : Nat := 0
  roAlign : Nat := 1
  bssAlign : Nat := 1
  symbols : List Symbol

private def le (width n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for i in [:width] do b := b.push (n >>> (8*i)).toUInt8
  return b

private def u16 := le 2
private def u32 := le 4
private def u64 := le 8
private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
private def words (ns : List Nat) := ns.foldl (fun b n => b ++ u32 n) ByteArray.empty
private def align (n a : Nat) := (n + a - 1) / a * a

def textBytes (o : ObjectSpec) : ByteArray :=
  o.code.foldl (fun b i => b ++ u32 (encodeArm64 i).toNat) ByteArray.empty

private def validAlign (a : Nat) := a > 0 && a ≤ 65536 && a &&& (a-1) == 0

private def validSpec (o : ObjectSpec) : Bool := Id.run do
  unless o.code.all Arm64Insn.valid && validAlign o.roAlign && validAlign o.bssAlign && o.bss < 2^31 &&
    o.symbols.length < 2^24 && 4*o.code.size < 2^31 && o.ro.size < 2^31 do return false
  let mut exported := false
  let mut names : List String := []
  for s in o.symbols do
    if s.name.isEmpty || s.name.contains '\x00' || names.contains s.name ||
        (exported && !s.exported) then return false
    exported := s.exported
    names := s.name :: names
    let ok := match s.shndx with
      | 0 => s.exported && s.value == 0 && s.size == 0
      | 1 => s.value % 4 == 0 && s.size % 4 == 0 && s.value + s.size ≤ 4*o.code.size
      | 2 => s.value + s.size ≤ o.ro.size
      | 3 => s.value + s.size ≤ o.bss
      | _ => false
    unless ok do return false
  return true

private def tables (o : ObjectSpec) (f : Format) (ro bss : Nat) : ByteArray × ByteArray := Id.run do
  let mut names := zeros 1
  let mut syms := if f == .elf then zeros 24 else ByteArray.empty
  for s in o.symbols do
    syms := syms ++ u32 names.size
    if f == .elf then
      let typ := if s.shndx == 0 then 0 else if s.shndx == 1 then 2 else 1
      syms := syms ++ u16 (typ + if s.exported then 16 else 0) ++ u16 s.shndx ++
        u64 s.value ++ u64 s.size
    else
      names := names.push 95
      let base := if s.shndx == 2 then ro else if s.shndx == 3 then bss else 0
      let typ := (if s.shndx == 0 then 0 else 14) + (if s.exported then 1 else 0)
      syms := syms ++ u32 (typ + 256*s.shndx) ++ u64 (s.value + base)
    names := (names ++ s.name.toUTF8).push 0
  return (syms, names)

-- ELF RELA is in PC order. Mach relocation_info is in reverse PC order.
-- Only BL, ADRP and ADD (lo12) may introduce linker-owned fields.
private def relocs (o : ObjectSpec) (f : Format) : Option ByteArray := do
  let mut out := ByteArray.empty
  for j in [:o.code.size] do
    let i := if f == .elf then j else o.code.size - 1 - j
    let ins ← o.code[i]?
    let (name, elf, mach) : String × Nat × Nat ← match relocation ins with
      | some (.call n) => pure (n, 283, 0x2d000000)
      | some (.page n) => pure (n, 275, 0x3d000000)
      | some (.lo12 n) => pure (n, 277, 0x4c000000)
      | none => continue
    let index := o.symbols.findIdx (·.name == name)
    let sym ← o.symbols[index]?
    guard ((elf == 283) == (sym.shndx ≤ 1))
    if f == .elf then
      out := out ++ u64 (4*i) ++ u32 elf ++ u32 (index+1) ++ u64 0
    else
      out := out ++ u32 (4*i) ++ u32 (mach + index)
  return out

private def sh (name typ flags off size link info alignment entry : Nat) :=
  words [name,typ] ++ u64 flags ++ u64 0 ++ u64 off ++ u64 size ++
  words [link,info] ++ u64 alignment ++ u64 entry

private def sectionNames :=
  "\x00.text\x00.rodata\x00.bss\x00.rela.text\x00.symtab\x00.strtab\x00.shstrtab\x00.note.GNU-stack\x00".toUTF8

private def elfFile (o : ObjectSpec) (rel : ByteArray) : ByteArray :=
  let (sym, str) := tables o .elf 0 0
  let text := textBytes o
  let ro := align (640 + text.size) o.roAlign
  let endData := ro + o.ro.size
  let rela := align endData 8
  let syms := rela + rel.size
  let strs := syms + sym.size
  let names := strs + str.size
  let first := 1 + (o.symbols.filter (!·.exported)).length
  let hdr := words [0x464c457f,0x010102,0,0] ++ u16 1 ++ u16 183 ++ u32 1 ++
    u64 0 ++ u64 0 ++ u64 64 ++ u32 0 ++ u16 64 ++ u16 0 ++ u16 0 ++ u16 64 ++ u16 9 ++ u16 7
  hdr ++ zeros 64 ++ sh 1 1 6 640 text.size 0 0 4 0 ++
    sh 7 1 2 ro o.ro.size 0 0 o.roAlign 0 ++
    sh 15 8 3 (align endData o.bssAlign) o.bss 0 0 o.bssAlign 0 ++
    sh 20 4 64 rela rel.size 5 1 8 24 ++ sh 31 2 0 syms sym.size 6 first 8 24 ++
    sh 39 3 0 strs str.size 0 0 1 0 ++ sh 47 3 0 names sectionNames.size 0 0 1 0 ++
    sh 57 1 0 (names + sectionNames.size) 0 0 0 1 0 ++
    text ++ zeros (ro - 640 - text.size) ++ o.ro ++ zeros (rela-endData) ++ rel ++ sym ++ str ++ sectionNames

private def fixed (s : String) := s.toUTF8 ++ zeros (16 - s.utf8ByteSize)

private def section64 (name seg : String) (addr size off a rel count flags : Nat) :=
  fixed name ++ fixed seg ++ u64 addr ++ u64 size ++ words [off,a.log2,rel,count,flags,0,0,0]

private def machFile (o : ObjectSpec) (rel : ByteArray) : ByteArray :=
  let text := textBytes o
  let start := align 392 (max 16 o.roAlign)
  let ro := align text.size o.roAlign
  let size := ro + o.ro.size
  let bss := align size o.bssAlign
  let (sym, str) := tables o .macho ro bss
  let relOff := align (start + size) 8
  let syms := relOff + rel.size
  words [0xfeedfacf,0x0100000c,0,1,3,360,0,0,0x19,312] ++ zeros 16 ++
    u64 0 ++ u64 (bss + o.bss) ++ u64 start ++ u64 size ++ words [7,7,3,0] ++
    section64 "__text" "__TEXT" 0 text.size start 4 (if rel.size == 0 then 0 else relOff)
      (rel.size / 8) 0x80000400 ++
    section64 "__const" "__TEXT" ro o.ro.size (start + ro) o.roAlign 0 0 0 ++
    section64 "__bss" "__DATA" bss o.bss 0 o.bssAlign 0 0 1 ++
    words [2,24,syms,o.symbols.length,syms+sym.size,str.size,0x32,24,1,0xb0000,0,0] ++
    zeros (start-392) ++ text ++ zeros (ro-text.size) ++ o.ro ++ zeros (relOff-start-size) ++ rel ++ sym ++ str

def canonical (f : Format) (o : ObjectSpec) : Option ByteArray := do
  guard (validSpec o)
  let rel ← relocs o f
  let b := match f with
    | .elf => elfFile o rel
    | .macho => machFile o rel
  guard (b.size < 2^31)
  return b

private def readLE (b : ByteArray) (off width : Nat) : Option Nat := do
  guard (off + width ≤ b.size)
  let mut n := 0
  for i in [:width] do
    let x ← b[off+i]?
    n := n + (x.toNat <<< (8*i))
  return n

structure Parsed where
  text : Nat
  size : Nat
  ro : Nat
  rela : Nat
  count : Nat
  syms : Nat
  strings : Nat

/-- Parse offsets independently of the specification. The canonical equality
    check below covers all other fields, padding and the exact end of file. -/
def parseElf (b : ByteArray) : Option Parsed := do
  guard (b.size ≥ 640 && (← readLE b 0 4) == 0x464c457f && (← readLE b 4 3) == 0x010102)
  guard ((← readLE b 16 2) == 1 && (← readLE b 18 2) == 183 && (← readLE b 40 8) == 64)
  guard ((← readLE b 58 2) == 64 && (← readLE b 60 2) == 9 && (← readLE b 62 2) == 7)
  let text ← readLE b 152 8
  let size ← readLE b 160 8
  let ro ← readLE b 216 8
  let rela ← readLE b 344 8
  let bytes ← readLE b 352 8
  let syms ← readLE b 408 8
  let strings ← readLE b 472 8
  guard (text == 640 && size % 4 == 0 && text + size ≤ ro && ro ≤ rela &&
    bytes % 24 == 0 && rela + bytes == syms && syms ≤ strings && strings ≤ b.size)
  return ⟨text,size,ro,rela,bytes/24,syms,strings⟩

def parseMachO (b : ByteArray) : Option Parsed := do
  guard (b.size ≥ 392 && (← readLE b 0 4) == 0xfeedfacf && (← readLE b 4 4) == 0x0100000c)
  guard ((← readLE b 12 4) == 1 && (← readLE b 16 4) == 3 && (← readLE b 20 4) == 360)
  guard ((← readLE b 32 4) == 0x19 && (← readLE b 36 4) == 312 && (← readLE b 344 4) == 2)
  guard (b.extract 104 136 == fixed "__text" ++ fixed "__TEXT" &&
         b.extract 184 216 == fixed "__const" ++ fixed "__TEXT")
  let text ← readLE b 152 4
  let size ← readLE b 144 8
  let ro ← readLE b 232 4
  let rela ← readLE b 160 4
  let count ← readLE b 164 4
  let syms ← readLE b 352 4
  let strings ← readLE b 360 4
  guard (text ≥ 392 && size % 4 == 0 && text + size ≤ ro && ro ≤ syms &&
    (if count == 0 then rela == 0 else ro ≤ rela && rela + count * 8 == syms) &&
    syms + 16 * (← readLE b 356 4) == strings && strings + (← readLE b 364 4) == b.size)
  return ⟨text,size,ro,rela,count,syms,strings⟩

def parse (f : Format) := match f with | .elf => parseElf | .macho => parseMachO

def WordMatch (b : ByteArray) (p : Parsed) (o : ObjectSpec) : Prop :=
  ∀ i : Fin o.code.size, readLE b (p.text + 4*i.val) 4 = some (encodeArm64 o.code[i]).toNat

instance (b : ByteArray) (p : Parsed) (o : ObjectSpec) : Decidable (WordMatch b p o) := by
  unfold WordMatch
  infer_instance

def verifyObject (f : Format) (o : ObjectSpec) (b : ByteArray) : Bool :=
  match parse f b, canonical f o with
  | some p, some expected => b == expected && p.size == 4 * o.code.size &&
      b.extract p.ro (p.ro + o.ro.size) == o.ro && decide (WordMatch b p o)
  | _, _ => false

theorem verifyObject_sound {f o b} (ok : verifyObject f o b = true) :
    canonical f o = some b ∧ ∃ p, parse f b = some p ∧ p.size = 4 * o.code.size ∧
      b.extract p.ro (p.ro + o.ro.size) = o.ro ∧ WordMatch b p o := by
  unfold verifyObject at ok
  cases hp : parse f b <;> cases hc : canonical f o <;> simp [hp, hc] at ok
  obtain ⟨⟨⟨rfl, hs⟩, hr⟩, hw⟩ := ok
  exact ⟨rfl, _, rfl, hs, hr, hw⟩

theorem reject_change {f o b b'} (ok : verifyObject f o b = true) (diff : b' ≠ b) :
    verifyObject f o b' = false := by
  cases h : verifyObject f o b' with
  | false => rfl
  | true => exact False.elim (diff (Option.some.inj
      ((verifyObject_sound h).1.symm.trans (verifyObject_sound ok).1)))

/-- Replay the very instruction array whose words and relocation sites were
    checked. The caller supplies the post-link base, resolver and entry state. -/
def checkArtifact (f : Format) (o : ObjectSpec) (b : ByteArray)
    (im : Image) (fuel : Nat) (s : State) : Option State :=
  if verifyObject f o b then certify { im with code := o.code } fuel s else none

theorem checkArtifact_sound {f o b im fuel s last}
    (ok : checkArtifact f o b im fuel s = some last) :
    canonical f o = some b ∧ (∃ p, parse f b = some p ∧ WordMatch b p o) ∧
    MemWF im ∧ SafeTrace { im with code := o.code } [s] s last ∧ Preserved s last := by
  unfold checkArtifact at ok
  split at ok
  · rename_i h
    obtain ⟨file, p, hp, _, _, hw⟩ := verifyObject_sound h
    exact ⟨file, ⟨p, hp, hw⟩, certify_sound ok⟩
  · contradiction


/-- Only defined text symbols may be called. The policy names the complete
    set of signatures, while offsets come from the byte-checked symbol table. -/
def entrySymbol (p : Arm64Policy) (o : ObjectSpec) : Bool := Id.run do
  if p.targets.isEmpty then
    return match o.symbols.filter (·.exported) with
      | [sym] => sym.shndx == 1 && sym.name == p.name && sym.value == 0 && sym.size > 0
      | _ => false
  unless p.targets.any (·.exported) && p.targets.length + p.globals.length == o.symbols.length do
    return false
  for s in o.symbols do
    if s.shndx == 1 then
      unless s.size > 0 && p.targets.any (fun q => q.name == s.name && q.exported == s.exported) do return false
    else
      unless p.globals.any (fun g => g.name == s.name && g.size == s.size &&
        s.shndx == (if g.write then 3 else 2)) do return false
    if o.symbols.any (fun t => s.name != t.name && s.shndx == t.shndx &&
        s.value < t.value + t.size && t.value < s.value + s.size) then return false
  return true

def policies (p : Arm64Policy) (o : ObjectSpec) : List Arm64Policy :=
  if p.targets.isEmpty then [p] else
  let targets := p.targets.map fun q =>
    let q := { q with privMask := p.privMask ||| q.privMask, constTime := p.constTime || q.constTime }
    match o.symbols.find? (·.name == q.name) with
    | some s => {q with start := s.value/4, stop := (s.value+s.size)/4}
    | none => q
  let linked := {p with targets}
  targets.map linked.forProc

/-- The zero-fill prologue starts at the continuation of the last guard.
    The ordinary safety pass still checks every PC from the symbol address. -/
def checkEntry (q : Arm64Policy) (code : Array Arm64Insn) : Bool :=
  match Guards.guardEnd q code with
  | none => false
  | some pc => zeroedPrologue {q with start := pc} code

def checkModuleProc (q : Arm64Policy) (cert : Arm64Cert) (code : Array Arm64Insn) : Bool :=
  checkArm64ModuleFuel q code && checkEntry q code && checkProc (safetyPolicy q) cert code

/-- No undefined symbols, writable sections or calls out of the checked
    text. The decoded ISA has no supervisor call or indirect call opcode. -/
def checkHermetic (p : Arm64Policy) (o : ObjectSpec) : Bool :=
  o.bss == 0 && p.globals.all (!·.write) &&
  p.slices.all (!·.guarded) && p.targets.all (fun q => q.slices.all (!·.guarded)) &&
  o.symbols.all (fun s => s.shndx == 1 || s.shndx == 2) &&
  o.code.all fun
    | .bl name => o.symbols.any fun s => s.name == name && s.shndx == 1
    | _ => true

def arm64_checkObject (f : Format) (p : Arm64Policy) (cert : Arm64Cert)
    (o : ObjectSpec) (bytes : ByteArray) : Bool :=
  (!p.hermetic || checkHermetic p o) && entrySymbol p o && verifyObject f o bytes && o.code.all checkedEncoding &&
    (policies p o).all (fun q => checkModuleProc q cert o.code)

theorem module_checked {p o cert} (ok : (policies p o).all (fun q => checkModuleProc q cert o.code) = true)
    {q} (hq : q ∈ policies p o) : arm64_certify (safetyPolicy q) cert o.code = true := by
  simp only [checkModuleProc,List.all_eq_true,Bool.and_eq_true] at ok
  refine Bool.and_eq_true_iff.mpr ⟨(ok q hq).2,List.all_eq_true.mpr ?_⟩
  unfold policies at hq ok
  split at hq
  · rename_i emp
    simp at hq
    subst q
    simp [safetyPolicy,List.isEmpty_iff.mp emp]
  · rename_i ne
    simp only [ne, Bool.false_eq_true,ite_false] at ok
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hq
    intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact (ok _ (List.mem_map.mpr ⟨a,ha,rfl⟩)).2

/-- Applies to every entry (including local helpers) on ELF64 and Mach-O.
    The loader supplies the aligned base, resolved symbols and physical regions. -/
theorem arm64_checkObject_sound {f p cert o bytes}
    (ok : arm64_checkObject f p cert o bytes = true) :
    entrySymbol p o = true ∧ canonical f o = some bytes ∧
    (∃ parsed, parse f bytes = some parsed ∧ parsed.size = 4 * o.code.size ∧
      bytes.extract parsed.ro (parsed.ro + o.ro.size) = o.ro ∧ WordMatch bytes parsed o) ∧
    ∀ q ∈ policies p o, ∀ im e, im.code = o.code → MemWF im → Layout im → Entry q im e → Safe im e := by
  simp only [arm64_checkObject,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_,entry⟩,file⟩,_⟩,safety⟩ := ok
  obtain ⟨canonicalFile,parsed⟩ := verifyObject_sound file
  refine ⟨entry,canonicalFile,parsed,?_⟩
  intro q hq im e code wf layout he
  exact arm64_certify_sound (cert := cert) (code ▸ module_checked safety hq) wf layout he.safetyPolicy

theorem arm64_hermetic_policy_sound {f p cert o bytes}
    (ok : arm64_checkObject f p cert o bytes = true) (guest : p.hermetic = true) :
    canonical f o = some bytes ∧ o.bss = 0 ∧ (∀ g ∈ p.globals, g.write = false) ∧
    (∀ s ∈ o.symbols, s.shndx = 1 ∨ s.shndx = 2) ∧
    (∀ name, Arm64Insn.bl name ∈ o.code → ∃ s ∈ o.symbols, s.name = name ∧ s.shndx = 1) ∧
    ∀ q ∈ policies p o, ∀ im e, im.code = o.code → MemWF im → Layout im → Entry q im e → Safe im e := by
  obtain ⟨_,file,_,safe⟩ := arm64_checkObject_sound ok
  simp only [arm64_checkObject,guest,Bool.not_true,Bool.false_or,checkHermetic,
    Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.not_eq_true',Bool.or_eq_true,
    Array.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨bss,globals⟩,_⟩,_⟩,syms⟩,calls⟩,_⟩,_⟩,_⟩,_⟩ := ok
  refine ⟨file,bss,globals,syms,?_,safe⟩
  intro name member
  obtain ⟨i,hi,eq⟩ := Array.mem_iff_getElem.mp member
  simpa [eq] using calls i hi

/-- Both container formats authenticate the same decoded instructions.
    Only register operations, caller-stack reads and conditional branches
    precede BRK #1 on a bad invocation. -/
theorem arm64_requires_violated_traps {f p cert o bytes}
    (ok : arm64_checkObject f p cert o bytes = true) {q} (hq : q ∈ policies p o)
    {im : Image} {e : State} (code : im.code = o.code) (wf : MemWF im)
    (layout : Layout im) (entry : Entry q im e)
    (bad : Core.evalRequires (fun a => (Guards.value e a).toNat) q.predicates = false) :
    Guards.Traps im e := by
  have safe := (arm64_checkObject_sound ok).2.2.2 q hq im e code wf layout entry
  apply Guards.checked _ safe layout entry bad
  rw [code]
  have checks := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 q hq
  have guardOk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks).1).2
  unfold checkEntry at guardOk
  split at guardOk <;> first | contradiction | simp_all

/-- Recover the instruction for every PC from the actual four text bytes
    and the relocation used by the canonical ELF/Mach-O writer. This covers
    the entire array, including local procedures at nonzero symbol offsets. -/
theorem arm64_encodeProc_sound {f p cert o bytes}
    (ok : arm64_checkObject f p cert o bytes = true) :
    canonical f o = some bytes ∧ ∃ parsed, parse f bytes = some parsed ∧
      parsed.size = 4 * o.code.size ∧ ∀ pc : Fin o.code.size,
      ∃ word : UInt32, readLE bytes (parsed.text + 4*pc.val) 4 = some word.toNat ∧
        word = encodeArm64 o.code[pc] ∧ checkedEncoding o.code[pc] = true ∧
        decodeWithRelocation word (relocation o.code[pc]) = some o.code[pc] ∧
        ∀ j, checkedEncoding j = true → encodeArm64 j = word →
          relocation j = relocation o.code[pc] → ∀ im s, step im s j = step im s o.code[pc] := by
  obtain ⟨_,file,⟨parsed,hp,size,_,words⟩,_⟩ := arm64_checkObject_sound ok
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  refine ⟨file,parsed,hp,size,?_⟩
  intro pc
  have checked : checkedEncoding o.code[pc] = true :=
    Array.all_eq_true_iff_forall_mem.mp all _ (Array.getElem_mem pc.isLt)
  exact ⟨_,words pc,rfl,checked,(checkedEncoding_sound checked).2,
    fun _ hj hw ht => arm64_encode_eq_imp_step_eq hj checked hw ht⟩

theorem arm64_bounded_object_acyclic {f p cert o bytes}
    (ok : arm64_checkObject f p cert o bytes = true) {q} (hq : q ∈ policies p o)
    {r : R} (fuel : q.fuelReg = some r) : WellFounded (Fuel.Callee q o.code) := by
  have checks := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 q hq
  exact arm64_bounded_calls_acyclic (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks).1).1 fuel

/-- The exact words of either object format execute at most the stated
    number of instructions, counting the clean return. Applies to all
    checked symbols, including bounded exports at nonzero text offsets. -/
theorem arm64_bounded_export_terminates {f p cert o bytes}
    (ok : arm64_checkObject f p cert o bytes = true) {q} (hq : q ∈ policies p o)
    {r : R} (fuel : q.fuelReg = some r) {im : Image} {e : State}
    (code : im.code = o.code) (wf : MemWF im) (layout : Layout im) (he : Entry q im e) :
    canonical f o = some bytes ∧ (∃ parsed, parse f bytes = some parsed ∧ WordMatch bytes parsed o) ∧
    ReturnsWithin im e (((e.read r).toNat + 1) * moduleStepBound q o.code.size) e := by
  obtain ⟨_,file,⟨parsed,hp,_,_,hw⟩,safe⟩ := arm64_checkObject_sound ok
  have checks := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 q hq
  refine ⟨file,⟨parsed,hp,hw⟩,?_⟩
  rw [← code]
  exact arm64_bounded_module_terminates (safe q hq im e code wf layout he)
    (code ▸ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks).1).1) fuel layout he

/-- Arbitrary byte replacement before every instruction of the exported
    procedure and its callees, with sharing fixed by the root ABI. -/
theorem arm64_export_safe_concurrent {f p cert o bytes}
    (ok : arm64_checkObject f p cert o bytes = true) {q} (hq : q ∈ policies p o)
    {im : Image} {e : State} (code : im.code = o.code)
    (wf : MemWF im) (layout : Layout im) (he : Entry q im e) :
    canonical f o = some bytes ∧ (∃ parsed, parse f bytes = some parsed ∧ WordMatch bytes parsed o) ∧
    Arm64ConcurrentSafe im e (q.shared e) := by
  obtain ⟨_,file,⟨parsed,hp,_,_,hw⟩,_⟩ := arm64_checkObject_sound ok
  have certified : arm64_certify (safetyPolicy q) cert im.code = true := code ▸ module_checked (Bool.and_eq_true_iff.mp ok).2 hq
  exact ⟨file,⟨parsed,hp,hw⟩,arm64_certify_concurrent certified wf layout he.safetyPolicy (he.private_stack wf)⟩

/-- Opt-in proof for the exact text and symbol extents in either container.
    The same decoded array supplies the safety and timing invariants. -/
theorem arm64_checkObject_const_time_sound {f p cert o bytes}
    (ok : arm64_checkObject f p cert o bytes = true) {q} (hq : q ∈ policies p o)
    (ct : q.requiresCT = true) {im : Image} {s t : State} (code : im.code = o.code)
    (wf : MemWF im) (layout : Layout im) (hs : Entry q im s) (ht : Entry q im t)
    (agree : Ct.PublicInputs q im s t) :
    canonical f o = some bytes ∧ (∃ parsed, parse f bytes = some parsed ∧ WordMatch bytes parsed o) ∧
    Ct.Noninterference q im s t := by
  obtain ⟨_,file,⟨parsed,hp,_,_,hw⟩,_⟩ := arm64_checkObject_sound ok
  have certified : arm64_certify (safetyPolicy q) cert im.code = true := by
    rw [code]
    exact module_checked (Bool.and_eq_true_iff.mp ok).2 hq
  have checked := (Bool.and_eq_true_iff.mp certified).1
  have ct' : (safetyPolicy q).requiresCT = true := ct
  simp only [checkProc,ct',Bool.not_true,Bool.false_or,Bool.and_eq_true] at checked
  have inputs : Ct.PublicInputs (safetyPolicy q) im s t :=
    ⟨agree.sp,agree.gpr,agree.vec,agree.flags,agree.init,agree.bytes⟩
  have result := arm64_const_time_sound certified checked.1.2 wf layout hs.safetyPolicy ht.safetyPolicy inputs
  have same : Ct.update (safetyPolicy q) = Ct.update q := by
    funext a i
    cases i <;> rfl
  have next : Ct.successors (safetyPolicy q) = Ct.successors q := by
    funext code pc a i
    simp only [Ct.successors,same]
    cases i <;> simp [safetyPolicy]
  have inspect : Ct.inspect (safetyPolicy q) = Ct.inspect q := by
    funext code n
    simp only [Ct.inspect,next]
    rfl
  unfold Ct.Noninterference Ct.inferGraph at result ⊢
  simp only [inspect] at result
  exact ⟨file,⟨parsed,hp,hw⟩,result⟩

end MallowCert.Arm64
