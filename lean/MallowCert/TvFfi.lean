import MallowCert.Tv
import MallowCert.Object
import MallowCert.Wire
import MallowCert.Ffi

namespace MallowCert.Tv
open Lang WireReader

abbrev TvModule := Array (String × TvSpec)

/- MWT1 and MWT2, little endian. Proc names are length-prefixed UTF-8. Each proc
   contains a topologically ordered arena, followed by the indices of its
   precondition (constant 1 without guarded `requires` clauses) and its body.
   References are strictly backward. Bound expanded size too, so a short
   sequence of repeated references cannot force exponential validation. -/
private def index : WireDecode Nat := do return (← u32).toNat

private def storageWidth : WireDecode Width := do
  match ← byte with
  | 1 => return .w8
  | 2 => return .w16
  | 4 => return .w32
  | 8 => return .w64
  | _ => failure

/- MWT2 additions (all indices are u32 little-endian):
   * Tag 4, op 19, bits 64, sign 0, lhs index, rhs index = unsigned mulhi.
     Boolean &, |, ^ keep tag 4, ops 5/6/7, bits 32 or 64, sign 0.
   * Tags 6/7 read fixed fields and immutable tables. After pre index,
     body index 0xffffffff means void (Lean: isVoid := true, body := .const 0).
     The normal u32 store count and execution-order stores still follow.
   * No loop opcode. Emit the value graph and stores for the unrolled constant
     trips, using literal byte offsets. The checked machine keeps its branches.
     Neither new sentinel nor op 19 is legal in MWT1. -/
private def readProc (memory : Bool) : WireDecode TvSpec := do
  let n ← index
  guard (n > 0 && n ≤ 65536 && n ≤ (← get).remaining)
  let mut nodes : Array (TvIrProc × Nat × Nat) := #[]
  for _ in [:n] do
    let ref : WireDecode (TvIrProc × Nat × Nat) := do
      let some node := nodes[← index]? | failure
      return node
    let node ← match ← byte with
      | 0 => pure (TvIrProc.const (← u64).toBitVec,1,1)
      | 1 => pure (TvIrProc.param (← byte).toFin,1,1)
      | 2 => do
        let some ty := #[ScalarTy.u8,.i8,.u16,.i16,.u32,.i32,.u64,.i64,.bool][(← byte).toNat]? | failure
        let (x,c,d) ← ref
        pure (.cast ty x,c+1,d+1)
      | 3 => do
        let (x,c,d) ← ref
        pure (.bitNot x,c+1,d+1)
      | 4 => do
        let some op := #[TvBinOp.add,.sub,.mul,.div,.rem,.bitAnd,.bitOr,.bitXor,.shl,.shr,.sar,
          .eq,.ne,.lt,.le,.gt,.ge,.and,.or,.mulhi][(← byte).toNat]? | failure
        let w ← match ← byte with
          | 32 => pure Width.w32 | 64 => pure Width.w64 | _ => failure
        let sign ← match ← byte with
          | 0 => pure Signedness.unsigned | 1 => pure Signedness.signed | _ => failure
        guard (op != .mulhi || (memory && w == .w64 && sign == .unsigned))
        let (x,c,d) ← ref
        let (y,e,f) ← ref
        pure (.bin op w sign x y,c+e+1,max d f + 1)
      | 5 => do
        let (p,c,d) ← ref
        let (x,e,f) ← ref
        let (y,g,h) ← ref
        pure (.branch p x y,c+e+g+1,max d (max f h) + 1)
      | 6 => do
        guard memory
        pure (.memRead (← byte).toFin (← index) (← storageWidth),1,1)
      | 7 => do
        guard memory
        let id ← index
        let w ← storageWidth
        let (off,c,d) ← ref
        pure (.lutRead id w off,c+1,d+1)
      | _ => failure
    guard (node.2.1 ≤ 131072 && node.2.2 ≤ 1024)
    nodes := nodes.push node
  let some (pre,_,_) := nodes[← index]? | failure
  let bodyIdx ← index
  let isVoid := memory && bodyIdx == 0xffffffff
  let body ← if isVoid then pure (TvIrProc.const 0) else do
    let some (body,_,_) := nodes[bodyIdx]? | failure
    pure body
  let mut writes := []
  if memory then
    let count ← index
    guard (count ≤ 1024 && count * 10 ≤ (← get).remaining)
    let mut cost := 0
    for _ in [:count] do
      let i ← byte
      let off ← index
      let width ← storageWidth
      let some (value,c,_) := nodes[← index]? | failure
      cost := cost + c
      guard (cost ≤ 131072)
      writes := (i.toFin,off,width,value) :: writes
  return {pre, body, writes, isVoid}

private def readModule : WireDecode TvModule := do
  let magic ← u32
  guard (magic == 0x3154574d || magic == 0x3254574d)
  guard ((← u64) == langSchemaFingerprint)
  let n ← index
  guard (n ≤ 65536 && n ≤ (← get).remaining)
  let mut out := #[]
  let mut names : Std.HashSet String := {}
  for _ in [:n] do
    let len ← index
    let r ← get
    guard (len > 0 && len ≤ 4096 && len ≤ r.remaining)
    let some name := String.fromUTF8? (r.bytes.extract r.pos (r.pos+len)) | failure
    guard (!names.contains name && !name.contains '\x00')
    names := names.insert name
    set {r with pos := r.pos + len}
    out := out.push (name, ← readProc (magic == 0x3254574d))
  guard ((← get).remaining == 0)
  return out

def decodeTvModule (bytes : ByteArray) : Option TvModule :=
  (readModule.run {bytes}).map Prod.fst

def mismatch := "return value mismatch between source IR and emitted machine code"

def argRegister : Nat → Option Reg
  | 0 => some .rdi | 1 => some .rsi | 2 => some .rdx
  | 3 => some .rcx | 4 => some .r8 | 5 => some .r9
  | _ => none

def argCap (x : ExportPolicy) (i : Fin 256) : RegCap :=
  match argRegister i with
  | some r => x.cap r
  | none =>
    match x.callerArgs.find? (fun a => a.slot.off == 8 * ((i.val : Int) - 5)) with
    | some a => a.slot.cap
    | none => .scalar

def policyShape (p : PublicPolicy) (name : String) : Shape :=
  match p.exports.find? (·.name == name) with
  | some x => argCap x
  | none => fun _ => .scalar

def fieldOK (x : ExportPolicy) (i : Fin 256) (off : Nat) (w : Width) (wr : Bool) : Bool :=
  match argCap x i with
  | .ptrRegion _ size writable _ => (!wr || writable) && off + w.bytes ≤ size
  | _ => false

def allowed (p : PublicPolicy) (x : Option ExportPolicy) : TvIrProc → Bool
  | .const _ | .param _ => true
  | .bitNot a | .cast _ a => allowed p x a
  | .bin _ _ _ a b => allowed p x a && allowed p x b
  | .branch c t f => allowed p x c && allowed p x t && allowed p x f
  | .memRead i off w => x.any (fun e => fieldOK e i off w false)
  | .lutRead id _ off => p.publicGlobals.any (fun g => g.rid == id && !g.writable) && allowed p x off

def permitted (p : PublicPolicy) (row : String × TvSpec) : Bool :=
  let x := p.exports.find? (·.name == row.1)
  allowed p x row.2.pre && allowed p x row.2.body &&
    row.2.writes.all fun (i,off,w,v) => x.any (fun e => fieldOK e i off w true) && allowed p x v

def problem (p : PublicPolicy) (m : WireMachModule) (row : String × TvSpec) : Option String :=
  let procs := m.toProgramModule.procs.filter (·.name == row.1)
  if procs.isEmpty then some "missing procedure in ELF"
  else if permitted p row && procs.all (fun b => tvCheckProc row.2 b.prog (policyShape p row.1)) then none else some mismatch

def checkTv (tv policy wire elf : ByteArray) : UInt32 × String :=
  match decodeTvModule tv, decodeWireMachModule wire, decodePublicPolicy policy with
  | none, _, _ => (2,"malformed MWT1/MWT2 or language schema mismatch")
  | _, none, _ => (2,"malformed MWC1")
  | _, _, none => (2,"malformed MWP1")
  | some specs, some m, some p =>
    let status := checkObjectWithPolicy policy wire elf
    if status = 0 then
      match specs.find? (fun row => (problem p m row).isSome) with
      | none => (0,"")
      | some row => (1,s!"x86_64 translation validation: proc '{row.1}': {(problem p m row).getD mismatch}")
    else (status, explainObjectWithPolicy policy wire elf)

@[export mw_lean_check_x86_tv]
def checkX86Tv (tv policy wire elf : ByteArray) : UInt32 := (checkTv tv policy wire elf).1

@[export mw_lean_explain_x86_tv]
def explainX86Tv (tv policy wire elf : ByteArray) : String := (checkTv tv policy wire elf).2

def arguments (s : MachineState) (i : Nat) : Word :=
  match argRegister i with
  | some r => s.regs.get r
  | none => (s.slots (8 * ((i : Int) - 5))).getD 0

def atEntry (s : MachineState) (n : Nat) := inputs (arguments s) s.mem.regions n

theorem entry_abi {p x s n words} (h : PolicyEntry p x n s words) : Abi (atEntry s n) s := by
  refine ⟨h.pc,h.sp,?_,?_⟩
  · intro r; cases r <;> first | exact fun _ => rfl | (simp [regIndex, Reg.toNat])
  · intro k i x hi hx
    have idx : 6 ≤ i ∧ 8 * ((i : Int) - 5) = k := by
      unfold callerArg at hi
      split at hi <;> simp at hi <;> omega
    have no : argRegister i = none := by unfold argRegister; split <;> first | rfl | omega
    simp [atEntry, inputs, arguments, no, idx.2, hx]

theorem entry_cap {p x s n words} (h : PolicyEntry p x n s words) (i : Fin 256) :
    CapValid n s.mem (abiEnv s.regs words) ((atEntry s n) i) (argCap x i) := by
  unfold argCap
  cases e : argRegister i.val with
  | some r => simpa only [atEntry, inputs, arguments, e] using h.caps r
  | none =>
    simp only [atEntry, inputs, arguments, e]
    split
    · rename_i a ha
      obtain ⟨eq,hc⟩ := h.args a (List.mem_of_find?_eq_some ha)
      have off : a.slot.off = 8 * ((i.val : Int) - 5) := by simpa using List.find?_some ha
      rw [← off, eq]
      exact hc
    · trivial

/-- Entry capabilities imply physical separation for every statically disjoint
    field pair used to read through a preceding store. -/
theorem policy_separated {p : PublicPolicy} {name x s n words}
    (found : p.exports.find? (·.name == name) = some x) (h : PolicyEntry p x n s words) :
    Separated (policyShape p name) (atEntry s n) := by
  unfold policyShape
  rw [found]
  intro i off w j pos b diff
  have hi := entry_cap h i
  have hj := entry_cap h j
  change apart (argCap x) i off w j pos b = true at diff
  unfold apart at diff
  split at diff
  · rename_i id size wr fs other len gs ep eq
    rw [ep] at hi
    rw [eq] at hj
    simp only [decide_eq_true_eq] at diff
    obtain ⟨lt,r,hr,_,bi,sz,now,_,_⟩ := hi
    obtain ⟨lt',t,ht,_,bj,sz',now',writable,_⟩ := hj
    have pw : 0 < w.bytes := by cases w <;> decide
    have pb : 0 < b.bytes := by cases b <;> decide
    have addr (v : Word) (k : Nat) (ok : v.toNat + k < 2^64) :
        (v + BitVec.ofNat 64 k).toNat = v.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2^64 by omega), Nat.mod_eq_of_lt ok]
    rw [bi,bj,addr _ _ (by omega),addr _ _ (by omega)]
    by_cases same : id = other
    · subst other
      rw [hr] at ht
      cases ht
      have disj := diff.2.2.resolve_left (fun ne => ne rfl)
      omega
    · have sep := (h.mem.1 id other r t lt lt' same hr ht (.inr (writable rfl))).2 (by omega) (by omega)
      omega
  · contradiction

/-- A returning or trapping execution, for every source-policy entry. There is
    no additional assumption about the certificate, termination or the return. -/
def Executes (p : PublicPolicy) (m : ProgramModule) (row : String × TvSpec) : Prop :=
  ∀ x, p.exports.find? (·.name == row.1) = some x → ∃ b ∈ m.procs, b.name = x.name ∧ b.exported = true ∧
    ∀ s words, PolicyEntry p x b.cert.maxRid s words →
      let ρ := atEntry s b.cert.maxRid
      (∀ fuel, runsSafely b.prog b.cert.maxRid fuel s) ∧
      RunsFor row.2.isVoid b.prog b.cert.maxRid s.mem.regions s (addresses ρ (row.2.eval ρ))

theorem export_total {p m row} (safe : ModulePolicySound p m)
    (checked : ∀ b ∈ m.procs, b.name = Prod.fst row → tvCheckProc row.2 b.prog (policyShape p row.1)) :
    Executes p m row := by
  intro x found
  have hx := List.mem_of_find?_eq_some found
  have name : x.name = row.1 := by simpa using List.find?_some found
  obtain ⟨b,hb,ex,eq,_,_,_,run⟩ := safe.2.2.2.2 x hx
  refine ⟨b,hb,eq,ex,?_⟩
  intro s words h
  have all : ∀ fuel, runsSafely b.prog b.cert.maxRid fuel s := by
    intro fuel
    cases fuel with
    | zero => trivial
    | succ k => exact ((run s words h).2.1 (k+1)).1
  exact ⟨all,tvCheckProc_total (checked b hb (eq.trans name)) (entry_abi h) rfl (policy_separated found h) all⟩

/-- Success binds each graph to the same ELF, .rodata and relocations as the
    safety proof. Internal bodies retain the scalar, conditional refinement. -/
theorem checkX86Tv_sound {tv policy wire elf : ByteArray} (ok : checkX86Tv tv policy wire elf = 0) :
    ∃ specs p m, decodeTvModule tv = some specs ∧ decodePublicPolicy policy = some p ∧
      decodeWireMachModule wire = some m ∧ ObjectCorrespondence p m elf ∧
      ∀ row ∈ specs, permitted p row ∧ Executes p m.toProgramModule row ∧
        ∃ b ∈ m.toProgramModule.procs, b.name = row.1 ∧
          ∀ ρ s, Abi ρ s → ∀ n, ρ = inputs ρ.arg s.mem.regions n →
            Separated (policyShape p row.1) ρ → Refines row.2 b.prog n ρ s := by
  unfold checkX86Tv checkTv at ok
  split at ok <;> try contradiction
  rename_i specs m p ht hm hp
  dsimp only at ok
  split at ok
  · rename_i safe
    split at ok
    case h_2 => simp at ok
    rename_i passed
    obtain ⟨p',m',hp',hm',corr⟩ := checkObjectWithPolicy_status_sound safe
    rw [hm] at hm'; cases hm'
    rw [hp] at hp'; cases hp'
    refine ⟨specs,p,m,ht,hp,hm,corr,?_⟩
    intro row hr
    have h := Array.find?_eq_none.mp passed row hr
    simp only [problem] at h
    split at h
    · contradiction
    rename_i nonempty
    split at h
    · rename_i checked
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filter, beq_iff_eq] at checked
      have all : ∀ b ∈ m.toProgramModule.procs, b.name = row.1 → tvCheckProc row.2 b.prog (policyShape p row.1) :=
        fun b hb eq => checked.2 b ⟨hb,eq⟩
      obtain ⟨_,_,_,_,_,_,_,_,sound⟩ := corr
      refine ⟨checked.1,export_total sound.2 all,?_⟩
      simp only [List.isEmpty_iff] at nonempty
      obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ nonempty
      simp only [List.mem_filter,beq_iff_eq] at hb
      exact ⟨b,hb.1,hb.2,tvCheckProc_sound _ _ (all b hb.1 hb.2)⟩
    contradiction
  · contradiction

end MallowCert.Tv
