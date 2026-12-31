import MallowCert.Tv
import MallowCert.Object
import MallowCert.Wire
import MallowCert.Ffi

namespace MallowCert.Tv
open Lang WireReader

abbrev TvModule := Array (String × TvSpec)

/- MWT1, little endian. Proc names are length-prefixed UTF-8. Each proc
   contains a topologically ordered arena, followed by the indices of its
   precondition (constant 1 without guarded `requires` clauses) and its body.
   References are strictly backward. Bound expanded size too, so a short
   sequence of repeated references cannot force exponential validation. -/
private def index : WireDecode Nat := do return (← u32).toNat

private def readProc : WireDecode TvSpec := do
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
        let some op := #[ConstBinOp.add,.sub,.mul,.div,.rem,.bitAnd,.bitOr,.bitXor,.shl,.shr,.sar,
          .eq,.ne,.lt,.le,.gt,.ge,.and,.or][(← byte).toNat]? | failure
        let w ← match ← byte with
          | 32 => pure Width.w32 | 64 => pure Width.w64 | _ => failure
        let sign ← match ← byte with
          | 0 => pure Signedness.unsigned | 1 => pure Signedness.signed | _ => failure
        let (x,c,d) ← ref
        let (y,e,f) ← ref
        pure (.bin op w sign x y,c+e+1,max d f + 1)
      | 5 => do
        let (p,c,d) ← ref
        let (x,e,f) ← ref
        let (y,g,h) ← ref
        pure (.branch p x y,c+e+g+1,max d (max f h) + 1)
      | _ => failure
    guard (node.2.1 ≤ 131072 && node.2.2 ≤ 1024)
    nodes := nodes.push node
  let some (pre,_,_) := nodes[← index]? | failure
  let some (body,_,_) := nodes[← index]? | failure
  return {pre, body}

private def readModule : WireDecode TvModule := do
  guard ((← u32) == 0x3154574d)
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
    out := out.push (name, ← readProc)
  guard ((← get).remaining == 0)
  return out

def decodeTvModule (bytes : ByteArray) : Option TvModule :=
  (readModule.run {bytes}).map Prod.fst

def mismatch := "return value mismatch between source IR and emitted machine code"

def problem (m : WireMachModule) (row : String × TvSpec) : Option String :=
  match m.toProgramModule.procs.find? (·.name == row.1) with
  | none => some "missing procedure in ELF"
  | some b => if tvCheckProc row.2 b.prog then none else some mismatch

def checkTv (tv policy wire elf : ByteArray) : UInt32 × String :=
  match decodeTvModule tv, decodeWireMachModule wire with
  | none, _ => (2,"malformed MWT1 or language schema mismatch")
  | _, none => (2,"malformed MWC1")
  | some specs, some m =>
    let status := checkObjectWithPolicy policy wire elf
    if status = 0 then
      match specs.find? (fun row => (problem m row).isSome) with
      | none => (0,"")
      | some row => (1,s!"x86_64 translation validation: proc '{row.1}': {(problem m row).getD mismatch}")
    else (status, explainObjectWithPolicy policy wire elf)

@[export mw_lean_check_x86_tv]
def checkX86Tv (tv policy wire elf : ByteArray) : UInt32 := (checkTv tv policy wire elf).1

@[export mw_lean_explain_x86_tv]
def explainX86Tv (tv policy wire elf : ByteArray) : String := (checkTv tv policy wire elf).2

/-- The exported success status binds every source entry to the very module
    whose encoding, relocations and policy have been checked against ELF. -/
theorem checkX86Tv_sound {tv policy wire elf : ByteArray} (ok : checkX86Tv tv policy wire elf = 0) :
    ∃ specs p m, decodeTvModule tv = some specs ∧ decodePublicPolicy policy = some p ∧
      decodeWireMachModule wire = some m ∧ ObjectCorrespondence p m elf ∧
      ∀ row ∈ specs, ∃ b, m.toProgramModule.procs.find? (·.name == row.1) = some b ∧
        ∀ ρ s, Abi ρ s → ∀ n, Refines row.2 b.prog n ρ s := by
  unfold checkX86Tv checkTv at ok
  split at ok <;> try contradiction
  rename_i specs m ht hm
  dsimp only at ok
  split at ok
  · rename_i safe
    split at ok
    case h_2 => simp at ok
    rename_i passed
    obtain ⟨p,m',hp,hm',corr⟩ := checkObjectWithPolicy_status_sound safe
    rw [hm] at hm'
    cases hm'
    refine ⟨specs,p,m,ht,hp,hm,corr,?_⟩
    intro row hr
    have h := Array.find?_eq_none.mp passed row hr
    simp only [problem] at h
    split at h
    · contradiction
    rename_i b found
    split at h
    · exact ⟨b,found,tvCheckProc_sound _ _ (by assumption)⟩
    contradiction
  · contradiction

end MallowCert.Tv
