import MallowCert.TvFfi

/-!
# Equivalence against exported machine code

A user specifies the mathematical result on words and input fields. The graph
can use a different algorithm. `Matches` relates that result to the exact ELF,
including the final contents of every region. The loader must supply the inputs
(including the contents of any read-only views) at the addresses it maps.

The generated file rechecks `accepted` at elaboration. The soundness theorem
takes acceptance explicitly, so no native evaluation axiom enters its proof.
-/
namespace MallowCert.Spec
open Tv

abbrev Word64 := BitVec 64
abbrev Word32 := BitVec 32
abbrev Word8 := BitVec 8
abbrev LutTable := ByteArray
abbrev Tables := List (Nat × LutTable)
abbrev StructState := Nat → Width → Word64
abbrev Output := Word64 × List (Store Word64)

/-! These rewrite rules let consumers reason directly about BitVec arithmetic
    without unfolding the instruction or register semantics. -/
def byte (c : UInt8) : Word64 := c.toBitVec.zeroExtend 64

open Lang

theorem add64_op (x y : Word64) :
    wordOp .add .w64 .unsigned x y = x + y := by
  simp [wordOp, evalConstBinOp, Width.bits, validWidth, scalarMask]
  bv_decide

theorem or64_op (x y : Word64) :
    wordOp .bitOr .w64 .unsigned x y = x ||| y := by
  simp [wordOp, evalConstBinOp, Width.bits, validWidth, scalarMask]
  bv_decide

theorem lt64_op (x y : Word64) :
    wordOp .lt .w64 .unsigned x y = if x < y then 1 else 0 := by
  simp [wordOp, evalConstBinOp, Width.bits, validWidth, scalarMask, truthWord, lessWord]
  bv_decide

theorem byte_ok (x : UInt8) :
    (evalCast ⟨byte x⟩ .u64 .u8).toBitVec = byte x := by
  simp [byte, evalCast, canonicalWord, scalarMask, isSignedInt, isInt, isFloat, storageBits, signedness]
  bv_decide

theorem sub64_op (x y : Word64) :
    wordOp .sub .w64 .unsigned x y = x - y := by
  simp [wordOp, evalConstBinOp, Width.bits, validWidth, scalarMask]
  bv_decide

theorem mul64_op (x y : Word64) :
    wordOp .mul .w64 .unsigned x y = x * y := by
  simp [wordOp, evalConstBinOp, Width.bits, validWidth, scalarMask]
  bv_decide

theorem shr64_op (x y : Word64) :
    wordOp .shr .w64 .unsigned x y = x >>> (y &&& 63#64) := by
  erw [← alu_eq .shr .w64 x y (.inr rfl)]
  simp only [evalAlu, readBits_w64, writeBits]

theorem gt64_op (x y : Word64) :
    wordOp .gt .w64 .unsigned x y = if y < x then 1 else 0 := by
  simp [wordOp, evalConstBinOp, Width.bits, validWidth, scalarMask, truthWord, lessWord]
  bv_decide

def StructState.words (xs : List Word64) : StructState :=
  fun off _ => xs[off / 8]?.getD 0

def StructState.words32 (xs : List Word32) : StructState :=
  fun off _ => (xs[off / 4]?.getD 0).zeroExtend 64

def LutTable.read (data : LutTable) (w : Width) (off : Word64) : Word64 :=
  let region : Region := ⟨0,data.size,false,false,true,fun i => data[i]?.getD 0,[]⟩
  loadBytesFromRegion region off.toNat w.bytes

def environment (args : List Word64) (structs : List (Nat × StructState)) (tables : Tables) : Env where
  arg := fun i => args[i]?.getD 0
  field := fun i => (structs.lookup i.val).getD (fun _ _ => 0)
  table := fun id w off => LutTable.read ((tables.lookup id).getD .empty) w off

def rodata (p : PublicPolicy) : Tables :=
  (p.publicGlobals.zip p.objects).filterMap fun (g,_,data) =>
    if g.writable then none else some (g.rid,data)

structure Artifact where
  tv : ByteArray
  policy : ByteArray
  cert : ByteArray
  elf : ByteArray

structure AuthenticatedProc where
  artifact : Artifact
  name : String
  graph : TvSpec
  tables : Tables

deriving instance DecidableEq for TvIrProc, TvSpec

/-- Check the exact graph, including stores, and bytes substituted for every
    immutable global. An empty witness or a missing export is never sufficient. -/
def AuthenticatedProc.accepted (a : AuthenticatedProc) : Bool :=
  let b := a.artifact
  match decodeTvModule b.tv, decodePublicPolicy b.policy with
  | some rows, some p =>
    checkX86Tv b.tv b.policy b.cert b.elf == 0 &&
      decide ((a.name,a.graph) ∈ rows) && (p.exports.find? (·.name == a.name)).isSome &&
      decide (rodata p = a.tables)
  | _,_ => false

/-- The loader maps the bytes authenticated in the ELF at each immutable
    global. This says nothing about an implementation's index or its result. -/
def Loaded (tables : Tables) (actual : Env) : Prop :=
  ∀ id data, tables.lookup id = some data → ∀ (w : Width) (off : Word64), off.toNat + w.bytes ≤ data.size →
    actual.table id w off = LutTable.read data w off

/-- Only the inputs actually used by a path have to be supplied. In particular
    a dead arm cannot require an out-of-range read. The memory model can contain
    overlapping read-only views, so equality at a table read is a loader contract. -/
def Provides (actual user : Env) : TvIrProc → Prop
  | .const _ => True
  | .param i => actual i = user i
  | .cast _ x | .bitNot x => Provides actual user x
  | .bin _ _ _ x y => Provides actual user x ∧ Provides actual user y
  | .branch c t f => Provides actual user c ∧
    (if c.value user != 0 then Provides actual user t else Provides actual user f)
  | .memRead i off w => actual.field i off w = user.field i off w
  | .lutRead id w off => Provides actual user off ∧
    actual.table id w (off.value user) = user.table id w (off.value user)

theorem Provides.value {actual user : Env} {p : TvIrProc} (h : Provides actual user p) :
    p.value actual = p.value user := by
  induction p <;> simp only [Provides, TvIrProc.value] at *
  · exact h
  · rename_i ih; rw [ih h]
  · rename_i ih; rw [ih h]
  · rename_i l r; rw [l h.1,r h.2]
  · rename_i c t f; rw [c h.1]
    obtain ⟨_,h⟩ := h
    split <;> rename_i hc <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    · exact t h
    · exact f h
  · exact h
  · rename_i ih; rw [ih h.1, h.2]

def Supplied (graph : TvSpec) (actual user : Env) : Prop :=
  Provides actual user graph.pre ∧
    (graph.pre.value user ≠ 0 → Provides actual user graph.body ∧
      ∀ x ∈ graph.writes, Provides actual user x.2.2.2)

theorem Supplied.eval {p : TvSpec} {actual user : Env} (h : Supplied p actual user) :
    p.eval actual = p.eval user := by
  unfold TvSpec.eval
  rw [h.1.value]
  split
  · rfl
  · rename_i live
    obtain ⟨body,writes⟩ := h.2 live
    rw [body.value]
    congr 2
    apply List.map_congr_left
    rintro ⟨i,off,w,x⟩ hx
    dsimp only
    rw [(writes _ hx).value]

/-- Equality of a pure output and execution of an authenticated export.
    Stores in the result are newest first. `Written.bytes` gives the byte-level
    postcondition, including padding and the frame outside those stores. -/
def Matches (a : AuthenticatedProc) (user : Env) (result : Tv.Result) : Prop :=
  ∃ p m x b, decodePublicPolicy a.artifact.policy = some p ∧
    decodeWireMachModule a.artifact.cert = some m ∧
    ObjectCorrespondence p m a.artifact.elf ∧ rodata p = a.tables ∧
    x ∈ p.exports ∧ x.name = a.name ∧ b ∈ m.toProgramModule.procs ∧ b.name = a.name ∧
    b.exported = true ∧ ∀ s words, PolicyEntry p x b.cert.maxRid s words →
      let actual := atEntry s b.cert.maxRid
      (∀ fuel, runsSafely b.prog b.cert.maxRid fuel s) ∧
      (Supplied a.graph actual user →
        Runs b.prog b.cert.maxRid s.mem.regions s (addresses actual result))

theorem AuthenticatedProc.sound {a : AuthenticatedProc} (ok : a.accepted) (user : Env) :
    Matches a user (a.graph.eval user) := by
  unfold accepted at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i rows p ht hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨check,member⟩,x,found⟩,tables⟩ := ok
  have hx := List.mem_of_find?_eq_some found
  have name : x.name = a.name := by simpa using List.find?_some found
  obtain ⟨rows',p',m,ht',hp',hm,corr,cert⟩ := checkX86Tv_sound check
  rw [ht] at ht'; cases ht'
  rw [hp] at hp'; cases hp'
  obtain ⟨b,hb,eq,ex,run⟩ := (cert _ member).2.1 x found
  refine ⟨p,m,x,b,hp,hm,corr,tables,hx,name,hb,eq.trans name,ex,?_⟩
  intro s words entry
  have h := run s words entry
  exact ⟨h.1, fun args => by rw [← args.eval]; exact h.2⟩

theorem scalar_sound {a : AuthenticatedProc} (ok : a.accepted) (scalar : a.graph.writes = [])
    (user : Env) : Matches a user (((a.graph.eval user).map Prod.fst).map fun v => (v, [])) := by
  have h := AuthenticatedProc.sound ok user
  unfold TvSpec.eval at *
  rw [scalar] at h ⊢
  split at h <;> rename_i hc <;> simp only [hc, ↓reduceIte, Option.map_some, Option.map_none] <;> exact h

end MallowCert.Spec
