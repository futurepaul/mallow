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
abbrev VoidOutput := List (Store Word64)
abbrev Output := Word64 × VoidOutput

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

@[simp] theorem mulhi64_op (x y : Word64) :
    wordOp .mulhi .w64 .unsigned x y = mulhi x y := by
  simp [wordOp]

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
        RunsFor a.graph.isVoid b.prog b.cert.maxRid s.mem.regions s (addresses actual result))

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

/-- Void procedures have an observable store trace and no observable register.
    The outer option distinguishes a trapped precondition from a successful RET. -/
def MatchesVoid (a : AuthenticatedProc) (user : Env) (writes : Option VoidOutput) : Prop :=
  a.graph.isVoid ∧ ∃ out, Matches a user out ∧ out.map Prod.snd = writes

theorem void_sound {a : AuthenticatedProc} (ok : a.accepted) (void : a.graph.isVoid)
    (user : Env) : MatchesVoid a user ((a.graph.eval user).map Prod.snd) :=
  ⟨void, _, AuthenticatedProc.sound ok user, rfl⟩

/-- A proof about a real callee activation, with concrete addresses. A void
    callee exposes its writes but does not specify the register at RET. -/
def CalleeSpec (c : ProcBundle) (s : MachineState) (ret : Option Word64) (ws : List Update) : Prop :=
  RunsFor ret.isNone c.prog c.cert.maxRid s.mem.regions s (some (ret.getD 0,ws))

theorem CalleeSpec.of_refines {c : ProcBundle} {p ρ s v ws}
    (h : Refines p c.prog c.cert.maxRid ρ s)
    (safe : ∀ fuel, runsSafely c.prog c.cert.maxRid fuel s)
    (result : addresses ρ (p.eval ρ) = some (v,ws)) :
    CalleeSpec c s (if p.isVoid then none else some v) ws := by
  have run := h.total safe
  rw [result] at run
  cases hv : p.isVoid <;> rw [hv] at run <;> exact run

/-- Only a body with no further calls can be lifted directly from the local
    oracle semantics. Compose successive calls with ModuleSteps.trans. -/
def Leaf (c : ProcBundle) : Prop :=
  ∀ (pc : Nat) name io args tail bound, c.prog[pc]? ≠ some (Insn.callSafe name io args tail bound)

inductive ModuleSteps (m : ProgramModule) (bytes : Int → UInt8) : ModuleState → ModuleState → Prop
  | refl {q} : ModuleSteps m bytes q q
  | step {q t u} : stepModule m q bytes = .next t → ModuleSteps m bytes t u → ModuleSteps m bytes q u

theorem ModuleSteps.trans {m bytes q t u} (left : ModuleSteps m bytes q t)
    (right : ModuleSteps m bytes t u) : ModuleSteps m bytes q u := by
  induction left with
  | refl => exact right
  | step h _ ih => exact .step h (ih right)

private theorem leaf_return {m : ProgramModule} {c : ProcBundle} {s : MachineState}
    {start v ws} (leaf : Leaf c) (run : Runs c.prog c.cert.maxRid start s (some (v,ws)))
    (bytes : Int → UInt8) (frame : CallFrame) (rest : List CallFrame) :
    ∃ t, ModuleSteps m bytes ⟨c,s,frame::rest,none⟩
        ⟨frame.caller,resume frame.caller frame.saved frame.regionMap t,rest,frame.path⟩ ∧
      t.regs.get .rax = v ∧ Written c.cert.maxRid start ws t.mem.regions := by
  have localOnly (a : MachineState) :
      stepModule m ⟨c,a,frame::rest,none⟩ bytes = localStep ⟨c,a,frame::rest,none⟩ := by
    unfold stepModule
    split
    · rename_i h; exact (leaf _ _ _ _ _ _ h).elim
    rfl
  generalize he : some (v,ws) = out at run
  induction run with
  | trap => contradiction
  | @halt t _ halt writes =>
    cases he
    refine ⟨t,.step ?_ .refl,rfl,writes⟩
    rw [localOnly]
    simp only [localStep, halt, finishTail, returnModule]
  | next step _ ih =>
    obtain ⟨t,path,value,writes⟩ := ih he
    refine ⟨t,.step ?_ path,value,writes⟩
    rw [localOnly]
    simp only [localStep, step]

/-- At an ordinary internal CALL, enter the actual target, execute its proved
    steps, then pop the saved frame. The region map transfers exactly the
    uniquely borrowed regions and preserves every unmapped caller region. -/
theorem CalleeSpec.callSafe {m : ProgramModule} {q : ModuleState} {c : ProcBundle}
    {name io args bound a e bytes ret ws}
    (call : q.cur.prog[q.active.pc]? = some (.callSafe name io args false bound))
    (target : m.procs.find? (·.name == name) = some c)
    (site : q.cur.cert.invs[q.active.pc]? = some a) (entry : c.cert.invs[0]? = some e)
    (leaf : Leaf c)
    (proved : CalleeSpec c (invoke q.active (buildCalleeMem (regionMap a e c) q.active.mem) bytes) ret ws) :
    let ρ := regionMap a e c
    ∃ returned : Regions, ∃ t : MachineState,
      ModuleSteps m bytes q {q with active := t} ∧ t.pc = q.active.pc + 1 ∧
      (∀ v, ret = some v → t.regs.get .rax = v) ∧
      Written c.cert.maxRid (buildCalleeMem ρ q.active.mem).regions ws returned ∧
      ∀ j, t.mem.regions j = match ρ.inverse j with
        | some i => returned i
        | none => q.active.mem.regions j := by
  let ρ := regionMap a e c
  let initial := invoke q.active (buildCalleeMem ρ q.active.mem) bytes
  have result : ∃ v, Runs c.prog c.cert.maxRid initial.mem.regions initial (some (v,ws)) ∧
      ∀ x, ret = some x → v = x := by
    cases ret with
    | none =>
      obtain ⟨v,run⟩ := proved
      exact ⟨v,run,by simp⟩
    | some v => exact ⟨v,proved,by simp⟩
  obtain ⟨v,run,eq⟩ := result
  obtain ⟨t,path,value,writes⟩ := leaf_return (m := m) leaf run bytes
    ⟨q.cur,q.active,ρ,q.path⟩ q.frames
  refine ⟨t.mem.regions,resume q.cur q.active ρ t,.step ?_ path,rfl,?_,writes,fun _ => rfl⟩
  · simp only [stepModule,call,target,site,entry,enterModule, Bool.false_eq_true, ↓reduceIte]
    rfl
  · exact fun x hx => value.trans (eq x hx)

/-- A Mallow slice of u8 has the same external representation as lean-web. -/
abbrev ByteSlice := ByteArray

theorem bytes_toList (bytes : ByteSlice) : bytes.toList = bytes.data.toList := by
  have aux (i : Nat) (acc : List UInt8) :
      ByteArray.toList.loop bytes i acc = acc.reverse ++ bytes.data.toList.drop i := by
    generalize he : bytes.size - i = n
    induction n generalizing i acc with
    | zero =>
      rw [ByteArray.toList.loop, ite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega),
        List.append_nil]
    | succ n ih =>
      have hi : i < bytes.size := by omega
      have h : i < bytes.data.toList.length := by simpa using hi
      have get : bytes.get! i = bytes.data.toList[i] := by
        rw [Array.getElem_toList]
        exact getElem!_pos bytes.data i hi
      rw [ByteArray.toList.loop, ite_eq_left hi, ih _ _ (by omega), get,
        List.drop_eq_getElem_cons h, List.reverse_cons, List.append_assoc, List.singleton_append]
  exact aux 0 []

/-- The observable state at index i may come from any implementation.
    The one-step equation is required only on reachable in-bounds indices. -/
theorem byteSlice_fold {S : Type} (bytes : ByteSlice) (step : S → UInt8 → S)
    (init : S) (state : Nat → S) (start : state 0 = init)
    (next : ∀ i (hi : i < bytes.size), state (i+1) = step (state i) bytes[i]) :
    state bytes.size = bytes.toList.foldl step init := by
  have prefixEq (i : Nat) (bound : i ≤ bytes.size) :
      state i = (bytes.data.toList.take i).foldl step init := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      have hi : i < bytes.size := bound
      have h : i < bytes.data.toList.length := by simpa using hi
      rw [next i hi, ih (by omega), List.take_succ_eq_append_getElem h,
        List.foldl_append, List.foldl_cons, List.foldl_nil, Array.getElem_toList]
      rfl
  rw [bytes_toList, prefixEq _ (Nat.le_refl _), List.take_of_length_le (by simp)]

/-- A chunk proof uses the same scalar step and includes a short final chunk.
    ByteArray.extract clamps the end at the slice length. -/
theorem byteSlice_chunks {S : Type} (bytes : ByteSlice) (step : S → UInt8 → S)
    (init : S) (state : Nat → S) (stride count : Nat) (cover : bytes.size ≤ count * stride)
    (start : state 0 = init)
    (next : ∀ i, i < count → state (i+1) =
      (bytes.extract (i * stride) ((i+1) * stride)).toList.foldl step (state i)) :
    state count = bytes.toList.foldl step init := by
  have prefixEq (i : Nat) (bound : i ≤ count) :
      state i = (bytes.data.toList.take (i * stride)).foldl step init := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      rw [next i bound, ih (by omega), bytes_toList, ByteArray.data_extract,
        Array.toList_extract, List.extract, Nat.succ_mul, Nat.add_sub_cancel_left,
        List.take_add, List.foldl_append]
  rw [bytes_toList, prefixEq _ (Nat.le_refl _), List.take_of_length_le (by simpa using cover)]

end MallowCert.Spec
