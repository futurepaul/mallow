import MallowCert.X86.CfgTvFfi

/-! Executable CFG specifications for exact ELF objects. Every observation is
checked before its response is used. Replies are indexed by block visit and
effect number so repeated loads and calls need not return the same word. -/
namespace MallowCert.Spec
open Core.CfgTv X86.Cfg

abbrev Word64 := BitVec 64
abbrev Word32 := BitVec 32
abbrev Word8 := BitVec 8
def byte (c : UInt8) : Word64 := c.toBitVec.zeroExtend 64

theorem add64_op (x y z : Word64) : eval (.alu .add .w64) x y z = x + y := by
  simp [eval, evalAlu, full, writeBits]

theorem sub64_op (x y z : Word64) : eval (.alu .sub .w64) x y z = x - y := by
  simp [eval, evalAlu, full, writeBits]

theorem or64_op (x y z : Word64) : eval (.alu .or .w64) x y z = x ||| y := by
  simp [eval, evalAlu, full, writeBits]

theorem mul64_op (x y z : Word64) : eval (.mul .w64) x y z = x * y := by
  simp [eval, full, writeBits]

theorem shr64_op (x y z : Word64) : eval (.alu .shr .w64) x y z = x >>> (y &&& 63#64) := by
  simp [eval, evalAlu, full, writeBits]

theorem lt64_op (x y z : Word64) :
    eval (.cmp .ltU .w64) x y z = if x < y then 1 else 0 := by
  simp [eval, evalCond, cmpFlags, full, BitVec.lt_def]

theorem gt64_op (x y z : Word64) :
    eval (.cmp .gtU .w64) x y z = if y < x then 1 else 0 := by
  have mask (a : Word64) : a &&& Width.w64.mask64 = a := full a
  simp [eval, evalCond, cmpFlags, full, mask, BitVec.lt_def,
    ← BitVec.toNat_inj]
  split <;> split <;> first | rfl | omega

theorem byte_ok (x : UInt8) : readBits .w8 (byte x) = byte x := by
  apply BitVec.eq_of_toNat_eq
  change ((byte x).toNat &&& (2^8 - 1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
  simpa [byte] using x.toNat_lt

abbrev Tables := List (Nat × ByteArray)

def rodata (p : PublicPolicy) : Tables :=
  (p.publicGlobals.zip p.objects).filterMap fun (g,_,data) =>
    if g.writable then none else some (g.rid,data)

structure Artifact where
  policy : ByteArray
  cert : ByteArray
  cfg : ByteArray
  elf : ByteArray

deriving instance DecidableEq for IrOp, Edge, Exit, Block, CfgIrProc, Cut, BlockHomeCert, Witness

def Artifact.lookup (a : Artifact) (name : String) : Option Witness := do
  let m ← decodeWireMachModule a.cert
  if !(m.procs.all fun b => b.name != name || b.exported) then none else
    (← decode a.cfg m).find? (·.name == name)

structure Proc where
  artifact : Artifact
  name : String
  graph : Witness
  tables : Tables

/-- Quotation of the decoded graph is untrusted. Recheck it, the public name,
    read-only data, certificate and final bytes, including every other CFG row. -/
def Proc.accepted (a : Proc) : Bool :=
  let b := a.artifact
  match decodeX86Policy b.policy with
  | none => false
  | some p =>
    let pol := p.base.toPublicPolicy
    status b.cfg b.policy b.cert b.elf == 0 &&
      decide (b.lookup a.name = some a.graph) &&
      (pol.exports.find? (·.name == a.name)).isSome &&
      decide (rodata pol = a.tables)

inductive Trace where
  | stop
  | ret (result : Option Word64)
  | effect (event : Event) (args : List Word64) (reply : Word64) (rest : Trace)
  deriving Repr

abbrev Replies := Nat → Values

def blockTrace (v r : Values) (next : Nat → Values → Trace) : Plan Op → Trace
  | .record _ _ _ p => blockTrace v r next p
  | .effect e xs k p => .effect e (xs.map (Term.eval eval v r)) (r k) (blockTrace v r next p)
  | .test c y n => if c.eval eval v r != 0 then blockTrace v r next y else blockTrace v r next n
  | .ret x => .ret (x.map (Term.eval eval v r))
  | .jump d env => next d (fun id => ((env id).map (Term.eval eval v r)).getD 0)

/-- Fuel counts block visits. Exhaustion yields a prefix, never a return. -/
def run (w : Witness) : Nat → Nat → Values → Replies → Trace
  | 0, _, _, _ => .stop
  | n+1, b, v, r =>
    let m := model #[] 0
    match w.ir.blocks[b]?, w.cert.cuts[b]? with
    | some block, some cut =>
      match summary m.lang w.ir block (inputs m cut.live) with
      | some p => blockTrace v (r 0) (fun d u => run w n d u (fun i => r (i+1))) p
      | none => .stop
    | _, _ => .stop

def arguments (w : Witness) (args : List Word64) : Values := fun id =>
  ((w.ir.params.zip args).lookup id).getD 0

def Proc.trace (a : Proc) (fuel : Nat) (args : List Word64) (r : Replies) : Trace :=
  run a.graph fuel 0 (arguments a.graph args) r

/-- Observable refinement for successful steps of the concrete x86 model.
    Silent instructions can stutter only finitely. Each effect checks its
    operands unconditionally and continues for the supplied response. -/
inductive Realizes (code : Array Insn) (rid : Nat) : MachineState → Trace → Prop where
  | stop {s} : Realizes code rid s .stop
  | silent {s i p} : code[s.pc]? = some i →
      (∀ t, transitions code rid s i t → silent i) →
      (∀ t, transitions code rid s i t → Realizes code rid t p) → Realizes code rid s p
  | effect {s i e xs x p} : code[s.pc]? = some i →
      (∀ t, transitions code rid s i t → observe s i e xs) →
      (∀ t, transitions code rid s i t → response s i t = x → Realizes code rid t p) →
      Realizes code rid s (.effect e xs x p)
  | ret {s i x} : code[s.pc]? = some i → (∀ t, transitions code rid s i t → i = .ret) →
      (∀ a, x = some a → s.regs.get .rax = a) → Realizes code rid s (.ret x)

private theorem block_sound {code rid h v r post s p next}
    (ok : Implements (model code rid) code h v r post s p)
    (ih : ∀ d u t, post d u t → Realizes code rid t (next d u)) :
    Realizes code rid s (blockTrace v r next p) := by
  induction ok with
  | record _ _ _ _ rec => exact rec
  | edge h => exact ih _ _ _ h
  | silent pc fetch obs _ rec => exact .silent (pc.symm ▸ fetch) obs rec
  | effect pc fetch obs _ rec => exact .effect (pc.symm ▸ fetch) obs rec
  | test pc fetch obs _ rec =>
    apply Realizes.silent (pc.symm ▸ fetch) obs
    intro t ht
    have h := rec t ht
    simp only [model] at h
    rw [blockTrace]
    split <;> rename_i cond <;> simp only [cond, ↓reduceIte] at h <;> exact h
  | ret pc fetch ret val =>
    refine .ret (pc.symm ▸ fetch) ret ?_
    intro x hx
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp hx
    exact val e he

private theorem run_sound {w : Witness} {code rid n b v s}
    (sim : Simulates (model code rid) w.ir code w.cert n b v s) (r : Replies) :
    Realizes code rid s (run w n b v r) := by
  induction n generalizing b v s r with
  | zero => exact .stop
  | succ n ih =>
    rw [Simulates] at sim
    obtain ⟨_,_,block,cut,p,hb,hc,hp,ok⟩ := sim
    change summary (model #[] 0).lang w.ir block (inputs (model #[] 0) cut.live) = some p at hp
    simp only [run,hb,hc,hp]
    exact block_sound (ok _) (fun _ _ _ h => ih h _)

/-- The named public symbol in the exact ELF implements this trace at every
    entry with the specified ABI words. ObjectCorrespondence also carries
    the module safety theorem for policy-conforming entries. -/
def Matches (a : Proc) (args : List Word64) (out : Trace) : Prop :=
  ∃ p m b, decodeX86Policy a.artifact.policy = some p ∧
    decodeWireMachModule a.artifact.cert = some m ∧
    ObjectCorrespondence p.base.toPublicPolicy m a.artifact.elf ∧
    rodata p.base.toPublicPolicy = a.tables ∧
    (∃ x ∈ p.base.toPublicPolicy.exports, x.name = a.name) ∧
    b ∈ m.procs ∧ b.name = a.name ∧ b.exported = true ∧
    ∀ s : MachineState, s.pc = 0 →
      (∀ arg ∈ a.graph.ir.params.zip (passed a.graph.ir.params.length),
        value s arg.2 = arguments a.graph args arg.1) →
      Realizes (b.toBundle m).prog b.cert.maxRid s out

theorem Proc.sound {a : Proc} (ok : a.accepted) (fuel : Nat) (args : List Word64) (r : Replies) :
    Matches a args (a.trace fuel args r) := by
  unfold accepted at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨check,found⟩,x,hx⟩,tables⟩ := ok
  obtain ⟨obj,m,ws,hm,hw,valid⟩ := status_sound check
  obtain ⟨_,_,hp',hm',corr,_⟩ := checkObject_extended obj
  rw [hp] at hp'; cases hp'
  rw [hm] at hm'; cases hm'
  simp [Artifact.lookup,hm,hw] at found
  obtain ⟨exports,found⟩ := found
  have named : a.graph.name = a.name := by simpa using List.find?_some found
  obtain ⟨b,hb,name,tv⟩ := valid _ (List.mem_of_find?_eq_some found)
  refine ⟨p,m,b,hp,hm,corr,tables,⟨x,List.mem_of_find?_eq_some hx,
    by simpa using List.find?_some hx⟩,hb,name.trans named,?_,?_⟩
  · exact exports b hb (name.trans named)
  intro s pc live
  exact run_sound ((x86_checkObject_cfg_tv_sound corr hb tv).2 fuel _ s pc live) r

#print axioms Proc.sound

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
