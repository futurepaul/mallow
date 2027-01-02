import MallowCert.Arm64.CfgTvFfi
import MallowCert.Wasm.CfgTvFfi
import MallowCert.Ptx.CfgTvFfi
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
  | trap
  | effect (event : Event) (args : List Word64) (reply : Word64) (rest : Trace)
  deriving Repr

abbrev Replies := Nat → Values

def blockTraceWith {O : Type} (eval : Algebra O) (v r : Values) (next : Nat → Values → Trace) : Plan O → Trace
  | .record _ _ _ p => blockTraceWith eval v r next p
  | .effect e xs k p => .effect e (xs.map (Term.eval eval v r)) (r k) (blockTraceWith eval v r next p)
  | .test c y n => if c.eval eval v r != 0 then blockTraceWith eval v r next y else blockTraceWith eval v r next n
  | .switch x d cs =>
    match cs[(x.eval eval v r).toNat]? with
    | some (.jump dest env) => next dest (fun id => ((env id).map (Term.eval eval v r)).getD 0)
    | some (.tailCall name xs) => .effect (.tailCall name) (xs.map (Term.eval eval v r)) 0 .stop
    | none => blockTraceWith eval v r next d
  | .tailCall name xs => .effect (.tailCall name) (xs.map (Term.eval eval v r)) 0 .stop
  | .ret x => .ret (x.map (Term.eval eval v r))
  | .trap => .trap
  | .jump d env => next d (fun id => ((env id).map (Term.eval eval v r)).getD 0)

abbrev blockTrace := blockTraceWith eval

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
  | trap {s i} : code[s.pc]? = some i → (model code rid).trapping i →
      Realizes code rid s .trap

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
    dsimp only [blockTrace, blockTraceWith]
    split <;> rename_i cond <;> simp only [cond, ↓reduceIte] at h <;> exact h
  | @switch _ _ _ x _ cs pc fetch obs _ rec =>
    apply Realizes.silent (pc.symm ▸ fetch) obs
    intro t ht
    have h := rec t ht
    simp only [model] at h
    dsimp only [blockTrace, blockTraceWith]
    cases hcase : cs[(Term.eval eval v r x).toNat]? with
    | none => simpa only [hcase] using h
    | some tgt => cases tgt <;> simpa only [hcase, PlanTarget.toPlan, blockTrace, blockTraceWith] using h
  | tailCall pc fetch obs =>
    exact .effect (pc.symm ▸ fetch) obs (fun _ _ _ => .stop)
  | @tailCallTable _ _ _ x _ targets _ pc fetch obs =>
    dsimp only [blockTrace, blockTraceWith]
    rw [List.getElem?_map]
    cases hcase : targets[(Term.eval eval v r x).toNat]? with
    | none =>
      simp only [Option.map_none]
      exact .effect (pc.symm ▸ fetch) (fun t ht => by simpa [model, hcase] using obs t ht) (fun _ _ _ => .stop)
    | some nm =>
      simp only [Option.map_some]
      exact .effect (pc.symm ▸ fetch) (fun t ht => by simpa [model, hcase] using obs t ht) (fun _ _ _ => .stop)
  | ret pc fetch ret val =>
    refine .ret (pc.symm ▸ fetch) ret ?_
    intro x hx
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp hx
    exact val e he
  | trap pc fetch trap => exact .trap (pc.symm ▸ fetch) trap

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


/-! A shared trace projection for A6T1 and W3T1. Only the executable
    graph and its input bindings are quoted. The complete witness (including
    call targets) is recovered independently from the checked bytes. -/
variable {O R S A I : Type}

structure Graph (O R : Type) where
  ir : CfgIrProc O
  cuts : Array (Cut R)
  deriving DecidableEq, Repr

def Graph.args (g : Graph O R) (xs : List Word64) : Values := fun id =>
  ((g.ir.params.zip xs).lookup id).getD 0

def Graph.run (g : Graph O R) (lang : Language O) (seed : Bindings R → Terms O) :
    Nat → Nat → Values → Replies → Trace
  | 0, _, _, _ => .stop
  | n+1, b, v, r =>
    match g.ir.blocks[b]?, g.cuts[b]? with
    | some block, some cut =>
      match summary lang g.ir block (seed cut.live) with
      | some p => blockTraceWith lang.eval v (r 0)
          (fun d u => g.run lang seed n d u (fun i => r (i+1))) p
      | none => .stop
    | _, _ => .stop

inductive ImplementsTrace (m : MachineModel O R S A I) (code : Array I) : S → Trace → Prop where
  | stop {s} : ImplementsTrace m code s .stop
  | silent {s pc i p} : m.atPC s pc → code[pc]? = some i →
      (∀ t, m.step s i t → m.silent i) →
      (∀ t, m.step s i t → ImplementsTrace m code t p) → ImplementsTrace m code s p
  | effect {s pc i e xs x p} : m.atPC s pc → code[pc]? = some i →
      (∀ t, m.step s i t → m.observe s i e xs) →
      (∀ t, m.step s i t → m.response s i t = x → ImplementsTrace m code t p) →
      ImplementsTrace m code s (.effect e xs x p)
  | ret {s pc i x} : m.atPC s pc → code[pc]? = some i →
      (∀ t, m.step s i t → m.returning i) →
      (∀ a, x = some a → m.value s m.result = a) → ImplementsTrace m code s (.ret x)
  | trap {s pc i} : m.atPC s pc → code[pc]? = some i → m.trapping i →
      ImplementsTrace m code s .trap

private theorem plan_sound {m : MachineModel O R S A I} {code h v r post s p next}
    (ok : Implements m code h v r post s p)
    (ih : ∀ d u t, post d u t → ImplementsTrace m code t (next d u)) :
    ImplementsTrace m code s (blockTraceWith m.lang.eval v r next p) := by
  induction ok with
  | record _ _ _ _ rec => exact rec
  | edge h => exact ih _ _ _ h
  | silent pc fetch obs _ rec => exact .silent pc fetch obs rec
  | effect pc fetch obs _ rec => exact .effect pc fetch obs rec
  | test pc fetch obs _ rec =>
    apply ImplementsTrace.silent pc fetch obs
    intro t ht
    have h := rec t ht
    dsimp only [blockTraceWith]
    split <;> rename_i cond <;> simp only [cond, ↓reduceIte] at h <;> exact h
  | @switch _ _ _ x _ cs pc fetch obs _ rec =>
    apply ImplementsTrace.silent pc fetch obs
    intro t ht
    have h := rec t ht
    dsimp only [blockTraceWith]
    cases hcase : cs[(Term.eval m.lang.eval v r x).toNat]? with
    | none => simpa only [hcase] using h
    | some tgt => cases tgt <;> simpa only [hcase, PlanTarget.toPlan, blockTraceWith] using h
  | tailCall pc fetch obs =>
    exact .effect pc fetch obs (fun _ _ _ => .stop)
  | @tailCallTable _ _ _ x _ targets _ pc fetch obs =>
    dsimp only [blockTraceWith]
    rw [List.getElem?_map]
    cases hcase : targets[(Term.eval m.lang.eval v r x).toNat]? with
    | none =>
      simp only [Option.map_none]
      exact .effect pc fetch (fun t ht => by simpa [hcase] using obs t ht) (fun _ _ _ => .stop)
    | some nm =>
      simp only [Option.map_some]
      exact .effect pc fetch (fun t ht => by simpa [hcase] using obs t ht) (fun _ _ _ => .stop)
  | ret pc fetch ret val =>
    refine .ret pc fetch ret ?_
    intro x hx
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp hx
    exact val e he
  | trap pc fetch trap => exact .trap pc fetch trap

private theorem graph_sound {m : MachineModel O R S A I} {ir code h n b v s}
    (sim : Simulates m ir code h n b v s) (r : Replies) :
    ImplementsTrace m code s ((Graph.mk ir h.cuts).run m.lang (inputs m) n b v r) := by
  induction n generalizing b v s r with
  | zero => exact .stop
  | succ n ih =>
    rw [Simulates] at sim
    obtain ⟨_,_,block,cut,p,hb,hc,hp,ok⟩ := sim
    simp only [Graph.run,hb,hc,hp]
    exact plan_sound (ok _) (fun _ _ _ h => ih h _)

structure Binary where
  policy : ByteArray
  cert : ByteArray
  cfg : ByteArray
  bytes : ByteArray

abbrev Arm64Graph := Graph Arm64.Cfg.Op Arm64.Arm64Reg
abbrev WasmGraph := Graph Wasm.Cfg.Op Nat

structure Arm64Proc where
  artifact : Binary
  name : String
  graph : Arm64Graph

structure WasmProc where
  artifact : Binary
  name : String
  graph : WasmGraph

namespace Arm64Proc
open Arm64

def publicRow (o : ObjectSpec) (name : String) (w : Arm64.Cfg.Witness) : Bool :=
  w.name == name && o.symbols.any fun s =>
    s.exported && s.shndx == 1 && s.name == name && s.value == 4*w.cert.start

def lookup (b : Binary) (name : String) : Option Arm64Graph := do
  let (f,p) ← decodeArm64Policy b.policy
  let (o,_) ← decodeArm64Cert b.cert
  let w ← (← Arm64.Cfg.decode b.cfg f p o).find? (publicRow o name)
  return ⟨w.ir,w.cert.cuts⟩

def accepted (a : Arm64Proc) : Bool :=
  let b := a.artifact
  Arm64.Cfg.status b.cfg b.policy b.cert b.bytes == 0 && decide (lookup b a.name = some a.graph)

def trace (a : Arm64Proc) (fuel : Nat) (args : List Word64) (r : Replies) : Trace :=
  let m := Arm64.Cfg.model Arm64.Cfg.emptyImage ⟨⟨0,0,#[],#[]⟩,[],[]⟩
  a.graph.run m.lang (inputs m) fuel 0 (a.graph.args args) r

def Matches (a : Arm64Proc) (args : List Word64) (out : Trace) : Prop :=
  let b := a.artifact
  ∃ f p o c w, decodeArm64Policy b.policy = some (f,p) ∧ decodeArm64Cert b.cert = some (o,c) ∧
    arm64_checkObject f p c o b.bytes ∧ canonical f o = some b.bytes ∧
    (∃ parsed, Arm64.parse f b.bytes = some parsed ∧ WordMatch b.bytes parsed o) ∧
    publicRow o a.name w ∧ a.graph = ⟨w.ir,w.cert.cuts⟩ ∧
    ∀ im : Image, im.code = o.code → ∀ s : State, s.pc = im.base + 4*w.cert.start →
      (∀ arg ∈ w.ir.params.zip (Arm64.Cfg.passed w.cert.incoming w.ir.params.length),
        Arm64.Cfg.value s arg.2 = a.graph.args args arg.1) →
      ImplementsTrace (Arm64.Cfg.model im w.cert) im.code s out

theorem sound {a : Arm64Proc} (ok : a.accepted) (fuel : Nat) (args : List Word64) (r : Replies) :
    a.Matches args (a.trace fuel args r) := by
  simp only [accepted,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨f,p,o,c,ws,hp,hc,hw,file,valid⟩ := Arm64.Cfg.status_sound ok.1
  have found := ok.2
  simp [lookup,hp,hc,hw] at found
  obtain ⟨w,mem,eq⟩ := Option.bind_eq_some_iff.mp found
  have eq := Option.some.inj eq
  obtain ⟨canon,parsed,sim⟩ := arm64_checkObject_cfg_tv_sound file
    ((Bool.and_eq_true _ _).mp (valid w (List.mem_of_find?_eq_some mem))).2
  refine ⟨f,p,o,c,w,hp,hc,file,canon,parsed,List.find?_some mem,eq.symm,?_⟩
  intro im code s pc live
  unfold trace
  rw [← eq] at live ⊢
  exact graph_sound (sim im code fuel _ s pc live) r

end Arm64Proc

namespace WasmProc
open Wasm

def publicRow (m : WasmModule) (name : String) (w : Wasm.Cfg.Witness) : Bool :=
  w.name == name && m.exports.lookup name == some w.index

def lookup (b : Binary) (name : String) : Option WasmGraph := do
  let p ← decodeWasmPolicy b.policy
  let m ← decodeWasmCert p b.cert
  let w ← (← Wasm.Cfg.decode b.cfg p m).find? (publicRow m name)
  return ⟨w.ir,w.cert.cuts⟩

def accepted (a : WasmProc) : Bool :=
  let b := a.artifact
  Wasm.Cfg.status b.cfg b.policy b.cert b.bytes == 0 && decide (lookup b a.name = some a.graph)

def trace (a : WasmProc) (fuel : Nat) (args : List Word64) (r : Replies) : Trace :=
  let m := Wasm.Cfg.model ⟨0,[],[],[],[]⟩ ⟨[],#[]⟩
  a.graph.run m.lang (inputs m) fuel 0 (a.graph.args args) r

def Matches (a : WasmProc) (args : List Word64) (out : Trace) : Prop :=
  let b := a.artifact
  ∃ p m w f, decodeWasmPolicy b.policy = some p ∧ decodeWasmCert p b.cert = some m ∧
    checkWasmObjectWithPolicy b.policy b.cert b.bytes = 0 ∧ Wasm.parse p b.bytes = some m ∧
    publicRow m a.name w ∧ m.funcs[w.index]? = some f ∧ a.graph = ⟨w.ir,w.cert.cuts⟩ ∧
    ∀ s : WasmMachine, s.todo = f.code → s.labels = [] →
      (∀ arg ∈ Wasm.Cfg.abi w.ir.params, Wasm.Cfg.value s arg.2 = a.graph.args args arg.1) →
      ImplementsTrace (Wasm.Cfg.model m (Wasm.Cfg.context f)) f.code.toArray s out

theorem sound {a : WasmProc} (ok : a.accepted) (fuel : Nat) (args : List Word64) (r : Replies) :
    a.Matches args (a.trace fuel args r) := by
  simp only [accepted,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨file,p,m,ws,hp,hm,parsed,hw,valid⟩ := wasm_checkObject_cfg_tv_sound ok.1
  have found := ok.2
  simp [lookup,hp,hm,hw] at found
  obtain ⟨w,mem,eq⟩ := Option.bind_eq_some_iff.mp found
  have eq := Option.some.inj eq
  obtain ⟨f,hf,sim⟩ := valid w (List.mem_of_find?_eq_some mem)
  refine ⟨p,m,w,f,hp,hm,file,parsed,List.find?_some mem,hf,eq.symm,?_⟩
  intro s pc labels live
  unfold trace
  rw [← eq] at live ⊢
  exact graph_sound (sim fuel _ s pc labels live) r

end WasmProc

#print axioms Arm64Proc.sound
#print axioms WasmProc.sound

abbrev PtxGraph := Graph Ptx.Cfg.Fn Ptx.PtxReg

structure PtxProc where
  artifact : Binary
  name : String
  graph : PtxGraph

namespace PtxProc
open Ptx

def lookup (b : Binary) (name : String) : Option PtxGraph := do
  let m ← decodePtxCert b.cert
  guard (m.name == name)
  let w ← Ptx.Cfg.decode b.cfg m
  return ⟨w.ir,w.cert.cuts⟩

def accepted (a : PtxProc) : Bool :=
  let b := a.artifact
  Ptx.Cfg.status b.cfg b.policy b.cert b.bytes == 0 && decide (lookup b a.name = some a.graph)

/-- PTX has no register arguments. ld.param and launch registers supply
the input words as named effects, in the order checked by PXT1. -/
def trace (a : PtxProc) (fuel : Nat) (_args : List Word64) (r : Replies) : Trace :=
  let m := Ptx.Cfg.model
  a.graph.run m.lang (inputs m) fuel 0 (fun _ => 0) r

def Matches (a : PtxProc) (_args : List Word64) (out : Trace) : Prop :=
  let b := a.artifact
  ∃ p m w, decodePtxPolicy b.policy = some p ∧ decodePtxCert b.cert = some m ∧
    checkPtx b.policy b.cert b.bytes = 0 ∧ (renderPtx m).toUTF8 = b.bytes ∧
    certify m p ∧ m.name = a.name ∧ Ptx.Cfg.decode b.cfg m = some w ∧
    a.graph = ⟨w.ir,w.cert.cuts⟩ ∧ ∀ regs,
      ImplementsTrace Ptx.Cfg.model (Ptx.Cfg.code m) ⟨0,regs⟩ out

theorem sound {a : PtxProc} (ok : a.accepted) (fuel : Nat) (args : List Word64) (r : Replies) :
    a.Matches args (a.trace fuel args r) := by
  simp only [accepted,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨file,p,m,w,hp,hm,text,safe,hw,sim⟩ := ptx_checkObject_cfg_tv_sound ok.1
  have found := ok.2
  by_cases name : m.name = a.name
  · simp [lookup,hm,hw,name,guard] at found
    have eq := found
    refine ⟨p,m,w,hp,hm,file,text,safe,name,hw,eq.symm,?_⟩
    intro regs
    unfold trace
    rw [← eq]
    exact graph_sound (sim fuel regs) r
  · simp [lookup,hm,name,guard] at found
    contradiction

end PtxProc

#print axioms PtxProc.sound

end MallowCert.Spec
