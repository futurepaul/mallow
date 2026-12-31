import MallowCert.Spatial
import MallowCert.X86.Concurrent

/-! Supplement the interval/difference domain with the identity of a rounded
    quotient. This is a straight-line must-analysis. Every branch *target*,
    unsupported operation and return from a call starts a new symbolic origin.
    A guard can only come from an actual certified assertFact (the ordinary
    checker proves it from the predecessor's interval/difference facts). -/
namespace MallowCert.Chunks

abbrev Word := BitVec 64

inductive Atom where
  | reg (r : Reg)
  | arg (off : Int)
  | lit (v : Word)
  deriving DecidableEq

def Atom.val (e : MachineState) : Atom → Word
  | .reg r => e.regs.get r
  | .arg k => (e.slots k).getD 0
  | .lit v => v

inductive Expr where
  | atom (x : Atom)
  | quot (n w : Atom)
  | rem (n w : Atom)
  | extra (n w : Atom)
  | count (n w : Atom)
  deriving DecidableEq

def Expr.val (e : MachineState) : Expr → Word
  | .atom x => x.val e
  | .quot n w => BitVec.ofNat 64 ((n.val e).toNat / (w.val e).toNat)
  | .rem n w => BitVec.ofNat 64 ((n.val e).toNat % (w.val e).toNat)
  | .extra n w => if (n.val e).toNat % (w.val e).toNat = 0 then 0 else 1
  | .count n w => BitVec.ofNat 64 (chunkCount (n.val e).toNat (w.val e).toNat)

structure State where
  regs : Reg → Expr := fun r => .atom (.reg r)
  test : Option (Atom × Atom) := none
  guardLe : Option (Expr × Expr) := none
  out : Int → Option Expr := fun _ => none

structure Holds (e : MachineState) (a : State) (s : MachineState) : Prop where
  reg : ∀ r, s.regs.get r = (a.regs r).val e
  flags : ∀ n w, a.test = some (n,w) →
    s.flags = testFlags .w64 ((Expr.rem n w).val e) ((Expr.rem n w).val e)
  le : ∀ x y, a.guardLe = some (x,y) → (x.val e).toNat ≤ (y.val e).toNat
  args : ∀ k : Int, 8 ≤ k → s.slots k = e.slots k
  out : ∀ k x, a.out k = some x → s.slots (s.mem.spDelta + k - 8) = some (x.val e)

def State.set (a : State) (r : Reg) (x : Expr) : State :=
  {a with regs := fun i => if i = r then x else a.regs i}

def State.forgetFlags (a : State) := {a with test := none}

private theorem fresh (s : MachineState) : ∃ e, Holds e {} s :=
  ⟨s,fun _ => rfl,by simp,by simp,fun _ _ => rfl,by simp⟩

variable {e a s t}

theorem Holds.put (h : Holds e a s) (r : Reg) (x : Expr) {v : Word}
    (hv : v = x.val e) : Holds e (a.set r x) {s with regs := s.regs.set r v} := by
  refine {h with reg := ?_}
  intro i
  by_cases hi : i = r <;> simp [State.set,RegFile.set,hi,hv,h.reg]

theorem Holds.clear (h : Holds e a s) (f) : Holds e a.forgetFlags {s with flags := f} :=
  {h with flags := by simp [State.forgetFlags]}

def transfer (a : State) : Insn → Option State
  | .nop | .jcc .. | .jmp .. => some a
  | .assertFact (.leUnsigned ⟨.w64,l⟩ ⟨.w64,r⟩) =>
    some {a with guardLe := some (a.regs l,a.regs r)}
  | .assertFact _ => some a
  | .movReg .w64 d r => some (a.set d (a.regs r))
  | .movImm .w64 d k => some (a.set d (.atom (.lit (BitVec.ofInt 64 k))))
  | .movImm .w32 d k => some (a.set d (.atom (.lit (readBits .w32 (BitVec.ofInt 64 k)))))
  | .aluReg .xor .w32 d r =>
    if d = r then some (a.forgetFlags.set d (.atom (.lit 0))) else none
  | .divU .w64 r =>
    match a.regs .rax, a.regs .rdx, a.regs r with
    | .atom n, .atom (.lit z), .atom w =>
      if z = 0 then some ((a.forgetFlags.set .rax (.quot n w)).set .rdx (.rem n w)) else none
    | _,_,_ => none
  | .testReg .w64 l r =>
    match a.regs l with
    | .rem n w => if l = r then some {a with test := some (n,w)} else none
    | _ => none
  | .cmovReg .ne .w32 d r =>
    match a.test, a.regs d, a.regs r with
    | some (n,w), .atom (.lit x), .atom (.lit y) =>
      if x = 0 ∧ y = 1 then some (a.set d (.extra n w)) else none
    | _,_,_ => none
  | .aluReg .add .w64 d r =>
    match a.regs d, a.regs r with
    | .quot n w, .extra x y =>
      if n = x ∧ w = y then some (a.forgetFlags.set d (.count n w)) else none
    | _,_ => none
  | .cmpReg .. => some a.forgetFlags
  | .callerStackLoad .w64 d off => some (a.set d (.atom (.arg (8 + off.toNat))))
  | .stackStore r d false => some {a with out := fun k => if k = d + 8 then some (a.regs r) else a.out k}
  | _ => none

private theorem div_result {n w q r : Word} (h : execDivU .w64 n 0 w = some (q,r)) :
    q = BitVec.ofNat 64 (n.toNat / w.toNat) ∧ r = BitVec.ofNat 64 (n.toNat % w.toNat) := by
  simp [execDivU,readBits_w64,writeBits] at h
  exact ⟨h.2.2.1.symm,h.2.2.2.symm⟩

private theorem extra_result (n w : Word) :
    let v := BitVec.ofNat 64 (n.toNat % w.toNat)
    (if evalCond .ne (testFlags .w64 v v) then writeBits .w32 0 1 else writeBits .w32 0 0) =
      (if n.toNat % w.toNat = 0 then (0 : Word) else 1) := by
  have lt : n.toNat % w.toNat < 2^64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) n.isLt
  have hz : BitVec.ofNat 64 (n.toNat % w.toNat) = 0#64 ↔ n.toNat % w.toNat = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]; rfl
  simp only [evalCond,testFlags,readBits_w64,BitVec.and_self, Bool.not_eq_true',beq_eq_false_iff_ne, ne_eq,hz]
  by_cases zero : n.toNat % w.toNat = 0 <;> simp only [zero, ↓reduceIte, not_true_eq_false, not_false_eq_true] <;> decide

private theorem add_result (n w : Word) :
    evalAlu .add .w64 (BitVec.ofNat 64 (n.toNat / w.toNat))
      (if n.toNat % w.toNat = 0 then 0 else 1) =
      BitVec.ofNat 64 (chunkCount n.toNat w.toNat) := by
  simp only [evalAlu,readBits_w64,writeBits,chunkCount,BitVec.ofNat_add]
  split <;> rfl

set_option maxHeartbeats 1500000 in
theorem transfer_sound {b i p k} (h : Holds e a s) (hi : p[s.pc]? = some i)
    (ht : transfer a i = some b) (step : stepConcrete p s k = .next t) :
    Holds e b t := by
  by_cases hf : i.stackSafe = true
  case neg => simp [stepConcrete,hi,hf] at step
  simp only [stepConcrete,hi,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte] at step
  cases i
  case assertFact f =>
    cases f <;> try (simp only [transfer] at ht; cases ht; dsimp only at step; split at step <;> first | contradiction | cases step; exact {h with})
    rename_i l r
    obtain ⟨w,l⟩ := l; obtain ⟨v,r⟩ := r
    cases w <;> cases v <;> simp only [transfer] at ht <;> cases ht <;> dsimp only at step <;> split at step <;> try contradiction
    all_goals cases step
    all_goals try exact {h with}
    rename_i ok
    refine {h with le := ?_}
    simp only [concreteFact,FactReg.read,readBits_w64,h.reg,decide_eq_true_eq] at ok
    simpa using ok
  case movReg w d r =>
    cases w <;> simp only [transfer] at ht <;> try contradiction
    cases ht; dsimp only at step; split at step <;> try contradiction
    cases step; exact {h.put d _ (h.reg r) with}
  case movImm w d k =>
    cases w <;> simp only [transfer] at ht <;> try contradiction
    all_goals
      cases ht; dsimp only at step; split at step <;> try contradiction
      cases step
    · exact {h.put d (.atom (.lit (readBits .w32 (BitVec.ofInt 64 k)))) rfl with}
    · exact {h.put d (.atom (.lit (BitVec.ofInt 64 k))) rfl with}
  case aluReg op w d r =>
    cases op <;> cases w <;> simp only [transfer] at ht <;> try contradiction
    · split at ht <;> try contradiction
      rename_i n w x y hd hr
      split at ht <;> try contradiction
      rename_i eq
      obtain ⟨rfl,rfl⟩ := eq
      cases ht; dsimp only at step; split at step <;> try contradiction
      cases step
      have hv : evalAlu .add .w64 (s.regs.get d) (s.regs.get r) = (Expr.count n w).val e := by
        rw [h.reg d,h.reg r,hd,hr]; exact add_result _ _
      exact {(h.clear (aluFlags .add .w64 (s.regs.get d) (s.regs.get r) s.flags)).put d (.count n w) hv with}
    · split at ht <;> try contradiction
      rename_i eq; subst r
      cases ht; dsimp only at step; split at step <;> try contradiction
      cases step
      exact {(h.clear (aluFlags .xor .w32 (s.regs.get d) (s.regs.get d) s.flags)).put d (.atom (.lit 0)) (evalAlu_xor_self_zero _ _ (.inl rfl)) with}
  case divU w r =>
    cases w <;> simp only [transfer] at ht <;> try contradiction
    split at ht <;> try contradiction
    rename_i n z w hn hz hw
    split at ht <;> try contradiction
    subst z; cases ht; dsimp only at step; split at step <;> try contradiction
    rename_i q rem eq
    cases step
    rw [h.reg .rax,h.reg .rdx,h.reg r,hn,hz,hw] at eq
    obtain ⟨hq,hr⟩ := div_result eq
    exact {((h.clear {}).put .rax (.quot n w) hq).put .rdx (.rem n w) hr with}
  case testReg w l r =>
    cases w <;> simp only [transfer] at ht <;> try contradiction
    split at ht <;> try contradiction
    rename_i n w hn
    split at ht <;> try contradiction
    subst r; cases ht; cases step
    refine {h with flags := ?_}
    simp [h.reg,hn]
  case cmovReg c w d r =>
    cases c <;> cases w <;> simp only [transfer] at ht <;> try contradiction
    split at ht <;> try contradiction
    rename_i n w x y hf hd hr
    split at ht <;> try contradiction
    rename_i eq
    obtain ⟨rfl,rfl⟩ := eq
    cases ht; dsimp only at step; split at step <;> try contradiction
    cases step
    have v := h.put d (.extra n w) (extra_result (n.val e) (w.val e))
    have uz : s.regs.get d = 0 := by rw [h.reg,hd]; rfl
    have un : s.regs.get r = 1 := by rw [h.reg,hr]; rfl
    rw [h.flags n w hf] at v ⊢
    simp only [RegFile.write,uz,un,Expr.val] at v ⊢
    split <;> rename_i hc <;> simp only [hc,↓reduceIte] at v <;> exact {v with}
  case cmpReg => simp only [transfer] at ht; cases ht; cases step; exact {h.clear _ with}
  case callerStackLoad w d off =>
    cases w <;> simp only [transfer] at ht <;> try contradiction
    cases ht; dsimp only at step; split at step <;> try contradiction
    split at step <;> try contradiction
    rename_i v hv
    cases step
    rw [h.args _ (by omega)] at hv
    exact {h.put d (.atom (.arg (8 + off.toNat))) (v := v) (by simp [Expr.val,Atom.val,hv]) with}
  case stackStore r d push =>
    cases push <;> simp only [transfer] at ht <;> try contradiction
    cases ht; simp only [Bool.false_eq_true,↓reduceIte] at step; split at step <;> try contradiction
    rename_i ok
    cases step
    simp only [Bool.or_eq_true,decide_eq_true_eq] at ok
    refine {h with args := ?_, out := ?_}
    · intro k hk; simp [setSlot, show k ≠ s.mem.spDelta + d by omega,h.args k hk]
    · intro k x hk
      by_cases same : k = d + 8
      · simp [same] at hk; subst x; simp [setSlot,same,h.reg,show s.mem.spDelta + (d+8) - 8 = s.mem.spDelta+d by omega]
      · simp [same] at hk
        simp [setSlot,show s.mem.spDelta + k - 8 ≠ s.mem.spDelta + d by omega,h.out k x hk]
  all_goals simp only [transfer] at ht <;> try contradiction
  all_goals cases ht; cases step; exact {h with}


def target (pc : Nat) : Insn → Bool
  | .jmp j | .jcc _ j => j == pc
  | _ => false

def branchTarget : Insn → Option Nat
  | .jmp j | .jcc _ j => some j
  | _ => none

def targets (p : Array Insn) : Std.HashSet Nat :=
  Std.HashSet.ofList (p.toList.filterMap branchTarget)

/-- Scan the prefix iteratively. Build the branch-target set once, so that
    even a long straight-line prefix needs only a linear pass. -/
def before (p : Array Insn) (pc : Nat) : State :=
  let marks := targets p
  pc.fold (fun i _ a =>
    if marks.contains (i+1) then {} else
    match p[i]? with
    | some ins => (transfer a ins).getD {}
    | none => {}) {}

private theorem before_succ (p : Array Insn) (pc : Nat) : before p (pc+1) =
    if (targets p).contains (pc+1) then {} else
    match p[pc]? with
    | some ins => (transfer (before p pc) ins).getD {}
    | none => {} := by
  unfold before
  rw [Nat.fold_succ]

private theorem jumped {p : Array Insn} {i : Insn} {pc j : Nat} (hi : p[pc]? = some i)
    (jump : target j i = true) : before p j = {} := by
  cases j with
  | zero => rfl
  | succ j =>
    have seen : (targets p).contains (j+1) = true := by
      rw [targets,Std.HashSet.contains_iff_mem,Std.HashSet.mem_ofList,List.contains_iff_mem,
        List.mem_filterMap]
      exact ⟨i,Array.mem_def.mp (Array.mem_of_getElem? hi),by cases i <;> simp_all [target,branchTarget]⟩
    rw [before_succ, ite_eq_left seen]

theorem path_sound {b : ProcBundle} {u} (path : LocalPath b u) :
    ∃ e, Holds e (before b.prog u.pc) u := by
  induction path with
  | start eq => rw [eq]; exact fresh _
  | resume hi eq =>
    rw [eq,before_succ]; split
    · exact fresh _
    · rw [hi]; exact fresh _
  | change _ ih =>
    obtain ⟨e,h⟩ := ih
    exact ⟨e,{h with}⟩
  | @next s t _ inv step ih =>
    obtain ⟨e,h⟩ := ih
    have hi := Array.getElem?_eq_getElem inv.1
    generalize b.prog[s.pc]'inv.1 = i at hi
    have shape := step_shape hi b.cert.maxRid
    rw [step] at shape
    change t.pc = i.successor s at shape
    by_cases jump : target t.pc i = true
    · rw [jumped hi jump]; exact fresh _
    have next : t.pc = s.pc+1 := by
      rw [shape] at jump ⊢
      cases i <;> simp only [Insn.successor,target] at jump ⊢ <;> try rfl
      · simp at jump
      · split <;> simp_all
    rw [next,before_succ]; split
    · exact fresh _
    · rw [hi]; dsimp only
      cases ht : transfer (before b.prog s.pc) i with
      | none => exact fresh _
      | some a => exact ⟨_,transfer_sound h hi ht step⟩

def State.word (a : State) (c : ProcBundle) (v : ValId) : Option Expr := do
  if let some r := Reg.ofNat? v then return a.regs r
  let p ← c.cert.callerArgs.find? (·.slot.vid == v)
  guard (8 ≤ p.slot.off)
  a.out p.slot.off

theorem Holds.word (h : Holds e a s) {c v x} (read : a.word c v = some x) :
    callEnv s c v = x.val e := by
  unfold State.word at read
  unfold callEnv
  cases hv : Reg.ofNat? v with
  | some r => simp [hv] at read; subst x; exact h.reg _
  | none =>
    cases hp : c.cert.callerArgs.find? (·.slot.vid == v) with
    | none => simp [hv,hp] at read
    | some p =>
      simp [hv,hp,guard,Option.bind_eq_some_iff] at read
      simp [incoming,read.1,h.out _ _ read.2]

def rounded (a : State) (c : ProcBundle) (len cap : ValId) : Bool :=
  match a.word c len, a.regs .rdi, a.word c cap with
  | some (.atom n), .atom w, some y => decide (a.guardLe = some (.count n w,y))
  | _,_,_ => false

theorem rounded_sound {b c len cap} (path : LocalPath b s)
    (width : 0 < (s.regs.get .rdi).toNat)
    (ok : rounded (before b.prog s.pc) c len cap) :
    chunkCount (callEnv s c len).toNat (s.regs.get .rdi).toNat ≤ (callEnv s c cap).toNat := by
  obtain ⟨e,h⟩ := path_sound path
  unfold rounded at ok
  split at ok <;> try contradiction
  rename_i n w y hn hw hy
  rw [h.word hn,h.reg,hw,h.word hy]
  rw [h.reg,hw] at width
  have le := h.le _ _ (of_decide_eq_true ok)
  have lt := Nat.lt_of_le_of_lt (chunkCount_le (n := (n.val e).toNat) width) (n.val e).isLt
  simp only [Expr.val, BitVec.toNat_ofNat] at le width ⊢
  exact (Nat.mod_eq_of_lt lt) ▸ le


/-- In SysV word order, with the reversed MWP1 caller-argument list put
    back in increasing stack order. Never infer the presence of scratch from
    the register-only call annotation: a handle can straddle R9 and the stack. -/
def writableLengths (x : ExportPolicy) : List ValId :=
  ([x.rdi,x.rsi,x.rdx,x.rcx,x.r8,x.r9] ++ x.callerArgs.reverse.map (·.slot.cap)).filterMap fun
    | .sliceRegion _ v _ true => some v
    | _ => none

def layout (x : ExportPolicy) : Option (ValId × Option ValId) :=
  match writableLengths x with
  | [n] => some (n,none)
  | [n,k] => some (n,some k)
  | _ => none

def capacity (b c : ProcBundle) (pc : Nat) (a : AbsState) (n cap : ValId) : Bool :=
  let l := actual a c n
  let r := actual a c cap
  let lo := (a.getInterval (a.regVals .rdi)).lo.toNat
  (checkSlack a l r 0 || proveDiffLe l r 0 a.diffs) ||
    decide ((a.getInterval l).hi.toNat ≤ (a.getInterval r).lo.toNat * lo) ||
    rounded (before b.prog pc) c n cap

def checkSite (p : PublicPolicy) (m : ProgramModule) (b : ProcBundle) (pc : Nat) : Bool :=
  match b.prog[pc]?, b.cert.invs[pc]? with
  | some (.callSafe name io args _ _), some a =>
    if !name.startsWith "mw_par_for_" then true else
    !io && !m.procs.any (·.name == name) && decide (0 < (a.getInterval (a.regVals .rdi)).lo.toNat) &&
    p.exports.any fun x => name == "mw_par_for_" ++ x.name && decide (x.rdi = .scalar) &&
      m.procs.any fun c => matchesExport p x c && checkTarget b pc a false args c &&
        match layout x with
        | some (len,cap) => cap.all (capacity b c pc a len)
        | none => false
  | _,_ => true

def check (p : PublicPolicy) (m : ProgramModule) : Bool :=
  m.procs.all fun b => (List.range b.prog.size).all (checkSite p m b)

theorem capacity_sound {b c len cap g k env}
    (path : LocalPath b s) (hs : Satisfies k g s a env)
    (words : callEnv s c = env ∘ actual a c)
    (hw : 0 < (a.getInterval (a.regVals .rdi)).lo.toNat)
    (ok : capacity b c s.pc a len cap) :
    chunkCount (callEnv s c len).toNat (s.regs.get .rdi).toNat ≤ (callEnv s c cap).toNat := by
  have pos := dispatch_width hs hw
  simp only [capacity, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with (simple | ranged) | count
  · apply Nat.le_trans (chunkCount_le pos)
    simp only [words, Function.comp_apply]; exact dispatch_lengths hs (Bool.or_eq_true_iff.mpr simple)
  · apply Nat.le_of_not_gt
    rw [words]
    intro lt
    apply Nat.not_le_of_lt ((chunkCount_spec pos).mp lt)
    rw [hs.regVals]
    exact Nat.le_trans (BitVec.le_def.mp (hs.getInterval_sound _).2)
      (Nat.le_trans ranged (Nat.mul_le_mul (BitVec.le_def.mp (hs.getInterval_sound _).1)
        (BitVec.le_def.mp (hs.getInterval_sound _).1)))
  · exact rounded_sound path pos count

/-- An actual executor invocation in a certified local execution, including
    resumed callers and interleaved shared-memory updates. -/
def ValidCall (p : PublicPolicy) (m : ProgramModule) (s : MachineState) (name : String) :=
  ∃ x ∈ p.exports, ∃ c ∈ m.procs, matchesExport p x c = true ∧ name = "mw_par_for_" ++ x.name ∧
    ∃ n cap, layout x = some (n,cap) ∧ DispatchSafe p m x (callEnv s c n).toNat
      (s.regs.get .rdi).toNat (cap.map fun k => (callEnv s c k).toNat)

theorem check_sound {p m b name io args tailCall result}
    (base : checkModuleWithPolicy p m = true) (ok : check p m)
    (member : b ∈ m.procs) (path : LocalPath b s) (inv : AtInvariant b s)
    (ins : b.prog[s.pc]? = some (.callSafe name io args tailCall result))
    (par : name.startsWith "mw_par_for_") : ValidCall p m s name := by
  obtain ⟨lt,a,env,ha,hs⟩ := inv
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok b member) _ (List.mem_range.mpr lt)
  simp only [checkSite,ins,ha,par,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at h
  obtain ⟨⟨_,hw⟩,x,hx,⟨nm,_⟩,c,hc,⟨ex,targetOk⟩,space⟩ := h
  refine ⟨x,hx,c,hc,ex,nm,?_⟩
  cases he : c.cert.invs[0]? with
  | none => simp [checkTarget,he] at targetOk
  | some entry =>
    simp only [checkTarget,he,Bool.and_eq_true] at targetOk
    have words := callEnv_eq hs targetOk.1.1.1.2
    cases layoutEq : layout x with
    | none => simp [layoutEq] at space
    | some pair =>
      obtain ⟨n,cap⟩ := pair
      refine ⟨n,cap,rfl,certified_dispatch base hx (dispatch_width hs hw) ?_⟩
      cases cap with
      | none => simp
      | some v =>
        simp only [layoutEq,Option.all_some] at space
        intro k eq; cases eq
        exact capacity_sound path hs words hw space

end MallowCert.Chunks
