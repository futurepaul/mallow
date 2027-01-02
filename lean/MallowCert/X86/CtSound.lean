import MallowCert.X86.CtStep

namespace MallowCert.X86.Ct
open Core

def observe (b : ProcBundle) (info : Hints) (s : MachineState) : CtEvent :=
  match b.prog[s.pc]? with
  | none => {pc := s.pc}
  | some i => event s (info s.pc) i

/-- The very same step as for safety, with a concrete instantiation of
    the SIMD oracle. Retain the supplied sequence of arbitrary load data. -/
def next (b : ProcBundle) (info : Hints) (fn : VectorFn) (s : MachineState) : Option MachineState :=
  match stepConcrete b.prog ((info s.pc).install fn s) b.cert.maxRid with
  | .next t => some {t with vecOracle := s.vecOracle}
  | _ => none

def run (b : ProcBundle) (info : Hints) (fn : VectorFn) (s : MachineState) : Nat → Option MachineState
  | 0 => some s
  | n+1 => (run b info fn s n).bind (next b info fn)

structure Pair (b : ProcBundle) (g : List Node) (s t : MachineState) : Prop where
  left : AtInvariant b s
  right : AtInvariant b t
  pc : s.pc = t.pc
  bases : Bases s t
  node : ∃ a, (s.pc,a) ∈ g ∧ Low a s t

variable {b : ProcBundle} {g : List Node} {s t : MachineState} {info : Hints} {mask : Nat}

theorem changeOracle (inv : AtInvariant b s) (f) : AtInvariant b {s with vecOracle := f} := by
  obtain ⟨lt,a,e,ha,h⟩ := inv
  exact ⟨lt,a,e,ha,{h with}⟩

private theorem progress {i z a} (cert : certifyProgram b.prog b.cert = true)
    (inv : AtInvariant b s) (hi : b.prog[s.pc]? = some i) (ok : allowed a z i = true)
    (nr : i ≠ .ret) (nt : i ≠ .trap) :
    ∃ u, stepConcrete b.prog s b.cert.maxRid = .next u ∧ AtInvariant b u ∧ u.pc = i.successor s := by
  obtain ⟨lt,abs,env,ha,h⟩ := inv
  have step := step_preserves_certified _ _ cert s lt env ⟨abs,ha,h⟩
  have shape := step_shape hi b.cert.maxRid
  cases he : stepConcrete b.prog s b.cert.maxRid <;> rw [he] at shape step
  case fault => exact step.elim
  case halted =>
    rcases shape with hr | ⟨_,_,_,_,_,_,_,hc⟩
    · exact (nr hr).elim
    · subst i; contradiction
  case trap =>
    rcases shape with ht | ⟨n,io,args,tail,res,hc⟩
    · contradiction
    · subst i; contradiction
  case next u => exact ⟨u,rfl,step,shape⟩

private theorem successors {i z a} (h : Low a s t) (pc : s.pc = t.pc)
    (ok : allowed a z i = true) (obs : observed a z i = .pub) (nr : i ≠ .ret) (nt : i ≠ .trap) :
    i.successor s = i.successor t ∧ i.successor s ∈ edges s.pc i := by
  cases i <;> try contradiction
  case jcc c j =>
    have flags : s.flags = t.flags := h.flags (flowJoin_pub.mp (flowJoin_pub.mp obs).2).1
    cases br : evalCond c t.flags <;> simp [Insn.successor,edges,flags,pc,br]
  case jmpTable idx scratch base d ts =>
    have hidx : s.regs.get idx = t.regs.get idx := by
      have pub := (flowJoin_pub.mp (flowJoin_pub.mp (flowJoin_pub.mp obs).2).2).2
      exact h.get idx (by simpa [divisor,tableIdx,Flow.opt] using pub)
    by_cases hk : (t.regs.get idx).toNat < ts.size
    · simp [Insn.successor,edges,hidx,hk,Array.mem_toList_iff,Array.getElem_mem]
    · simp [Insn.successor,edges,hidx,hk]
  all_goals simp [Insn.successor,edges,pc]

theorem lockstep (cert : certifyProgram b.prog b.cert = true)
    (ok : closed b.prog info mask g = true) (fn : VectorFn)
    (s t) (pair : Pair b g s t) :
    observe b info s = observe b info t ∧
      (next b info fn s = none ∧ next b info fn t = none ∨
        ∃ u v, next b info fn s = some u ∧ next b info fn t = some v ∧ Pair b g u v) := by
  obtain ⟨a,mem,h⟩ := pair.node
  obtain ⟨i,hi,allow,obs,cover⟩ := inspect_closed ok mem
  have hj : b.prog[t.pc]? = some i := pair.pc ▸ hi
  refine ⟨by simp only [observe,hi,← pair.pc,h.event pair.pc pair.bases obs],?_⟩
  by_cases nr : i = .ret
  · subst i; left
    have halt (u : MachineState) (fetch : b.prog[u.pc]? = some .ret) :
        next b info fn u = none := by
      cases guardEq : (u.mem.spDelta != 0 || !(Reg.saved.all fun r => u.regs.get r == u.entry.get r)) <;>
      simp only [guardEq,next,stepConcrete,Aux.install,fetch,Insn.stackSafe,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    exact ⟨halt s hi,halt t hj⟩
  by_cases nt : i = .trap
  · subst i; left; simp [next,stepConcrete,Aux.install,hi,hj,Insn.stackSafe]
  let z := info s.pc
  let l := z.install fn s
  let r := z.install fn t
  have il : AtInvariant b l := changeOracle pair.left _
  have ir : AtInvariant b r := changeOracle pair.right _
  obtain ⟨u,hs,iu,pu⟩ := progress cert il hi allow nr nt
  obtain ⟨v,ht,iv,pv⟩ := progress cert ir hj allow nr nt
  have low : Low a l r := {h with}
  have bases : Bases l r := pair.bases
  have preserve := low.advance bases (h.oracle pair.pc fn z) hi hj allow obs hs ht
  have ⟨same,edge⟩ := successors low (show l.pc = r.pc from pair.pc) allow obs nr nt
  have cover' := cover _ edge
  rw [← pu] at cover'
  right
  refine ⟨{u with vecOracle := s.vecOracle},{v with vecOracle := t.vecOracle},?_,?_,
    changeOracle iu _,changeOracle iv _,pu.trans (same.trans pv.symm),?_,_,cover',{preserve with}⟩
  · unfold next; rw [hs]
  · unfold next; rw [← pair.pc,ht]
  · intro j
    exact (bases_unchanged (Concurrent.next_effect hs) j).trans
      ((bases j).trans (bases_unchanged (Concurrent.next_effect ht) j).symm)

def CleanReturn (b : ProcBundle) (g : List Node) (s t : MachineState) :=
  b.prog[t.pc]? = some .ret ∧ (∀ k, k ≤ 0 → s.slots k = t.slots k) ∧
    (∃ a, (s.pc,a) ∈ g) ∧ ∀ a, (s.pc,a) ∈ g → a.dirty = []

theorem clean (ok : closed b.prog info mask g = true) (pair : Pair b g s t)
    (ret : b.prog[s.pc]? = some .ret) : CleanReturn b g s t := by
  have empty (a : Flow) (mem : (s.pc,a) ∈ g) : a.dirty = [] := by
    obtain ⟨i,hi,allow,_⟩ := inspect_closed ok mem
    rw [ret] at hi; cases hi
    exact List.isEmpty_iff.mp allow
  obtain ⟨a,mem,h⟩ := pair.node
  exact ⟨pair.pc ▸ ret,fun k hk => h.slots k (by simp [Flow.slot,show ¬0 < k by omega,
    lookup,empty a mem,level]),⟨a,mem⟩,empty⟩

def PublicInputs (mask : Nat) (s t : MachineState) : Prop :=
  Bases s t ∧ Low (initial mask) s t

def Noninterference (b : ProcBundle) (info : Hints) (mask : Nat) (s t : MachineState) : Prop :=
  ∀ fn : VectorFn,
    (∀ n, ctTrace (observe b info) (next b info fn) n s =
          ctTrace (observe b info) (next b info fn) n t) ∧
    ∀ n, (run b info fn s n = none ∧ run b info fn t n = none) ∨
      ∃ u v, run b info fn s n = some u ∧ run b info fn t n = some v ∧ u.pc = v.pc ∧
        (b.prog[u.pc]? = some .ret → CleanReturn b (inferGraph b.prog info mask) u v)

end MallowCert.X86.Ct

namespace MallowCert
open X86.Ct Core

/-- Architectural noninterference of every finite prefix of a checked
    x86 leaf, for every deterministic vector operation on its operands.
    No cache, speculation, wall-clock or termination claim. -/
theorem x86_const_time_sound {b : ProcBundle} {info : Hints} {mask : Nat} {s t : MachineState}
    (cert : certifyProgram b.prog b.cert = true)
    (checked : checkX86ConstTime b.prog info mask = true)
    (left : AtInvariant b s) (right : AtInvariant b t)
    (ps : s.pc = 0) (pt : t.pc = 0) (agree : PublicInputs mask s t) :
    Noninterference b info mask s t := by
  intro fn
  let g := inferGraph b.prog info mask
  have ok : closed b.prog info mask g = true := checked
  have init : (0,initial mask) ∈ g := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have start : Pair b g s t := ⟨left,right,ps.trans pt.symm,agree.1,_,by rw [ps]; exact init,agree.2⟩
  have lock := lockstep cert ok fn
  refine ⟨ct_trace_eq_of_low_equiv lock start,?_⟩
  have runs (n : Nat) : (run b info fn s n = none ∧ run b info fn t n = none) ∨
      ∃ u v, run b info fn s n = some u ∧ run b info fn t n = some v ∧ Pair b g u v := by
    induction n with
    | zero => exact .inr ⟨s,t,rfl,rfl,start⟩
    | succ n ih =>
      rcases ih with ⟨l,r⟩ | ⟨u,v,l,r,pair⟩
      · left; simp [run,l,r]
      · simpa only [run,l,r,Option.bind_some] using (lock u v pair).2
  intro n
  rcases runs n with none | ⟨u,v,l,r,pair⟩
  · exact .inl none
  exact .inr ⟨u,v,l,r,pair.pc,clean ok pair⟩

end MallowCert
