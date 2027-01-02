import MallowCert.Wire

namespace MallowCert.X86.Cold

/-- Execute an ordinary instruction with its scalar payload semantics, or
    return from a linked internal call using the module's ABI. A callee
    may have any implementation satisfying the certified return contract. -/
inductive Run (b : ProcBundle) (code : Array MachInsn) (entry : MachineState) : MachineState → Prop
  | start : Run b code entry entry
  | next {s t i} : Run b code entry s → code[s.pc]? = some i →
      b.prog[s.pc]? = some i.toInsn →
      stepConcrete b.prog (scalarOracle code s b.cert.maxRid) b.cert.maxRid = .next t →
      Run b code entry t
  | call {s t id io args name result a e} {c : ProcBundle} :
      Run b code entry s → code[s.pc]? = some (.callSafe id io args false) →
      b.prog[s.pc]? = some (.callSafe name io (args.toList.map Mach.CallArg.toCheck) false result) →
      b.cert.invs[s.pc]? = some a → c.cert.invs[0]? = some e →
      checkTarget b s.pc a io (args.toList.map Mach.CallArg.toCheck) c = true →
      result = (if c.exported then .none else c.result) →
      t.entry = s.regs → returnsCleanly c t →
      MemEffect (buildCalleeMem (regionMap a e c) s.mem) t.mem →
      Run b code entry (resume b s (regionMap a e c) t)

/-- The safety invariants at intermediate instructions follow from the
    entry condition and the checked program, even across nested calls. -/
theorem Run.refine {b code entry t} (cert : certifyProgram b.prog b.cert = true)
    (init : AtInvariant b entry) (run : Run b code entry t) :
    AtInvariant b t ∧ Core.ColdFrame.Exec (Next code b.cert) entry.pc entry t.pc t := by
  induction run with
  | start => exact ⟨init,.start⟩
  | @next s t i _ get fetch st ih =>
    obtain ⟨⟨pc,a,env,atA,h⟩,path⟩ := ih
    have hs : Satisfies b.cert.maxRid b.cert.globals (scalarOracle code s b.cert.maxRid) a env :=
      { h with }
    have next := step_preserves_certified b.prog b.cert cert (scalarOracle code s b.cert.maxRid) pc env ⟨a,atA,hs⟩
    rw [st] at next
    refine ⟨next,.more path (.localStep get atA h ?_)⟩
    have eq : stepScalar code s b.cert.maxRid =
        stepConcrete b.prog (scalarOracle code s b.cert.maxRid) b.cert.maxRid := by
      have here : (code.map (·.toInsn))[s.pc]? = some i.toInsn := by simp [get]
      unfold stepScalar stepConcrete
      simp only [show (scalarOracle code s b.cert.maxRid).pc = s.pc from rfl,here,fetch]
    exact eq.trans st
  | call _ get fetch atA atE target agrees entry clean effect ih =>
    obtain ⟨⟨pc,_,env,atB,h⟩,path⟩ := ih
    rw [atA] at atB; cases atB
    exact ⟨writeBack_preserves cert pc atA h fetch atE target agrees entry clean effect,
      .more path (.call get rfl rfl (fun _ _ => rfl))⟩

theorem run_xmm {b code entry t} (cert : certifyProgram b.prog b.cert = true)
    (checked : verified code b.cert = true) (init : AtInvariant b entry) (pc : entry.pc = 0)
    (run : Run b code entry t) (ret : code[t.pc]? = some .ret) :
    ∀ i < count, bank t i = bank entry i := by
  have path := (run.refine cert init).2
  rw [pc] at path
  cases shape : layout code with
  | none => simp [verified,shape] at checked
  | some layout => exact concrete_xmm checked shape path ret

end MallowCert.X86.Cold
