import MallowCert.Wire

namespace MallowCert.X86.Cold

/-- Execute an ordinary instruction with its scalar payload semantics, or
    return from a linked internal call using the module's ABI. A callee
    with a cold summary must itself execute its verified native body. -/
inductive Run : ProcBundle → Array MachInsn → MachineState → MachineState → Prop
  | start {b code entry} : Run b code entry entry
  | next {b code entry s t i} : Run b code entry s → code[s.pc]? = some i →
      b.prog[s.pc]? = some i.toInsn →
      stepConcrete b.prog (scalarOracle code s b.cert.maxRid) b.cert.maxRid = .next t →
      Run b code entry t
  | call {b code entry s t id io args name result a e} {c : ProcBundle} {inner mem bytes} :
      Run b code entry s → code[s.pc]? = some (.callSafe id io args false) →
      b.prog[s.pc]? = some (.callSafe name io (args.toList.map Mach.CallArg.toCheck) false result) →
      b.cert.invs[s.pc]? = some a → c.cert.invs[0]? = some e →
      checkTarget b s.pc a io (args.toList.map Mach.CallArg.toCheck) c = true →
      result = (if c.exported then .none else c.result) →
      t.entry = s.regs → returnsCleanly c t →
      MemEffect (buildCalleeMem (regionMap a e c) s.mem) t.mem →
      (result.cold = true → certifyProgram c.prog c.cert = true ∧
        verified (saved inner c.prog) inner c.cert = true ∧
        AtInvariant c (invoke s mem bytes) ∧ inner[t.pc]? = some .ret) →
      (result.cold = true → Run c inner (invoke s mem bytes) t) →
      Run b code entry (resume b s (regionMap a e c) t)

/-- The safety invariants at intermediate instructions follow from the
    entry condition and the checked program, even across nested calls. -/
theorem Run.refine {b code entry t} (cert : certifyProgram b.prog b.cert = true)
    (init : AtInvariant b entry) (run : Run b code entry t) :
    AtInvariant b t ∧ Core.ColdFrame.Exec (Next b.prog code b.cert) entry.pc entry t.pc t := by
  induction run with
  | start => exact ⟨init,.start⟩
  | @next b code entry s t i _ get fetch st ih =>
    obtain ⟨⟨pc,a,env,atA,h⟩,path⟩ := ih cert init
    have hs : Satisfies b.cert.maxRid b.cert.globals (scalarOracle code s b.cert.maxRid) a env :=
      { h with }
    have next := step_preserves_certified b.prog b.cert cert (scalarOracle code s b.cert.maxRid) pc env ⟨a,atA,hs⟩
    rw [st] at next
    refine ⟨next,.more path (.localStep get fetch atA h ?_)⟩
    have eq : stepScalar code s b.cert.maxRid =
        stepConcrete b.prog (scalarOracle code s b.cert.maxRid) b.cert.maxRid := by
      have here : (code.map (·.toInsn))[s.pc]? = some i.toInsn := by simp [get]
      unfold stepScalar stepConcrete
      simp only [show (scalarOracle code s b.cert.maxRid).pc = s.pc from rfl,here,fetch]
    exact eq.trans st
  | @call b code orig s t id io args name result a e c inner mem bytes _ get fetch atA atE target agrees entry clean effect valid _ ih nested =>
    obtain ⟨⟨pc,_,env,atB,h⟩,path⟩ := ih cert init
    rw [atA] at atB; cases atB
    refine ⟨writeBack_preserves cert pc atA h fetch atE target agrees entry clean effect,
      .more path (.call get rfl rfl (fun _ _ => rfl) ?_)⟩
    intro hc r hr
    have cold : result.cold = true := by simpa [coldAt,fetch] using hc
    obtain ⟨safe,checked,init,ret⟩ := valid cold
    have sub := (nested cold safe init).2
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    cases shape : layout inner with
    | none => simp [verified,shape] at checked
    | some layout => exact concrete_xmm checked shape sub ret i (List.mem_range.mp hi)

theorem run_xmm {b code entry t} (cert : certifyProgram b.prog b.cert = true)
    (checked : verified (saved code b.prog) code b.cert = true) (init : AtInvariant b entry) (pc : entry.pc = 0)
    (run : Run b code entry t) (ret : code[t.pc]? = some .ret) :
    ∀ i < count, bank t i = bank entry i := by
  have path := (run.refine cert init).2
  rw [pc] at path
  cases shape : layout code with
  | none => simp [verified,shape] at checked
  | some layout => exact concrete_xmm checked shape path ret

end MallowCert.X86.Cold
