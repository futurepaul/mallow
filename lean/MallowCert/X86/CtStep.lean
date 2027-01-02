import MallowCert.X86.CtEvent

namespace MallowCert.X86.Ct
open Core

variable {a : Flow} {s t u v : MachineState} {z : Aux}

theorem Low.alu (h : Low a s t) (op : AluOp) (w : Width) (d : Reg) (l : FlowLevel)
    {x y : Word} (eq : l = .pub → x = y) :
    Low (a.alu op d l)
      {s with pc := s.pc+1, regs := s.regs.set d (evalAlu op w (s.regs.get d) x),
              flags := aluFlags op w (s.regs.get d) x s.flags}
      {t with pc := t.pc+1, regs := t.regs.set d (evalAlu op w (t.regs.get d) y),
              flags := aluFlags op w (t.regs.get d) y t.flags} := by
  refine {h with regs := ?_,flags := ?_}
  · apply h.regs.put d (flowJoin (a.x d) l)
    intro pub
    rw [h.get d (flowJoin_pub.mp pub).1,eq (flowJoin_pub.mp pub).2]
  · change (if Mach.isShift op then flowJoin (flowJoin (a.x d) l) a.flags else
      flowJoin (a.x d) l) = .pub → aluFlags op w (s.regs.get d) x s.flags =
        aluFlags op w (t.regs.get d) y t.flags
    split
    · intro pub
      obtain ⟨⟨hd,hl⟩,hf⟩ := (by simpa only [flowJoin_pub] using pub :
        (a.x d = .pub ∧ l = .pub) ∧ a.flags = .pub)
      rw [h.get d hd,eq hl,h.flags hf]
    · rename_i nonshift
      intro pub
      rw [h.get d (flowJoin_pub.mp pub).1,eq (flowJoin_pub.mp pub).2]
      cases op <;> first | rfl | contradiction

theorem Low.loaded {k x y r r' m} (h : Low a s t) (bases : Bases s t) (pub : a.addr m = .pub)
    (hs : findValidRegion s.mem (evalMemAddr s.regs s.mem m) m.width.bytes false k = some (x,r))
    (ht : findValidRegion t.mem (evalMemAddr t.regs t.mem m) m.width.bytes false k = some (y,r'))
    (heap : a.heap = .pub) :
    loadBytesFromRegion r ((evalMemAddr s.regs s.mem m).toNat - r.base.toNat) m.width.bytes =
    loadBytesFromRegion r' ((evalMemAddr t.regs t.mem m).toNat - r'.base.toNat) m.width.bytes := by
  rw [h.addr bases pub, h.load bases pub hs ht heap]

private theorem clear_slot {k n} (pub : (a.clear n).slot k = .pub)
    (apart : k + 8 ≤ a.sp ∨ a.sp + n ≤ k) : a.slot k = .pub := by
  have keep : ¬ (a.sp ≤ k ∧ k + 8 ≤ a.sp + n) := by omega
  have eq : (!(a.sp ≤ k && k + 8 ≤ a.sp + n)) = true := by
    simp only [Bool.not_eq_true',Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  simpa only [Flow.clear,Flow.slot,lookup,List.mem_filter,eq,and_true] using pub

-- Expose the two successful concrete successors, discarding fault cases.
local macro "exposeSteps" s:ident t:ident : tactic => `(tactic|
  (repeat' first | contradiction | cases $s:ident | split at $s:ident
   repeat' first | contradiction | cases $t:ident | split at $t:ident))

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
theorem Low.advance {p : Array Insn} {k i}
    (h : Low a s t) (bases : Bases s t) (oracle : Oracle a z s t)
    (hi : p[s.pc]? = some i) (hj : p[t.pc]? = some i)
    (ok : allowed a z i) (obs : observed a z i = .pub)
    (ss : stepConcrete p s k = .next u) (tt : stepConcrete p t k = .next v) :
    Low (update a z i) u v := by
  by_cases safe : i.stackSafe = true
  case neg => simp [stepConcrete,hi,safe] at ss
  simp only [stepConcrete,hi,hj,safe,Bool.not_true,Bool.false_eq_true,↓reduceIte] at ss tt
  simp only [observed,flowJoin_pub] at obs
  cases i <;> simp only [allowed] at ok <;> try contradiction
  all_goals dsimp only at ss tt
  case divU w r | divS w r =>
    have pub : flowJoin (a.x .rax) (flowJoin (a.x .rdx) (a.x r)) = .pub := obs.2.2.2
    simp only [flowJoin_pub] at pub
    rw [h.get .rax pub.1,h.get .rdx pub.2.1,h.get r pub.2.2] at ss
    split at ss <;> try contradiction
    rename_i q rem eq
    rw [eq] at tt
    cases ss; cases tt
    refine {h with flags := fun _ => rfl,regs := ?_}
    exact (h.regs.put .rax .pub (x := q) (fun _ => rfl)).put .rdx .pub (fun _ => rfl)
  case movReg w d r =>
    exposeSteps ss tt
    exact {h with regs := h.regs.write d w (a.x r) (h.get r)}
  case movImm w d k =>
    exposeSteps ss tt
    exact {h with regs := h.regs.write d w .pub (x := BitVec.ofInt 64 k) (fun _ => rfl)}
  case movzxReg w w' d r =>
    exposeSteps ss tt
    exact {h with regs := h.regs.write d w (a.x r) (fun pub => congrArg (readBits w') (h.get r pub))}
  case movsxReg w w' d r =>
    exposeSteps ss tt
    exact {h with regs := h.regs.write d w (a.x r) (fun pub => congrArg (signExtendBits w') (h.get r pub))}
  case cmovReg c w d r =>
    exposeSteps ss tt
    have eq (pub : flowJoin a.flags (flowJoin (a.x d) (a.x r)) = .pub) :
        (if evalCond c s.flags then s.regs.get r else s.regs.get d) =
        (if evalCond c t.flags then t.regs.get r else t.regs.get d) := by
      simp only [flowJoin_pub] at pub
      rw [h.flags pub.1,h.get d pub.2.1,h.get r pub.2.2]
    have same := h.regs.write d w _ eq
    refine {h with regs := ?_}
    by_cases l : evalCond c s.flags = true <;> by_cases q : evalCond c t.flags = true <;>
      simp only [l,q,↓reduceIte] at same ⊢ <;> exact same
  case lea w d m =>
    exposeSteps ss tt
    exact {h with regs := h.regs.write d w (a.addr m) (h.addr bases)}
  case aluReg op w d r =>
    exposeSteps ss tt
    simp only [update]
    split
    · rename_i same
      obtain ⟨rfl,rfl,hw⟩ := same
      refine {h with regs := ?_,flags := ?_}
      · apply h.regs.put d .pub
        intro _
        rw [evalAlu_xor_self_zero w _ hw.symm,evalAlu_xor_self_zero w _ hw.symm]
      · intro pub
        simp only [h.get _ pub,aluFlags]
    · exact h.alu op w d _ (h.get r)
  case aluImm op w d imm =>
    exposeSteps ss tt
    exact h.alu op w d .pub (fun _ => rfl)
  case cmpReg w l r | testReg w l r =>
    exposeSteps ss tt
    refine {h with flags := ?_}
    simp only [update,Flow.setF,flowJoin_pub]
    rintro ⟨hl,hr⟩
    rw [h.get l hl,h.get r hr]
  case cmpImm w l imm =>
    exposeSteps ss tt
    refine {h with flags := fun pub => ?_}
    simp only [h.get l pub]
  case jmpTable idx scratch base d ts =>
    have hidx : s.regs.get idx = t.regs.get idx := h.get idx (by simpa [divisor,tableIdx,Flow.opt] using obs.2.2.2)
    rw [hidx] at ss
    by_cases hk : (t.regs.get idx).toNat < ts.size <;> simp only [hk,↓reduceDIte] at ss tt
    · cases ss; cases tt
      refine {h with flags := fun _ => rfl, regs := ?_}
      intro r hr
      simp only [RegFile.set]
      by_cases h1 : r = base
      · simp [h1]
      · by_cases h2 : r = scratch
        · simp [h2]
        · simp [h1, h2]; exact h.get r hr
    · cases ss; cases tt
      exact {h with flags := fun _ => rfl}
  case imulReg w d r =>
    exposeSteps ss tt
    refine {h with flags := fun pub => ?_,regs := ?_}
    · apply h.regs.write d w (flowJoin (a.x d) (a.x r))
      intro pub; rw [h.get d (flowJoin_pub.mp pub).1,h.get r (flowJoin_pub.mp pub).2]
    · simp only [update, Flow.write, Flow.setF, Flow.put, flowJoin_pub] at pub
      rw [h.get d pub.1,h.get r pub.2]
  case imulImm w d r imm =>
    exposeSteps ss tt
    refine {h with flags := fun pub => ?_,regs := ?_}
    · apply h.regs.write d w (a.x r)
      intro pub; rw [h.get r pub]
    · simp only [update, Flow.write, Flow.setF, Flow.put] at pub
      rw [h.get r pub]
  case xchg w l r =>
    exposeSteps ss tt
    exact {h with regs := (h.regs.write l w (a.x r) (h.get r)).write r w (a.x l) (h.get l)}
  case mul w r =>
    exposeSteps ss tt
    let l := flowJoin (a.x .rax) (a.x r)
    have prod (pub : l = .pub) :
        (readBits w (s.regs.get .rax)).toNat * (readBits w (s.regs.get r)).toNat =
        (readBits w (t.regs.get .rax)).toNat * (readBits w (t.regs.get r)).toNat := by
      rw [h.get .rax (flowJoin_pub.mp pub).1,h.get r (flowJoin_pub.mp pub).2]
    by_cases byte : (w == .w8) = true <;> simp only [update,byte,Bool.false_eq_true,↓reduceIte]
    · refine {h with flags := fun pub => ?_,regs := ?_}
      · apply h.regs.write .rax .w16 l; intro pub; rw [prod pub]
      · rw [h.get .rax (flowJoin_pub.mp pub).1,h.get r (flowJoin_pub.mp pub).2]
    · refine {h with flags := fun pub => ?_,regs := ?_}
      · apply RegEq.write _ .rdx w l
        · intro pub; rw [prod pub]
        · apply h.regs.write .rax w l; intro pub; rw [prod pub]
      · rw [h.get .rax (flowJoin_pub.mp pub).1,h.get r (flowJoin_pub.mp pub).2]
  case cqo w =>
    exposeSteps ss tt
    refine {h with regs := ?_}
    apply h.regs.put .rdx (a.x .rax)
    intro pub; rw [h.get .rax pub]
  case neg w d =>
    exposeSteps ss tt
    refine {h with regs := ?_,flags := fun pub => ?_}
    · apply RegEq.same h d; intro pub; rw [h.get d pub]
    · simp only [h.get d pub]
  case incDec inc w d | unary64 d rot =>
    exposeSteps ss tt
    refine {h with regs := ?_,flags := ?_}
    · apply RegEq.same h d; intro pub; rw [h.get d pub]
    · simp only [update,Flow.setF,flowJoin_pub]
      rintro ⟨hf,hd⟩
      rw [h.flags hf,h.get d hd]
  case rotateCL right w d =>
    exposeSteps ss tt
    have hc : s.regs.get .rcx = t.regs.get .rcx := h.get _ obs.2.2.1
    refine {h with regs := ?_,flags := ?_}
    · apply RegEq.same h d; intro pub; rw [h.get d pub,hc]
    · simp only [update,Flow.setF,flowJoin_pub]
      rintro ⟨hf,hd⟩
      rw [h.flags hf,h.get d hd,hc]
  case bswap w d =>
    exposeSteps ss tt
    refine {h with regs := ?_}
    apply RegEq.same h d; intro pub; rw [h.get d pub]
  case setcc d c =>
    exposeSteps ss tt
    refine {h with regs := ?_}
    apply h.regs.put d a.flags
    intro pub; rw [h.flags pub]
  case adcReg sub w d r =>
    exposeSteps ss tt
    refine {h with regs := ?_, flags := ?_}
    · apply h.regs.put d (flowJoin a.flags (flowJoin (a.x d) (a.x r)))
      simp only [flowJoin_pub]
      rintro ⟨hf,hd,hr⟩; rw [h.flags hf,h.get d hd,h.get r hr]
    · simp only [update,Flow.put,Flow.setF,flowJoin_pub]
      rintro ⟨hf,hd,hr⟩; rw [h.flags hf,h.get d hd,h.get r hr]
  case shrx w d r c | shlx w d r c | sarx w d r c =>
    exposeSteps ss tt
    refine {h with regs := ?_}
    apply h.regs.put d (flowJoin (a.x r) (a.x c))
    intro pub; rw [h.get r (flowJoin_pub.mp pub).1,h.get c (flowJoin_pub.mp pub).2]
  case bzhi w d r c =>
    exposeSteps ss tt
    refine {h with regs := ?_,flags := ?_}
    · apply h.regs.put d (flowJoin (a.x r) (a.x c))
      intro pub; rw [h.get r (flowJoin_pub.mp pub).1,h.get c (flowJoin_pub.mp pub).2]
    · simp only [update,Flow.put,Flow.setF,flowJoin_pub]
      rintro ⟨hr,hc⟩; rw [h.get r hr,h.get c hc]
  case vecPure | gprToVec | vecLoad =>
    exposeSteps ss tt
    exact {h with vec := oracle.bank}
  case vecPtest =>
    exposeSteps ss tt
    exact {h with flags := oracle.flags}
  case vecToGpr d w out =>
    exposeSteps ss tt
    refine {h with regs := ?_}
    apply h.regs.write d w (a.inputs z)
    intro pub; rw [oracle.data pub]
  case ucomis dbl l r =>
    exposeSteps ss tt
    refine {h with flags := ?_}
    simp only [update,Flow.setF,flowJoin_pub]
    rintro ⟨hl,hr⟩
    rw [h.vec l hl,h.vec r hr]
  case nop | assertFact | jmp | jcc | kmovFromGpr =>
    exposeSteps ss tt
    exact {h with}
  case ret => split at ss <;> contradiction
  case loadMem w d m | movzxMem w d m | movsxMem w d m =>
    exposeSteps ss tt
    refine {h with regs := ?_}
    apply h.regs.write d w a.heap
    intro pub
    have hm : a.addr m = .pub := obs.1
    rw [h.loaded bases hm (by assumption) (by assumption) pub]
  case cmpMem r m reverse =>
    exposeSteps ss tt
    refine {h with flags := ?_}
    simp only [update,Flow.setF,flowJoin_pub]
    rintro ⟨hr,pub⟩
    have hm : a.addr m = .pub := obs.1
    rw [h.loaded bases hm (by assumption) (by assumption) pub,h.get r hr]
  case storeReg | storeImm =>
    exposeSteps ss tt
    exact {h with heap := by intro eq; contradiction}
  case aluMem op d m =>
    exposeSteps ss tt
    apply h.alu op m.width d a.heap
    apply h.read bases (.mem m) (by assumption) (by assumption)
    intro j eq; cases eq; exact obs.1
  case count op d src =>
    exposeSteps ss tt
    rename_i x hx _ _ _ y hy _
    have mem : ∀ m, src = .mem m → a.addr m = .pub := by
      intro m eq; subst src; exact obs.1
    refine {h with regs := ?_,flags := ?_}
    · apply h.regs.write d src.width (a.source src)
      intro pub; rw [h.read bases src hx hy mem pub]
    · intro pub
      dsimp only
      rw [h.read bases src hx hy mem pub]
  case crc32 d src =>
    exposeSteps ss tt
    rename_i x hx _ _ y hy
    have mem : ∀ m, src = .mem m → a.addr m = .pub := by
      intro m eq; subst src; exact obs.1
    refine {h with regs := ?_}
    apply h.regs.write d .w32 (flowJoin (a.x d) (a.source src))
    intro pub
    rw [h.read bases src hx hy mem (flowJoin_pub.mp pub).2,
      h.get d (flowJoin_pub.mp pub).1]
  case stackStore r disp push =>
    rw [h.left] at ss
    rw [h.right] at tt
    simp only [update]
    generalize (if push = true then a.sp - 8 else a.sp) = sp at ss tt ⊢
    split at ss <;> try contradiction
    rename_i ok'
    simp only [ok'] at tt
    cases ss; cases tt
    simp only [Bool.or_eq_true,decide_eq_true_eq] at ok'
    exact {h.spill r sp (sp+disp)
      (by omega) with}
  case stackLoad d disp pop =>
    rw [h.left] at ss; rw [h.right] at tt
    exposeSteps ss tt
    refine {h with regs := ?_,left := rfl,right := rfl,slots := ?_}
    · apply h.regs.put d (a.slot (a.sp+disp))
      intro pub
      apply Option.some.inj
      exact Eq.trans (Eq.symm (by assumption)) ((h.slots _ pub).trans (by assumption))
    · intro k hk
      simp only [keepSlots,h.slots k hk]
  case callerStackLoad w d off =>
    exposeSteps ss tt
    refine {h with regs := ?_}
    apply h.regs.write d w (a.slot (8+off.toNat))
    intro pub
    apply Option.some.inj
    exact Eq.trans (Eq.symm (by assumption)) ((h.slots _ pub).trans (by assumption))
  case adjRsp delta =>
    exposeSteps ss tt
    refine {h with left := ?_,right := ?_,slots := ?_,flags := ?_}
    · intro pub
      have eq : flowJoin (a.x .rsp) a.flags = .pub := pub
      simp only [h.left,h.right,h.get .rsp (flowJoin_pub.mp eq).1,h.flags (flowJoin_pub.mp eq).2]
    · simp [update,Flow.setF,Flow.resize,h.left]
    · simp [update,Flow.setF,Flow.resize,h.right]
    · intro k hk; simp only [keepSlots,h.left,h.right,h.slots k hk]
  case stackZero n =>
    exposeSteps ss tt
    refine {h with regs := h.regs.put .r11 .pub (x := 0) (fun _ => rfl),flags := ?_,slots := ?_}
    · intro pub; simp only [h.flags pub]
    · intro k hk
      simp only [h.left,h.right]
      split
      · exact h.slots _ (clear_slot hk (by assumption))
      · rfl
  case arrLoad w d m =>
    exposeSteps ss tt
    refine {h with regs := ?_}
    apply h.regs.write d w .priv; intro pub; contradiction
  case arrStore m src imm =>
    exposeSteps ss tt
    refine {h with slots := ?_}
    intro k hk
    simp only [MachineState.storeArray,h.stackAddr (m := m) obs.1,h.slots k hk]
  case vecStore aligned m =>
    by_cases stack : m.stack = true <;> simp only [stack,↓reduceIte] at ss tt
    · exposeSteps ss tt
      refine {h with slots := ?_,heap := by intro eq; contradiction}
      intro k hk
      have pub : a.inputs z = .pub := by simpa [stack] using ok
      simp only [MachineState.vecStoreSlot,h.left,h.right,h.slots k hk,oracle.data pub]
    · exposeSteps ss tt
      exact {h with heap := by intro eq; contradiction}

end MallowCert.X86.Ct
