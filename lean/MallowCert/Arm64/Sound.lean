import MallowCert.Arm64.Check

namespace MallowCert.Arm64

variable {p : Arm64Policy} {im : Image} {e s : State} {ν : Nat → X} {a : Abs}

def AtNode (im : Image) (e : State) (g : Graph) (s : State) : Prop :=
  ∃ pc f ν, f ∈ states g pc ∧ s.pc = im.base + 4*pc ∧ Holds im e ν f.1 s

def Layout (im : Image) : Prop := im.base % 4 = 0 ∧ im.base + 4 * im.code.size < 2^64

theorem inspect_closed {g} (ok : closed p im.code g = true) {pc f} (hn : f ∈ states g pc) :
    Backed f.1 ∧ ∃ i next, im.code[pc]? = some i ∧ i.valid = true ∧ edges p pc f.1 i = some next ∧
      ∀ n ∈ next, covers g n = true := by
  simp only [closed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have lt : pc ∈ g.pcs := by
    unfold states at hn
    split at hn
    · contradiction
    cases h : g.rows[pc-g.start]? with
    | none => simp [h] at hn
    | some _ =>
      have := (Array.getElem?_eq_some_iff.mp h).choose
      simp [Graph.pcs]; omega
  obtain ⟨back,all⟩ := ok.2 pc lt f hn
  refine ⟨back,?_⟩
  cases eq : inspect p im.code (pc,f.1) with
  | none => simp [eq] at all
  | some next =>
    simp only [eq,List.all_eq_true] at all
    simp [inspect,guard,Option.bind_eq_some_iff] at eq
    obtain ⟨i,hi,⟨hv,_⟩,hn⟩ := eq
    exact ⟨i,next,hi,hv,hn,all⟩

theorem node_bound {g} (ok : closed p im.code g = true) {n} (hn : covers g n = true) : n.1 < im.code.size := by
  obtain ⟨f,hf,_⟩ := List.any_eq_true.mp hn
  obtain ⟨_,_,_,hi,_⟩ := inspect_closed ok hf
  exact (Array.getElem?_eq_some_iff.mp hi).choose

theorem at_node {g n} (hn : covers g n = true)
    (hp : s.pc = im.base + 4*n.1) (h : Holds im e ν n.2 s) : AtNode im e g s := by
  obtain ⟨f,hf,le⟩ := List.any_eq_true.mp hn
  obtain ⟨_,h⟩ := bindAll_sound h f.2
  exact ⟨n.1,f,_,hf,hp,implies_sound h le⟩

theorem jump_sound {pc g} (ok : closed p im.code g = true)
    (layout : Layout im) (hp : s.pc = im.base + 4*pc) (h : Holds im e ν a s)
    {take : Bool} {d : Int} (lo : 0 ≤ (pc : Int) + (if take then d else 1))
    (hn : covers g (((pc : Int) + (if take then d else 1)).toNat,a) = true) :
    ∃ t, branch s take d = some t ∧ AtNode im e g t := by
  have hi := node_bound ok hn
  have limit := layout.2
  let pos := (s.pc : Int) + (if take then 4*d else 4)
  refine ⟨{s with pc := pos.toNat},?_,at_node hn ?_ (h.atPc _)⟩
  · cases take <;> simp [pos,branch,guard,Option.bind_eq_some_iff] at lo hi ⊢ <;> omega
  · cases take <;> simp [pos] at lo ⊢ <;> omega

def Progress (p : Arm64Policy) (im : Image) (e : State) (g : Graph) (s : State) (i : Arm64Insn) : Prop :=
  (∃ name t q, i = .bl name ∧ step im s i = some t ∧ q ∈ p.targets ∧
    Entry (p.forProc q) im t ∧ ∀ u, Returned im t u → AtNode im e g (resume u)) ∨
  (∀ name, i ≠ .bl name) ∧ DivSafe s i ∧ ((i = .ret ∧ Preserved e s) ∨ (∃ k, i = .brk k) ∨
    i ≠ .ret ∧ ∃ t, step im s i = some t ∧ AtNode im e g t)

theorem branch_pair {pc g} (ok : closed p im.code g = true)
    (layout : Layout im) (hp : s.pc = im.base + 4*pc)
    {take : Bool} {d : Int} {b f : Abs} (ht : take = true → Holds im e ν b s)
    (hfall : take = false → Holds im e ν f s)
    (lo : 0 ≤ (pc : Int) + d) (hn : covers g (((pc : Int) + d).toNat,b) = true)
    (hf : covers g (pc+1,f) = true) :
    ∃ t, branch s take d = some t ∧ AtNode im e g t := by
  cases take
  · exact jump_sound ok layout hp (hfall rfl) (by simp; omega) (by simpa)
  · exact jump_sound ok layout hp (ht rfl) lo hn

set_option maxHeartbeats 900000 in
theorem progress (wf : MemWF im) (he : Entry p im e) (layout : Layout im)
    {pc g next i} (ok : closed p im.code g = true)
    (hp : s.pc = im.base + 4*pc) (h₀ : Holds im e ν a s) (valid : i.valid = true)
    (trans : edges p pc a i = some next) (sub : ∀ n ∈ next, covers g n = true) :
    Progress p im e g s i := by
  unfold edges at trans
  obtain ⟨ν,h⟩ := prep_sound h₀ pc i
  dsimp only at trans
  generalize prep pc i a = a at trans h
  split at trans
  · right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff] at trans
    exact ⟨trivial,.inl ⟨rfl,restored h trans.1⟩⟩
  · exact .inr ⟨by simp,trivial,.inr (.inl ⟨_,rfl⟩)⟩
  · left
    simp [guard,Option.bind_eq_some_iff] at trans
    obtain ⟨⟨q,hq,rfl,borrow⟩,rfl⟩ := trans
    obtain ⟨addr,resolve,dest⟩ := he.linked q hq
    refine ⟨q.name,callState s addr,q,rfl,?_,hq,borrow_sound he h borrow dest,?_⟩
    · simp [step,valid,guard,resolve,callState,State.put]
    · intro u post
      apply at_node (n := (pc+1,afterCall a)) (sub _ (by simp)) _ (return_sound he h post)
      have hi := node_bound ok (n := (pc+1,afterCall a)) (sub _ (by simp))
      have := layout.2
      simp [resume,State.read,post.1.2.1,callState,State.put,Nat.mod_eq_of_lt (show s.pc+4 < 2^64 by omega)]
      omega
  · right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr (.inr ⟨by simp,?_⟩)⟩
    simp [step,guard,valid]
    exact jump_sound ok layout hp h lo (sub _ (by simp))
  · right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr (.inr ⟨by simp,?_⟩)⟩
    simp [step,guard,valid]
    rename_i c k
    cases yes : known a c
    · cases no : known a (inverse c)
      · simp [yes,no] at sub
        exact branch_pair ok layout hp (assume_sound he h h.cmp)
          (fun f => assume_sound he h h.cmp (by rw [inverse_holds,f]; rfl)) lo sub.1 sub.2
      · have f := known_sound h no
        rw [inverse_holds] at f
        simp at f
        rw [f]
        simp [yes,no] at sub
        exact jump_sound ok layout hp h (by simp; omega) (by simpa using sub)
    · rw [known_sound h yes]
      exact jump_sound ok layout hp (assume_sound he h h.cmp (known_sound h yes)) lo (sub _ (by simp [yes]))
  · right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr (.inr ⟨by simp,?_⟩)⟩
    simp only [step,guard,valid]
    simp [Arm64Insn.valid] at valid
    exact branch_pair ok layout hp (fun z => assumeZ_sound he h valid z) (fun z => assumeZ_sound he h valid z)
      lo (sub _ (by simp)) (sub _ (by simp))
  · right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr (.inr ⟨by simp,?_⟩)⟩
    simp only [step,guard,valid]
    simp [Arm64Insn.valid] at valid
    rename_i w n k
    refine branch_pair (b := assumeZ p a w n false) (f := assumeZ p a w n true) ok layout hp
      (fun z => assumeZ_sound he h valid ?_) (fun z => assumeZ_sound he h valid ?_) lo (sub _ (by simp)) (sub _ (by simp))
    · simpa using z
    · simpa using z
  · right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr (.inr ⟨by simp,?_⟩)⟩
    simp [step,guard,valid]
    exact branch_pair ok layout hp (fun _ => h) (fun _ => h) lo (sub _ (by simp)) (sub _ (by simp))
  · right
    refine ⟨?_,?_⟩
    · intro name eq
      subst i
      simp_all
    simp [Option.bind_eq_some_iff] at trans
    obtain ⟨b,adv,rfl⟩ := trans
    obtain ⟨div,t,st,pos,ht⟩ := advance_sound wf he h valid adv
    have nr : i ≠ .ret := by rintro rfl; simp [advance] at adv
    exact ⟨div,.inr (.inr ⟨nr,t,st,at_node (n := (pc+1,b)) (sub _ (by simp)) (by dsimp only; omega) ht⟩)⟩

theorem node_progress (wf : MemWF im) (he : Entry p im e) (layout : Layout im)
    {g} (ok : closed p im.code g = true) (hs : AtNode im e g s) :
    stackOK im s ∧ ReadOnly im e s.bytes ∧ s.x .x18 = e.x .x18 ∧
    ∃ i, fetch im s = some i ∧ Progress p im e g s i := by
  obtain ⟨pc,f,ν,hn,hp,h⟩ := hs
  obtain ⟨_,i,next,hi,valid,trans,sub⟩ := inspect_closed ok hn
  refine ⟨h.stack,h.ro,h.platform,i,?_,progress wf he layout ok hp h valid trans sub⟩
  have := layout.1
  simp [fetch,guard,show im.base ≤ s.pc by omega,show s.pc % 4 = 0 by omega,
    show (s.pc-im.base)/4 = pc by omega,hi]

/-- The shadow stack tracks each entry, including nested calls. A top-level
    RET ends reachability, while a nested RET continues at the saved LR.
    BRK ends it at any depth. -/
inductive Reachable (im : Image) (root : State) : List State → State → Prop where
  | start : Reachable im root [root] root
  | next {fs s t i} : Reachable im root fs s → fetch im s = some i →
      i ≠ .ret → (∀ name, i ≠ .bl name) → step im s i = some t → Reachable im root fs t
  | call {fs s t name} : Reachable im root fs s → fetch im s = some (.bl name) →
      step im s (.bl name) = some t → Reachable im root (t::fs) t
  | pop {fs s t e} : Reachable im root (e::fs) s → fs ≠ [] → fetch im s = some .ret →
      step im s .ret = some t → Reachable im root fs t

def Safe (im : Image) (root : State) : Prop :=
  ∀ e fs s, Reachable im root (e::fs) s →
    stackOK im s ∧ FrameSafe e s ∧ ReadOnly im root s.bytes ∧ s.x .x18 = root.x .x18 ∧
    ∃ i, fetch im s = some i ∧ DivSafe s i ∧ (i = .ret → Returned im e s) ∧
      ((∃ t, step im s i = some t) ∨ ∃ k, i = .brk k)

/-- No reachable instruction faults. -/
theorem Safe.no_fault {im : Image} {root e s : State} {fs : List State}
    (safe : Safe im root) (reach : Reachable im root (e::fs) s) :
    ∃ i, fetch im s = some i ∧ exec im s i ≠ .fault := by
  obtain ⟨_,_,_,_,i,hi,_,_,⟨t,st⟩ | ⟨k,rfl⟩⟩ := safe e fs s reach
  · exact ⟨i,hi,by simp [exec_step st]⟩
  · exact ⟨_,hi,by simp [exec]⟩

/-- A trap leaves the stack in bounds, every callee-saved register intact or
    saved in the active frame, and all read-only memory unchanged. -/
theorem Safe.trap {im : Image} {root e s : State} {fs : List State} {k : UInt16}
    (safe : Safe im root) (reach : Reachable im root (e::fs) s) (_ : fetch im s = some (.brk k)) :
    exec im s (.brk k) = .trap s k ∧ (∀ t, step im s (.brk k) ≠ some t) ∧
    stackOK im s ∧ FrameSafe e s ∧ ReadOnly im root s.bytes ∧ s.x .x18 = root.x .x18 := by
  obtain ⟨hs,frame,ro,platform,_⟩ := safe e fs s reach
  exact ⟨(brk_terminal im s k).1,(brk_terminal im s k).2,hs,frame,ro,platform⟩

-- The return continuation is universal over all states satisfying the
-- callee's postcondition. No execution fuel or termination assumption.
inductive Active (im : Image) (root : State) (cert : Arm64Cert) : List State → State → Prop where
  | frame {e s fs g p} :
      Entry p im e → ReadOnly im root e.bytes → e.x .x18 = root.x .x18 →
      closed p im.code g = true →
      (∀ q ∈ p.targets, checkProc (p.forProc q) cert im.code = true) →
      AtNode im e g s →
      (fs ≠ [] → ∀ u, Returned im e u → Active im root cert fs (resume u)) →
      Active im root cert (e::fs) s

theorem activate {root fs cert} (he : Entry p im e) (ro : ReadOnly im root e.bytes)
    (platform : e.x .x18 = root.x .x18) (ok : checkProc p cert im.code = true)
    (targets : ∀ q ∈ p.targets, checkProc (p.forProc q) cert im.code = true)
    (k : fs ≠ [] → ∀ u, Returned im e u → Active im root cert fs (resume u)) :
    Active im root cert (e::fs) e := by
  have ok := (Bool.and_eq_true_iff.mp ok).2
  refine .frame he ro platform ok targets ?_ k
  simp only [closed,Bool.and_eq_true] at ok
  exact at_node ok.1 he.pc (initial (ν := fun _ => 0) he)

theorem arm64_certify_sound {cert} (ok : arm64_certify p cert im.code = true)
    (wf : MemWF im) (layout : Layout im) (he : Entry p im e) : Safe im e := by
  simp only [arm64_certify,Bool.and_eq_true,List.all_eq_true] at ok
  have inv {fs s} (reach : Reachable im e fs s) : Active im e cert fs s := by
    induction reach with
    | start => exact activate he (fun _ _ _ _ _ _ => rfl) rfl ok.1 ok.2 (by simp)
    | next _ hf nr nc st ih =>
      cases ih with
      | frame entry ro hx cl targets node k =>
        obtain ⟨_,_,_,_,fi,post⟩ := node_progress wf entry layout cl node
        rw [hf] at fi
        cases fi
        rcases post with ⟨name,_,_,eq,_⟩ | ⟨_,_,⟨eq,_⟩ | ⟨_,rfl⟩ | ⟨_,_,ht,hn⟩⟩
        · exact False.elim (nc name eq)
        · contradiction
        · exact absurd st ((brk_terminal ..).2 _)
        · rw [st] at ht; cases ht; exact .frame entry ro hx cl targets hn k
    | @call _ source target _ _ hf st ih =>
      cases ih with
      | @frame entry s fs g p ent ro hx cl targets node k =>
        obtain ⟨_,hr,hx',_,fi,post⟩ := node_progress wf ent layout cl node
        rw [hf] at fi
        cases fi
        rcases post with ⟨name,t,q,_,ht,hq,child,cont⟩ | ⟨nc,_⟩
        · rw [st] at ht
          cases ht
          have data : target.bytes = source.bytes ∧ target.x .x18 = source.x .x18 := by
            simp [step,guard,Option.bind_eq_some_iff] at st
            obtain ⟨_,_,_,rfl⟩ := st
            simp [State.put]
          apply activate child _ (data.2.trans (hx'.trans hx)) (targets q hq) targets
          · intro _ u hu
            exact .frame ent ro hx cl targets (cont u hu) k
          · rw [data.1]
            exact ro.trans (s := entry) hr
        · exact False.elim (nc _ rfl)
    | pop _ ne hf st ih =>
      cases ih with
      | frame ent ro hx cl targets node k =>
        obtain ⟨_,hr,hx',_,fi,post⟩ := node_progress wf ent layout cl node
        rw [hf] at fi
        cases fi
        rcases post with ⟨_,_,_,eq,_⟩ | ⟨_,_,⟨_,pres⟩ | ⟨_,eq⟩ | ⟨nr,_⟩⟩
        · contradiction
        · obtain ⟨_,_,_,_,_,h⟩ := node
          cases st
          exact k ne _ ⟨pres,hr,h.caller,hx'⟩
        · contradiction
        · contradiction
  intro entry fs s reach
  cases inv reach with
  | frame ent ro hx cl targets node k =>
    obtain ⟨hs,hr,hx',i,hi,post⟩ := node_progress wf ent layout cl node
    obtain ⟨_,_,_,hg,_,h⟩ := node
    refine ⟨hs,h.frameSafe (inspect_closed cl hg).1,ro.trans (s := entry) hr,hx'.trans hx,i,hi,?_⟩
    rcases post with ⟨_,t,_,rfl,st,_⟩ | ⟨_,div,⟨rfl,pres⟩ | ⟨k,rfl⟩ | ⟨ne,t,st,_⟩⟩
    · exact ⟨trivial,by simp,.inl ⟨t,st⟩⟩
    · exact ⟨div,fun _ => ⟨pres,hr,h.caller,hx'⟩,.inl ⟨_,rfl⟩⟩
    · exact ⟨trivial,by simp,.inr ⟨k,rfl⟩⟩
    · exact ⟨div,fun eq => False.elim (ne eq),.inl ⟨t,st⟩⟩

theorem Safe.immutable_slice (he : Entry p im e) (safe : Safe im e)
    {l} (hl : l ∈ p.slices) (ro : l.write = false) {entry fs} (reach : Reachable im e (entry::fs) s)
    {i : Nat} (hi : i < (l.count.read e).toNat * l.stride) :
    s.bytes ((l.base.read e).toNat+i) = e.bytes ((l.base.read e).toNat+i) := by
  obtain ⟨_,_,_,r,hr,base,len,_,_,perm,_⟩ := he.slices l hl
  exact (safe entry fs s reach).2.2.1 r hr (perm.trans ro) _ (by rw [base]; omega)
    (by rw [base,len]; omega)

end MallowCert.Arm64
