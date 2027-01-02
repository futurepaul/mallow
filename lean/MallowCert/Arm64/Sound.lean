import MallowCert.Arm64.Concurrent

namespace MallowCert.Arm64

variable {p : Arm64Policy} {im : Image} {e s : State} {ν : Nat → X} {a : Abs}

def AtNode (im : Image) (e : State) (g : Graph) (s : State) : Prop :=
  ∃ pc f ν, f ∈ states g pc ∧ s.pc = im.base + 4*pc ∧ Holds im e ν f.1 s

def Layout (im : Image) : Prop := im.base % 4 = 0 ∧ im.base + 4 * im.code.size < 2^64

theorem inspect_closed {g} (ok : closed p im.code g = true) {pc f} (hn : f ∈ states g pc) :
    Backed f.1 p.cold ∧ ∃ i next, im.code[pc]? = some i ∧ i.valid = true ∧ edges p im.code pc f.1 i = some next ∧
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
  (∃ name t q, i = .bl name ∧ step im s i = some t ∧ q ∈ p.targets ∧ q.cold = coldTarget p.targets name ∧
    Entry (p.forProc q) im t ∧ ∀ u, Returned im t u im.shared q.cold → AtNode im e g (resume u)) ∨
  (∃ k t q, i = .b k ∧ step im s i = some t ∧ q ∈ p.targets ∧
    Entry (p.forProc q) im t ∧ Returned im e t im.shared p.cold ∧ q.cold = p.cold ∧
    ((p.stop ≠ 0 ∧ (q.start < p.start ∨ p.stop ≤ q.start)) ∨ q.start = p.start)) ∨
  (∀ name, i ≠ .bl name) ∧ DivSafe s i ∧ ((i = .ret ∧ Preserved e s p.cold) ∨ (∃ k, i = .brk k) ∨
    i ≠ .ret ∧ ∃ t, step im s i = some t ∧ AtNode im e g t ∧
      (∀ n, i = .br n → (t.pc - im.base) / 4 ∈ exits im.code ((s.pc - im.base) / 4) i))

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

theorem branch_live {pc g} (ok : closed p im.code g = true)
    (layout : Layout im) (hp : s.pc = im.base + 4*pc)
    {take : Bool} {d : Int} {b f : Abs} (ht : take = true → Holds im e ν b s)
    (hfall : take = false → Holds im e ν f s)
    (lo : 0 ≤ (pc : Int) + d)
    (sub : ∀ n ∈ liveBranch (((pc : Int) + d).toNat, b) ++ liveBranch (pc+1, f), covers g n = true) :
    ∃ t, branch s take d = some t ∧ AtNode im e g t := by
  have mem_live {n : Node} (hn : Holds im e ν n.2 s) : n ∈ liveBranch n := by
    have hf : infeasible n.2.edges = false := Bool.eq_false_iff.mpr fun bad => infeasible_sound hn.edges bad
    simp [liveBranch, hf]
  cases take
  · have h' := hfall rfl
    exact jump_sound ok layout hp h' (by simp; omega)
      (by simpa using sub (pc+1, f) (List.mem_append_right _ (mem_live h')))
  · have h' := ht rfl
    exact jump_sound ok layout hp h' lo
      (sub _ (List.mem_append_left _ (mem_live h')))

set_option maxHeartbeats 900000 in
theorem progress (wf : MemWF im) (he : Entry p im e) (layout : Layout im)
    {pc g next i} (ok : closed p im.code g = true)
    (hp : s.pc = im.base + 4*pc) (h₀ : Holds im e ν a s) (valid : i.valid = true)
    (trans : edges p im.code pc a i = some next) (sub : ∀ n ∈ next, covers g n = true) :
    Progress p im e g s i := by
  have live : infeasible a.edges = false := Bool.eq_false_iff.mpr fun bad => infeasible_sound h₀.edges bad
  have trans : edgesCore p im.code pc a i = some next := by
    unfold edges at trans
    cases hc : edgesCore p im.code pc a i with
    | none => simp [hc, live] at trans
    | some ns => simp [hc] at trans; exact congrArg some trans
  unfold edgesCore at trans
  obtain ⟨ν,h⟩ := prep_sound (p := p) h₀ pc i
  dsimp only at trans
  generalize prep p pc i a = a at trans h
  split at trans
  · right; right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff] at trans
    exact ⟨trivial,.inl ⟨rfl,restored h trans.1⟩⟩
  · exact .inr (.inr ⟨by simp,trivial,.inr (.inl ⟨_,rfl⟩)⟩)
  · left
    simp [guard,Option.bind_eq_some_iff] at trans
    obtain ⟨⟨q,hq,rfl,cold,borrow⟩,rfl⟩ := trans
    obtain ⟨addr,resolve,dest⟩ := he.linked q hq
    refine ⟨q.name,callState s addr,q,rfl,?_,hq,cold,borrow_sound he h borrow dest,?_⟩
    · simp [step,valid,guard,resolve,callState,State.put]
    · intro u post
      rw [cold] at post
      apply at_node (n := (pc+1,afterCall a (coldTarget p.targets q.name))) (sub _ (by simp)) _ (return_sound he h post)
      have hi := node_bound ok (n := (pc+1,afterCall a (coldTarget p.targets q.name))) (sub _ (by simp))
      have := layout.2
      simp [resume,State.read,post.1.2.1,callState,State.put,Nat.mod_eq_of_lt (show s.pc+4 < 2^64 by omega)]
      omega
  · rename_i k _
    simp [guard, Option.bind_eq_some_iff] at trans
    obtain ⟨lo, htrans⟩ := trans
    split at htrans
    · rename_i hcond
      simp [Option.bind_eq_some_iff] at htrans
      obtain ⟨⟨bal, q, hq, hstart, cold, borrow⟩, _⟩ := htrans
      right; left
      obtain ⟨addr, _, haddr⟩ := he.linked q hq
      have hlt : im.base + 4 * q.start < 2^64 := haddr ▸ addr.isLt
      let t : State := { s with pc := im.base + 4 * q.start }
      have hstep : step im s (.b k) = some t := by
        have hpos : (↑s.pc + 4 * k.toInt : Int) = ↑(im.base + 4 * q.start) := by omega
        simp [step, valid, guard, branch, hpos, show (0 : Int) ≤ ↑im.base + 4 * ↑q.start by omega,
          show (↑im.base + 4 * ↑q.start : Int) < 18446744073709551616 by omega,
          show (↑im.base + 4 * ↑q.start : Int).toNat = im.base + 4 * q.start by omega, t]
      have hrange : (p.stop ≠ 0 ∧ (q.start < p.start ∨ p.stop ≤ q.start)) ∨ q.start = p.start := by
        rw [hstart]
        rcases hcond with ⟨h1, h2⟩ | ⟨⟨h1, _⟩, _⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr h1
      exact ⟨k, t, q, rfl, hstep, hq, tailBorrow_sound he h borrow rfl,
        ⟨restored (h.atPc _) bal, h.ro, h.caller, h.platform⟩, cold, hrange⟩
    · right; right
      cases htrans
      refine ⟨by simp, trivial, .inr (.inr ⟨by simp, ?_⟩)⟩
      suffices ∃ t, step im s (.b k) = some t ∧ AtNode im e g t by
        obtain ⟨t, ht, hn⟩ := this; exact ⟨t, ht, hn, by simp⟩
      simp [step, guard]
      exact jump_sound ok layout hp h lo (sub _ (by simp))
  · right; right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr (.inr ⟨by simp,?_⟩)⟩
    suffices ∃ t, step im s _ = some t ∧ AtNode im e g t by
      obtain ⟨t,ht,hn⟩ := this; exact ⟨t,ht,hn,by simp⟩
    simp [step,guard,valid]
    rename_i c k
    cases yes : known a c
    · cases no : known a (inverse c)
      · exact branch_live ok layout hp (assume_sound he h h.cmp)
          (fun f => assume_sound he h h.cmp (by rw [inverse_holds,f]; rfl)) lo
          (fun n hn => sub n (by simpa [yes, no] using hn))
      · have f := known_sound h no
        rw [inverse_holds] at f
        simp at f
        rw [f]
        simp [yes,no] at sub
        exact jump_sound ok layout hp h (by simp; omega) (by simpa using sub)
    · rw [known_sound h yes]
      have h' := assume_sound he h h.cmp (known_sound h yes)
      have hf : infeasible (assume p a a.cmp c).edges = false :=
        Bool.eq_false_iff.mpr fun bad => infeasible_sound h'.edges bad
      exact jump_sound ok layout hp h' lo (sub _ (by simp [yes, liveBranch, hf]))
  · right; right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr (.inr ⟨by simp,?_⟩)⟩
    suffices ∃ t, step im s _ = some t ∧ AtNode im e g t by
      obtain ⟨t,ht,hn⟩ := this; exact ⟨t,ht,hn,by simp⟩
    simp only [step,guard,valid]
    simp [Arm64Insn.valid] at valid
    exact branch_live ok layout hp (fun z => assumeZ_sound he h valid z) (fun z => assumeZ_sound he h valid z) lo sub
  · right; right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr (.inr ⟨by simp,?_⟩)⟩
    suffices ∃ t, step im s _ = some t ∧ AtNode im e g t by
      obtain ⟨t,ht,hn⟩ := this; exact ⟨t,ht,hn,by simp⟩
    simp only [step,guard,valid]
    simp [Arm64Insn.valid] at valid
    rename_i w n k
    refine branch_live (b := assumeZ p a w n false) (f := assumeZ p a w n true) ok layout hp
      (fun z => assumeZ_sound he h valid ?_) (fun z => assumeZ_sound he h valid ?_) lo sub
    · simpa using z
    · simpa using z
  · right; right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr (.inr ⟨by simp,?_⟩)⟩
    suffices ∃ t, step im s _ = some t ∧ AtNode im e g t by
      obtain ⟨t,ht,hn⟩ := this; exact ⟨t,ht,hn,by simp⟩
    simp [step,guard,valid]
    exact branch_pair ok layout hp (fun _ => h) (fun _ => h) lo (sub _ (by simp)) (sub _ (by simp))
  · right; right
    refine ⟨by simp,?_⟩
    simp [guard,Option.bind_eq_some_iff,-Prod.exists] at trans
    obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := trans
    refine ⟨trivial,.inr (.inr ⟨by simp,?_⟩)⟩
    suffices ∃ t, step im s _ = some t ∧ AtNode im e g t by
      obtain ⟨t,ht,hn⟩ := this; exact ⟨t,ht,hn,by simp⟩
    simp [step,guard,valid]
    exact branch_pair ok layout hp (fun _ => h) (fun _ => h) lo (sub _ (by simp)) (sub _ (by simp))
  case h_10 d delta _ =>
    right; right
    simp [guard,Option.bind_eq_some_iff] at trans
    obtain ⟨⟨hmod, hlo, hhi⟩, b, hput, rfl⟩ := trans
    have hlim := layout.2
    let targetPc := ((pc : Int) + delta.toInt / 4).toNat
    have haddr : Int.ofNat s.pc + delta.toInt = Int.ofNat (im.base + 4 * targetPc) := by
      simp only [Int.ofNat_eq_natCast, targetPc]; omega
    have hlt : im.base + 4 * targetPc < 2^64 := by dsimp only [targetPc]; omega
    refine ⟨by simp, trivial, .inr (.inr ⟨by simp, ({ s with pc := s.pc + 4 }).put d (BitVec.ofNat 64 (im.base + 4 * targetPc)), ?_, ?_, by simp⟩)⟩
    · simp only [step, guard, valid, ite_true, haddr]
      simp [Int.ofNat_eq_natCast,
        show (0 : Int) ≤ ↑im.base + 4 * ↑targetPc by omega,
        show (↑im.base + 4 * ↑targetPc : Int) < 18446744073709551616 by omega,
        show (↑im.base + 4 * ↑targetPc : Int).toNat = im.base + 4 * targetPc by omega]
    · apply at_node (n := (pc + 1, b)) (sub _ (by simp)) (by simp [put_pc]; omega)
      refine (h.atPc (s.pc + 4)).putX (v := .codeBase targetPc) (by simp [Value.den, hlt]) hput
  case h_11 n _ =>
    right; right
    simp [Option.bind_eq_some_iff] at trans
    obtain ⟨N, htab, hrest⟩ := trans
    cases hreg : a.reg n <;> simp [hreg] at hrest
    rename_i basePc idx
    simp [guard, Option.bind_eq_some_iff] at hrest
    obtain ⟨⟨rfl, hup, _⟩, rfl⟩ := hrest
    have hvalid : n ≠ .sp := by simp [Arm64Insn.valid] at valid; exact valid.1
    have hbounds : 0 < N ∧ N ≤ 4096 ∧ pc + N < im.code.size := by
      unfold tableSize at htab
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at htab
      obtain ⟨_, _, htab⟩ := htab
      split at htab <;> try contradiction
      simp only [Option.bind_eq_some_iff] at htab
      obtain ⟨_, _, htab⟩ := htab
      split at htab <;> try contradiction
      simp only [Option.bind_eq_some_iff] at htab
      obtain ⟨_, _, htab⟩ := htab
      split at htab <;> try contradiction
      split at htab
      · split at htab <;> simp [guard, Option.bind_eq_some_iff] at htab; omega
      · split at htab
        · split at htab
          · split at htab <;> simp [guard, Option.bind_eq_some_iff] at htab; omega
          · simp at htab
        · simp at htab
      · simp at htab
    have hval := h.reg n hvalid
    rw [hreg, Value.den] at hval
    have hk : (env e ν idx).toNat < N := Nat.lt_of_le_of_lt (upper_sound h.edges idx) hup
    have hlim := layout.2
    have halign := layout.1
    have hshift : (env e ν idx <<< 2).toNat = 4 * (env e ν idx).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have htarget : (s.read n).toNat = im.base + 4 * (pc + 1 + (env e ν idx).toNat) := by
      rw [hval.1, BitVec.toNat_add, BitVec.toNat_ofNat, hshift,
        Nat.mod_eq_of_lt hval.2, Nat.mod_eq_of_lt (by omega)]
      omega
    have hmem : pc + 1 + (env e ν idx).toNat ∈ List.range' (pc + 1) N :=
      List.mem_range'.mpr ⟨(env e ν idx).toNat, hk, by omega⟩
    refine ⟨by simp, trivial, .inr (.inr ⟨by simp, { s with pc := (s.read n).toNat }, ?_, ?_, ?_⟩)⟩
    · simp only [step, guard, valid, ite_true, htarget]
      have h1 : im.base ≤ im.base + 4 * (pc + 1 + (env e ν idx).toNat) := by omega
      have h2 : (im.base + 4 * (pc + 1 + (env e ν idx).toNat)) % 4 = 0 := by omega
      have h3 : pc + 1 + (env e ν idx).toNat < im.code.size := by omega
      simp [h1, h2, h3]
    · apply at_node (n := (pc + 1 + (env e ν idx).toNat, a))
        (sub _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)) htarget (h.atPc _)
    · rintro m hm
      cases hm
      simp only [exits, show (s.pc - im.base) / 4 = pc by omega, htab, htarget]
      simpa [show (im.base + 4 * (pc + 1 + (env e ν idx).toNat) - im.base) / 4 = pc + 1 + (env e ν idx).toNat by omega] using hmem
  · right; right
    refine ⟨?_,?_⟩
    · intro name eq
      subst i
      simp_all
    simp [Option.bind_eq_some_iff] at trans
    obtain ⟨b,adv,rfl⟩ := trans
    obtain ⟨div,t,st,pos,ht⟩ := advance_sound wf he h valid adv
    have nr : i ≠ .ret := by rintro rfl; simp [advance] at adv
    have nbr : ∀ n, i ≠ .br n := by rintro n rfl; simp [advance] at adv
    exact ⟨div,.inr (.inr ⟨nr,t,st,at_node (n := (pc+1,b)) (sub _ (by simp)) (by dsimp only; omega) ht,
      fun n eq => absurd eq (nbr n)⟩)⟩

theorem node_progress (wf : MemWF im) (he : Entry p im e) (layout : Layout im)
    {g} (ok : closed p im.code g = true) (hs : AtNode im e g s) :
    stackOK im s ∧ ReadOnly im e s.bytes im.shared ∧ s.x .x18 = e.x .x18 ∧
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
inductive ConcurrentReachable (im : Image) (root : State) (shared : Nat → Bool) : List State → State → Prop where
  | start : ConcurrentReachable im root shared [root] root
  | next {fs s t i} : ConcurrentReachable im root shared fs s → fetch im s = some i →
      i ≠ .ret → (∀ name, i ≠ .bl name) → step im s i = some t → ConcurrentReachable im root shared fs t
  | call {fs s t name} : ConcurrentReachable im root shared fs s → fetch im s = some (.bl name) →
      step im s (.bl name) = some t → ConcurrentReachable im root shared (t::fs) t
  | pop {fs s t e} : ConcurrentReachable im root shared (e::fs) s → fs ≠ [] → fetch im s = some .ret →
      step im s .ret = some t → ConcurrentReachable im root shared fs t
  | refresh {fs s} : ConcurrentReachable im root shared fs s → ∀ data,
      ConcurrentReachable im root shared fs (s.refresh shared data)

/-- Includes the state after every possible interference event, even
    immediately before a call, nested return, or potentially trapping check. -/
def Arm64ConcurrentSafe (im : Image) (root : State) (shared : Nat → Bool) : Prop :=
  ∀ e fs s, ConcurrentReachable im root shared (e::fs) s →
    stackOK im s ∧ FrameSafe e s ∧ ReadOnly im root s.bytes shared ∧ s.x .x18 = root.x .x18 ∧
    ∃ i, fetch im s = some i ∧ DivSafe s i ∧ (i = .ret → Returned im e s shared) ∧
      ((∃ t, step im s i = some t ∧
        (∀ n, i = .br n → (t.pc - im.base) / 4 ∈ exits im.code ((s.pc - im.base) / 4) i)) ∨
        ∃ k, i = .brk k)

/-- With an empty mask the environment step is the identity. -/
abbrev Reachable (im : Image) (root : State) := ConcurrentReachable im root (fun _ => false)
def Safe (im : Image) (root : State) : Prop := Arm64ConcurrentSafe im root (fun _ => false)

/-- No reachable instruction faults. -/
theorem Safe.no_fault {im : Image} {root e s : State} {fs : List State}
    (safe : Safe im root) (reach : Reachable im root (e::fs) s) :
    ∃ i, fetch im s = some i ∧ exec im s i ≠ .fault := by
  obtain ⟨_,_,_,_,i,hi,_,_,⟨t,st,_⟩ | ⟨k,rfl⟩⟩ := safe e fs s reach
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
  | frame {e0 e s fs g} {p : Arm64Policy} :
      Returned im e0 e im.shared p.cold →
      Entry p im e → ReadOnly im root e0.bytes im.shared → e0.x .x18 = root.x .x18 →
      closed p im.code g = true →
      (∀ q ∈ p.targets, checkProc (p.forProc q) cert im.code = true) →
      AtNode im e g s →
      (fs ≠ [] → ∀ u, Returned im e0 u im.shared p.cold → Active im root cert fs (resume u)) →
      Active im root cert (e0::fs) s

theorem activate {root fs cert} (he : Entry p im e) (ro : ReadOnly im root e.bytes im.shared)
    (platform : e.x .x18 = root.x .x18) (ok : checkProc p cert im.code = true)
    (targets : ∀ q ∈ p.targets, checkProc (p.forProc q) cert im.code = true)
    (k : fs ≠ [] → ∀ u, Returned im e u im.shared p.cold → Active im root cert fs (resume u)) :
    Active im root cert (e::fs) e := by
  have ok := (Bool.and_eq_true_iff.mp ok).2
  refine .frame (Returned.refl im e im.shared p.cold) he ro platform ok targets ?_ k
  simp only [closed,Bool.and_eq_true] at ok
  exact at_node ok.1 he.pc (initial (ν := fun _ => 0) he)

private theorem certify_shared {cert} (ok : arm64_certify p cert im.code = true)
    (wf : MemWF im) (layout : Layout im) (he : Entry p im e)
    (sep : PrivateStack im im.shared) : Arm64ConcurrentSafe im e im.shared := by
  simp only [arm64_certify,Bool.and_eq_true,List.all_eq_true] at ok
  have inv {fs s} (reach : ConcurrentReachable im e im.shared fs s) : Active im e cert fs s := by
    induction reach with
    | start => exact activate he (fun _ _ _ _ _ _ _ => rfl) rfl ok.1 ok.2 (by simp)
    | refresh _ data ih =>
      cases ih with
      | frame hret entry ro hx cl targets node k =>
        obtain ⟨pc,f,ν,hf,hp,h⟩ := node
        exact .frame hret entry ro hx cl targets ⟨pc,f,ν,hf,hp,h.refresh entry.stack sep data⟩ k
    | next _ hf nr nc st ih =>
      cases ih with
      | frame hret entry ro hx cl targets node k =>
        obtain ⟨_,_,_,_,fi,post⟩ := node_progress wf entry layout cl node
        rw [hf] at fi
        cases fi
        rcases post with ⟨name,_,_,eq,_⟩ | ⟨_,t,q,_,ht,hq,child,htail,cold,_⟩ | ⟨_,_,⟨eq,_⟩ | ⟨_,rfl⟩ | ⟨_,_,ht,hn,_⟩⟩
        · exact False.elim (nc name eq)
        · rw [st] at ht; cases ht
          have cl' := (Bool.and_eq_true_iff.mp (targets q hq)).2
          refine .frame ?_ child ro hx cl' targets ?_ ?_
          · simp only [Arm64Policy.forProc,cold]; exact hret.trans htail
          case refine_3 => simp only [Arm64Policy.forProc,cold]; exact k
          simp only [closed, Bool.and_eq_true] at cl'
          exact at_node cl'.1 child.pc (initial (ν := fun _ => 0) child)
        · contradiction
        · exact absurd st ((brk_terminal ..).2 _)
        · rw [st] at ht; cases ht; exact .frame hret entry ro hx cl targets hn k
    | @call _ source target _ _ hf st ih =>
      cases ih with
      | @frame e0 entry s fs g p hret ent ro hx cl targets node k =>
        obtain ⟨_,hr,hx',_,fi,post⟩ := node_progress wf ent layout cl node
        rw [hf] at fi
        cases fi
        rcases post with ⟨name,t,q,_,ht,hq,_,child,cont⟩ | ⟨_,_,_,eq,_⟩ | ⟨nc,_⟩
        · rw [st] at ht
          cases ht
          have data : target.bytes = source.bytes ∧ target.x .x18 = source.x .x18 := by
            simp [step,guard,Option.bind_eq_some_iff] at st
            obtain ⟨_,_,_,rfl⟩ := st
            simp [State.put]
          apply activate child _ (data.2.trans (hx'.trans (hret.2.2.2.trans hx))) (targets q hq) targets
          · intro _ u hu
            exact .frame hret ent ro hx cl targets (cont u hu) k
          · rw [data.1]
            exact ro.trans (s := e0) (hret.2.1.trans (s := entry) hr)
        · cases eq
        · exact False.elim (nc _ rfl)
    | pop _ ne hf st ih =>
      cases ih with
      | frame hret ent ro hx cl targets node k =>
        obtain ⟨_,hr,hx',_,fi,post⟩ := node_progress wf ent layout cl node
        rw [hf] at fi
        cases fi
        rcases post with ⟨_,_,_,eq,_⟩ | ⟨_,_,_,eq,_⟩ | ⟨_,_,⟨_,pres⟩ | ⟨_,eq⟩ | ⟨nr,_⟩⟩
        · contradiction
        · contradiction
        · obtain ⟨_,_,_,_,_,h⟩ := node
          cases st
          exact k ne _ (hret.trans ⟨pres,hr,h.caller,hx'⟩)
        · contradiction
        · contradiction
  intro entry fs s reach
  cases inv reach with
  | frame hret ent ro hx cl targets node k =>
    obtain ⟨hs,hr,hx',i,hi,post⟩ := node_progress wf ent layout cl node
    obtain ⟨_,_,_,hg,_,h⟩ := node
    refine ⟨hs,h.frameSafe_from hret.1 (inspect_closed cl hg).1,ro.trans (s := entry) (hret.2.1.trans hr),hx'.trans (hret.2.2.2.trans hx),i,hi,?_⟩
    rcases post with ⟨_,t,_,rfl,st,_⟩ | ⟨_,t,_,rfl,st,_⟩ | ⟨_,div,⟨rfl,pres⟩ | ⟨k,rfl⟩ | ⟨ne,t,st,_,hbr⟩⟩
    · exact ⟨trivial,by simp,.inl ⟨t,st,by simp⟩⟩
    · exact ⟨trivial,by simp,.inl ⟨t,st,by simp⟩⟩
    · exact ⟨div,fun _ => by
        have ret := hret.trans ⟨pres,hr,h.caller,hx'⟩
        exact ⟨⟨ret.1.1,ret.1.2.1,fun r h => ret.1.2.2.1 r (saved_abiX _ h),ret.1.2.2.2⟩,ret.2⟩,.inl ⟨_,rfl,by simp⟩⟩
    · exact ⟨trivial,by simp,.inr ⟨k,rfl⟩⟩
    · exact ⟨div,fun eq => False.elim (ne eq),.inl ⟨t,st,hbr⟩⟩

/-- Uniform in the physical addresses of shared bytes. The proof parameter
    has no effect on instruction semantics or access permissions. -/
theorem arm64_certify_concurrent {cert} (ok : arm64_certify p cert im.code = true)
    (wf : MemWF im) (layout : Layout im) (he : Entry p im e)
    {shared} (sep : PrivateStack im shared) : Arm64ConcurrentSafe im e shared := by
  have safe := certify_shared (im := {im with shared}) ok wf layout (he.withShared shared) sep
  intro a fs s reach
  apply safe a fs s
  generalize a::fs = frames at *
  induction reach with
  | start => exact .start
  | next _ hf nr nc st ih => exact .next ih hf nr nc st
  | call _ hf st ih => exact .call ih hf st
  | pop _ ne hf st ih => exact .pop ih ne hf st
  | refresh _ data ih => exact .refresh ih data

theorem arm64_certify_sound {cert} (ok : arm64_certify p cert im.code = true)
    (wf : MemWF im) (layout : Layout im) (he : Entry p im e) : Safe im e :=
  arm64_certify_concurrent ok wf layout he (shared := fun _ => false) (fun _ _ _ => rfl)

/-- One instruction following arbitrary environment writes. -/
def ConcurrentStep (im : Image) (shared : Nat → Bool) (s : State) (data : Nat → UInt8) : Outcome :=
  let t := s.refresh shared data
  match fetch im t with
  | some i => exec im t i
  | none => .fault

theorem Arm64ConcurrentSafe.no_fault {root fs shared} (safe : Arm64ConcurrentSafe im root shared)
    (reach : ConcurrentReachable im root shared (e::fs) s) (data) :
    ConcurrentStep im shared s data ≠ .fault := by
  obtain ⟨_,_,_,_,i,hi,_,_,⟨t,st,_⟩ | ⟨k,rfl⟩⟩ := safe _ _ _ (.refresh reach data)
  · simp only [ConcurrentStep,hi,exec_step st,ne_eq,reduceCtorEq,not_false_eq_true]
  · simp [ConcurrentStep,hi,exec]

/-- A slice lent from a read-only region keeps its bytes. The image is the
    host's own account of memory, so it may lend any region that way unless a
    writable parameter or global names it too. -/
theorem Safe.immutable_slice (he : Entry p im e) (safe : Safe im e)
    {l} (hl : l ∈ p.slices) (lent : ∀ r ∈ im.regions, r.base = l.base.read e → r.writable = false)
    {entry fs} (reach : Reachable im e (entry::fs) s) {i : Nat} (hi : i < (l.count.read e).toNat * l.stride) :
    s.bytes ((l.base.read e).toNat+i) = e.bytes ((l.base.read e).toNat+i) := by
  obtain ⟨_,_,_,r,hr,base,len,_⟩ := he.slices l hl
  exact (safe entry fs s reach).2.2.1 r hr (lent r hr base) _ (by rw [base]; omega)
    (by rw [base,len]; omega) rfl


open Core
namespace Ct

/-- The public part of the calling convention. Stack metadata and preexisting
    frame bytes are public. Secret memory may differ arbitrarily outside it. -/
structure PublicInputs (p : Arm64Policy) (im : Image) (s t : State) : Prop where
  sp : s.sp = t.sp
  gpr : (CtEnv.mk (initial p).x).LowEquiv (V := fun _ => X) s.read t.read
  vec : (CtEnv.mk (initial p).v).LowEquiv (V := fun _ => Q) s.v t.v
  flags : s.nzcv = t.nzcv
  init : s.initialized = t.initialized
  bytes : ∀ j, (initial p).heap = .pub ∨ im.stackLo ≤ j ∧ j < s.sp.toNat → s.bytes j = t.bytes j

def observe (im : Image) (s : State) : CtEvent :=
  match fetch im s with
  | none => {pc := s.pc}
  | some i => event im s i

/-- Stop at the first RET or BRK, exactly as for a top-level Safe trace. -/
def next (im : Image) (s : State) : Option State := do
  let i ← fetch im s
  if let .ret := i then none else step im s i

def run (im : Image) : Nat → State → Option State
  | 0, s => some s
  | n+1, s => (run im n s).bind (next im)

variable {t u v f : State} {g : List Ct.Node} {safe : Graph} {pc : Nat} {l : Flow} {i : Arm64Insn}

def At (im : Image) (e : State) (g : List Ct.Node) (s t : State) : Prop :=
  ∃ pc a, (pc,a) ∈ g ∧ s.pc = im.base + 4*pc ∧ t.pc = s.pc ∧ Low im e a s t

structure Pair (im : Image) (e f : State) (safe : Graph) (g : List Ct.Node) (s t : State) : Prop where
  left : AtNode im e safe s
  right : Reachable im f [f] t
  node : At im e g s t

theorem fetch_at (layout : Layout im) (hp : s.pc = im.base + 4*pc) (hi : im.code[pc]? = some i) :
    fetch im s = some i := by
  have := layout.1
  simp [fetch,guard,show im.base ≤ s.pc by omega,show s.pc % 4 = 0 by omega,
    show (s.pc-im.base)/4 = pc by omega,hi]

private theorem jump (h : Low im e l s t) (hp : s.pc = im.base + 4*pc) (eq : t.pc = s.pc)
    {d : Int} {take : Bool} (hs : branch s take d = some u) (ht : branch t take d = some v)
    (lo : 0 ≤ (pc : Int) + d) (yes : (((pc : Int)+d).toNat,l) ∈ g)
    (no : take = false → (pc+1,l) ∈ g) : At im e g u v := by
  simp [branch,guard,Option.bind_eq_some_iff,eq] at hs ht
  obtain ⟨_,rfl⟩ := hs
  obtain ⟨_,rfl⟩ := ht
  cases take
  · exact ⟨_,_,no rfl,by simp; omega,rfl,h.atPc ..⟩
  · exact ⟨_,_,yes,by simp; omega,rfl,h.atPc ..⟩

private theorem follow (wf : MemWF im) (layout : Layout im) (he : Entry p im e)
    (ha : Holds im e ν a s) (out : storage p a l i = true)
    (h : Low im e l s t) (hp : s.pc = im.base + 4*pc) (eq : t.pc = s.pc)
    (valid : i.valid = true) (obs : observed l i = .pub) {ns}
    (edges : successors p im.code pc l i = some ns) (cover : ∀ n ∈ ns, n ∈ g)
    (nr : i ≠ .ret) (hs : step im s i = some u) (ht : step im t i = some v)
    (hbr : ∀ n, i = .br n → (u.pc - im.base) / 4 ∈ exits im.code pc i) :
    At im e g u v := by
  unfold successors at edges
  dsimp only at edges
  split at edges
  · contradiction
  · exact absurd hs ((brk_terminal ..).2 _)
  · simp [guard,Option.bind_eq_some_iff,-Prod.exists] at edges
    obtain ⟨_,⟨lo,rfl⟩,_,rfl⟩ := edges
    simp only [step,guard,valid,ite_true] at hs ht
    exact jump h hp eq hs ht lo (cover _ (by simp)) (by simp)
  case h_9 n =>
    simp [Option.bind_eq_some_iff] at edges
    obtain ⟨N, htab, rfl⟩ := edges
    have hdst := hbr n rfl
    simp only [exits, htab] at hdst
    simp [step, guard, valid, Option.bind_eq_some_iff] at hs ht
    obtain ⟨⟨hlo, hmod, _⟩, rfl⟩ := hs
    obtain ⟨_, rfl⟩ := ht
    have hread : s.read n = t.read n := h.x n obs
    have halign := layout.1
    refine ⟨((s.read n).toNat - im.base) / 4, l, cover _ (List.mem_map.mpr ⟨_, hdst, rfl⟩), ?_, ?_, h.atPc ..⟩
    · dsimp only; omega
    · simp [hread]
  all_goals
    try
      simp [guard,Option.bind_eq_some_iff,-Prod.exists] at edges
      obtain ⟨_,⟨lo,rfl⟩,rfl⟩ := edges
      simp only [step,guard,valid,ite_true,Option.bind_eq_bind,Option.bind_some,pure] at hs ht
      first | rw [h.flags obs] at hs | rw [h.x _ obs] at hs
      exact jump h hp eq hs ht lo (cover _ (by simp)) (fun _ => cover _ (by simp))
  simp [Option.bind_eq_some_iff] at edges
  obtain ⟨b,ok,rfl⟩ := edges
  obtain ⟨up,vp,low⟩ := h.advance wf he ha out eq.symm valid obs ok hs ht
  exact ⟨pc+1,b,cover _ (by simp),by omega,by omega,low⟩

private theorem lockstep (ok : Ct.closed p im.code g = true) (wf : MemWF im) (layout : Layout im)
    (he : Entry p im e) (cl : Arm64.closed p im.code safe = true)
    (outputs : checkStores p im.code safe g = true) (sf : Safe im f)
    (s t : State) (pair : Pair im e f safe g s t) :
    observe im s = observe im t ∧ (next im s = none ∧ next im t = none ∨
      ∃ u v, next im s = some u ∧ next im t = some v ∧ Pair im e f safe g u v) := by
  obtain ⟨pc,l,hn,hp,eq,h⟩ := pair.node
  obtain ⟨i,ns,word,valid,obs,edges,cover⟩ := Ct.inspect_closed ok hn
  have fs := fetch_at layout hp word
  have ft := fetch_at layout (eq.trans hp) word
  refine ⟨by simp only [observe,fs,ft,h.event eq.symm obs],?_⟩
  by_cases nr : i = .ret
  · subst i; left; simp [next,fs,ft]
  by_cases trap : ∃ k, i = .brk k
  · obtain ⟨k,rfl⟩ := trap
    left; simp [next,fs,ft,step]
  have nc : ∀ name, i ≠ .bl name := by
    rintro name rfl
    simp [successors,update] at edges
  obtain ⟨_,_,_,_,fi,post⟩ := node_progress wf he layout cl pair.left
  obtain ⟨_,_,_,_,_,fj,_,_,stepT⟩ := sf _ _ _ pair.right
  rw [fs] at fi; cases fi
  rw [ft] at fj; cases fj
  rcases post with ⟨name,_,_,eq,_⟩ | ⟨k',t',q,rfl,ht',hq,child,_,_,hrange⟩ | ⟨_,_,⟨ret,_⟩ | bad | ⟨_,u,hs,hu,hbr⟩⟩
  · exact (nc name eq).elim
  · simp [successors, guard, Option.bind_eq_some_iff] at edges
    obtain ⟨dst, l', ⟨hlo, hdstEq, rfl⟩, hnt, rfl⟩ := edges
    have hmem := cover (dst, l) (by simp)
    have hdst : dst = q.start := by
      simp [step, valid, guard, branch, Option.bind_eq_some_iff] at ht'
      obtain ⟨_, rfl⟩ := ht'
      have hpc : (↑s.pc + 4 * k'.toInt).toNat = im.base + 4 * q.start := child.pc
      omega
    subst hdst
    rcases hrange with ⟨hstop, hout⟩ | hself
    · have hchk := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ hmem
      cases hinsp : Ct.inspect p im.code (q.start, l) with
      | none => simp [hinsp] at hchk
      | some _ =>
        simp [Ct.inspect, guard, Option.bind_eq_some_iff] at hinsp
        obtain ⟨_, _, ⟨h1, h2, _⟩, _⟩ := hinsp
        rcases h2 with h2 | h2
        · exact False.elim (hstop h2)
        · omega
    · exact False.elim (hnt (by intro hemp; rw [hemp] at hq; cases hq) hself)
  · exact (nr ret).elim
  · exact (trap bad).elim
  obtain ⟨k,r,ν,hr,hk,ha⟩ := pair.left
  have : k = pc := by omega
  subst k
  have out := List.all_eq_true.mp outputs _ hn
  simp only [word,List.all_eq_true] at out
  have live : infeasible r.1.edges ≠ true := fun bad => infeasible_sound ha.edges bad
  have check := (Bool.or_eq_true_iff.mp (out r hr)).resolve_left live
  obtain ⟨_,ha⟩ := prep_sound (p := p) ha pc i
  obtain ⟨v,ht,_⟩ := stepT.resolve_right trap
  right
  refine ⟨u,v,?_,?_,hu,.next pair.right ft nr nc ht,
    follow wf layout he ha check h hp eq valid obs edges cover nr hs ht ?_⟩
  · simp only [next,fs,Option.bind_eq_bind,Option.bind_some]
    exact hs
  · simp only [next,ft,Option.bind_eq_bind,Option.bind_some]
    exact ht
  · intro n hn'
    have := hbr n hn'
    rwa [show (s.pc - im.base) / 4 = pc by omega] at this

/-- Equality of every frame byte, including deallocated stack below SP.
    No equality is required of returned secret register or heap outputs. -/
def CleanReturn (im : Image) (g : List Ct.Node) (e u v : State) : Prop :=
  fetch im v = some .ret ∧ u.read .x30 = v.read .x30 ∧
    (∀ j, im.stackLo ≤ j → j < e.sp.toNat → u.bytes j = v.bytes j) ∧
    ∃ pc, u.pc = im.base + 4*pc ∧ (∃ l, (pc,l) ∈ g) ∧
      ∀ l, (pc,l) ∈ g → l.dirty = []

theorem paired_return (ok : Ct.closed p im.code g = true) (layout : Layout im)
    (pair : Pair im e f safe g s t) (ret : fetch im s = some .ret) : CleanReturn im g e s t := by
  obtain ⟨pc,l,hn,hp,eq,h⟩ := pair.node
  obtain ⟨i,_,word,_,obs,edges,_⟩ := Ct.inspect_closed ok hn
  have hi := fetch_at layout hp word
  rw [ret] at hi; cases hi
  simp [successors,guard,Option.bind_eq_some_iff] at edges
  refine ⟨fetch_at layout (eq.trans hp) word,h.x _ obs,h.clean edges.1,pc,hp,⟨l,hn⟩,?_⟩
  intro other member
  obtain ⟨_,_,hi,_,_,hs,_⟩ := Ct.inspect_closed ok member
  rw [word] at hi; cases hi
  simp [successors,guard,Option.bind_eq_some_iff] at hs
  exact List.isEmpty_iff.mp hs.1

def Noninterference (p : Arm64Policy) (im : Image) (e f : State) : Prop :=
  (∀ n, ctTrace (observe im) (next im) n e = ctTrace (observe im) (next im) n f) ∧
  ∀ n, (run im n e = none ∧ run im n f = none) ∨
    ∃ u v, run im n e = some u ∧ run im n f = some v ∧ u.pc = v.pc ∧
      (fetch im u = some .ret → CleanReturn im (Ct.inferGraph p im.code) e u v)

end Ct

/-- For all policy-conforming inputs, including nonterminating executions.
    The ordinary certificate supplies fault freedom. The independent CT
    invariant covers all successors and every return, without a fuel bound. -/
theorem arm64_const_time_sound {cert : Arm64Cert} {f : State}
    (certified : arm64_certify p cert im.code = true)
    (checked : checkArm64ConstTime p im.code (inferGraph p cert im.code) = true)
    (wf : MemWF im) (layout : Layout im) (he : Entry p im e) (hf : Entry p im f)
    (agree : Ct.PublicInputs p im e f) : Ct.Noninterference p im e f := by
  let g := Ct.inferGraph p im.code
  let safe := inferGraph p cert im.code
  have cl : closed p im.code safe = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp certified).1).2
  have ok : Ct.closed p im.code g = true := (Bool.and_eq_true_iff.mp checked).1
  have outputs : Ct.checkStores p im.code safe g = true := (Bool.and_eq_true_iff.mp checked).2
  have start : Ct.Pair im e f safe g e f := by
    have init : (p.start,Ct.initial p) ∈ g := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
    have node : AtNode im e safe e := at_node (Bool.and_eq_true_iff.mp cl).1 he.pc (initial (ν := fun _ => 0) he)
    exact ⟨node,.start,_,_,init,he.pc,hf.pc.trans he.pc.symm,agree.sp,rfl,agree.gpr,
      agree.vec,fun _ => agree.flags,agree.init,fun j hj _ => agree.bytes j hj⟩
  have lock := Ct.lockstep ok wf layout he cl outputs
    (arm64_certify_sound certified wf layout hf)
  refine ⟨ct_trace_eq_of_low_equiv lock start,?_⟩
  have runs (n : Nat) : (Ct.run im n e = none ∧ Ct.run im n f = none) ∨
      ∃ u v, Ct.run im n e = some u ∧ Ct.run im n f = some v ∧ Ct.Pair im e f safe g u v := by
    induction n with
    | zero => exact .inr ⟨e,f,rfl,rfl,start⟩
    | succ n ih =>
      rcases ih with ⟨l,r⟩ | ⟨u,v,l,r,pair⟩
      · left; simp [Ct.run,l,r]
      · simpa only [Ct.run,l,r,Option.bind_some] using (lock u v pair).2
  intro n
  rcases runs n with none | ⟨u,v,l,r,pair⟩
  · exact .inl none
  obtain ⟨_,_,_,_,eq,_⟩ := pair.node
  exact .inr ⟨u,v,l,r,eq.symm,Ct.paired_return ok layout pair⟩

end MallowCert.Arm64
