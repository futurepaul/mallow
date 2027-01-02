import MallowCert.Arm64.Bounded

namespace MallowCert.Arm64.Cold
open Core.ColdFrame

variable {im : Image} {p : Arm64Policy} {cert : Arm64Cert} {e s t u : Arm64.State} {n : Nat}

private abbrev graph (p : Arm64Policy) (cert : Arm64Cert) (im : Image) :=
  inferGraph p cert im.code

private theorem start_node (he : Entry p im e) (ok : checkProc p cert im.code = true) :
    AtNode im e (graph p cert im) e := by
  have cl := (Bool.and_eq_true_iff.mp ok).2
  simp only [closed,Bool.and_eq_true] at cl
  exact at_node cl.1 he.pc (initial (ν := fun _ => 0) he)

/-- Recover the actual callee contract, including the stronger cold register
    set, by following all nested calls and tail transfers to the final RET. -/
private theorem returned {root} (wf : MemWF im) (layout : Layout im)
    (run : RunToRet im root n s u) (he : Entry p im e) (ok : checkProc p cert im.code = true)
    (targets : ∀ q ∈ p.targets, checkProc (p.forProc q) cert im.code = true)
    (node : AtNode im e (graph p cert im) s) : Returned im e u im.shared p.cold := by
  induction run generalizing p e with
  | ret fi _ _ _ =>
    obtain ⟨_,ro,x,_,hf,post⟩ := node_progress wf he layout (Bool.and_eq_true_iff.mp ok).2 node
    rw [fi] at hf; cases hf
    rcases post with ⟨_,_,_,eq,_⟩ | ⟨_,_,_,eq,_⟩ | ⟨_,_,⟨_,pres⟩ | ⟨_,eq⟩ | ⟨nr,_⟩⟩
    all_goals try contradiction
    obtain ⟨_,_,_,_,_,h⟩ := node
    exact ⟨pres,ro,h.caller,x⟩
  | next fi nr nc st _ _ ih =>
    obtain ⟨_,_,_,_,hf,post⟩ := node_progress wf he layout (Bool.and_eq_true_iff.mp ok).2 node
    rw [fi] at hf; cases hf
    rcases post with ⟨name,_,_,eq,_⟩ | ⟨_,_,q,_,ht,hq,child,tail,cold,_⟩ |
      ⟨_,_,⟨eq,_⟩ | ⟨_,rfl⟩ | ⟨_,_,ht,hn,_⟩⟩
    · exact False.elim (nc name eq)
    · rw [st] at ht; cases ht
      have reply := ih child (targets q hq) targets (start_node child (targets q hq))
      simp only [Arm64Policy.forProc,cold] at reply
      exact tail.trans reply
    · contradiction
    · exact absurd st ((brk_terminal ..).2 _)
    · rw [st] at ht; cases ht
      exact ih he ok targets hn
  | call fi st _ _ _ child cont =>
    obtain ⟨_,_,_,_,hf,post⟩ := node_progress wf he layout (Bool.and_eq_true_iff.mp ok).2 node
    rw [fi] at hf; cases hf
    rcases post with ⟨_,_,q,_,ht,hq,_,entry,k⟩ | ⟨_,_,_,eq,_⟩ | ⟨nc,_⟩
    · rw [st] at ht; cases ht
      exact cont he ok targets (k _ (child entry (targets q hq) targets (start_node entry (targets q hq))))
    · contradiction
    · exact False.elim (nc _ rfl)

private abbrev absAt (p : Arm64Policy) (cert : Arm64Cert) (im : Image) (pc : Nat) :=
  (states (graph p cert im) pc).map Prod.fst

/-- An ordinary branch in the body cannot be a tail transfer. Its
    destination is inside the procedure and cannot be the prologue. -/
private theorem branch_local {code : Array Arm64Insn} {p facts f start pc dst k}
    (ok : check (saved p code).length p.start p.stop (row (saved p code) p code facts f start) = true)
    (lb : p.start ≤ pc) (ub : pc < p.stop)
    (get : code[pc]? = some (.b k)) (edge : dst ∈ exits code pc (.b k)) :
    p.start < dst ∧ dst < p.stop := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at ok
  have good := ok.2 pc (List.mem_range'_1.mpr (by omega))
  simp only [row,get,action] at good
  obtain ⟨⟨l,r⟩,eq⟩ := good.2 dst edge
  refine ⟨Nat.lt_of_le_of_ne l ?_,r⟩
  intro same
  simp only [exits,List.mem_singleton] at edge
  have hit := edge.symm.trans same.symm
  simp [hit,allowed] at good

private theorem path_bounds {M : Type} {row lo hi pc entry t n} {next : Nat → M → Nat → M → Prop}
    (checked : check n lo hi row = true) (path : Path row next lo entry pc t) :
    lo ≤ pc ∧ pc < hi := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checked
  induction path with
  | start => exact ⟨Nat.le_refl _,checked.1.1⟩
  | more _ edge _ ih => exact ((checked.2 _ (List.mem_range'_1.mpr (by omega))).2 _ edge).1

private theorem path_to_ret {start f limit}
    (nested : ∀ {q : Arm64Policy} {e u k}, k < limit → Entry q im e →
      checkProc q cert im.code = true → q.cold = true →
      (∀ a ∈ q.targets, checkProc (q.forProc a) cert im.code = true) →
      RunToRet im e k e u →
      ∀ v : Arm64VReg, 0 < v.code.toNat → (u.v v).truncate 64 = (e.v v).truncate 64)
    (bound : n ≤ limit) (wf : MemWF im) (layout : Layout im)
    (he : Entry p im e) (ok : checkProc p cert im.code = true)
    (targets : ∀ q ∈ p.targets, checkProc (p.forProc q) cert im.code = true)
    (checked : check (saved p im.code).length p.start p.stop (row (saved p im.code) p im.code (absAt p cert im) f start) = true)
    (run : RunToRet im e n s u) (node : AtNode im e (graph p cert im) s)
    (path : Path (row (saved p im.code) p im.code (absAt p cert im) f start) (Next p im e (absAt p cert im))
      p.start e ((s.pc-im.base)/4) s) :
    ∃ exit, Path (row (saved p im.code) p im.code (absAt p cert im) f start) (Next p im e (absAt p cert im))
      p.start e exit u ∧ im.code[exit]? = some .ret := by
  induction run with
  | ret fi _ _ _ =>
    refine ⟨_,path,?_⟩
    simp [fetch,guard,Option.bind_eq_some_iff] at fi
    exact fi.2
  | @next _ i s t _ _ _ fi nr nc st _ smaller ih =>
    have cl := (Bool.and_eq_true_iff.mp ok).2
    obtain ⟨_,_,_,_,hf,post⟩ := node_progress wf he layout cl node
    rw [fi] at hf; cases hf
    obtain ⟨pc,b,ν,m,hp,h⟩ := node
    have pos : (s.pc-im.base)/4 = pc := by omega
    rw [pos] at path
    simp [fetch,guard,Option.bind_eq_some_iff,pos] at fi
    have get := fi.2
    rcases post with ⟨name,_,_,eq,_⟩ | ⟨k,_,q,rfl,ht,hq,child,_,_,outside⟩ |
      ⟨_,_,⟨eq,_⟩ | ⟨_,rfl⟩ | ⟨_,_,ht,hn,hbr⟩⟩
    · exact False.elim (nc name eq)
    · rw [st] at ht; cases ht
      have edge := step_edge hp nr nc st (by intros; contradiction)
      have bounds := path_bounds checked path
      have loc := branch_local checked bounds.1 bounds.2 get edge
      have htpc : t.pc = im.base + 4*q.start := child.pc
      omega
    · contradiction
    · exact absurd st ((brk_terminal ..).2 _)
    · rw [st] at ht; cases ht
      rw [pos] at hbr
      have edge := step_edge hp nr nc st hbr
      exact ih (by omega) he hn (.more path (by simpa [row,get] using edge)
        (.localStep get (List.mem_map.mpr ⟨b,m,rfl⟩) h st))
  | @call _ name s t v _ _ _ _ fi st sub _ smaller _ cont =>
    obtain ⟨_,_,_,_,hf,post⟩ := node_progress wf he layout (Bool.and_eq_true_iff.mp ok).2 node
    rw [fi] at hf; cases hf
    rcases post with ⟨_,_,q,eq,ht,hq,cold,entry,k⟩ | ⟨_,_,_,eq,_⟩ | ⟨nc,_⟩
    · rw [st] at ht; cases ht
      have reply := returned wf layout sub entry (targets q hq) targets (start_node entry (targets q hq))
      cases eq
      have fp := fun hc => nested (by omega) entry (targets q hq) (cold.trans hc) targets sub
      apply cont (by omega) he (k _ reply)
      obtain ⟨pc,b,ν,m,hp,h⟩ := node
      have pos : (s.pc-im.base)/4 = pc := by omega
      rw [pos] at path
      simp [fetch,guard,Option.bind_eq_some_iff,pos] at fi
      have get := fi.2
      have lr := reply.1.2.1
      have keep := reply.2.2.1
      have lt := (Array.getElem?_eq_some_iff.mp get).choose
      have high := layout.2
      simp [Arm64.step,guard,Option.bind_eq_some_iff] at st
      obtain ⟨_,_,_,rfl⟩ := st
      have dst : ((resume v).pc-im.base)/4 = pc+1 := by
        simp [resume,Arm64.State.read,lr,Arm64.State.put,BitVec.toNat_ofNat]
        omega
      rw [dst]
      refine .more path (by simp [row,get,exits]) (.call get (List.mem_map.mpr ⟨b,m,rfl⟩) h keep ?_)
      intro hc r hr
      have pos : 0 < r.code.toNat := by cases r <;> first | decide | contradiction
      exact fp hc r pos
    · contradiction
    · exact False.elim (nc _ rfl)

/-- No abstract frame trace is supplied. Replay the checked graph over
    the native run, treating each completed BL as a single frame edge. -/
theorem concrete_d (wf : MemWF im) (image : Layout im) (he : Entry p im e)
    (ok : checkProc p cert im.code = true) (cold : p.cold = true)
    (targets : ∀ q ∈ p.targets, checkProc (p.forProc q) cert im.code = true)
    (run : RunToRet im e n e u) :
    ∀ v : Arm64VReg, 0 < v.code.toNat → (u.v v).truncate 64 = (e.v v).truncate 64 := by
  induction n using Nat.strongRecOn generalizing p e u with
  | ind n ih =>
  have node := start_node he ok
  have reply := returned wf image run he ok targets node
  have checked := ok
  simp only [checkProc,cold,Bool.not_true,Bool.false_or,Bool.and_eq_true] at checked
  have good : valid p im.code (absAt p cert im) = true := checked.1.1.2.2
  have phases := good
  unfold valid validFrame at phases
  split at phases
  · contradiction
  · next start f shape =>
      have pos : (e.pc-im.base)/4 = p.start := by have := he.pc; omega
      obtain ⟨exit,path,ret⟩ := path_to_ret (limit := n) (fun lt he ok hc ts run => ih _ lt he ok hc ts run) (Nat.le_refl _) wf image he ok targets (Bool.and_eq_true_iff.mp phases).2
        run node (by rw [pos]; exact .start)
      have extra := restores_native wf he good shape path ret
      intro v hv
      have cover : v ∈ savedV ∨ v ∈ registers := by cases v <;> first | decide | contradiction
      rcases cover with standard | more
      · exact reply.1.2.2.2 v standard
      · exact extra v more

end MallowCert.Arm64.Cold
