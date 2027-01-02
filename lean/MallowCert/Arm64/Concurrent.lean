import MallowCert.Arm64.Check

namespace MallowCert.Arm64

/-- Resolve the root grants once, before any instruction. A caller can lend
    a buffer read-only even though the environment continues to write it.
    Two overlapping read-only aliases see the same physical bytes. -/
def Arm64Policy.shared (p : Arm64Policy) (e : State) (i : Nat) : Bool :=
  let inside := fun (base : X) (len : Nat) => base.toNat ≤ i && i < base.toNat + len
  (p.slices.any fun l => l.volatile && inside (l.base.read e) ((l.count.read e).toNat*l.stride)) ||
  (p.ptrs.any fun l => l.volatile && inside (l.base.read e) l.size)

variable {p : Arm64Policy} {im : Image} {e s : State}

/-- Changing the image's proof parameter does not change the entry ABI. -/
theorem Entry.withShared (he : Entry p im e) (shared) : Entry p {im with shared} e :=
  ⟨he.pc,he.linked,he.stack,he.space,he.bounds,he.distinct,he.slices,he.args,he.ptrs,he.globals⟩

theorem Entry.shared_region (he : Entry p im e) {i} (h : p.shared e i = true) :
    ∃ r ∈ im.regions, r.alive = true ∧ r.inFlight = false ∧
      r.base.toNat ≤ i ∧ i < r.base.toNat + r.len := by
  simp only [Arm64Policy.shared,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨l,hl,_,span⟩ | ⟨l,hl,_,span⟩
  · obtain ⟨_,_,_,r,hr,base,len,live,owned,_,_⟩ := he.slices l hl
    exact ⟨r,hr,live,owned,by rwa [base,len]⟩
  · obtain ⟨_,r,hr,base,len,live,owned,_⟩ := he.ptrs l hl
    exact ⟨r,hr,live,owned,by rwa [base,len]⟩

def PrivateStack (im : Image) (shared : Nat → Bool) : Prop :=
  ∀ i, im.stackLo ≤ i → i < im.stackHi → shared i = false

theorem Entry.private_stack (he : Entry p im e) (wf : MemWF im) : PrivateStack im (p.shared e) := by
  intro i lo hi
  cases h : p.shared e i with
  | false => rfl
  | true =>
    obtain ⟨r,hr,_,_,lb,ub⟩ := he.shared_region h
    have := (wf.2.2.2 r hr).2
    have := r.len_le_span
    omega

/-- One unrestricted physical byte map per interference event. The image
    (including every permission and extent), registers, flags, saved frames
    and initialization bitmap are outside the environment's control. -/
def State.refresh (s : State) (shared : Nat → Bool) (data : Nat → UInt8) : State :=
  {s with bytes := fun i => if shared i then data i else s.bytes i}

theorem State.refresh_shared {shared : Nat → Bool} {i} (h : shared i = true) (data) :
    (s.refresh shared data).bytes i = data i := by simp [refresh,h]

theorem State.refresh_fixed {shared : Nat → Bool} {i} (h : shared i = false) (data) :
    (s.refresh shared data).bytes i = s.bytes i := by simp [refresh,h]

/-- All facts about memory contents in the abstract interpreter refer to the
    private stack. In particular a value already loaded into a register is
    independent of the bytes that will be read by the next load. -/
theorem Holds.refresh {ν a} (h : Holds im e ν a s) (entry : stackOK im e)
    (sep : PrivateStack im im.shared) (data) : Holds im e ν a (s.refresh im.shared data) := by
  have top := entry.2.1
  have bot := h.stack.1
  have dep := h.depth
  have same (i) (lo : im.stackLo ≤ i) (hi : i < im.stackHi) :
      (s.refresh im.shared data).bytes i = s.bytes i := State.refresh_fixed (sep i lo hi) data
  refine {h with saved := ?_, ro := ?_, caller := ?_, mem := ?_}
  · change Saved e _ (s.sp.toNat+a.locals) a.pairs
    exact h.saved.bounded (top := im.stackHi) (by omega) fun i lo => same i (by omega)
  · intro r hr wr i lo hi fixed
    exact (State.refresh_fixed fixed data).trans (h.ro r hr wr i lo hi fixed)
  · intro i lo hi
    exact ⟨(same i (by omega) hi).trans (h.caller i lo hi).1,(h.caller i lo hi).2⟩
  · intro m hm
    obtain ⟨fit,val⟩ := h.mem m hm
    refine ⟨fit,?_⟩
    change Value.den im _ (word _ (s.sp.toNat+m.1)) _
    rw [word_same (f := s.bytes) (fun i hi => same _ (by omega) (by omega))]
    exact val

end MallowCert.Arm64
