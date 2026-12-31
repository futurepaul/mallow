import MallowCert.Arm64.CtState

namespace MallowCert.Arm64.Ct
open Core

variable {im : Image} {p : Arm64Policy} {e s t : State} {a b : Flow}

def Flow.addr (a : Flow) (n : R) (off : Offset) : FlowLevel :=
  match off with
  | .index m _ => flowJoin (a.x n) (a.x m)
  | _ => a.x n

theorem Low.addr (h : Low im e a s t) {n : R} {off : Offset}
    (ha : a.addr n off = .pub) (size : Nat) (write : Bool) :
    address im s n off size write = address im t n off size write := by
  cases off <;> simp only [Flow.addr,flowJoin_pub] at ha
  · simp only [address,Image.access,h.x n ha,h.sp,h.init]; rfl
  · simp only [address,Image.access,h.x n ha,h.sp,h.init]; rfl
  · simp only [address,Image.access,h.x n ha.1,h.x _ ha.2,h.sp,h.init]; rfl

private theorem scaled {pos size write n k}
    (h : address im s n (.scaled k) size write = some pos) :
    pos = (s.read n).toNat + k.toNat * size := by
  simp [address,guard,Option.bind_eq_some_iff] at h
  exact h.2.2.symm

def Flow.resize (a : Flow) (sub : Bool) (size : Nat) :=
  {a with depth := if sub then a.depth + size else a.depth - size}

def fits (p : Arm64Policy) (a : Flow) (sub : Bool) (size : Nat) : Prop :=
  if sub then a.depth + size ≤ p.stackBytes else size ≤ a.depth

instance (p a sub size) : Decidable (fits p a sub size) := by unfold fits; infer_instance

theorem Low.resize (h : Low im e a s t) (he : Entry p im e) {sub : Bool} {size : X}
    (ok : fits p a sub size.toNat) :
    Low im e (a.resize sub size.toNat)
      {s with sp := if sub then s.sp - size else s.sp + size}
      {t with sp := if sub then t.sp - size else t.sp + size} := by
  refine {h with sp := by simp [h.sp], depth := ?_, x := ?_, orig := ?_}
  · have := h.depth
    have := he.space
    have := e.sp.isLt
    cases sub <;> simp [fits,Flow.resize,BitVec.toNat_sub,BitVec.toNat_add] at ok ⊢ <;> omega
  · intro r hr
    have eq := h.x r hr
    by_cases nr : r = .sp <;> simp [State.read,nr,h.sp] at eq ⊢ <;> assumption
  · intro r nr hr
    simpa [State.read,nr] using h.orig r nr hr

/-- Byte distances covering [SP+off, SP+off+size). -/
def span (a : Flow) (off size : Nat) : List Nat := List.range' (a.depth - (off + size) + 1) size

private theorem in_span {j off size} (h : Low im e a s t) (fit : off + size ≤ a.depth) :
    e.sp.toNat - j ∈ span a off size ↔ s.sp.toNat + off ≤ j ∧ j < s.sp.toNat + off + size := by
  have := h.depth
  simp [span,List.mem_range']
  constructor
  · rintro ⟨i,_,_⟩; omega
  · intro hj; exact ⟨s.sp.toNat + off + size - 1 - j, by omega, by omega⟩

def Flow.spill (a : Flow) (off size : Nat) (l : FlowLevel) (wipe : Bool) : Flow :=
  let bytes := span a off size
  let rest := a.dirty.filter (fun j => !bytes.contains j)
  {a with dirty := if l == .priv then bytes ++ rest else if wipe then rest else a.dirty}

theorem Low.spill (h : Low im e a s t) {off size : Nat} (fit : off + size ≤ a.depth)
    {u v : Q} {l : FlowLevel} (eq : l = .pub → u = v) (wipe : Bool) :
    Low im e (a.spill off size l wipe)
      (s.store (s.sp.toNat + off) size u) (t.store (s.sp.toNat + off) size v) := by
  refine {h with init := by simp [State.store,h.init], mem := ?_}
  intro j hpub clean
  simp only [State.store]
  split
  · rename_i inside
    have hit := (in_span h fit).mpr inside
    cases l
    · rw [eq rfl]
    · simp [Flow.spill,hit] at clean
  · rename_i outside
    have miss := mt (in_span h fit).mp outside
    apply h.mem j hpub
    cases l <;> cases wipe <;> simpa [Flow.spill,miss] using clean

/-- Public stores through aliases do not discharge erasure obligations.
    For secret non-SP stores require a fixed-size external grant, including
    proof that the base still denotes the entry pointer. -/
def store (p : Arm64Policy) (a : Flow) (n : R) (off : Offset) (size : Nat)
    (l : FlowLevel) (wipe : Bool) : Option Flow := do
  match off with
  | .scaled k =>
    let disp := k.toNat * size
    if n = .sp then
      guard (disp + size ≤ a.depth)
      return a.spill disp size l wipe
    if l = .pub then return a
    guard (n ∉ a.changed ∧ ∃ ptr ∈ p.ptrs, ptr.base = .reg n ∧ disp + size ≤ ptr.size)
    return {a with heap := .priv}
  | _ => guard (l = .pub); return a

private theorem Low.publicStore (h : Low im e a s t) (pos size : Nat) (x : Q) :
    Low im e a (s.store pos size x) (t.store pos size x) := by
  refine {h with init := by simp [State.store,h.init], mem := ?_}
  intro j pub cl
  simp only [State.store,h.mem j pub cl]

theorem Low.store (h : Low im e a s t) (wf : MemWF im) (he : Entry p im e)
    {n off size l wipe pos u v} (ok : store p a n off size l wipe = some b)
    (addr : address im s n off size true = some pos) (eq : l = .pub → u = v) :
    Low im e b (s.store pos size u) (t.store pos size v) := by
  unfold Ct.store at ok
  cases off <;> dsimp only at ok
  case scaled k =>
    rw [scaled addr]
    split at ok
    · subst n
      simp [guard,Option.bind_eq_some_iff] at ok
      obtain ⟨fit,rfl⟩ := ok
      simpa [State.read] using h.spill fit eq wipe
    rename_i ns
    split at ok
    · rename_i pub
      cases ok
      rw [eq pub]
      exact h.publicStore ..
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨same,ptr,hp,base,fit⟩,rfl⟩ := ok
    obtain ⟨_,r,hr,rb,len,_⟩ := he.ptrs ptr hp
    rw [base] at rb
    have sep := (wf.2.2.2 r hr).2
    have := he.stack.2.1
    rw [h.orig n ns same, ← show r.base = e.read n from rb]
    refine {h with init := by simp [State.store,h.init], mem := ?_}
    intro j pub cl
    have hj : im.stackLo ≤ j ∧ j < e.sp.toNat := pub.resolve_left (by simp)
    have outside : ¬(r.base.toNat + k.toNat * size ≤ j ∧ j < r.base.toNat + k.toNat * size + size) := by omega
    simp [State.store,outside,h.mem j (.inr hj) cl]
  all_goals
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨rfl,rfl⟩ := ok
    rw [eq rfl]
    exact h.publicStore ..

private theorem load_eq {f g : Nat → UInt8} {pos size : Nat} (eq : ∀ i < size, f (pos+i) = g (pos+i)) :
    loadBytes f pos size = loadBytes g pos size := by
  suffices ∀ is : List Nat, (∀ i ∈ is, i < size) → ∀ z : Q,
      is.foldl (fun acc i => acc ||| (BitVec.ofNat 128 (f (pos+i)).toNat <<< (8*i))) z =
      is.foldl (fun acc i => acc ||| (BitVec.ofNat 128 (g (pos+i)).toNat <<< (8*i))) z from
    this _ (fun _ => List.mem_range.mp) 0
  intro is
  induction is with
  | nil => intros; rfl
  | cons i is ih =>
    intro hi z
    simp only [List.foldl_cons,eq i (hi i (by simp))]
    apply ih; exact fun j hj => hi j (by simp [hj])

def Flow.slot (a : Flow) (off size : Nat) : FlowLevel :=
  level ((span a off size).any (a.dirty.contains ·))

def Flow.load (a : Flow) (n : R) (off : Offset) (size : Nat) : FlowLevel :=
  match off with
  | .scaled k =>
    if n = .sp ∧ k.toNat * size + size ≤ a.depth then a.slot (k.toNat * size) size
    else flowJoin a.heap (level (!a.dirty.isEmpty))
  | _ => flowJoin a.heap (level (!a.dirty.isEmpty))

theorem Low.slot (h : Low im e a s t) (stack : stackOK im s) {off size : Nat}
    (fit : off + size ≤ a.depth) (hl : a.slot off size = .pub) :
    s.load (s.sp.toNat + off) size = t.load (s.sp.toNat + off) size := by
  have := stack.1
  have := h.depth
  apply load_eq
  intro i hi
  apply h.mem _ (.inr ⟨by omega,by omega⟩)
  have hit := (in_span h fit (j := s.sp.toNat + off + i)).mpr ⟨by omega,by omega⟩
  simp [Flow.slot,level] at hl
  exact hl _ hit

theorem Low.load (h : Low im e a s t) (stack : stackOK im s) {n off size pos}
    (addr : address im s n off size false = some pos) (hl : a.load n off size = .pub) :
    s.load pos size = t.load pos size := by
  have all (hh : flowJoin a.heap (level (!a.dirty.isEmpty)) = .pub) : s.bytes = t.bytes := by
    simp [level] at hh
    exact funext fun j => h.mem j (.inl hh.1) (by simp [hh.2])
  cases off <;> simp only [Flow.load] at hl
  case scaled k =>
    split at hl
    · rename_i fit
      obtain ⟨rfl,fit⟩ := fit
      rw [scaled addr]
      simpa [State.read] using h.slot stack fit hl
    · simp [State.load,all hl]
  all_goals simp [State.load,all hl]

end MallowCert.Arm64.Ct
