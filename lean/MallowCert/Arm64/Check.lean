import MallowCert.Arm64.Cold
import MallowCert.Arm64.Fuel
import MallowCert.Arm64.CtCheck
import MallowCert.Arm64.Step

namespace MallowCert.Arm64

variable {p : Arm64Policy} {im : Image} {e s : State} {ν : Nat → X} {a : Abs}

/-- An untrusted inference hint. A cut marks a loop head, where inference
    keeps a single assertion. The closure pass never reads it. -/
structure Cut where
  pc : Nat
  index : R
  keep : List R

abbrev Arm64Cert := List Cut

def balanced (a : Abs) (cold : Bool) : Prop :=
  a.locals = 0 ∧ a.pairs = [] ∧ ∀ r ∈ Arm64Reg.x30 :: abiX cold, a.reg r = .ref r.entryId

instance (a : Abs) (cold : Bool) : Decidable (balanced a cold) := by unfold balanced; infer_instance

theorem restored {cold : Bool} (h : Holds im e ν a s) (ok : balanced a cold) : Preserved e s cold := by
  obtain ⟨locals,pairs,regs'⟩ := ok
  have dep := h.depth
  simp [locals,pairs] at dep
  refine ⟨BitVec.eq_of_toNat_eq dep,h.pristine (r := .x30) (by decide) (regs' _ (by simp)),?_,h.vec⟩
  intro r hr
  have sp : r ≠ .sp := by rintro rfl; cases cold <;> simp [abiX,savedX,coldX] at hr
  have zr : r ≠ .xzr := by rintro rfl; cases cold <;> simp [abiX,savedX,coldX] at hr
  simpa [State.read,sp,zr] using h.pristine sp (regs' r (by simp [hr]))

/-- The word a callee will read as this argument. A stack argument is a
    tracked slot at the bottom of the caller's frame. -/
def argVal (a : Abs) : Loc → Value
  | .reg r => if r.code.toNat < 8 then a.reg r else .top
  | .stack off => if off < callerLimit then (a.mem.lookup off).getD .top else .top

-- Exact forwarding preserves the caller's physical region and its element
-- count. The callee may ask for less than the caller holds, so a writable
-- argument can go to a read-only parameter and never the other way round.
-- Writable aliases are ruled out on the symbolic origins as well.
def Borrow (p : Arm64Policy) (a : Abs) (q : ProcGrant) : Prop :=
  a.depth + q.stackBytes ≤ p.stackBytes ∧
  (∀ arg ∈ q.args, arg.1+arg.2 ≤ a.locals ∧ hasInit a arg.1 arg.2 = true) ∧
  (∀ l ∈ q.slices, ∃ r ∈ p.slices, argVal a l.base = .ref r.base.id ∧ argVal a l.count = .ref r.count.id ∧
      r.stride = l.stride ∧ (l.write = true → r.write = true) ∧ (l.guarded = true → r.guarded = true)) ∧
  (∀ l ∈ q.ptrs, ∃ r ∈ p.ptrs, argVal a l.base = .ref r.base.id ∧ r.size = l.size ∧ (l.write = true → r.write = true)) ∧
  ∀ l ∈ handles q.slices q.ptrs, ∀ r ∈ handles q.slices q.ptrs,
    l.1 ≠ r.1 → (l.2 = true ∨ r.2 = true) →
    ∃ x ∈ handles p.slices p.ptrs, ∃ y ∈ handles p.slices p.ptrs,
      x.1 ≠ y.1 ∧ (x.2 = true ∨ y.2 = true) ∧ x.1.ok ∧ y.1.ok ∧
      argVal a l.1 = .ref x.1.id ∧ argVal a r.1 = .ref y.1.id

set_option synthInstance.maxSize 2048 in
instance (p a q) : Decidable (Borrow p a q) := by unfold Borrow; infer_instance

def callState (s : State) (addr : X) : State :=
  {s.put .x30 (BitVec.ofNat 64 (s.pc + 4)) with pc := addr.toNat}

theorem call_bytes (s : State) (addr : X) : (callState s addr).bytes = s.bytes ∧ (callState s addr).sp = s.sp := by
  simp [callState,State.put]

theorem borrow_sound (he : Entry p im e) (h : Holds im e ν a s)
    {q} {addr : X} (ok : Borrow p a q) (pc : addr.toNat = im.base + 4*q.start) :
    Entry (p.forProc q) im (callState s addr) := by
  have fwd {l x : Loc} (hx : x.ok) (val : argVal a l = .ref x.id) :
      l.ok ∧ l.read (callState s addr) = x.read e := by
    cases l with
    | reg r =>
      simp only [argVal] at val
      split at val <;> try contradiction
      rename_i hr
      have ns : r ≠ .sp := by rintro rfl; contradiction
      have nl : r ≠ .x30 := by rintro rfl; contradiction
      refine ⟨ns,?_⟩
      have old : (callState s addr).read r = s.read r := by simp [callState,State.put,State.read,ns,nl]
      rw [Loc.read,old]
      simpa [val,Value.den,env_loc e ν hx] using h.reg r ns
    | stack off =>
      simp only [argVal] at val
      split at val <;> try contradiction
      rename_i hr
      refine ⟨hr,?_⟩
      cases hv : a.mem.lookup off with
      | none => simp [hv] at val
      | some v =>
        simp [hv] at val
        subst v
        have slot := (h.mem _ (lookup_mem hv)).2
        rw [Loc.read,(call_bytes s addr).1,(call_bytes s addr).2]
        simpa [Value.den,env_loc e ν hx] using slot
  obtain ⟨space,args,ss,ps,distinct⟩ := ok
  have dep := h.depth
  unfold Abs.depth at space
  refine ⟨pc,he.linked,h.stack,?_,?_,?_,?_,?_,?_,he.globals⟩
  · change im.stackLo + q.stackBytes ≤ s.sp.toNat
    have := he.space
    omega
  · intro i _
    constructor
    · simp [Arm64Policy.forProc,Interval.full,Interval.contains,BitVec.le_def]; omega
    · change _ &&& ~~~(BitVec.allOnes 64) = 0
      simp
  · intro l hl r hr ne wr
    obtain ⟨x,hx,y,hy,neq,w,ns,nt,h₁,h₂⟩ := distinct l hl r hr ne wr
    rw [(fwd ns h₁).2,(fwd nt h₂).2]
    exact he.distinct x hx y hy neq w
  · intro l hl
    obtain ⟨r,hr,rb,rc,stride,wr,gd⟩ := ss l hl
    obtain ⟨nb,nc,hc',g,hg,base,len,live,free,perm,guardH⟩ := he.slices r hr
    refine ⟨(fwd nb rb).1,(fwd nc rc).1,?_⟩
    rw [(fwd nb rb).2,(fwd nc rc).2,← stride]
    exact ⟨hc',g,hg,base,len,live,free,perm ∘ wr,guardH ∘ gd⟩
  · intro arg ha
    obtain ⟨fit,init⟩ := args arg ha
    have := he.stack.2.1
    change s.sp.toNat + arg.1 + arg.2 ≤ im.stackHi ∧ ∀ i < arg.2, s.initialized (s.sp.toNat + arg.1 + i) = true
    exact ⟨by omega,hasInit_sound h init⟩
  · intro l hl
    obtain ⟨r,hr,rb,size,wr⟩ := ps l hl
    obtain ⟨nb,g,hg,base,len,live,free,perm⟩ := he.ptrs r hr
    refine ⟨(fwd nb rb).1,?_⟩
    rw [(fwd nb rb).2,← size]
    exact ⟨g,hg,base,len,live,free,perm ∘ wr⟩

theorem tailBorrow_sound (he : Entry p im e) (h : Holds im e ν a s)
    {q} {t : State} (ok : Borrow p a q) (ht : t = {s with pc := im.base + 4 * q.start}) :
    Entry (p.forProc q) im t := by
  subst ht
  have fwd {l x : Loc} (hx : x.ok) (val : argVal a l = .ref x.id) :
      l.ok ∧ l.read {s with pc := im.base + 4 * q.start} = x.read e := by
    cases l with
    | reg r =>
      simp only [argVal] at val
      split at val <;> try contradiction
      rename_i hr
      have ns : r ≠ .sp := by rintro rfl; contradiction
      refine ⟨ns, ?_⟩
      rw [Loc.read]
      simpa [State.read, val, Value.den, env_loc e ν hx] using h.reg r ns
    | stack off =>
      simp only [argVal] at val
      split at val <;> try contradiction
      rename_i hr
      refine ⟨hr, ?_⟩
      cases hv : a.mem.lookup off with
      | none => simp [hv] at val
      | some v =>
        simp [hv] at val
        subst v
        have slot := (h.mem _ (lookup_mem hv)).2
        rw [Loc.read]
        simpa [Value.den, env_loc e ν hx] using slot
  obtain ⟨space, args, ss, ps, distinct⟩ := ok
  have dep := h.depth
  unfold Abs.depth at space
  refine ⟨rfl, he.linked, h.stack, ?_, ?_, ?_, ?_, ?_, ?_, he.globals⟩
  · change im.stackLo + q.stackBytes ≤ s.sp.toNat
    have := he.space
    omega
  · intro i _
    constructor
    · simp [Arm64Policy.forProc, Interval.full, Interval.contains, BitVec.le_def]; omega
    · change _ &&& ~~~(BitVec.allOnes 64) = 0
      simp
  · intro l hl r hr ne wr
    obtain ⟨x, hx, y, hy, neq, w, ns, nt, h₁, h₂⟩ := distinct l hl r hr ne wr
    rw [(fwd ns h₁).2, (fwd nt h₂).2]
    exact he.distinct x hx y hy neq w
  · intro l hl
    obtain ⟨r, hr, rb, rc, stride, wr, gd⟩ := ss l hl
    obtain ⟨nb, nc, hc', g, hg, base, len, live, free, perm, guardH⟩ := he.slices r hr
    refine ⟨(fwd nb rb).1, (fwd nc rc).1, ?_⟩
    rw [(fwd nb rb).2, (fwd nc rc).2, ← stride]
    exact ⟨hc', g, hg, base, len, live, free, perm ∘ wr, guardH ∘ gd⟩
  · intro arg ha
    obtain ⟨fit, init⟩ := args arg ha
    have := he.stack.2.1
    change s.sp.toNat + arg.1 + arg.2 ≤ im.stackHi ∧ ∀ i < arg.2, s.initialized (s.sp.toNat + arg.1 + i) = true
    exact ⟨by omega, hasInit_sound h init⟩
  · intro l hl
    obtain ⟨r, hr, rb, size, wr⟩ := ps l hl
    obtain ⟨nb, g, hg, base, len, live, free, perm⟩ := he.ptrs r hr
    refine ⟨(fwd nb rb).1, ?_⟩
    rw [(fwd nb rb).2, ← size]
    exact ⟨g, hg, base, len, live, free, perm ∘ wr⟩

/-- The callee may overwrite caller-saved registers, but no byte at or above
    the SP at the call. Initialized bytes, spilled slots and bounds remain. -/
def afterCall (a : Abs) (cold : Bool) : Abs :=
  {a with cmp := none, reg := fun r => if r ∈ abiX cold then a.reg r else if r = .xzr then .ref Sym.zero else .top, init := a.init % 2^a.locals}

def Returned (im : Image) (entry u : State) (shared : Nat → Bool := fun _ => false) (cold := false) : Prop :=
  Preserved entry u cold ∧ ReadOnly im entry u.bytes shared ∧ Caller im entry u ∧ u.x .x18 = entry.x .x18

theorem Preserved.refl (s : State) (cold := false) : Preserved s s cold :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Preserved.trans {cold} {a b c : State} (h1 : Preserved a b cold) (h2 : Preserved b c cold) : Preserved a c cold :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1,
   fun r hr => (h2.2.2.1 r hr).trans (h1.2.2.1 r hr),
   fun r hr => (h2.2.2.2 r hr).trans (h1.2.2.2 r hr)⟩

theorem Returned.refl (im : Image) (s : State) (shared : Nat → Bool := fun _ => false) (cold := false) :
    Returned im s s shared cold :=
  ⟨Preserved.refl s cold, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => ⟨rfl, id⟩, rfl⟩

theorem Returned.trans {im : Image} {a b c : State} {shared cold}
    (h1 : Returned im a b shared cold) (h2 : Returned im b c shared cold) :
    Returned im a c shared cold := by
  refine ⟨h1.1.trans h2.1, fun r hr wr i lo hi f => (h2.2.1 r hr wr i lo hi f).trans (h1.2.1 r hr wr i lo hi f), ?_, h2.2.2.2.trans h1.2.2.2⟩
  intro i lo hi
  have h1' := h1.2.2.1 i lo hi
  have h2' := h2.2.2.1 i (h1.1.1 ▸ lo) hi
  exact ⟨h2'.1.trans h1'.1, h2'.2 ∘ h1'.2⟩

def resume (u : State) : State := {u with pc := (u.read .x30).toNat}

theorem Saved.bounded {f g : Nat → UInt8} {pos pairs top}
    (h : Saved e f pos pairs) (room : pos + pairs.length * 16 ≤ top)
    (hg : ∀ i, pos ≤ i → i < top → g i = f i) : Saved e g pos pairs := by
  induction pairs generalizing pos with
  | nil => trivial
  | cons ab tail ih =>
    simp only [Saved,List.length_cons] at h room ⊢
    refine ⟨?_, ih h.2 (by omega) (fun i hi => hg i (by omega))⟩
    rw [← h.1]
    unfold loadBytes
    have hb (i : Nat) (hi : i < 16) : g (pos+i) = f (pos+i) := hg _ (by omega) (by omega)
    rw [show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by decide]
    simp (disch := decide) only [List.foldl_cons,List.foldl_nil,hb]

theorem ReadOnly.trans {u : State} {shared} (a : ReadOnly im e s.bytes shared)
    (b : ReadOnly im s u.bytes shared) : ReadOnly im e u.bytes shared :=
  fun r hr wr i lo hi h => (b r hr wr i lo hi h).trans (a r hr wr i lo hi h)

theorem return_sound (he : Entry p im e) (h : Holds im e ν a s) {addr u cold}
    (post : Returned im (callState s addr) u im.shared cold) : Holds im e ν (afterCall a cold) (resume u) := by
  obtain ⟨⟨sp,_,xs,vs⟩,ro,caller,platform⟩ := post
  change u.sp = s.sp at sp
  have dep := h.depth
  have top := he.stack.2.1
  have same (i) (lo : s.sp.toNat ≤ i) (hi : i < im.stackHi) :
      u.bytes i = s.bytes i ∧ (s.initialized i = true → u.initialized i = true) := caller i lo hi
  refine ⟨?_,trivial,h.edges,?_,?_,?_,h.ro.trans (s := s) ro,platform.trans h.platform,?_,?_,?_,?_⟩
  · intro r hr
    simp only [afterCall]
    split
    · rename_i mem
      have ne : r ≠ .x30 := by rintro rfl; cases cold <;> simp [abiX,savedX,coldX] at mem
      have eq : (resume u).read r = s.read r := by simp [resume,State.read,hr,xs r mem,callState,State.put,ne]
      rw [eq]
      exact h.reg r hr
    · split
      · subst r; simp [Value.den,env_zero,State.read]
      · trivial
  · simpa only [resume,stackOK,sp] using h.stack
  · simpa only [resume,afterCall,sp] using h.depth
  · simp only [resume,afterCall,sp]
    exact h.saved.bounded (top := im.stackHi) (by omega) fun i lo hi => (same i (by omega) hi).1
  · intro i hi
    simp only [afterCall,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at hi
    simp only [resume,sp]
    exact (caller _ (by change s.sp.toNat ≤ _; omega) (by omega)).2 (h.init _ hi.2)
  · intro i lo hi
    have old := h.caller i lo hi
    have mid := same i (by omega) hi
    exact ⟨mid.1.trans old.1,mid.2 ∘ old.2⟩
  · intro r hr
    exact (vs r hr).trans (h.vec r hr)
  · intro m hm
    obtain ⟨fit,val⟩ := h.mem m hm
    refine ⟨fit,?_⟩
    simp only [resume,sp]
    rw [word_same (f := s.bytes)]
    · exact val
    · intro i hi; exact (same _ (by omega) (by omega)).1

/-- A floor above a ceiling. No execution reaches such a state. -/
def infeasible (es : List SymEdge) : Bool := es.any fun d => match cval d.lhs with
  | some k => upper es d.rhs < k + d.offset
  | none => false

theorem infeasible_sound {es : List SymEdge} (h : ∀ d ∈ es, d.holds (env e ν)) (no : infeasible es = true) : False := by
  obtain ⟨d,hd,no⟩ := List.any_eq_true.mp no
  have le := h d hd
  have top := upper_sound h d.rhs
  unfold SymEdge.holds at le
  split at no
  · rename_i k hk
    rw [cval_sound e ν hk] at le
    simp only [decide_eq_true_eq] at no
    omega
  · contradiction

/-- `implies a b`: every state described by `a` is described by `b`. -/
def implies (a b : Abs) : Bool :=
  (a.locals == b.locals && a.pairs == b.pairs && regs.all (fun r => b.reg r == .top || a.reg r == b.reg r) &&
  (b.cmp == none || a.cmp == b.cmp) && a.init &&& b.init == b.init &&
  withPtrEq a.mem b.mem (fun _ => a.mem == b.mem || b.mem.all (fun m => a.mem.contains m))
    (fun h => by simp [h]) &&
  withPtrEq a.edges b.edges
    (fun _ => b.edges.all (fun d => (a.edges.any fun c => decide (c = d)) || prove a.edges d.lhs d.rhs d.offset))
    (fun h => by rw [h]; simp only [List.all_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]; exact fun d hd => .inl ⟨d, hd, rfl⟩)) ||
    infeasible a.edges

theorem implies_sound (h : Holds im e ν a s) {b : Abs} (ok : implies a b = true) : Holds im e ν b s := by
  rcases Bool.or_eq_true_iff.mp ok with ok | no
  case inr => exact (infeasible_sound h.edges no).elim
  simp only [withPtrEq,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨⟨⟨locals,pairs⟩,reg⟩,cmp⟩,init⟩,mem⟩,edges⟩ := ok
  refine ⟨?_,?_,?_,h.stack,?_,?_,h.ro,h.platform,?_,h.caller,h.vec,?_⟩
  · intro r hr
    rcases reg r (mem_regs r) with top | eq
    · rw [top]; trivial
    · rw [← eq]; exact h.reg r hr
  · rcases cmp with none | eq
    · rw [none]; trivial
    · rw [← eq]; exact h.cmp
  · intro d hd
    rcases edges d hd with old | new
    · obtain ⟨c,hc,eq⟩ := List.any_eq_true.mp old
      exact of_decide_eq_true eq ▸ h.edges c hc
    · exact prove_sound h.edges new
  · rw [← locals,← pairs]; exact h.depth
  · rw [← locals,← pairs]; exact h.saved
  · intro i hi
    apply h.init
    rw [← init,Nat.testBit_and,Bool.and_eq_true] at hi
    exact hi.1
  · intro m hm
    rw [← locals]
    exact h.mem m (mem.elim (fun eq => eq.symm ▸ hm) (fun sub => sub m hm))

/-- An assertion with the locations it renames on arrival. -/
abbrev Fix := Abs × List (Nat × Loc)
abbrev Node := Nat × Abs
/-- Store just this procedure's rows. Successors and ghost names still
    refer to absolute word indices in the linked object. -/
structure Graph where
  start : Nat
  rows : Array (List Fix)

def Graph.pcs (g : Graph) := List.range' g.start g.rows.size

def bindAll (phi : List (Nat × Loc)) (a : Abs) : Abs := phi.foldl (fun a m => bindLoc m.1 m.2 a) a

theorem bindAll_sound (h : Holds im e ν a s) (phi : List (Nat × Loc)) :
    ∃ ν', Holds im e ν' (bindAll phi a) s := by
  induction phi generalizing ν a with
  | nil => exact ⟨ν,h⟩
  | cons m phi ih =>
    obtain ⟨_,h⟩ := bind_sound h m.1 m.2
    exact ih h

def states (g : Graph) (pc : Nat) : List Fix :=
  if pc < g.start then [] else (g.rows[pc - g.start]?).getD []

def covers (g : Graph) (n : Node) : Bool := (states g n.1).any fun f => implies (bindAll f.2 n.2) f.1

/-- The outcome of a comparison that the assertion already decides. -/
def known (a : Abs) (c : Arm64Cond) : Bool :=
  match a.cmp with
  | some (i,k,l) => k == 0 && ((match cval i, cval l with
    | some x, some y => (flags .w64 false (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)).holds c
    | _,_ => false) || match c with
    | .ls => prove a.edges i l 0
    | .lo => prove a.edges i l 1
    | .hs => prove a.edges l i 0
    | .hi => prove a.edges l i 1
    | _ => false)
  | none => false

theorem known_sound (h : Holds im e ν a s) {c} (ok : known a c = true) : s.nzcv.holds c = true := by
  have cmp := h.cmp
  unfold known at ok
  split at ok <;> try contradiction
  rename_i i k l eq
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨rfl,bound⟩ := ok
  rw [eq,CmpDen,show env e ν i + 0 = env e ν i by simp] at cmp
  rcases bound with exactFlags | bound
  · split at exactFlags <;> try contradiction
    rename_i x y hx hy
    rw [← cval_sound e ν hx,← cval_sound e ν hy,BitVec.ofNat_toNat,BitVec.ofNat_toNat] at exactFlags
    rw [cmp]; exact exactFlags
  cases t : s.nzcv.holds c
  · have flip : s.nzcv.holds (inverse c) = true := by rw [inverse_holds,t]; rfl
    rw [cmp] at flip
    cases c <;> try contradiction
    case hs =>
      have := unsigned_cmp (.inl rfl) flip
      have := prove_sound h.edges bound
      simp [inverse] at *; omega
    case lo =>
      have := unsigned_ge (.inl rfl) flip
      have := prove_sound h.edges bound
      simp [inverse] at *; omega
    case hi =>
      have := unsigned_cmp (.inr rfl) flip
      have := prove_sound h.edges bound
      simp [inverse] at *; omega
    case ls =>
      have := unsigned_ge (.inr rfl) flip
      have := prove_sound h.edges bound
      simp [inverse] at *; omega
  · rfl

def liveBranch (n : Node) : List Node :=
  if infeasible n.2.edges then [] else [n]

def edgesCore (p : Arm64Policy) (code : Array Arm64Insn) (pc : Nat) (a₀ : Abs) (i : Arm64Insn) : Option (List Node) := do
  let a := prep p pc i a₀
  let jump := fun (d : Int) (b : Abs) => do
    guard (0 ≤ (pc : Int) + d)
    return (((pc : Int)+d).toNat, b)
  match i with
  | .ret => guard (balanced a p.cold); return []
  | .brk k => guard (k ≠ proofTrap); return [] -- terminal: no fall-through edge
  | .bl name =>
    guard (∃ q ∈ p.targets, q.name = name ∧ q.cold = coldTarget p.targets name ∧ Borrow p a q)
    return [(pc+1,afterCall a (coldTarget p.targets name))]
  | .b k =>
    let dst := (pc : Int) + k.toInt
    guard (0 ≤ dst)
    let target := dst.toNat
    if (p.stop != 0 && (target < p.start || p.stop ≤ target)) ||
        (target == p.start && decide (balanced a p.cold) && decide (∃ q ∈ p.targets, q.start = target ∧ Borrow p a q)) then
      guard (balanced a p.cold ∧ ∃ q ∈ p.targets, q.start = target ∧ q.cold = p.cold ∧ Borrow p a q)
      return []
    return [(target, a)]
  | .bCond c k =>
    let taken ← jump k.toInt (assume p a a.cmp c)
    return if known a c then liveBranch taken else if known a (inverse c) then [(pc+1,a)] else
      liveBranch taken ++ liveBranch (pc+1,assume p a a.cmp (inverse c))
  | .cbz w n k =>
    let taken ← jump k.toInt (assumeZ p a w n true)
    return liveBranch taken ++ liveBranch (pc+1,assumeZ p a w n false)
  | .cbnz w n k =>
    let taken ← jump k.toInt (assumeZ p a w n false)
    return liveBranch taken ++ liveBranch (pc+1,assumeZ p a w n true)
  | .tb _ _ _ k | .tbnz63 _ k => return [← jump k.toInt a,(pc+1,a)]
  | .adr d delta =>
    guard (delta.toInt % 4 == 0 && 0 ≤ (pc : Int) + delta.toInt / 4 &&
      ((pc : Int) + delta.toInt / 4).toNat ≤ code.size)
    return [(pc+1, ← put a d (.codeBase ((pc : Int) + delta.toInt / 4).toNat))]
  | .br n =>
    let N ← tableSize code pc n
    let .codeEntry basePc idx := a.reg n | none
    guard (basePc == pc + 1 && upper a.edges idx < N && (p.stop == 0 || pc + N < p.stop))
    return (List.range' (pc + 1) N).map (·, a)
  | _ => return [(pc+1,← advance p a i)]

def edges (p : Arm64Policy) (code : Array Arm64Insn) (pc : Nat) (a₀ : Abs) (i : Arm64Insn) : Option (List Node) :=
  -- Contradictory guards can reach a later join syntactically. Only check
  -- infeasibility when the ordinary transfer fails, avoiding per-instruction graph scans.
  match edgesCore p code pc a₀ i with
  | some next => some next
  | none => if infeasible a₀.edges then some [] else none

def inspect (p : Arm64Policy) (code : Array Arm64Insn) (n : Node) : Option (List Node) := do
  let i ← code[n.1]?
  guard (i.valid && (p.stop == 0 || (p.start ≤ n.1 && n.1 < p.stop)))
  edges p code n.1 n.2 i

def Backed (a : Abs) (cold := false) : Prop :=
  (∀ r ∈ Arm64Reg.x30 :: abiX cold, a.reg r = .ref r.entryId ∨
    ∃ uv ∈ a.pairs, r = uv.1 ∨ r = uv.2) ∧
  (∀ uv ∈ a.pairs, uv.1 ∈ Arm64Reg.xzr :: .x30 :: abiX cold ∧ uv.2 ∈ Arm64Reg.xzr :: .x30 :: abiX cold)

instance (a : Abs) (cold : Bool) : Decidable (Backed a cold) := by unfold Backed; infer_instance

/-- Even between the prologue and epilogue, every protected GPR is
    pristine or has its entry value saved in the active physical frame. -/
def FrameSafe (e s : State) : Prop :=
  (∀ r ∈ savedV, (s.v r).truncate 64 = (e.v r).truncate 64) ∧
  ∃ (locals : Nat) (pairs : List (R × R)), s.sp.toNat + locals + pairs.length * 16 = e.sp.toNat ∧
    Saved e s.bytes (s.sp.toNat + locals) pairs ∧
    ∀ r ∈ Arm64Reg.x30 :: savedX, s.read r = e.read r ∨
      ∃ uv ∈ pairs, r = uv.1 ∨ r = uv.2

theorem Preserved.read_saved {e0 e : State} {cold : Bool} (hp : Preserved e0 e cold) {r : R}
    (hr : r ∈ Arm64Reg.xzr :: .x30 :: abiX cold) : e.read r = e0.read r := by
  simp only [List.mem_cons] at hr
  rcases hr with rfl | rfl | hs
  · rfl
  · simpa [State.read] using hp.2.1
  · have hsp : r ≠ .sp := by rintro rfl; cases cold <;> simp [abiX,savedX,coldX] at hs
    have hzr : r ≠ .xzr := by rintro rfl; cases cold <;> simp [abiX,savedX,coldX] at hs
    simpa [State.read, hsp, hzr] using hp.2.2.1 r hs

theorem Saved.of_preserved {e0 e : State} {cold : Bool} {f : Nat → UInt8} {pos pairs}
    (hp : Preserved e0 e cold)
    (hdom : ∀ uv ∈ pairs, uv.1 ∈ Arm64Reg.xzr :: .x30 :: abiX cold ∧ uv.2 ∈ Arm64Reg.xzr :: .x30 :: abiX cold)
    (h : Saved e f pos pairs) : Saved e0 f pos pairs := by
  induction pairs generalizing pos with
  | nil => trivial
  | cons uv tail ih =>
    simp only [Saved] at h ⊢
    have h1 := hdom uv (by simp)
    refine ⟨?_, ih (fun x hx => hdom x (by simp [hx])) h.2⟩
    rw [← hp.read_saved h1.1, ← hp.read_saved h1.2]
    exact h.1

theorem Holds.frameSafe_from {e0 : State} {cold : Bool} (hp : Preserved e0 e cold)
    (h : Holds im e ν a s) (backed : Backed a cold) : FrameSafe e0 s := by
  refine ⟨fun r hr => (h.vec r hr).trans (hp.2.2.2 r hr), a.locals, a.pairs,
    h.depth.trans (congrArg BitVec.toNat hp.1), Saved.of_preserved hp backed.2 h.saved, ?_⟩
  intro r hr
  have sp : r ≠ .sp := by rintro rfl; simp [savedX] at hr
  have member : r ∈ Arm64Reg.x30 :: abiX cold := by
    rcases List.mem_cons.mp hr with rfl | hr
    · simp
    · exact List.mem_cons_of_mem _ (saved_abiX cold hr)
  exact (backed.1 r member).imp_left fun eq =>
    (h.pristine sp eq).trans (hp.read_saved (List.mem_cons_of_mem _ member))

theorem Holds.frameSafe {cold : Bool} (h : Holds im e ν a s) (backed : Backed a cold) : FrameSafe e s :=
  h.frameSafe_from (Preserved.refl e cold) backed

/-- The table is inductive: it covers the entry and every successor of each of
    its assertions. How inference found it is irrelevant. -/
def closed (p : Arm64Policy) (code : Array Arm64Insn) (g : Graph) : Bool :=
  covers g (p.start,{}) && g.pcs.all fun pc => (states g pc).all fun f =>
    decide (Backed f.1 p.cold) && match inspect p code (pc,f.1) with
      | none => false
      | some next => next.all (covers g)

/-! Untrusted inference. States that meet are joined once a program point has
    several, so a chain of branches costs linear instead of exponential space.
    A location with different values gets a ghost that keeps shared bounds. -/
private def scalar : Value → Bool
  | .ref _ | .lit _ | .plus .. | .bits .. | .derived .. | .signedWord | .addr _ _ _ 1 _ => true
  | _ => false

private def locVal (a : Abs) : Loc → Value
  | .reg r => a.reg r
  | .stack o => (a.mem.lookup o).getD .top

private def insertEdge (es : List SymEdge) (d : SymEdge) : List SymEdge :=
  if d.lhs == d.rhs || prove es d.lhs d.rhs d.offset then es else d :: es

private def Value.mentions : Value → List Sym
  | .ref i | .plus i _ | .dataAddr _ i _ _ | .localAddr _ i _ _ | .codeEntry _ i => [i]
  | .addr b l i _ _ => [b,l,i]
  | .derived _ i j => [i,j]
  | .test (some (i,_,l)) _ => [i,l]
  | _ => []

private def keepBestSym (kept : List SymEdge) (e : SymEdge) : List SymEdge :=
  if kept.any (fun k => k.lhs == e.lhs && k.rhs == e.rhs && e.offset ≤ k.offset) then kept
  else e :: kept.filter fun k => !(k.lhs == e.lhs && k.rhs == e.rhs)

private def eliminateSym (es : List SymEdge) (v : Sym) : List SymEdge :=
  let into := es.filter fun e => e.rhs == v && e.lhs != v
  let from_ := es.filter fun e => e.lhs == v && e.rhs != v
  let next := into.flatMap (fun i => from_.map fun o => ⟨i.lhs, o.rhs, i.offset + o.offset⟩) ++
    es.filter fun e => e.lhs != v && e.rhs != v
  next.foldl keepBestSym []

/-- Eliminate ghosts no value mentions, keeping the bounds that pass through
    them, and store registers in a table. -/
private def compact (a : Abs) : Abs := Id.run do
  let tab := (regs.map a.reg).toArray
  let reg := fun r : R => tab[if r == .xzr then 32 else r.code.toNat]?.getD .top
  if a.edges.isEmpty || !a.edges.any (fun d => d.lhs.isGhost || d.rhs.isGhost) then return {a with reg}
  let mut live : Std.HashSet Sym := {}
  let addOne (s : Std.HashSet Sym) (x : Sym) : Std.HashSet Sym :=
    let s := s.insert x
    if x.isFull then s.insert (.sxtw x) else s
  let addSym (s : Std.HashSet Sym) (i : Sym) : Std.HashSet Sym :=
    let s := addOne s i
    match i with
    | .scaled x _ => addOne s x
    | .diff x y | .sum x y => addOne (addOne s x) y
    | _ => s
  for v in tab do
    for i in v.mentions do live := addSym live i
  for m in a.mem do
    for i in m.2.mentions do live := addSym live i
  if let some (i,_,l) := a.cmp then
    live := addSym (addSym live i) l
  -- After a guard the last physical copy of the product may disappear.
  -- Its operand still witnesses the element bound of a live byte cursor.
  for d in a.edges do
    if live.contains d.lhs then
      if let .scaled i _ := d.rhs then live := addSym live i
  let hasDead := a.edges.any fun d =>
    (d.lhs.isGhost && !live.contains d.lhs) || (d.rhs.isGhost && !live.contains d.rhs)
  if !hasDead then return {a with reg}
  let mut es := a.edges.eraseDups
  let mut dead : List Sym := []
  let mut seenDead : Std.HashSet Sym := {}
  for d in es do
    for i in [d.lhs, d.rhs] do
      if i.isGhost && !live.contains i && !seenDead.contains i then
        seenDead := seenDead.insert i
        dead := i :: dead
  for g in dead.reverse do
    -- Limit fanout in inference. Closure rechecks every retained edge.
    if (es.countP (·.rhs == g)) * (es.countP (·.lhs == g)) ≤ 64 then
      es := eliminateSym es g
    else es := es.filter fun d => d.lhs != g && d.rhs != g
  return {a with reg, edges := es}

/-- `prove` looks up the constant floor of a word directly, so state the floors
    that follow through other words. -/
private def settle (a : Abs) : Abs := Id.run do
  let mut es := a.edges
  if infeasible es then return a
  for d in a.edges do
    if let some k := cval d.lhs then
      for (r,m) in reach a.edges d.lhs do
        if (cval r).isNone && lower es r < k+m && prove a.edges (Sym.const (k+m)) r 0 then es := ⟨Sym.const (k+m),r,0⟩ :: es
  return {a with edges := es}

/-- Precomputed per-source reachability and constant floors for one side of a join. -/
private structure ProveCache where
  es : List SymEdge
  lows : Std.HashMap Sym Nat
  consts : List (Sym × Nat × List (Sym × Nat))
  reached : Std.HashMap Sym (List (Sym × Nat)) := {}

private def ProveCache.init (es : List SymEdge) : ProveCache := Id.run do
  let mut lows : Std.HashMap Sym Nat := {}
  let mut csrcs : List (Sym × Nat) := []
  let mut seenC : Std.HashSet Sym := {}
  for d in es do
    if let some k := cval d.lhs then
      let b := k + d.offset
      if lows.getD d.rhs ((cval d.rhs).getD 0) < b then lows := lows.insert d.rhs b
      if !seenC.contains d.lhs then
        seenC := seenC.insert d.lhs
        csrcs := (d.lhs, k) :: csrcs
  let consts := csrcs.map fun (s, k) => (s, k, reach es s)
  return { es, lows, consts }

private def ProveCache.prove (c : ProveCache) (l r : Sym) (n : Nat) : Bool × ProveCache := Id.run do
  if l == r && n == 0 then return (true, c)
  if c.es.any (fun d => d.lhs == l && d.rhs == r && n ≤ d.offset) then return (true, c)
  let low := c.lows.getD r ((cval r).getD 0)
  let (rs, c) := match c.reached[l]? with
    | some rs => (rs, c)
    | none =>
      let rs := reach c.es l
      (rs, { c with reached := c.reached.insert l rs })
  let okVia := rs.any fun m => (m.1 == r && n ≤ m.2) || match cval m.1 with
    | some k => k + n ≤ low + m.2
    | none => false
  if okVia then return (true, c)
  match cval l with
  | some k =>
    let okConst := c.consts.any fun (s, kc, ms) =>
      s != l && ms.any fun m => m.1 == r && k + n ≤ kc + m.2
    return (okConst, c)
  | none => return (false, c)

private def ProveCache.upper (c : ProveCache) (i : Sym) : Nat × ProveCache :=
  let (rs, c) := match c.reached[i]? with
    | some rs => (rs, c)
    | none =>
      let rs := reach c.es i
      (rs, { c with reached := c.reached.insert i rs })
  let hi := rs.foldl (fun b m => min b ((cval m.1).getD (kindCap m.1) - m.2)) (2^64-1)
  (hi, c)

private def join (limits : List Nat) (pc : Nat) (widen : Bool) (f : Fix) (a : Abs) : Fix := Id.run do
  let (b,phi) := f
  let a := bindAll phi a
  let locs := (regs.filter fun r => ![Arm64Reg.sp,.xzr,.x18].contains r).map Loc.reg ++ b.mem.map (Loc.stack ·.1)
  let diff := locs.filter fun l =>
    let x := locVal a l
    let y := locVal b l
    x != y && scalar x && scalar y
  let new := (diff.take (60-phi.length)).zipIdx.map fun (l,i) => (ghostAt pc (2+phi.length+i),l)
  let a := bindAll new a
  let b := bindAll new b
  let mut cacheA := ProveCache.init a.edges
  let mut cacheB := ProveCache.init b.edges
  -- Widening keeps old bounds only.
  let mut headCands : List SymEdge := []
  let mut tailCands : List SymEdge := []
  if !new.isEmpty then
    let mut seenA : Std.HashSet Sym := {}
    let mut anchorsRev : List Sym := []
    for d in a.edges do
      for s in [d.lhs, d.rhs] do
        if !s.isConst && !seenA.contains s then
          seenA := seenA.insert s
          anchorsRev := s :: anchorsRev
    for d in b.edges do
      for s in [d.lhs, d.rhs] do
        if !s.isConst && !seenA.contains s then
          seenA := seenA.insert s
          anchorsRev := s :: anchorsRev
    let anchors := anchorsRev.reverse
    for (g,_) in new do
      let id := Sym.ghost g
      let (hiA, ca) := cacheA.upper id; cacheA := ca
      let (hiB, cb) := cacheB.upper id; cacheB := cb
      let hi := max hiA hiB
      let lo := min (cacheA.lows.getD id ((cval id).getD 0)) (cacheB.lows.getD id ((cval id).getD 0))
      if lo > 0 then headCands := ⟨Sym.const lo, id, 0⟩ :: headCands
      if hi < 2^64-1 then headCands := ⟨id, Sym.const hi, 0⟩ :: headCands
      for r in anchors do
        tailCands := ⟨r, id, 0⟩ :: ⟨id, r, 0⟩ :: ⟨r, id, 1⟩ :: ⟨id, r, 1⟩ :: tailCands
  let mut cands := headCands ++ (if widen then b.edges else b.edges ++ a.edges) ++ tailCands.reverse
  let mut failed : List SymEdge := []
  for d in b.edges do
    let (okA, ca) := cacheA.prove d.lhs d.rhs d.offset
    cacheA := ca
    if !okA then failed := d :: failed
    else
      let (okB, cb) := cacheB.prove d.lhs d.rhs d.offset
      cacheB := cb
      if !okB then failed := d :: failed
  -- A bound implied through an edge that fails here must be stated directly,
  -- including relational bounds dropped behind a constant bridge `l + o ≤ c ≤ k ≤ r`.
  let through := b.edges.filterMap fun d =>
    if failed.any fun f => f.lhs == d.lhs || f.lhs == d.rhs then some d.lhs else none
  let mut extra : List SymEdge := []
  for l in through.eraseDups do
    let (ms, cb) := match cacheB.reached[l]? with
      | some ms => (ms, cacheB)
      | none =>
        let ms := reach b.edges l
        (ms, { cacheB with reached := cacheB.reached.insert l ms })
    cacheB := cb
    for m in ms do
      extra := ⟨l, m.1, m.2⟩ :: extra
      if m.2 > 1 then
        let (_, ca) := cacheA.upper l; cacheA := ca
        for (r, k) in cacheA.reached.getD l [] do
          if r == m.1 && k > 0 && k < m.2 then extra := ⟨l, r, k⟩ :: extra
  for d in failed do
    if (cval d.rhs).isSome then
      let (hiA, ca) := cacheA.upper d.lhs; cacheA := ca
      let (hiB, cb) := cacheB.upper d.lhs; cacheB := cb
      let hi := max hiA hiB
      if let some k := limits.find? (hi ≤ ·) then extra := ⟨d.lhs, Sym.const k, 0⟩ :: extra
  -- Recover relational bounds dropped behind a constant bridge `l + o ≤ c ≤ k ≤ r`
  -- after constant limit fallbacks, so constant ceilings are never shadowed by them.
  let mut constFloors : List (Nat × Sym) := []
  for e in b.edges do
    if let some k := cval e.lhs then
      if (cval e.rhs).isNone && !e.rhs.isGhost && k + e.offset > 0 then
        constFloors := (k + e.offset, e.rhs) :: constFloors
  if !constFloors.isEmpty then
    for f in failed do
      if (cval f.lhs).isNone then
        if let some cv := cval f.rhs then
          for (floor, r) in constFloors do
            if f.lhs != r && cv ≤ floor then
              let gap := floor - cv + f.offset
              if gap > 0 then extra := ⟨f.lhs, r, 0⟩ :: extra
              if gap > 1 then extra := ⟨f.lhs, r, 1⟩ :: extra
              extra := ⟨f.lhs, r, gap⟩ :: extra
  for f in failed do
    if let some kv := cval f.lhs then
      if (cval f.rhs).isNone && !f.rhs.isGhost && kv + f.offset > 0 then
        let floor := kv + f.offset
        for e in b.edges do
          if (cval e.lhs).isNone && e.lhs != f.rhs then
            if let some cv := cval e.rhs then
              if cv ≤ floor then
                let gap := floor - cv + e.offset
                if gap > 0 then extra := ⟨e.lhs, f.rhs, 0⟩ :: extra
                if gap > 1 then extra := ⟨e.lhs, f.rhs, 1⟩ :: extra
                extra := ⟨e.lhs, f.rhs, gap⟩ :: extra
  cands := cands ++ extra.reverse
  let mut es : List SymEdge := []
  for d in cands do
    let (okA, ca) := cacheA.prove d.lhs d.rhs d.offset
    cacheA := ca
    if okA then
      let (okB, cb) := cacheB.prove d.lhs d.rhs d.offset
      cacheB := cb
      if okB then es := insertEdge es d
  let c : Abs := {b with
    reg := fun r => if a.reg r == b.reg r then b.reg r else .top
    cmp := if a.cmp == b.cmp then b.cmp else none
    init := a.init &&& b.init
    mem := b.mem.filter fun m => a.mem.contains m
    edges := es}
  -- An edge composed through a dead ghost can be out of reach of `prove`.
  let c := compact (settle c)
  let mut kept : List SymEdge := []
  for d in c.edges do
    let (okA, ca) := cacheA.prove d.lhs d.rhs d.offset
    cacheA := ca
    if okA then
      let (okB, cb) := cacheB.prove d.lhs d.rhs d.offset
      cacheB := cb
      if okB then kept := d :: kept
  return ({c with edges := kept.reverse}, phi ++ new)

/-- States live at the points where control flow meets, one at a loop head and
    a few elsewhere. A fixed point there determines every other assertion. -/
def inferGraph (p : Arm64Policy) (cert : Arm64Cert) (code : Array Arm64Insn) : Graph := Id.run do
  let start := p.start
  let stop := if p.stop == 0 then code.size else min code.size p.stop
  let n := stop - start
  let mut preds : Array Nat := Array.replicate n 0
  let mut heads : Array Bool := Array.replicate n false
  for cut in cert do
    if start ≤ cut.pc then heads := heads.setIfInBounds (cut.pc-start) true
  for i in [start:stop] do
    let some ins := code[i]? | continue
    for t in exits code i ins do
      if start ≤ t && t < stop then
        preds := preds.modify (t-start) (· + 1)
        if t ≤ i then heads := heads.set! (t-start) true
  preds := preds.modify 0 (· + 2)
  let meets := fun t => preds[t]! ≥ 2 || heads[t]!
  let mut tab : Array (List Fix) := Array.replicate n []
  let mut todo : Array (List Abs) := Array.replicate n []
  let mut joins : Array Nat := Array.replicate n 0
  let mut limits : List Nat := []
  for i in [start:stop] do
    if let (some (.cmpImm _ _ k),some (.bCond c _)) := (code[i]?,code[i+1]?) then
      let k := k.toNat
      if limits.length < 32 && [Arm64Cond.lo,.hs,.ls,.hi].contains c then limits := (k-1) :: k :: limits
  limits := limits.eraseDups.mergeSort ++ [2^32-1]
  todo := todo.setIfInBounds 0 [{}]
  -- A wider state replaces those it covers. Coverage is not transitive, so an
  -- arrival that only a replaced state covered is queued again.
  let mut replaced : Array Bool := Array.replicate n false
  let mut full := tab
  for _ in [:8] do
    let mut pc := 0
    for _ in [:128 * n + 128] do
      if pc ≥ n then break
      let arrivals := todo[pc]!
      todo := todo.set! pc []
      let mut fresh : List Fix := []
      if meets pc then
        let mut here := tab[pc]!
        for a in arrivals.reverse do
          let live := here.filter fun f => !infeasible f.1.edges
          if here.any fun f => implies (bindAll f.2 a) f.1 then continue
          let limit := if heads[pc]! then 1 else 4
          let f : Fix := match live with
            | old :: _ => if here.length ≥ limit && old.1.locals == a.locals && old.1.pairs == a.pairs then
                join limits (start+pc) (heads[pc]! && joins[pc]! ≥ 4) old a else (compact (settle a),[])
            | [] => (compact (settle a),[])
          joins := joins.modify pc (· + if here.length ≥ limit then 1 else 0)
          let stale := fun (g : Fix) => implies (bindAll f.2 g.1) f.1
          if here.any stale then replaced := replaced.set! pc true
          here := f :: here.filter (!stale ·)
          fresh := f :: fresh.filter (!stale ·)
        tab := tab.set! pc here
      else fresh := arrivals.map fun a => (compact a,[])
      let mut next := pc+1
      for f in fresh do
        for (t,b) in (inspect p code (start+pc,f.1)).getD [] do
          if start ≤ t && t < stop then
            todo := todo.modify (t-start) (b :: ·)
            next := min next (t-start)
      pc := next
      for _ in [pc:n] do
        if pc < n && todo[pc]!.isEmpty then pc := pc+1 else break
    -- Spread the fixed point over the straight-line code between meeting points.
    full := tab
    let mut missed := false
    let mut work := (List.range n).filter fun k => !tab[k]!.isEmpty
    for _ in [:2*n] do
      match work with
      | [] => break
      | k :: rest =>
        let mut reached : List Nat := []
        for f in full[k]! do
          for (t,b) in (inspect p code (start+k,f.1)).getD [] do
            if start ≤ t && t < stop then
              let t := t-start
              if meets t then
                if replaced[t]! && !(tab[t]!.any fun f => implies (bindAll f.2 b) f.1) then
                  todo := todo.modify t (b :: ·)
                  missed := true
              else
                full := full.modify t ((compact b,[]) :: ·)
                if !reached.contains t then reached := t :: reached
        work := reached ++ rest
    if !missed then break
  return ⟨start,full⟩

/-- Check the complete zero-fill contract, including unused array elements.
    The per-access initialized-byte invariant is checked independently. -/
def zeroedPrologue (p : Arm64Policy) (code : Array Arm64Insn) : Bool := Id.run do
  if p.arrays.isEmpty then return true
  let mut pc := p.start + (if p.fuelReg.isSome then 1 else 0)
  for _ in [:code.size] do
    if let some (.stp ..) := code[pc]? then pc := pc+1 else break
  if let some (.addImm false .w64 .x29 .sp k) := code[pc]? then
    if k == 0 then pc := pc+1
  let some (.addImm true .w64 .sp .sp frame) := code[pc]? | return false
  pc := pc+1 + (if p.cold then (Cold.saved p code).length else 0)
  for (off,size) in p.arrays do
    if off % wordBytes != 0 || size == 0 || off + size > frame.toNat then return false
    for i in [:(size + wordBytes - 1) / wordBytes] do
      let some (.mem (.str .w64) .xzr .sp (.scaled k)) := code[pc]? | return false
      if pc ≥ p.stop || k.toNat * wordBytes != off + wordBytes * i then return false
      pc := pc+1
  return true

/-- Flow inference is path-sensitive. Every possible private output at
    a PC must be a writable external span in every live safety state there. -/
def Ct.checkStores (p : Arm64Policy) (code : Array Arm64Insn) (safe : Graph) (g : List Ct.Node) :=
  g.all fun (pc,l) => match code[pc]? with
    | none => false
    | some i => (states safe pc).all fun f =>
        infeasible f.1.edges || Ct.storage p (prep p pc i f.1) l i

def checkArm64ConstTime (p : Arm64Policy) (code : Array Arm64Insn)
    (safe : Graph := inferGraph p [] code) : Bool :=
  let g := Ct.inferGraph p code
  Ct.closed p code g && Ct.checkStores p code safe g

def checkProc (p : Arm64Policy) (cert : Arm64Cert) (code : Array Arm64Insn) : Bool :=
  let safe := inferGraph p cert code
  checkArm64Fuel p code && (zeroedPrologue p code &&
    (!p.cold || Cold.valid p code (fun pc => (states safe pc).map Prod.fst))) && (!p.requiresCT || checkArm64ConstTime p code safe) &&
    closed p code safe

def arm64_certify (p : Arm64Policy) (cert : Arm64Cert) (code : Array Arm64Insn) : Bool :=
  checkProc p cert code && p.targets.all fun q => checkProc (p.forProc q) cert code

end MallowCert.Arm64
