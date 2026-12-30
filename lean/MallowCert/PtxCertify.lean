/- Finite, launch-specific certification. Split the tid interval into
   singletons, preserving correlations through arbitrary reconvergent CFGs.
   Fail closed on fuel exhaustion. No sampling, trusted loop summaries,
   native_decide or kernel-name recognition. -/
import MallowCert.PtxMachine

namespace MallowCert.Ptx

def Buffer.valid (b : Buffer) : Prop :=
  0 < b.stride ∧ b.count < 2^64 ∧ b.base + b.bytes < 2^64

instance (b : Buffer) : Decidable b.valid := by unfold Buffer.valid; infer_instance

def separate (b c : Buffer) : Prop :=
  (b.writable = false ∧ c.writable = false) ∨ b.base + b.bytes ≤ c.base ∨ c.base + c.bytes ≤ b.base

instance (b c : Buffer) : Decidable (separate b c) := by unfold separate; infer_instance

def layout (bs : List Buffer) : Bool :=
  bs.all fun b => decide b.valid && bs.all fun c => b.name == c.name || decide (separate b c)

theorem physical_disjoint {bs : List Buffer} (h : layout bs) {b c : Buffer}
    (hb : b ∈ bs) (hc : c ∈ bs) (hne : b.name ≠ c.name)
    (hw : b.writable = true ∨ c.writable = true) :
    b.base + b.bytes ≤ c.base ∨ c.base + c.bytes ≤ b.base := by
  have pair := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h b hb)).2 c hc
  simp [hne, separate] at pair
  grind

def declared (m : PtxModule) (a : Launch) : Region → Bool
  | .global b => a.buffers.contains b
  | .shared name bytes => m.shared.contains (name,bytes)

def Access.safe (m : PtxModule) (a : Launch) (x : Access) : Prop :=
  declared m a x.region = true ∧
  x.region.isShared = (x.space == .shared) ∧
  (x.write = true → x.region.writable = true) ∧
  x.offset + x.width ≤ x.region.bytes ∧
  x.region.base + x.offset + x.width < 2^64 ∧
  (x.region.base + x.offset) % x.width = 0

/-- Difference domain variables 0,1 are the byte offset and region size.
    Check in ℕ before converting either endpoint to the 64-bit domain. -/
def endpoints (x : Access) (i : ValId) := BitVec.ofNat 64 (if i == 0 then x.offset else x.region.bytes)
def slack (x : Access) : DiffEdge := ⟨0,1,x.width⟩

def checkAccess (m : PtxModule) (a : Launch) (x : Access) : Bool :=
  declared m a x.region && (x.region.isShared == (x.space == .shared)) &&
  (!x.write || x.region.writable) &&
  x.offset < 2^64 && x.region.bytes < 2^64 &&
  decide ((endpoints x (slack x).lhs).toNat + (slack x).offset ≤ (endpoints x (slack x).rhs).toNat) &&
  x.region.base + x.offset + x.width < 2^64 &&
  (Tnum.const (BitVec.ofNat 64 (x.region.base + x.offset))).isAligned (BitVec.ofNat 64 x.width)

theorem tnum_alignment {p : Nat} (t : PtxType) (bound : p < 2^64)
    (h : (Tnum.const (BitVec.ofNat 64 p)).isAligned (BitVec.ofNat 64 t.bytes)) :
    p % t.bytes = 0 := by
  have size : ∃ k, t.bytes = 2^k ∧ k ≤ 4 := by
    cases t <;> first | exact ⟨0,rfl,by decide⟩ | exact ⟨1,rfl,by decide⟩ |
      exact ⟨2,rfl,by decide⟩ | exact ⟨3,rfl,by decide⟩ | exact ⟨4,rfl,by decide⟩
  obtain ⟨k,hk,hk4⟩ := size
  rw [hk, ← Nat.and_two_pow_sub_one_eq_mod]
  simp [Tnum.isAligned,Tnum.const,hk] at h
  have eq := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at eq
  have mask : (BitVec.ofNat 64 (2^k) - 1#64).toNat = 2^k - 1 := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [mask] at eq
  exact eq

theorem checkAccess_sound {m : PtxModule} {a : Launch} {x : Access} (h : checkAccess m a x) :
    x.safe m a := by
  simp only [checkAccess, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd,hs⟩,hw⟩,ho⟩,hb⟩,he⟩,hn⟩,ha⟩ := h
  have edge : (slack x).holds (endpoints x) := he
  simp [DiffEdge.holds, slack, endpoints, Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt hb] at edge
  exact ⟨hd,hs,by grind,edge,hn,tnum_alignment x.ty (by omega) ha⟩

def Safe (m : PtxModule) (a : Launch) : Event → Prop
  | .access x => x.safe m a
  | .divide d overflow => d ≠ 0 ∧ overflow = false
  | .trap => False
  | .branch .. | .sync .. => True

def checkEvent (m : PtxModule) (a : Launch) : Event → Bool
  | .access x => checkAccess m a x
  | .divide d overflow => (Tnum.const (BitVec.ofNat 64 d)).isNonZero && !overflow
  | .trap => false
  | .branch .. | .sync .. => true

theorem checkEvent_sound {m : PtxModule} {a : Launch} {e : Event} (h : checkEvent m a e) :
    Safe m a e := by
  cases e with
  | access x => exact checkAccess_sound h
  | divide d overflow =>
    simp [checkEvent, Tnum.isNonZero, Tnum.const] at h
    exact ⟨by intro he; simp [he] at h, h.2⟩
  | trap => contradiction
  | branch | sync => trivial

def tidRange (n : Nat) := Interval.range 0#64 (BitVec.ofNat 64 (n-1))

theorem tid_in_range {n i : Nat} (h : i < n) (hn : n ≤ 1024) :
    (tidRange n).contains (BitVec.ofNat 64 i) := by
  simp [tidRange, Interval.contains, Interval.range, BitVec.le_def,
    Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (show n-1 < 2^64 by omega)]
  omega

def checkLane (m : PtxModule) (a : Launch) (cta : Nat) (reference : List Nat) (i : Nat) : Bool :=
  match laneTrace m a cta i with
  | none => false
  | some es => syncs es == reference && es.all (checkEvent m a)

def checkGroup (m : PtxModule) (a : Launch) (cta : Nat) : Bool :=
  match laneTrace m a cta 0 with
  | none => false
  | some first => (List.range m.threads).all (checkLane m a cta (syncs first))

/-- The buffer portion of the CUDA parameter array is positional. A kernel
    cannot swap the length and pointer declarations, rename an input as
    an output, or silently consume a different launch descriptor. -/
def abiMatches (m : PtxModule) (a : Launch) : Bool := Id.run do
  let mut pending := a.buffers
  let mut expectLength := none
  for (ty,name) in m.params do
    if let some len := expectLength then
      if ty != .u64 || name != len then return false
      expectLength := none
    else if name.endsWith "_ptr" then
      let b :: bs := pending | return false
      if name != "param_" ++ b.name ++ "_ptr" || ty != .u64 then return false
      expectLength := some ("param_" ++ b.name ++ "_len")
      pending := bs
    else if ty != .f32 && (a.scalars.lookup name).isNone then return false
  return pending.isEmpty && expectLength.isNone

def PtxModule.regType (m : PtxModule) (r : PtxReg) : Option PtxType :=
  (m.regs.find? fun pair => pair.2.contains r).map Prod.fst

def PtxModule.hasArg (m : PtxModule) : Arg → Bool
  | .symbol s => (m.shared.lookup s).isSome
  | .reg r => (m.regType r).isSome
  | .imm n => n < 2^64
  | .floatBits .. | .special .. => true

def PtxModule.hasPred (m : PtxModule) : Option PtxPred → Bool
  | none => true
  | some (.positive r) | some (.negative r) => m.regType r == some .pred

/-- Resolve declarations even in blocks that are dead for this launch.
    In particular a memory address must be a declared 64-bit register. -/
def wellFormed (m : PtxModule) : PtxInsn → Bool
  | .label .. | .barrier | .ret => true
  | .bra p target => m.hasPred p && m.code.contains (.label target)
  | .trap p => m.hasPred p
  | .mem w sp t addr rs =>
    m.regType addr == some .u64 && (!w || sp != .global_cs) &&
    rs.length == (if t.bytes == 16 then 4 else 1) && rs.all fun r =>
      (m.regType r).any fun rt => rt.bytes ≥ min 4 t.bytes || (rt == .b16 && t.bytes == 2)
  | .param t d name => m.params.contains (t,name) && m.regType d == some t
  | .setp _cmp _ty d x y => m.regType d == some .pred && m.hasArg x && m.hasArg y
  | .alu op t d args =>
    (m.regType d).any (fun dt => dt.bytes == (if op == .mul_wide then 2*t.bytes else t.bytes)) &&
    args.length == op.arity && args.all m.hasArg
  | .cvt _round t _src d x => (m.regType d).any (·.bytes == t.bytes) && m.hasArg x
  | .warp op d args => (m.regType d).isSome && args.length == op.arity && args.all m.hasArg
  | .unpack lo hi x => m.regType lo == some .b16 && m.regType hi == some .b16 && m.hasArg x

def distinctNames (m : PtxModule) (a : Launch) : Bool :=
  (a.buffers.map Buffer.name).Nodup && (m.params.map Prod.snd).Nodup &&
  (m.shared.map Prod.fst).Nodup && (a.scalars.map Prod.fst).Nodup &&
  (m.regs.flatMap fun pair => pair.2.map PtxReg.text).Nodup &&
  (m.code.toList.filterMap fun insn =>
    if let .label name := insn then some name else none).Nodup

def certify (m : PtxModule) (a : Launch) : Bool :=
  0 < m.threads && m.threads ≤ 1024 && 0 < a.blocks && a.blocks < 2^31 &&
  distinctNames m a && abiMatches m a && layout a.buffers &&
  (decodePtx (renderPtx m) == some m && m.code.all (wellFormed m)) &&
  (List.range a.blocks).all (checkGroup m a)

/-- Each PC occurrence is reached by every lane, in order, before return.
    Equality of counts alone would permit distinct static barrier sites. -/
def Invariant {n} (m : PtxModule) (a : Launch) (s : PtxMachine n) : Prop :=
  (∀ i, ∀ e ∈ s.remaining i, Safe m a e) ∧
  ∀ i j, syncs (s.remaining i) = syncs (s.remaining j)

theorem preserved {n} {m : PtxModule} {a : Launch} {s t : PtxMachine n}
    (h : Invariant m a s) (st : Step s t) : Invariant m a t := by
  obtain ⟨safe,uniform⟩ := h
  cases st with
  | localStep i e tail data head localOnly =>
    have eq : syncs tail = syncs (s.remaining i) := by simp [head, syncs, localOnly]
    constructor
    · intro j ev he
      simp only at he
      split at he
      · subst j; apply safe i; rw [head]; exact List.mem_cons_of_mem _ he
      · exact safe j ev he
    · intro j k
      simp only
      split <;> split <;> (try rw [eq]) <;> apply uniform
  | rendezvous pc tails all =>
    constructor
    · intro j ev he
      apply safe j
      rw [all j]
      exact List.mem_cons_of_mem _ he
    · intro j k
      have hjk := uniform j k
      simpa [all, syncs, Event.syncPC] using hjk

/-- If anyone is still active there is an enabled local step or a unanimous
    rendezvous. An early return opposite a pending barrier is impossible. -/
theorem progress {n} {m : PtxModule} {a : Launch} {s : PtxMachine n}
    (h : Invariant m a s) :
    (∀ i, s.active i = false) ∨ ∃ t, Step s t := by
  classical
  by_cases localReady : ∃ i e tail, s.remaining i = e :: tail ∧ e.syncPC = none
  · obtain ⟨i,e,tail,hd,he⟩ := localReady
    exact .inr ⟨_,.localStep i e tail (fun _index => 0) hd he⟩
  have ready : ∀ i, s.remaining i = [] ∨ ∃ pc tail, s.remaining i = .sync pc :: tail := by
    intro i
    cases hd : s.remaining i with
    | nil => exact .inl rfl
    | cons e tail =>
      cases e with
      | sync pc => exact .inr ⟨pc,tail,rfl⟩
      | access | divide | trap | branch => exact False.elim (localReady ⟨i,_,tail,hd,rfl⟩)
  by_cases done : ∀ i, s.remaining i = []
  · exact .inl (by simp [PtxMachine.active, done])
  right
  obtain ⟨i,hi⟩ := Classical.not_forall.mp done
  obtain ⟨pc,tail,hd⟩ := (ready i).resolve_left hi
  refine ⟨_,.rendezvous pc (fun j => (s.remaining j).drop 1) ?_⟩
  intro j
  have eq := h.2 i j
  rcases ready j with hj | ⟨pc',tail',hj⟩
  · simp [hd,hj,syncs,Event.syncPC] at eq
  · simp [hd,hj,syncs,Event.syncPC] at eq
    simp [hj,eq.1]

def work {n} (s : PtxMachine n) : Nat :=
  ((List.finRange n).map fun i => (s.remaining i).length).sum

private theorem sum_decreases {n} (f g : Fin n → Nat) (le : ∀ i, f i ≤ g i)
    (i : Fin n) (lt : f i < g i) (is : List (Fin n)) :
    (is.map f).sum ≤ (is.map g).sum ∧ (i ∈ is → (is.map f).sum < (is.map g).sum) := by
  induction is with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    have := le j
    refine ⟨by omega, ?_⟩
    rintro (rfl | h)
    · omega
    · have := ih.2 h
      omega

/-- Even an adversarial scheduler cannot postpone a barrier forever. -/
theorem work_decreases {n} (hn : 0 < n) {s t : PtxMachine n} (st : Step s t) :
    work t < work s := by
  have decreases : (∀ i, (t.remaining i).length ≤ (s.remaining i).length) ∧
      ∃ i, (t.remaining i).length < (s.remaining i).length := by
    cases st with
    | localStep i e tail data head localOnly =>
      constructor
      · intro j
        simp only
        split
        · subst j; simp [head]
        · exact Nat.le_refl _
      · exact ⟨i,by simp [head]⟩
    | rendezvous pc tails all =>
      exact ⟨by simp [all],⟨0,hn⟩,by simp [all]⟩
  obtain ⟨le,i,lt⟩ := decreases
  exact (sum_decreases _ _ le i lt _).2 (List.mem_finRange i)

inductive Reach {n} (s : PtxMachine n) : PtxMachine n → Prop where
  | initial : Reach s s
  | next {t u} : Reach s t → Step t u → Reach s u

theorem reachable_safe {n} {m : PtxModule} {a : Launch} {s t : PtxMachine n}
    (init : Invariant m a s) (r : Reach s t) : Invariant m a t := by
  induction r with
  | initial => exact init
  | next _ st ih => exact preserved ih st

def initial (m : PtxModule) (a : Launch) (cta : Nat)
    (g : Nat → UInt8) (sh : String → Nat → UInt8) : PtxMachine m.threads :=
  ⟨fun i => (laneTrace m a cta i.val).getD [],g,sh⟩

theorem group_sound {m : PtxModule} {a : Launch} {cta : Nat} (h : checkGroup m a cta)
    (g : Nat → UInt8) (sh : String → Nat → UInt8) :
    (∀ i : Fin m.threads, laneTrace m a cta i.val = some ((initial m a cta g sh).remaining i)) ∧
    Invariant m a (initial m a cta g sh) := by
  unfold checkGroup at h
  split at h
  · contradiction
  rename_i first hf
  have lanes (i : Fin m.threads) :
      laneTrace m a cta i.val = some ((initial m a cta g sh).remaining i) ∧
      syncs ((initial m a cta g sh).remaining i) = syncs first ∧
      ∀ e ∈ (initial m a cta g sh).remaining i, Safe m a e := by
    have hi := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
    unfold checkLane at hi
    cases ht : laneTrace m a cta i.val with
    | none => simp [ht] at hi
    | some es =>
      simp [ht,List.all_eq_true] at hi
      simp only [initial,ht,Option.getD_some]
      exact ⟨trivial,hi.1,fun e he => checkEvent_sound (hi.2 e he)⟩
  exact ⟨fun i => (lanes i).1,fun i => (lanes i).2.2,
    fun i j => (lanes i).2.1.trans (lanes j).2.1.symm⟩

/-- Every lane reaches ret in budget. At every reachable state all pending
    accesses are bounded and permitted, integer divides are trap-free, and
    no scheduling choice can leave a nonempty CTA deadlocked. -/
theorem certify_sound {m : PtxModule} {a : Launch} (ok : certify m a)
    (cta : Nat) (hc : cta < a.blocks) (g : Nat → UInt8) (sh : String → Nat → UInt8) :
    layout a.buffers = true ∧
    (∀ i : Fin m.threads, (tidRange m.threads).contains (BitVec.ofNat 64 i.val) ∧
      laneTrace m a cta i.val = some ((initial m a cta g sh).remaining i)) ∧
    ∀ t, Reach (initial m a cta g sh) t →
      Invariant m a t ∧ ((∀ i, t.active i = false) ∨ ∃ u, Step t u) := by
  simp only [certify, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,hn⟩,_⟩,_⟩,_⟩,_⟩,hl⟩,_⟩,groups⟩ := ok
  obtain ⟨lanes,inv⟩ := group_sound (List.all_eq_true.mp groups cta (List.mem_range.mpr hc)) g sh
  refine ⟨hl,fun i => ⟨tid_in_range i.isLt hn,lanes i⟩,?_⟩
  intro t r
  have ht := reachable_safe inv r
  exact ⟨ht,progress ht⟩

/-- Text-facing checker. Returning the decoded entry allows consumers to
    use the exact checked launch dimensions and canonical bytes. -/
def certifyText (text : String) (a : Launch) : Option PtxModule := do
  let m ← decodePtx text
  guard (certify m a)
  return m

theorem certifyText_sound {text : String} {a : Launch} {m : PtxModule}
    (ok : certifyText text a = some m) :
    renderPtx m = text ∧ certify m a = true := by
  simp [certifyText, guard, Option.bind_eq_some_iff] at ok
  grind [decode_exact]

end MallowCert.Ptx
