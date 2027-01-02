import MallowCert.Core.Guard
import MallowCert.Spirv.Object

/-! A serial launch guard. The loader fixes a pool of non-aliasing byte
ranges and checks each kernel against its actual SPP1, SPC1 and SPIR-V
bytes. Calls supply neither descriptors nor permissions. The trusted driver
performs a synchronous scrub on done, and honors the barrier bit *before*
dispatch. The history is ghost state, never consulted by the guard. -/
namespace MallowCert.Core.Guard.Gpu

open MallowCert.Spirv

abbrev PassId := Nat
abbrev Page := Nat

inductive Role where
  | Free | Dirty | Clear | Ready
  deriving DecidableEq, BEq

structure Slot where
  base : Nat
  length : Nat
  deriving Inhabited

structure BufferEntry extends Slot where
  ownerPage : Option Page := none
  role : Role := .Free
  lastWriter : Option PassId := none

structure KernelPolicy where
  policyBytes : ByteArray
  cert : ByteArray
  object : ByteArray
  slots : List Nat
  alignment : Nat
  maxWorkBudget : Nat

/-- The empty fallback is unreachable in a checked table. -/
def KernelPolicy.policy (k : KernelPolicy) : Policy :=
  match decodePolicy k.policyBytes with
  | .ok p => p
  | .error _ => ⟨[],0,[],[],⟨[],[]⟩⟩

def KernelPolicy.slot (k : KernelPolicy) (i : Nat) := k.slots[i]?.getD 0
def KernelPolicy.binding (k : KernelPolicy) (i : Nat) := k.policy.buffers[i]?.getD default
def KernelPolicy.indices (k : KernelPolicy) := List.range k.policy.buffers.length

structure GpuLaunchGuard where
  poolStart : Nat
  poolEnd : Nat
  pool : List Slot
  passes : List KernelPolicy

def GpuLaunchGuard.slot (g : GpuLaunchGuard) (i : Nat) := g.pool[i]?.getD default
def Slot.apart (a b : Slot) := a.base + a.length ≤ b.base ∨ b.base + b.length ≤ a.base

instance (a b : Slot) : Decidable (a.apart b) := by unfold Slot.apart; infer_instance

def PoolOK (g : GpuLaunchGuard) : Prop :=
  g.poolEnd < 2^64 ∧ ∀ i ∈ List.range g.pool.length,
    g.poolStart ≤ (g.slot i).base ∧ (g.slot i).base + (g.slot i).length ≤ g.poolEnd ∧
    ∀ j ∈ List.range g.pool.length, i ≠ j → (g.slot i).apart (g.slot j)

instance (g) : Decidable (PoolOK g) := by unfold PoolOK; infer_instance

def KernelPolicy.count (k : KernelPolicy) (g : GpuLaunchGuard) (i : Nat) :=
  (g.slot (k.slot i)).length / (k.binding i).stride

/-- atLeast is a binding index. Descriptor lengths are counts of complete
    elements, so cross-binding comparisons can have different strides. -/
def LayoutOK (g : GpuLaunchGuard) (k : KernelPolicy) : Prop :=
  -- This loader only binds storage descriptors. Never install a pass
  -- that requires an additional uniform block or scalar launch facts.
  (k.policy.scalars.fields = [] ∧ k.policy.scalars.bounds = []) ∧
  k.slots.length = k.policy.buffers.length ∧ 0 < k.policy.threads ∧
  0 < k.alignment ∧ k.alignment % 4 = 0 ∧
  (∀ n ∈ k.policy.shared, n*4 < 2^64) ∧
  ∀ i ∈ k.indices, k.slot i < g.pool.length ∧
    (g.slot (k.slot i)).base % k.alignment = 0 ∧
    0 < (k.binding i).stride ∧ k.count g i * (k.binding i).stride = (g.slot (k.slot i)).length ∧
    k.count g i < 2^32 ∧ k.count g (k.binding i).atLeast ≤ k.count g i ∧
    ∀ j ∈ k.indices, i ≠ j → (k.binding i).writable = true → k.slot i ≠ k.slot j

instance (g k) : Decidable (LayoutOK g k) := by unfold LayoutOK; infer_instance

def KernelPolicy.checked (k : KernelPolicy) :=
  match checkSpirvObject k.policyBytes k.cert k.object with
  | .ok () => true
  | .error _ => false

def checkGuard (g : GpuLaunchGuard) := decide (PoolOK g) &&
  g.passes.all fun k => k.checked && decide (LayoutOK g k)

structure LaunchRecord where
  pass : PassId
  kernel : KernelPolicy
  bases : Nat → Nat
  lengths : Nat → Nat
  firstGroup : Nat
  groups : Nat
  barrier : Bool

def LaunchRecord.writes (r : LaunchRecord) (slot : Nat) : Bool :=
  r.kernel.indices.any fun i => r.kernel.slot i == slot && (r.kernel.binding i).writable

/-- Newest first. The record that inserted the most recent barrier
    still counts because its own writes follow that barrier. -/
def pending : List LaunchRecord → List LaunchRecord
  | [] => []
  | r :: rs => r :: (if r.barrier then [] else pending rs)

structure State where
  buffers : Nat → BufferEntry
  history : List LaunchRecord := []

def initial (g : GpuLaunchGuard) : State := { buffers := fun i => { toSlot := g.slot i } }

inductive Call where
  | openPage (page : Page) (slot : Nat)
  | closePage (page : Page)
  | upload (page : Page) (slot bytes : Nat)
  | launch (pass : PassId) (page : Page) (firstGroup groups commands : Nat)
  | done

def Allowed (s : State) (k : KernelPolicy) (page : Page) : Prop :=
  ∀ i ∈ k.indices,
    (s.buffers (k.slot i)).ownerPage = some page ∨
    ((s.buffers (k.slot i)).ownerPage = none ∧ (k.binding i).writable = false ∧
      (s.buffers (k.slot i)).role = .Clear)

instance (s k page) : Decidable (Allowed s k page) := by unfold Allowed; infer_instance

def Budget (k : KernelPolicy) (first groups commands : Nat) : Prop :=
  0 < groups ∧ 0 < commands ∧ first + groups < 2^32 ∧
  (first + groups) * k.policy.threads ≤ 2^32 ∧
  groups * k.policy.threads * commands ≤ k.maxWorkBudget

instance (k first groups commands) : Decidable (Budget k first groups commands) := by
  unfold Budget; infer_instance

def issue (g : GpuLaunchGuard) (s : State) : Call → Option LaunchRecord
  | .launch pass page first groups commands => do
    let k ← g.passes[pass]?
    guard (Allowed s k page ∧ Budget k first groups commands)
    return ⟨pass,k,fun i => (g.slot (k.slot i)).base,k.count g,first,groups,
      k.indices.any fun i => (s.buffers (k.slot i)).lastWriter.isSome⟩
  | _ => none

def manage (g : GpuLaunchGuard) (i : Nat) (b : BufferEntry) : Call → BufferEntry
  | .openPage p j =>
    if i = j ∧ i < g.pool.length ∧ b.role = .Clear ∧ b.ownerPage = none then
      { b with ownerPage := some p }
    else b
  | .closePage p =>
    if b.ownerPage = some p then { b with ownerPage := none, role := .Dirty } else b
  | .upload p j n =>
    if i = j ∧ i < g.pool.length ∧ b.ownerPage = some p ∧ n ≤ b.length then
      { b with role := .Ready }
    else b
  | .done =>
    if b.ownerPage = none then { b with role := .Clear } else b
  | .launch .. => b

def dispatch (r : LaunchRecord) (i : Nat) (b : BufferEntry) : BufferEntry :=
  if r.writes i then { b with lastWriter := some r.pass, role := .Ready }
  else if r.barrier then { b with lastWriter := none } else b

def step (g : GpuLaunchGuard) (s : State) (c : Call) : State :=
  match issue g s c with
  | some r => ⟨fun i => dispatch r i (s.buffers i),r :: s.history⟩
  | none => { buffers := fun i => manage g i (s.buffers i) c, history := s.history }

def run (g : GpuLaunchGuard) (trace : List Call) := trace.foldl (step g) (initial g)

def Inv (g : GpuLaunchGuard) (s : State) :=
  ∀ i, (s.buffers i).toSlot = g.slot i ∧
    (s.buffers i).lastWriter = ((pending s.history).find? (·.writes i)).map (·.pass)

theorem preserved (g s) (hi : Inv g s) (c) :
    Inv g (step g s c) ∧ s.history <:+ (step g s c).history := by
  unfold step
  split
  · rename_i r _
    refine ⟨fun i => ?_, List.suffix_cons _ _⟩
    obtain ⟨fixed,last⟩ := hi i
    cases hw : r.writes i <;> cases hb : r.barrier <;>
      simp [dispatch, pending, hw, hb, fixed, last]
  · refine ⟨fun i => ?_, List.suffix_refl _⟩
    obtain ⟨fixed,last⟩ := hi i
    cases c <;> simp only [manage] <;> first | exact ⟨fixed,last⟩ | split <;> exact ⟨fixed,last⟩

/-- All new assignments require a previously unowned, cleared slot.
    Closing dirties every slot of the closing page before it can be reused. -/
def Lifecycle (s : State) (c : Call) (t : State) :=
  (∀ i p, (s.buffers i).ownerPage ≠ some p → (t.buffers i).ownerPage = some p →
    (s.buffers i).ownerPage = none ∧ (s.buffers i).role = .Clear) ∧
  (∀ p, c = .closePage p → ∀ i, (s.buffers i).ownerPage = some p →
    (t.buffers i).ownerPage = none ∧ (t.buffers i).role = .Dirty)

theorem lifecycle (g s c) : Lifecycle s c (step g s c) := by
  constructor
  · intro i p different
    unfold step
    split
    · simp only [dispatch]; split <;> first | split <;> simp [different] | simp [different]
    · cases c <;> simp only [manage] <;> try split
      all_goals simp_all
      rename_i openSlot
      rcases openSlot with ⟨rfl,_,h,h'⟩
      exact fun _ => ⟨h',h⟩
  · rintro p rfl i h
    simp [step,issue,manage,h]

/-- Even region IDs denote descriptors. Odd IDs denote private workgroup
    arrays, each with its own address space, starting at offset zero. -/
def LaunchRecord.launch (r : LaunchRecord) (group : Nat) : Launch :=
  let base := fun id : Nat => if id%2 = 0 then BitVec.ofNat 64 (r.bases (id/2)) else 0
  { group, lengths := r.lengths, words := fun _ => 0, base,
    regions := fun id =>
      let i := id/2
      if id%2 = 0 then
        some ⟨base id, r.lengths i * (r.kernel.binding i).stride, (r.kernel.binding i).writable, false⟩
      else some ⟨base id, (r.kernel.policy.shared[i]?.getD 0)*4, true, false⟩ }

def Bound (g : GpuLaunchGuard) (s : State) (r : LaunchRecord) : Prop :=
  ∀ i ∈ r.kernel.indices,
    let b := s.buffers (r.kernel.slot i)
    b.toSlot = g.slot (r.kernel.slot i) ∧
    r.bases i = b.base ∧ r.lengths i * (r.kernel.binding i).stride = b.length ∧
    g.poolStart ≤ b.base ∧ b.base + b.length ≤ g.poolEnd ∧ b.base % r.kernel.alignment = 0 ∧
    ∀ j ∈ r.kernel.indices, i ≠ j → (r.kernel.binding i).writable = true →
      b.toSlot.apart (s.buffers (r.kernel.slot j)).toSlot

def Ordered (s : State) (r : LaunchRecord) :=
  ∀ prior ∈ pending s.history, ∀ i ∈ r.kernel.indices,
    prior.writes (r.kernel.slot i) → r.barrier = true

def DispatchSafe (r : LaunchRecord) :=
  ∀ group, r.firstGroup ≤ group → group < r.firstGroup + r.groups →
    Conforms r.kernel.policy (r.launch group) ∧
      ∀ u, u.lane < r.kernel.policy.threads → FitsGrid r.kernel.policy (r.launch group) u

/-- The pass index selects the same bytes whose certificate was checked.
    Writable bindings are conservatively treated as potential readers. -/
structure RecordSafe (g : GpuLaunchGuard) (s : State) (c : Call) (r : LaunchRecord) : Prop where
  selected : g.passes[r.pass]? = some r.kernel
  certified : checkSpirvObject r.kernel.policyBytes r.kernel.cert r.kernel.object = .ok ()
  decoded : decodePolicy r.kernel.policyBytes = .ok r.kernel.policy
  layout : LayoutOK g r.kernel
  descriptors : Bound g s r
  conforms : DispatchSafe r
  barrier : Ordered s r
  caller : ∃ page commands, c = .launch r.pass page r.firstGroup r.groups commands ∧
    Allowed s r.kernel page ∧ Budget r.kernel r.firstGroup r.groups commands

theorem conforming {g : GpuLaunchGuard} {r : LaunchRecord} {commands}
    (pool : PoolOK g) (layout : LayoutOK g r.kernel)
    (base : r.bases = fun i => (g.slot (r.kernel.slot i)).base)
    (lengths : r.lengths = r.kernel.count g)
    (budget : Budget r.kernel r.firstGroup r.groups commands) : DispatchSafe r := by
  obtain ⟨⟨fields,bounds⟩,_,_,_,_,arrays,bindings⟩ := layout
  obtain ⟨_,_,limit,lanes,_⟩ := budget
  intro group _ hg
  refine ⟨⟨Nat.lt_trans hg limit,?_,?_,?_⟩,?_⟩
  · exact ⟨by simp [fields],by simp [bounds]⟩
  · intro i b lookup
    have e : r.kernel.binding i = b := by simp [KernelPolicy.binding,lookup]
    have mem : i ∈ r.kernel.indices := List.mem_range.mpr (List.getElem?_eq_some_iff.mp lookup).choose
    obtain ⟨slot,_,_,bytes,small,dep,_⟩ := bindings i mem
    rw [e] at bytes dep
    have fits := Nat.lt_of_le_of_lt (pool.2 _ (List.mem_range.mpr slot)).2.1 pool.1
    simp only [Grant,Option.some.injEq,exists_eq_left',LaunchRecord.launch,region, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
      show 2*i%2 = 0 by omega, show 2*i/2 = i by omega, lengths, base, e]
    refine ⟨small,dep,Nat.le_refl _,Nat.le_refl _,?_,id⟩
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),bytes]
    exact fits
  · intro i n lookup
    have bound := arrays n (List.mem_of_getElem? lookup)
    simp only [Grant,Option.some.injEq,exists_eq_left',LaunchRecord.launch,region, ↓reduceIte, show (2*i+1)%2 ≠ 0 by omega,
      show (2*i+1)/2 = i by omega,lookup, Option.getD_some]
    exact ⟨Nat.le_refl _,Nat.le_refl _,by simpa using bound,fun _ => trivial⟩
  · intro u hu
    refine ⟨hu,?_⟩
    have h := Nat.mul_le_mul_right r.kernel.policy.threads hg
    rw [Nat.succ_mul] at h
    change group * r.kernel.policy.threads + u.lane < 2^32
    omega

theorem record_safe {g s c r} (ok : checkGuard g = true) (hi : Inv g s)
    (issued : issue g s c = some r) : RecordSafe g s c r := by
  cases c <;> simp only [issue,bind,guard,Option.bind_eq_some_iff] at issued <;> try contradiction
  case launch pass page first groups commands =>
    obtain ⟨k,selected,_,test,issued⟩ := issued
    split at test <;> try contradiction
    rename_i allowed
    cases Option.some.inj issued
    simp only [checkGuard,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    obtain ⟨good,layout⟩ := ok.2 k (List.mem_of_getElem? selected)
    have checked : checkSpirvObject k.policyBytes k.cert k.object = .ok () := by
      unfold KernelPolicy.checked at good
      split at good <;> first | contradiction | assumption
    obtain ⟨p,_,decoded,_⟩ := spirv_checkObject_races checked
    refine ⟨selected,checked,by simp [KernelPolicy.policy,decoded],layout,?_,
      conforming ok.1 layout rfl rfl allowed.2,?_,page,commands,rfl,allowed⟩
    · intro i mem
      have bindings := layout.2.2.2.2.2.2
      obtain ⟨slot,aligned,_,size,_,_,sep⟩ := bindings i mem
      obtain ⟨lo,hi',apart⟩ := ok.1.2 _ (List.mem_range.mpr slot)
      dsimp only
      rw [(hi _).1]
      refine ⟨rfl,rfl,size,lo,hi',aligned,?_⟩
      intro j mj diff wr
      rw [(hi _).1]
      exact apart _ (List.mem_range.mpr (bindings j mj).1) (sep j mj diff wr)
    · intro prior hp i mi hw
      apply List.any_eq_true.mpr
      refine ⟨i,mi,?_⟩
      rw [(hi _).2,Option.isSome_map]
      exact List.find?_isSome.mpr ⟨prior,hp,hw⟩

/-- Choose any prefix of an arbitrary call stream and any next call.
    Each issued record has true descriptors, a conforming non-wrapping
    grid, page authority, the required barrier and a bounded work product.
    Lifecycle holds on every transition, including failed requests. -/
theorem gpu_launch_guard_trace_safe (g : GpuLaunchGuard) (ok : checkGuard g = true)
    (trace : List Call) (c : Call) :
    let s := run g trace
    Inv g s ∧ Lifecycle s c (step g s c) ∧
      (∀ r, issue g s c = some r → RecordSafe g s c r) ∧
      ∀ tail, s.history <:+ (run g (trace ++ tail)).history := by
  have safe := Trace.guard_trace_safe (step g) (Inv g) (fun a b => a.history <:+ b.history)
    (fun _ => List.suffix_refl _) (fun a b => a.trans b) (preserved g)
  have hi : Inv g (run g trace) := (safe (initial g) (fun _ => ⟨rfl,rfl⟩) trace).1
  refine ⟨hi,lifecycle _ _ _,fun _ => record_safe ok hi,fun tail => ?_⟩
  simp only [run,List.foldl_append]
  exact (safe _ hi tail).2

end MallowCert.Core.Guard.Gpu
