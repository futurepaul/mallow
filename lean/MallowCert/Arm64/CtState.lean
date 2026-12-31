import MallowCert.Arm64.State

namespace MallowCert.Arm64.Ct
open Core

/-! Low equivalence for two runs of a leaf. Stack byte identities are positive
    distances below entry SP. Popping the frame does not erase the history.
    Track the original bases of pointer grants so a secret output store cannot
    be confused with a spill through an alias of SP. -/
structure Flow where
  xs : List R := []
  vs : List Arm64VReg := []
  flags : FlowLevel := .pub
  changed : List R := []
  literals : List R := []
  depth : Nat := 0
  dirty : List Nat := []
  heap : FlowLevel := .pub
  deriving DecidableEq

def level (b : Bool) : FlowLevel := if b then .priv else .pub

def Flow.x (a : Flow) (r : R) := level (r != .xzr && r != .sp && a.xs.contains r)
def Flow.v (a : Flow) (r : Arm64VReg) := level (a.vs.contains r)

private def mark {α} [DecidableEq α] (xs : List α) (d : α) (l : FlowLevel) :=
  (if l == .priv then [d] else []) ++ xs.filter (· != d)

def Flow.putX (a : Flow) (d : R) (l : FlowLevel) : Flow :=
  {a with
    xs := mark a.xs d l
    changed := if d ∈ a.changed then a.changed else d :: a.changed
    literals := a.literals.filter (· != d)}

/-- Only the zero register and tracked literal writes discharge erasure
    obligations. An arbitrary public input is not a wipe. -/
def Flow.literal (a : Flow) (r : R) := r == .xzr || a.literals.contains r

def Flow.putV (a : Flow) (d : Arm64VReg) (l : FlowLevel) : Flow :=
  {a with vs := mark a.vs d l}

def Flow.setF (a : Flow) (l : FlowLevel) := {a with flags := l}

/-- Bits 0..30 label x0..x30, 32..63 label v0..v31. For pointer or slice
    base arguments the bit marks the contents, keeping the pointer public.
    Uncertain aliasing conservatively joins all non-frame memory. Bit 31 and bits
    above 63 mark caller-stack memory with the same conservative treatment. -/
def initial (p : Arm64Policy) : Flow :=
  let bases := (handles p.slices p.ptrs).map Prod.fst
  { xs := regs.filter fun r => p.privMask.testBit r.code.toNat && !bases.contains (.reg r)
    vs := vecRegs.filter fun r => p.privMask.testBit (32+r.code.toNat)
    heap := level (p.privMask.testBit 31 || p.privMask ≥ 2^64 || bases.any fun
      | .reg r => p.privMask.testBit r.code.toNat
      | .stack _ => true) }

def zeroizeSpills (a : Flow) := a.dirty.isEmpty

structure Low (im : Image) (e : State) (a : Flow) (s t : State) : Prop where
  sp : s.sp = t.sp
  depth : s.sp.toNat + a.depth = e.sp.toNat
  x : ∀ r, a.x r = .pub → s.read r = t.read r
  orig : ∀ r, r ≠ .sp → r ∉ a.changed → s.read r = e.read r
  v : ∀ r, a.v r = .pub → s.v r = t.v r
  flags : a.flags = .pub → s.nzcv = t.nzcv
  init : s.initialized = t.initialized
  mem : ∀ j, (a.heap = .pub ∨ im.stackLo ≤ j ∧ j < e.sp.toNat) →
    e.sp.toNat - j ∉ a.dirty → s.bytes j = t.bytes j

variable {im : Image} {p : Arm64Policy} {e s t : State} {a : Flow}

theorem Low.atPc (h : Low im e a s t) (i j : Nat) : Low im e a {s with pc := i} {t with pc := j} :=
  {h with}

private theorem mark_other {α} [DecidableEq α] (xs : List α) {d r : α} (l : FlowLevel) (ne : r ≠ d) :
    (mark xs d l).contains r = xs.contains r := by
  cases l <;> simp [mark, List.contains_eq_mem,ne]

theorem Low.putX (h : Low im e a s t) {d : R} (nd : d ≠ .sp) {l : FlowLevel} {u v : X}
    (eq : l = .pub → u = v) : Low im e (a.putX d l) (s.put d u) (t.put d v) := by
  have keep (r : R) (ne : r ≠ d) : (a.putX d l).x r = a.x r := by
    simp only [Flow.putX,Flow.x,mark_other _ _ ne]
  have read (s : State) (x : X) (r : R) (ne : r ≠ d) : (s.put d x).read r = s.read r := by
    by_cases hz : d = .xzr <;> simp [State.put,nd,State.read,ne,hz]
  have wrote : d ∈ (a.putX d l).changed := by simp [Flow.putX]; split <;> simp_all
  have old (r : R) (hr : r ∉ (a.putX d l).changed) : r ∉ a.changed := by
    simp only [Flow.putX] at hr; split at hr <;> simp_all
  have base : (s.put d u).sp = s.sp ∧ (t.put d v).sp = t.sp ∧
      (s.put d u).bytes = s.bytes ∧ (t.put d v).bytes = t.bytes ∧
      (s.put d u).initialized = s.initialized ∧ (t.put d v).initialized = t.initialized ∧
      (s.put d u).v = s.v ∧ (t.put d v).v = t.v ∧
      (s.put d u).nzcv = s.nzcv ∧ (t.put d v).nzcv = t.nzcv := by
    simp [State.put,nd]; split <;> simp
  refine ⟨by simp [base,h.sp],by simp [base,Flow.putX,h.depth],?_,?_,by simpa only [base] using! h.v,
    by simpa only [base] using! h.flags,by simp [base,h.init],by simpa only [base] using! h.mem⟩
  · intro r hr
    by_cases ne : r = d
    · subst r
      by_cases hz : d = .xzr
      · simp [hz, State.read]
      have hl : l = .pub := by
        cases l <;> simp [Flow.putX, Flow.x, mark, nd, hz, level] at hr ⊢
      simp [State.read,State.put,nd,hz,eq hl]
    rw [read _ _ _ ne, read _ _ _ ne]
    exact h.x r ((keep _ ne) ▸ hr)
  · intro r nr hr
    rw [read _ _ _ (by rintro rfl; contradiction)]
    exact h.orig r nr (old _ hr)

theorem Low.putV (h : Low im e a s t) {d : Arm64VReg} {l : FlowLevel} {u v : Q}
    (eq : l = .pub → u = v) : Low im e (a.putV d l) (s.putV d u) (t.putV d v) := by
  refine {h with v := ?_}
  intro r hr
  by_cases ne : r = d
  · subst r
    cases l <;> simp [State.putV, Flow.putV, Flow.v, mark,level] at hr ⊢
    exact eq rfl
  simp only [Flow.putV,Flow.v,mark_other _ _ ne] at hr
  simpa [State.putV, ne] using h.v r hr

theorem Low.setF (h : Low im e a s t) {l : FlowLevel} {f g : NZCV}
    (eq : l = .pub → f = g) :
    Low im e (a.setF l) {s with nzcv := f} {t with nzcv := g} := {h with flags := eq}

theorem Low.clean (h : Low im e a s t) (ok : zeroizeSpills a = true) :
    ∀ j, im.stackLo ≤ j → j < e.sp.toNat → s.bytes j = t.bytes j := by
  intro j lo hi
  exact h.mem j (.inr ⟨lo,hi⟩) (by simp [List.isEmpty_iff.mp ok])

end MallowCert.Arm64.Ct
