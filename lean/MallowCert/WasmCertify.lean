import MallowCert.WasmMachine
import MallowCert.Domain

namespace MallowCert.Wasm

inductive Control where
  | block | loop | thenArm | elseArm
  deriving DecidableEq, BEq

structure Types where
  stack : List WasmValType := []
  -- Only an unmodified local.get can supply a handle to a direct call.
  origins : List (Option Nat) := []
  labels : List Control := []
  dead : Bool := false
  closed : Bool := false
  entered : Bool := false
  initialized : Nat := 0
  leaving : Bool := false

def Types.effect (t : Types) (pop push : List WasmValType) : Option Types := do
  guard (t.stack.take pop.length == pop)
  return { t with stack := push ++ t.stack.drop pop.length,
                  origins := List.replicate push.length none ++ t.origins.drop pop.length }

def Region.protects (i : Nat) : Region → Bool
  | .slice b n _ => i == b || i == n
  | .ptr b _ => i == b
  | .frame _ | .static _ _ => false

def grantOK (p : Policy) (c : Contract) (g : Grant) : Bool :=
  let param := fun k => c.sig.args[k]? == some WasmValType.i32
  match g.region with
  | .slice b n scale => param b && param n && n == b+1 && scale > 0 && scale < 2^32
  | .ptr b n => param b && n > 0 && n < 2^32
  | .frame n => n == c.frame && n > 0
  | .static b n => b+n ≤ p.floor && n > 0 &&
      (!g.writable || p.segments.all fun d => b+n ≤ d.addr || d.addr+d.bytes.length ≤ b)

/-- Substitute actual ABI locals for formal handle components. Scratch
    frames are allocated by the callee's own checked prologue. -/
def callGrant (args : List (Option Nat)) (g : Grant) : Option Grant := do
  let localAt := fun i => args[i]?.join
  match g.region with
  | .slice base len stride => return ⟨.slice (← localAt base) (← localAt len) stride, g.writable⟩
  | .ptr base size => return ⟨.ptr (← localAt base) size, g.writable⟩
  | .static .. | .frame .. => return g

def delegated (caller : Contract) (g : Grant) : Bool :=
  match g.region with
  | .frame _ => true
  | _ => caller.grants.any fun a => decide (a.region = g.region) && (!g.writable || a.writable)

def callOK (caller callee : Contract) (origins : List (Option Nat)) : Bool :=
  let args := (origins.take callee.sig.args.length).reverse
  match callee.grants.mapM (callGrant args) with
  | none => false
  | some grants =>
    grants.all (delegated caller) && decide (grants.Pairwise fun a b =>
      a.region ≠ b.region ∨ (a.writable = false ∧ b.writable = false))

/-- After ABI substitution, a call cannot introduce new non-frame regions,
    upgrade read-only authority, or pass a writable region twice. -/
theorem callOK_sound {caller callee origins} (ok : callOK caller callee origins = true) :
    ∃ grants, callee.grants.mapM (callGrant (origins.take callee.sig.args.length).reverse) =
      some grants ∧
      (∀ g ∈ grants, (∃ n, g.region = .frame n) ∨
        ∃ a ∈ caller.grants, a.region = g.region ∧ (g.writable = true → a.writable = true)) ∧
      grants.Pairwise (fun a b => a.region ≠ b.region ∨ (a.writable = false ∧ b.writable = false)) := by
  simp only [callOK] at ok
  split at ok
  · contradiction
  next grants h =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    refine ⟨grants, h, ?_, ok.2⟩
    intro g hg
    have auth := ok.1 g hg
    unfold delegated at auth
    split at auth
    · exact .inl ⟨_, by assumption⟩
    · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
        Bool.not_eq_true'] at auth
      obtain ⟨a, ha, r, w⟩ := auth
      exact .inr ⟨a, ha, r, fun hw => w.resolve_left (by simp [hw])⟩

/-- Two distinct caller grants are physically disjoint whenever either
    one is writable. Pairwise in MemWF is independent of argument order. -/
theorem MemWF.distinct {s p c} (wf : MemWF p c s) {a b : Grant}
    (ha : a ∈ c.grants) (hb : b ∈ c.grants) (ne : a ≠ b)
    (writable : a.writable = true ∨ b.writable = true) :
    (a.region.span s).disjoint (b.region.span s) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have sep := List.pairwise_iff_getElem.mp wf.separate
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · rcases sep i j hi hj lt with ro | ok
    · simp [ro.1, ro.2] at writable
    · exact ok
  · subst j; exact False.elim (ne rfl)
  · rcases sep j i hj hi gt with ro | ok
    · simp [ro.1, ro.2] at writable
    · exact Or.symm ok

def externalGrant (g : Grant) : Bool :=
  match g.region with | .frame _ => false | _ => true

structure DelegatedSpan (p : Policy) (caller : Contract) (s : WasmMachine)
    (r : Span) (writable : Bool) : Prop where
  bounds : r.base + r.len ≤ s.mem.size
  belowStack : r.base + r.len ≤ p.floor
  protectedData : writable → ∀ d ∈ p.segments, r.disjoint ⟨d.addr, d.bytes.length⟩
  source : ∃ a ∈ caller.grants, externalGrant a ∧ a.region.span s = r ∧ (writable → a.writable)

/-- Physical interpretation of the substituted ABI. The callee allocates
    its own frame separately. Read-only duplicates need no disjointness. -/
theorem callOK_physical {p caller callee origins s}
    (ok : callOK caller callee origins = true) (wf : MemWF p caller s) :
    ∃ gs, callee.grants.mapM (callGrant (origins.take callee.sig.args.length).reverse) = some gs ∧
      (∀ g ∈ gs, externalGrant g = true →
        DelegatedSpan p caller s (g.region.span s) g.writable) ∧
      gs.Pairwise (fun a b => externalGrant a → externalGrant b → a.writable ∨ b.writable →
        (a.region.span s).disjoint (b.region.span s)) := by
  obtain ⟨gs, sub, auth, sep⟩ := callOK_sound ok
  have source : ∀ g ∈ gs, externalGrant g →
      ∃ a ∈ caller.grants, a.region = g.region ∧ (g.writable → a.writable) := by
    intro g hg ext
    rcases auth g hg with ⟨n, e⟩ | h
    · simp [externalGrant, e] at ext
    · exact h
  refine ⟨gs, sub, ?_, sep.imp_of_mem ?_⟩
  · intro g hg ext
    obtain ⟨a, ha, e, w⟩ := source g hg ext
    rw [← e]
    refine ⟨wf.bounds a ha, ?_, fun hw => wf.protectedData a ha (w hw), a, ha, by simpa [externalGrant,e] using ext, rfl, w⟩
    have floor := wf.stack a ha
    rw [e] at floor ⊢
    rcases g with ⟨r,wr⟩
    cases r <;> first | exact floor | contradiction
  · intro g h hg hh diff eg eh writable
    obtain ⟨a, ha, ea, wa⟩ := source g hg eg
    obtain ⟨b, hb, eb, wb⟩ := source h hh eh
    rcases diff with ne | ro
    · rw [← ea, ← eb]
      exact wf.distinct ha hb (fun h => ne (ea.symm.trans ((congrArg Grant.region h).trans eb))) (writable.imp wa wb)
    · simp [ro.1, ro.2] at writable

/-- If the actual arguments carry the values of the recorded local.get
    origins, substitution computes exactly the spans seen in the callee. -/
theorem callGrant_span {args : List (Option Nat)} {caller callee : WasmMachine} {g a}
    (sub : callGrant args g = some a) (ext : externalGrant g)
    (actual : ∀ i k, args[i]?.join = some k → callee.localBits i = caller.localBits k) :
    g.region.span callee = a.region.span caller ∧ g.writable = a.writable ∧ externalGrant a := by
  rcases g with ⟨r,w⟩
  cases r with
  | frame n => contradiction
  | static b n =>
    simp [callGrant] at sub
    subst a; exact ⟨rfl, rfl, rfl⟩
  | ptr b n =>
    cases h : args[b]?.join <;> simp [callGrant, h] at sub
    subst a; simp [externalGrant, Region.span, actual _ _ h]
  | slice b n stride =>
    cases h : args[b]?.join <;> simp [callGrant, h] at sub
    cases k : args[n]?.join <;> simp [k] at sub
    subst a; simp [externalGrant, Region.span, actual _ _ h, actual _ _ k]

/-- The physical authority visible on entry, before the callee's own frame. -/
def authority (s : WasmMachine) (g : Grant) : Option (Span × Bool) :=
  if externalGrant g then some (g.region.span s, g.writable) else none

private theorem substitution_authority {args : List (Option Nat)} {s dst : WasmMachine}
    {gs translated : List Grant}
    (sub : gs.mapM (callGrant args) = some translated)
    (actual : ∀ i k, args[i]?.join = some k → dst.localBits i = s.localBits k) :
    gs.filterMap (authority dst) = translated.filterMap (authority s) := by
  induction gs generalizing translated with
  | nil => simp at sub; subst translated; rfl
  | cons g gs ih =>
    rw [List.mapM_cons] at sub
    cases hg : callGrant args g <;> simp [hg] at sub
    next a =>
      cases hs : gs.mapM (callGrant args) <;> simp [hs] at sub
      subst translated
      have same : authority dst g = authority s a := by
        by_cases ext : externalGrant g = true
        · obtain ⟨e,w,ea⟩ := callGrant_span hg ext actual
          simp [authority, ext, ea, e, w]
        · rcases g with ⟨r,w⟩
          cases r <;> simp [externalGrant] at ext
          simp [callGrant] at hg
          subst a; rfl
      simp only [List.filterMap_cons, same, ih hs]

def viewSpan (base stride lo hi : Nat) : Span :=
  ⟨base + lo*stride, (hi-lo)*stride⟩

theorem viewSpan_end {base stride lo hi : Nat} (h : lo ≤ hi) :
    (viewSpan base stride lo hi).base + (viewSpan base stride lo hi).len = base + hi*stride := by
  simp only [viewSpan, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le h]

/-- The guard compares unscaled indices. Scaling both intervals by the
    grant stride preserves containment and either separation order. -/
theorem validViews_sound {len lo hi lo' hi' : Nat} (base stride : Nat)
    (ok : validViews len lo hi lo' hi' = true) :
    let a := viewSpan base stride lo hi
    let b := viewSpan base stride lo' hi'
    let parent : Span := ⟨base, len*stride⟩
    parent.permits a.base a.len ∧ parent.permits b.base b.len ∧ a.disjoint b := by
  simp only [validViews, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨h, upper⟩, h'⟩, upper'⟩, sep⟩ := ok
  simp only [Span.permits, Span.disjoint, viewSpan_end h, viewSpan_end h',
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.mul_le_mul_right _ upper) _⟩,
    ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.mul_le_mul_right _ upper') _⟩,
    sep.imp (fun le => Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)
      (fun le => Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)⟩

/-- Deliberately stricter than the Wasm validation algorithm. Blocks are
    void at stack height zero. Dead tails can only close a control frame. -/
private def bodyEffect (p : Policy) (c : Contract) (f : Func) (t : Types) (i : WasmInsn) : Option Types := do
  let ret := f.sig.result.toList
  let types := f.sig.args ++ f.locals
  let terminal := { t with stack := [], origins := [], dead := true, leaving := false }
  match i with
  | .block | .loop | .ifThen =>
    guard (t.stack == (if i == .ifThen then [.i32] else []))
    let label := if i == .ifThen then Control.thenArm else if i == .block then .block else .loop
    return { t with stack := [], origins := [], labels := label :: t.labels }
  | .otherwise =>
    guard (t.stack.isEmpty && t.labels.head? == some .thenArm)
    return { t with dead := false, origins := [], labels := .elseArm :: t.labels.tail }
  | .end =>
    if t.labels.isEmpty then
      guard (t.dead || (c.frame == 0 && t.stack == ret))
      return { t with closed := true }
    guard t.stack.isEmpty
    return { t with labels := t.labels.tail, dead := false, origins := [] }
  | .br n | .brIf n =>
    guard (n < t.labels.length)
    if i = .br n then
      guard t.stack.isEmpty
      return terminal
    guard (t.stack == [.i32])
    return { t with stack := [], origins := [] }
  | .brTable ds d =>
    guard (ds.length ≤ 4096 && t.stack == [.i32] && d < t.labels.length && ds.all (· < t.labels.length))
    return terminal
  | .ret =>
    guard (t.stack == ret && (c.frame == 0 || t.leaving))
    return terminal
  | .unreachable => return terminal
  | .call k =>
    let callee ← p.funcs[k]?
    guard (callOK c callee t.origins)
    t.effect callee.sig.args.reverse callee.sig.result.toList
  | .returnCallIndirect typeIdx =>
    let proto ← p.funcs[typeIdx]?
    guard (proto.sig.result == f.sig.result &&
      t.stack == .i32 :: proto.sig.args.reverse &&
      (c.frame == 0 || t.leaving) &&
      p.table.all fun k => match p.funcs[k]? with
        | some callee => callee.sig != proto.sig || callOK c callee t.origins.tail
        | none => false)
    return terminal
  | .select =>
    let ty ← t.stack[1]?
    t.effect [.i32, ty, ty] [ty]
  | .drop => t.effect [← t.stack.head?] []
  | .get k =>
    guard (k ≤ f.fp)
    let ty ← types[k]?
    -- Only handle components are immutable across local.set and local.tee.
    let origin := if c.grants.any (fun g => g.region.protects k) then some k else none
    return { t with stack := ty :: t.stack, origins := origin :: t.origins }
  | .set k | .tee k =>
    guard (k < f.fp && !c.grants.any fun g => g.region.protects k)
    let ty ← types[k]?
    t.effect [ty] (if i = .set k then [] else [ty])
  | .globalSet => none
  | .globalGet => t.effect [] [.i32]
  | .enter n floor =>
    guard (!t.entered && t.labels.isEmpty && t.stack.isEmpty && n > 0 && n == c.frame && floor == p.floor)
    return { t with entered := true }
  | .zeroFrame n =>
    guard (t.labels.isEmpty && t.stack.isEmpty)
    return { t with initialized := n }
  | .leave n =>
    guard (t.entered && n == c.frame)
    return { t with leaving := true }
  | .iconst w _ => t.effect [] [w.ty]
  | .fconst _ => t.effect [] [.f32]
  | .dconst _ => t.effect [] [.f64]
  | .unary op => t.effect [op.types.1] [op.types.2]
  | .bin w _ | .quot w _ _ => t.effect [w.ty, w.ty] [w.ty]
  | .divConst w _ _ => t.effect [w.ty] [w.ty]
  | .cmp w _ => t.effect [w.ty, w.ty] [.i32]
  | .float w op => t.effect [w.fty, w.fty] [op.result w]
  | .vector _ => t.effect [.v128, .v128] [.v128]
  | .views n =>
    guard (c.grants.any fun g => match g.region with
      | .slice _ k _ => n == k
      | _ => false)
    t.effect [.i64,.i64,.i64,.i64] []
  | .mem op _ _ =>
    guard (op != .storeV || types[scratch f.fp .v128]? == some .v128)
    if op.write then t.effect [op.ty, .i32] [] else t.effect [.i32] [op.ty]

private def isTailCall : WasmInsn → Bool
  | .returnCallIndirect _ => true
  | _ => false

private def typeEffect (p : Policy) (c : Contract) (f : Func) (t : Types) (i : WasmInsn) : Option Types :=
  if !t.closed && (!t.dead || i == .end || i == .otherwise) &&
     (!t.leaving || i == .ret || isTailCall i)
  then bodyEffect p c f t i else none

/-- No branch may bypass initialization. Allocation and fill are both
    top-level, and only a full-frame fill can advance the initialized prefix. -/
def frameReady (c : Contract) (t : Types) : WasmInsn → Bool
  | .zeroFrame n => t.entered && n == c.frame && t.initialized == 0 &&
      c.grants.any (fun g => decide (g = Grant.mk (.frame n) true))
  | .mem .. | .call .. | .returnCallIndirect _ | .views .. | .quot .. => t.initialized == c.frame
  | _ => !t.entered || t.initialized == c.frame

def transfer (p : Policy) (c : Contract) (f : Func) (t : Types) (i : WasmInsn) : Option Types :=
  if frameReady c t i then typeEffect p c f t i else none

theorem transfer_ready {p c f t i u} (ok : transfer p c f t i = some u) :
    frameReady c t i = true := by
  unfold transfer at ok
  split at ok
  · assumption
  · contradiction

inductive Typed (p : Policy) (c : Contract) (f : Func) : Types → List WasmInsn → Prop where
  | done {t} : t.closed = true → Typed p c f t []
  | cons {t u i xs} : transfer p c f t i = some u → Typed p c f u xs → Typed p c f t (i :: xs)

/-- A local.get origin in the top-first operand stack becomes the
    corresponding parameter of the callee, in forward ABI order. -/
theorem callState_origins {s : WasmMachine} {origins : List (Option Nat)} {f : Func}
    (enough : f.sig.args.length ≤ origins.length) (height : origins.length = s.stack.length)
    (values : ∀ i k : Nat, origins[i]?.join = some k →
      (s.stack[i]?.map Value.bits).getD 0 = s.localBits k)
    (i k : Nat) (arg : ((origins.take f.sig.args.length).reverse[i]?).join = some k) :
    (callState s f).localBits i = s.localBits k := by
  have hi : i < f.sig.args.length := by
    by_cases h : i < f.sig.args.length
    · exact h
    · rw [List.getElem?_eq_none (by simp; omega)] at arg
      contradiction
  have ho : (origins.take f.sig.args.length).length = f.sig.args.length := by simp; omega
  have hv : (s.stack.take f.sig.args.length).length = f.sig.args.length := by simp; omega
  rw [List.getElem?_reverse (by omega), ho, List.getElem?_take, ite_eq_left (by omega)] at arg
  simp only [WasmMachine.localBits, callState]
  rw [List.getElem?_append_left (by simp only [List.length_reverse]; omega),
    List.getElem?_reverse (by omega), hv, List.getElem?_take, ite_eq_left (by omega)]
  exact values _ k arg

/-- A successful guard on a typed view instruction refers to an actual
    caller grant. Each checked subrange is inside it and disjoint from the other. -/
theorem Typed.views_safe {p c f t xs n} (s : WasmMachine) {lo hi lo' hi'}
    (typed : Typed p c f t (.views n :: xs))
    (ok : validViews (s.localBits n) lo hi lo' hi' = true) :
    ∃ base stride w, Grant.mk (.slice base n stride) w ∈ c.grants ∧
      let parent := Region.span s (.slice base n stride)
      let a := viewSpan (s.localBits base) stride lo hi
      let b := viewSpan (s.localBits base) stride lo' hi'
      parent.permits a.base a.len ∧ parent.permits b.base b.len ∧ a.disjoint b := by
  cases typed with
  | cons h _ =>
    have grant : c.grants.any (fun g => match g.region with
        | .slice _ k _ => n == k
        | _ => false) = true := by
      apply Classical.byContradiction
      intro no
      unfold transfer at h
      split at h
      · unfold typeEffect bodyEffect at h
        simp only [no, guard, ite_false] at h
        split at h <;> try split at h
        all_goals contradiction
      · contradiction
    obtain ⟨⟨r,w⟩, hg, e⟩ := List.any_eq_true.mp grant
    cases r <;> simp at e
    subst n
    exact ⟨_, _, w, hg, validViews_sound _ _ ok⟩

/-- A typed call delegates only existing physical spans, with no increase
    in permission. The actual operand stack must realize its local origins. -/
theorem Typed.call_safe {p c f t k xs callee s} {fn : Func}
    (typed : Typed p c f t (.call k :: xs))
    (target : p.funcs[k]? = some callee) (wf : MemWF p c s)
    (abi : fn.sig = callee.sig) (enough : fn.sig.args.length ≤ t.origins.length)
    (height : t.origins.length = s.stack.length)
    (values : ∀ i j : Nat, t.origins[i]?.join = some j →
      (s.stack[i]?.map Value.bits).getD 0 = s.localBits j) :
    let spans := callee.grants.filterMap (authority (callState s fn))
    (∀ a ∈ spans, DelegatedSpan p c s a.1 a.2) ∧
    spans.Pairwise (fun a b => a.2 ∨ b.2 → a.1.disjoint b.1) := by
  cases typed with
  | cons h _ =>
    have ok : callOK c callee t.origins = true := by
      apply Classical.byContradiction
      intro no
      simp [transfer, typeEffect, bodyEffect, target, no, guard] at h
      exact nomatch h.2.2
    obtain ⟨gs, sub, auth, sep⟩ := callOK_physical ok wf
    dsimp only
    rw [← abi] at sub
    rw [substitution_authority sub (callState_origins enough height values)]
    constructor
    · intro a ha
      obtain ⟨g, hg, eq⟩ := List.mem_filterMap.mp ha
      simp [authority] at eq
      obtain ⟨ext, rfl⟩ := eq
      exact auth g hg ext
    · apply List.pairwise_filterMap.mpr
      refine sep.imp ?_
      intro a b dis x hx y hy
      simp [authority] at hx hy
      obtain ⟨ea, rfl⟩ := hx
      obtain ⟨eb, rfl⟩ := hy
      exact dis ea eb

def typeCheck (p : Policy) (c : Contract) (f : Func) (t : Types) : List WasmInsn → Bool
  | [] => t.closed
  | i :: xs => match transfer p c f t i with
    | none => false
    | some u => typeCheck p c f u xs

theorem typeCheck_sound (p c f t xs) (ok : typeCheck p c f t xs = true) : Typed p c f t xs := by
  induction xs generalizing t with
  | nil => exact .done ok
  | cons i xs ih =>
    rw [typeCheck] at ok
    split at ok
    · contradiction
    · exact .cons (by assumption) (ih _ ok)

/-- The guard contributes a difference constraint on the zero-extended
    effective address and the one-past-the-end of the selected region. -/
def checkAccess (c : Contract) (op : MemOp) (off : Nat) (cap : Option (Region × Nat)) : Bool :=
  match cap with
  | none => false
  | some (r, slack) =>
    decide (off = 0) && slack < 2^32 &&
    c.grants.any (fun g => decide (g.region = r) && (!op.write || g.writable)) &&
    proveDiffLe 0 1 op.bytes [⟨0, 1, slack⟩]

def AccessSafe (p : Policy) (c : Contract) (op : MemOp) (off : Nat)
    (cap : Option (Region × Nat)) : Prop :=
  ∃ g ∈ c.grants, ∃ slack, cap = some (g.region, slack) ∧
    (op.write = true → g.writable = true) ∧
    ∀ s, MemWF p c s → ∀ addr data,
      access s op off cap addr data ≠ .error .bounds ∧
      ((g.region.span s).permits addr slack = true →
        (g.region.span s).base ≤ addr + off ∧
        addr + off + op.bytes ≤ (g.region.span s).base + (g.region.span s).len)

theorem checkAccess_sound {p : Policy} {c op off cap}
    (size : p.pages < 65536) (h : checkAccess c op off cap = true) :
    AccessSafe p c op off cap := by
  match cap with
  | none => simp [checkAccess] at h
  | some (r, slack) =>
    simp only [checkAccess, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨rfl, _⟩, g, hg, rfl, wr⟩, diff⟩ := h
    refine ⟨g, hg, slack, rfl, fun hw => wr.resolve_left (by simp [hw]), ?_⟩
    intro s wf addr data
    have bound := wf.bounds g hg
    have sz := wf.size
    let limit := (g.region.span s).base + (g.region.span s).len
    have good : (g.region.span s).permits addr slack = true →
        (g.region.span s).base ≤ addr + 0 ∧ addr + 0 + op.bytes ≤ limit := by
      simp only [Span.permits, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨lo, hi⟩
      let env := fun (i : Nat) => BitVec.ofNat 64 (if i == 0 then addr else limit)
      have a : (env 0).toNat = addr := by
        simp [env, Nat.mod_eq_of_lt (show addr < 2^64 by omega)]
      have b : (env 1).toNat = limit := by
        simp [env, Nat.mod_eq_of_lt (show limit < 2^64 by unfold limit; omega)]
      have proof := proveDiffLe_sound env 0 1 op.bytes [⟨0, 1, slack⟩]
        (by simp only [List.mem_singleton]; rintro e rfl; simp only [DiffEdge.holds, a, b]; exact hi) diff
      rw [a, b] at proof
      exact ⟨by omega, by omega⟩
    refine ⟨?_, good⟩
    by_cases test : (g.region.span s).permits addr slack = true
    · have inside := (good test).2
      unfold limit at inside
      have no : ¬s.mem.size < addr + op.bytes := by omega
      simp [access, test, no]
      split <;> try split
      all_goals exact fun h => nomatch h
    · simp [access, test]
      exact fun h => nomatch h

theorem zeroFrame_initializes (s : WasmMachine) (n : Nat) :
    (zeroFrame s n).initialized = n ∧
    ∀ i < n, (zeroFrame s n).mem.read (s.localBits s.f.fp + i) = 0 := by
  refine ⟨rfl, ?_⟩
  intro i hi
  simp [zeroFrame, Memory.store, hi]

theorem Typed.zeroFrame_safe {p c s n f t xs} (wf : MemWF p c s)
    (typed : Typed p c f t (.zeroFrame n :: xs)) :
    s.localBits s.f.fp + n ≤ s.mem.size ∧
    ∀ d ∈ p.segments, ∀ i h, (zeroFrame s n).mem.read (d.addr+i) = d.bytes[i]'h := by
  have hg : Grant.mk (.frame n) true ∈ c.grants := by
    cases typed with
    | cons ok _ =>
      have h := transfer_ready ok
      simp [frameReady] at h
      exact h.2
  refine ⟨wf.bounds _ hg, ?_⟩
  intro d hd i h
  have sep := wf.protectedData _ hg rfl d hd
  simp only [Span.disjoint, Region.span] at sep
  have out : ¬(s.localBits s.f.fp ≤ d.addr+i ∧ d.addr+i < s.localBits s.f.fp+n) := by omega
  simp only [zeroFrame, Memory.store, ite_eq_right out]
  exact wf.rodata d hd i h

/-- At a typed frame access, even a dynamically indexed load is covered
    byte for byte. The instruction guard may still trap explicitly. -/
theorem Typed.frame_initialized {p c f t xs s op off n slack}
    (typed : Typed p c f t (.mem op off (some (.frame n, slack)) :: xs))
    (safe : AccessSafe p c op off (some (.frame n, slack)))
    (wf : MemWF p c s) (state : s.initialized = t.initialized) (addr data : Nat) :
    access s op off (some (.frame n, slack)) addr data ≠ .error .uninitialized := by
  cases typed with
  | cons transferOk _ =>
    have ready := transfer_ready transferOk
    simp [frameReady] at ready
    obtain ⟨g, hg, w, eq, _, bound⟩ := safe
    simp only [Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨e, rfl⟩ := eq
    have frame := wf.stack g hg
    rw [← e] at frame bound
    have count : s.initialized = n := state.trans (ready.trans frame.2.symm)
    by_cases test : (Region.span s (.frame n)).permits addr slack = true
    · obtain ⟨lo, hi⟩ := (bound s wf addr data).2 test
      have init : initializedRead s (some (.frame n, slack)) (addr+off) op.bytes = true := by
        simp only [initializedRead, Span.permits, Bool.and_eq_true, decide_eq_true_eq, count]
        exact ⟨lo, hi⟩
      simp [access, test, init]
      split <;> try split
      all_goals exact fun h => nomatch h
    · simp [access, test]
      exact fun h => nomatch h

theorem AccessSafe.preserves_rodata {p c op off cap s addr data next}
    (safe : AccessSafe p c op off cap) (wf : MemWF p c s)
    (done : access s op off cap addr data = .ok next) :
    ∀ d ∈ p.segments, ∀ i h, next.mem.read (d.addr+i) = d.bytes[i]'h := by
  obtain ⟨g, hg, slack, rfl, write, bound⟩ := safe
  by_cases test : (g.region.span s).permits addr slack = true
  · have ⟨lo, hi⟩ := (bound s wf addr data).2 test
    have endAddr : ¬s.mem.size < addr + off + op.bytes := by
      have := wf.bounds g hg
      omega
    by_cases wr : op.write = true
    · simp [access, test, endAddr, wr, pure, Except.pure] at done
      subst next
      intro d hd i h
      have sep := wf.protectedData g hg (write wr) d hd
      simp only [Span.disjoint] at sep
      have outside : ¬(addr+off ≤ d.addr+i ∧ d.addr+i < addr+off+op.bytes) := by omega
      simp only [Memory.store, ite_eq_right outside]
      exact wf.rodata d hd i h
    · simp [access, test, endAddr, wr, pure, Except.pure] at done
      split at done
      · injection done with h
        subst next
        exact wf.rodata
      · contradiction
  · simp [access, test] at done
    contradiction

def checkConst (w : Word) (op : DivOp) (k : Int) : Bool :=
  let n := (word w k).bits
  let v := BitVec.ofNat 64 n
  let safe := fun x => excludesWord .w64 (.singleton v) (.const v) (BitVec.ofNat 64 x)
  n < 2^64 && safe 0 && (op != .divS || safe (2^w.bits-1))

theorem const_ne {a b : Nat}
    (h : excludesWord .w64 (.singleton (BitVec.ofNat 64 a)) (.const (BitVec.ofNat 64 a))
      (BitVec.ofNat 64 b) = true) : a ≠ b := by
  have ne := excludesWord_sound (Interval.singleton_contains _) (Tnum.const_contains _) h
  rintro rfl
  apply ne
  exact BitVec.and_allOnes

def DivSafe (w : Word) (op : DivOp) (guarded : Bool) (x y : Nat) : Prop :=
  divide w op guarded x y ≠ .error .zero ∧ divide w op guarded x y ≠ .error .overflow

theorem divide_safe {w op g x y} (ok : g = true ∨ divFault w op x y = false) :
    DivSafe w op g x y := by
  by_cases fault : divFault w op x y = true
  · have guardOn := ok.resolve_right (by simp [fault])
    simp [DivSafe, divide, guardOn, fault]
    constructor <;> exact fun h => nomatch h
  · have nz : y ≠ 0 := by intro e; simp [divFault, e] at fault
    simp [DivSafe, divide, fault, nz]
    constructor <;> exact fun h => nomatch h

theorem checkConst_sound {w op k} (ok : checkConst w op k = true) (x : Nat) :
    DivSafe w op false x (word w k).bits := by
  simp only [checkConst, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨_, nz⟩, ov⟩ := ok
  apply divide_safe
  right
  rcases ov with ne | ne
  · have no : (op == DivOp.divS) = false := by change (!(op == DivOp.divS)) = true at ne; simpa using ne
    simp [divFault, const_ne nz, no]
  · simp [divFault, const_ne nz, const_ne ne]

def checkInsn (c : Contract) : WasmInsn → Bool
  | .mem op off cap => checkAccess c op off cap
  | .quot _ _ guarded => guarded
  | .divConst w op k => checkConst w op k
  | .unreachable | .block | .loop | .ifThen | .otherwise | .end | .br _ | .brIf _ | .brTable _ _
  | .ret | .call _ | .returnCallIndirect _ | .drop | .select | .get _ | .set _ | .tee _ | .globalGet | .globalSet
  | .iconst _ _ | .fconst _ | .dconst _ | .unary _ | .bin _ _ | .cmp _ _ | .float _ _ | .vector _
  | .views _ | .zeroFrame _ | .enter _ _ | .leave _ => true

/-! ## Metering the decoded instruction stream -/

def ordinary (r : Nat) (labels : List Bool) : WasmInsn → Bool
  | .loop | .unreachable | .otherwise | .brIf _ | .returnCallIndirect _ => false
  | .br d => decide (d < labels.length)
  | .brTable ds d => decide (d < labels.length) && ds.all (fun k => decide (k < labels.length))
  | .set k | .tee k => decide (k ≠ r)
  | _ => true

def meterLabels (labels : List Bool) (i : WasmInsn) :=
  if i = .ifThen || i = .block then false :: labels else if i = .end then labels.tail else labels

def tailSeq (r : Nat) (sig : Signature) (frame : Nat) (args : List Nat) (idxLocal typeIdx : Nat) :
    List WasmInsn :=
  fuelHeader r sig frame ++ args.map WasmInsn.get ++ [.get idxLocal] ++
    (if frame = 0 then [] else [.leave frame]) ++ [.returnCallIndirect typeIdx]

/-- Only the complete header can write the counter after initialization.
    The control stack tags loops true and ifs false. A br must restart a
    loop, all forward control flow uses if/end. Tail calls through the
    function table debit the counter first and pass the decremented counter
    at the fuel parameter index. -/
inductive Metered (r k : Nat) (sig : Signature) (frame : Nat) (tableOk : Nat → Nat → Bool) :
    List Bool → List WasmInsn → Prop where
  | nil {ls} : Metered r k sig frame tableOk ls []
  | cons {ls i xs} : ordinary r ls i → Metered r k sig frame tableOk (meterLabels ls i) xs →
      Metered r k sig frame tableOk ls (i :: xs)
  | loop {ls xs} : Metered r k sig frame tableOk (true :: ls) xs →
      Metered r k sig frame tableOk ls (.loop :: (fuelHeader r sig frame ++ xs))
  | tailCall {ls args idxLocal typeIdx xs} :
      args[k]? = some r → tableOk typeIdx args.length = true →
      Metered r k sig frame tableOk ls xs →
      Metered r k sig frame tableOk ls (tailSeq r sig frame args idxLocal typeIdx ++ xs)

private def matchTailRest (r k : Nat) (tableOk : Nat → Nat → Bool)
    (gets rest2 : List WasmInsn) : Option (List Nat × Nat × Nat × List WasmInsn) :=
  match rest2 with
  | .returnCallIndirect typeIdx :: xs =>
    match gets.getLast? with
    | some (.get idxLocal) =>
      let args := gets.dropLast.filterMap fun | .get l => some l | _ => none
      if args.length + 1 == gets.length && args[k]? == some r && tableOk typeIdx args.length then
        some (args, idxLocal, typeIdx, xs)
      else none
    | _ => none
  | _ => none

def matchTail (r k : Nat) (sig : Signature) (frame : Nat) (tableOk : Nat → Nat → Bool)
    (code : List WasmInsn) : Option (List Nat × Nat × Nat × List WasmInsn) :=
  let h := fuelHeader r sig frame
  if code.take h.length ≠ h then none
  else
    let after := code.drop h.length
    let gets := after.takeWhile fun | .get _ => true | _ => false
    let rest1 := after.drop gets.length
    if frame = 0 then
      matchTailRest r k tableOk gets rest1
    else
      match rest1 with
      | .leave n :: r2 => if n = frame then matchTailRest r k tableOk gets r2 else none
      | _ => none

private theorem gets_eq_map (gs : List WasmInsn)
    (all : ∀ i ∈ gs, match i with | .get _ => true | _ => false) :
    (gs.filterMap fun | .get l => some l | _ => none).map WasmInsn.get = gs := by
  induction gs with
  | nil => rfl
  | cons i gs ih =>
    have hi := all i List.mem_cons_self
    cases i <;> simp at hi
    simp [ih (fun j hj => all j (List.mem_cons_of_mem _ hj))]

private theorem takeWhile_spec {α} (p : α → Bool) : ∀ xs : List α,
    xs.takeWhile p ++ xs.drop (xs.takeWhile p).length = xs ∧ ∀ a ∈ xs.takeWhile p, p a = true
  | [] => ⟨rfl, by simp⟩
  | x :: xs => by
    cases hx : p x with
    | false => simp [List.takeWhile, hx]
    | true =>
      obtain ⟨h1, h2⟩ := takeWhile_spec p xs
      refine ⟨by simp [List.takeWhile, hx, h1], fun a ha => ?_⟩
      simp [List.takeWhile, hx] at ha
      rcases ha with rfl | ha
      · exact hx
      · exact h2 a ha

private theorem dropLast_append_of_getLast? {α} : ∀ (xs : List α) {a : α},
    xs.getLast? = some a → xs.dropLast ++ [a] = xs
  | [], _, h => by simp at h
  | [x], a, h => by simp at h; subst h; rfl
  | x :: y :: xs, a, h => by
    have ih := dropLast_append_of_getLast? (y :: xs) (by simpa [List.getLast?] using h)
    simpa [List.dropLast] using congrArg (x :: ·) ih

private theorem dropLast_subset_mem {α} : ∀ {xs : List α} {a : α}, a ∈ xs.dropLast → a ∈ xs
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | x :: y :: xs, a, h => by
    simp [List.dropLast] at h ⊢
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (by simpa using dropLast_subset_mem h)

theorem matchTail_sound {r k sig frame tableOk code args idxLocal typeIdx xs}
    (ok : matchTail r k sig frame tableOk code = some (args, idxLocal, typeIdx, xs)) :
    code = tailSeq r sig frame args idxLocal typeIdx ++ xs ∧
    args[k]? = some r ∧ tableOk typeIdx args.length = true := by
  unfold matchTail at ok
  dsimp only at ok
  split at ok
  · contradiction
  rename_i hpre
  have hpreEq : code.take (fuelHeader r sig frame).length = fuelHeader r sig frame := by
    simpa using hpre
  let h := fuelHeader r sig frame
  let after := code.drop h.length
  let gets := after.takeWhile fun | .get _ => true | _ => false
  have hrest : ∃ rest2,
      after.drop gets.length = (if frame = 0 then [] else [.leave frame]) ++ rest2 ∧
      matchTailRest r k tableOk gets rest2 = some (args, idxLocal, typeIdx, xs) := by
    by_cases hf : frame = 0
    · simp only [hf, ↓reduceIte, List.nil_append] at ok ⊢
      exact ⟨after.drop gets.length, rfl, by simpa [h, after, gets, hf] using ok⟩
    · simp only [hf, ↓reduceIte] at ok ⊢
      change (match after.drop gets.length with
        | .leave n :: r2 => if n = frame then matchTailRest r k tableOk gets r2 else none
        | _ => none) = some (args, idxLocal, typeIdx, xs) at ok
      cases hr : after.drop gets.length with
      | nil => rw [hr] at ok; contradiction
      | cons i0 r2 =>
        rw [hr] at ok
        cases i0 <;> try contradiction
        rename_i n
        by_cases hnf : n = frame
        · subst hnf
          simp only [↓reduceIte] at ok
          exact ⟨r2, rfl, ok⟩
        · simp only [hnf, ↓reduceIte] at ok; contradiction
  obtain ⟨rest2, hrest1, ok⟩ := hrest
  unfold matchTailRest at ok
  cases hr2 : rest2 with
  | nil => simp [hr2] at ok
  | cons i1 rest' =>
    rw [hr2] at ok
    cases i1 <;> simp at ok
    rename_i tIdx
    cases hlast : gets.getLast? with
    | none => simp [hlast] at ok
    | some gl =>
      rw [hlast] at ok
      cases gl <;> simp at ok
      rename_i idxL
      obtain ⟨⟨⟨_, hargk⟩, htab⟩, rfl, rfl, rfl, rfl⟩ := ok
      have hcode : h ++ after = code := by
        have := List.take_append_drop h.length code
        rwa [hpreEq] at this
      obtain ⟨hafter, hall⟩ := takeWhile_spec (fun | .get _ => true | _ => false) after
      have hgs : gets.dropLast ++ [.get idxL] = gets := dropLast_append_of_getLast? gets hlast
      have hdl : ∀ i ∈ gets.dropLast, match i with | .get _ => true | _ => false := fun i hi => by
        have := hall i (dropLast_subset_mem hi)
        cases i <;> first | rfl | cases this
      have hmap : (gets.dropLast.filterMap fun | .get l => some l | _ => none).map WasmInsn.get = gets.dropLast :=
        gets_eq_map _ hdl
      refine ⟨?_, hargk, htab⟩
      calc code = h ++ after := hcode.symm
        _ = h ++ (gets ++ after.drop gets.length) := by rw [hafter]
        _ = h ++ ((gets.dropLast ++ [.get idxL]) ++ ((if frame = 0 then [] else [.leave frame]) ++ (.returnCallIndirect tIdx :: rest'))) := by
            rw [hgs, hrest1, hr2]
        _ = tailSeq r sig frame (gets.dropLast.filterMap fun | .get l => some l | _ => none) idxL tIdx ++ rest' := by
            simp only [tailSeq, h, hmap, List.append_assoc, List.cons_append, List.nil_append]

def meterCode (r k : Nat) (sig : Signature) (frame : Nat) (tableOk : Nat → Nat → Bool) :
    Nat → List Bool → List WasmInsn → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | n+1, ls, i :: xs =>
    if i = .loop then
      let h := fuelHeader r sig frame
      decide (xs.take h.length = h) && meterCode r k sig frame tableOk n (true :: ls) (xs.drop h.length)
    else match matchTail r k sig frame tableOk (i :: xs) with
      | some (_, _, _, rest) => meterCode r k sig frame tableOk n ls rest
      | none => ordinary r ls i && meterCode r k sig frame tableOk n (meterLabels ls i) xs

theorem meterCode_sound {r k sig frame tableOk n ls xs}
    (h : meterCode r k sig frame tableOk n ls xs = true) :
    Metered r k sig frame tableOk ls xs := by
  induction n generalizing ls xs with
  | zero => cases xs <;> first | exact .nil | contradiction
  | succ n ih =>
    cases xs with
    | nil => constructor
    | cons i xs =>
      rw [meterCode] at h
      split at h
      · subst i
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        have eq := List.take_append_drop (fuelHeader r sig frame).length xs
        rw [h.1] at eq
        rw [← eq]
        exact .loop (ih h.2)
      · cases hm : matchTail r k sig frame tableOk (i :: xs) with
        | some res =>
          rcases res with ⟨args, idxLocal, typeIdx, rest⟩
          simp only [hm] at h
          obtain ⟨heq, hargk, htab⟩ := matchTail_sound hm
          rw [heq]
          exact .tailCall hargk htab (ih h)
        | none =>
          simp only [hm] at h
          have ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp h
          exact .cons ok (ih tail)

/-- Unmetered guards can trap instead of returning. Only forward control
    and instructions without such guards may occur in a bounded callee.
    Constant division still has to pass the ordinary checkFunc proof. -/
def helperInsn : WasmInsn → Bool
  | .loop | .brIf _ | .otherwise | .unreachable | .returnCallIndirect _
  | .enter .. | .mem .. | .views .. | .quot .. => false
  | _ => true

abbrev Costs := Array (Option Nat)

def callsReady (costs : Costs) (f : Func) : Bool :=
  f.code.all fun
    | .call k => costs[k]?.join.isSome
    | _ => true

def stepCost (costs : Costs) (f : Func) : Nat :=
  let children := f.code.filterMap fun
    | .call k => costs[k]?.join
    | _ => none
  children.max?.getD 0 + 1

/-- Round zero admits no calls. Each round may use only callees from the
    preceding round, independent of the order of the Wasm function indices.
    The graph pass checks all edges. The helper pass also rules out loops
    and traps, and charges the longest child at each call site. -/
def callCosts (m : WasmModule) (helpers : Bool) : Nat → Costs
  | 0 => #[]
  | n+1 =>
    let prev := callCosts m helpers n
    (m.funcs.map fun f =>
      if callsReady prev f && (!helpers || f.code.all helperInsn) then
        some (if helpers then f.code.length * stepCost prev f else 0)
      else none).toArray

def helperCosts (m : WasmModule) := callCosts m true m.funcs.length

def acyclicCalls (m : WasmModule) : Bool :=
  (callCosts m false m.funcs.length).all Option.isSome

/-- The relation points from callee to caller, so recursive descent
    follows the strict order even at syntactically unreachable sites. -/
def Callee (m : WasmModule) (child caller : Nat) : Prop :=
  ∃ f, m.funcs[caller]? = some f ∧ .call child ∈ f.code

theorem acyclicCalls_sound {m} (ok : acyclicCalls m) : WellFounded (Callee m) := by
  have ranked : ∀ n (k : Nat), (callCosts m false n)[k]?.join.isSome → Acc (Callee m) k := by
    intro n
    induction n with
    | zero => simp [callCosts]
    | succ n ih =>
      intro k h
      constructor
      rintro j ⟨f,hf,mem⟩
      simp [callCosts,hf] at h
      exact ih j (List.all_eq_true.mp (show callsReady _ f from h) _ mem)
  constructor
  intro k
  cases hf : m.funcs[k]? with
  | none =>
    constructor
    rintro j ⟨f,h,_⟩
    simp [hf] at h
  | some f =>
    apply ranked m.funcs.length
    have hk := (List.getElem?_eq_some_iff.mp hf).choose
    have size : (callCosts m false m.funcs.length).size = m.funcs.length := by
      cases h : m.funcs.length with
      | zero => omega
      | succ n => simp [callCosts,h]
    have lt : k < (callCosts m false m.funcs.length).size := by omega
    rw [Array.getElem?_eq_getElem lt,Option.join_some]
    exact Array.all_eq_true.mp ok k lt

def tableMeterOk (m : WasmModule) (fuels : Nat → Option Nat) (k typeIdx argLen : Nat) : Bool :=
  match m.funcs[typeIdx]? with
  | none => false
  | some proto =>
    decide (proto.sig.args.length = argLen) &&
    m.table.all fun fi => match m.funcs[fi]? with
      | none => false
      | some fn => fn.sig != proto.sig || fuels fi == some k

def checkMeter (m : WasmModule) (fuels : Nat → Option Nat) (costs : Costs)
    (c : Contract) (f : Func) (fuel : Option Nat) : Bool :=
  decide (f.fuel? = fuel) && match fuel with
  | none => true
  | some k =>
    let xs := f.code.drop 2
    decide (f.sig.args[k]? = some .i64) &&
      decide (f.sig.result ∈ [none,some .i32,some .i64]) &&
      decide (f.code = .get k :: .set f.counter :: xs) &&
      decide (f.counter ≠ f.fp) && decide (f.frameBytes = c.frame) &&
      xs.all (fun i => decide (i ≠ .set k ∧ i ≠ .tee k)) &&
      callsReady costs f &&
      meterCode f.counter k f.sig c.frame (tableMeterOk m fuels k) xs.length [] xs

structure SafeFunc (p : Policy) (c : Contract) (f : Func) : Prop where
  abi : f.sig = c.sig
  fp : f.sig.args.length ≤ f.fp ∧ f.fp < f.sig.args.length + f.locals.length
  fpType : (f.sig.args ++ f.locals)[f.fp]? = some .i32
  frames : c.grants =
    (if c.frame = 0 then [] else [⟨.frame c.frame,true⟩]) ++ c.grants.filter externalGrant
  grants : ∀ g ∈ c.grants, grantOK p c g = true
  typed : Typed p c f {} f.code
  loadsStores : ∀ op off cap, .mem op off cap ∈ f.code → AccessSafe p c op off cap
  division : ∀ w op g, .quot w op g ∈ f.code → ∀ x y, DivSafe w op g x y
  constantDiv : ∀ w op k, .divConst w op k ∈ f.code → ∀ x, DivSafe w op false x (word w k).bits

def checkFunc (p : Policy) (c : Contract) (f : Func) : Bool :=
  let slots : List WasmValType := [.i32, .i32, .i32, .i64, .f32, .i64, .f64, .i64, .i64]
  let tail := f.locals.drop (f.fp - f.sig.args.length)
  decide (f.sig = c.sig) && f.fp ≥ f.sig.args.length &&
    (tail == slots || tail == slots ++ [.v128]) && c.frame < 2^32 &&
    decide (f.fp < f.sig.args.length + f.locals.length) &&
    decide ((f.sig.args ++ f.locals)[f.fp]? = some .i32) &&
    decide (c.grants =
      (if c.frame = 0 then [] else [⟨.frame c.frame,true⟩]) ++ c.grants.filter externalGrant) &&
    c.grants.all (grantOK p c) && typeCheck p c f {} f.code && f.code.all (checkInsn c)

theorem checkFunc_sound {p c f} (size : p.pages < 65536) (h : checkFunc p c f = true) :
    SafeFunc p c f := by
  simp only [checkFunc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨sig, lo⟩, _⟩, _⟩, hi⟩, fpType⟩, frames⟩, grants⟩, typed⟩, checks⟩ := h
  exact ⟨sig, ⟨lo,hi⟩, fpType, frames, grants, typeCheck_sound _ _ _ _ _ typed,
    fun _ _ _ mem => checkAccess_sound size (checks _ mem),
    fun _ _ _ mem _ _ => divide_safe (.inl (checks _ mem)),
    fun _ _ _ mem => checkConst_sound (checks _ mem)⟩

def certify (p : Policy) (m : WasmModule) : Bool :=
  decide (m.exports = p.exports) && decide (m.segments = p.segments) &&
  decide (m.pages = p.pages) && decide (m.table = p.table) &&
  0 < p.pages && p.pages < 65536 && p.floor ≤ p.pages*65536 &&
  decide (("memory" :: p.exports.map Prod.fst).Nodup) &&
  p.exports.all (fun x => x.2 < m.funcs.length) &&
  p.table.all (fun k => k < m.funcs.length) &&
  p.segments.all (fun d => d.addr + d.bytes.length ≤ p.floor && !d.bytes.isEmpty) &&
  decide (p.segments.Pairwise fun a b => a.addr + a.bytes.length ≤ b.addr) &&
  decide (m.funcs.length = p.funcs.length) &&
  (p.funcs.zip m.funcs).all (fun (c,f) => checkFunc p c f)

structure SafeWasmModule (p : Policy) (m : WasmModule) : Prop where
  abi : m.exports = p.exports
  data : m.segments = p.segments
  pages : m.pages = p.pages
  table : m.table = p.table
  tableBounds : ∀ k ∈ p.table, k < m.funcs.length
  names : ("memory" :: p.exports.map Prod.fst).Nodup
  layout : p.floor ≤ p.pages*65536 ∧ p.pages < 65536 ∧
    (∀ d ∈ p.segments, d.addr + d.bytes.length ≤ p.floor) ∧
    p.segments.Pairwise (fun a b => a.addr + a.bytes.length ≤ b.addr)
  count : m.funcs.length = p.funcs.length
  functions : ∀ c f, (c,f) ∈ p.funcs.zip m.funcs → SafeFunc p c f
  exports : ∀ x ∈ p.exports, ∃ c f, p.funcs[x.2]? = some c ∧ m.funcs[x.2]? = some f ∧ SafeFunc p c f

theorem certify_sound {p m} (h : certify p m = true) : SafeWasmModule p m := by
  simp only [certify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨abi, seg⟩, pages⟩, tab⟩, _⟩, size⟩, floor⟩, names⟩, exp⟩, tbound⟩, extent⟩, disjoint⟩, count⟩, all⟩ := h
  have safe : ∀ c f, (c,f) ∈ p.funcs.zip m.funcs → SafeFunc p c f :=
    fun c f mem => checkFunc_sound size (all (c,f) mem)
  refine ⟨abi, seg, pages, tab, tbound, names, ⟨floor, size, fun d hd => (extent d hd).1, disjoint⟩, count, safe, ?_⟩
  intro x hx
  have i := exp x hx
  have j : x.2 < p.funcs.length := by omega
  refine ⟨p.funcs[x.2], m.funcs[x.2], List.getElem?_eq_getElem j, List.getElem?_eq_getElem i, safe _ _ ?_⟩
  exact List.mem_iff_getElem.mpr ⟨x.2, by rw [List.length_zip]; omega, by simp⟩

/-- Operand and control stacks are irrelevant to the physical layout. -/
theorem MemWF.pop {s : WasmMachine} {p c} (wf : MemWF p c s) (n : Nat) :
    MemWF p c { s with todo := s.todo.tail, stack := s.stack.drop n } := by
  have same : ∀ r : Region, r.span { s with todo := s.todo.tail, stack := s.stack.drop n } =
      r.span s := by intro r; cases r <;> rfl
  constructor
  · exact wf.size
  · exact wf.sp
  · simp only [same]; exact wf.bounds
  · simp only [same]; exact wf.stack
  · simp only [same]; exact wf.separate
  · exact wf.rodata
  · simp only [same]; exact wf.protectedData

private theorem SafeFunc.raw_memory {m : WasmModule} {s : WasmMachine} {p c op off cap}
    (safe : SafeFunc p c s.f) (wf : MemWF p c s)
    (mem : WasmInsn.mem op off cap ∈ s.f.code)
    (i : s.todo.head? = some (.mem op off cap)) :
    rawStep m s ≠ .error .bounds := by
  obtain ⟨_, _, _, _, _, bound⟩ := safe.loadsStores op off cap mem
  unfold rawStep
  split
  · exact fun h => nomatch h
  rw [i]
  simp only [fetch, bind, Except.bind, execute]
  cases ha : (if op.write then s.stack[1]? else s.stack.head?) with
  | none => exact fun h => nomatch h
  | some a =>
    cases hd : s.stack.head? with
    | none => exact fun h => nomatch h
    | some v => exact (bound _ (wf.pop _) a.bits v.bits).1

private theorem SafeFunc.raw_division {m : WasmModule} {s : WasmMachine} {p c w op g}
    (safe : SafeFunc p c s.f) (mem : WasmInsn.quot w op g ∈ s.f.code)
    (i : s.todo.head? = some (.quot w op g)) :
    rawStep m s ≠ .error .zero ∧ rawStep m s ≠ .error .overflow := by
  unfold rawStep
  split
  · constructor <;> exact fun h => nomatch h
  rw [i]
  simp only [fetch, bind, Except.bind, execute]
  cases s.stack[1]? with
  | none => constructor <;> exact fun h => nomatch h
  | some a =>
    cases s.stack.head? with
    | none => constructor <;> exact fun h => nomatch h
    | some b =>
      have h := safe.division w op g mem a.bits b.bits
      unfold DivSafe at h
      simp only
      cases v : divide w op g a.bits b.bits with
      | ok result => constructor <;> exact fun h => nomatch h
      | error t => rw [v] at h; simpa using h

private theorem guardReturn_ok (s : WasmMachine) : ∃ z, guardReturn s = .ok z ∧ z.mem.read = s.mem.read := by
  unfold guardReturn finish
  dsimp only
  split <;> exact ⟨_,rfl,rfl⟩

private theorem step_fault {m s e} (bad : step m s = .error e) : rawStep m s = .error e := by
  obtain ⟨z,h,_⟩ := guardReturn_ok s
  unfold step resolveGuard at bad
  split at bad
  · split at bad
    · rw [h] at bad; contradiction
    · cases bad; assumption
  · assumption

theorem SafeFunc.step_memory {m : WasmModule} {s : WasmMachine} {p c op off cap}
    (safe : SafeFunc p c s.f) (wf : MemWF p c s)
    (mem : WasmInsn.mem op off cap ∈ s.f.code)
    (i : s.todo.head? = some (.mem op off cap)) :
    step m s ≠ .error .bounds := fun h => safe.raw_memory wf mem i (step_fault h)

theorem SafeFunc.step_division {m : WasmModule} {s : WasmMachine} {p c w op g}
    (safe : SafeFunc p c s.f) (mem : WasmInsn.quot w op g ∈ s.f.code)
    (i : s.todo.head? = some (.quot w op g)) :
    step m s ≠ .error .zero ∧ step m s ≠ .error .overflow :=
  ⟨fun h => (safe.raw_division mem i).1 (step_fault h),
   fun h => (safe.raw_division mem i).2 (step_fault h)⟩

/-! ## Structured continuations

Only the depth and the frame allocation/initialization phase have to agree
at a branch target. The validation pass requires an empty operand stack. -/

variable {p : Policy} {c : Contract} {f : Func} {t u : Types} {i : WasmInsn}
  {xs : List WasmInsn} {s : WasmMachine} {m : WasmModule}

def Types.phase (t : Types) := (t.entered,t.initialized)

theorem transfer_body (ok : transfer p c f t i = some u) :
    bodyEffect p c f t i = some u ∧ t.closed = false ∧
    (t.leaving = true → i = .ret ∨ ∃ typeIdx, i = .returnCallIndirect typeIdx) := by
  simp only [transfer, typeEffect, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i guard
  refine ⟨ok,guard.1.1,fun h => ?_⟩
  rcases guard.2 with (h1 | h2) | h3
  · simp [h] at h1
  · cases i <;> first | exact .inl rfl | cases h2
  · cases i <;> first | exact .inr ⟨_, rfl⟩ | simp [isTailCall] at h3

private theorem nested (ok : bodyEffect p c f t i = some u) (depth : 0 < t.labels.length)
    (live : t.closed = false) :
    u.closed = false ∧ u.phase = t.phase ∧
    u.labels.length = (if i = .end then t.labels.length-1 else
      if i = .block ∨ i = .loop ∨ i = .ifThen then t.labels.length+1 else t.labels.length) := by
  have ne : t.labels ≠ [] := by intro h; simp [h] at depth
  cases i <;> simp [bodyEffect, Types.effect,guard,Option.bind_eq_some_iff,ne] at ok
  all_goals
    repeat' first | split at ok | (obtain ⟨_,ok⟩ := ok)
    all_goals try subst u
    all_goals simp [Types.phase,live] <;> omega

def Destination (p : Policy) (c : Contract) (f : Func) (phase : Bool × Nat)
    (n : Nat) (xs : List WasmInsn) : Prop :=
  xs ⊆ f.code ∧ ∃ t, Typed p c f t xs ∧ t.phase = phase ∧ t.labels.length = n ∧
    t.stack = [] ∧ t.origins = [] ∧ t.closed = false ∧ t.dead = false ∧ t.leaving = false

/-- Scanning over a nested body preserves the allocation phase. Both
    continuations actually occur in the checked code, including dead tails. -/
theorem Typed.scan_safe {n d : Nat} (code : Typed p c f t xs) (sub : xs ⊆ f.code)
    (depth : t.labels.length = n + d + 1) (live : t.closed = false) :
    ∃ alt rest, scan xs d = some (alt,rest) ∧
      Destination p c f t.phase (n+1) alt ∧ Destination p c f t.phase n rest := by
  induction code generalizing d with
  | done closed => simp [live] at closed
  | @cons t u i xs ok tail ih =>
    have body := (transfer_body ok).1
    have ⟨cl,ph,ht⟩ := nested body (by omega) live
    have sub' : xs ⊆ f.code := fun _ mem => sub (List.mem_cons_of_mem _ mem)
    have ne : t.labels ≠ [] := by intro e; simp [e] at depth
    rw [scan]
    split
    · subst i
      split
      · subst d
        simp [bodyEffect,ne,guard,Option.bind_eq_some_iff] at body
        obtain ⟨empty,rfl⟩ := body
        have nl := (transfer_body ok).2.2
        have leave : t.leaving = false := by
          cases h : t.leaving
          · rfl
          · rcases nl h with h' | ⟨_, h'⟩ <;> cases h'
        have ready := transfer_ready ok
        refine ⟨_,_,rfl,⟨sub,{t with dead := false, origins := []},.cons ?_ tail,
          rfl,by omega,empty,rfl,live,rfl,leave⟩,sub',_,tail,ph,by simp; omega,empty,rfl,cl,rfl,leave⟩
        simp [transfer,frameReady,typeEffect,bodyEffect,guard,ne,empty,live,leave]
        intro h; simpa [frameReady,h] using ready
      · simp at ht
        exact ph ▸ ih sub' (d := d-1) (by omega) cl
    · rename_i notEnd
      split
      · rename_i alt
        obtain ⟨rfl,rfl⟩ := alt
        simp at ht
        obtain ⟨a,b,h,_,after⟩ := ih sub' (d := 0) (by omega) cl
        have nl := (transfer_body ok).2.2
        have leave : t.leaving = false := by
          cases h : t.leaving
          · rfl
          · rcases nl h with h' | ⟨_, h'⟩ <;> cases h'
        simp [bodyEffect,guard,Option.bind_eq_some_iff] at body
        obtain ⟨⟨empty,_⟩,rfl⟩ := body
        exact ⟨xs,b,by simp [h],⟨sub',_,tail,ph,by omega,empty,rfl,cl,rfl,leave⟩,after⟩
      · rw [ite_eq_right notEnd] at ht
        rw [← ph]
        apply ih sub' _ cl
        split at ht <;> rename_i test <;> simp [test] <;> omega

/-- Each runtime label retains the checked restart (loop) or exit (block/if).
    Indexing by the remaining depth avoids any assumption about the branch. -/
def Links (p : Policy) (c : Contract) (f : Func) (phase : Bool × Nat) : List Label → Prop
  | [] => True
  | l :: ls =>
    (match l.restart with
    | some body => Destination p c f phase (ls.length+1) body
    | none => Destination p c f phase ls.length l.after) ∧ Links p c f phase ls

theorem Links.jump {ls phase d} (links : Links p c f phase ls) (depth : d < ls.length)
    (s : WasmMachine) :
    ∃ ys zs, branch {s with labels := ls} d = .ok {s with todo := ys, labels := zs} ∧
      Destination p c f phase zs.length ys ∧ Links p c f phase zs := by
  induction ls generalizing d with
  | nil => simp at depth
  | cons l ls ih =>
    have ⟨target,rest⟩ := (show _ ∧ Links p c f phase ls from links)
    cases d with
    | zero =>
      cases h : l.restart with
      | none => exact ⟨l.after,ls,by simp [branch,fetch,bind,Except.bind,h,pure,Except.pure],by simpa [h] using target,rest⟩
      | some body => exact ⟨body,l::ls,by simp [branch,fetch,bind,Except.bind,h,pure,Except.pure],by simpa [h] using target,links⟩
    | succ d =>
      obtain ⟨ys,zs,eq,goal,tail⟩ := ih rest (d := d) (by simpa using depth)
      exact ⟨ys,zs,by simpa [branch] using eq,goal,tail⟩

/-! ## Physical activation records -/

def Contract.external (c : Contract) : Contract := { c with grants := c.grants.filter externalGrant }

def Contract.active (c : Contract) (entered : Bool) : Contract :=
  if entered || c.frame == 0 then c else c.external

structure MemoryOK (p : Policy) (sp : Nat) (mem : Memory) : Prop where
  size : mem.size = p.pages * 65536
  pointer : mem.sp = sp
  data : ∀ d ∈ p.segments, ∀ i h, mem.read (d.addr+i) = d.bytes[i]'h

def Protected (c : Contract) (k : Nat) := c.grants.any (fun g => g.region.protects k) = true

theorem SafeFunc.protected_arg (safe : SafeFunc p c f) {k} (hk : Protected c k) :
    k < f.fp := by
  obtain ⟨⟨r,w⟩,mem,h⟩ := List.any_eq_true.mp hk
  have good := safe.grants _ mem
  have param : c.sig.args[k]? = some .i32 := by
    cases r <;> simp [Region.protects,grantOK] at h good
    · rcases h with rfl | rfl
      · exact good.1.1.1.1
      · exact good.1.1.1.2
    · subst k; exact good.1.1
  have := (List.getElem?_eq_some_iff.mp param).choose
  rw [← safe.abi] at this
  have := safe.fp
  omega

theorem same_span {z : WasmMachine} (same : ∀ k, Protected c k → z.localBits k = s.localBits k)
    (fp : ∀ n w, ⟨.frame n,w⟩ ∈ c.grants → z.localBits z.f.fp = s.localBits s.f.fp) :
    ∀ g ∈ c.grants, g.region.span z = g.region.span s := by
  rintro ⟨r,w⟩ hg
  have eq (k) (h : r.protects k) := same k (List.any_eq_true.mpr ⟨_,hg,h⟩)
  cases r with
  | slice b n _ => simp [Region.span,eq b (by simp [Region.protects]),eq n (by simp [Region.protects])]
  | ptr b _ => simp [Region.span,eq b (by simp [Region.protects])]
  | frame n => simp [Region.span,fp n w hg]
  | static _ _ => rfl

theorem MemWF.change {z : WasmMachine} (wf : MemWF p c s) (mem : MemoryOK p s.mem.sp z.mem)
    (same : ∀ g ∈ c.grants, g.region.span z = g.region.span s) : MemWF p c z := by
  refine ⟨mem.size, by rw [mem.pointer,mem.size,← wf.size]; exact wf.sp, ?_, ?_,
    wf.separate.imp_of_mem ?_, mem.data, ?_⟩
  · intro g hg
    rw [same g hg,mem.size,← wf.size]
    exact wf.bounds g hg
  · intro g hg
    rw [same g hg,mem.pointer]
    exact wf.stack g hg
  · intro g h hg hh sep
    rwa [same g hg,same h hh]
  · intro g hg
    rw [same g hg]
    exact wf.protectedData g hg

theorem MemWF.external_bounds {g} (wf : MemWF p c.external s) (hg : g ∈ c.external.grants) :
    (g.region.span s).base + (g.region.span s).len ≤ p.floor := by
  have ext := (List.mem_filter.mp hg).2
  have stack := wf.stack _ hg
  rcases g with ⟨r,w⟩
  cases r <;> first | exact stack | contradiction

theorem MemWF.external (wf : MemWF p c s) : MemWF p c.external s := by
  refine ⟨wf.size, wf.sp, fun g hg => wf.bounds g (List.mem_filter.mp hg).1,
    fun g hg => wf.stack g (List.mem_filter.mp hg).1,
    List.pairwise_filter.mpr (wf.separate.imp fun h _ _ => h), wf.rodata,
    fun g hg => wf.protectedData g (List.mem_filter.mp hg).1⟩

theorem MemWF.leave {z : WasmMachine} (safe : SafeFunc p c f) (wf : MemWF p c s)
    (fp : s.localBits s.f.fp = s.mem.sp)
    (spEq : z.mem.sp = s.mem.sp + c.frame) (szEq : z.mem.size = s.mem.size)
    (rdEq : z.mem.read = s.mem.read) (locEq : z.locals = s.locals) :
    MemWF p c.external z := by
  have hi : z.mem.sp ≤ z.mem.size := by
    by_cases h0 : c.frame = 0
    · rw [spEq, h0, szEq, Nat.add_zero]; exact wf.sp.2
    · have hg : ⟨.frame c.frame, true⟩ ∈ c.grants := by
        rw [safe.frames]; simp [h0]
      have hb := wf.bounds _ hg
      simp only [Region.span, fp] at hb
      omega
  have same : ∀ g ∈ c.external.grants, g.region.span z = g.region.span s := by
    intro g hg
    have ext := (List.mem_filter.mp hg).2
    rcases g with ⟨r, w⟩
    cases r with
    | slice b n st => simp [Region.span, WasmMachine.localBits, locEq]
    | ptr b sz => simp [Region.span, WasmMachine.localBits, locEq]
    | static b sz => rfl
    | frame _ => simp [externalGrant] at ext
  refine ⟨szEq.trans wf.size, ⟨by have := wf.sp.1; omega, hi⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg; rw [same g hg, szEq]; exact wf.bounds g (List.mem_filter.mp hg).1
  · intro g hg
    have ext := (List.mem_filter.mp hg).2
    have st := wf.stack g (List.mem_filter.mp hg).1
    rw [same g hg]
    rcases g with ⟨r, w⟩
    cases r <;> first | exact st | contradiction
  · apply List.pairwise_filter.mpr
    exact wf.separate.imp_of_mem fun {g h} hg hh sep eg eh => by
      rwa [same g (List.mem_filter.mpr ⟨hg, eg⟩), same h (List.mem_filter.mpr ⟨hh, eh⟩)]
  · rw [rdEq]; exact wf.rodata
  · intro g hg; rw [same g hg]; exact wf.protectedData g (List.mem_filter.mp hg).1

theorem callOK_external {caller callee origins} (ok : callOK caller callee origins = true) :
    callOK caller.external callee origins = true := by
  simp only [callOK] at ok ⊢
  split at ok
  · contradiction
  next grants h =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok ⊢
    refine ⟨fun g hg => ?_, ok.2⟩
    have auth := ok.1 g hg
    unfold delegated at auth ⊢
    split at auth
    · rfl
    · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at auth ⊢
      obtain ⟨a, ha, r, w⟩ := auth
      refine ⟨a, List.mem_filter.mpr ⟨ha, ?_⟩, r, w⟩
      rcases a with ⟨ar, aw⟩
      rcases g with ⟨gr, gw⟩
      dsimp only at r
      cases gr <;> simp [externalGrant, r] at *

theorem DelegatedSpan.of_external {p c s r w} (h : DelegatedSpan p c.external s r w) :
    DelegatedSpan p c s r w :=
  ⟨h.bounds, h.belowStack, h.protectedData,
    let ⟨a, ha, e⟩ := h.source; ⟨a, (List.mem_filter.mp ha).1, e⟩⟩

theorem tailCallState_origins {s : WasmMachine} {origins : List (Option Nat)} {f : Func}
    {x : Value} {xs : List Value}
    (st : s.stack = x :: xs)
    (enough : f.sig.args.length ≤ origins.tail.length) (height : origins.length = s.stack.length)
    (values : ∀ i k : Nat, origins[i]?.join = some k →
      (s.stack[i]?.map Value.bits).getD 0 = s.localBits k)
    (i k : Nat) (arg : ((origins.tail.take f.sig.args.length).reverse[i]?).join = some k) :
    (tailCallState { s with stack := xs } f).localBits i = s.localBits k := by
  cases origins with
  | nil => simp [st] at height
  | cons o os =>
    have ht : os.length = xs.length := by simp [st] at height; exact height
    have hvals : ∀ j k : Nat, os[j]?.join = some k →
        (({ s with stack := xs } : WasmMachine).stack[j]?.map Value.bits).getD 0 =
          ({ s with stack := xs } : WasmMachine).localBits k := fun j k hj => by
      simpa [st, WasmMachine.localBits] using values (j + 1) k hj
    exact callState_origins (s := { s with stack := xs }) (origins := os) enough ht hvals i k arg

theorem MemWF.allocate {z : WasmMachine} (safe : SafeFunc p c f)
    (layout : SafeWasmModule p m) (wf : MemWF p c.external s) (pos : c.frame ≠ 0)
    (space : p.floor ≤ z.mem.sp) (fp : z.localBits z.f.fp = z.mem.sp)
    (top : z.mem.sp + c.frame = s.mem.sp)
    (size : z.mem.size = s.mem.size) (readEq : z.mem.read = s.mem.read)
    (same : ∀ g ∈ c.external.grants, g.region.span z = g.region.span s) :
    MemWF p c z := by
  have frames : c.grants = ⟨.frame c.frame,true⟩ :: c.external.grants := by
    simpa only [ite_eq_right pos,List.singleton_append,Contract.external] using safe.frames
  have cap := wf.sp
  refine ⟨size.trans wf.size,⟨space,by omega⟩,?_,?_,?_,by rw [readEq]; exact wf.rodata,?_⟩
  · rw [frames]
    intro g hg
    rcases List.mem_cons.mp hg with rfl | h
    · simp only [Region.span,fp,top,size]; exact cap.2
    · rw [same g h,size]; exact wf.bounds g h
  · rw [frames]
    intro g hg
    rcases List.mem_cons.mp hg with rfl | h
    · exact ⟨fp,rfl⟩
    · rw [same g h]
      have ext := (List.mem_filter.mp h).2
      have old := wf.stack _ h
      rcases g with ⟨r,w⟩
      cases r <;> first | exact old | contradiction
  · rw [frames,List.pairwise_cons]
    constructor
    · intro g hg
      right
      rw [same g hg]
      exact .inr (Nat.le_trans (wf.external_bounds hg) (Nat.le_trans space (Nat.le_of_eq fp.symm)))
    · apply wf.separate.imp_of_mem
      intro g h hg hh sep
      rwa [same g hg,same h hh]
  · rw [frames]
    intro g hg
    rcases List.mem_cons.mp hg with rfl | h
    · intro _ d hd
      exact .inr (Nat.le_trans (layout.layout.2.2.1 d hd) (Nat.le_trans space (Nat.le_of_eq fp.symm)))
    · rw [same g h]; exact wf.protectedData g h

theorem SafeFunc.onEntry (safe : SafeFunc p c f) (wf : MemWF p c.external s) :
    MemWF p (c.active false) s := by
  by_cases h : c.frame = 0
  · have eq : c = c.external := by
      have g := safe.frames
      simp only [ite_eq_left h,List.nil_append] at g
      exact congrArg (fun gs => {c with grants := gs}) g
    simp only [Contract.active,h,beq_self_eq_true,Bool.or_true,ite_true]
    exact eq.symm ▸ wf
  · simpa [Contract.active,h] using wf

/-- Reconstruct the actual callee precondition, including physical separation,
    from the substituted local.get origins. -/
theorem delegated_entry {a : Contract} {z : WasmMachine} (wf : MemWF p c s) (mem : z.mem = s.mem)
    (auth : ∀ x ∈ a.grants.filterMap (authority z), DelegatedSpan p c s x.1 x.2)
    (sep : (a.grants.filterMap (authority z)).Pairwise (fun x y => x.2 ∨ y.2 → x.1.disjoint y.1)) :
    MemWF p a.external z := by
  have grants : ∀ g ∈ a.external.grants, DelegatedSpan p c s (g.region.span z) g.writable := by
    intro g hg
    obtain ⟨h,e⟩ := List.mem_filter.mp hg
    exact auth (g.region.span z,g.writable) (List.mem_filterMap.mpr ⟨g,h,by simp [authority,e]⟩)
  refine ⟨by rw [mem]; exact wf.size,by rw [mem]; exact wf.sp,?_,?_,?_,
    by rw [mem]; exact wf.rodata,fun g hg => (grants _ hg).protectedData⟩
  · intro g hg; rw [mem]; exact (grants _ hg).bounds
  · intro g hg
    have ext := (List.mem_filter.mp hg).2
    have below := (grants _ hg).belowStack
    rcases g with ⟨r,w⟩
    cases r <;> first | exact below | contradiction
  · apply List.pairwise_filter.mpr
    refine (List.pairwise_filterMap.mp sep).imp ?_
    intro g h dis eg eh
    have ok := dis (g.region.span z,g.writable) (by simp [authority,eg])
      (h.region.span z,h.writable) (by simp [authority,eh])
    by_cases w : g.writable ∨ h.writable
    · exact .inr (ok w)
    · left; simpa using w

/-! ## Preservation of the operand stack and local origins -/

structure Operands (c : Contract) (t : Types) (s : WasmMachine) : Prop where
  types : s.stack.map Value.ty = t.stack
  height : t.origins.length = s.stack.length
  origins : ∀ i k : Nat, t.origins[i]?.join = some k →
    Protected c k ∧ (s.stack[i]?.map Value.bits).getD 0 = s.localBits k

/-- External authority is inherited transitively from the exported entry.
    A child may drop write permission, but cannot acquire it. -/
structure Scope (p : Policy) (limits : List (Span × Bool)) (c : Contract) (s : WasmMachine) : Prop where
  policy : c ∈ p.funcs
  grants : ∀ g ∈ c.grants, externalGrant g →
    ∃ w, (g.region.span s,w) ∈ limits ∧ (g.writable → w)

variable {limits : List (Span × Bool)}

theorem Scope.copy {z : WasmMachine} (scope : Scope p limits c s)
    (same : ∀ k, Protected c k → z.localBits k = s.localBits k) : Scope p limits c z := by
  refine ⟨scope.policy,?_⟩
  intro g hg ext
  have eq : g.region.span z = g.region.span s := by
    apply same_span (c := c.external) _ _ g (List.mem_filter.mpr ⟨hg,ext⟩)
    · intro k hk
      obtain ⟨a,ha,h⟩ := List.any_eq_true.mp hk
      exact same _ (List.any_eq_true.mpr ⟨a,(List.mem_filter.mp ha).1,h⟩)
    · intro n w h
      exact nomatch (List.mem_filter.mp h).2
  rw [eq]
  exact scope.grants _ hg ext

theorem Scope.delegate {z : WasmMachine} {callee : Contract} (scope : Scope p limits c s)
    (member : callee ∈ p.funcs)
    (auth : ∀ x ∈ callee.grants.filterMap (authority z), DelegatedSpan p c s x.1 x.2) :
    Scope p limits callee z := by
  refine ⟨member,?_⟩
  intro g hg ext
  have h := auth (g.region.span z,g.writable) (List.mem_filterMap.mpr ⟨g,hg,by simp [authority,ext]⟩)
  obtain ⟨a,ha,ea,eq,write⟩ := h.source
  obtain ⟨w,mem,mode⟩ := scope.grants a ha ea
  dsimp only at eq
  exact ⟨w,eq ▸ mem,fun perm => mode (write perm)⟩

structure Active (p : Policy) (limits : List (Span × Bool)) (c : Contract) (t : Types) (s : WasmMachine) : Prop where
  safe : SafeFunc p c s.f
  scope : Scope p limits c s
  running : s.done = false
  closed : t.closed = false
  live : t.dead = false
  stay : t.leaving = false
  wf : MemWF p (c.active t.entered) s
  size : s.frameSize = if t.entered then c.frame else 0
  entered : t.entered = true → s.localBits s.f.fp = s.mem.sp
  fresh : t.entered = false → t.initialized = 0
  init : s.initialized = t.initialized
  depth : t.labels.length = s.labels.length
  links : Links p c s.f t.phase s.labels
  locals : s.locals.map Value.ty = s.f.sig.args ++ s.f.locals
  args : Operands c t s

theorem Active.full (a : Active p limits c t s) (h : t.initialized = c.frame) : MemWF p c s := by
  have yes : (t.entered || c.frame == 0) = true := by
    cases e : t.entered
    · simp [← h,a.fresh e]
    · rfl
  simpa only [Contract.active,yes,ite_true] using a.wf

theorem Active.memory (a : Active p limits c t s) : MemoryOK p s.mem.sp s.mem :=
  ⟨a.wf.size,rfl,a.wf.rodata⟩

theorem Active.change (a : Active p limits c t s) (mem : Memory) (ok : MemoryOK p s.mem.sp mem) :
    Active p limits c t {s with mem} :=
  { a with scope := a.scope.copy (fun _ _ => rfl)
           args := ⟨a.args.types,a.args.height,a.args.origins⟩
           wf := a.wf.change ok (fun g _ => by cases g.region <;> rfl)
           entered := fun h => (a.entered h).trans ok.pointer.symm }

theorem Active.stack (a : Active p limits c t s) {u : Types} {vs : List Value}
    (same : u.phase = t.phase) (labels : u.labels = t.labels)
    (open' : u.closed = false) (live : u.dead = false) (stay : u.leaving = false)
    (operands : Operands c u {s with stack := vs}) :
    Active p limits c u {s with stack := vs} := by
  obtain ⟨en,init⟩ := Prod.mk.inj same
  refine { a with
    scope := a.scope.copy (fun _ _ => rfl), closed := open', live, stay, args := operands, wf := ?_, size := by rw [en]; exact a.size,
    entered := by rw [en]; exact a.entered, fresh := by rw [en,init]; exact a.fresh,
    init := a.init.trans init.symm, depth := by rw [labels]; exact a.depth, links := by rw [same]; exact a.links }
  rw [en]
  exact a.wf.change a.memory (fun g _ => by cases g.region <;> rfl)

theorem Active.effect {pop push : List WasmValType} (a : Active p limits c t s)
    (ok : t.effect pop push = some u) :
    (s.stack.take pop.length).map Value.ty = pop ∧ pop.length ≤ s.stack.length ∧
    ∀ vs : List Value, vs.map Value.ty = push →
      Active p limits c u {s with stack := vs ++ s.stack.drop pop.length} := by
  simp [Types.effect,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨take,rfl⟩ := ok
  have h := congrArg List.length take
  simp [← a.args.types] at h
  refine ⟨by rw [List.map_take,a.args.types,take],by omega,?_⟩
  rintro vs rfl
  apply a.stack
  · rfl
  · rfl
  · exact a.closed
  · exact a.live
  · exact a.stay
  refine ⟨by simp [a.args.types],by simp [a.args.height],?_⟩
  intro i k origin
  by_cases lt : i < vs.length
  · rw [List.getElem?_append_left (by simpa),List.getElem?_replicate] at origin
    simp [lt] at origin
  · rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop] at origin
    simp only [List.length_map,List.length_replicate] at origin
    dsimp only
    rw [List.getElem?_append_right (by omega),List.getElem?_drop]
    exact a.args.origins _ _ origin

theorem Active.set (a : Active p limits c t s) {k : Nat} {v : Value}
    (lt : k < s.f.fp) (free : ¬ Protected c k) (ty : (s.f.sig.args ++ s.f.locals)[k]? = some v.ty) :
    Active p limits c t {s with locals := s.locals.set k v} := by
  let z := {s with locals := s.locals.set k v}
  have same (j) (ne : k ≠ j) : z.localBits j = s.localBits j := by
    simp only [z,WasmMachine.localBits,List.getElem?_set_ne ne]
  have copy (j) (h : Protected c j) := same j (by rintro rfl; contradiction)
  refine { a with
    scope := a.scope.copy copy, wf := ?_, entered := fun h => (same _ (Nat.ne_of_lt lt)).trans (a.entered h),
    locals := ?_, args := ⟨a.args.types,a.args.height,?_⟩ }
  · apply a.wf.change (z := z) a.memory
    apply same_span _ (fun _ _ _ => same _ (Nat.ne_of_lt lt))
    intro j hj
    apply copy
    obtain ⟨g,hg,eq⟩ := List.any_eq_true.mp hj
    refine List.any_eq_true.mpr ⟨g,?_,eq⟩
    unfold Contract.active at hg
    split at hg
    · exact hg
    · exact (List.mem_filter.mp hg).1
  · obtain ⟨h,eq⟩ := List.getElem?_eq_some_iff.mp ty
    simp only [List.map_set,a.locals,← eq,List.set_getElem_self h]
  · intro i j h
    have ⟨prot,val⟩ := a.args.origins i j h
    exact ⟨prot,val.trans (copy j prot).symm⟩

theorem Active.get (a : Active p limits c t s) {k : Nat} {v : Value} (h : s.locals[k]? = some v) :
    Active p limits c {t with
      stack := v.ty :: t.stack,
      origins := (if c.grants.any (fun g => g.region.protects k) then some k else none) :: t.origins}
      {s with stack := v :: s.stack} := by
  apply a.stack
  · rfl
  · rfl
  · exact a.closed
  · exact a.live
  · exact a.stay
  refine ⟨by simp [a.args.types],by simp [a.args.height],?_⟩
  intro i j hj
  cases i with
  | zero =>
    simp at hj
    obtain ⟨prot,rfl⟩ := hj
    exact ⟨List.any_eq_true.mpr prot,by simp [WasmMachine.localBits,h]⟩
  | succ i => exact a.args.origins i j hj

theorem Active.goto (a : Active p limits c t s) {ys} {ls : List Label}
    (dest : Destination p c s.f t.phase ls.length ys)
    (links : Links p c s.f t.phase ls) :
    ∃ u, Active p limits c u {s with stack := [], todo := ys, labels := ls} ∧ Typed p c s.f u ys ∧ ys ⊆ s.f.code := by
  obtain ⟨sub,u,typed,phase,depth,stack,origins,closed,live,stay⟩ := dest
  obtain ⟨en,init⟩ := Prod.mk.inj phase
  refine ⟨u,⟨a.safe,a.scope.copy (fun _ _ => rfl),a.running,closed,live,stay,?_,by rw [en]; exact a.size,
    by rw [en]; exact a.entered,by rw [en,init]; exact a.fresh,a.init.trans init.symm,
    depth,by rw [phase]; exact links,a.locals,⟨stack.symm,by simp [origins],by simp [origins]⟩⟩,typed,sub⟩
  rw [en]
  exact a.wf.change a.memory (fun g _ => by cases g.region <;> rfl)

theorem Active.tail (a : Active p limits c t s) : Active p limits c t {s with todo := s.todo.tail} :=
  { a with scope := a.scope.copy (fun _ _ => rfl), wf := a.wf.pop 0, args := ⟨a.args.types,a.args.height,a.args.origins⟩ }

def entryState (f : Func) (args : List Value) (mem : Memory) (calls : List Activation) : WasmMachine :=
  { f, locals := args ++ f.locals.map (fun ty => ⟨ty,0⟩), todo := f.code, mem, calls }

theorem SafeFunc.entry {args mem calls} (safe : SafeFunc p c f) (types : args.map Value.ty = f.sig.args)
    (wf : MemWF p c.external (entryState f args mem calls))
    (scope : Scope p limits c (entryState f args mem calls)) :
    Active p limits c {} (entryState f args mem calls) :=
  ⟨safe,scope,rfl,rfl,rfl,rfl,safe.onEntry wf,rfl,by simp,by simp,rfl,rfl,trivial,
    by simp [entryState,types,Function.comp_def],rfl,rfl,by simp⟩

structure AtCode (p : Policy) (limits : List (Span × Bool)) (c : Contract) (t : Types) (s : WasmMachine) : Prop extends Active p limits c t s where
  code : Typed p c s.f t s.todo
  sub : s.todo ⊆ s.f.code

def resume (a : Activation) (rest : List Activation) (vs : List Value) (mem : Memory) : WasmMachine :=
  { toActivation := {a with stack := vs ++ a.stack}, mem, calls := rest }

/-- A suspended caller is valid for *every* correctly typed return value
    and every memory preserving the size, stack pointer and constant data.
    This is the induction invariant across arbitrary call depth. -/
inductive Calls (p : Policy) (limits : List (Span × Bool)) (root : Nat) (result : List WasmValType) :
    List Activation → Nat → List WasmValType → Prop where
  | base : Calls p limits root result [] root result
  | push {a rest sp ty} :
      (∀ vs mem, vs.map Value.ty = ty → MemoryOK p sp mem →
        ∃ c t, AtCode p limits c t (resume a rest vs mem)) →
      Calls p limits root result rest (sp + a.frameSize) a.f.sig.result.toList →
      Calls p limits root result (a :: rest) sp ty

variable {root : Nat} {result : List WasmValType}

inductive SafeState (p : Policy) (limits : List (Span × Bool)) (root : Nat) (result : List WasmValType) : WasmMachine → Prop where
  | running {c : Contract} {t : Types} {s : WasmMachine} : AtCode p limits c t s →
      Calls p limits root result s.calls (s.mem.sp+s.frameSize) s.f.sig.result.toList → SafeState p limits root result s
  | returning {s : WasmMachine} : s.done = false → s.todo.head? = some .ret →
      s.stack.map Value.ty = s.f.sig.result.toList → MemoryOK p s.mem.sp s.mem →
      Calls p limits root result s.calls s.mem.sp s.f.sig.result.toList → SafeState p limits root result s
  | tailCalling {c : Contract} {t : Types} {typeIdx : Nat} {s : WasmMachine} :
      s.done = false → s.todo.head? = some (.returnCallIndirect typeIdx) →
      WasmInsn.returnCallIndirect typeIdx ∈ s.f.code →
      SafeFunc p c s.f → Scope p limits c s → MemWF p c.external s →
      Operands c t s → (s.frameSize = 0 ∨ s.localBits s.f.fp + s.frameSize = s.mem.sp) →
      t.leaving = true →
      (∃ u, bodyEffect p c s.f t (.returnCallIndirect typeIdx) = some u) →
      Calls p limits root result s.calls s.mem.sp s.f.sig.result.toList →
      SafeState p limits root result s
  | finished {s : WasmMachine} : s.done = true → s.calls = [] → MemoryOK p root s.mem →
      s.stack.map Value.ty = result → SafeState p limits root result s

theorem finish_safe (stack : s.stack.map Value.ty = s.f.sig.result.toList)
    (mem : MemoryOK p s.mem.sp s.mem) (calls : Calls p limits root result s.calls s.mem.sp s.f.sig.result.toList) :
    ∃ z, finish s = .ok z ∧ SafeState p limits root result z := by
  have len := congrArg List.length stack
  rw [List.length_map] at len
  generalize eq : s.calls = ls at calls
  unfold finish
  rw [eq,List.take_of_length_le (Nat.le_of_eq len)]
  generalize he : s.mem.sp = sp at calls mem
  generalize ht : s.f.sig.result.toList = ty at stack calls
  cases calls with
  | base => exact ⟨_,rfl,.finished rfl rfl mem stack⟩
  | push cont tail =>
    obtain ⟨c,t,ok⟩ := cont s.stack s.mem stack mem
    refine ⟨_,rfl,.running ok ?_⟩
    rw [← he] at tail
    exact tail

/-- Byte interval and write permission at the point of the actual access. -/
def Authorized (p : Policy) (c : Contract) (s : WasmMachine) (addr n : Nat) (write : Bool) : Prop :=
  MemWF p c s ∧ addr+n ≤ s.mem.size ∧
  ∃ g ∈ c.grants, (write → g.writable) ∧ (g.region.span s).permits addr n = true

def Effects (p : Policy) (m : WasmModule) (c : Contract) (s : WasmMachine)
    (i : WasmInsn) (z : WasmMachine) : Prop :=
  let bits := fun k : Nat => (s.stack[k]?.map Value.bits).getD 0
  match i with
  | .mem op off _ => Authorized p c s (bits (if op.write then 1 else 0)+off) op.bytes op.write
  | .zeroFrame n => Authorized p c s (s.localBits s.f.fp) n true
  | .quot w op _ => divFault w op (bits 1) (bits 0) = false
  | .divConst w op k => divFault w op (bits 0) (word w k).bits = false
  | .call k => ∃ callee fn, p.funcs[k]? = some callee ∧ m.funcs[k]? = some fn ∧
      SafeFunc p callee fn ∧ z = callState s fn ∧ MemWF p callee.external z ∧
      (∀ x ∈ callee.grants.filterMap (authority z), DelegatedSpan p c s x.1 x.2)
  | .returnCallIndirect typeIdx =>
      ∃ idx rest fidx callee fn proto,
        s.stack = idx :: rest ∧ m.table[idx.bits]? = some fidx ∧
        p.funcs[fidx]? = some callee ∧ m.funcs[fidx]? = some fn ∧
        p.funcs[typeIdx]? = some proto ∧ fn.sig = proto.sig ∧
        SafeFunc p callee fn ∧ z = tailCallState { s with stack := rest } fn ∧
        MemWF p callee.external z ∧
        (∀ x ∈ callee.grants.filterMap (authority z), DelegatedSpan p c s x.1 x.2)
  | .ret => finish s = .ok z
  | .end => s.labels = [] → finish s = .ok z
  | _ => True

def Progress (p : Policy) (limits : List (Span × Bool)) (m : WasmModule) (root : Nat) (result : List WasmValType)
    (c : Contract) (s : WasmMachine) (i : WasmInsn) : Prop :=
  execute m s i = .error .explicit ∨
    ∃ z, execute m s i = .ok z ∧ Effects p m c s i z ∧ SafeState p limits root result z

structure Next (p : Policy) (limits : List (Span × Bool)) (root : Nat) (result : List WasmValType) (c : Contract)
    (s : WasmMachine) (u : Types) : Prop where
  code : Typed p c s.f u s.todo
  sub : s.todo ⊆ s.f.code
  calls : Calls p limits root result s.calls (s.mem.sp+s.frameSize) s.f.sig.result.toList

theorem Next.stack (n : Next p limits root result c s u) {vs}
    (a : Active p limits c u {s with stack := vs}) : SafeState p limits root result {s with stack := vs} :=
  .running ⟨a,n.code,n.sub⟩ n.calls

theorem Progress.produce {pop push} (a : Active p limits c t s) (n : Next p limits root result c s u)
    (ok : t.effect pop push = some u) (vs : List Value) (ty : vs.map Value.ty = push)
    (eq : execute m s i = .ok {s with stack := vs ++ s.stack.drop pop.length})
    (good : Effects p m c s i {s with stack := vs ++ s.stack.drop pop.length}) :
    Progress p limits m root result c s i :=
  .inr ⟨_,eq,good,n.stack ((a.effect ok).2.2 vs ty)⟩

theorem Progress.binary {l r ty} (a : Active p limits c t s) (n : Next p limits root result c s u)
    (ok : t.effect [l,r] [ty] = some u) (op : Nat → Nat → Value)
    (returns : ∀ x y, (op x y).ty = ty)
    (eq : ∀ x y rest, s.stack = x :: y :: rest →
      execute m s i = .ok {s with stack := op y.bits x.bits :: rest})
    (good : ∀ z, Effects p m c s i z) : Progress p limits m root result c s i := by
  have ht := (a.effect ok).2.1
  match h : s.stack with
  | [] | [_] => simp [h] at ht
  | x :: y :: rest =>
    apply Progress.produce a n ok [op y.bits x.bits] (by simp [returns]) _ (good _)
    simpa [h] using eq x y rest h

theorem div_result {w op g x y} (safe : DivSafe w op g x y) :
    divide w op g x y = .error .explicit ∨
      ∃ z, divide w op g x y = .ok z ∧ z.ty = w.ty ∧ divFault w op x y = false := by
  by_cases guard : (g && divFault w op x y) = true
  · left; simp only [divide,guard,ite_true]; rfl
  by_cases zero : (y == 0) = true
  · exact False.elim (safe.1 (by simp only [divide,guard,zero,ite_true]; rfl))
  by_cases fault : divFault w op x y = true
  · exact False.elim (safe.2 (by simp only [divide,guard,zero]; simp only [fault,ite_true]; rfl))
  right
  simp only [divide,guard,zero]
  simp only [fault]
  exact ⟨_,rfl,rfl,by simp⟩

theorem Progress.quot {w op g} (a : Active p limits c t s) (n : Next p limits root result c s u)
    (ok : t.effect [w.ty,w.ty] [w.ty] = some u) (mem : .quot w op g ∈ s.f.code) :
    Progress p limits m root result c s (.quot w op g) := by
  have ht := (a.effect ok).2.1
  match h : s.stack with
  | [] | [_] => simp [h] at ht
  | x :: y :: rest =>
    rcases div_result (a.safe.division _ _ _ mem y.bits x.bits) with trap | ⟨v,eq,ty,good⟩
    · left; simp [execute,h,fetch,bind,Except.bind,trap]
    · apply Progress.produce a n ok [v] (by simp [ty])
      · simp [execute,h,fetch,bind,Except.bind,eq,pure,Except.pure]
      · simpa [Effects,h] using good

theorem Progress.divConst {w op k} (a : Active p limits c t s) (n : Next p limits root result c s u)
    (ok : t.effect [w.ty] [w.ty] = some u) (mem : .divConst w op k ∈ s.f.code) :
    Progress p limits m root result c s (.divConst w op k) := by
  have ht := (a.effect ok).2.1
  match h : s.stack with
  | [] => simp [h] at ht
  | x :: rest =>
    rcases div_result (a.safe.constantDiv _ _ _ mem x.bits) with trap | ⟨v,eq,ty,good⟩
    · left; simp [execute,h,fetch,bind,Except.bind,trap]
    · apply Progress.produce a n ok [v] (by simp [ty])
      · simp [execute,h,fetch,bind,Except.bind,eq,pure,Except.pure]
      · simpa [Effects,h] using good

theorem Active.access_safe {op off cap} (a : Active p limits c t s)
    (ready : t.initialized = c.frame) (safe : AccessSafe p c op off cap) (addr data n : Nat) :
    let b := {s with stack := s.stack.drop n}
    access b op off cap addr data = .error .explicit ∨
      Authorized p c s (addr+off) op.bytes op.write ∧
      (if op.write then
        ∃ mem, access b op off cap addr data = .ok {b with mem} ∧ MemoryOK p s.mem.sp mem
       else ∃ v, access b op off cap addr data = .ok {b with stack := v :: b.stack} ∧ v.ty = op.ty) := by
  let b := {s with stack := s.stack.drop n}
  have full := a.full ready
  have wf : MemWF p c b := full.change a.memory (fun g _ => by cases g.region <;> rfl)
  obtain ⟨g,hg,slack,rfl,write,bound⟩ := safe
  by_cases test : (g.region.span b).permits addr slack = true
  · have ⟨lo,hi⟩ := (bound b wf addr data).2 test
    have fit := Nat.le_trans hi (wf.bounds _ hg)
    have perm : (g.region.span b).permits (addr+off) op.bytes = true := by
      simp only [Span.permits,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨lo,hi⟩
    have same : g.region.span b = g.region.span s := by cases g.region <;> rfl
    refine .inr ⟨⟨full,fit,g,hg,write,by rwa [← same]⟩,?_⟩
    have no : ¬ b.mem.size < addr+off+op.bytes := by omega
    have init : initializedRead b (some (g.region,slack)) (addr+off) op.bytes = true := by
      have eq : b.initialized = c.frame := a.init.trans ready
      have le : b.frameSize ≤ b.initialized := by rw [eq]; change s.frameSize ≤ _; rw [a.size]; split <;> omega
      have frame := wf.stack _ hg
      cases h : g.region <;> simp [initializedRead,le]
      rw [h] at frame perm
      simpa only [Region.span,eq,frame.2] using perm
    dsimp only
    split
    · rename_i wr
      let mem := s.mem.store (addr+off) op.bytes data
      have done : access b op off (some (g.region,slack)) addr data = .ok {b with mem} := by
        simp only [access,test,no,wr,ite_true,ite_false]
        rfl
      exact ⟨mem,done,wf.size,rfl,AccessSafe.preserves_rodata ⟨g,hg,slack,rfl,write,bound⟩ wf done⟩
    · rename_i rd
      change ∃ v, access b op off (some (g.region,slack)) addr data = .ok {b with stack := v :: b.stack} ∧ _
      simp only [access,test,no,rd,init,ite_true,ite_false,pure,Except.pure]
      refine ⟨_,rfl,?_⟩
      cases op <;> rfl
  · left
    change access b op off (some (g.region,slack)) addr data = _
    simp [access,test]
    rfl

theorem Progress.mem {op off cap} (a : Active p limits c t s) (n : Next p limits root result c s u)
    (ok : transfer p c s.f t (.mem op off cap) = some u) (mem : .mem op off cap ∈ s.f.code) :
    Progress p limits m root result c s (.mem op off cap) := by
  have ready := transfer_ready ok
  simp [frameReady] at ready
  have body := (transfer_body ok).1
  simp [bodyEffect,guard,Option.bind_eq_some_iff] at body
  have safe := a.safe.loadsStores _ _ _ mem
  have effect := body.2
  split at effect
  · rename_i wr
    have ht := (a.effect effect).2.1
    match h : s.stack with
    | [] | [_] => simp [h] at ht
    | x :: y :: rest =>
      have stepEq : execute m s (.mem op off cap) =
          access {s with stack := s.stack.drop 2} op off cap y.bits x.bits := by
        simp [execute,wr,h,fetch,bind,Except.bind]
      rcases a.access_safe ready safe y.bits x.bits 2 with trap | ⟨auth,done⟩
      · exact .inl (stepEq.trans trap)
      rw [ite_eq_left wr] at done
      obtain ⟨mem,eq,post⟩ := done
      have next := ((a.change mem post).effect effect).2.2 [] rfl
      refine .inr ⟨_,stepEq.trans eq,by simpa [Effects,h,wr] using auth,.running ⟨next,n.code,n.sub⟩ ?_⟩
      dsimp only
      rw [post.pointer]; exact n.calls
  · rename_i rd
    have ht := (a.effect effect).2.1
    match h : s.stack with
    | [] => simp [h] at ht
    | x :: rest =>
      have stepEq : execute m s (.mem op off cap) =
          access {s with stack := s.stack.drop 1} op off cap x.bits x.bits := by
        simp [execute,rd,h,fetch,bind,Except.bind]
      rcases a.access_safe ready safe x.bits x.bits 1 with trap | ⟨auth,done⟩
      · exact .inl (stepEq.trans trap)
      rw [ite_eq_right rd] at done
      obtain ⟨v,eq,ty⟩ := done
      exact .inr ⟨_,stepEq.trans eq,by simpa [Effects,h,rd] using auth,n.stack ((a.effect effect).2.2 [v] (by simp [ty]))⟩

theorem Progress.call {k} (layout : SafeWasmModule p m) (a : Active p limits c t s)
    (n : Next p limits root result c s u) (ok : transfer p c s.f t (.call k) = some u) :
    Progress p limits m root result c s (.call k) := by
  have init := transfer_ready ok
  simp [frameReady] at init
  have body := (transfer_body ok).1
  simp [bodyEffect,guard,Option.bind_eq_some_iff] at body
  obtain ⟨callee,target,_,effect⟩ := body
  obtain ⟨hk,eq⟩ := List.getElem?_eq_some_iff.mp target
  have bound : k < m.funcs.length := by rw [layout.count]; exact hk
  let fn := m.funcs[k]
  have found : m.funcs[k]? = some fn := List.getElem?_eq_getElem bound
  have safe : SafeFunc p callee fn := layout.functions _ _ (List.mem_iff_getElem.mpr
    ⟨k,by rw [List.length_zip]; omega,by simp [fn,eq]⟩)
  rw [← safe.abi] at effect
  have ⟨taken,len,_⟩ := a.effect effect
  simp only [List.length_reverse] at len taken
  have ⟨auth,sep⟩ := Typed.call_safe (.cons ok n.code) target (a.full init) safe.abi
    (by rw [a.args.height]; exact len) a.args.height (fun i j h => (a.args.origins i j h).2)
  have wf := delegated_entry (z := callState s fn) (a := callee) (a.full init) rfl auth sep
  have types : (s.stack.take fn.sig.args.length).reverse.map Value.ty = fn.sig.args := by
    rw [List.map_reverse,taken,List.reverse_reverse]
  have start : Active p limits callee {} (callState s fn) :=
    safe.entry types wf (a.scope.delegate (z := callState s fn) (eq ▸ List.getElem_mem hk) auth)
  refine .inr ⟨callState s fn,by simp [execute,fetch,found,bind,Except.bind,pure,Except.pure],
    ⟨callee,fn,target,found,safe,rfl,wf,auth⟩,.running ⟨start,safe.typed,fun _ h => h⟩
    (.push ?_ n.calls)⟩
  intro vs mem ty post
  have done := ((a.change mem post).effect effect).2.2 vs ty
  simp only [List.length_reverse] at done
  have eq : resume {s.toActivation with stack := s.stack.drop fn.sig.args.length} s.calls vs mem =
      {s with stack := vs ++ s.stack.drop fn.sig.args.length, mem} := by simp [resume,a.running]
  rw [← eq] at done
  exact ⟨c,u,done,n.code,n.sub⟩

theorem Progress.enter {size floor} (layout : SafeWasmModule p m) (a : Active p limits c t s)
    (n : Next p limits root result c s u) (ok : bodyEffect p c s.f t (.enter size floor) = some u) :
    Progress p limits m root result c s (.enter size floor) := by
  simp [bodyEffect,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨fresh,labels,empty,pos,rfl,rfl⟩,rfl⟩ := ok
  by_cases trap : s.mem.sp < c.frame+p.floor
  · left; simp [execute,trap]; rfl
  have wf : MemWF p c.external s := by simpa [Contract.active,fresh,Nat.ne_of_gt pos] using a.wf
  let sp := s.mem.sp-c.frame
  let z : WasmMachine := {s with
    frameSize := c.frame, initialized := 0, mem.sp := sp,
    locals := s.locals.set s.f.fp (word .w32 sp)}
  have lt : s.f.fp < s.locals.length := by
    have := congrArg List.length a.locals
    have := a.safe.fp.2
    simp only [List.length_map,List.length_append] at *
    omega
  have fp : z.localBits z.f.fp = sp := by
    have small : sp < 2^32 := by
      have := layout.layout.2.1
      have := wf.size
      have := wf.sp
      unfold sp; omega
    simp only [z,WasmMachine.localBits,List.getElem?_set_self lt,Option.map_some,Option.getD_some]
    change ((↑sp : Int) % 2^32).toNat = sp
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]
  have top : z.mem.sp + c.frame = s.mem.sp := by change sp + _ = _; unfold sp; omega
  have same (k) (h : Protected c k) : z.localBits k = s.localBits k := by
    simp only [z,WasmMachine.localBits,List.getElem?_set_ne (Nat.ne_of_lt (a.safe.protected_arg h)).symm]
  have full : MemWF p c z := by
    apply wf.allocate a.safe layout (Nat.ne_of_gt pos) (by change _ ≤ sp; unfold sp; omega) fp top rfl rfl
    apply same_span
    · intro k hk
      obtain ⟨g,hg,e⟩ := List.any_eq_true.mp hk
      exact same _ (List.any_eq_true.mpr ⟨g,(List.mem_filter.mp hg).1,e⟩)
    · intro k w h
      exact nomatch (List.mem_filter.mp h).2
  have noLabels : s.labels = [] := List.length_eq_zero_iff.mp (by rw [← a.depth,labels]; rfl)
  have active : Active p limits c {t with entered := true} z := by
    refine ⟨a.safe,a.scope.copy same,a.running,a.closed,a.live,a.stay,full,rfl,fun _ => fp,by simp,
      (a.fresh fresh).symm,a.depth,?_,?_,a.args.types,a.args.height,?_⟩
    · change Links _ _ _ _ s.labels; rw [noLabels]; trivial
    · obtain ⟨h,e⟩ := List.getElem?_eq_some_iff.mp a.safe.fpType
      simp only [z,List.map_set,a.locals,show (word .w32 sp).ty = WasmValType.i32 from rfl,
        ← e,List.set_getElem_self h]
    · intro i j h
      obtain ⟨pr,v⟩ := a.args.origins i j h
      exact ⟨pr,v.trans (same j pr).symm⟩
  refine .inr ⟨z,by simp [execute,trap,pure,Except.pure,z,sp],trivial,.running ⟨active,n.code,n.sub⟩ ?_⟩
  have before := n.calls
  rw [a.size,fresh] at before
  change Calls _ _ _ _ s.calls (z.mem.sp+c.frame) _
  rw [top]; exact before

theorem Progress.zero {size} (a : Active p limits c t s) (n : Next p limits root result c s u)
    (ok : transfer p c s.f t (.zeroFrame size) = some u) :
    Progress p limits m root result c s (.zeroFrame size) := by
  have ready := transfer_ready ok
  have body := (transfer_body ok).1
  simp [frameReady] at ready
  have en := ready.1.1.1
  have grant := ready.2
  have full : MemWF p c s := by simpa [Contract.active,en] using a.wf
  have ⟨fit,data⟩ := Typed.zeroFrame_safe full (.cons ok n.code)
  simp [bodyEffect,guard,Option.bind_eq_some_iff] at body
  obtain ⟨⟨labels,_⟩,rfl⟩ := body
  have noLabels : s.labels = [] := List.length_eq_zero_iff.mp (by rw [← a.depth,labels]; rfl)
  have post : MemoryOK p s.mem.sp (zeroFrame s size).mem := ⟨a.wf.size,rfl,data⟩
  have active : Active p limits c {t with initialized := size} (zeroFrame s size) := by
    refine ⟨a.safe,a.scope.copy (fun _ _ => rfl),a.running,a.closed,a.live,a.stay,a.wf.change post (fun g _ => by cases g.region <;> rfl),
      a.size,a.entered,by simp [en],rfl,a.depth,?_,a.locals,a.args.types,a.args.height,a.args.origins⟩
    change Links _ _ _ _ s.labels; rw [noLabels]; trivial
  refine .inr ⟨zeroFrame s size,?_,⟨full,fit,_,grant,fun _ => rfl,?_⟩,.running ⟨active,n.code,n.sub⟩ n.calls⟩
  · simp [execute,Nat.not_lt.mpr fit]; rfl
  · simp [Region.span,Span.permits]

private theorem sig_beq_iff (a b : Signature) : (a == b) = true ↔ a = b := by
  rcases a with ⟨a1, r1⟩
  rcases b with ⟨a2, r2⟩
  change (a1 == a2 && r1 == r2) = true ↔ _
  simp

private theorem tailCall_progress {typeIdx : Nat} (layout : SafeWasmModule p m)
    (scope : Scope p limits c s) (wf : MemWF p c.external s) (ops : Operands c t s)
    (body : bodyEffect p c s.f t (.returnCallIndirect typeIdx) = some u)
    (calls : Calls p limits root result s.calls s.mem.sp s.f.sig.result.toList) :
    Progress p limits m root result c s (.returnCallIndirect typeIdx) := by
  simp [bodyEffect, guard, Option.bind_eq_some_iff] at body
  obtain ⟨proto, hproto, ⟨hres, hstack, _, htab⟩, _⟩ := body
  obtain ⟨idx, rest, hst, _, hrestTy⟩ := List.map_eq_cons_iff.mp (ops.types.trans hstack)
  cases hslot : m.table[idx.bits]? with
  | none =>
    left; simp [execute, hst, hslot, fetch, bind, Except.bind]; rfl
  | some fidx =>
    have hfidxMem : fidx ∈ p.table := layout.table ▸ List.mem_of_getElem? hslot
    have hfidxLt : fidx < m.funcs.length := layout.tableBounds fidx hfidxMem
    have hfidxPLt : fidx < p.funcs.length := by rw [← layout.count]; exact hfidxLt
    let callee := p.funcs[fidx]
    let fn := m.funcs[fidx]
    have hcallee : p.funcs[fidx]? = some callee := List.getElem?_eq_getElem hfidxPLt
    have hfn : m.funcs[fidx]? = some fn := List.getElem?_eq_getElem hfidxLt
    have hsafe : SafeFunc p callee fn := layout.functions _ _ (List.mem_iff_getElem.mpr
      ⟨fidx, by rw [List.length_zip]; omega, by simp [callee, fn]⟩)
    obtain ⟨hpLt, hpEq⟩ := List.getElem?_eq_some_iff.mp hproto
    have hpMLt : typeIdx < m.funcs.length := by rw [layout.count]; exact hpLt
    let pfn := m.funcs[typeIdx]
    have hpfn : m.funcs[typeIdx]? = some pfn := List.getElem?_eq_getElem hpMLt
    have hpsafe : SafeFunc p proto pfn := layout.functions _ _ (List.mem_iff_getElem.mpr
      ⟨typeIdx, by rw [List.length_zip]; omega, by simp [pfn, hpEq]⟩)
    by_cases hsig : fn.sig = pfn.sig
    · have hsigP : fn.sig = proto.sig := hsig.trans hpsafe.abi
      have hcalSig : callee.sig = proto.sig := hsafe.abi.symm.trans hsigP
      have htabF := htab fidx hfidxMem
      rw [hcallee] at htabF
      have hcallOk : callOK c callee t.origins.tail = true := by
        have hself : (proto.sig == proto.sig) = true := (sig_beq_iff _ _).mpr rfl
        simpa [hcalSig, bne, hself] using htabF
      have hcallExt : callOK c.external callee t.origins.tail = true := callOK_external hcallOk
      obtain ⟨gs, sub, auth, sep⟩ := callOK_physical hcallExt wf
      have hlenRest : fn.sig.args.length = rest.length := by
        have h1 := congrArg List.length hrestTy
        simp only [List.length_map, List.length_reverse] at h1
        rw [hsigP]; exact h1.symm
      have heno : fn.sig.args.length ≤ t.origins.tail.length := by
        have h1 := ops.height
        rw [hst] at h1
        cases ho : t.origins with
        | nil => simp [ho] at h1
        | cons _ os => simp [ho] at h1 ⊢; omega
      rw [← hsafe.abi] at sub
      let z := tailCallState { s with stack := rest } fn
      have hsub := substitution_authority (s := s) (dst := z) sub
        (tailCallState_origins hst heno ops.height (fun i j h => (ops.origins i j h).2))
      have hauth : ∀ x ∈ callee.grants.filterMap (authority z), DelegatedSpan p c.external s x.1 x.2 := by
        intro x hx
        rw [hsub] at hx
        obtain ⟨g, hg, eq⟩ := List.mem_filterMap.mp hx
        simp [authority] at eq
        obtain ⟨ext, rfl⟩ := eq
        exact auth g hg ext
      have hsep : (callee.grants.filterMap (authority z)).Pairwise
          (fun a b => a.2 ∨ b.2 → a.1.disjoint b.1) := by
        rw [hsub]
        apply List.pairwise_filterMap.mpr
        refine sep.imp ?_
        intro a b dis x hx y hy
        simp [authority] at hx hy
        obtain ⟨ea, rfl⟩ := hx
        obtain ⟨eb, rfl⟩ := hy
        exact dis ea eb
      have hwfZ : MemWF p callee.external z := delegated_entry wf rfl hauth hsep
      have hauthC : ∀ x ∈ callee.grants.filterMap (authority z), DelegatedSpan p c s x.1 x.2 :=
        fun x hx => (hauth x hx).of_external
      have htypes : (rest.take fn.sig.args.length).reverse.map Value.ty = fn.sig.args := by
        rw [List.take_of_length_le (Nat.le_of_eq hlenRest.symm), List.map_reverse, hrestTy,
          List.reverse_reverse, ← hsigP]
      have hstart : Active p limits callee {} z := by
        have hEqZ : z = entryState fn (rest.take fn.sig.args.length).reverse s.mem s.calls := rfl
        rw [hEqZ]
        exact hsafe.entry htypes (hEqZ ▸ hwfZ)
          (scope.delegate (List.getElem_mem hfidxPLt) (hEqZ ▸ hauthC))
      have hcallsZ : Calls p limits root result z.calls (z.mem.sp + z.frameSize) z.f.sig.result.toList := by
        change Calls p limits root result s.calls (s.mem.sp + 0) fn.sig.result.toList
        rw [Nat.add_zero, hsigP, hres]
        exact calls
      refine .inr ⟨z, ?_, ⟨idx, rest, fidx, callee, fn, proto, hst, hslot, hcallee, hfn, hproto,
        hsigP, hsafe, rfl, hwfZ, hauthC⟩, .running ⟨hstart, hsafe.typed, fun _ h => h⟩ hcallsZ⟩
      have hsigT : (fn.sig == pfn.sig) = true := (sig_beq_iff _ _).mpr hsig
      simp [execute, hst, hslot, hfn, hpfn, hsigT, fetch, bind, Except.bind, pure, Except.pure, z]
    · left
      have hsigF : (fn.sig == pfn.sig) = false := by
        cases hb : (fn.sig == pfn.sig)
        · rfl
        · exact (hsig ((sig_beq_iff _ _).mp hb)).elim
      simp [execute, hst, hslot, hfn, hpfn, hsigF, fetch, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem Progress.returnCallIndirect {typeIdx : Nat} (layout : SafeWasmModule p m)
    (a : Active p limits c t s) (n : Next p limits root result c s u)
    (body : bodyEffect p c s.f t (.returnCallIndirect typeIdx) = some u) :
    Progress p limits m root result c s (.returnCallIndirect typeIdx) := by
  have hcf0 : c.frame = 0 := by
    simp [bodyEffect, guard, Option.bind_eq_some_iff] at body
    obtain ⟨_, _, ⟨_, _, hcf, _⟩, _⟩ := body
    rcases hcf with h0 | hlv
    · exact h0
    · simp [a.stay] at hlv
  have hcalls := n.calls
  rw [a.size, hcf0] at hcalls
  simp only [ite_self, Nat.add_zero] at hcalls
  have hwf : MemWF p c.external s := by
    have hwf' := a.wf
    unfold Contract.active at hwf'
    rw [hcf0] at hwf'
    simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hwf'
    exact hwf'.external
  exact tailCall_progress layout a.scope hwf a.args body hcalls

theorem Progress.leave {size} (a : Active p limits c t s) (n : Next p limits root result c s u)
    (ok : bodyEffect p c s.f t (.leave size) = some u) :
    Progress p limits m root result c s (.leave size) := by
  simp [bodyEffect,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨en,rfl⟩,rfl⟩ := ok
  have hcalls := n.calls
  rw [a.size,en,← a.entered en] at hcalls
  have code := n.code
  have sub := n.sub
  generalize hxs : s.todo = xs at code sub
  cases code with
  | done closed => exact absurd closed (by simp [a.closed])
  | @cons _ w i rest step _ =>
    have hhead : s.todo.head? = some i := by simp [hxs]
    have hmem : i ∈ s.f.code := sub (by simp)
    have ⟨hbody, _, hkind⟩ := transfer_body step
    rcases hkind rfl with rfl | ⟨typeIdx, rfl⟩
    · simp [bodyEffect, guard, Option.bind_eq_some_iff] at hbody
      obtain ⟨hty, _⟩ := hbody
      exact .inr ⟨_, rfl, trivial,
        .returning a.running hhead (a.args.types.trans hty) ⟨a.wf.size, rfl, a.wf.rodata⟩ hcalls⟩
    · have hwfC : MemWF p c s := by simpa [Contract.active, en] using a.wf
      let z : WasmMachine := { s with mem.sp := s.localBits s.f.fp + c.frame }
      have hwfZ : MemWF p c.external z :=
        hwfC.leave a.safe (a.entered en) (by simp [z, a.entered en]) rfl rfl rfl
      have hsp : z.frameSize = 0 ∨ z.localBits z.f.fp + z.frameSize = z.mem.sp :=
        .inr (by simp [z, WasmMachine.localBits, a.size, en])
      exact .inr ⟨z, rfl, trivial,
        .tailCalling (t := { t with leaving := true }) a.running hhead hmem a.safe
          (a.scope.copy fun _ _ => rfl) hwfZ
          ⟨a.args.types, a.args.height, a.args.origins⟩ hsp rfl ⟨w, hbody⟩ hcalls⟩

theorem Next.jump {d : Nat} (a : Active p limits c t s) (n : Next p limits root result c s u)
    (lt : d < t.labels.length) :
    ∃ z, branch {s with stack := []} d = .ok z ∧ SafeState p limits root result z := by
  obtain ⟨ys,zs,eq,dest,links⟩ := a.links.jump (d := d) (by rw [← a.depth]; exact lt) {s with stack := []}
  obtain ⟨v,active,code,sub⟩ := a.goto dest links
  exact ⟨_,eq,.running ⟨active,code,sub⟩ n.calls⟩

theorem Progress.openLabel (a : Active p limits c t s) (n : Next p limits root result c s u)
    (kind : i = .block ∨ i = .loop ∨ i = .ifThen) (ok : bodyEffect p c s.f t i = some u) :
    Progress p limits m root result c s i := by
  have parts : u.phase = t.phase ∧ u.labels.length = s.labels.length+1 ∧
      u.stack = [] ∧ u.origins = [] ∧ u.closed = false ∧ u.dead = false ∧ u.leaving = false ∧
      (if i = .ifThen then ∃ x, s.stack = [x] else s.stack = []) := by
    rcases kind with rfl | rfl | rfl <;> simp [bodyEffect,guard,Option.bind_eq_some_iff] at ok
    all_goals
      obtain ⟨stack,rfl⟩ := ok
      have h := a.args.types.trans stack
      simp [Types.phase,a.depth,a.closed,a.live,a.stay]
      first | exact List.map_eq_nil_iff.mp h | obtain ⟨v,vs,e,_,tail⟩ := List.map_eq_cons_iff.mp h
    all_goals simp at tail; subst vs; exact ⟨v,e⟩
  obtain ⟨phase,depth,empty,origins,closed,live,stay,args⟩ := parts
  obtain ⟨alt,rest,eq,other,exit⟩ := n.code.scan_safe (n := s.labels.length) (d := 0) n.sub depth closed
  rw [phase] at other exit
  have body : Destination p c s.f t.phase (s.labels.length+1) s.todo :=
    ⟨n.sub,u,n.code,phase,depth,empty,origins,closed,live,stay⟩
  let l : Label := ⟨if i == .loop then some s.todo else none,rest⟩
  have links : Links p c s.f t.phase (l::s.labels) := by
    rw [Links]
    refine ⟨?_,a.links⟩
    simp only [l]
    by_cases e : (i == .loop) = true <;> simp [e,body,exit]
  have target {ys} (dest : Destination p c s.f t.phase (s.labels.length+1) ys) :
      SafeState p limits root result {s with stack := [],labels := l::s.labels,todo := ys} := by
    obtain ⟨v,active,code,sub⟩ := a.goto (ls := l::s.labels) dest links
    exact .running ⟨active,code,sub⟩ n.calls
  have delim : delimit s.todo = some (alt,rest) := eq
  right
  rcases kind with rfl | rfl | rfl
  · simp at args
    refine ⟨_,?_,trivial,target body⟩
    simp [execute,delim,fetch,bind,Except.bind,pure,Except.pure,l,args]
    <;> rfl
  · simp at args
    refine ⟨_,?_,trivial,target body⟩
    simp [execute,delim,fetch,bind,Except.bind,pure,Except.pure,l,args]
    <;> rfl
  · simp at args
    obtain ⟨x,h⟩ := args
    by_cases test : x.bits = 0
    · refine ⟨_,?_,trivial,target other⟩
      simp [execute,delim,fetch,bind,Except.bind,pure,Except.pure,l,h,test]
      <;> rfl
    · refine ⟨_,?_,trivial,target body⟩
      simp [execute,delim,fetch,bind,Except.bind,pure,Except.pure,l,h,test]
      <;> rfl

theorem Progress.close (a : Active p limits c t s) (n : Next p limits root result c s u)
    (ok : bodyEffect p c s.f t .end = some u) :
    Progress p limits m root result c s .end := by
  by_cases empty : t.labels = []
  · have labels : s.labels = [] := List.length_eq_zero_iff.mp (by rw [← a.depth,empty]; rfl)
    simp [bodyEffect,guard,Option.bind_eq_some_iff,empty,a.live] at ok
    have calls := n.calls
    simp [a.size,ok.1.1] at calls
    obtain ⟨z,done,post⟩ := finish_safe (a.args.types.trans ok.1.2) a.memory calls
    exact .inr ⟨z,by simp [execute,labels,done],fun _ => done,post⟩
  · simp [bodyEffect,guard,Option.bind_eq_some_iff,empty] at ok
    obtain ⟨stack,rfl⟩ := ok
    have no := List.map_eq_nil_iff.mp (a.args.types.trans stack)
    have ne : s.labels ≠ [] := by
      intro h
      exact empty (List.length_eq_zero_iff.mp (by rw [a.depth,h]; rfl))
    have links : Links p c s.f t.phase s.labels.tail := by
      have ls := a.links
      cases h : s.labels with
      | nil => contradiction
      | cons l ls' => rw [h,Links] at ls; exact ls.2
    have dest : Destination p c s.f t.phase s.labels.tail.length s.todo :=
      ⟨n.sub,_,n.code,rfl,by simp [a.depth],stack,rfl,a.closed,rfl,a.stay⟩
    obtain ⟨v,active,code,sub⟩ := a.goto dest links
    exact .inr ⟨_,by simp [execute,ne,no,pure,Except.pure],fun h => absurd h ne,.running ⟨active,code,sub⟩ n.calls⟩

theorem Progress.branchIf {d} (a : Active p limits c t s) (n : Next p limits root result c s u)
    (ok : bodyEffect p c s.f t (.brIf d) = some u) :
    Progress p limits m root result c s (.brIf d) := by
  simp [bodyEffect,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨depth,stack,rfl⟩ := ok
  obtain ⟨x,vs,h,_,tail⟩ := List.map_eq_cons_iff.mp (a.args.types.trans stack)
  simp at tail
  subst vs
  by_cases zero : x.bits = 0
  · have dest : Destination p c s.f t.phase s.labels.length s.todo :=
      ⟨n.sub,_,n.code,rfl,a.depth,rfl,rfl,a.closed,a.live,a.stay⟩
    obtain ⟨v,active,code,sub⟩ := a.goto dest a.links
    exact .inr ⟨_,by simp [execute,h,zero,fetch,bind,Except.bind,pure,Except.pure],trivial,
      .running ⟨active,code,sub⟩ n.calls⟩
  · obtain ⟨z,eq,post⟩ := n.jump a depth
    exact .inr ⟨z,by simpa [execute,h,zero,fetch,bind,Except.bind] using eq,trivial,post⟩

theorem Progress.localSet {k : Nat} (a : Active p limits c t s) (n : Next p limits root result c s u)
    (kind : i = .set k ∨ i = .tee k) (ok : bodyEffect p c s.f t i = some u) :
    Progress p limits m root result c s i := by
  have valid : k < s.f.fp ∧ ¬ Protected c k ∧ ∃ ty, (s.f.sig.args ++ s.f.locals)[k]? = some ty ∧
      t.effect [ty] (if i = .set k then [] else [ty]) = some u := by
    rcases kind with rfl | rfl <;> simpa [bodyEffect,guard,Option.bind_eq_some_iff,Protected,and_assoc] using ok
  obtain ⟨lt,free,ty,slot,effect⟩ := valid
  have h := (a.effect effect).1
  match st : s.stack with
  | [] => simp [st] at h
  | v :: vs =>
    simp [st] at h
    subst ty
    have next := a.set lt free slot
    right
    rcases kind with rfl | rfl
    · have done := (next.effect effect).2.2 [] (by simp)
      refine ⟨_,?_,trivial,.running ⟨done,n.code,n.sub⟩ n.calls⟩
      simp [execute,st,fetch,bind,Except.bind,pure,Except.pure]
    · have done := (next.effect effect).2.2 [v] (by simp)
      refine ⟨_,?_,trivial,.running ⟨done,n.code,n.sub⟩ n.calls⟩
      simp [execute,st,fetch,bind,Except.bind,pure,Except.pure]

theorem unary_type (op : Unary) (x : Nat) : (unary op x).ty = op.types.2 := by
  cases op <;> try rfl
  case fp w op => cases w <;> cases op <;> rfl
  case reinterpret w b => cases b <;> rfl

set_option maxHeartbeats 900000 in
theorem progress (layout : SafeWasmModule p m) (a : Active p limits c t s) (n : Next p limits root result c s u)
    (ok : transfer p c s.f t i = some u) (mem : i ∈ s.f.code) :
    Progress p limits m root result c s i := by
  have body := (transfer_body ok).1
  cases i with
  | unreachable => exact .inl rfl
  | block => exact Progress.openLabel a n (.inl rfl) body
  | loop => exact Progress.openLabel a n (.inr (.inl rfl)) body
  | ifThen => exact Progress.openLabel a n (.inr (.inr rfl)) body
  | «end» => exact Progress.close a n body
  | otherwise =>
    simp [bodyEffect,guard,Option.bind_eq_some_iff] at body
    have depth : 0 < t.labels.length := by
      cases h : t.labels <;> simp [h] at body ⊢
    have empty := List.map_eq_nil_iff.mp (a.args.types.trans body.1.1)
    obtain ⟨z,eq,post⟩ := n.jump a depth
    rw [← empty] at eq
    exact .inr ⟨z,eq,trivial,post⟩
  | br d =>
    simp [bodyEffect,guard,Option.bind_eq_some_iff] at body
    have empty := List.map_eq_nil_iff.mp (a.args.types.trans body.2.1)
    obtain ⟨z,eq,post⟩ := n.jump a body.1
    rw [← empty] at eq
    exact .inr ⟨z,eq,trivial,post⟩
  | brIf d => exact Progress.branchIf a n body
  | brTable ds d =>
    simp [bodyEffect,guard,Option.bind_eq_some_iff] at body
    obtain ⟨⟨_,stack,dlt,all⟩,rfl⟩ := body
    obtain ⟨x,vs,h,_,tail⟩ := List.map_eq_cons_iff.mp (a.args.types.trans stack)
    simp at tail; subst vs
    have targetLt : (ds[x.bits]?.getD d) < t.labels.length := by
      cases hg : ds[x.bits]? with
      | none => exact dlt
      | some k => exact all k (List.mem_of_getElem? hg)
    obtain ⟨z,eq,post⟩ := n.jump a targetLt
    exact .inr ⟨z,by simpa [execute,h,fetch,bind,Except.bind] using eq,trivial,post⟩
  | ret =>
    simp [bodyEffect,guard,Option.bind_eq_some_iff,a.stay] at body
    have calls := n.calls
    simp [a.size,body.1.2] at calls
    obtain ⟨z,eq,post⟩ := finish_safe (a.args.types.trans body.1.1) a.memory calls
    exact .inr ⟨z,eq,eq,post⟩
  | call k => exact Progress.call layout a n ok
  | returnCallIndirect typeIdx => exact Progress.returnCallIndirect layout a n body
  | set k => exact Progress.localSet a n (.inl rfl) body
  | tee k => exact Progress.localSet a n (.inr rfl) body
  | get k =>
    simp [bodyEffect,guard,Option.bind_eq_some_iff,-List.any_eq_true] at body
    obtain ⟨_,ty,slot,rfl⟩ := body
    rw [← a.locals,List.getElem?_map] at slot
    cases h : s.locals[k]? <;> simp [h] at slot
    next v =>
      subst ty
      exact .inr ⟨_,by simp [execute,h,fetch,bind,Except.bind,pure,Except.pure],trivial,n.stack (a.get h)⟩
  | drop =>
    simp [bodyEffect,Option.bind_eq_some_iff] at body
    obtain ⟨ty,_,eff⟩ := body
    exact Progress.produce a n eff [] rfl (by simp [execute,pure,Except.pure]) trivial
  | select =>
    simp [bodyEffect,Option.bind_eq_some_iff] at body
    obtain ⟨ty,_,eff⟩ := body
    have ht := (a.effect eff).1
    match h : s.stack with
    | [] | [_] | [_,_] => simp [h] at ht
    | x :: y :: z :: rest =>
      simp [h] at ht
      by_cases zero : x.bits = 0
      · exact Progress.produce a n eff [y] (by simp [ht]) (by simp [execute,h,zero,fetch,bind,Except.bind,pure,Except.pure]) trivial
      · exact Progress.produce a n eff [z] (by simp [ht]) (by simp [execute,h,zero,fetch,bind,Except.bind,pure,Except.pure]) trivial
  | globalSet => contradiction
  | globalGet => exact Progress.produce a n (pop := []) (push := [.i32]) body [word .w32 s.mem.sp] rfl rfl trivial
  | iconst w k => exact Progress.produce a n (pop := []) (push := [w.ty]) body [word w k] rfl rfl trivial
  | fconst v => exact Progress.produce a n (pop := []) (push := [.f32]) body [⟨.f32,v.toNat⟩] rfl rfl trivial
  | dconst v => exact Progress.produce a n (pop := []) (push := [.f64]) body [⟨.f64,v.toNat⟩] rfl rfl trivial
  | unary op =>
    change t.effect [op.types.1] [op.types.2] = _ at body
    have ht := (a.effect body).2.1
    match h : s.stack with
    | [] => simp [h] at ht
    | x :: rest =>
      exact Progress.produce a n body [unary op x.bits] (by simp [unary_type])
        (by simp [execute,h,fetch,bind,Except.bind,pure,Except.pure]) trivial
  | bin w op =>
    refine Progress.binary a n (l := w.ty) (r := w.ty) (ty := w.ty) body (alu w op) (fun _ _ => rfl) ?_ (fun _ => trivial)
    intro x y rest h; simp [execute,h,fetch,bind,Except.bind,pure,Except.pure]
  | cmp w op =>
    refine Progress.binary a n (l := w.ty) (r := w.ty) (ty := .i32) body (comparison w op) (fun _ _ => rfl) ?_ (fun _ => trivial)
    intro x y rest h; simp [execute,h,fetch,bind,Except.bind,pure,Except.pure]
  | float w op =>
    refine Progress.binary a n (l := w.fty) (r := w.fty) (ty := op.result w) body
      (scalarFP w op) (fun _ _ => rfl) ?_ (fun _ => trivial)
    intro x y rest h; simp [execute,h,fetch,bind,Except.bind,pure,Except.pure]
  | vector op =>
    refine Progress.binary a n (l := .v128) (r := .v128) (ty := .v128) body (vector op) (fun _ _ => rfl) ?_ (fun _ => trivial)
    intro x y rest h; simp [execute,h,fetch,bind,Except.bind,pure,Except.pure]
  | views k =>
    simp [bodyEffect,guard,Option.bind_eq_some_iff] at body
    have ht := (a.effect body.2).2.1
    match h : s.stack with
    | [] | [_] | [_,_] | [_,_,_] => simp [h] at ht
    | x :: y :: b :: d :: rest =>
      by_cases test : validViews (s.localBits k) d.bits b.bits y.bits x.bits = true
      · exact Progress.produce a n body.2 [] rfl (by simp [execute,h,test,fetch,bind,Except.bind,pure,Except.pure]) trivial
      · left; simp [execute,h,test,fetch,bind,Except.bind]; rfl
  | quot w op g => exact Progress.quot a n body mem
  | divConst w op k => exact Progress.divConst a n body mem
  | mem op off cap => exact Progress.mem a n ok mem
  | enter size floor => exact Progress.enter layout a n body
  | zeroFrame size => exact Progress.zero a n ok
  | leave size => exact Progress.leave a n body

/-! ## Whole executions -/

theorem Calls.bound {calls sp ty} (h : Calls p limits root result calls sp ty) : sp ≤ root := by
  induction h with
  | base => exact Nat.le_refl _
  | push _ _ ih => omega

/-- A byte access must be within an original external grant with sufficient
    permission, or inside the private stack arena below the export's SP. -/
def InBounds (p : Policy) (limits : List (Span × Bool)) (root addr n : Nat) (write : Bool) : Prop :=
  addr+n ≤ p.pages*65536 ∧
    ((p.floor ≤ addr ∧ addr+n ≤ root) ∨
      ∃ r w, (r,w) ∈ limits ∧ (write → w) ∧ r.permits addr n)

theorem Authorized.in_bounds {addr n wr} (authorized : Authorized p c s addr n wr)
    (scope : Scope p limits c s) (top : s.mem.sp + c.frame ≤ root) :
    InBounds p limits root addr n wr := by
  obtain ⟨wf,allocated,g,hg,write,inside⟩ := authorized
  refine ⟨by rwa [← wf.size],?_⟩
  by_cases external : externalGrant g
  · obtain ⟨w,mem,mode⟩ := scope.grants g hg external
    exact .inr ⟨_,w,mem,fun h => mode (write h),inside⟩
  · left
    have pos := wf.stack _ hg
    have := wf.sp
    rcases g with ⟨r,v⟩
    cases r <;> simp [externalGrant] at external
    simp [Region.span,Span.permits] at inside pos
    have lo := of_decide_eq_true inside.1
    have hi := of_decide_eq_true inside.2
    omega

def AccessWithin (p : Policy) (limits : List (Span × Bool)) (root : Nat) (s : WasmMachine) :
    WasmInsn → Prop
  | .mem op off _ =>
    InBounds p limits root ((s.stack[if op.write then 1 else 0]?.map Value.bits).getD 0 + off)
      op.bytes op.write
  | .zeroFrame size => InBounds p limits root (s.localBits s.f.fp) size true
  | _ => True

theorem Active.within {z : WasmMachine} (a : Active p limits c t s)
    (ok : transfer p c s.f t i = some u)
    (top : s.mem.sp+s.frameSize ≤ root) (effects : Effects p m c s i z) :
    AccessWithin p limits root s i := by
  have ready := transfer_ready ok
  rw [a.size] at top
  cases i <;> try trivial
  case mem op off cap =>
    simp [frameReady] at ready
    apply Authorized.in_bounds effects a.scope
    split at top
    · exact top
    · rename_i no
      have := a.fresh (by simpa using no)
      omega
  case zeroFrame size =>
    simp [frameReady] at ready
    apply Authorized.in_bounds effects a.scope
    rwa [ite_eq_left ready.1.1.1] at top

/-- Safety is a property of the actual machine trace. In particular, an
    access needs both a local justification and an export-level bound. -/
def InstructionEffects (p : Policy) (m : WasmModule) (limits : List (Span × Bool)) (root : Nat)
    (s z : WasmMachine) : Prop :=
  ∃ i, s.todo.head? = some i ∧ AccessWithin p limits root s i ∧
    let b := {s with todo := s.todo.tail}
    (i = .ret ∧ finish b = .ok z) ∨
      ∃ c, SafeFunc p c s.f ∧ Scope p limits c s ∧ Effects p m c b i z

theorem SafeState.raw_safe (layout : SafeWasmModule p m)
    (state : SafeState p limits root result s) (live : s.done = false) :
    rawStep m s = .error .explicit ∨
      ∃ z, rawStep m s = .ok z ∧ InstructionEffects p m limits root s z ∧ SafeState p limits root result z := by
  cases state with
  | finished done => simp [live] at done
  | returning _ head ty data calls =>
    obtain ⟨z,eq,post⟩ := finish_safe (s := {s with todo := s.todo.tail}) ty data calls
    exact .inr ⟨z,by simp only [rawStep,live,head,fetch,bind,Except.bind]; exact eq,
      ⟨.ret,head,trivial,.inl ⟨rfl,eq⟩⟩,post⟩
  | @tailCalling c t typeIdx _ _ head _ safeC scope wf ops _ _ body calls =>
    obtain ⟨u, hbody⟩ := body
    have eq : rawStep m s = execute m {s with todo := s.todo.tail} (.returnCallIndirect typeIdx) := by
      simp [rawStep, live, head, fetch, bind, Except.bind]
    rw [eq]
    have hwfT : MemWF p c.external {s with todo := s.todo.tail} := wf.pop 0
    have hscT : Scope p limits c {s with todo := s.todo.tail} := scope.copy fun _ _ => rfl
    have hopsT : Operands c t {s with todo := s.todo.tail} := ⟨ops.types, ops.height, ops.origins⟩
    rcases tailCall_progress layout hscT hwfT hopsT hbody calls with trap | ⟨z, next, eff, post⟩
    · exact .inl trap
    · exact .inr ⟨z, next, ⟨.returnCallIndirect typeIdx, head, trivial, .inr ⟨c, safeC, scope, eff⟩⟩, post⟩
  | @running c t _ a calls =>
    have code := a.code
    have sub := a.sub
    generalize h : s.todo = ys at code sub
    cases code with
    | done closed => simp [a.closed] at closed
    | @cons _ u i xs ok tail =>
      have n : Next p limits root result c {s with todo := s.todo.tail} u :=
        ⟨by simp only [h,List.tail_cons]; exact tail,
          by simp only [h,List.tail_cons]; exact fun _ mem => sub (List.mem_cons_of_mem _ mem),calls⟩
      have head : s.todo.head? = some i := by simp [h]
      have eq : rawStep m s = execute m {s with todo := s.todo.tail} i := by
        simp [rawStep,live,head,fetch,bind,Except.bind]
      rw [eq]
      rcases progress layout a.toActive.tail n ok (sub List.mem_cons_self) with trap | ⟨z,next,eff,post⟩
      · exact .inl trap
      · exact .inr ⟨z,next,⟨i,head,a.toActive.tail.within ok calls.bound eff,.inr ⟨c,a.safe,a.scope,eff⟩⟩,post⟩

/-- An unsuccessful metered guard returns without touching the guarded
    address. Only an executed access needs an interval justification. -/
def StepEffects (p : Policy) (m : WasmModule) (limits : List (Span × Bool)) (root : Nat)
    (s z : WasmMachine) : Prop :=
  (rawStep m s = .ok z ∧ InstructionEffects p m limits root s z) ∨
  (rawStep m s = .error .explicit ∧ returningGuard s ∧ guardReturn s = .ok z ∧
    z.mem.read = s.mem.read)

theorem SafeState.step_safe (layout : SafeWasmModule p m)
    (state : SafeState p limits root result s) (live : s.done = false) :
    step m s = .error .explicit ∨
      ∃ z, step m s = .ok z ∧ StepEffects p m limits root s z ∧ SafeState p limits root result z := by
  rcases state.raw_safe layout live with trap | ⟨z,next,eff,post⟩
  · cases meter : returningGuard s with
    | false => left; simp [step,trap,resolveGuard,meter]
    | true =>
      cases state with
      | finished done => simp [live] at done
      | returning _ head ty data calls =>
        obtain ⟨z,h,_⟩ := finish_safe (s := {s with todo := s.todo.tail}) ty data calls
        simp only [rawStep,live,head,fetch,bind,Except.bind,Bool.false_eq_true,↓reduceIte] at trap
        change finish _ = _ at trap
        simp only [live] at h
        rw [h] at trap
        contradiction
      | @tailCalling c t typeIdx _ _ _ _ _ _ wf _ hsp _ _ calls =>
        have restored : guardSP s = s.mem.sp := by
          unfold guardSP
          rcases hsp with h0 | h1
          · simp [h0]
          · split
            · rfl
            · exact h1
        obtain ⟨z,h,post⟩ := finish_safe
          (s := {s with mem.sp := s.mem.sp, stack := s.f.sig.result.toList.map (fun ty => ⟨ty,0⟩)})
          (by simp [Function.comp_def]) ⟨wf.size,rfl,wf.rodata⟩ calls
        rw [← restored] at h
        change guardReturn s = .ok z at h
        obtain ⟨_,eq,read⟩ := guardReturn_ok s
        rw [h] at eq
        cases eq
        exact .inr ⟨z,by simp [step,trap,resolveGuard,meter,h],.inr ⟨trap,meter,h,read⟩,post⟩
      | @running c t _ a calls =>
        have restored : guardSP s = s.mem.sp + s.frameSize := by
          unfold guardSP
          split
          · next eq => simp [eq]
          · rename_i nz
            cases en : t.entered with
            | true => rw [a.entered en]
            | false => simp [a.size,en] at nz
        obtain ⟨z,h,post⟩ := finish_safe (s := {s with mem.sp := s.mem.sp + s.frameSize, stack := s.f.sig.result.toList.map (fun ty => ⟨ty,0⟩)})
          (by simp [Function.comp_def]) ⟨a.wf.size,rfl,a.wf.rodata⟩ calls
        rw [← restored] at h
        change guardReturn s = .ok z at h
        obtain ⟨_,eq,read⟩ := guardReturn_ok s
        rw [h] at eq
        cases eq
        exact .inr ⟨z,by simp [step,trap,resolveGuard,meter,h],.inr ⟨trap,meter,h,read⟩,post⟩
  · exact .inr ⟨z,by simp [step,next,resolveGuard],.inl ⟨next,eff⟩,post⟩

/-- Every finite prefix is safe. Exhaustion retains the invariant, so even
    a diverging loop or recursive function cannot hide a bad step. -/
inductive WasmSafeExec (p : Policy) (m : WasmModule) (limits : List (Span × Bool))
    (root : Nat) (result : List WasmValType) : Nat → WasmMachine → Prop where
  | fuel {s : WasmMachine} : SafeState p limits root result s → WasmSafeExec p m limits root result 0 s
  | done {s : WasmMachine} {n : Nat} : s.done = true → s.calls = [] → MemoryOK p root s.mem →
      s.stack.map Value.ty = result → WasmSafeExec p m limits root result (n+1) s
  | trap {s : WasmMachine} {n : Nat} : s.done = false → step m s = .error .explicit →
      WasmSafeExec p m limits root result (n+1) s
  | more {s z : WasmMachine} {n : Nat} : s.done = false → step m s = .ok z →
      StepEffects p m limits root s z → WasmSafeExec p m limits root result n z →
      WasmSafeExec p m limits root result (n+1) s

theorem SafeState.completed (state : SafeState p limits root result s) (done : s.done = true) :
    s.calls = [] ∧ MemoryOK p root s.mem ∧ s.stack.map Value.ty = result := by
  cases state with
  | running a => exact absurd done (by simp [a.running])
  | returning live => simp [done] at live
  | tailCalling live => simp [done] at live
  | finished _ calls mem ty => exact ⟨calls,mem,ty⟩

theorem SafeState.execute_safe (layout : SafeWasmModule p m) (state : SafeState p limits root result s)
    (n : Nat) : WasmSafeExec p m limits root result n s := by
  induction n generalizing s with
  | zero => exact .fuel state
  | succ n ih =>
    cases h : s.done with
    | true =>
      obtain ⟨calls,mem,ty⟩ := state.completed h
      exact .done h calls mem ty
    | false =>
      rcases state.step_safe layout h with trap | ⟨z,eq,eff,post⟩
      · exact .trap h trap
      · exact .more h eq eff (ih post)

def SafeResult (p : Policy) (root : Nat) (result : List WasmValType) : Exec (Option WasmMachine) → Prop
  | .error e => e = .explicit
  | .ok none => True
  | .ok (some s) => s.done = true ∧ s.calls = [] ∧ MemoryOK p root s.mem ∧ s.stack.map Value.ty = result

theorem WasmSafeExec.run_safe {n} (safe : WasmSafeExec p m limits root result n s) :
    SafeResult p root result (run m s n) := by
  induction safe with
  | fuel state =>
    rw [run]
    split
    · rename_i done; exact ⟨done,state.completed done⟩
    · trivial
  | done h calls mem ty =>
    simp [run,h,pure,Except.pure,SafeResult,calls,mem,ty]
  | trap h trap => simp [run,h,trap,bind,Except.bind,SafeResult]
  | more h eq _ _ ih => simpa [run,h,eq,bind,Except.bind] using ih

/-- The host supplies real handles and a valid stack arena. Scratch storage
    is not an entry premise: allocation and initialization are machine steps. -/
structure WasmPolicyEntry (p : Policy) (name : String) (args : List Value) (mem : Memory)
    (c : Contract) : Prop where
  exported : ∃ k, p.exports.lookup name = some k ∧ p.funcs[k]? = some c
  types : args.map Value.ty = c.sig.args
  layout : ∀ f : Func, f.sig = c.sig → MemWF p c.external (entryState f args mem [])

theorem SafeWasmModule.start_safe {name args mem} (layout : SafeWasmModule p m)
    (entry : WasmPolicyEntry p name args mem c) :
    ∃ s, start m mem name args = .ok s ∧ MemWF p c.external s ∧
      SafeState p (c.grants.filterMap (authority s)) mem.sp c.sig.result.toList s := by
  obtain ⟨k,exported,target⟩ := entry.exported
  have member : (name,k) ∈ p.exports := by
    obtain ⟨l,r,e,_⟩ := List.lookup_eq_some_iff.mp exported
    simp [e]
  obtain ⟨a,f,idx,found,safe⟩ := layout.exports _ member
  change p.funcs[k]? = some a at idx
  change m.funcs[k]? = some f at found
  rw [target] at idx
  cases idx
  have types := entry.types.trans (congrArg Signature.args safe.abi.symm)
  let s := entryState f args mem []
  have scope : Scope p (c.grants.filterMap (authority s)) c s := by
    obtain ⟨h,eq⟩ := List.getElem?_eq_some_iff.mp target
    refine ⟨eq ▸ List.getElem_mem h,?_⟩
    intro g hg ext
    exact ⟨g.writable,List.mem_filterMap.mpr ⟨g,hg,by simp [authority,ext]⟩,id⟩
  refine ⟨s,?_,entry.layout f safe.abi,.running ⟨safe.entry types (entry.layout f safe.abi) scope,safe.typed,fun _ h => h⟩ ?_⟩
  · simp [start,layout.abi,exported,found,fetch,types,pure,Except.pure,bind,Except.bind,s,entryState]
  · change Calls _ _ _ _ [] mem.sp f.sig.result.toList
    rw [safe.abi]; exact .base


/-! ## Deterministic termination of a metered export and its helpers -/

namespace Fuel

variable {r k frame size : Nat} {sig : Signature} {tableOk : Nat → Nat → Bool}
  {ls : List Bool} {xs ys : List WasmInsn}

private theorem scan_header (r sig frame xs d) :
    scan (fuelHeader r sig frame ++ xs) d = scan xs d := by
  cases h : sig.result with
  | none => by_cases z : frame = 0 <;> simp [fuelHeader,zeroReturn,zeroCode,h,z,scan]
  | some ty => cases ty <;> by_cases z : frame = 0 <;> simp [fuelHeader,zeroReturn,zeroCode,h,z,scan]

private theorem scan_gets (args : List Nat) (xs : List WasmInsn) (d : Nat) :
    scan (args.map WasmInsn.get ++ xs) d = scan xs d := by
  induction args with
  | nil => rfl
  | cons l args ih => simpa [scan] using ih

private theorem scan_tailSeq (r sig frame args idxLocal typeIdx xs d) :
    scan (tailSeq r sig frame args idxLocal typeIdx ++ xs) d = scan xs d := by
  simp only [tailSeq, List.append_assoc, scan_header, scan_gets, List.cons_append, List.nil_append]
  by_cases hf : frame = 0 <;> simp [hf, scan]

private theorem fuelHeader_length (r sig frame) : 9 ≤ (fuelHeader r sig frame).length := by
  cases h : sig.result with
  | none => by_cases z : frame = 0 <;> simp [fuelHeader, zeroReturn, zeroCode, h, z]
  | some ty => cases ty <;> by_cases z : frame = 0 <;> simp [fuelHeader, zeroReturn, zeroCode, h, z]

theorem scan_length_after {xs alt after d} (h : scan xs d = some (alt,after)) :
    after.length < xs.length := by
  induction xs generalizing d alt with
  | nil => simp [scan] at h
  | cons i xs ih =>
    rw [scan] at h
    split at h
    · split at h
      · cases h; simp
      · have := ih h; simp; omega
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨a',r'⟩,hr,heq⟩ := h
        simp only [Prod.mk.injEq] at heq
        obtain ⟨_,rfl⟩ := heq
        have := ih hr; simp; omega
      · have := ih h; simp; omega

theorem scan_after {xs a1 a2 after target k d}
    (hk : scan xs k = some (a1,after)) (hd : scan xs (k+d+1) = some (a2,target)) :
    ∃ a3, scan after d = some (a3,target) := by
  induction xs generalizing k d a1 a2 with
  | nil => simp [scan] at hk
  | cons i xs ih =>
    rw [scan] at hk hd
    split at hk
    · subst i
      simp only [↓reduceIte] at hd
      have hne : k + d + 1 ≠ 0 := by omega
      simp only [hne,↓reduceIte,Nat.add_sub_cancel] at hd
      cases k with
      | zero =>
        simp only [↓reduceIte,Option.some.injEq,Prod.mk.injEq] at hk
        obtain ⟨_,rfl⟩ := hk
        exact ⟨a2,by simpa using hd⟩
      | succ k =>
        have hk' : k + 1 ≠ 0 := by omega
        simp only [hk',↓reduceIte,Nat.add_sub_cancel] at hk
        rw [show k + 1 + d = k + d + 1 by omega] at hd
        exact ih hk hd
    · rename_i ne
      simp only [ne,↓reduceIte] at hd
      by_cases ho : i = .otherwise ∧ k = 0
      · obtain ⟨rfl,rfl⟩ := ho
        simp only [and_self,↓reduceIte,Option.map_eq_some_iff] at hk
        obtain ⟨⟨a',r'⟩,hr,heq⟩ := hk
        simp only [Prod.mk.injEq] at heq
        obtain ⟨_,rfl⟩ := heq
        simp only [↓reduceIte,reduceCtorEq,or_self] at hd
        exact ih hr hd
      · simp only [ho,↓reduceIte] at hk
        have ho2 : ¬(i = .otherwise ∧ k + d + 1 = 0) := by omega
        simp only [ho2,↓reduceIte] at hd
        split at hk <;> rename_i hopen
        · simp only [hopen,↓reduceIte] at hd
          rw [show k + d + 1 + 1 = (k + 1) + d + 1 by omega] at hd
          exact ih hk hd
        · simp only [hopen,↓reduceIte] at hd
          exact ih hk hd

theorem scan_alt_after {xs alt after d} (h : scan xs d = some (alt,after)) :
    ∃ a', scan alt 0 = some (a',after) := by
  induction xs generalizing d alt with
  | nil => simp [scan] at h
  | cons i xs ih =>
    rw [scan] at h
    split at h
    · subst i
      split at h
      · cases h; exact ⟨.end :: after, by simp [scan]⟩
      · exact ih h
    · split at h
      · rename_i ho
        obtain ⟨_,rfl⟩ := ho
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨a',r'⟩,hr,heq⟩ := h
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl,rfl⟩ := heq
        exact ⟨a', hr⟩
      · exact ih h

def Matched (todo : List WasmInsn) : List Label → Prop
  | [] => True
  | l :: ls => (∃ alt, scan todo 0 = some (alt, l.after)) ∧ Matched l.after ls

theorem Matched.drop_header {r sig frame xs ls}
    (h : Matched (fuelHeader r sig frame ++ xs) ls) : Matched xs ls := by
  cases ls with
  | nil => trivial
  | cons l rest =>
    obtain ⟨⟨alt,hs⟩,m⟩ := h
    rw [scan_header] at hs
    exact ⟨⟨alt,hs⟩,m⟩

theorem Matched.push {i xs alt after r ls}
    (hi : i = .block ∨ i = .loop ∨ i = .ifThen)
    (h : Matched (i :: xs) ls) (hd : delimit xs = some (alt,after)) :
    Matched xs (Label.mk r after :: ls) := by
  refine ⟨⟨alt,hd⟩,?_⟩
  cases ls with
  | nil => trivial
  | cons l rest =>
    obtain ⟨⟨a2,hs⟩,m⟩ := h
    have h1 : scan xs 1 = some (a2,l.after) := by
      rcases hi with rfl | rfl | rfl <;> simpa [scan] using hs
    exact ⟨scan_after (k := 0) (d := 0) hd h1, m⟩

theorem Matched.branch {xs ls d l} (h : Matched xs ls) (hf : ls[d]? = some l) :
    l.after.length < xs.length ∧ Matched l.after (ls.drop (d+1)) := by
  induction ls generalizing xs d with
  | nil => simp at hf
  | cons l0 rest ih =>
    obtain ⟨⟨alt,hs⟩,m⟩ := h
    have hlt := scan_length_after hs
    cases d with
    | zero =>
      simp at hf; subst hf
      exact ⟨hlt,m⟩
    | succ d =>
      simp at hf
      have ⟨hlt',m'⟩ := ih m hf
      exact ⟨by omega,m'⟩

/-- The false continuation of an if is its matching end, and the suffix
    after any closing end is also metered. Skipping a nested loop scans
    past its whole header, including the private if. -/
theorem scan_metered {alt after d} (code : Metered r k sig frame tableOk ls xs)
    (ok : scan xs d = some (alt,after)) :
    Metered r k sig frame tableOk (ls.drop d) alt ∧ alt.length ≤ xs.length ∧
    Metered r k sig frame tableOk (ls.drop (d+1)) after ∧ after.length < xs.length := by
  induction code generalizing d with
  | nil => simp [scan] at ok
  | @loop ls xs _ ih =>
    simp only [scan, reduceCtorEq, ↓reduceIte, false_and, true_or, or_true, scan_header] at ok
    have ⟨rest,le,mAfter,lt⟩ := ih ok
    exact ⟨rest,by simp; omega,mAfter,by simp; omega⟩
  | @tailCall ls args idxLocal typeIdx xs _ _ _ ih =>
    rw [scan_tailSeq] at ok
    have ⟨rest,le,mAfter,lt⟩ := ih ok
    have hpos : 0 < (tailSeq r sig frame args idxLocal typeIdx).length := by
      have := fuelHeader_length r sig frame
      simp [tailSeq]; omega
    exact ⟨rest,by simp; omega,mAfter,by simp; omega⟩
  | @cons ls i xs op tail ih =>
    have ne : i ≠ .otherwise ∧ i ≠ .loop := by
      cases i <;> simp [ordinary] at op ⊢
    rw [scan] at ok
    split at ok
    · subst i
      split at ok
      · subst d; cases ok
        exact ⟨.cons op tail, Nat.le_refl _, by simpa [meterLabels] using tail, by simp⟩
      · cases d with
        | zero => contradiction
        | succ d =>
          have ⟨rest,le,mAfter,lt⟩ := ih ok
          refine ⟨?_,by simp; omega,?_,by simp; omega⟩
          · cases ls <;> simpa [meterLabels] using rest
          · cases ls <;> simpa [meterLabels] using mAfter
    · rename_i nend
      simp only [ne.1,ne.2,false_and,false_or,↓reduceIte] at ok
      by_cases hi : i = .ifThen ∨ i = .block
      · rcases hi with rfl | rfl
        · simp only [↓reduceIte,or_true] at ok
          have ⟨rest,le,mAfter,lt⟩ := ih ok
          exact ⟨by simpa [meterLabels] using rest,by simp; omega,by simpa [meterLabels] using mAfter,by simp; omega⟩
        · simp only [↓reduceIte,true_or] at ok
          have ⟨rest,le,mAfter,lt⟩ := ih ok
          exact ⟨by simpa [meterLabels] using rest,by simp; omega,by simpa [meterLabels] using mAfter,by simp; omega⟩
      · have hni : i ≠ .ifThen := fun h => hi (.inl h)
        have hnb : i ≠ .block := fun h => hi (.inr h)
        simp only [hni,hnb,or_self,↓reduceIte] at ok
        have ⟨rest,le,mAfter,lt⟩ := ih ok
        exact ⟨by simpa [meterLabels,hni,hnb,nend] using rest,by simp; omega,
          by simpa [meterLabels,hni,hnb,nend] using mAfter,by simp; omega⟩

def tags (labels : List Label) := labels.map (·.restart.isSome)

def Links (r k : Nat) (sig : Signature) (frame size : Nat) (tableOk : Nat → Nat → Bool) :
    List Label → Prop
  | [] => True
  | l :: rest =>
    (∀ body, l.restart = some body → ∃ tail, body = fuelHeader r sig frame ++ tail ∧
      Metered r k sig frame tableOk (true :: tags rest) tail ∧ tail.length ≤ size ∧
      Matched (fuelHeader r sig frame ++ tail) (l :: rest)) ∧
    (l.restart = none → Metered r k sig frame tableOk (tags rest) l.after) ∧
    Links r k sig frame size tableOk rest

theorem lookup_link {labels : List Label} {d : Nat}
    (links : Links r k sig frame size tableOk labels) (lt : d < labels.length) :
    ∃ l, labels[d]? = some l ∧
      ((∃ tail, l.restart = some (fuelHeader r sig frame ++ tail) ∧
        Metered r k sig frame tableOk (tags (labels.drop d)) tail ∧ tail.length ≤ size ∧
        Matched (fuelHeader r sig frame ++ tail) (labels.drop d) ∧
        Links r k sig frame size tableOk (labels.drop d)) ∨
       (l.restart = none ∧ Metered r k sig frame tableOk (tags (labels.drop (d+1))) l.after ∧
        Links r k sig frame size tableOk (labels.drop (d+1)))) := by
  induction labels generalizing d with
  | nil => simp at lt
  | cons l ls ih =>
    have ⟨front,fwd,rest⟩ := links
    cases d with
    | zero =>
      cases h : l.restart with
      | none => exact ⟨l,rfl,.inr ⟨h,fwd h,rest⟩⟩
      | some body =>
        obtain ⟨tail,rfl,metered,le,m⟩ := front body h
        exact ⟨l,rfl,.inl ⟨tail,h,by simpa [tags,h] using metered,le,m,links⟩⟩
    | succ d => exact ih rest (by simp at lt; omega)

end Fuel


namespace Fuel

variable {m : WasmModule} {s z : WasmMachine} {r frame size : Nat}
  {v : Value} {sig : Signature} {xs : List WasmInsn}

private theorem zero_delimit (sig frame tail) :
    delimit (zeroReturn sig frame ++ (.end :: tail)) = some (.end :: tail,tail) := by
  cases h : sig.result with
  | none => by_cases z : frame = 0 <;> simp [zeroReturn,zeroCode,h,z,delimit,scan]
  | some ty => cases ty <;> by_cases z : frame = 0 <;> simp [zeroReturn,zeroCode,h,z,delimit,scan]

@[local simp] private theorem if_test : (WasmInsn.ifThen != WasmInsn.ifThen) = false := rfl
@[local simp] private theorem if_tag : (WasmInsn.ifThen == WasmInsn.loop) = false := rfl

theorem debit (live : s.done = false) (src : s.locals[r]? = some v)
    (nz : v.bits ≠ 0) (code : s.todo = fuelHeader r sig frame ++ xs) :
    steps m s 8 = .ok { s with todo := xs, locals := s.locals.set r (alu .w64 .sub v.bits 1) } := by
  simp [steps,step,resolveGuard,rawStep,execute,live,code,fuelHeader,List.append_assoc,src,
    fetch,bind,Except.bind,pure,Except.pure,unary,truth,nz,zero_delimit]
  rfl

theorem debit_bits (nz : v.bits ≠ 0) (within : v.bits < 2^64) :
    (alu .w64 .sub v.bits 1).bits + 1 = v.bits := by
  change (((v.bits : Int) - 1) % (2^64 : Int)).toNat + 1 = v.bits
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

set_option maxHeartbeats 1500000 in
theorem exhaust (m : WasmModule) (live : s.done = false) (calls : s.calls = [])
    (src : s.locals[r]? = some v) (zero : v.bits = 0)
    (code : s.todo = fuelHeader r sig frame ++ xs) :
    ∃ z, steps m s 8 = .ok z ∧ z.done := by
  cases h : sig.result with
  | none =>
    by_cases b : frame = 0 <;>
      simp [steps,step,resolveGuard,rawStep,execute,live,code,fuelHeader,src,zeroReturn,zeroCode,
        h,b,fetch,bind,Except.bind,pure,Except.pure,unary,truth,zero,delimit,scan,finish,calls]
  | some ty =>
    cases ty <;> by_cases b : frame = 0 <;>
      simp [steps,step,resolveGuard,rawStep,execute,live,code,fuelHeader,src,zeroReturn,zeroCode,
        h,b,fetch,bind,Except.bind,pure,Except.pure,unary,truth,zero,delimit,scan,finish,calls]

end Fuel


namespace Fuel

variable {m : WasmModule} {s z : WasmMachine} {r frame size : Nat}
  {v : Value} {sig : Signature} {xs : List WasmInsn} {i : WasmInsn}

private theorem bind_ok {α β : Type} {v : Exec α} {k : α → Exec β} {z : β} :
    (v >>= k) = .ok z ↔ ∃ a, v = .ok a ∧ k a = .ok z := by
  cases v <;> simp [bind,Except.bind]

private theorem pure_ok {α : Type} {a b : α} : (pure a : Exec α) = .ok b ↔ a = b :=
  by simp [pure,Except.pure]

private def straight : WasmInsn → Bool
  | .block | .ifThen | .end | .br _ | .brTable _ _ | .ret | .call _ | .returnCallIndirect _ => false
  | _ => true

set_option maxHeartbeats 1500000 in
private theorem advance (ok : execute m s i = .ok z) (good : ordinary r (tags s.labels) i)
    (reg : straight i) (ne : r ≠ s.f.fp) :
    z.f = s.f ∧ z.calls = s.calls ∧ z.locals[r]? = s.locals[r]? ∧
      z.labels = s.labels ∧ z.todo = s.todo := by
  cases i <;> simp only [straight,ordinary,decide_eq_true_eq] at reg good <;> try contradiction
  all_goals
    simp only [execute,bind_ok,pure_ok] at ok
    repeat' first
      | obtain ⟨_,_,ok⟩ := ok
      | subst z
      | exact ⟨rfl,rfl,rfl,rfl,rfl⟩
      | exact ⟨rfl,rfl,by simp [Ne.symm ne,good],rfl,rfl⟩
      | contradiction
      | simp only [access] at ok
      | split at ok

/-- At ordinary PCs the remaining list shrinks. A restart instead lands
    at a complete header with a statically bounded continuation. -/
def Position (k : Nat) (tableOk : Nat → Nat → Bool) (f : Func) (frame : Nat)
    (v : Value) (s : WasmMachine) : Prop :=
  s.f = f ∧ s.calls = [] ∧ s.locals[f.counter]? = some v ∧
  Links f.counter k f.sig frame f.code.length tableOk s.labels ∧
  Matched s.todo s.labels ∧
  Metered f.counter k f.sig frame tableOk (tags s.labels) s.todo

def Move (m : WasmModule) (k : Nat) (tableOk : Nat → Nat → Bool) (f : Func) (frame : Nat)
    (v : Value) (s z : WasmMachine) : Prop :=
  z.done = true ∨ (Position k tableOk f frame v z ∧ z.todo.length < s.todo.length) ∨
  (∃ xs, z.todo = fuelHeader f.counter f.sig frame ++ xs ∧
    Position k tableOk f frame v {z with todo := xs} ∧ xs.length ≤ f.code.length) ∨
  ∃ j fn a, s.todo.head? = some (.call j) ∧ m.funcs[j]? = some fn ∧
    z.f = fn ∧ z.todo = fn.code ∧ z.labels = [] ∧ z.calls = [a] ∧
    ∀ vs mem, Position k tableOk f frame v (resume a [] vs mem) ∧ a.todo.length < s.todo.length

private theorem branch_move {k : Nat} {tableOk : Nat → Nat → Bool} {xs st d}
    (calls : s.calls = []) (src : s.locals[s.f.counter]? = some v)
    (links : Links s.f.counter k s.f.sig frame s.f.code.length tableOk s.labels)
    (matched : Matched xs s.labels) (short : xs.length < s.todo.length)
    (lt : d < s.labels.length) (ex : branch {s with todo := xs, stack := st} d = .ok z) :
    Move m k tableOk s.f frame v s z := by
  obtain ⟨l,found,res⟩ := lookup_link links lt
  rcases res with ⟨rest,target,body,le,m,kept⟩ | ⟨none,body,kept⟩
  · simp [branch,fetch,found,target,bind,Except.bind,pure,Except.pure] at ex
    subst z
    exact .inr (.inr (.inl ⟨rest,rfl,⟨rfl,calls,src,kept,m.drop_header,body⟩,le⟩))
  · have ⟨hlt,m'⟩ := matched.branch found
    simp [branch,fetch,found,none,bind,Except.bind,pure,Except.pure] at ex
    subst z
    exact .inr (.inl ⟨⟨rfl,calls,src,kept,m',body⟩,by dsimp only; omega⟩)

def NonTail (k : Nat) (tableOk : Nat → Nat → Bool) (f : Func) (frame : Nat) (s : WasmMachine) : Prop :=
  s.todo = [] ∨
  (∃ xs, s.todo = .loop :: (fuelHeader f.counter f.sig frame ++ xs) ∧
    Metered f.counter k f.sig frame tableOk (true :: tags s.labels) xs) ∨
  (∃ i xs, s.todo = i :: xs ∧ ordinary f.counter (tags s.labels) i ∧
    Metered f.counter k f.sig frame tableOk (meterLabels (tags s.labels) i) xs)

theorem move {k : Nat} {tableOk : Nat → Nat → Bool} {f} (pos : Position k tableOk f frame v s)
    (nonTail : NonTail k tableOk f frame s)
    (length : s.todo.length ≤ f.code.length)
    (ne : f.counter ≠ f.fp) (live : s.done = false) (ok : rawStep m s = .ok z) :
    Move m k tableOk f frame v s z := by
  obtain ⟨eq,calls,src,links,matched,_⟩ := pos
  subst f
  rcases nonTail with h | ⟨xs, h, body⟩ | ⟨i, xs, h, good, tail⟩
  · simp [rawStep,live,h,fetch,bind,Except.bind] at ok
  · rw [h] at matched
    have ex : execute m {s with todo := fuelHeader s.f.counter s.f.sig frame ++ xs} .loop = .ok z := by
      simpa [rawStep,h,live,fetch,bind,Except.bind] using ok
    simp only [execute,bind_ok] at ex
    obtain ⟨⟨alt,after⟩,hd,ex⟩ := ex
    cases hdel : delimit (fuelHeader s.f.counter s.f.sig frame ++ xs) with
    | none => simp [hdel,fetch] at hd
    | some pair =>
      simp only [hdel,fetch,Except.ok.injEq] at hd
      obtain ⟨rfl,rfl⟩ := hd
      have le : xs.length ≤ s.f.code.length := by rw [h] at length; simp at length; omega
      have mPush := matched.push (.inr (.inl rfl)) (r := some (fuelHeader s.f.counter s.f.sig frame ++ xs)) hdel
      cases ex
      refine .inr (.inr (.inl ⟨xs,rfl,⟨rfl,calls,src,?_,mPush.drop_header,body⟩,le⟩))
      exact ⟨fun _ he => ⟨xs,(Option.some.inj he).symm,body,le,mPush⟩,fun he => (nomatch he),links⟩
  · rw [h] at matched
    have short : xs.length < s.todo.length := by simp [h]
    have ex : execute m {s with todo := xs} i = .ok z := by
      simpa [rawStep,h,live,fetch,bind,Except.bind] using ok
    have mTail : i ≠ .block → i ≠ .loop → i ≠ .ifThen → i ≠ .end → i ≠ .otherwise → Matched xs s.labels := by
      intro h1 h2 h3 h4 h5
      cases ls : s.labels with
      | nil => trivial
      | cons l rest =>
        rw [ls] at matched
        obtain ⟨⟨alt,hs⟩,m'⟩ := matched
        exact ⟨⟨alt,by simpa [scan,h1,h2,h3,h4,h5] using hs⟩,m'⟩
    cases reg : straight i with
    | true =>
      have ⟨he,hc,hv,hl,ht⟩ := advance ex good reg ne
      have same : meterLabels (tags s.labels) i = tags s.labels := by
        cases i <;> first | rfl | contradiction
      have mxs : Matched xs s.labels := by
        cases i <;> simp only [straight,ordinary] at reg good <;> try contradiction
        all_goals exact mTail (by simp) (by simp) (by simp) (by simp) (by simp)
      rw [same] at tail
      exact .inr (.inl ⟨⟨he,hc.trans calls,hv.trans src,hl.symm ▸ links,
        by rw [hl,ht]; exact mxs,by rw [hl,ht]; exact tail⟩,by rw [ht]; exact short⟩)
    | false =>
      cases i <;> simp only [straight] at reg <;> try contradiction
      case call k =>
        have mxs := mTail (by simp) (by simp) (by simp) (by simp) (by simp)
        cases found : m.funcs[k]? with
        | none => simp [execute,found,fetch,bind,Except.bind] at ex
        | some fn =>
          simp [execute,found,fetch,bind,Except.bind,pure,Except.pure] at ex
          subst z
          refine .inr (.inr (.inr ⟨k,fn,
            {s.toActivation with todo := xs,stack := s.stack.drop fn.sig.args.length},
            by simp [h],found,rfl,rfl,rfl,?_,?_⟩))
          · simp [callState,calls]
          · exact fun _ _ => ⟨⟨rfl,rfl,src,links,mxs,tail⟩,short⟩
      case ret =>
        simp [execute,finish,calls,pure,Except.pure] at ex
        subst z; exact .inl rfl
      case «end» =>
        cases ls : s.labels with
        | nil =>
          simp [execute,ls,finish,calls,pure,Except.pure] at ex
          subst z; exact .inl rfl
        | cons l rest =>
          simp [execute,ls,pure,Except.pure] at ex
          subst z
          rw [ls] at links tail matched
          obtain ⟨⟨_,hs⟩,m'⟩ := matched
          simp [scan] at hs
          rw [← hs.2] at m'
          exact .inr (.inl ⟨⟨rfl,calls,src,links.2.2,m',tail⟩,short⟩)
      case block =>
        cases delim : delimit xs with
        | none => simp [execute,delim,fetch,bind,Except.bind] at ex
        | some pair =>
          obtain ⟨alt,after⟩ := pair
          have ⟨_,_,afterCode,_⟩ := scan_metered tail (d := 0) delim
          simp [execute,delim,fetch,bind,Except.bind,pure,Except.pure,
            show (WasmInsn.block != .ifThen) = true from rfl,
            show (WasmInsn.block == .loop) = false from rfl] at ex
          subst z
          have mPush := matched.push (.inl rfl) (r := none) delim
          exact .inr (.inl ⟨⟨rfl,calls,src,⟨fun _ e => (nomatch e),fun _ => afterCode,links⟩,mPush,tail⟩,short⟩)
      case br d =>
        have mxs := mTail (by simp) (by simp) (by simp) (by simp) (by simp)
        have lt : d < s.labels.length := by simpa [ordinary,tags] using good
        exact branch_move calls src links mxs short lt ex
      case brTable ds d =>
        have mxs := mTail (by simp) (by simp) (by simp) (by simp) (by simp)
        simp only [ordinary,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,tags,List.length_map] at good
        cases top : s.stack.head? with
        | none => simp [execute,top,fetch,bind,Except.bind] at ex
        | some x =>
          simp only [execute,top,fetch,bind,Except.bind] at ex
          have targetLt : (ds[x.bits]?.getD d) < s.labels.length := by
            cases hg : ds[x.bits]? with
            | none => exact good.1
            | some k => exact good.2 k (List.mem_of_getElem? hg)
          exact branch_move calls src links mxs short targetLt ex
      case ifThen =>
        cases delim : delimit xs with
        | none => simp [execute,delim,fetch,bind,Except.bind] at ex
        | some pair =>
          obtain ⟨alt,after⟩ := pair
          have ⟨altCode,le,afterCode,_⟩ := scan_metered tail (d := 0) delim
          have mPush := matched.push (.inr (.inr rfl)) (r := none) delim
          have ⟨a',hAlt⟩ := scan_alt_after delim
          have mAlt : Matched alt (Label.mk none after :: s.labels) := ⟨⟨a',hAlt⟩,mPush.2⟩
          cases top : s.stack.head? with
          | none => simp [execute,delim,top,fetch,bind,Except.bind,if_test] at ex
          | some x =>
            simp only [execute,delim,fetch,top,bind,Except.bind,pure,Except.pure,
              show (WasmInsn.ifThen != WasmInsn.ifThen) = false by rfl,
              show (WasmInsn.ifThen == WasmInsn.loop) = false by rfl,
              Bool.false_eq_true,↓reduceIte,Except.ok.injEq] at ex
            subst z
            refine .inr (.inl ⟨⟨rfl,calls,src,⟨fun _ e => (nomatch e),fun _ => afterCode,links⟩,?_,?_⟩,?_⟩)
            · dsimp only; split <;> assumption
            · dsimp only; split <;> assumption
            · dsimp only; split <;> omega

end Fuel


namespace Fuel

variable {m : WasmModule} {s z : WasmMachine} {frame : Nat} {v : Value} {f : Func}
  {p : Policy} {limits : List (Span × Bool)} {root : Nat} {result : List WasmValType}

theorem stable (m : WasmModule) (done : s.done = true) (n : Nat) :
    steps m s n = .ok s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [steps,step,rawStep,resolveGuard,done,pure,Except.pure,bind,Except.bind,ih]

theorem after_steps (layout : SafeWasmModule p m) {n : Nat}
    (safe : SafeState p limits root result s) (eq : steps m s n = .ok z) :
    SafeState p limits root result z := by
  induction n generalizing s with
  | zero => cases eq; exact safe
  | succ n ih =>
    cases live : s.done with
    | true => rw [stable m live] at eq; cases eq; exact safe
    | false =>
      rcases safe.step_safe layout live with bad | ⟨t,next,_,state⟩
      · simp [steps,bad,bind,Except.bind] at eq
      · exact ih state (by simpa [steps,next,bind,Except.bind] using eq)

theorem run_done {n : Nat} (eq : steps m s n = .ok z) (done : z.done = true) :
    run m s n = .ok (some z) := by
  induction n generalizing s with
  | zero => cases eq; simp [run,done]
  | succ n ih =>
    cases live : s.done with
    | true => rw [stable m live] at eq; cases eq; simp [run,live,pure,Except.pure]
    | false =>
      cases next : step m s with
      | error e => simp [steps,next,bind,Except.bind] at eq
      | ok t =>
        simp only [steps,next,bind,Except.bind] at eq
        simpa [run,live,next,bind,Except.bind] using ih eq

private theorem member_of_head (safe : SafeState p limits root result s)
    (live : s.done = false) {i} (head : s.todo.head? = some i) :
    i = .ret ∨ i ∈ s.f.code := by
  cases safe with
  | finished done => simp [live] at done
  | returning _ h => exact .inl (Option.some.inj (head.symm.trans h))
  | tailCalling _ h mem => rw [Option.some.inj (head.symm.trans h)]; exact .inr mem
  | running a => exact .inr (a.sub (List.mem_of_mem_head? (by simp [head])))

private theorem child_cost {costs : Costs} {k : Nat} (ok : callsReady costs f)
    (mem : WasmInsn.call k ∈ f.code) :
    ∃ n, costs[k]?.join = some n ∧ n < stepCost costs f := by
  obtain ⟨n,eq⟩ := Option.isSome_iff_exists.mp
    (show costs[k]?.join.isSome from List.all_eq_true.mp ok _ mem)
  exact ⟨n,eq,Nat.lt_succ_of_le (List.le_max?_getD_of_mem
    (List.mem_filterMap.mpr ⟨_,mem,eq⟩))⟩

private theorem bind_trap {α β : Type} {x : Exec α} {g : α → Exec β} :
    (x >>= g) = .error .explicit ↔ x = .error .explicit ∨
      ∃ a, x = .ok a ∧ g a = .error .explicit := by
  cases x <;> simp [bind,Except.bind]

private theorem noFetch {α : Type} {x : Option α} : fetch x ≠ .error .explicit := by
  cases x <;> exact fun e => nomatch e

private theorem noDivide {w op x y} : divide w op false x y ≠ .error .explicit := by
  simp [divide]
  split <;> try split
  all_goals exact fun e => nomatch e

private theorem noFinish : finish s ≠ .error .explicit := by
  unfold finish; split <;> exact fun e => nomatch e

private theorem noBranch {s : WasmMachine} {d : Nat} : branch s d ≠ .error .explicit := by
  unfold branch
  cases s.labels[d]? with
  | none => simp [fetch,bind,Except.bind]
  | some l => cases hr : l.restart <;> simp [hr,fetch,bind,Except.bind,pure,Except.pure]

private theorem noTrap {i} (ok : helperInsn i) : execute m s i ≠ .error .explicit := by
  cases i <;> simp only [helperInsn] at ok <;> try contradiction
  case' float w op => cases w
  case br d => exact noBranch
  case brTable ds d =>
    simp only [execute]
    cases s.stack.head? with
    | none => simp [fetch,bind,Except.bind]
    | some x => simp only [fetch,bind,Except.bind]; exact noBranch
  case block =>
    simp only [execute]
    cases delimit s.todo with
    | none => simp [fetch,bind,Except.bind]
    | some pair =>
      simp [fetch,bind,Except.bind,pure,Except.pure,
        show (WasmInsn.block != .ifThen) = true from rfl]
  all_goals
    simp [execute,bind_trap,noFetch,noDivide,noFinish,pure,Except.pure,if_test]
    <;> split <;> first | apply noFinish | exact fun e => nomatch e

private theorem scan_length {xs alt after d} (h : scan xs d = some (alt,after)) :
    alt.length ≤ xs.length := by
  induction xs generalizing d with
  | nil => simp [scan] at h
  | cons i xs ih =>
    rw [scan] at h
    split at h
    · split at h
      · cases h; exact Nat.le_refl _
      · exact Nat.le_succ_of_le (ih h)
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨_,_,eq⟩ := h
        cases eq; exact Nat.le_succ _
      · exact Nat.le_succ_of_le (ih h)

private def Back (a : Activation) (rest : List Activation) (z : WasmMachine) : Prop :=
  ∃ vs mem, z = resume a rest vs mem

private def Returns (p : Policy) (limits : List (Span × Bool)) (root : Nat)
    (result : List WasmValType) (m : WasmModule) (costs : Costs) : Prop :=
  ∀ {k : Nat} {f n s a rest}, costs[k]?.join = some n → m.funcs[k]? = some f →
    SafeState p limits root result s → s.f = f → s.todo = f.code → s.labels = [] → s.calls = a :: rest →
    ∃ j z, j ≤ n ∧ steps m s j = .ok z ∧ Back a rest z

private theorem helper_move {a rest i xs} (calls : s.calls = a :: rest)
    (ok : helperInsn i) (noloop : ∀ l ∈ s.labels, l.restart = none)
    (matched : Matched (i :: xs) s.labels)
    (ex : execute m {s with todo := xs} i = .ok z) :
    Back a rest z ∨
    (z.f = s.f ∧ z.calls = s.calls ∧ z.todo.length ≤ xs.length ∧
      (∀ l ∈ z.labels, l.restart = none) ∧ Matched z.todo z.labels) ∨
    ∃ k fn b, i = .call k ∧ m.funcs[k]? = some fn ∧ z.f = fn ∧
      z.todo = fn.code ∧ z.labels = [] ∧ z.calls = b :: s.calls ∧ b.f = s.f ∧ b.todo = xs ∧
      b.labels = s.labels ∧ Matched xs s.labels := by
  have mTail : i ≠ .block → i ≠ .loop → i ≠ .ifThen → i ≠ .end → i ≠ .otherwise → Matched xs s.labels := by
    intro h1 h2 h3 h4 h5
    cases ls : s.labels with
    | nil => trivial
    | cons l rest =>
      rw [ls] at matched
      obtain ⟨⟨alt,hs⟩,m'⟩ := matched
      exact ⟨⟨alt,by simpa [scan,h1,h2,h3,h4,h5] using hs⟩,m'⟩
  cases reg : straight i with
  | true =>
    obtain ⟨r,ne,good⟩ : ∃ r, r ≠ s.f.fp ∧ ordinary r (tags s.labels) i := by
      cases i <;> simp only [helperInsn,straight] at ok reg <;> try contradiction
      case set k => exact ⟨k+s.f.fp+1,by omega,by simp [ordinary]; omega⟩
      case tee k => exact ⟨k+s.f.fp+1,by omega,by simp [ordinary]; omega⟩
      all_goals exact ⟨s.f.fp+1,by omega,rfl⟩
    have mxs : Matched xs s.labels := by
      cases i <;> simp only [helperInsn,straight] at ok reg <;> try contradiction
      all_goals exact mTail (by simp) (by simp) (by simp) (by simp) (by simp)
    have ⟨hf,hc,_,hl,ht⟩ := advance ex good reg ne
    exact .inr (.inl ⟨hf,hc,by rw [ht]; exact Nat.le_refl _,hl ▸ noloop,by rw [hl,ht]; exact mxs⟩)
  | false =>
    cases i <;> simp only [helperInsn,straight] at ok reg <;> try contradiction
    case ret =>
      simp [execute,finish,calls,pure,Except.pure] at ex
      subst z; exact .inl ⟨_,_,rfl⟩
    case «end» =>
      cases h : s.labels with
      | nil =>
        simp [execute,h,finish,calls,pure,Except.pure] at ex
        subst z; exact .inl ⟨_,_,rfl⟩
      | cons l ls =>
        simp [execute,h,pure,Except.pure] at ex
        subst z
        rw [h] at matched noloop
        obtain ⟨⟨_,hs⟩,m'⟩ := matched
        simp [scan] at hs
        rw [← hs.2] at m'
        exact .inr (.inl ⟨rfl,rfl,Nat.le_refl _,fun l' hl' => noloop l' (List.mem_cons_of_mem _ hl'),m'⟩)
    case call k =>
      have mxs := mTail (by simp) (by simp) (by simp) (by simp) (by simp)
      cases h : m.funcs[k]? with
      | none => simp [execute,fetch,h,bind,Except.bind] at ex
      | some fn =>
        simp [execute,fetch,h,bind,Except.bind,pure,Except.pure] at ex
        subst z; exact .inr (.inr ⟨k,fn,_,rfl,h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,mxs⟩)
    case block =>
      cases h : delimit xs with
      | none => simp [execute,fetch,h,bind,Except.bind] at ex
      | some pair =>
        obtain ⟨alt,after⟩ := pair
        simp [execute,h,fetch,bind,Except.bind,pure,Except.pure,
          show (WasmInsn.block != .ifThen) = true from rfl,
          show (WasmInsn.block == .loop) = false from rfl] at ex
        subst z
        have mPush := matched.push (.inl rfl) (r := none) h
        refine .inr (.inl ⟨rfl,rfl,Nat.le_refl _,?_,mPush⟩)
        intro l' hl'
        rcases List.mem_cons.mp hl' with rfl | hmem
        · rfl
        · exact noloop l' hmem
    case br d =>
      have mxs := mTail (by simp) (by simp) (by simp) (by simp) (by simp)
      simp only [execute,branch,bind_ok] at ex
      obtain ⟨l,hf,ex⟩ := ex
      simp only [fetch] at hf
      cases hget : s.labels[d]? with
      | none => simp [hget] at hf
      | some l' =>
        simp [hget] at hf; subst hf
        have hr := noloop l' (List.mem_of_getElem? hget)
        simp [hr,pure_ok] at ex; subst z
        have ⟨hlt,m'⟩ := mxs.branch hget
        exact .inr (.inl ⟨rfl,rfl,by dsimp only; omega,fun x hx => noloop x (List.mem_of_mem_drop hx),m'⟩)
    case brTable ds d =>
      have mxs := mTail (by simp) (by simp) (by simp) (by simp) (by simp)
      simp only [execute,branch,bind_ok] at ex
      obtain ⟨x,hx,l,hf,ex⟩ := ex
      simp only [fetch] at hf
      cases hget : s.labels[ds[x.bits]?.getD d]? with
      | none => simp [hget] at hf
      | some l' =>
        simp [hget] at hf; subst hf
        have hr := noloop l' (List.mem_of_getElem? hget)
        simp [hr,pure_ok] at ex; subst z
        have ⟨hlt,m'⟩ := mxs.branch hget
        exact .inr (.inl ⟨rfl,rfl,by dsimp only; omega,fun x hx => noloop x (List.mem_of_mem_drop hx),m'⟩)
    case ifThen =>
      cases h : delimit xs with
      | none => simp [execute,fetch,h,bind,Except.bind] at ex
      | some pair =>
        obtain ⟨alt,after⟩ := pair
        have le := scan_length (d := 0) h
        have mPush := matched.push (.inr (.inr rfl)) (r := none) h
        have ⟨a',hAlt⟩ := scan_alt_after h
        have mAlt : Matched alt (Label.mk none after :: s.labels) := ⟨⟨a',hAlt⟩,mPush.2⟩
        cases top : s.stack.head? with
        | none => simp [execute,h,top,fetch,if_test,bind,Except.bind] at ex
        | some x =>
          simp [execute,h,top,fetch,if_test,if_tag,bind,Except.bind,pure,Except.pure] at ex
          subst z
          refine .inr (.inl ⟨rfl,rfl,?_,?_,?_⟩)
          · dsimp only; split <;> first | exact le | exact Nat.le_refl _
          · intro l' hl'
            rcases List.mem_cons.mp hl' with rfl | hmem
            · rfl
            · exact noloop l' hmem
          · dsimp only; split <;> assumption

/-- Induction on the remaining suffix counts a whole nested invocation
    as one instruction plus its certified cost. Only the operand stack and
    memory can change when the caller's activation is restored. -/
private theorem helper_run {costs a rest} (layout : SafeWasmModule p m)
    (children : Returns p limits root result m costs)
    (ready : callsReady costs f) (good : f.code.all helperInsn)
    (safe : SafeState p limits root result s) (fn : s.f = f) (calls : s.calls = a :: rest)
    (noloop : ∀ l ∈ s.labels, l.restart = none) (matched : Matched s.todo s.labels) :
    ∃ j z, j ≤ s.todo.length * stepCost costs f ∧ steps m s j = .ok z ∧ Back a rest z := by
  induction len : s.todo.length using Nat.strongRecOn generalizing s with
  | ind n ih =>
    have live : s.done = false := by
      cases h : s.done with
      | false => rfl
      | true => have := (safe.completed h).1; simp [calls] at this
    cases code : s.todo with
    | nil =>
      rcases safe.raw_safe layout live with trap | ⟨_,trap,_⟩ <;>
        simp [rawStep,live,code,fetch,bind,Except.bind] at trap
    | cons i xs =>
      have head := member_of_head safe live (show s.todo.head? = some i by simp [code])
      rw [fn] at head
      have ok : helperInsn i := by
        rcases head with rfl | mem
        · rfl
        · exact List.all_eq_true.mp good _ mem
      have raw : rawStep m s = execute m {s with todo := xs} i := by
        simp [rawStep,live,code,fetch,bind,Except.bind]
      rcases safe.raw_safe layout live with trap | ⟨t,next,_,state⟩
      · exact (noTrap ok (raw.symm.trans trap)).elim
      have go : step m s = .ok t := by simp [step,next,resolveGuard]
      rw [code,List.length_cons] at len
      subst n
      rw [Nat.succ_mul]
      have pos : 0 < stepCost costs f := Nat.succ_pos _
      rcases helper_move calls ok noloop (code ▸ matched) (raw.symm.trans next) with back |
        ⟨hf,hc,le,nl',m'⟩ | ⟨k,g,b,rfl,found,hf,ht,hzl,hc,bf,bt,bl,bm⟩
      · exact ⟨1,t,by omega,by simp [steps,go,bind,Except.bind],back⟩
      · obtain ⟨j,z,lt,eq,back⟩ := ih t.todo.length (by omega) state (hf.trans fn) (hc.trans calls) nl' m' rfl
        have := Nat.mul_le_mul_right (stepCost costs f) le
        exact ⟨j+1,z,by omega,by simp [steps,go,bind,Except.bind,eq],back⟩
      · obtain ⟨cost,hcost,lt⟩ := child_cost ready (head.resolve_left (by simp))
        obtain ⟨j,u,le,eq,vs,mem,rfl⟩ := children hcost found state hf ht hzl hc
        have sub : (resume b s.calls vs mem).todo.length = xs.length := congrArg List.length bt
        obtain ⟨l,z,hl,tail,back⟩ := ih xs.length (by omega) (after_steps layout state eq)
          (bf.trans fn) calls (by simpa [resume,bl] using noloop) (by simpa [resume,bt,bl] using bm) sub
        refine ⟨j+l+1,z,by omega,?_,back⟩
        rw [steps,go]
        change steps m t (j+l) = _
        rw [steps_add,eq]
        exact tail

private theorem costs_sound (layout : SafeWasmModule p m) (depth : Nat) :
    Returns p limits root result m (callCosts m true depth) := by
  induction depth with
  | zero =>
    intro k f n s a rest h
    simp [callCosts] at h
  | succ d ih =>
    intro k f n s a rest h found safe fn code hls calls
    simp only [callCosts,List.getElem?_toArray,List.getElem?_map,found,Option.map_some,Option.join_some,
      Bool.not_true,Bool.false_or,↓reduceIte] at h
    split at h
    · rename_i check
      cases h
      have ⟨ready,good⟩ := Bool.and_eq_true_iff.mp check
      simpa only [code] using helper_run layout ih ready good safe fn calls (by simp [hls]) (by simp [hls,Matched])
    · contradiction

def bodyCost (m : WasmModule) (f : Func) :=
  f.code.length * stepCost (helperCosts m) f + 10

def passCost (m : WasmModule) (f : Func) :=
  if m.table.isEmpty then bodyCost m f
  else max (bodyCost m f) ((m.table.filterMap fun k => m.funcs[k]?.map (bodyCost m)).max?.getD 0)

theorem bodyCost_le_passCost (m : WasmModule) (f : Func) : bodyCost m f ≤ passCost m f := by
  unfold passCost
  split
  · exact Nat.le_refl _
  · exact Nat.le_max_left _ _

theorem table_bodyCost_le_passCost {m : WasmModule} {f g : Func} {j : Nat}
    (hmem : j ∈ m.table) (hfn : m.funcs[j]? = some g) : bodyCost m g ≤ passCost m f := by
  have hne : m.table.isEmpty = false := by
    cases ht : m.table with
    | nil => simp [ht] at hmem
    | cons _ _ => rfl
  simp only [passCost, hne, Bool.false_eq_true, ↓reduceIte]
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  exact List.le_max?_getD_of_mem (List.mem_filterMap.mpr ⟨j, hmem, by simp [hfn]⟩)

structure MeteredGroup (m : WasmModule) (fuels : Nat → Option Nat) (k maxPass : Nat) : Prop where
  member : ∀ j fn, j ∈ m.table → m.funcs[j]? = some fn → fuels j = some k →
    fn.fuel? = some k ∧ fn.counter ≠ fn.fp ∧ callsReady (helperCosts m) fn = true ∧
    fn.code = .get k :: .set fn.counter :: fn.code.drop 2 ∧
    Metered fn.counter k fn.sig fn.frameBytes (tableMeterOk m fuels k) [] (fn.code.drop 2) ∧
    bodyCost m fn ≤ maxPass

private theorem run_gets {args : List Nat} {rest : List WasmInsn}
    (layout : SafeWasmModule p m) (safe : SafeState p limits root result s)
    (live : s.done = false) (code : s.todo = args.map WasmInsn.get ++ rest) :
    ∃ vs : List Value, vs.length = args.length ∧
      (∀ (i l : Nat), args[i]? = some l → vs[i]? = s.locals[l]?) ∧
      steps m s args.length = .ok { s with todo := rest, stack := vs.reverse ++ s.stack } := by
  induction args generalizing s with
  | nil =>
    exact ⟨[], rfl, fun _ _ h => by simp at h, by simp [steps]; cases s with | mk a _ _ _ => cases a; simpa using code⟩
  | cons l ls ih =>
    have head : s.todo.head? = some (.get l) := by simp [code]
    have hraw : rawStep m s = execute m { s with todo := ls.map WasmInsn.get ++ rest } (.get l) := by
      simp [rawStep, live, code, fetch, bind, Except.bind]
    have hnoTrap : rawStep m s ≠ .error .explicit := by
      rw [hraw]
      simp only [execute, fetch, bind, Except.bind, pure, Except.pure]
      cases s.locals[l]? <;> simp
    rcases safe.raw_safe layout live with trap | ⟨t, rawOk, _, state'⟩
    · exact (hnoTrap trap).elim
    have hstep : step m s = .ok t := by simp [step, rawOk, resolveGuard]
    rw [hraw] at rawOk
    cases hl : s.locals[l]? with
    | none => simp [execute, fetch, hl, bind, Except.bind] at rawOk
    | some val =>
      simp [execute, fetch, hl, bind, Except.bind, pure, Except.pure] at rawOk
      subst t
      obtain ⟨vs, hlen, hget, hsteps⟩ := ih state' live rfl
      refine ⟨val :: vs, by simp [hlen], fun i j hij => ?_, ?_⟩
      · cases i with
        | zero => simp at hij; subst hij; simp [hl]
        | succ i => exact hget i j hij
      · rw [List.length_cons, show ls.length + 1 = 1 + ls.length by omega, steps_add]
        simp only [steps, hstep, bind, Except.bind]
        simpa [List.append_assoc] using hsteps

private theorem spend {a b scale : Nat} (lt : a < b) :
    a * scale + scale ≤ b * scale := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ lt

/-- A restart spends at most nine decoded steps including the branch.
    Each call resumes at a shorter suffix within its precomputed cost.
    Tail calls through the function table debit fuel before transferring
    to any matching-signature target in the metered group. -/
theorem finish_by {fuels : Nat → Option Nat} {k maxPass : Nat}
    (layout : SafeWasmModule p m) (group : MeteredGroup m fuels k maxPass)
    (meter : f.fuel?.isSome = true)
    (ne : f.counter ≠ f.fp) (ready : callsReady (helperCosts m) f)
    (hpass : bodyCost m f ≤ maxPass)
    (n : Nat) (safe : SafeState p limits root result s)
    (pos : Position k (tableMeterOk m fuels k) f frame v s) (within : v.bits < 2^64)
    (length : s.todo.length ≤ f.code.length)
    (budget : maxPass * v.bits + s.todo.length * stepCost (helperCosts m) f + 8 ≤ n) :
    ∃ z, steps m s n = .ok z ∧ z.done = true := by
  induction n using Nat.strongRecOn generalizing f frame s v with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases live : s.done with
      | true => exact ⟨s,stable m live _,live⟩
      | false =>
        have hsplit : (∃ args idxLocal typeIdx rest,
            s.todo = tailSeq f.counter f.sig frame args idxLocal typeIdx ++ rest ∧
            args[k]? = some f.counter ∧ tableMeterOk m fuels k typeIdx args.length = true) ∨
            NonTail k (tableMeterOk m fuels k) f frame s := by
          have aux : ∀ todo, Metered f.counter k f.sig frame (tableMeterOk m fuels k) (tags s.labels) todo →
              s.todo = todo →
              (∃ args idxLocal typeIdx rest,
                s.todo = tailSeq f.counter f.sig frame args idxLocal typeIdx ++ rest ∧
                args[k]? = some f.counter ∧ tableMeterOk m fuels k typeIdx args.length = true) ∨
              NonTail k (tableMeterOk m fuels k) f frame s := by
            intro todo hc ht
            cases hc with
            | nil => exact .inr (.inl ht)
            | loop body => exact .inr (.inr (.inl ⟨_, ht, body⟩))
            | cons op tail => exact .inr (.inr (.inr ⟨_, _, ht, op, tail⟩))
            | tailCall hargk htab _ => exact .inl ⟨_, _, _, _, ht, hargk, htab⟩
          exact aux s.todo pos.2.2.2.2.2 rfl
        rcases hsplit with htail | hnotTail
        · obtain ⟨args, idxLocal, typeIdx, rest, htodo, hargk, htab⟩ := htail
          obtain ⟨hfeq, hcalls, hsrc, _, _, _⟩ := pos
          subst f
          have htodoLen : 11 + args.length + (if frame = 0 then 0 else 1) ≤ s.todo.length := by
            rw [htodo]
            by_cases hf : frame = 0
            · have := fuelHeader_length s.f.counter s.f.sig 0
              simp [tailSeq, hf]; omega
            · have := fuelHeader_length s.f.counter s.f.sig frame
              simp [tailSeq, hf]; omega
          have hscale : 1 ≤ stepCost (helperCosts m) s.f := Nat.succ_pos _
          have htodoScale : s.todo.length ≤ s.todo.length * stepCost (helperCosts m) s.f :=
            Nat.le_mul_of_pos_right _ hscale
          have h8 : 8 ≤ n + 1 := by omega
          rw [← Nat.add_sub_of_le h8, steps_add]
          by_cases zero : v.bits = 0
          · have hcode : s.todo = fuelHeader s.f.counter s.f.sig frame ++
                (args.map WasmInsn.get ++ [.get idxLocal] ++
                 (if frame = 0 then [] else [.leave frame]) ++ [.returnCallIndirect typeIdx] ++ rest) := by
              simpa [tailSeq, List.append_assoc] using htodo
            obtain ⟨z, eq, done⟩ := exhaust m live hcalls hsrc zero hcode
            rw [eq]
            exact ⟨z, stable m done _, done⟩
          · let w := alu .w64 .sub v.bits 1
            have hcode : s.todo = fuelHeader s.f.counter s.f.sig frame ++
                (args.map WasmInsn.get ++ [.get idxLocal] ++
                 (if frame = 0 then [] else [.leave frame]) ++ [.returnCallIndirect typeIdx] ++ rest) := by
              simpa [tailSeq, List.append_assoc] using htodo
            let u0 := { s with
              todo := args.map WasmInsn.get ++ [WasmInsn.get idxLocal] ++
                (if frame = 0 then [] else [WasmInsn.leave frame]) ++ [WasmInsn.returnCallIndirect typeIdx] ++ rest,
              locals := s.locals.set s.f.counter w }
            have hdeb : steps m s 8 = .ok u0 := debit live hsrc zero hcode
            have hsub : w.bits + 1 = v.bits := debit_bits zero within
            have hsafe0 : SafeState p limits root result u0 := after_steps layout safe hdeb
            have hcntLt : s.f.counter < s.locals.length := (List.getElem?_eq_some_iff.mp hsrc).choose
            have hu0cnt : u0.locals[s.f.counter]? = some w := by simp [u0, hcntLt]
            rw [hdeb]
            simp only [bind, Except.bind]
            -- Execute args.map .get
            have hargStep : args.length ≤ n + 1 - 8 := by omega
            rw [← Nat.add_sub_of_le hargStep, steps_add]
            obtain ⟨vs, hvsLen, hvsGet, hgets⟩ := run_gets (args := args) layout hsafe0 live
              (rest := [WasmInsn.get idxLocal] ++ (if frame = 0 then [] else [WasmInsn.leave frame]) ++
                [WasmInsn.returnCallIndirect typeIdx] ++ rest) (by simp [u0, List.append_assoc])
            let u1 := { u0 with
              todo := [WasmInsn.get idxLocal] ++ (if frame = 0 then [] else [WasmInsn.leave frame]) ++
                [WasmInsn.returnCallIndirect typeIdx] ++ rest,
              stack := vs.reverse ++ u0.stack }
            have hsafe1 : SafeState p limits root result u1 := after_steps layout hsafe0 hgets
            rw [hgets]; simp only [bind, Except.bind]
            -- Execute .get idxLocal
            have hgetIdxStep : 1 ≤ n + 1 - 8 - args.length := by omega
            rw [← Nat.add_sub_of_le hgetIdxStep, steps_add]
            have hnoTrapIdx : rawStep m u1 ≠ .error .explicit := by
              simp [rawStep, u1, u0, live, fetch, bind, Except.bind, execute]
              cases u0.locals[idxLocal]? <;> simp [pure, Except.pure]
            rcases hsafe1.raw_safe layout live with trap | ⟨u2, hraw2, _, hsafe2⟩
            · exact (hnoTrapIdx trap).elim
            have hstep2 : step m u1 = .ok u2 := by simp [step, hraw2, resolveGuard]
            simp only [rawStep, u1, u0, live, List.cons_append, List.head?_cons, List.tail_cons,
              fetch, bind, Except.bind, execute] at hraw2
            cases hidxV : (s.locals.set s.f.counter w)[idxLocal]? with
            | none => simp [hidxV] at hraw2
            | some idxVal =>
              simp [hidxV, pure, Except.pure] at hraw2
              subst u2
              have hst2 : steps m u1 1 = .ok { u1 with
                  todo := (if frame = 0 then [] else [.leave frame]) ++ [.returnCallIndirect typeIdx] ++ rest,
                  stack := idxVal :: u1.stack } := by
                simp only [steps, hstep2, bind, Except.bind]
                simp [u1, u0, live]
              rw [hst2]
              simp only [bind, Except.bind]
              -- Execute optional .leave frame
              let leaveLen := if frame = 0 then 0 else 1
              have hlvStep : leaveLen ≤ n + 1 - 8 - args.length - 1 := by simp [leaveLen]; omega
              rw [← Nat.add_sub_of_le hlvStep, steps_add]
              have hleave : ∃ u3, steps m { u1 with
                  todo := (if frame = 0 then [] else [.leave frame]) ++ [.returnCallIndirect typeIdx] ++ rest,
                  stack := idxVal :: u1.stack } leaveLen = .ok u3 ∧
                  u3.f = s.f ∧ u3.done = false ∧ u3.calls = [] ∧
                  u3.todo = .returnCallIndirect typeIdx :: rest ∧
                  u3.stack = idxVal :: (vs.reverse ++ s.stack) ∧
                  SafeState p limits root result u3 := by
                by_cases hf0 : frame = 0
                · refine ⟨{ u1 with todo := .returnCallIndirect typeIdx :: rest, stack := idxVal :: u1.stack },
                    by simp [leaveLen, hf0, steps], rfl, live, hcalls, rfl, rfl,
                    by simpa [u1, u0, hf0, live] using hsafe2⟩
                · simp only [leaveLen, hf0, ↓reduceIte]
                  have hraw3 : rawStep m { u1 with
                      todo := .leave frame :: .returnCallIndirect typeIdx :: rest,
                      stack := idxVal :: u1.stack } =
                      .ok { u1 with
                        todo := .returnCallIndirect typeIdx :: rest,
                        stack := idxVal :: u1.stack,
                        mem.sp := u1.localBits s.f.fp + frame } := by
                    simp [rawStep, u1, u0, live, fetch, bind, Except.bind, execute, pure, Except.pure,
                      WasmMachine.localBits]
                  have hstep3 : step m { u1 with
                      todo := .leave frame :: .returnCallIndirect typeIdx :: rest,
                      stack := idxVal :: u1.stack } =
                      .ok { u1 with
                        todo := .returnCallIndirect typeIdx :: rest,
                        stack := idxVal :: u1.stack,
                        mem.sp := u1.localBits s.f.fp + frame } := by
                    simp [step, hraw3, resolveGuard]
                  have hst3 : steps m { u1 with
                      todo := .leave frame :: .returnCallIndirect typeIdx :: rest,
                      stack := idxVal :: u1.stack } 1 =
                      .ok { u1 with
                        todo := .returnCallIndirect typeIdx :: rest,
                        stack := idxVal :: u1.stack,
                        mem.sp := u1.localBits s.f.fp + frame } := by
                    simp [steps, hstep3, bind, Except.bind]
                  exact ⟨_, hst3, rfl, live, hcalls, rfl, rfl,
                    after_steps layout (by simpa [u1, u0, hf0, live] using hsafe2) hst3⟩
              obtain ⟨u3, hlvOk, hu3f, hu3live, hu3calls, hu3todo, hu3stack, hsafe3⟩ := hleave
              rw [hlvOk]; simp only [bind, Except.bind]
              -- Execute .returnCallIndirect typeIdx
              have hrcStep : 1 ≤ n + 1 - 8 - args.length - 1 - leaveLen := by simp [leaveLen]; omega
              rw [← Nat.add_sub_of_le hrcStep, steps_add]
              have hmet3 : returningGuard u3 = true := by
                simp [returningGuard, hu3f, meter, hu3todo]
              rcases hsafe3.step_safe layout hu3live with trap | ⟨u4, hstep4, heff4, hsafe4⟩
              · rw [step, step_fault trap] at trap
                simp [resolveGuard, hmet3, guardReturn, finish, hu3calls, pure, Except.pure] at trap
              rw [show steps m u3 1 = .ok u4 by simp [steps, hstep4, bind, Except.bind]]
              simp only [bind, Except.bind]
              rcases heff4 with ⟨hraw4, _⟩ | ⟨_, _, heq4, _⟩
              · simp only [rawStep, hu3live, hu3todo, Bool.false_eq_true, ↓reduceIte,
                  List.head?_cons, List.tail_cons, fetch,
                  bind, Except.bind, pure, Except.pure, execute, hu3stack] at hraw4
                cases hslot : m.table[idxVal.bits]? with
                | none => simp [hslot, throw, throwThe, MonadExceptOf.throw] at hraw4
                | some fidx =>
                  rw [hslot] at hraw4; dsimp only at hraw4
                  cases hfn : m.funcs[fidx]? with
                  | none => rw [hfn] at hraw4; cases hraw4
                  | some fn =>
                    rw [hfn] at hraw4; dsimp only at hraw4
                    cases hproto : m.funcs[typeIdx]? with
                    | none => rw [hproto] at hraw4; cases hraw4
                    | some proto =>
                      rw [hproto] at hraw4; dsimp only at hraw4
                      cases hsigB : (fn.sig == proto.sig) with
                      | false =>
                        rw [hsigB] at hraw4
                        simp [throw, throwThe, MonadExceptOf.throw] at hraw4
                      | true =>
                        have hsig : fn.sig = proto.sig := by
                          rcases fn with ⟨⟨a1, r1⟩, _, _⟩
                          rcases proto with ⟨⟨a2, r2⟩, _, _⟩
                          change (a1 == a2 && r1 == r2) = true at hsigB
                          simpa using hsigB
                        rw [hsigB] at hraw4
                        simp only [↓reduceIte, Except.ok.injEq] at hraw4
                        subst u4
                        simp only [tableMeterOk, hproto, Bool.and_eq_true, decide_eq_true_eq,
                          List.all_eq_true] at htab
                        have hfidxMem : fidx ∈ m.table := List.mem_of_getElem? hslot
                        have hfnFuel : fuels fidx = some k := by
                          have h := htab.2 fidx hfidxMem
                          rw [hfn] at h
                          simpa [hsigB, bne] using h
                        obtain ⟨hfnFuelEq, hfnNe, hfnReady, hfnCode, hfnMet, hfnPass⟩ :=
                          group.member fidx fn hfidxMem hfn hfnFuel
                        have hargLenEq : fn.sig.args.length = args.length := by
                          rw [hsig]; exact htab.1
                        have hvsTake : (vs.reverse ++ s.stack).take fn.sig.args.length = vs.reverse := by
                          rw [List.take_append_of_le_length (by simp [hvsLen, hargLenEq]),
                            List.take_of_length_le (by simp [hvsLen, hargLenEq])]
                        let u4' := tailCallState
                          { f := u3.f, locals := u3.locals, stack := vs.reverse ++ s.stack,
                            labels := u3.labels, frameSize := u3.frameSize,
                            initialized := u3.initialized, todo := rest, mem := u3.mem, calls := u3.calls } fn
                        have hu4Loc : u4'.locals = vs ++ fn.locals.map (fun t => Value.mk t 0) := by
                          simp [u4', tailCallState, hvsTake]
                        have hkLt : k < vs.length := by
                          rw [hvsLen]; exact (List.getElem?_eq_some_iff.mp hargk).choose
                        have hu4k : u4'.locals[k]? = some w := by
                          rw [hu4Loc, List.getElem?_append_left hkLt, hvsGet k s.f.counter hargk, hu0cnt]
                        have hfnCntLt : fn.counter < u4'.locals.length := by
                          cases hsafe4 with
                          | running a4 =>
                            have h1 := congrArg List.length a4.locals
                            simp only [List.length_map, List.length_append] at h1
                            have h2 := a4.safe.fp.2
                            change fn.fp - 1 < _
                            change u4'.locals.length = fn.sig.args.length + fn.locals.length at h1
                            change fn.fp < fn.sig.args.length + fn.locals.length at h2
                            omega
                          | returning _ hhead =>
                            change fn.code.head? = some .ret at hhead
                            rw [hfnCode] at hhead; cases hhead
                          | tailCalling _ hhead =>
                            change fn.code.head? = some (.returnCallIndirect _) at hhead
                            rw [hfnCode] at hhead; cases hhead
                          | finished hdone => simp [tailCallState] at hdone
                        -- Execute 2-step callee prologue (.get k; .set fn.counter)
                        have hproStep : 2 ≤ n + 1 - 8 - args.length - 1 - leaveLen - 1 := by
                          have := hfnPass
                          rw [← hsub, Nat.mul_succ] at budget
                          simp only [bodyCost] at this
                          have hscFn : 1 ≤ stepCost (helperCosts m) fn := Nat.succ_pos _
                          have hfnLen : 2 ≤ fn.code.length := by rw [hfnCode]; simp
                          have : 2 ≤ fn.code.length * stepCost (helperCosts m) fn :=
                            Nat.le_trans hfnLen (Nat.le_mul_of_pos_right _ hscFn)
                          simp [leaveLen]; omega
                        rw [← Nat.add_sub_of_le hproStep, steps_add]
                        let u5 := { u4' with locals := u4'.locals.set fn.counter w, todo := fn.code.drop 2 }
                        have hpro : steps m u4' 2 = .ok u5 := by
                          have hlive4 : u4'.done = false := rfl
                          have htodo4 : u4'.todo = .get k :: .set fn.counter :: fn.code.drop 2 := hfnCode
                          simp [steps, step, resolveGuard, rawStep, hlive4, htodo4, execute,
                            fetch, bind, Except.bind, pure, Except.pure, hu4k, u5]
                        change ∃ z, (steps m u4' 2 >>= fun t =>
                          steps m t (n + 1 - 8 - args.length - 1 - leaveLen - 1 - 2)) = .ok z ∧ z.done = true
                        rw [hpro]; simp only [bind, Except.bind]
                        have hpos5 : Position k (tableMeterOk m fuels k) fn fn.frameBytes w u5 :=
                          ⟨rfl, hu3calls, by simp [u5, hfnCntLt], trivial, trivial, hfnMet⟩
                        have hremLt : n + 1 - 8 - args.length - 1 - leaveLen - 1 - 2 < n + 1 := by omega
                        have hfnDropLe : (fn.code.drop 2).length ≤ fn.code.length := by simp
                        have hfnBudget : maxPass * w.bits +
                            (fn.code.drop 2).length * stepCost (helperCosts m) fn + 8 ≤
                            n + 1 - 8 - args.length - 1 - leaveLen - 1 - 2 := by
                          rw [← hsub, Nat.mul_succ] at budget
                          have h1 := Nat.mul_le_mul_right (stepCost (helperCosts m) fn) hfnDropLe
                          simp only [bodyCost] at hfnPass
                          simp only [leaveLen]
                          omega
                        exact ih (n + 1 - 8 - args.length - 1 - leaveLen - 1 - 2) hremLt
                          (show fn.fuel?.isSome = true by simp [hfnFuelEq]) hfnNe hfnReady hfnPass
                          (after_steps layout hsafe4 hpro) hpos5 (by omega) hfnDropLe hfnBudget
              · simp [guardReturn, finish, hu3calls, pure, Except.pure] at heq4
                subst u4
                exact ⟨_, stable m rfl _, rfl⟩
        · have met : returningGuard s = true := by
            simp only [returningGuard,pos.1,meter,Bool.true_and,decide_eq_true_eq]
            rcases hnotTail with h | ⟨_, h, _⟩ | ⟨i, _, h, op, _⟩
            · simp [h]
            · simp [h]
            · simp only [h, List.head?_cons]
              intro eq; cases eq; contradiction
          rcases safe.step_safe layout live with trap | ⟨t,next,effect,state⟩
          · rw [step,step_fault trap] at trap
            simp [resolveGuard,met,guardReturn,finish,pos.2.1,pure,Except.pure] at trap
          simp only [steps,next,bind,Except.bind]
          rcases effect with ⟨ok,_⟩ | ⟨_,_,eq,_⟩
          · have scale : 0 < stepCost (helperCosts m) f := Nat.succ_pos _
            rcases move pos hnotTail length ne live ok with done | ⟨go,lt⟩ | ⟨xs,code,point,le⟩ |
              ⟨j,fn,a,head,found,hf,ht,hzl,hc,back⟩
            · exact ⟨t,stable m done _,done⟩
            · have := spend (scale := stepCost (helperCosts m) f) lt
              exact ih n (by omega) meter ne ready hpass state go within (by omega) (by omega)
            · cases h : t.done with
              | true => exact ⟨t,stable m h _,h⟩
              | false =>
                obtain ⟨same,calls,src,links,matched,body⟩ := point
                have enough : 8 ≤ n := by
                  have : s.todo.length > 0 := by
                    apply Classical.byContradiction; intro no
                    have nil : s.todo = [] := List.length_eq_zero_iff.mp (by omega)
                    simp [rawStep,live,nil,fetch,bind,Except.bind] at ok
                  have := Nat.mul_pos this scale
                  omega
                rw [← Nat.add_sub_of_le enough,steps_add]
                by_cases zero : v.bits = 0
                · obtain ⟨z,eq,done⟩ := exhaust m h calls src zero code
                  rw [eq]
                  exact ⟨z,stable m done _,done⟩
                · let w := alu .w64 .sub v.bits 1
                  let u := {t with todo := xs,locals := t.locals.set f.counter w}
                  have eq : steps m t 8 = .ok u := debit h src zero code
                  rw [eq]
                  have idx : f.counter < t.locals.length := (List.getElem?_eq_some_iff.mp src).choose
                  have atU : Position k (tableMeterOk m fuels k) f frame w u :=
                    ⟨same,calls,by simp [u,idx],links,matched,body⟩
                  have sub : w.bits + 1 = v.bits := debit_bits zero within
                  rw [← sub,Nat.mul_succ] at budget
                  have := Nat.mul_le_mul_right (stepCost (helperCosts m) f) le
                  simp only [bodyCost] at hpass
                  exact ih (n-8) (by omega) meter ne ready hpass (after_steps layout state eq) atU
                    (by omega) le (by change _ + xs.length * stepCost (helperCosts m) f + 8 ≤ n-8; omega)
            · have mem := (member_of_head safe live head).resolve_left (by simp)
              rw [pos.1] at mem
              obtain ⟨cost,hcost,lt⟩ := child_cost ready mem
              obtain ⟨j',u,le,eq,vs,mem,rfl⟩ := costs_sound layout m.funcs.length hcost found state hf ht hzl hc
              have ⟨go,short⟩ := back vs mem
              have := spend (scale := stepCost (helperCosts m) f) short
              rw [← Nat.add_sub_of_le (show j' ≤ n by omega),steps_add,eq]
              exact ih (n-j') (by omega) meter ne ready hpass (after_steps layout state eq) go within
                (by change a.todo.length ≤ _; omega)
                (by change _ + a.todo.length * stepCost (helperCosts m) f + 8 ≤ n-j'; omega)
          · simp [guardReturn,finish,pos.2.1,pure,Except.pure] at eq
            subst t
            exact ⟨_,stable m rfl _,rfl⟩

end Fuel

end MallowCert.Wasm
