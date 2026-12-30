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

/-- Deliberately stricter than the Wasm validation algorithm. Blocks are
    void at stack height zero. Dead tails can only close a control frame. -/
def transfer (p : Policy) (c : Contract) (f : Func) (t : Types) (i : WasmInsn) : Option Types := do
  guard (!t.closed && (!t.dead || i == .end || i == .otherwise))
  guard (!t.leaving || i == .ret)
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
    return { t with dead := false, labels := .elseArm :: t.labels.tail }
  | .end =>
    if t.labels.isEmpty then
      guard (t.dead || (c.frame == 0 && t.stack == ret))
      return { t with closed := true }
    guard t.stack.isEmpty
    return { t with labels := t.labels.tail, dead := false }
  | .br n | .brIf n =>
    guard (n < t.labels.length)
    if i == .br n then
      guard t.stack.isEmpty
      return terminal
    guard (t.stack == [.i32])
    return { t with stack := [], origins := [] }
  | .ret =>
    guard (t.stack == ret && (c.frame == 0 || t.leaving))
    return terminal
  | .unreachable => return terminal
  | .call k =>
    let callee ← p.funcs[k]?
    guard (callOK c callee t.origins)
    t.effect callee.sig.args.reverse callee.sig.result.toList
  | .select =>
    let ty ← t.stack[1]?
    t.effect [.i32, ty, ty] [ty]
  | .drop => t.effect [← t.stack.head?] []
  | .get k =>
    guard (k ≤ f.fp)
    let ty ← types[k]?
    return { t with stack := ty :: t.stack, origins := some k :: t.origins }
  | .set k | .tee k =>
    guard (k < f.fp && !c.grants.any fun g => g.region.protects k)
    let ty ← types[k]?
    t.effect [ty] (if i == .set k then [] else [ty])
  | .globalSet => none
  | .globalGet => t.effect [] [.i32]
  | .enter n floor =>
    guard (!t.entered && t.labels.isEmpty && t.stack.isEmpty && n > 0 && n == c.frame && floor == p.floor)
    return { t with entered := true }
  | .leave n =>
    guard (t.entered && n == c.frame && t.stack == ret)
    return { t with leaving := true }
  | .iconst w _ => t.effect [] [w.ty]
  | .fconst _ => t.effect [] [.f32]
  | .checkedTrunc w _ => t.effect [.f32] [w.ty]
  | .unary (.trunc _ _) => none
  | .unary op => t.effect [op.types.1] [op.types.2]
  | .bin w _ | .quot w _ _ => t.effect [w.ty, w.ty] [w.ty]
  | .divConst w _ _ => t.effect [w.ty] [w.ty]
  | .cmp w _ => t.effect [w.ty, w.ty] [.i32]
  | .float op => t.effect [.f32, .f32] [op.result]
  | .vector _ => t.effect [.v128, .v128] [.v128]
  | .mem op _ _ =>
    guard (c.frame == 0 || t.entered)
    guard (op != .storeV || types[scratch f.fp .v128]? == some .v128)
    if op.write then t.effect [op.ty, .i32] [] else t.effect [.i32] [op.ty]

inductive Typed (p : Policy) (c : Contract) (f : Func) : Types → List WasmInsn → Prop where
  | done {t} : t.closed = true → Typed p c f t []
  | cons {t u i xs} : transfer p c f t i = some u → Typed p c f u xs → Typed p c f t (i :: xs)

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
      split <;> exact fun h => nomatch h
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
      subst next
      exact wf.rodata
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
  | .unreachable | .block | .loop | .ifThen | .otherwise | .end | .br _ | .brIf _
  | .ret | .call _ | .drop | .select | .get _ | .set _ | .tee _ | .globalGet | .globalSet
  | .iconst _ _ | .fconst _ | .unary _ | .bin _ _ | .cmp _ _ | .float _ | .vector _
  | .checkedTrunc _ _ | .enter _ _ | .leave _ => true

structure SafeFunc (p : Policy) (c : Contract) (f : Func) : Prop where
  abi : f.sig = c.sig
  grants : ∀ g ∈ c.grants, grantOK p c g = true
  typed : Typed p c f {} f.code
  loadsStores : ∀ op off cap, .mem op off cap ∈ f.code → AccessSafe p c op off cap
  division : ∀ w op g, .quot w op g ∈ f.code → ∀ x y, DivSafe w op g x y
  constantDiv : ∀ w op k, .divConst w op k ∈ f.code → ∀ x, DivSafe w op false x (word w k).bits

def checkFunc (p : Policy) (c : Contract) (f : Func) : Bool :=
  let slots : List WasmValType := [.i32, .i32, .i32, .i64, .f32, .i64]
  let tail := f.locals.drop (f.fp - f.sig.args.length)
  decide (f.sig = c.sig) && f.fp ≥ f.sig.args.length &&
    (tail == slots || tail == slots ++ [.v128]) && c.frame < 2^32 &&
    c.grants.all (grantOK p c) && typeCheck p c f {} f.code && f.code.all (checkInsn c)

theorem checkFunc_sound {p c f} (size : p.pages < 65536) (h : checkFunc p c f = true) :
    SafeFunc p c f := by
  simp only [checkFunc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨sig, _⟩, _⟩, _⟩, grants⟩, typed⟩, checks⟩ := h
  exact ⟨sig, grants, typeCheck_sound _ _ _ _ _ typed,
    fun _ _ _ mem => checkAccess_sound size (checks _ mem),
    fun _ _ _ mem _ _ => divide_safe (.inl (checks _ mem)),
    fun _ _ _ mem => checkConst_sound (checks _ mem)⟩

def certify (p : Policy) (m : WasmModule) : Bool :=
  decide (m.exports = p.exports) && decide (m.segments = p.segments) &&
  decide (m.pages = p.pages) && 0 < p.pages && p.pages < 65536 && p.floor ≤ p.pages*65536 &&
  decide (("memory" :: p.exports.map Prod.fst).Nodup) &&
  p.exports.all (fun x => x.2 < m.funcs.length) &&
  p.segments.all (fun d => d.addr + d.bytes.length ≤ p.floor && !d.bytes.isEmpty) &&
  decide (p.segments.Pairwise fun a b => a.addr + a.bytes.length ≤ b.addr) &&
  decide (m.funcs.length = p.funcs.length) &&
  (p.funcs.zip m.funcs).all (fun (c,f) => checkFunc p c f)

structure SafeWasmModule (p : Policy) (m : WasmModule) : Prop where
  abi : m.exports = p.exports
  data : m.segments = p.segments
  pages : m.pages = p.pages
  names : ("memory" :: p.exports.map Prod.fst).Nodup
  layout : p.floor ≤ p.pages*65536 ∧ p.pages < 65536 ∧
    (∀ d ∈ p.segments, d.addr + d.bytes.length ≤ p.floor) ∧
    p.segments.Pairwise (fun a b => a.addr + a.bytes.length ≤ b.addr)
  count : m.funcs.length = p.funcs.length
  functions : ∀ c f, (c,f) ∈ p.funcs.zip m.funcs → SafeFunc p c f
  exports : ∀ x ∈ p.exports, ∃ c f, p.funcs[x.2]? = some c ∧ m.funcs[x.2]? = some f ∧ SafeFunc p c f

theorem certify_sound {p m} (h : certify p m = true) : SafeWasmModule p m := by
  simp only [certify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨abi, seg⟩, pages⟩, _⟩, size⟩, floor⟩, names⟩, exp⟩, extent⟩, disjoint⟩, count⟩, all⟩ := h
  have safe : ∀ c f, (c,f) ∈ p.funcs.zip m.funcs → SafeFunc p c f :=
    fun c f mem => checkFunc_sound size (all (c,f) mem)
  refine ⟨abi, seg, pages, names, ⟨floor, size, fun d hd => (extent d hd).1, disjoint⟩, count, safe, ?_⟩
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

theorem SafeFunc.step_memory {m : WasmModule} {s : WasmMachine} {p c op off cap}
    (safe : SafeFunc p c s.f) (wf : MemWF p c s)
    (mem : WasmInsn.mem op off cap ∈ s.f.code)
    (i : s.todo.head? = some (.mem op off cap)) :
    step m s ≠ .error .bounds := by
  obtain ⟨_, _, _, _, _, bound⟩ := safe.loadsStores op off cap mem
  unfold step
  split
  · exact fun h => nomatch h
  rw [i]
  simp only [fetch, bind, Except.bind]
  cases ha : (if op.write then s.stack[1]? else s.stack.head?) with
  | none => exact fun h => nomatch h
  | some a =>
    cases hd : s.stack.head? with
    | none => exact fun h => nomatch h
    | some v => exact (bound _ (wf.pop _) a.bits v.bits).1

theorem SafeFunc.step_division {m : WasmModule} {s : WasmMachine} {p c w op g}
    (safe : SafeFunc p c s.f) (mem : WasmInsn.quot w op g ∈ s.f.code)
    (i : s.todo.head? = some (.quot w op g)) :
    step m s ≠ .error .zero ∧ step m s ≠ .error .overflow := by
  unfold step
  split
  · constructor <;> exact fun h => nomatch h
  rw [i]
  simp only [fetch, bind, Except.bind]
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

end MallowCert.Wasm
