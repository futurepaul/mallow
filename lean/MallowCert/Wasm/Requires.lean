import MallowCert.WasmMachine

namespace MallowCert.Wasm.Guards
open Core

def cmp : ReqOp → Cmp
  | .eq => .eq | .ne => .ne
  | .ltU => .ltU | .leU => .leU | .gtU => .gtU | .geU => .geU
  | .ltS => .ltS | .leS => .leS | .gtS => .gtS | .geS => .geS

theorem cmp_test (op : ReqOp) (x y : Nat) :
    comparison .w64 (cmp op) x y = truth (op.test x y) := by cases op <;> rfl

def widen : ReqKind → List WasmInsn
  | .word => []
  | .u32 => [.unary (.extend false)]
  | .i32 => [.unary (.extend true)]
  | .u8 => [.iconst .w32 255,.bin .w32 .and,.unary (.extend false)]
  | .u16 => [.iconst .w32 65535,.bin .w32 .and,.unary (.extend false)]
  | .i8 => [.iconst .w32 24,.bin .w32 .shl,.iconst .w32 24,.bin .w32 .shrS,.unary (.extend true)]
  | .i16 => [.iconst .w32 16,.bin .w32 .shl,.iconst .w32 16,.bin .w32 .shrS,.unary (.extend true)]
  | .bool => [.iconst .w32 0,.cmp .w32 .ne,.unary (.extend false)]

def operand : ReqAtom → List WasmInsn
  | .lit x => [.iconst .w64 x.toInt]
  | .arg _ n k => .get n :: widen k

def guardCode (p : RequiresPred) : List WasmInsn :=
  operand p.lhs ++ operand p.rhs ++
    [.cmp .w64 (cmp p.op),.unary (.eqz .w32),.ifThen,.unreachable,.end]

def valid (n : Nat) : ReqAtom → Bool
  | .lit _ => true
  | .arg stack i _ => !stack && i < n

def check (ps : List RequiresPred) (f : Func) : Bool :=
  let code := ps.flatMap guardCode
  ps.all (fun p => valid f.sig.args.length p.lhs && valid f.sig.args.length p.rhs) &&
    decide (f.code.take code.length = code)

def normalize (v : Value) : ReqKind → Value
  | .word => v
  | .u32 => unary (.extend false) v.bits
  | .i32 => unary (.extend true) v.bits
  | .u8 => unary (.extend false) (alu .w32 .and v.bits 255).bits
  | .u16 => unary (.extend false) (alu .w32 .and v.bits 65535).bits
  | .i8 => unary (.extend true) (alu .w32 .shrS (alu .w32 .shl v.bits 24).bits 24).bits
  | .i16 => unary (.extend true) (alu .w32 .shrS (alu .w32 .shl v.bits 16).bits 16).bits
  | .bool => unary (.extend false) (comparison .w32 .ne v.bits 0).bits

def value (s : WasmMachine) : ReqAtom → Value
  | .lit x => word .w64 x.toInt
  | .arg _ n k => normalize (s.locals[n]?.getD ⟨.i32,0⟩) k

/-- Every intermediate instruction is read-only, including with respect to
    the shadow stack. The final explicit trap is a literal unreachable. -/
def pureOp : Option WasmInsn → Bool
  | some (.get ..) | some (.iconst ..) | some (.unary ..) | some (.bin ..) | some (.cmp ..)
  | some .ifThen | some .end => true
  | _ => false

inductive Traps (m : WasmModule) : WasmMachine → Prop where
  | stop {s} : s.todo.head? = some .unreachable → step m s = .error .explicit → Traps m s
  | next {s t} : pureOp s.todo.head? → step m s = .ok t → Traps m t → Traps m s

def atCode (s : WasmMachine) (code : List WasmInsn) (stack : List Value) : WasmMachine :=
  {s with todo := code, stack, done := false}

theorem operand_traps {m} {s : WasmMachine} {a rest st} (h : valid s.locals.length a)
    (tail : Traps m (atCode s rest (value s a :: st))) :
    Traps m (atCode s (operand a ++ rest) st) := by
  cases a with
  | lit x => exact .next rfl rfl tail
  | arg stack i k =>
    have lt := (Bool.and_eq_true_iff.mp h).2
    let v := s.locals[i]'(of_decide_eq_true lt)
    have hv : s.locals[i]? = some v := List.getElem?_eq_getElem _
    simp only [value,hv,Option.getD_some] at tail
    apply Traps.next (t := atCode s (widen k ++ rest) (v :: st)) rfl
    · simp [step, resolveGuard, rawStep, atCode, execute, operand, fetch, hv, bind, Except.bind, pure, Except.pure]
    cases k <;> first
      | exact tail
      | exact .next rfl rfl tail
      | exact .next rfl rfl (.next rfl rfl (.next rfl rfl tail))
      | exact .next rfl rfl (.next rfl rfl (.next rfl rfl (.next rfl rfl (.next rfl rfl tail))))

theorem branch_traps {m s rest} (b : Bool)
    (tail : b = true → Traps m (atCode s rest [])) :
    Traps m (atCode s (.unary (.eqz .w32) :: .ifThen :: .unreachable :: .end :: rest) [truth b]) := by
  have stop (t : WasmMachine) (h : t.todo.head? = some .unreachable) (d : t.done = false) :
      Traps m t := by
    apply Traps.stop h
    simp [step,resolveGuard,returningGuard,rawStep,h,d,execute,fetch,bind,Except.bind,throw]
    rfl
  cases b
  · exact .next rfl rfl (.next rfl rfl (stop _ rfl rfl))
  · exact .next rfl rfl (.next rfl rfl (.next rfl rfl (tail rfl)))

theorem guards_trap {m} {s : WasmMachine} {ps : List RequiresPred} {rest}
    (h : ∀ p ∈ ps, valid s.locals.length p.lhs = true ∧ valid s.locals.length p.rhs = true)
    (bad : evalRequires (fun a => (value s a).bits) ps = false) :
    Traps m (atCode s (ps.flatMap guardCode ++ rest) []) := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    simp only [List.flatMap_cons,guardCode,List.append_assoc,List.cons_append,List.nil_append]
    apply operand_traps (h p (.head _)).1
    apply operand_traps (h p (.head _)).2
    apply Traps.next rfl (t := atCode s (.unary (.eqz .w32) :: .ifThen :: .unreachable :: .end :: (ps.flatMap guardCode ++ rest))
      [comparison .w64 (cmp p.op) (value s p.lhs).bits (value s p.rhs).bits]) rfl
    rw [cmp_test]
    apply branch_traps
    intro pass
    rw [requires_cons,pass,Bool.true_and] at bad
    exact ih (fun q hq => h q (.tail _ hq)) bad

theorem checked {m} {s : WasmMachine} {ps : List RequiresPred}
    (ok : check ps s.f) (len : s.f.sig.args.length ≤ s.locals.length)
    (code : s.todo = s.f.code) (stack : s.stack = []) (live : s.done = false)
    (bad : evalRequires (fun a => (value s a).bits) ps = false) : Traps m s := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  have valid' (a) (ha : valid s.f.sig.args.length a) : valid s.locals.length a := by
    cases a <;> simp [valid] at ha ⊢
    exact ⟨ha.1, Nat.lt_of_lt_of_le ha.2 len⟩
  have t := guards_trap (m := m) (rest := s.f.code.drop (ps.flatMap guardCode).length)
    (fun p hp => ⟨valid' _ (ok.1 p hp).1,valid' _ (ok.1 p hp).2⟩) bad
  have eq := List.take_append_drop (ps.flatMap guardCode).length s.f.code
  rw [ok.2] at eq
  rw [eq,← code] at t
  simpa only [atCode,← stack,← live] using t

end MallowCert.Wasm.Guards
