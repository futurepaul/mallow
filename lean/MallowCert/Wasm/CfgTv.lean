import MallowCert.Core.CfgTv
import MallowCert.WasmMachine

/-! Translation validation over the same guarded instructions as the object
checker. A PC is an index into the decoded body. Its concrete interpretation
includes both the remaining instructions and the structured label stack.
Only successful steps are compared. Calls include the ABI return, with
arbitrary memory and result, and each load gets its own reply. -/
namespace MallowCert.Wasm.Cfg
open Core.CfgTv

abbrev W := BitVec 64
abbrev Width := Wasm.Word

inductive Op where
  | un (op : Unary)
  | fp (w : Width) (op : FBin)
  | bin (w : Width) (op : Bin)
  | cmp (w : Width) (op : Cmp)
  | quot (w : Width) (op : DivOp) (guarded : Bool)
  | select
  deriving DecidableEq, Repr

abbrev E := Term Op
abbrev H := Home Nat
abbrev Cert := BlockHomeCert Nat
abbrev Proc := CfgIrProc Op

def bits (x : Value) : W := BitVec.ofNat 64 x.bits

def eval : Algebra Op
  | .un o, x, _, _ => bits (unary o x.toNat)
  | .fp w o, x, y, _ => bits (scalarFP w o x.toNat y.toNat)
  | .bin w o, x, y, _ => bits (alu w o x.toNat y.toNat)
  | .cmp w o, x, y, _ => bits (comparison w o x.toNat y.toNat)
  | .quot w o g, x, y, _ =>
    match divide w o g x.toNat y.toNat with
    | .ok z => bits z
    | .error _ => 0
  | .select, c, x, y => if c.toNat == 0 then y else x

def z : E := .lit 0

-- Fold the dispatcher's equality only. Source branch tests still consume
-- the explicit truth conversion, even for an IR constant condition.
def applyOp (o : Op) (x y t : E) : E :=
  match o, x, y with
  | .cmp .w32 .eq, .lit a, .lit b => .lit (eval o a b 0)
  | _, _, _ => .app o x y t

theorem apply_eval (v r : Values) (o : Op) (x y t : E) :
    (applyOp o x y t).eval eval v r = eval o (x.eval eval v r) (y.eval eval v r) (t.eval eval v r) := by
  unfold applyOp
  split <;> rfl

def switchPlan (x : E) (d : Plan Op) (cs : List (PlanTarget Op)) : Plan Op :=
  let n : E := .lit (BitVec.ofNat 64 cs.length)
  .switch (.app .select (.app (.cmp .w64 .ltU) x n z) (.app (.un .wrap) x z z) n) d cs

-- Source address arithmetic has already been made explicit at i32 width.
def lang : Language Op := ⟨eval, applyOp, .test, fun a j _ scale off => (a,j,scale,off), switchPlan⟩

structure Sym where
  loc : Nat → Option E
  stack : List E

abbrev Out := Transfer Op Sym

def seed (hs : Bindings Nat) : Sym :=
  ⟨fun k => (hs.find? (·.2 == .reg k)).map (fun p => .input p.1), []⟩

def Sym.read (a : Sym) : H → Option E
  | .reg k => a.loc k
  | .frameSlot 0 => a.stack.head?
  | _ => none

def value (s : WasmMachine) : H → W
  | .reg k => (s.locals[k]?.map bits).getD 0
  | .frameSlot 0 => (s.stack.head?.map bits).getD 0
  | _ => 0

def Sym.put (a : Sym) (k : Nat) (x : E) : Sym :=
  {a with loc := fun j => if j == k then some x else a.loc j}

def Sym.withStack (a : Sym) (xs : List E) : Sym := {a with stack := xs}

-- The concrete stack can have an unknown suffix at a cut. Lifting never
-- pops into that suffix, even on an invalid witness.
structure Agrees (v r : Values) (a : Sym) (s : WasmMachine) : Prop where
  loc : ∀ {k x}, a.loc k = some x → value s (.reg k) = x.eval eval v r
  stack : ∃ tail, s.stack.map bits = a.stack.map (Term.eval eval v r) ++ tail

/-- Lexical nesting, recomputed from the body. The proof checks each jump
against these contexts, including the depth of a restart. -/
def nesting (code : List WasmInsn) : Array (List Nat) := Id.run do
  let mut rows := #[]
  let mut ls := []
  for i in code do
    let pc := rows.size
    rows := rows.push ls
    match i with
    | .loop | .block | .ifThen => ls := pc :: ls
    | .end => ls := ls.tail
    | _ => pure ()
  return rows

structure Context where
  code : List WasmInsn
  rows : Array (List Nat)

def context (f : Func) : Context := ⟨f.code,nesting f.code⟩

def Context.levels (c : Context) (pc : Nat) := c.rows[pc]?.getD []

def Context.label (c : Context) (pc : Nat) : Label :=
  let xs := c.code.drop (pc+1)
  ⟨if (c.code.drop pc).head? == some .loop then some xs else none,
    ((delimit xs).map Prod.snd).getD []⟩

def At (c : Context) (s : WasmMachine) (pc : Nat) : Prop :=
  s.todo = c.code.drop pc ∧ s.labels = (c.levels pc).map c.label

def sx (op : MemOp) := op == .load8S || op == .load16S

def splitTest (x : E) (yes no : Nat) (a : Sym) : Out :=
  match x with
  | .lit k => .next (if k != 0 then yes else no) a
  -- A failed check enters the if body. Match the source's nonzero test.
  | .app (.un (.eqz .w32)) arg _ _ => .test arg no yes a
  | _ => .test x yes no a

-- The integral rounding intrinsics lack an IEEE model. Keep these as
-- opcode- and operand-specific requests. All other scalar FP is pure.
def fpUnary : Unary → Bool
  | .fp _ .ceil | .fp _ .floor | .fp _ .trunc => true
  | _ => false

def unaryTag (o : Unary) := s!"\x00u{o.opcode.toNat}"

def ordinary (m : WasmModule) (a : Sym) (j : Nat) (i : WasmInsn) (k : Nat) : Option Out :=
  match i, a.stack with
  | .get n, xs => (a.loc n).map fun x => .next j (a.withStack (x :: xs))
  | .set n, x :: xs => some (.next j ((a.put n x).withStack xs))
  | .iconst w n, xs => some (.next j (a.withStack (.lit (bits (word w n)) :: xs)))
  | .unary o, x :: xs =>
    if fpUnary o then some (.effect (.call (unaryTag o)) [x] j (a.withStack (.reply k :: xs)))
    else some (.next j (a.withStack (.app (.un o) x z z :: xs)))
  | .bin w o, y :: x :: xs => some (.next j (a.withStack (.app (.bin w o) x y z :: xs)))
  | .cmp w o, y :: x :: xs => some (.next j (a.withStack (applyOp (.cmp w o) x y z :: xs)))
  | .quot w o g, y :: x :: xs => some (.next j (a.withStack (.app (.quot w o g) x y z :: xs)))
  | .select, cond :: y :: x :: xs => some (.next j (a.withStack (.app .select cond x y :: xs)))
  | .drop, _ :: xs => some (.next j (a.withStack xs))
  | .mem op off _, x :: xs =>
    if op.write then
      match xs with
      | addr :: rest => some (.effect (.store op.bytes 0 off) [addr,z,x] j (a.withStack rest))
      | [] => none
    else some (.effect (.load op.bytes (sx op) 0 off) [x,z] j (a.withStack (.reply k :: xs)))
  | .call idx, xs => do
    let f ← m.funcs[idx]?
    let n := f.sig.args.length
    guard (n ≤ xs.length)
    let ret := if f.sig.result.isSome then [Term.reply (O := Op) k] else []
    return .effect (.call (toString idx)) (xs.take n).reverse j (a.withStack (ret ++ xs.drop n))
  | .tee n, x :: xs => some (.next j ((a.put n x).withStack (x :: xs)))
  | .fconst n, xs => some (.next j (a.withStack (.lit (bits ⟨.f32,n.toNat⟩) :: xs)))
  | .dconst n, xs => some (.next j (a.withStack (.lit (bits ⟨.f64,n.toNat⟩) :: xs)))
  | .float w o, y :: x :: xs =>
    some (.next j (a.withStack (.app (.fp w o) x y z :: xs)))
  | _, _ => none

def jumpPC (c : Context) (ls : List Nat) (d : Nat) : Option Nat := do
  let p ← ls[d]?
  match (c.code.drop p).head? with
  | some .loop =>
    guard (c.levels (p+1) = ls.drop d)
    return p + 1
  | some .block | some .ifThen =>
    let (_, after) ← delimit (c.code.drop (p+1))
    let j := c.code.length - after.length
    guard (c.code.drop j = after ∧ c.levels j = ls.drop (d+1))
    return j
  | _ => none

private def splitBase : E → Nat × E
  | .app (.bin .w32 .add) slotRel (.lit b) _ => (b.toNat, slotRel)
  | x => (0, x)

private theorem splitBase_spec (e : E) :
    (e = (splitBase e).2 ∧ (splitBase e).1 = 0) ∨
    ∃ b t0, e = .app (.bin .w32 .add) (splitBase e).2 (.lit b) t0 ∧ (splitBase e).1 = b.toNat := by
  unfold splitBase; split
  · right; exact ⟨_, _, rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩

private def liftTailTable (m : WasmModule) (base : Nat) (rel : E) (args : List E) : Option Out :=
  match rel with
  | .app .select (.app (.cmp .w64 .ltU) x (.lit nLit) _) (.app (.un .wrap) x' _ _) (.lit nLit') => do
    let k := nLit.toNat
    guard (x == x' && nLit == nLit' && 0 < k && k ≤ 4096 && base + k < m.table.length && base + k < 2^32)
    let defFidx ← m.table[base + k]?
    let targets ← (List.range k).mapM fun j => m.table[base + j]?
    return .tailCallTable rel (toString defFidx) (targets.map toString) args
  | _ => failure

def lift (m : WasmModule) (c : Context) (a : Sym) (pc : Nat) (i : WasmInsn)
    (req : Nat × Nat) : Option Out := do
  let ls := c.levels pc
  match i with
  | .loop | .block =>
    guard ((c.code.drop pc).head? = some i ∧ c.levels (pc+1) = pc :: ls)
    return .next (pc+1) a
  | .ifThen =>
    let x :: xs := a.stack | failure
    let (alt,_) ← delimit (c.code.drop (pc+1))
    let j := c.code.length - alt.length
    guard ((c.code.drop pc).head? = some i ∧ c.levels (pc+1) = pc :: ls ∧
      c.code.drop j = alt ∧ c.levels j = pc :: ls)
    return splitTest x (pc+1) j (a.withStack xs)
  | .br d =>
    return .next (← jumpPC c ls d) a
  | .brTable ds d =>
    let x :: xs := a.stack | failure
    guard (ds.length ≤ 4096)
    let defPc ← jumpPC c ls d
    let casePcs ← ds.mapM (jumpPC c ls)
    match x with
    | .lit k => return .next (casePcs[k.toNat]?.getD defPc) (a.withStack xs)
    | _ => return .switch x (some defPc) casePcs (a.withStack xs)
  | .end =>
    if ls.isEmpty then return .ret
    guard (c.levels (pc+1) = ls.tail)
    return .next (pc+1) a
  | .unreachable => return .trap
  | .ret => return .ret
  | .returnCallIndirect typeIdx =>
    let idxTerm :: rest := a.stack | failure
    let proto ← m.funcs[typeIdx]?
    let n := proto.sig.args.length
    guard (n ≤ rest.length)
    let args := (rest.take n).reverse
    let (base, rel) := splitBase idxTerm
    liftTailTable m base rel args
  | _ =>
    guard (c.levels (pc+1) = ls)
    ordinary m a (pc+1) i req.1

def silent : WasmInsn → Prop
  | .mem .. | .call .. | .returnCallIndirect .. | .unreachable | .ret => False
  | .unary o => fpUnary o = false
  | _ => True

def observe (m : WasmModule) (s : WasmMachine) (i : WasmInsn) (e : Event) (args : List W) : Prop :=
  match i, e with
  | .mem op off _, .load n sign scale disp =>
    op.write = false ∧ n = op.bytes ∧ sign = sx op ∧ scale = 0 ∧ disp = off ∧
    ∃ a rest, s.stack = a :: rest ∧ args = [bits a,0]
  | .mem op off _, .store n scale disp =>
    op.write = true ∧ n = op.bytes ∧ scale = 0 ∧ disp = off ∧
    ∃ x a rest, s.stack = x :: a :: rest ∧ args = [bits a,0,bits x]
  | .unary o, .call name =>
    fpUnary o = true ∧ name = unaryTag o ∧ ∃ x rest, s.stack = x :: rest ∧ args = [bits x]
  | .call idx, .call name =>
    ∃ f, m.funcs[idx]? = some f ∧ name = toString idx ∧
      args = ((s.stack.take f.sig.args.length).reverse.map bits)
  | .returnCallIndirect typeIdx, .tailCall name =>
    ∃ idx rest fidx fn proto,
      s.stack = idx :: rest ∧
      m.table[idx.bits]? = some fidx ∧
      m.funcs[fidx]? = some fn ∧
      m.funcs[typeIdx]? = some proto ∧
      fn.sig = proto.sig ∧
      name = toString fidx ∧
      args = ((rest.take proto.sig.args.length).reverse.map bits)
  | _, _ => False

def response (_ : WasmMachine) (_ : WasmInsn) (t : WasmMachine) : W :=
  value t (.frameSlot 0)

/-- Non-call instructions use WasmMachine.execute after fetching the head.
For calls we quantify over *all* ABI returns to the saved activation.
Scalar words have at most 64 bits and local writes are in range. -/
def transitions (m : WasmModule) (s : WasmMachine) (i : WasmInsn) (t : WasmMachine) : Prop :=
  s.todo.head? = some i ∧ (∀ x ∈ s.stack, x.bits < 2^64) ∧
  (∀ n, i = .set n ∨ i = .tee n → n < s.locals.length) ∧
  match i with
  | .call idx =>
    ∃ f, m.funcs[idx]? = some f ∧ t.todo = s.todo.tail ∧ t.labels = s.labels ∧
      t.locals = s.locals ∧ ∃ result : List Value, result.length = f.sig.result.toList.length ∧
        t.stack = result ++ s.stack.drop f.sig.args.length
  | _ => execute m {s with todo := s.todo.tail} i = .ok t

def abi (args : List Nat) : Bindings Nat := args.zipIdx.map fun (id,k) => (id,.reg k)

def model (m : WasmModule) (c : Context) : MachineModel Op Nat WasmMachine Sym WasmInsn where
  lang := lang
  abi := fun xs => some (abi xs)
  result := .frameSlot 0
  seed := seed
  read := Sym.read
  lift := lift m c
  atPC := At c
  step := transitions m
  value := value
  holds := Agrees
  silent := silent
  returning := fun i => i = .ret ∨ i = .end
  trapping := fun i => i = .unreachable
  decTrapping := fun _ => inferInstance
  observe := observe m
  response := response

variable {m : WasmModule} {c : Context} {v r : Values} {a : Sym} {s t : WasmMachine} {pc : Nat}

/-- Recover the transition premise from an actual successful unmetered
step. Metered procedures have a different exit on guard failure. -/
theorem transitions_of_step {i} (live : s.done = false) (fuel : s.f.fuel? = none)
    (head : s.todo.head? = some i) (ordinary : ∀ k, i ≠ .call k)
    (words : ∀ x ∈ s.stack, x.bits < 2^64) (range : ∀ n, i = .set n ∨ i = .tee n → n < s.locals.length)
    (run : step m s = .ok t) : transitions m s i t := by
  have raw : rawStep m s = .ok t := by
    unfold step resolveGuard at run
    split at run
    · simp [returningGuard,fuel] at run
    · grind
  simp [rawStep,live,head,fetch,bind,Except.bind] at raw
  refine ⟨head,words,range,?_⟩
  split
  · exact False.elim (ordinary _ rfl)
  · simpa only [live] using raw

/-- The callee may have changed all memory and every one of its own
locals. Returning via the saved activation still gives exactly the
stack and caller locals required by the call rule. -/
theorem transitions_of_call {idx f} (head : s.todo.head? = some (.call idx))
    (words : ∀ x ∈ s.stack, x.bits < 2^64) (found : m.funcs[idx]? = some f)
    (out : WasmMachine)
    (saved : out.calls = (callState {s with todo := s.todo.tail} f).calls)
    (sig : out.f.sig.result = f.sig.result) (arity : f.sig.result.toList.length ≤ out.stack.length)
    (ret : finish out = .ok t) : transitions m s (.call idx) t := by
  simp [finish,saved,callState,sig,pure,Except.pure] at ret
  subst t
  refine ⟨head,words,by simp,f,found,rfl,rfl,rfl,_,?_,rfl⟩
  simp [List.length_take,arity]

theorem seed_ok {hs} (h : Placed (model m c) v hs s) : Agrees v r (seed hs) s := by
  refine ⟨?_,s.stack.map bits,rfl⟩
  intro k x hx
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hx
  have eq := h p (List.mem_of_find?_eq_some hp)
  have loc : p.2 = .reg k := by simpa using List.find?_some hp
  rw [loc] at eq
  exact eq

theorem Agrees.read (h : Agrees v r a s) {loc : H} {x} (ok : a.read loc = some x) :
    value s loc = x.eval eval v r := by
  cases loc with
  | reg k => exact h.loc ok
  | imm => contradiction
  | frameSlot j =>
    cases j with
    | succ => contradiction
    | zero =>
      obtain ⟨ys,eq⟩ := h.stack
      cases hs : a.stack <;> simp [Sym.read,hs] at ok
      cases ht : s.stack <;> simp [ht,hs,ok] at eq
      simp [value,ht,eq.1]


theorem At.advance (h : At c s pc) (ls : c.levels (pc+1) = c.levels pc)
    (todo : t.todo = s.todo.tail) (labels : t.labels = s.labels) : At c t (pc+1) := by
  exact ⟨by rw [todo,h.1,List.tail_drop], by rw [labels,h.2,ls]⟩

theorem Agrees.keep (h : Agrees v r a s) {xs}
    (hl : t.locals = s.locals) (ht : ∃ tail, t.stack.map bits = xs.map (Term.eval eval v r) ++ tail) :
    Agrees v r (a.withStack xs) t := by
  refine ⟨?_,ht⟩
  intro k x hx
  simpa only [value,hl] using h.loc hx

theorem Agrees.assign (h : Agrees v r a s) {n x xs y}
    (hn : n < s.locals.length) (eq : bits y = x.eval eval v r)
    (hl : t.locals = s.locals.set n y)
    (ht : ∃ tail, t.stack.map bits = xs.map (Term.eval eval v r) ++ tail) :
    Agrees v r ((a.put n x).withStack xs) t := by
  refine ⟨?_,ht⟩
  intro j z hj
  by_cases same : j = n
  · subst j
    simp [Sym.withStack,Sym.put] at hj
    subst z
    simp [value,hl,hn,eq]
  · simp [Sym.withStack,Sym.put,same] at hj
    simpa [value,hl,List.getElem?_set,Ne.symm same] using h.loc hj

theorem pop {xs : List Value} {y ys} (h : xs.map bits = y :: ys) :
    ∃ x rest, xs = x :: rest ∧ bits x = y ∧ rest.map bits = ys := by
  cases xs <;> simp_all
  exact ⟨_,_,⟨rfl,rfl⟩,h⟩

theorem nat_eq {x : Value} {e : W} (h : bits x = e) (bound : x.bits < 2^64) :
    e.toNat = x.bits := by
  rw [← h,bits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]

private theorem bind_ok {α β : Type} {u : Exec α} {k : α → Exec β} {z : β} :
    u >>= k = .ok z ↔ ∃ x, u = .ok x ∧ k x = .ok z := by
  cases u <;> simp [bind, Except.bind]

private theorem pure_ok {α : Type} {a b : α} : (pure a : Exec α) = .ok b ↔ a = b :=
  by simp [pure,Except.pure]

theorem access_ok {op off cap addr data}
    (run : access s op off cap addr data = .ok t) :
    t.todo = s.todo ∧ t.labels = s.labels ∧ t.locals = s.locals ∧
    (if op.write then t.stack = s.stack else ∃ y, t.stack = y :: s.stack) := by
  unfold access at run
  split at run <;>
    repeat' first | split at run | obtain ⟨_,_,run⟩ := run | contradiction | subst t
  all_goals simp_all

theorem ordinary_ok {i k tr} (h : Agrees v r a s) (addr : At c s pc)
    (ls : c.levels (pc+1) = c.levels pc)
    (ok : ordinary m a (pc+1) i k = some tr) (step : transitions m s i t) :
    Accurate (model m c) v r s i t k tr := by
  obtain ⟨head,bounds,range,run⟩ := step
  obtain ⟨tail,stack⟩ := h.stack
  unfold ordinary at ok
  split at ok
  · rename_i n
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp ok
    cases get : s.locals[n]? <;> simp [execute,fetch,get,bind,Except.bind,pure,Except.pure] at run
    subst t
    refine ⟨trivial,addr.advance ls rfl rfl,h.keep rfl ⟨tail,?_⟩⟩
    simp [stack,← h.loc hx,value,get]
  · rename_i n x xs he
    obtain ⟨y,ys,st,eq,rest⟩ := pop (by simpa [he] using stack :
      s.stack.map bits = x.eval eval v r :: (xs.map (Term.eval eval v r) ++ tail))
    simp [execute,st,fetch,bind,Except.bind,pure,Except.pure] at run
    subst t
    cases ok
    exact ⟨trivial,addr.advance ls rfl rfl,h.assign (range n (.inl rfl)) eq rfl ⟨tail,rest⟩⟩
  · rename_i w n
    simp [execute,pure,Except.pure] at run
    subst t
    cases ok
    exact ⟨trivial,addr.advance ls rfl rfl,h.keep rfl ⟨tail,by simp [stack,Term.eval]⟩⟩
  · rename_i o x xs he
    obtain ⟨y,ys,st,eq,rest⟩ := pop (by simpa [he] using stack :
      s.stack.map bits = x.eval eval v r :: (xs.map (Term.eval eval v r) ++ tail))
    simp [execute,st,fetch,bind,Except.bind,pure,Except.pure] at run
    subst t
    cases fp : fpUnary o <;> simp only [fp,Bool.false_eq_true,↓reduceIte] at ok <;> cases ok
    · exact ⟨fp,addr.advance ls rfl rfl,h.keep rfl ⟨tail,by
        simp [Term.eval,eval,nat_eq eq (bounds y (by simp [st])),rest]⟩⟩
    · refine ⟨⟨fp,rfl,y,ys,st,by simp [model,lang,eq]⟩,addr.advance ls rfl rfl,fun reply =>
        h.keep rfl ⟨tail,?_⟩⟩
      simp [model,response,value] at reply
      simp [Term.eval,rest,reply]
  case h_5 | h_6 | h_7 =>
    rename_i y x xs he
    simp only [he,List.map_cons,List.cons_append] at stack
    obtain ⟨b,_,st₁,hb,rest⟩ := pop stack
    obtain ⟨d,ys,st₂,hd,rest⟩ := pop rest
    rw [st₂] at st₁
    have nt := nat_eq hb (bounds b (by simp [st₁]))
    have nd := nat_eq hd (bounds d (by simp [st₁]))
    simp [execute,st₁,fetch,bind,Except.bind,pure,Except.pure] at run
    cases ok
    try
      split at run
      · contradiction
      rename_i div
      replace run := Except.ok.inj run
    subst t
    refine ⟨trivial,addr.advance ls rfl rfl,h.keep rfl ⟨tail,?_⟩⟩
    simp only [List.map_cons,List.cons_append,rest,
      List.cons.injEq,and_true]
    first
      | rw [apply_eval,eval,nt,nd]
      | rw [Term.eval,eval,nt,nd] <;> rw [div]
  · rename_i cond y x xs he
    simp only [he,List.map_cons,List.cons_append] at stack
    obtain ⟨b,_,st₁,hb,rest⟩ := pop stack
    obtain ⟨d,_,st₂,hd,rest⟩ := pop rest
    obtain ⟨u,ys,st₃,hu,rest⟩ := pop rest
    rw [st₂,st₃] at st₁
    have nt := nat_eq hb (bounds b (by simp [st₁]))
    cases ok
    by_cases test : b.bits = 0 <;>
      simp [execute,st₁,fetch,bind,Except.bind,pure,Except.pure,test] at run <;> subst t <;>
      exact ⟨trivial,addr.advance ls rfl rfl,h.keep rfl ⟨tail,by simp [Term.eval,eval,nt,test,hd,hu,rest]⟩⟩
  · rename_i x xs he
    simp only [he,List.map_cons,List.cons_append] at stack
    obtain ⟨y,ys,st,_,rest⟩ := pop stack
    simp [execute,st,pure,Except.pure] at run
    subst t
    cases ok
    exact ⟨trivial,addr.advance ls rfl rfl,h.keep rfl ⟨tail,rest⟩⟩
  · rename_i op off cap x xs he
    simp only [he,List.map_cons,List.cons_append] at stack
    obtain ⟨y,ys,st,eq,rest⟩ := pop stack
    cases wr : op.write
    · simp [execute,st,wr,fetch,bind,Except.bind] at run
      obtain ⟨ht,hl,loc,result⟩ := access_ok run
      simp only [wr,Bool.false_eq_true,↓reduceIte] at ok result
      obtain ⟨u,hu⟩ := result
      cases ok
      refine ⟨⟨wr,rfl,rfl,rfl,rfl,y,ys,st,?_⟩,addr.advance ls ht hl,fun reply =>
        h.keep loc ⟨tail,?_⟩⟩
      · simp [model,lang,z,Term.eval,eq]
      · change value t (.frameSlot 0) = r k at reply
        simp [value,hu] at reply
        simp [hu,reply,rest,Term.eval]
    · cases xs with
      | nil => simp [wr] at ok
      | cons j js =>
        obtain ⟨u,us,st₂,eq₂,rest⟩ := pop rest
        rw [st₂] at st
        simp [execute,st,wr,fetch,bind,Except.bind] at run
        obtain ⟨ht,hl,loc,result⟩ := access_ok run
        simp only [wr,↓reduceIte] at ok result
        cases ok
        refine ⟨⟨wr,rfl,rfl,rfl,y,u,us,st,?_⟩,addr.advance ls ht hl,fun _ =>
          h.keep loc ⟨tail,by simpa using (congrArg (List.map bits) result).trans rest⟩⟩
        simp [model,lang,z,Term.eval,eq,eq₂]
  · rename_i idx
    obtain ⟨f,hf,ht,hl,loc,ret,len,res⟩ := run
    simp [hf,Option.bind_eq_some_iff,guard] at ok
    obtain ⟨enough,rfl⟩ := ok
    have le : f.sig.args.length ≤ (a.stack.map (Term.eval eval v r)).length := by simpa
    refine ⟨⟨f,hf,rfl,?_⟩,addr.advance ls ht hl,fun reply => h.keep loc ⟨tail,?_⟩⟩
    · simp only [model,lang,List.map_reverse,List.map_take,stack,List.take_append_of_le_length le]
    · have rest : (s.stack.drop f.sig.args.length).map bits =
          (a.stack.drop f.sig.args.length).map (Term.eval eval v r) ++ tail := by
        rw [List.map_drop,stack,List.drop_append_of_le_length le,List.map_drop]
      cases hr : f.sig.result with
      | none =>
        simp [hr] at len
        simp [res,len,rest]
      | some ty =>
        obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (by simpa [hr] using len)
        change value t (.frameSlot 0) = r k at reply
        simp [value,res] at reply
        simp [res,reply,rest,Term.eval]
  · rename_i n x xs he
    simp only [he,List.map_cons,List.cons_append] at stack
    obtain ⟨y,ys,st,eq,rest⟩ := pop stack
    simp [execute,st,fetch,bind,Except.bind,pure,Except.pure] at run
    subst t
    cases ok
    exact ⟨trivial,addr.advance ls rfl rfl,h.assign (range n (.inr rfl)) eq rfl
      ⟨tail,by simp [eq,rest]⟩⟩
  case h_13 | h_14 =>
    simp [execute,pure,Except.pure] at run
    subst t
    cases ok
    exact ⟨trivial,addr.advance ls rfl rfl,h.keep rfl ⟨tail,by simp [stack,Term.eval]⟩⟩
  · rename_i w o y x xs he
    simp only [he,List.map_cons,List.cons_append] at stack
    obtain ⟨b,_,st,hb,rest⟩ := pop stack
    obtain ⟨d,ys,st₂,hd,rest⟩ := pop rest
    rw [st₂] at st
    cases ok
    simp [execute,st,fetch,bind,Except.bind,pure,Except.pure] at run
    subst t
    refine ⟨trivial,addr.advance ls rfl rfl,h.keep rfl ⟨tail,?_⟩⟩
    simp [Term.eval,eval,rest,nat_eq hb (bounds b (by simp [st])),nat_eq hd (bounds d (by simp [st]))]
  · contradiction

theorem Agrees.same (h : Agrees v r a s) (hl : t.locals = s.locals) (st : t.stack = s.stack) :
    Agrees v r a t := by
  exact h.keep hl (st.symm ▸ h.stack : ∃ tail, t.stack.map bits = a.stack.map (Term.eval eval v r) ++ tail)

theorem split_ok {x j b k} (h : Agrees v r a t)
    (addr : At c t (if x.eval eval v r != 0 then j else b)) :
    Accurate (model m c) v r s .ifThen t k (splitTest x j b a) := by
  unfold splitTest
  split
  · exact ⟨trivial,addr,h⟩
  · rename_i arg _ _
    refine ⟨trivial,?_,h⟩
    have zero : (arg.eval eval v r).toNat = 0 ↔ arg.eval eval v r = 0#64 :=
      ⟨fun eq => BitVec.eq_of_toNat_eq eq,fun eq => by rw [eq]; rfl⟩
    by_cases test : arg.eval eval v r = 0#64 <;>
      simpa (config := {ground := true}) [Term.eval,model,lang,eval,unary,truth,bits,zero,test] using addr
  · exact ⟨trivial,addr,h⟩

theorem switch_ok : lang.SwitchCorrect := by
  intro v r x d cs hlen
  have hlt64 : cs.length < 2^64 := by omega
  simp only [lang, switchPlan, Plan.follow_switch, Term.eval, eval, comparison, unary, word, bits,
    truth, Word.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  by_cases hk : (x.eval eval v r).toNat < cs.length
  · have hmod : (((x.eval eval v r).toNat : Int) % (2^32 : Int)).toNat = (x.eval eval v r).toNat := by omega
    have h64 : (x.eval eval v r).toNat % 2^64 = (x.eval eval v r).toNat := Nat.mod_eq_of_lt (by omega)
    simp only [hk, decide_true, ↓reduceIte, BitVec.toNat_ofNat,
      show (1 : Nat) % 2^64 = 1 by decide, show (1 == 0) = false by decide, Bool.false_eq_true]
    rw [hmod, h64]
  · have hge : cs.length ≤ (x.eval eval v r).toNat := by omega
    simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
      show (0 : Nat) % 2^64 = 0 by decide, beq_self_eq_true, Nat.mod_eq_of_lt hlt64,
      List.getElem?_eq_none (Nat.le_refl cs.length), List.getElem?_eq_none hge]

private theorem jumpPC_ok {s' : WasmMachine} {d j} (hl : s'.labels = (c.levels pc).map c.label)
    (ok : jumpPC c (c.levels pc) d = some j) (run : branch s' d = .ok t) :
    At c t j ∧ t.locals = s'.locals ∧ t.stack = s'.stack := by
  unfold jumpPC at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨p, found, ok⟩ := ok
  cases hhd : (c.code.drop p).head? with
  | none => simp [hhd] at ok
  | some insn =>
    rw [hhd] at ok
    cases insn <;> simp only at ok <;> try contradiction
    · cases delim : delimit (c.code.drop (p+1)) with
      | none => simp [delim] at ok
      | some pair =>
        obtain ⟨alt,after⟩ := pair
        simp [delim,guard,Option.bind_eq_some_iff] at ok
        obtain ⟨⟨hdrop,hlev⟩,rfl⟩ := ok
        simp [branch,hl,List.getElem?_map,found,Context.label,hhd,delim,fetch,bind,Except.bind,
          pure,Except.pure,show (WasmInsn.block == .loop) = false from rfl] at run
        subst t
        exact ⟨⟨hdrop.symm,by simp [hlev]⟩,rfl,rfl⟩
    · simp [guard,Option.bind_eq_some_iff] at ok
      obtain ⟨hlev,rfl⟩ := ok
      simp [branch,hl,List.getElem?_map,found,Context.label,hhd,
        show (WasmInsn.loop == .loop) = true from rfl,fetch,bind,Except.bind,pure,Except.pure] at run
      subst t
      exact ⟨⟨rfl,by simp [hlev]⟩,rfl,rfl⟩
    · cases delim : delimit (c.code.drop (p+1)) with
      | none => simp [delim] at ok
      | some pair =>
        obtain ⟨alt,after⟩ := pair
        simp [delim,guard,Option.bind_eq_some_iff] at ok
        obtain ⟨⟨hdrop,hlev⟩,rfl⟩ := ok
        simp [branch,hl,List.getElem?_map,found,Context.label,hhd,delim,fetch,bind,Except.bind,
          pure,Except.pure,show (WasmInsn.ifThen == .loop) = false from rfl] at run
        subst t
        exact ⟨⟨hdrop.symm,by simp [hlev]⟩,rfl,rfl⟩

private theorem mapM_getElem? {α β} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ k : Nat, (xs[k]?.bind f) = ys[k]? := by
  induction xs generalizing ys with
  | nil => simp at h; subst h; exact ⟨rfl, fun _ => rfl⟩
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨y,hy,ys',hys',rfl⟩ := h
    obtain ⟨hlen,hget⟩ := ih hys'
    refine ⟨by simp [hlen], fun k => ?_⟩
    cases k with
    | zero => simp [hy]
    | succ k => exact hget k

theorem lift_ok {i req tr} (h : Agrees v r a s) (addr : At c s pc)
    (ok : lift m c a pc i req = some tr) (step : transitions m s i t) :
    Accurate (model m c) v r s i t req.1 tr := by
  have ht : s.todo.tail = c.code.drop (pc+1) := by rw [addr.1,List.tail_drop]
  unfold lift at ok
  dsimp only at ok
  split at ok
  case h_1 | h_2 =>
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨hd,levels⟩,rfl⟩ := ok
    have run := step.2.2.2
    cases delim : delimit (c.code.drop (pc+1)) <;>
      simp (config := {ground := true}) [execute,ht,delim,fetch,bind,Except.bind,pure,Except.pure] at run
    subst t
    exact ⟨trivial,⟨rfl,by simp (config := {ground := true}) [levels,Context.label,hd,delim,addr.2]⟩,h.same rfl rfl⟩
  · split at ok
    · rename_i x xs he
      have run := step.2.2.2
      obtain ⟨tail,stack⟩ := h.stack
      simp only [he,List.map_cons,List.cons_append] at stack
      obtain ⟨y,ys,st,eq,rest⟩ := pop stack
      have num := nat_eq eq (step.2.1 y (by simp [st]))
      cases delim : delimit (c.code.drop (pc+1)) with
      | none => simp [delim] at ok
      | some pair =>
        obtain ⟨alt,after⟩ := pair
        simp [delim,guard,Option.bind_eq_some_iff] at ok
        obtain ⟨⟨hd,yes,no,levels⟩,rfl⟩ := ok
        simp (config := {ground := true}) [execute,ht,delim,st,fetch,bind,Except.bind,pure,Except.pure] at run
        subst t
        refine split_ok ?_ ?_
        · exact h.keep rfl ⟨tail,rest⟩
        have zero : (x.eval eval v r = 0#64) ↔ y.bits = 0 := by
          rw [← num]; exact ⟨fun e => by rw [e]; rfl, fun e => BitVec.eq_of_toNat_eq e⟩
        by_cases test : y.bits = 0 <;>
          simp (config := {ground := true}) [At,zero,test,yes,no,levels,Context.label,hd,delim,addr.2]
    · contradiction
  · rename_i d
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨j,hj,rfl⟩ := ok
    have run := step.2.2.2
    simp only [execute] at run
    obtain ⟨hat,hloc,hst⟩ := jumpPC_ok (s' := {s with todo := s.todo.tail}) addr.2 hj run
    exact ⟨trivial,hat,h.same hloc hst⟩
  · rename_i ds d
    split at ok
    · rename_i x xs he
      simp [guard,Option.bind_eq_some_iff] at ok
      obtain ⟨_,defPc,hdef,casePcs,hcases,htr⟩ := ok
      have run := step.2.2.2
      obtain ⟨tail,stack⟩ := h.stack
      simp only [he,List.map_cons,List.cons_append] at stack
      obtain ⟨y,ys,st,eq,rest⟩ := pop stack
      have num : (x.eval eval v r).toNat = y.bits := nat_eq eq (step.2.1 y (by simp [st]))
      simp [execute,st,fetch,bind,Except.bind] at run
      have ⟨hlen,hmap⟩ := mapM_getElem? hcases
      have hjump : ∀ pc', (casePcs[y.bits]?.getD defPc) = pc' →
          At c t pc' ∧ t.locals = s.locals ∧ t.stack = ys := by
        intro pc' hpc'
        cases hd : ds[y.bits]? with
        | none =>
          have hcn : casePcs[y.bits]? = none := by rw [← hmap y.bits, hd]; rfl
          simp [hcn] at hpc'; subst hpc'
          rw [hd] at run
          exact jumpPC_ok (s' := {s with todo := s.todo.tail, stack := ys}) addr.2 hdef run
        | some depth =>
          have hcs := hmap y.bits
          simp only [hd,Option.bind_some] at hcs
          cases hcp : casePcs[y.bits]? with
          | none =>
            have h1 := (List.getElem?_eq_some_iff.mp hd).1
            have h2 := List.getElem?_eq_none_iff.mp hcp
            omega
          | some targetPc =>
            rw [hcp] at hcs hpc'; simp at hpc'; subst hpc'
            rw [hd] at run
            exact jumpPC_ok (s' := {s with todo := s.todo.tail, stack := ys}) addr.2 hcs run
      cases x with
      | lit k =>
        simp only [Option.some.injEq] at htr; subst htr
        have hk : k.toNat = y.bits := num
        obtain ⟨hat,hloc,hst⟩ := hjump (casePcs[k.toNat]?.getD defPc) (by rw [hk])
        exact ⟨trivial,hat,h.keep hloc ⟨tail,by simpa [hst] using rest⟩⟩
      | _ =>
        simp only [Option.some.injEq] at htr; subst htr
        obtain ⟨hat,hloc,hst⟩ := hjump _ rfl
        refine ⟨trivial,h.keep hloc ⟨tail,by simpa [hst] using rest⟩,?_⟩
        simp only [model,lang,num]
        cases hcp : casePcs[y.bits]? with
        | none => exact ⟨defPc,rfl,by simpa [hcp] using hat⟩
        | some targetPc => simpa [hcp] using hat
    · contradiction
  · split at ok
    · cases ok; exact Or.inr rfl
    · rename_i notEmpty
      simp [guard,Option.bind_eq_some_iff] at ok
      obtain ⟨levels,rfl⟩ := ok
      have run := step.2.2.2
      simp [execute,addr.2,notEmpty,pure,Except.pure] at run
      subst t
      exact ⟨trivial,⟨ht,by simp [levels]⟩,h.same rfl rfl⟩
  · cases ok; rfl
  · cases ok; exact Or.inl rfl
  · rename_i typeIdx
    split at ok
    · rename_i idxTerm rest he
      simp [guard, Option.bind_eq_some_iff] at ok
      obtain ⟨proto, hproto, hlen, hrestOk⟩ := ok
      have run := step.2.2.2
      obtain ⟨tail, stack⟩ := h.stack
      simp only [he, List.map_cons, List.cons_append] at stack
      obtain ⟨y, ys, st, eqY, restStack⟩ := pop stack
      have yNum : (idxTerm.eval eval v r).toNat = y.bits := nat_eq eqY (step.2.1 y (by simp [st]))
      simp only [execute, st, List.head?_cons, List.tail_cons, fetch, bind, Except.bind] at run
      cases hslot : m.table[y.bits]? with
      | none => simp [hslot, throw] at run
      | some fidx =>
        simp only [hslot] at run
        cases hfn : m.funcs[fidx]? with
        | none => simp [hfn] at run
        | some fn =>
          simp only [hfn, hproto] at run
          cases hsigB : (fn.sig == proto.sig) with
          | false => simp [hsigB, throw, throwThe, MonadExceptOf.throw] at run
          | true =>
            have hsig : fn.sig = proto.sig := by
              rcases fn with ⟨⟨a1, r1⟩, _, _⟩
              rcases proto with ⟨⟨a2, r2⟩, _, _⟩
              change (a1 == a2 && r1 == r2) = true at hsigB
              simpa using hsigB
            have hbase : ∀ (base : Nat) (rel : E),
                (idxTerm = rel ∧ base = 0 ∨
                  ∃ b : W, ∃ t0 : E, idxTerm = .app (.bin .w32 .add) rel (.lit b) t0 ∧ base = b.toNat) →
                liftTailTable m base rel (rest.take proto.sig.args.length).reverse = some tr →
                Accurate (model m c) v r s (.returnCallIndirect typeIdx) t req.1 tr := by
              intro base rel hrel hmatch
              unfold liftTailTable at hmatch
              split at hmatch <;> try contradiction
              rename_i x nLit t1 x' t2 t3 nLit'
              simp [guard, Option.bind_eq_some_iff] at hmatch
              obtain ⟨⟨rfl, rfl, hpos, hkLe, htb, h32⟩, defFidx, hdef, targets, htargets, rfl⟩ := hmatch
              have hrelEval : (Term.eval eval v r
                  (.app .select (.app (.cmp .w64 .ltU) x (.lit nLit) t1) (.app (.un .wrap) x t2 t3) (.lit nLit))).toNat =
                  min (x.eval eval v r).toNat nLit.toNat := by
                simp only [Term.eval, eval, comparison, unary, word, bits, truth, Word.bits]
                by_cases hlt : (x.eval eval v r).toNat < nLit.toNat
                · have hmod : (((x.eval eval v r).toNat : Int) % (2^32 : Int)).toNat = (x.eval eval v r).toNat := by omega
                  have h64 : (x.eval eval v r).toNat % 2^64 = (x.eval eval v r).toNat := Nat.mod_eq_of_lt (by omega)
                  simp only [hlt, decide_true, ↓reduceIte, BitVec.toNat_ofNat,
                    show (1 : Nat) % 2^64 = 1 by decide, show (1 == 0) = false by decide, Bool.false_eq_true]
                  rw [hmod, h64]; omega
                · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
                    show (0 : Nat) % 2^64 = 0 by decide, beq_self_eq_true]
                  omega
              have ⟨htLen, htGet⟩ := mapM_getElem? htargets
              have hyBits : y.bits = base + min (x.eval eval v r).toNat nLit.toNat := by
                rcases hrel with ⟨rfl, rfl⟩ | ⟨b, t0, rfl, rfl⟩
                · rw [← yNum, hrelEval, Nat.zero_add]
                · rw [← yNum]
                  change (BitVec.ofNat 64 ((((Term.eval eval v r
                    (.app .select (.app (.cmp .w64 .ltU) x (.lit nLit) t1) (.app (.un .wrap) x t2 t3) (.lit nLit))).toNat +
                    b.toNat : Nat) : Int) % (2^32 : Int)).toNat).toNat = _
                  rw [BitVec.toNat_ofNat, hrelEval]
                  have hmod : (((min (x.eval eval v r).toNat nLit.toNat + b.toNat : Nat) : Int) % (2^32 : Int)).toNat =
                      b.toNat + min (x.eval eval v r).toNat nLit.toNat := by omega
                  rw [hmod, Nat.mod_eq_of_lt (by omega)]
              have hname : (targets.map toString)[min (x.eval eval v r).toNat nLit.toNat]?.getD (toString defFidx) = toString fidx := by
                by_cases hlt : (x.eval eval v r).toNat < nLit.toNat
                · have hmin : min (x.eval eval v r).toNat nLit.toNat = (x.eval eval v r).toNat := by omega
                  rw [hmin] at hyBits ⊢
                  have htg := htGet (x.eval eval v r).toNat
                  rw [List.getElem?_range hlt, Option.bind_some, ← hyBits, hslot] at htg
                  simp [List.getElem?_map, ← htg]
                · have hmin : min (x.eval eval v r).toNat nLit.toNat = nLit.toNat := by omega
                  rw [hmin] at hyBits ⊢
                  rw [hyBits, hdef] at hslot
                  cases hslot
                  have hnone : (targets.map toString)[nLit.toNat]? = none :=
                    List.getElem?_eq_none (by simp [htLen])
                  simp [hnone]
              have hleArg : proto.sig.args.length ≤ (rest.map (Term.eval eval v r)).length := by simpa using hlen
              refine ⟨y, ys, fidx, fn, proto, st, hslot, hfn, hproto, hsig, ?_, ?_⟩
              · change ((targets.map toString)[(Term.eval eval v r
                  (.app .select (.app (.cmp .w64 .ltU) x (.lit nLit) t1) (.app (.un .wrap) x t2 t3) (.lit nLit))).toNat]?.getD (toString defFidx)) = toString fidx
                rw [hrelEval]
                exact hname
              · simp only [model, lang, List.map_reverse, List.map_take, restStack,
                  List.take_append_of_le_length hleArg]
            exact hbase (splitBase idxTerm).1 (splitBase idxTerm).2 (splitBase_spec idxTerm) hrestOk
    · contradiction
  · simp [guard,Option.bind_eq_some_iff] at ok
    exact ordinary_ok h addr ok.1 ok.2 step

theorem sound (m : WasmModule) (c : Context) : Sound (model m c) where
  branch := by intro v r x y n; simp [model, lang, Plan.follow]
  switch := switch_ok
  seed := seed_ok
  read := fun h hx => Agrees.read h hx
  step := lift_ok

end MallowCert.Wasm.Cfg

namespace MallowCert.Wasm
open Core.CfgTv Cfg

def checkWasmCfgTv (m : WasmModule) (f : Func) (ir : Proc) (h : Cert) : Bool :=
  (context f).levels 0 == [] && h.start == 0 && h.stop == f.code.length && ir.params.length == f.sig.args.length &&
    checkCfgTv (model m (context f)) ir f.code.toArray h

theorem checkWasmCfgTv_sound {m f ir h} (tv : checkWasmCfgTv m f ir h = true)
    (n b v s) (entry : Related (model m (context f)) h b v s) :
    Simulates (model m (context f)) ir f.code.toArray h n b v s :=
  cfgTv_simulation _ (sound m _) (Bool.and_eq_true_iff.mp tv).2 n entry


/-- Function entry needs just the raw ABI values, empty label stack and
the decoded body. The witness supplies no initial local facts. -/
theorem wasm_entry_simulation {m f ir h} (tv : checkWasmCfgTv m f ir h = true)
    (n : Nat) (v : Values) (s : WasmMachine) (body : s.todo = f.code) (labels : s.labels = [])
    (args : ∀ arg ∈ abi ir.params, value s arg.2 = v arg.1) :
    Simulates (model m (context f)) ir f.code.toArray h n 0 v s := by
  apply checkWasmCfgTv_sound tv
  simp only [checkWasmCfgTv,Bool.and_eq_true,beq_iff_eq] at tv
  obtain ⟨⟨⟨⟨empty,start⟩,_⟩,_⟩,ok⟩ := tv
  unfold checkCfgTv at ok
  have entry := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).1
  split at entry
  · contradiction
  rename_i cut hc
  simp [model,start] at entry
  refine ⟨cut,hc,?_,?_⟩
  · change At (context f) s cut.pc
    rw [entry.1]
    exact ⟨body, by rw [labels,empty]; rfl⟩
  · rw [← entry.2]
    exact args

end MallowCert.Wasm
