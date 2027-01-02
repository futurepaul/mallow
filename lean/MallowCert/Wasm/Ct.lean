import MallowCert.Core.ConstTime
import MallowCert.WasmMachine

/-! Constant-time leaf functions. Handles and lengths are public. Even a
    load through a public alias produces private data. This allows arbitrary
    differences in linear memory, including after stores. The checker fails
    closed on calls, frame management and metering. Neither
    br_table nor call_indirect is in the accepted binary grammar. -/
namespace MallowCert.Wasm.Ct
open Core

structure Env where
  secret : List Nat
  deriving DecidableEq

def Env.level (e : Env) (k : Nat) : FlowLevel :=
  if e.secret.contains k then .priv else .pub

def initial (c : Contract) (a : Protection) : Env :=
  ⟨a.secret.filter fun k => !c.grants.any (fun g => g.region.param == some k)⟩

def put (e : Env) (k : Nat) (l : FlowLevel) : Env :=
  ⟨(if l == .priv then [k] else []) ++ e.secret.filter (· != k)⟩

theorem level_put (e : Env) (k : Nat) (l : FlowLevel) (j : Nat) :
    (put e k l).level j = if j = k then l else e.level j := by
  cases l <;> by_cases h : j = k <;> simp [Env.level, put, h]

def publicCap (e : Env) : Option (Region × Nat) → Bool
  | some (.slice b n _,_) => e.level b == .pub && e.level n == .pub
  | some (.ptr b _,_) => e.level b == .pub
  | some (.frame _,_) => false
  | _ => true

deriving instance DecidableEq for Label

structure Node where
  code : List WasmInsn
  labels : List Label
  env : Env
  stack : List FlowLevel
  deriving DecidableEq

inductive Edges where
  | reject | stop | one (n : Node) | two (a b : Node) | many (ns : List Node)

def jumpNode (labels : List Label) (d : Nat) (e : Env) (a : List FlowLevel) : Option Node :=
  match labels[d]? with
  | none => none
  | some label =>
    some <| match label.restart with
      | some body => ⟨body,labels.drop d,e,a⟩
      | none => ⟨label.after,labels.drop (d+1),e,a⟩

def jump (labels : List Label) (d : Nat) (e : Env) (a : List FlowLevel)
    (fall : Option Node := none) : Edges :=
  match jumpNode labels d e a with
  | none => .reject
  | some target =>
    match fall with
    | none => .one target
    | some other => .two target other

def inspect (tail : List WasmInsn) (ls : List Label) (e : Env) :
    WasmInsn → List FlowLevel → Edges
  | .ret, _ | .unreachable, _ => .stop
  | .end, a => if ls.isEmpty then .stop else .one ⟨tail,ls.tail,e,a⟩
  | .block, a => match delimit tail with
    | some (_,afterBody) => .one ⟨tail,⟨none,afterBody⟩ :: ls,e,a⟩
    | none => .reject
  | .loop, a => match delimit tail with
    | some (_,afterBody) => .one ⟨tail,⟨some tail,afterBody⟩ :: ls,e,a⟩
    | none => .reject
  | .ifThen, .pub :: a =>
    match delimit tail with
    | some (alt,afterBody) =>
      let ls' := Label.mk none afterBody :: ls
      .two ⟨alt,ls',e,a⟩ ⟨tail,ls',e,a⟩
    | none => .reject
  | .br d, a => jump ls d e a
  | .otherwise, a => jump ls 0 e a
  | .brIf d, .pub :: a => jump ls d e a (some ⟨tail,ls,e,a⟩)
  | .brTable ds d, .pub :: a =>
    if ds.length ≤ 4096 then
      match (d :: ds).mapM (jumpNode ls · e a) with
      | some ns => .many ns.eraseDups
      | none => .reject
    else .reject
  | .iconst .., xs => .one ⟨tail,ls,e,.pub :: xs⟩
  | .get k, xs => .one ⟨tail,ls,e,e.level k :: xs⟩
  | .set k, x :: xs => .one ⟨tail,ls,put e k x,xs⟩
  | .tee k, x :: xs => .one ⟨tail,ls,put e k x,x :: xs⟩
  | .drop, _ :: xs => .one ⟨tail,ls,e,xs⟩
  | .unary _, x :: xs => .one ⟨tail,ls,e,x :: xs⟩
  | .bin .., x :: y :: xs | .cmp .., x :: y :: xs =>
    .one ⟨tail,ls,e,flowJoin x y :: xs⟩
  | .select, x :: y :: z :: xs => .one ⟨tail,ls,e,flowJoin x (flowJoin y z) :: xs⟩
  | .quot .., .pub :: .pub :: xs => .one ⟨tail,ls,e,.pub :: xs⟩
  | .divConst .., .pub :: xs => .one ⟨tail,ls,e,.pub :: xs⟩
  | .mem op _ cap, x :: xs =>
    if publicCap e cap then
      if op.write then match xs with
        | .pub :: ys => .one ⟨tail,ls,e,ys⟩
        | _ => .reject
      else if x == .pub then .one ⟨tail,ls,e,.priv :: xs⟩ else .reject
    else .reject
  | _, _ => .reject

def Node.edges (n : Node) : Edges :=
  match n.code with
  | [] => .reject
  | i :: tail => inspect tail n.labels n.env i n.stack

def Edges.allowed (g : List Node) : Edges → Bool
  | .reject => false
  | .stop => true
  | .one n => decide (n ∈ g)
  | .two a b => decide (a ∈ g ∧ b ∈ g)
  | .many ns => ns.all fun n => decide (n ∈ g)

/-- Inference is untrusted. Every successor of every visited node must
    be checked, including both arms of a test and every loop back edge. -/
def inferGraph (root : Node) : List Node := Id.run do
  let mut seen := []
  let mut pending := [root]
  for _ in [:8 * root.code.length + 1] do
    let n :: rest := pending | break
    pending := rest
    if n ∈ seen then continue
    seen := n :: seen
    match n.edges with
    | .reject => break
    | .stop => continue
    | .one a => pending := a :: pending
    | .two a b => pending := a :: b :: pending
    | .many ns => pending := ns ++ pending
  return seen

def check (code : List WasmInsn) (e : Env) : Bool :=
  let root : Node := ⟨code,[],e,[]⟩
  let g := inferGraph root
  decide (root ∈ g) && g.all fun n => n.edges.allowed g

def Good (code : List WasmInsn) (ls : List Label) (e : Env) (a : List FlowLevel) : Prop :=
  ∃ g : List Node, Node.mk code ls e a ∈ g ∧ ∀ n ∈ g, n.edges.allowed g = true

def Edges.safe : Edges → Prop
  | .reject => False
  | .stop => True
  | .one n => Good n.code n.labels n.env n.stack
  | .two n b => Good n.code n.labels n.env n.stack ∧ Good b.code b.labels b.env b.stack
  | .many ns => ∀ n ∈ ns, Good n.code n.labels n.env n.stack

theorem Good.safe {code ls e a} (ok : Good code ls e a) : (Node.mk code ls e a).edges.safe := by
  obtain ⟨g,mem,all⟩ := ok
  have h := all _ mem
  generalize (Node.mk code ls e a).edges = edges at h ⊢
  cases edges <;> simp [Edges.safe,Edges.allowed] at h ⊢
  · exact ⟨g,h,all⟩
  · exact ⟨⟨g,h.1,all⟩,⟨g,h.2,all⟩⟩
  · intro n hn; exact ⟨g,h n hn,all⟩

theorem check_sound {code e} (ok : check code e) : Good code [] e [] := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  exact ⟨_,ok⟩

def accepts (c : Contract) (a : Protection) (f : Func) :=
  a.secret.isEmpty || (f.fuel?.isNone && check f.code (initial c a))

def observe (s : WasmMachine) : CtEvent :=
  let pc := s.f.code.length - s.todo.length
  let arg := fun k : Nat => (s.stack[k]?.map Value.bits).getD 0
  if s.done then {pc} else
  match s.todo.head? with
  | some .ifThen | some (.brIf _) => {pc, branch := some (arg 0 != 0)}
  | some (.brTable ..) => {pc, addresses := [arg 0]}
  | some (.mem op off _) => {pc, addresses := [arg (if op.write then 1 else 0) + off]}
  | some (.quot ..) => {pc, division := some (arg 1, arg 0)}
  | some (.divConst w _ k) => {pc, division := some (arg 0, (word w k).bits)}
  | some (.call k) => {pc, addresses := [k]}
  | some (.returnCallIndirect _) => {pc, addresses := [arg 0]}
  | _ => {pc}

def next (m : WasmModule) (s : WasmMachine) : Option WasmMachine :=
  if s.done then none else (step m s).toOption

def trace (m : WasmModule) := ctTrace observe (next m)

def Locals (e : Env) (l r : List Value) : Prop :=
  l.length = r.length ∧ (CtEnv.mk e.level).LowEquiv (V := fun _ => Option Value) (fun k => l[k]?) (fun k => r[k]?)

inductive Stack : List FlowLevel → List Value → List Value → Prop where
  | nil : Stack [] [] []
  | push {a x y as xs ys} : (a = .pub → x = y) → Stack as xs ys →
      Stack (a :: as) (x :: xs) (y :: ys)

def state (labels : List Label) (f : Func) (todo : List WasmInsn) (locals stack : List Value) (mem : Memory) :
    WasmMachine := {f,todo,locals,stack,mem,labels}

variable {ls : List Label} {e : Env} {l r : List Value} {f : Func} {u v : Memory} {tail : List WasmInsn}

theorem Locals.set {x y a} (hl : Locals e l r) (k : Nat) (h : a = .pub → x = y) :
    Locals (put e k a) (l.set k x) (r.set k y) := by
  refine ⟨by simp [hl.1],?_⟩
  intro j hj
  by_cases eq : j = k
  · subst j
    simp [List.getElem?_set,hl.1,h (by simpa [level_put] using hj)]
  · simp [Ne.symm eq,hl.2 j (by simpa [level_put,eq] using hj)]

theorem Locals.bits (hl : Locals e l r) (k : Nat) (pub : e.level k = .pub)
    (xs ys : List Value) :
    (state ls f tail l xs u).localBits k = (state ls f tail r ys v).localBits k := by
  simp [WasmMachine.localBits,state,hl.2 k pub]

theorem cap_eq {region slack} (hl : Locals e l r)
    (h : publicCap e (some (region,slack))) (xs ys : List Value) :
    region.span (state ls f tail l xs u) = region.span (state ls f tail r ys v) := by
  cases region <;> simp [publicCap,Region.span] at h ⊢
  · rw [hl.bits _ h.1 xs ys (r := r) (v := v), hl.bits _ h.2 xs ys (r := r) (v := v)]
    exact ⟨rfl,rfl⟩
  · rw [hl.bits _ h xs ys (v := v)]

inductive Low : WasmMachine → WasmMachine → Prop where
  | live {e a l r xs ys f code u v ls} :
    f.fuel? = none → Good code ls e a → Locals e l r → Stack a xs ys → u.size = v.size →
    Low (state ls f code l xs u) (state ls f code r ys v)
  | done {s t} : s.done = true → t.done = true → s.f = t.f → s.todo = t.todo → Low s t

inductive Both : Exec WasmMachine → Exec WasmMachine → Prop where
  | ok {s t} : Low s t → Both (.ok s) (.ok t)
  | error (err) : Both (.error err) (.error err)

theorem mem_step {op off cap addr x y a xs ys} (fuel : f.fuel? = none)
    (hl : Locals e l r) (hs : Stack a xs ys) (size : u.size = v.size)
    (hc : publicCap e cap) (rest : Good tail ls e (if op.write then a else .priv :: a)) :
    Both (access (state ls f tail l xs u) op off cap addr x)
         (access (state ls f tail r ys v) op off cap addr y) := by
  have init (locals stack mem) (b : Option (Region × Nat)) (pub : publicCap e b) (n k) :
      initializedRead (state ls f tail locals stack mem) b n k = true := by
    cases b with
    | none => simp [initializedRead,state]
    | some p =>
      obtain ⟨reg,_⟩ := p
      cases reg <;> simp [publicCap,initializedRead,state] at pub ⊢
  have sz : (state ls f tail l xs u).mem.size = (state ls f tail r ys v).mem.size := size
  cases cap with
  | none =>
    simp only [access, sz, init _ _ _ _ hc, bind, Except.bind, pure, Except.pure]
    split <;> try exact .error _
    split <;> rename_i wr <;> simp [wr] at rest
    · exact .ok (.live fuel rest hl hs size)
    · exact .ok (.live fuel rest hl (.push (by simp) hs) size)
  | some p =>
    obtain ⟨reg,slack⟩ := p
    have ce := cap_eq (f := f) (tail := tail) (ls := ls) (u := u) (v := v) hl hc xs ys
    simp only [access, sz, ce, init _ _ _ _ hc, bind, Except.bind, pure, Except.pure]
    split <;> try exact .error _
    split <;> try exact .error _
    split <;> rename_i wr <;> simp [wr] at rest
    · exact .ok (.live fuel rest hl hs size)
    · exact .ok (.live fuel rest hl (.push (by simp) hs) size)

theorem jump_sound {a xs ys d} (fuel : f.fuel? = none) (hl : Locals e l r)
    (hs : Stack a xs ys) (size : u.size = v.size) (ok : (jump ls d e a).safe) :
    Both (branch (state ls f tail l xs u) d) (branch (state ls f tail r ys v) d) := by
  unfold jump jumpNode at ok
  cases found : ls[d]? with
  | none => simp [found,Edges.safe] at ok
  | some label =>
    cases restart : label.restart <;> simp [found,restart,Edges.safe] at ok <;>
      simp [branch,state,found,fetch,bind,Except.bind,restart] <;>
      exact .ok (.live fuel ok hl hs size)

theorem one (m : WasmModule) {i a xs ys} (fuel : f.fuel? = none)
    (hl : Locals e l r) (hs : Stack a xs ys) (size : u.size = v.size)
    (hc : Good (i :: tail) ls e a) :
    observe (state ls f (i :: tail) l xs u) = observe (state ls f (i :: tail) r ys v) ∧
    Both (execute m (state ls f tail l xs u) i) (execute m (state ls f tail r ys v) i) := by
  replace hc := hc.safe
  cases i <;> simp only [Node.edges,inspect,Edges.safe] at hc <;> try contradiction
  case «end» =>
    cases ls with
    | nil => exact ⟨rfl,.ok (.done rfl rfl rfl rfl)⟩
    | cons => exact ⟨rfl,.ok (.live fuel hc hl hs size)⟩
  case unreachable => exact ⟨rfl,.error _⟩
  case block | loop =>
    refine ⟨rfl,?_⟩
    cases h : delimit tail with
    | none => simp [h] at hc
    | some pair =>
      obtain ⟨alt,afterBody⟩ := pair
      simp [h] at hc
      simp [execute,state,h,fetch,bind,Except.bind]
      exact .ok (.live fuel hc hl hs size)
  case br d =>
    exact ⟨rfl,jump_sound fuel hl hs size hc⟩
  case otherwise =>
    exact ⟨rfl,jump_sound fuel hl hs size hc⟩
  case ret => exact ⟨rfl,.ok (.done rfl rfl rfl rfl)⟩
  case iconst => exact ⟨rfl,.ok (.live fuel hc hl (.push (fun _ => rfl) hs) size)⟩
  case get k =>
    refine ⟨rfl,?_⟩
    by_cases bound : k < l.length
    · have br : k < r.length := hl.1 ▸ bound
      have eq (pub : e.level k = .pub) : l[k] = r[k] := by
        simpa [bound,br] using hl.2 k pub
      simp [execute,state,bound,br,fetch,bind,Except.bind]
      exact .ok (.live fuel hc hl (.push eq hs) size)
    · have br : ¬ k < r.length := by rw [← hl.1]; exact bound
      simp [execute,state,bound,br,fetch,bind,Except.bind]
      exact .error _
  all_goals cases hs <;> try contradiction
  case ifThen.push a x y as xs ys h hs =>
    cases a <;> try contradiction
    obtain rfl := h rfl
    refine ⟨rfl,?_⟩
    cases hd : delimit tail with
    | none => simp [hd] at hc
    | some pair =>
      obtain ⟨alt,afterBody⟩ := pair
      simp [hd] at hc
      simp [execute,state,hd,fetch,bind,Except.bind,
        show (WasmInsn.ifThen == WasmInsn.loop) = false by rfl,
        show (WasmInsn.ifThen != WasmInsn.ifThen) = false by rfl]
      split
      · exact .ok (.live fuel hc.1 hl hs size)
      · exact .ok (.live fuel hc.2 hl hs size)
  case brIf.push d a x y as xs ys h hs =>
    cases a <;> try contradiction
    obtain rfl := h rfl
    refine ⟨rfl,?_⟩
    have pair : (jump ls d e as).safe ∧ Good tail ls e as := by
      cases found : ls[d]? with
      | none => simp [jump,jumpNode,found] at hc
      | some label =>
        cases rst : label.restart <;> simp [jump,jumpNode,found,rst,Edges.safe] at hc ⊢ <;> exact hc
    simp [execute,state,fetch,bind,Except.bind]
    split
    · exact .ok (.live fuel pair.2 hl hs size)
    · exact jump_sound fuel hl hs size pair.1
  case brTable.push ds d a x y as xs ys h hs =>
    cases a <;> try contradiction
    obtain rfl := h rfl
    refine ⟨rfl,?_⟩
    by_cases hlen : ds.length ≤ 4096
    · simp only [hlen,↓reduceIte] at hc
      cases hmap : (d :: ds).mapM (jumpNode ls · e as) with
      | none => simp [hmap] at hc
      | some ns =>
        simp only [hmap] at hc
        let target := ds[x.bits]?.getD d
        have hmem : target ∈ d :: ds := by
          cases hg : ds[x.bits]? with
          | none => simp [target,hg]
          | some k => simp [target,hg,List.mem_of_getElem? hg]
        have hnode : ∃ n ∈ ns, jumpNode ls target e as = some n := by
          clear hc
          generalize hds : (d :: ds) = list at hmap hmem
          clear hds
          induction list generalizing ns with
          | nil => simp at hmem
          | cons hd tl ih =>
            simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hmap
            obtain ⟨n0,hn0,ns',hns',rfl⟩ := hmap
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact ⟨n0,by simp,hn0⟩
            · obtain ⟨n,hn,heq⟩ := ih ns' hns' htl
              exact ⟨n,by simp [hn],heq⟩
        obtain ⟨n,hn,heq⟩ := hnode
        have hgood : Good n.code n.labels n.env n.stack := hc n (List.mem_eraseDups.mpr hn)
        have hjs : (jump ls target e as).safe := by simp [jump,heq,Edges.safe,hgood]
        simpa [execute,state,fetch,bind,Except.bind,target] using jump_sound fuel hl hs size hjs
    · simp [hlen] at hc
  case drop.push => exact ⟨rfl,.ok (.live fuel hc hl (by assumption) size)⟩
  case set.push k a x y as xs ys h hs =>
    refine ⟨rfl,?_⟩
    simp [execute,fetch,state,bind,Except.bind]
    exact .ok (.live fuel hc (hl.set k h) hs size)
  case tee.push k a x y as xs ys h hs =>
    exact ⟨rfl,.ok (.live fuel hc (hl.set k h) (.push h hs) size)⟩
  case unary.push op a x y as xs ys h hs =>
    exact ⟨rfl,.ok (.live fuel hc hl (.push (fun pub => by rw [h pub]) hs) size)⟩
  case divConst.push w op k a x y as xs ys h hs =>
    cases a <;> try contradiction
    obtain rfl := h rfl
    refine ⟨rfl,?_⟩
    simp [execute,state,fetch,bind,Except.bind]
    cases divide w op false x.bits (word w k).bits with
    | error => exact .error _
    | ok => exact .ok (.live fuel hc hl (.push (fun _ => rfl) hs) size)
  case mem.push op off cap a x y as xs ys h hs =>
    cases pub : publicCap e cap <;> simp [pub] at hc
    cases wr : op.write <;> simp [wr] at hc
    · cases a <;> try contradiction
      obtain rfl := h rfl
      constructor
      · simp [observe,state,wr]
      simp [execute,state,wr,fetch,bind,Except.bind]
      exact mem_step fuel hl hs size pub (by simpa [wr] using hc)
    · cases hs with
      | nil => contradiction
      | @push b z z' bs zs zs' h' hs =>
        cases b <;> try contradiction
        obtain rfl := h' rfl
        constructor
        · simp [observe,state,wr]
        simp [execute,state,wr,fetch,bind,Except.bind]
        exact mem_step fuel hl hs size pub (by simpa [wr] using hc)
  all_goals
    rename_i a x y as xs ys h hs
    cases hs <;> try contradiction
  case quot.push.nil => cases a <;> contradiction
  all_goals rename_i b z z' bs zs zs' h' hs
  case bin.push.push | cmp.push.push =>
    refine ⟨rfl,.ok (.live fuel hc hl (.push ?_ hs) size)⟩
    intro pub
    obtain ⟨px,pz⟩ := flowJoin_pub.mp pub
    rw [h px,h' pz]
  case quot.push.push w op g =>
    cases a <;> cases b <;> try contradiction
    obtain rfl := h rfl
    obtain rfl := h' rfl
    refine ⟨rfl,?_⟩
    simp [execute,state,fetch,bind,Except.bind]
    cases divide w op g z.bits x.bits with
    | error => exact .error _
    | ok => exact .ok (.live fuel hc hl (.push (fun _ => rfl) hs) size)
  case select.push.push =>
    cases hs with
    | nil => contradiction
    | @push c w w' cs ws ws' hw hs =>
      refine ⟨rfl,?_⟩
      by_cases hx : x.bits = 0 <;> by_cases hy : y.bits = 0 <;>
        simp [execute,state,fetch,bind,Except.bind,hx,hy] <;>
        refine .ok (.live fuel hc hl (.push ?_ hs) size) <;>
        intro pub <;> simp only [flowJoin_pub] at pub <;>
        have := h pub.1 <;> have := h' pub.2.1 <;> have := hw pub.2.2 <;> grind

theorem advance (m : WasmModule) {i xs} (fuel : f.fuel? = none) :
    next m (state ls f (i :: tail) l xs u) = (execute m (state ls f tail l xs u) i).toOption := by
  change (resolveGuard (state ls f (i :: tail) l xs u)
    (execute m (state ls f tail l xs u) i)).toOption = _
  cases execute m (state ls f tail l xs u) i with
  | ok => rfl
  | error err => cases err <;> simp [resolveGuard, returningGuard, state, fuel]

theorem noninterference (m : WasmModule) {s t} (low : Low s t) (n : Nat) :
    trace m n s = trace m n t := by
  apply ct_trace_eq_of_low_equiv _ low
  intro s t h
  cases h with
  | done a b fn todo => simp [observe,next,a,b,fn,todo]
  | @live e a l r xs ys f code u v ls fuel hc hl hs size =>
    cases code with
    | nil => exact False.elim hc.safe
    | cons i tail =>
      obtain ⟨eq,both⟩ := one m fuel hl hs size hc
      refine ⟨eq,?_⟩
      rw [advance m fuel,advance m fuel]
      generalize execute m (state ls f tail l xs u) i = left at both ⊢
      generalize execute m (state ls f tail r ys v) i = right at both ⊢
      cases both with
      | ok h => exact .inr ⟨_,_,rfl,rfl,h⟩
      | error => exact .inl ⟨rfl,rfl⟩

theorem Locals.append (h : Locals e l r) (extra : List Value) :
    Locals e (l ++ extra) (r ++ extra) := by
  refine ⟨by simp [h.1],?_⟩
  intro i pub
  dsimp only
  by_cases hi : i < l.length
  · rw [List.getElem?_append_left hi,List.getElem?_append_left (h.1 ▸ hi)]
    exact h.2 i pub
  · have hi' : r.length ≤ i := by rw [← h.1]; omega
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right hi',h.1]

end MallowCert.Wasm.Ct
