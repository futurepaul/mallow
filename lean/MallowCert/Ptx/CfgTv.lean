import MallowCert.Core.CfgTv
import MallowCert.Ptx.State

/-! Per-lane validation. Keep the safety machine's actual action, including its
branch destinations and oracle writes. Augment it with observations from the
decoded instruction: in particular Act.mem alone drops the store operands. -/
namespace MallowCert.Ptx.Cfg
open Core.CfgTv

inductive Fn where
  | low | bin (op : Bin) | tri (op : Tri)
  deriving DecidableEq, Repr

abbrev E := Core.CfgTv.Term Fn
abbrev Proc := CfgIrProc Fn
abbrev Cert := BlockHomeCert PtxReg
abbrev H := Home PtxReg
abbrev Sym := PtxReg → Option E
abbrev Out := Transfer Fn Sym

def bits (n : Nat) : Word := BitVec.ofNat 64 n
def eval : Algebra Fn
  | .low,x,_,_ => bits (x.toNat % 2^32)
  | .bin op,x,y,_ => bits (op.eval x.toNat y.toNat)
  | .tri op,x,y,z => bits (op.eval x.toNat y.toNat z.toNat)

def lang : Language Fn := ⟨eval,.app,.test,fun a i _ m k => (a,i,m,k)⟩

structure State where
  pc : Nat
  regs : Regs

def value (s : State) : H → Word
  | .reg d => bits (s.regs d)
  | .imm x => x
  | .frameSlot _ => 0

def seed (hs : Bindings PtxReg) : Sym := fun d =>
  ((hs.map Prod.swap).lookup (.reg d)).map .input

def read (a : Sym) : H → Option E
  | .reg d => a d
  | .imm x => some (.lit x)
  | .frameSlot _ => none

def Agrees (v r : Values) (a : Sym) (s : State) : Prop :=
  ∀ d x, a d = some x → bits (s.regs d) = x.eval eval v r

def rhs (a : Sym) : Ptx.Term → Option E
  | .reg d => a d
  | .num n => if n < 2^64 then some (.lit (bits n)) else none
  | .low x => do return .app .low (← rhs a x) (.lit 0) (.lit 0)
  | .bin op x y => do return .app (.bin op) (← rhs a x) (← rhs a y) (.lit 0)
  | .tri op x y z => do return .app (.tri op) (← rhs a x) (← rhs a y) (← rhs a z)
  | _ => none

/-- Named requests distinguish address spaces, scalar and vector widths,
cache modes, launch inputs, and the different kinds of rendezvous. -/
inductive Kind where
  | plain
  | hide
  | request (name : String) (args : List PtxReg)
  | unsupported
  deriving Repr

structure Row where
  act : Act
  kind : Kind
  deriving Repr

def memTag (w : Bool) (sp : Space) (ty : PtxType) :=
  (if w then "st." else "ld.") ++ sp.text ++ "." ++ ty.text

def vector : PtxReg → Bool
  | .v .. => true
  | _ => false

def classify (m : PtxModule) : PtxInsn → Kind
  | .param t _ name => .request ("param." ++ t.text ++ "." ++ name) []
  | .alu .mov .u32 _ [.special sp] => .request sp.text []
  | .alu .mov .u64 _ [.symbol name] => .request ("shared." ++ name) []
  | .mem w sp ty addr rs =>
    .request (memTag w sp ty) (addr :: if w && !ty.floating && ty.bytes ≤ 8 then rs else [])
  | .barrier => .request "bar.sync" []
  | .warp .down _ [.reg x,.reg delta,.imm 31] => .request "shfl.down" [x,delta]
  | .mma op _ _ _ _ => .request op.text []
  | .ldmatrix _ a => .request ldmatrixText [a]
  | .alu .mov .u32 (.r _) [.reg (.v id lane)] => .request s!"lane.{id}.{lane}" []
  | .alu .mov .b32 _ [.reg x] =>
    if m.regType x == some .f32 then .request "from.fp" [] else .plain
  -- The safety projection forgets not.b32. Check the opcode and its
  -- scalar operand and carry its actual reply through subsequent uses.
  | .alu .notOp .b32 _ [.reg x] => .request "not.b32" [x]
  | .alu _ t d _ => if t.floating || vector d then .hide else .plain
  | .cvt mode t src _ _ =>
    if t.floating then .hide
    else if src.floating then .request s!"cvt.{mode.text}.{t.text}.{src.text}" []
    else .plain
  | .setp cmp .f32 .. => .request ("setp." ++ cmp.text ++ ".f32") []
  | .label .. | .bra .. | .setp .. | .ret => .plain
  | _ => .unsupported

def code (m : PtxModule) : Array Row :=
  m.code.mapIdx fun pc i => ⟨lower m pc i,classify m i⟩

/-- Only straight-line actions can implement requests. Forget every
destination of a multiword reply. A later lane extraction is a fresh input. -/
def outputs : Act → Option (List PtxReg)
  | .assign d _ => some [d]
  | .forget ds | .sync ds | .gather _ ds | .mem _ _ _ _ ds => some ds
  | _ => none

def after (a : Sym) (ds : List PtxReg) (k : Nat) : Sym :=
  overwrite a ds (fun _ => if ds.length == 1 then some (.reply k) else none)

def plain (a : Sym) (pc : Nat) : Act → Option Out
  | .jump j => some (.next j a)
  | .branch d y n => do return .test (← a d) y n a
  | .assign d x => do return .next (pc+1) (put a d (some (← rhs a x)))
  | .divide .u32 d x y rem => do
    let t ← rhs a (.bin (if rem then .rem32 else .div32) x y)
    return .next (pc+1) (put a d (some t))
  | .ret => some .ret
  | _ => none

def lift (a : Sym) (pc : Nat) (i : Row) (req : Nat × Nat) : Option Out := do
  match i.kind with
  | .plain => plain a pc i.act
  | .hide =>
    match i.act with
    | .forget ds => return .next (pc+1) (overwrite a ds (fun _ => none))
    | .assign d _ => return .next (pc+1) (put a d none)
    | _ => failure
  | .request name args =>
    let ds ← outputs i.act
    return .effect (.call name) (← args.mapM a) (pc+1) (after a ds req.1)
  | .unsupported => failure

def observe (s : State) (i : Row) (e : Core.CfgTv.Event) (xs : List Word) : Prop :=
  ∃ name args, i.kind = .request name args ∧ e = .call name ∧ xs = args.map (bits ∘ s.regs)

def response (_ : State) (i : Row) (t : State) : Word :=
  match outputs i.act with
  | some [d] => bits (t.regs d)
  | _ => 0

/-- PTX registers are words. The safety abstraction allows arbitrary Nat
oracle data; value comparison applies to traces with word-sized registers.
No coherence, particular initial register values or concrete launch assumed. -/
def transitions (s : State) (i : Row) (t : State) : Prop :=
  (∀ d, s.regs d < 2^64) ∧ ∃ u data e,
    advance u s.pc s.regs data i.act = some (e,t.pc,t.regs)

def model : MachineModel Fn PtxReg State Sym Row where
  lang := lang
  abi := fun _ => some []
  result := .frameSlot 0
  seed := seed
  read := read
  lift := lift
  atPC := fun s pc => s.pc = pc
  step := transitions
  value := value
  holds := Agrees
  silent := fun i => i.kind = .plain ∨ i.kind = .hide
  returning := fun i => i.act = .ret
  observe := observe
  response := response

variable {s t : State} {a : Sym} {v r : Values}

theorem transitions_of_advance {m : PtxModule} {u pc regs data e j out i}
    (words : ∀ d, regs d < 2^64) (atpc : (code m)[pc]? = some i)
    (run : advance u pc regs data (fetch m pc) = some (e,j,out)) :
    transitions ⟨pc,regs⟩ i ⟨j,out⟩ := by
  simp only [code,Array.getElem?_mapIdx] at atpc
  obtain ⟨ins,hins,rfl⟩ := Option.map_eq_some_iff.mp atpc
  simp only [fetch,hins,Option.map_some,Option.getD_some] at run
  exact ⟨words,u,data,e,run⟩

/-- The request compared by Core is for exactly the address reported to
the PTX safety checker. For integer stores it also names the source words,
even though the safety event itself does not carry data. -/
theorem observed_access {m : PtxModule} {i w sp ty addr rs e xs}
    (ins : m.code[s.pc]? = some (.mem w sp ty addr rs))
    (atpc : (code m)[s.pc]? = some i) (obs : observe s i e xs)
    (u : Input) (data : Regs) :
    e = .call (memTag w sp ty) ∧
    xs = bits (s.regs addr) :: (if w && !ty.floating && ty.bytes ≤ 8 then
      rs.map (bits ∘ s.regs) else []) ∧
    advance u s.pc s.regs data (fetch m s.pc) =
      some (.access sp (s.regs addr) ty w,s.pc+1,overwrite s.regs (if w then [] else rs) data) := by
  simp only [code,Array.getElem?_mapIdx,ins,Option.map_some,Option.some.injEq] at atpc
  subst i
  obtain ⟨nm,args,hk,rfl,rfl⟩ := obs
  simp only [classify,Kind.request.injEq] at hk
  obtain ⟨rfl,rfl⟩ := hk
  refine ⟨rfl,?_,by simp [fetch,ins,lower,advance]⟩
  split <;> simp

theorem observed_barrier {m : PtxModule} {i e xs}
    (ins : m.code[s.pc]? = some .barrier)
    (atpc : (code m)[s.pc]? = some i) (obs : observe s i e xs)
    (u : Input) (data : Regs) :
    e = .call "bar.sync" ∧ xs = [] ∧
    advance u s.pc s.regs data (fetch m s.pc) = some (.sync s.pc,s.pc+1,s.regs) := by
  simp only [code,Array.getElem?_mapIdx,ins,Option.map_some,Option.some.injEq] at atpc
  subst i
  obtain ⟨nm,args,hk,rfl,rfl⟩ := obs
  simp only [classify,Kind.request.injEq] at hk
  obtain ⟨rfl,rfl⟩ := hk
  rw [fetch,ins]
  exact ⟨rfl,rfl,rfl⟩

theorem seed_ok {hs} (h : Placed model v hs s) : Agrees v r (seed hs) s := by
  intro d x hx
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp hx
  apply h (j,.reg d)
  have mem : (Home.reg d,j) ∈ hs.map Prod.swap := by
    obtain ⟨pre,rest,eq,_⟩ := List.lookup_eq_some_iff.mp hj
    rw [eq]; simp
  obtain ⟨⟨i,k⟩,hm,he⟩ := List.mem_map.mp mem
  cases he
  exact hm

private theorem bits_exact {x : Nat} (h : x < 2^64) : (bits x).toNat = x :=
  Nat.mod_eq_of_lt h

private theorem bin_lt (op : Bin) (x y : Nat) : op.eval x y < 2^64 := by
  cases op <;> simp only [Bin.eval] <;> try omega
  case wide =>
    exact Nat.mul_lt_mul_of_lt_of_lt (c := 2^32) (d := 2^32) (Nat.mod_lt x (by decide)) (Nat.mod_lt y (by decide))
  case div32 => exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega)
  case rem32 => exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega)
  case shr => exact Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (by omega)
  all_goals split <;> decide

private theorem tri_lt (op : Tri) (x y z : Nat) : op.eval x y z < 2^64 := by
  cases op <;> simp only [Tri.eval,dp4a] <;> omega

theorem rhs_ok (h : Agrees v r a s) (words : ∀ d, s.regs d < 2^64)
    (u : Input) {x e} (ok : rhs a x = some e) :
    x.eval u s.regs = (e.eval eval v r).toNat := by
  induction x generalizing e <;> simp [rhs,Option.bind_eq_some_iff] at ok
  case num n =>
    obtain ⟨hn,rfl⟩ := ok
    exact (bits_exact hn).symm
  case reg d => rw [Ptx.Term.eval,← h _ _ ok,bits_exact (words d)]
  case low x ih =>
    obtain ⟨x,hx,rfl⟩ := ok
    rw [Ptx.Term.eval,ih hx,Core.CfgTv.Term.eval,eval,bits_exact (by omega)]
  case bin op x y ih jh =>
    obtain ⟨x,hx,y,hy,rfl⟩ := ok
    rw [Ptx.Term.eval,ih hx,jh hy,Core.CfgTv.Term.eval,eval,bits_exact (bin_lt ..)]
  case tri op x y z ih jh kh =>
    obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := ok
    rw [Ptx.Term.eval,ih hx,jh hy,kh hz,Core.CfgTv.Term.eval,eval,bits_exact (tri_lt ..)]

theorem Agrees.args {ds xs} (h : Agrees v r a s) (ok : List.mapM a ds = some xs) :
    xs.map (Core.CfgTv.Term.eval eval v r) = ds.map (bits ∘ s.regs) := by
  induction ds generalizing xs with
  | nil => simp_all
  | cons d ds ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,ys,hy,rfl⟩ := ok
    simp [ih hy,h _ _ hx]

theorem Agrees.assign (h : Agrees v r a s) (words : ∀ d, s.regs d < 2^64)
    {x e d u} (ok : rhs a x = some e) (out : put s.regs d (x.eval u s.regs) = t.regs) :
    Agrees v r (put a d (some e)) t := by
  intro i y hy
  rw [← out]
  by_cases hi : i = d
  · subst i
    simp [put] at hy
    subst y
    simp [put,rhs_ok h words u ok,bits]
  · simp [put,hi] at hy ⊢
    exact h _ _ hy

theorem frame {act ds u data e} (writes : outputs act = some ds)
    (run : advance u s.pc s.regs data act = some (e,t.pc,t.regs)) :
    t.pc = s.pc + 1 ∧ ∀ d ∉ ds, t.regs d = s.regs d := by
  cases act <;> simp [outputs,advance] at writes run
  all_goals
    subst ds
    refine ⟨run.2.1.symm,?_⟩
    rw [← run.2.2]
    simp [put,overwrite]
    grind

theorem Agrees.after {i : Row} {ds k} (h : Agrees v r a s)
    (writes : outputs i.act = some ds) (keep : ∀ d ∉ ds, t.regs d = s.regs d)
    (reply : response s i t = r k) : Agrees v r (after a ds k) t := by
  intro d x hx
  by_cases hd : d ∈ ds
  · simp [Cfg.after,overwrite,hd] at hx
    obtain ⟨len,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp len
    simp at hd
    subst d
    simpa [response,writes,Core.CfgTv.Term.eval] using reply
  · rw [keep d hd]
    exact h _ _ (by simpa [Cfg.after,overwrite,hd] using hx)

theorem plain_ok {act tr k} (h : Agrees v r a s)
    (ok : plain a s.pc act = some tr) (run : transitions s ⟨act,.plain⟩ t) :
    Accurate model v r s ⟨act,.plain⟩ t k tr := by
  obtain ⟨words,u,data,e,run⟩ := run
  cases act <;> simp [plain,Option.bind_eq_some_iff] at ok
  case jump =>
    subst tr
    simp [advance] at run
    exact ⟨Or.inl rfl,run.2.1.symm,fun i x hx => by rw [← run.2.2]; exact h i x hx⟩
  case branch d y n =>
    obtain ⟨x,hx,rfl⟩ := ok
    simp [advance] at run
    refine ⟨Or.inl rfl,?_,fun i x hx => by rw [← run.2.2]; exact h i x hx⟩
    change t.pc = if x.eval eval v r != 0 then y else n
    rw [← h _ _ hx,← run.2.1]
    have he := bits_exact (words d)
    simp [← BitVec.toNat_inj,he]
  case assign =>
    obtain ⟨x,hx,rfl⟩ := ok
    simp [advance] at run
    exact ⟨Or.inl rfl,run.2.1.symm,h.assign words (u := u.real) hx run.2.2⟩
  case divide ty d x y rem =>
    cases ty <;> simp [Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,rfl⟩ := ok
    simp [advance] at run
    exact ⟨Or.inl rfl,run.2.1.symm,h.assign words (u := u.real) hx run.2.2⟩
  case ret => subst tr; rfl

theorem lift_ok {i req tr pc} (h : Agrees v r a s) (atpc : s.pc = pc)
    (ok : lift a pc i req = some tr) (run : transitions s i t) :
    Accurate model v r s i t req.1 tr := by
  subst pc
  rcases i with ⟨act,kind⟩
  cases kind with
  | unsupported => contradiction
  | plain => exact plain_ok h ok run
  | request name args =>
    simp [lift,Option.bind_eq_some_iff] at ok
    obtain ⟨ds,dsEq,xs,hx,rfl⟩ := ok
    obtain ⟨_,u,data,e,step⟩ := run
    obtain ⟨pc,keep⟩ := frame (s := s) (t := t) dsEq step
    exact ⟨⟨name,args,rfl,rfl,h.args hx⟩,pc,fun reply => h.after dsEq keep reply⟩
  | hide =>
    obtain ⟨_,u,data,e,step⟩ := run
    cases act <;> simp [lift] at ok
    all_goals
      subst tr
      simp [advance] at step
      refine ⟨Or.inr rfl,step.2.1.symm,?_⟩
      intro d x hx
      rw [← step.2.2]
      simp only [put,overwrite] at hx ⊢
      split at hx <;> simp_all [Agrees]

theorem sound : Sound model where
  branch := by intro v r x y n; rfl
  seed := seed_ok
  read := by
    intro v r a s loc x h hx
    cases loc <;> simp [model,read] at hx
    · exact h _ _ hx
    · subst x; rfl
  step := lift_ok

end MallowCert.Ptx.Cfg

namespace MallowCert.Ptx
open Core.CfgTv Cfg

def checkPtxCfgTv (m : PtxModule) (ir : Proc) (h : Cert) : Bool :=
  h.start == 0 && h.stop == m.code.size && checkCfgTv model ir (code m) h

/-- Entry imports are empty. Actual ld.param, special-register and shared
symbol reads supply the inputs. No fact about the initial registers is trusted. -/
theorem ptx_check_cfg_tv_sound {m ir h} (ok : checkPtxCfgTv m ir h)
    (n : Nat) (regs : Regs) :
    Simulates model ir (code m) h n 0 (fun _ => 0) ⟨0,regs⟩ := by
  simp only [checkPtxCfgTv,Bool.and_eq_true,beq_iff_eq] at ok
  apply cfgTv_simulation _ sound ok.2
  have entry := ok.2
  simp only [checkCfgTv,Bool.and_eq_true] at entry
  have first := entry.1.1.1
  split at first
  · contradiction
  rename_i cut hc
  simp [model,ok.1.1] at first
  exact ⟨cut,hc,first.1.symm,by simp [Placed,first.2]⟩

end MallowCert.Ptx
