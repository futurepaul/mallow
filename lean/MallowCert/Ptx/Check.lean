import MallowCert.Ptx.Memory
import MallowCert.Ptx.Extents

/-! Synchronization schedules, loop invariants and path-sensitive symbolic execution. -/

namespace MallowCert.Ptx

/-- Only a uniform branch can choose between different barrier schedules. The
    backedge of a loop whose lanes count apart has no schedule of its own, so no
    sync may occur on the way to it, even on one path through an iteration. A
    loop whose lanes count together may synchronize: `loop` binds its counter,
    and `back` returns to the header with the next value of the counter. -/
inductive Schedule where
  | done
  | sync (pc : Nat) (tail : Schedule)
  | choice (guard : Term) (yes no : Schedule)
  | back (pc : Nat) (next : Term)
  | loop (pc : Nat) (start : Term) (body : Schedule)
  deriving DecidableEq, Repr

/-- The rounds of a loop from counter `i` on. A round may continue only with a
    larger 32-bit counter, hence the recursion ends without any fuel. -/
def turns (f : (Nat → List Nat) → Nat → List Nat) (i : Nat) : List Nat :=
  f (fun j => if i < j ∧ j < 2^32 then turns f j else []) i
termination_by 2^32 - i

def Input.turn (u : Input) (pc i : Nat) : Input :=
  {u with rounds := fun q => if q = pc then i else u.rounds q}

/-- `again pc i` is the schedule from the header `pc` of an enclosing loop on. -/
def Schedule.eval (u : Input) (again : Nat → Nat → List Nat) : Schedule → List Nat
  | .done => []
  | .sync pc tail => pc :: tail.eval u again
  | .choice x a b => if x.val (common u) ≠ 0 then a.eval u again else b.eval u again
  | .back pc next => again pc (next.val (common u))
  | .loop pc start body => turns (fun next i => body.eval (u.turn pc i)
      fun q j => if q = pc then next j else again q j) (start.val (common u))

/-- A schedule depends on the lane in no way. -/
theorem Schedule.eval_common {u v : Input} (same : common u = common v) (again) (s : Schedule) :
    s.eval u again = s.eval v again := by
  induction s generalizing u v again with
  | done => rfl
  | sync pc tail ih => simp only [eval,ih same]
  | choice x a b ih jh => simp only [eval,same,ih same,jh same]
  | back pc next => simp only [eval,same]
  | loop pc start body ih =>
    simp only [eval,same]
    congr 1
    funext next i
    exact ih (u := u.turn pc i) (v := v.turn pc i) (show (common u).turn pc i = (common v).turn pc i by rw [same]) _

structure Report where
  back : List Nat
  out : Option Schedule
  cost : Nat := 0
  sites : List Site := []
  deriving Repr

/-- The rest of the schedule after a return to an enclosing loop. It is one
    list where lanes count apart, and depends on the counter otherwise. -/
structure Cont where
  again : Nat → List Nat
  turn : Nat → Nat → List Nat

def Report.fits (S : List Site) (u : Input) (again : Cont) (goal : List Nat) (r : Report) :=
  (∀ id ∈ r.back, goal = again.again id) ∧ (∀ s, r.out = some s → goal = s.eval u again.turn) ∧
    ∀ s ∈ r.sites, s ∈ S

def merge (x : Term) (a b : Report) : Option Report :=
  match a.out,b.out with
  | some l,some r =>
    if l = r then some ⟨a.back ++ b.back,some l,a.cost + b.cost + 1,a.sites ++ b.sites⟩
    else if x.uniform && a.back.isEmpty && b.back.isEmpty then
      some ⟨[],some (.choice x l r),a.cost + b.cost + 1,a.sites ++ b.sites⟩
    else none
  | _,_ => some ⟨a.back ++ b.back,a.out.or b.out,a.cost + b.cost + 1,a.sites ++ b.sites⟩

theorem merge_sound {S u again goal x a b c} (hm : merge x a b = some c)
    (hf : Report.fits S u again goal c) :
    (x.val u ≠ 0 → a.fits S u again goal) ∧ (x.val u = 0 → b.fits S u again goal) := by
  unfold merge at hm
  split at hm
  · split at hm
    · simp [Report.fits] at *
      grind
    · split at hm
      · rename_i hu
        simp at hu
        have := uniform_val hu.1.1 u
        cases Option.some.inj hm
        simp [Report.fits,Schedule.eval] at *
        grind
      · contradiction
  · cases ha : a.out <;> cases hb : b.out <;>
      simp [Report.fits,ha,hb,Option.or] at * <;> grind

def pushSync (pc : Nat) (r : Report) : Option Report := do
  guard r.back.isEmpty
  return ⟨[],some (.sync pc (← r.out)),r.cost,r.sites⟩

theorem sync_sound {S u again goal pc a b} (hp : pushSync pc a = some b)
    (hf : Report.fits S u again goal b) :
    ∃ tail, goal = pc :: tail ∧ a.fits S u again tail := by
  simp [pushSync,guard,Option.bind_eq_some_iff] at hp
  obtain ⟨ha,s,hs,rfl⟩ := hp
  exact ⟨s.eval u again.turn,hf.2.1 _ rfl,by simpa [Report.fits,ha,hs] using hf.2.2⟩

/-- Each proof-search step owns one ghost snapshot. A loop rebinds its
    snapshot on every iteration, leaving all enclosing snapshots intact. -/
structure Loop where
  pc : Nat
  id : Nat
  counter : PtxReg
  vector : Bool
  keep : List PtxReg
  saved : Symbols
  /-- A step fixed by the launch. The counter then keeps its entry value
      modulo this step, which tells the counters of two lanes apart. -/
  modulus : Option Term := none
  /-- All lanes have the same counter in every round, so the body may
      synchronize. -/
  turn : Bool := false

def PtxInsn.syncs : PtxInsn → Bool
  | .barrier | .warp .. | .mma .. | .ldmatrix .. => true
  | _ => false

def writes : PtxInsn → List PtxReg
  | .param _ d _ | .alu _ _ d _ | .cvt _ _ _ d _ | .setp _ _ d _ _ | .warp _ d _ | .atom _ d _ _ => [d]
  | .unpack x y _ => [x,y]
  | .mem false _ _ _ ds | .ldmatrix ds _ | .mma _ ds _ _ _ => ds
  | _ => []

/-- Mark on enqueue so even a cyclic graph takes at most one visit per PC. -/
private def reachable (edges : Array (List Nat)) (start : Nat) : Array Bool := Id.run do
  let mut seen := (Array.replicate edges.size false).set! start true
  let mut todo := [start]
  for _ in [:edges.size] do
    let pc :: rest := todo | break
    todo := rest
    for dest in edges[pc]! do
      unless seen[dest]! do
        seen := seen.set! dest true
        todo := dest :: todo
  return seen

/-- Cut edges into the header before walking from entry. A predecessor
    still reachable without the header is not a backedge source. In
    particular, a late nested block can jump backwards to a for-loop's
    step block without making the step block a loop header. The flag tells
    whether an iteration can synchronize. -/
private def loopWrites (m : PtxModule) (header : Nat) : Option (List PtxReg × Bool) := do
  let mut succ := Array.replicate m.code.size []
  let mut pred := Array.replicate m.code.size []
  -- This is a proposal only. Index labels once per walk instead of
  -- lowering every operand and scanning the module again for each branch.
  let mut targets : Std.HashMap String Nat := {}
  for ins in m.code, pc in [:m.code.size] do
    if let .label name := ins then targets := targets.insert name pc
  for ins in m.code, pc in [:m.code.size] do
    let next := match ins with
      | .bra pred name => targets[name]?.toList ++ (if pred.isSome then [pc+1] else [])
      | .ret | .trap .. => []
      | _ => [pc+1]
    for dest in next do
      if dest ≥ m.code.size then continue
      if dest != header then succ := succ.modify pc (dest :: ·)
      pred := pred.modify dest (pc :: ·)
  if header != 0 then
    let bypass := reachable succ 0
    pred := pred.modify header (·.filter fun src => !bypass[src]!)
  -- Intersect paths from the header with paths returning through a latch.
  let forward := reachable succ header
  guard (pred[header]!.any fun src => forward[src]!)
  let backward := reachable pred header
  let mut dirty := []
  let mut syncs := false
  for pc in [:m.code.size] do
    if forward[pc]! && backward[pc]! then
      dirty := writes m.code[pc]! ++ dirty
      syncs := syncs || m.code[pc]!.syncs
  return (dirty,syncs)

/-- The step of a loop whose every latch adds the same launch constant. -/
private def fixedStep (m : PtxModule) (body : Array PtxInsn) (i : PtxReg) (keep : List PtxReg)
    (s : Symbols) : Option Term := do
  let only := fun r => match m.code.filter (fun op => writes op == [r]) with
    | #[op] => some op
    | _ => none
  let rec origin (fuel : Nat) (r : PtxReg) : PtxReg := match fuel,only r with
    | n+1,some (.alu .mov .u32 _ [.reg from_]) => origin n from_
    | _,_ => r
  let steps := body.filterMap fun op => do
    let .alu .mov _ d [.reg next] := op | none
    guard (d == i)
    let .alu .addOp .u32 _ [.reg j,step] ← only (origin 4 next) | none
    guard (j == i)
    return step
  let step ← steps[0]?
  guard (steps.all (· == step))
  let M ← match step with
    | .imm n => some (.num n)
    | .reg r =>
      if keep.contains r then some (s r) else match only r with
      | some (.alu .mov .u32 _ [.imm n]) => some (.num n)
      | some (.cvt .plain .u32 .u64 _ (.reg w)) => match only w with
        | some (.alu .mov .u64 _ [.imm n]) => some (.num (n % 2^32))
        | _ => none
      | _ => none
    | _ => none
  guard M.const
  return M

/-- Discovery is only a heuristic. Both the incoming and returning edges
    are checked, even when the apparent write set is incomplete. -/
private def loopPlan (m : PtxModule) (pc : Nat) : Option (Nat → Symbols → Loop) := do
  let .label label ← m.code[pc]? | none
  let body := m.code.extract pc m.code.size
  guard (body.contains (.bra none label))
  -- Only the header's own guard can identify the induction variable.
  let test ← body.findIdx? (· matches .setp .. | .bra .. | .trap .. | .ret)
  let .setp cmp _ _ (.reg lhs) _ ← body[test]? | none
  let ops := body.extract 0 test
  let vector := cmp == .le
  let i ← if vector then do
      let .alu .addOp .u32 _ [.reg i,_] ← ops.find? (fun op => writes op == [lhs]) | none
      pure i
    else match ops.find? (fun op => writes op == [lhs]) with
      | some (.cvt .plain .u64 .u32 _ (.reg i)) => some i
      | _ => some lhs
  let (dirty,syncs) ← loopWrites m pc
  let dirty := Std.HashSet.ofList dirty
  let clean := (m.regs.flatMap Prod.snd).filter (!dirty.contains ·)
  return fun id s =>
    let keep := clean.filter fun r => (s r).known
    ⟨pc,id,i,vector,keep,s,fixedStep m body i keep s,syncs && !vector && (s i).uniform⟩

abbrev LoopHints := Array (Option (Thunk (Option (Nat → Symbols → Loop))))

/-- Cache only the control-flow analysis of each label. Different paths
    still supply their own symbols and must prove entry and every backedge. -/
def loopHints (m : PtxModule) : LoopHints :=
  m.code.mapIdx fun pc insn =>
    if insn matches .label .. then some (Thunk.mk fun _ => loopPlan m pc) else none

def suggest (plans : LoopHints) (pc id : Nat) (s : Symbols) : Option Loop := do
  let some t ← plans[pc]? | none
  return (← t.get) id s

def Loop.index (l : Loop) : Term :=
  .low (if l.turn then .round l.pc else if l.vector then .idx l.id l.counter else .sym l.id l.counter)

def Loop.header (l : Loop) : Symbols :=
  let initial : Symbols := {base := .sym l.id}
  (initial.overwrite l.keep l.saved).put l.counter l.index

def Loop.kept (l : Loop) (s : Symbols) :=
  l.keep.all fun d => (s d).known && s d == l.saved d

def Loop.preserves (l : Loop) (u : Input) (r : Regs) :=
  ∀ d ∈ l.keep, r d = (l.saved d).val u

theorem kept_sound {l : Loop} {u s r} (h : Models u s r) (k : l.kept s) :
    l.preserves u r := by
  intro d hd
  have hk := List.all_eq_true.mp k d hd
  simp only [Bool.and_eq_true,beq_iff_eq] at hk
  rw [h d hk.1,hk.2]

def Loop.inv (l : Loop) (i : Nat) := i < 2^32 ∧ (l.vector → IndexOK i)

def Loop.entryOK (l : Loop) (s : Symbols) :=
  l.kept s && (s l.counter).known && word (s l.counter) &&
    (!l.vector || s l.counter == .low (.bin .shl tidTerm (.num 2))) &&
    s l.counter == l.saved l.counter && l.modulus.all Term.const &&
    (!l.turn || !l.vector && (s l.counter).uniform)

/-- Counter values `i` and `j` agree modulo the step, if it is fixed. -/
def Loop.cong (l : Loop) (u : Input) (i j : Nat) :=
  ∀ M, l.modulus = some M → i % (M.val u % 2^32) = j % (M.val u % 2^32)

def Loop.facts (l : Loop) : Path :=
  match l.modulus with
  | none => []
  | some M => [.bin .eq (.bin .rem32 l.index M) (.bin .rem32 (l.saved l.counter) M)]

theorem entry_sound {l : Loop} {m p u s r} (v : Valid m p u) (hm : Models u s r)
    (ok : l.entryOK s) : l.preserves u r ∧ l.inv (r l.counter) ∧
      r l.counter = (l.saved l.counter).val u ∧ (∀ M, l.modulus = some M → M.const) ∧
      (l.turn → (l.saved l.counter).uniform) := by
  simp only [Loop.entryOK,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hk,hc⟩,hw⟩,hv⟩,he⟩,hM⟩,ht⟩ := ok
  rw [hm _ hc]
  refine ⟨kept_sound hm hk,⟨word_sound u hw,fun h => ?_⟩,by rw [he],fun M h => by simpa [h] using hM,
    fun h => he ▸ (ht.resolve_left (by simp [h])).2⟩
  rw [hv.resolve_left (by simp [h])]
  have := v.tid
  have := v.threads
  simp [IndexOK,tidTerm,Term.val,Term.eval,Bin.eval,Nat.shiftLeft_eq]
  omega

def loopGuard (i : Term) (name : String) : Term :=
  .bin .le (.low (.bin .add32 i (.num 4)))
    (.low (.bin .band (.low (.len name)) (.num 4294967292)))

def Term.ceiling : Term → Nat
  | .num n => n
  | .low .. => 2^32-1
  | _ => 2^64

def stepOK (path : Path) (step : Term) (limit : Nat) : Bool :=
  match step with
  | .num n => 0 < n && n ≤ limit
  | _ => positive path step && path.any fun t => match t with
      | .bin .le x (.num n) => x == step && n ≤ limit
      | _ => false

theorem step_sound {u path step limit} (h : Holds u path) (ok : stepOK path step limit) :
    0 < step.val u ∧ step.val u ≤ limit := by
  unfold stepOK at ok
  split at ok
  · simpa [Term.val,Term.eval] using ok
  · simp only [Bool.and_eq_true,List.any_eq_true] at ok
    obtain ⟨pos,t,ht,hb⟩ := ok
    split at hb <;> try contradiction
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hb
    obtain ⟨rfl,hn⟩ := hb
    exact ⟨positive_sound h pos, Nat.le_trans (test_true (h _ ht)) hn⟩

/-- A grid-stride product can itself wrap to zero. Require strict
    positivity independently of the runtime headroom comparison. -/
def runtimeStep (path : Path) (bound step : Term) :=
  positive path step && word step &&
    path.contains (.bin .le bound (.bin .sub64 (.num (2^32)) step))

theorem runtimeStep_sound {u path bound step} (h : Holds u path) (ok : runtimeStep path bound step) :
    0 < step.val u ∧ bound.val u + step.val u ≤ 2^32 := by
  simp only [runtimeStep,Bool.and_eq_true,List.contains_iff_mem] at ok
  obtain ⟨⟨hp,hw⟩,hh⟩ := ok
  refine ⟨positive_sound h hp,?_⟩
  have := word_sound u hw
  have hb := h _ hh
  simp only [Term.val,Term.eval,Bin.eval] at this hb ⊢
  have := test_true hb
  omega

/-- A dominating comparison on a runtime limit is a bound on every
    iteration that still uses that symbolic value. A fresh loop snapshot
    cannot inherit a comparison about an overwritten register. -/
def strideOK (p : PtxPolicy) (path : Path) (i step : Term) :=
  (p.buffers.any fun b =>
    (path.contains (.bin .lt i (.len b.name)) || path.contains (.bin .lt i (.low (.len b.name)))) &&
    stepOK path step (2^32 - b.maxCount)) ||
  path.any fun t => match t with
    | .bin .lt j bound => i == j && (stepOK path step (2^32 - bound.ceiling) ||
        runtimeStep path bound step ||
        (factual path bound).any fun n => stepOK path step (2^32 - n))
    | _ => false

theorem stride_sound {m p u path i step} (v : Valid m p u) (h : Holds u path)
    (ok : strideOK p path i step) :
    0 < step.val u ∧ i.val u + step.val u < 2^32 := by
  simp only [strideOK,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem] at ok
  rcases ok with ⟨b,hb,hg,hs⟩ | ⟨t,ht,hg⟩
  · obtain ⟨pos,le⟩ := step_sound h hs
    obtain ⟨_,_,_,_,_,_,hl⟩ := buffer_facts v hb
    rcases hg with hg|hg <;> have hh := h _ hg <;>
      simp only [Term.val,Term.eval,Bin.eval] at hh ⊢ le pos <;> have := test_true hh <;> omega
  · split at hg <;> try contradiction
    rename_i j bound
    simp only [Bool.and_eq_true,beq_iff_eq] at hg
    obtain ⟨rfl,hs⟩ := hg
    have lt : i.val u < bound.val u := test_true (h _ ht)
    rcases Bool.or_eq_true_iff.mp hs with hs|hs
    case inr =>
      obtain ⟨n,hn,ok⟩ := (Option.any_eq_true ..).mp hs
      have := factual_sound h bound n hn
      have := step_sound h ok
      omega
    rcases Bool.or_eq_true_iff.mp hs with hs|hs
    case inr =>
      have := runtimeStep_sound h hs
      omega
    obtain ⟨pos,le⟩ := step_sound h hs
    unfold Term.ceiling at le
    split at le <;> simp [Term.val,Term.eval] at lt <;> unfold Term.val at * <;> omega

def Loop.backOK (l : Loop) (p : PtxPolicy) (path : Path) (s : Symbols) :=
  l.kept s && (s l.counter).known && word (s l.counter) && (!l.turn || (s l.counter).uniform && !l.vector) &&
    match narrow (s l.counter) with
    | .low (.bin .add32 i step) => i == l.index && l.modulus.all (· == step) &&
      if l.vector then
        match step with
        | .num n => 0 < n && n % 4 == 0 &&
          p.buffers.any fun b => b.maxCount + n < 2^32 && path.contains (loopGuard i b.name)
        | _ => false
      else strideOK p path i step
    | _ => false

theorem back_sound {l : Loop} {m p u path s r} (v : Valid m p u) (hm : Models u s r)
    (h : Holds u path) (ok : l.backOK p path s) :
    l.preserves u r ∧ l.index.val u < r l.counter ∧ l.inv (r l.counter) ∧
      l.cong u (r l.counter) (l.index.val u) ∧
      (l.turn → (s l.counter).val (common u) = r l.counter) := by
  simp only [Loop.backOK,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨hk,hc⟩,hw⟩,ht⟩,ok⟩ := ok
  have shared (h : l.turn) : (s l.counter).val (common u) = r l.counter := by
    rw [hm _ hc]
    exact uniform_val (by simpa [h] using ht : _ ∧ _).1 u
  have flat (h : l.vector) : l.turn = false := by cases e : l.turn <;> simp_all
  refine ⟨kept_sound hm hk,?_⟩
  suffices l.index.val u < r l.counter ∧ l.inv (r l.counter) ∧
      l.cong u (r l.counter) (l.index.val u) from ⟨this.1,this.2.1,this.2.2,shared⟩
  rw [hm _ hc,← Nat.mod_eq_of_lt (word_sound u hw),← narrow_val]
  split at ok <;> try contradiction
  rename_i i step he
  rw [he]
  obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨eq,mod⟩ := Bool.and_eq_true_iff.mp eq
  have eq' := beq_iff_eq.mp eq
  subst i
  have same (small : l.index.val u + step.val u < 2^32) :
      l.cong u ((Term.low (.bin .add32 l.index step)).val u) (l.index.val u) := by
    intro M hM
    have : M = step := by simpa [hM] using mod
    subst M
    have e : (Term.low (.bin .add32 l.index step)).val u = l.index.val u + step.val u := by
      simp only [Term.val,Term.eval,Bin.eval] at small ⊢
      omega
    rw [e,Nat.mod_eq_of_lt (show step.val u < 2^32 by omega),Nat.add_mod_right]
  split at ok
  · rename_i vec
    split at ok <;> try contradiction
    simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true,
      decide_eq_true_eq,List.contains_iff_mem] at ok
    obtain ⟨⟨pos,align⟩,b,hb,hmax,hg⟩ := ok
    obtain ⟨_,_,_,_,_,_,hl⟩ := buffer_facts v hb
    have hh := h _ hg
    simp [loopGuard,Loop.index,vec,flat vec,Term.val,Term.eval,Bin.eval] at hh
    have mask := @Nat.and_le_left ((u.launch.buf b.name).count % 4294967296) 4294967292
    refine and_assoc.mp ⟨?_,same (by simp [Loop.index,vec,flat vec,Term.val,Term.eval]; omega)⟩
    simp [Loop.inv,IndexOK,Loop.index,vec,flat vec,Term.val,Term.eval,Bin.eval]
    omega
  · rename_i vec
    have hs := stride_sound v h ok
    refine and_assoc.mp ⟨?_,same hs.2⟩
    simp [Loop.inv,vec,Term.val,Term.eval,Bin.eval] at hs ⊢
    omega

/-- Limit expression expansion. Long dependency chains can always be
    summarized by an opaque result. This loses information, never safety. -/
def Term.spend : Term → Nat → Option Nat
  | _, 0 => none
  | .tri _ a b c, n+1 => ((a.spend n).bind b.spend).bind c.spend
  | .bin _ a b, n+1 => (a.spend n).bind b.spend
  | .low a, n+1 | .ro _ a, n+1 => a.spend n
  | _, n+1 => some n

def record (n : Nat) (s : Symbols) (d : PtxReg) (x : Term) : Term :=
  let t := substTerm s x
  if (t.spend 256).isSome && t.known then t
  else .sym n d

def fresh (n : Nat) (s : Symbols) (ds : List PtxReg) : Symbols :=
  s.overwrite ds (.sym n)

/-- Words read from memory stay recognizable: an index built from them
    depends on data that no launch condition describes. -/
def loaded (n : Nat) (s : Symbols) (ds : List PtxReg) : Symbols :=
  s.overwrite ds (.load n)

open Core (AccessKind AccessSpace)

/-- Only bar.sync advances the workgroup epoch. In particular neither
    ldmatrix nor the warp rendezvous performed by mma is a memory fence. -/
def barrier (m : PtxModule) (pc : Nat) := m.code[pc]? == some .barrier

def epochEdges (m : PtxModule) (pc : Nat) : List Nat :=
  match fetch m pc with
  | .ret | .fault => []
  | .jump dest => [dest]
  | .branch _ yes no => [yes,no]
  | .sync _ => if barrier m pc then [] else [pc+1]
  | _ => [pc+1]

def labelAt (labels : Array Nat) (pc : Nat) := labels[pc]?.getD 0

/-- Give consecutive epochs increasing labels, then identify labels linked by
    a non-barrier edge. Split also after a jump without fallthrough.
    In particular the suffix and prefix of a loop share
    a label across its backedge. This construction is only a heuristic. -/
def proposeEpochs (m : PtxModule) : Array Nat := Id.run do
  if m.shared.isEmpty then return #[]
  let mut labels := #[0]
  let mut epoch := 0
  for pc in [:m.code.size] do
    if !(epochEdges m pc).contains (pc+1) then epoch := epoch + 1
    labels := labels.push epoch
  for pc in [:m.code.size] do
    for dst in epochEdges m pc do
      let a := labelAt labels pc
      let b := labelAt labels dst
      if a != b then labels := labels.map fun x => if x == b then a else x
  return labels

def epochTable (m : PtxModule) : Array Nat :=
  let labels := proposeEpochs m
  if labels.isEmpty then #[] else
  if (List.range m.code.size).all fun pc =>
      (epochEdges m pc).all fun dst => labelAt labels pc == labelAt labels dst
  then labels else #[]

def epoch (m : PtxModule) (pc : Nat) := labelAt (epochTable m) pc

theorem epoch_edge {m pc dst} (edge : dst ∈ epochEdges m pc) :
    epoch m pc = epoch m dst := by
  have lt : pc < m.code.size := by
    apply Classical.byContradiction
    intro h
    simp [epochEdges,fetch,Array.getElem?_eq_none (Nat.le_of_not_gt h)] at edge
  unfold epoch epochTable
  dsimp only
  split <;> try simp [labelAt]
  split
  · rename_i ok
    exact ok pc lt dst edge
  · simp

/-- Defaults allow the diagnostic traversal (which lacks a policy at this
    call site) to conservatively include reads. The prover passes both. -/
def storeSites (pc : Nat) (path : Path) (_sp : Space) (t : PtxType) (w : Bool)
    (addr : Term) (p : Option PtxPolicy := none) (phase : Nat := 0) : List Site :=
  match addr with
  | .bin .add64 (.base name) x =>
    if w || p.all (fun policy => policy.buffers.any (fun b => b.name == name && b.writable))
    then [⟨pc,.global name,.ofWrite w,x,t.bytes,path⟩] else []
  | .bin .add64 (.shared name) x => [⟨pc,.shared name phase,.ofWrite w,x,t.bytes,path⟩]
  | _ => []

def Report.log (r : Report) (new : List Site) : Report := {r with sites := new ++ r.sites}

/-- Count only CTA barriers. In the refined traversal, the counter of
    the single active loop equals the barrier count at its header. -/
structure Clock where
  enabled : Bool := false
  header : Option Nat := none
  ticks : Nat := 0

def clock (enabled : Bool) (lp : List Loop) (ticks : Nat) : Clock :=
  ⟨enabled,lp.head?.map Loop.pc,ticks⟩

def Clock.count (c : Clock) (u : Input) : Option Nat :=
  if c.enabled then some ((c.header.map u.rounds).getD 0 % 2^32 + c.ticks) else none

def phaseKey (phase : Nat) : Option Nat → Nat
  | none => phase
  | some n => 2 * phase + n % 2

/-- Specialize only the low bit. Other uses of the round, including
    path guards, keep their full value. -/
def Clock.env (c : Clock) (bit : Nat) : Env :=
  match c.header with
  | none => []
  | some pc => [(.bin .band (.low (.round pc)) (.num 1), (bit + c.ticks) % 2)]

/-- A read after the barrier in round i shares an epoch with the
    writes before the barrier in round i+1. For each epoch parity,
    specialize their offsets to opposite round bits and let the usual
    race checker compare the complete byte ranges, including masks. -/
def Clock.sites (c : Clock) (pc : Nat) (path : Path) (sp : Space) (t : PtxType)
    (w : Bool) (addr : Term) (p : PtxPolicy) (phase : Nat) : List Site :=
  if c.enabled then
    match addr with
    | .bin .add64 (.shared name) x =>
      [0,1].map fun bit => ⟨pc,.shared name (2 * phase + bit),.ofWrite w,
        plug (c.env bit) x,t.bytes,path⟩
    | _ => storeSites pc path sp t w addr (some p) phase
  else storeSites pc path sp t w addr (some p) phase

def Clock.entry (c : Clock) (l : Loop) :=
  !c.enabled || c.header.isNone && c.ticks == 0 && l.turn && l.saved l.counter == .num 0

def Clock.back (c : Clock) (l : Loop) (s : Symbols) :=
  !c.enabled || c.header == some l.pc && c.ticks == 1 && l.turn &&
    narrow (s l.counter) == .low (.bin .add32 l.index (.num 1))

/-- A failed schedule merge can benefit from coherence only if it
    unwinds past a read the coherent transfer could actually preserve. -/
inductive Refusal where
  | ordinary | divergence | retry | clock
  deriving DecidableEq, Repr

abbrev Verdict := Except Refusal Report
abbrev Checker := Nat → Nat → Symbols → Path → List Loop → Verdict

def result (r : Option Report) (why : Refusal) : Verdict :=
  match r with
  | some a => .ok a
  | none => .error why

def onRead (candidate : Unit → Bool) : Verdict → Verdict
  | .error .divergence => if candidate () then .error .retry else .error .divergence
  | r => r

def uniformSource (p : PtxPolicy) (name : String) (off : Term) :=
  off.uniform && p.buffers.any (fun b => b.name == name && !b.writable)

def candidateRead (p : PtxPolicy) (w : Bool) (sp : Space) (t : PtxType)
    (ds : List PtxReg) (addr : Term) : Bool :=
  match w,sp,t,ds,addr with
  | false,.global,.u32,[_],.bin .add64 (.base name) off =>
    uniformSource p name off
  | _,_,_,_,_ => false

def tick (m : PtxModule) (pc ticks : Nat) := if barrier m pc then ticks+1 else ticks

/-- A false conjunction does not imply either particular conjunct is false.
    Test the whole word against zero so `assume false` records that equality
    even when it cannot split the predicate into individual facts. -/
def branchTest (x : Term) : Term :=
  match x with
  | .bin .band .. => .bin .ne x (.num 0)
  | _ => x

@[simp] theorem branchTest_zero (x : Term) (u : Input) :
    (branchTest x).val u = 0 ↔ x.val u = 0 := by
  unfold branchTest
  split
  · simp [Term.val,Term.eval,Bin.eval]; grind
  · rfl

/-- Feed a proved bound on a lane permutation to the existing memory
    checker. Only a shared word index can acquire this extra guard. -/
def accessPath (m : PtxModule) (path : Path) : Term → Path
  | .bin .add64 (.shared _) off =>
    match elementAt 4 off with
    | some (.low (.bin .xor32 x y),_) =>
      match upper m path x,upper m path y with
      | some a,some b =>
        .bin .lt (.low (.bin .xor32 x y)) (.num (Core.RaceFree.xorLimit a b)) :: path
      | _,_ => path
    | _ => path
  | _ => path

theorem accessPath_sound {m p u path} (v : Valid m p u) (h : Holds u path) (addr) :
    Holds u (accessPath m path addr) := by
  unfold accessPath
  split <;> try exact h
  split <;> try exact h
  rename_i x y c _
  split <;> try exact h
  rename_i a b ex ey
  have lt := Core.RaceFree.xorLimit_sound (upper_sound v h x a ex) (upper_sound v h y b ey)
  apply h.cons
  simp only [Term.val,Term.eval,Bin.eval] at lt ⊢
  simp; omega

/-- Propose a common successor for two short straight-line arms. No trust
    in reachability or label order: arm checks actual instructions all the
    way to that PC. Follow the short-circuit edge to find a candidate. -/
def straight (m : PtxModule) : Nat → Nat → List Nat
  | 0, pc => [pc]
  | n+1, pc => pc :: match fetch m pc with
    | .branch _ _ skip => straight m n skip
    | .jump dst => straight m n dst
    | .assign .. | .forget .. | .mem .. => straight m n (pc+1)
    | _ => []

structure Arm where
  changed : List PtxReg
  sites : List Site := []
  memory : Bool := false
  candidate : Bool := false

/-- An arm has no intermediate ghost allocations. Unknown values (including
    loads) are forgotten until the fresh snapshot at the join. -/
def arm (m : PtxModule) (p : PtxPolicy) (labels : Array Nat) (stop : Nat) (c : Clock) :
    Nat → Path → Bool → Nat → Symbols → List PtxReg → Option Arm
  | 0, _, _, pc, _, changed => if pc = stop then some {changed} else none
  | n+1, path, nested, pc, s, changed =>
    if pc = stop then some {changed} else
    match fetch m pc with
    | .jump dst => arm m p labels stop c n path nested dst s changed
    | .branch d yes no => do
      -- A short-circuit bounds check adds one more fork. Limit the
      -- lookahead to this fork so speculative checking stays bounded.
      guard (nested && (s d).known)
      let a ← arm m p labels stop c n (assume true (s d) path) false yes s changed
      let b ← arm m p labels stop c n (assume false (branchTest (s d)) path) false no s changed
      return ⟨a.changed ++ b.changed, a.sites ++ b.sites, a.memory || b.memory, a.candidate || b.candidate⟩
    | .assign d x =>
      let t := substTerm s x
      if (t.spend 256).isSome then arm m p labels stop c n path nested (pc+1) (s.put d t) (d :: changed) else none
    | .forget ds => arm m p labels stop c n path nested (pc+1) (s.overwrite ds fun _ => .top) (ds ++ changed)
    | .mem w sp t a ds => do
      let facts := accessPath m path (s a)
      guard (memoryOK m p facts sp t w (s a))
      let result ← arm m p labels stop c n path nested (pc+1) (s.overwrite ds fun _ => .top) (ds ++ changed)
      let log := c.sites pc facts sp t w (s a) p (labelAt labels pc)
      return {result with
        memory := true
        sites := log ++ result.sites
        candidate := result.candidate || candidateRead p w sp t ds (s a)}
    | _ => none

def diamond (m : PtxModule) (p : PtxPolicy) (labels : Array Nat)
    (s : Symbols) (path : Path) (test : Term) (yes no : Nat) (c : Clock := {}) : Option (Nat × Arm × Arm) := do
  let right := straight m 32 no
  let stop ← (straight m 32 yes).find? right.contains
  -- Long unrolled store sequences are common behind a single bounds
  -- check. Search only 32 PCs for the join, then allow 256 in each arm.
  let a ← arm m p labels stop c 256 (assume true test path) true yes s []
  let b ← arm m p labels stop c 256 (assume false (branchTest test) path) true no s []
  -- Keep scalar-only diamonds path sensitive (e.g. a scalar selects a
  -- completely different store layout). Merge guarded memory operations.
  guard (a.memory || b.memory)
  return (stop,a,b)

/-- Only destinations of the two arms lose their prior expression.
    One fresh snapshot covers both the value and its load provenance. -/
def joinRegs (n : Nat) (s : Symbols) (a b : Arm) : Symbols :=
  loaded n s (a.changed ++ b.changed)

def Term.literal : Term → Bool
  | .num .. => true
  | .low x => x.literal
  | .bin _ x y => x.literal && y.literal
  | .tri _ x y z => x.literal && y.literal && z.literal
  | _ => false

theorem literal_val {t : Term} (h : t.literal) (u v : Input) : t.val u = t.val v := by
  unfold Term.val
  induction t <;> simp_all [Term.literal,Term.eval]

def Term.literalValue (t : Term) :=
  t.val ⟨⟨0,[],fun _ => 0,fun _ => 0⟩,0,0,fun _ _ => 0,fun _ => 0⟩

/-- Only the coherent pass may read the immutable image. Literal offsets
    remain launch constants for the static layout proofs. Other uniform
    addresses can vary by CTA or by iteration of a synchronized loop. -/
def afterMemory (ro : Bool) (p : PtxPolicy) (n : Nat) (s : Symbols) (w : Bool)
    (sp : Space) (t : PtxType) (a : PtxReg) (ds : List PtxReg) : Symbols :=
  if ro then
    match w,sp,t,ds,s a with
    | false,.global,.u32,[d],.bin .add64 (.base name) off =>
      if uniformSource p name off then
        s.put d (if off.literal then .scalar (roKey name off.literalValue) else .ro name (s a))
      else loaded n s ds
    | _,_,_,_,_ => loaded n s ds
  else loaded n s ds

-- Inlining exposes tail calls to checkWith. A long straight-line run
-- otherwise consumes one native stack frame per instruction.
@[inline] def inspect (m : PtxModule) (p : PtxPolicy) (labels : Array Nat) (ro splitPhase : Bool) (n budget : Nat) (go : Nat → Checker)
    (ticks pc : Nat) (s : Symbols) (path : Path) (lp : List Loop) : Act → Verdict
  | .fault => .error .ordinary
  | .ret => .ok ⟨[],some .done,0,[]⟩
  | .assign d x => go budget ticks (pc+1) (s.put d (record n s d x)) path lp
  | .forget ds => go budget ticks (pc+1) (fresh n s ds) path lp
  | .jump dest => go budget ticks dest s path lp
  | .branch d yes no =>
    if !(s d).known then .error .ordinary else
    -- Inlined tile selectors often compare two constants. A literal test
    -- has just one successor and consumes fuel like an unconditional jump.
    if (s d).literal then go budget ticks (if (s d).literalValue ≠ 0 then yes else no) s path lp else
    -- A diamond forgets the destinations of both arms. In coherent
    -- mode follow uniform guards separately so a guarded read survives.
    match (if ro && (s d).uniform then none else diamond m p labels s path (s d) yes no (clock splitPhase lp ticks)) with
    | some (stop,a,b) =>
      let joined := joinRegs n s a b
      onRead (fun _ => (s d).uniform && (a.candidate || b.candidate)) <|
        (go (budget-1) ticks stop joined path lp).map fun tail =>
          {(tail.log (a.sites ++ b.sites)) with cost := tail.cost + 1}
    | none => do
      let a ← go (budget-1) ticks yes s (assume true (s d) path) lp
      let b ← go (budget-1-a.cost) ticks no s (assume false (branchTest (s d)) path) lp
      result (merge (s d) a b) .divergence
  | .sync ds => do
    result (pushSync pc (← go budget (tick m pc ticks) (pc+1) (fresh n s ds) path lp)) .divergence
  | .gather a ds => do
    if !memoryOK m p path .shared .v4_u32 false (s a) then throw .ordinary
    let tail ← result (pushSync pc (← go budget (tick m pc ticks) (pc+1) (loaded n s ds) path lp)) .divergence
    return tail.log ((clock splitPhase lp ticks).sites pc path .shared .v4_u32 false (s a) p (labelAt labels pc))
  | .mem w sp t a ds =>
    if memoryOK m p (accessPath m path (s a)) sp t w (s a) then
      onRead (fun _ => candidateRead p w sp t ds (s a)) <|
        (go budget ticks (pc+1) (afterMemory ro p n s w sp t a ds) path lp).map fun tail =>
          tail.log ((clock splitPhase lp ticks).sites pc (accessPath m path (s a)) sp t w (s a) p
            (labelAt labels pc))
    else .error .ordinary
  | .atomic _ d a _ _ =>
    if memoryOK m p path .global .u32 true (s a) then
      go budget ticks (pc+1) (loaded n s [d]) path lp
    else .error .ordinary
  | .divide t d x y rem =>
    if divOK path t (substTerm s y) then
      let next := if t == .u32 then s.put d (record n s d (.bin (if rem then .rem32 else .div32) x y))
        else fresh n s [d]
      go budget ticks (pc+1) next path lp
    else .error .ordinary

/-- What a backedge contributes to the schedule. -/
def Loop.returned (l : Loop) (s : Symbols) : Report :=
  if l.turn then ⟨[],some (.back l.pc (s l.counter)),0,[]⟩ else ⟨[l.id],none,0,[]⟩

def closeLoop (l : Loop) (r : Report) : Option Report :=
  if l.turn then do
    guard r.back.isEmpty
    return {r with out := some (.loop l.pc (l.saved l.counter) (← r.out))}
  else some {r with back := r.back.filter (· != l.id)}

structure CheckContext where
  m : PtxModule
  p : PtxPolicy
  labels : Array Nat
  ro : Bool
  splitPhase : Bool
  hints : LoopHints

def checkWith (ctx : CheckContext) : Nat → Nat → Checker
  | 0, _ => fun _ _ _ _ _ => .error .ordinary
  | n+1, budget => fun ticks pc s path lp =>
    let m := ctx.m
    let p := ctx.p
    let splitPhase := ctx.splitPhase
    let go := checkWith ctx n
    if budget == 0 then .error .ordinary else
    if let some l := lp.find? (·.pc == pc) then
      if !l.backOK p path s then .error .ordinary else
      if (clock splitPhase lp ticks).back l s then .ok (l.returned s) else .error .clock
    else if let some l := suggest ctx.hints pc n s then
      match fetch m pc with
      | .jump dest =>
        if l.pc == pc && l.id == n && l.entryOK s then
          if (clock splitPhase lp ticks).entry l then do
            result (closeLoop l (← go budget 0 dest l.header (l.facts ++ path) (l :: lp))) .divergence
          else .error .clock
        else .error .ordinary
      | _ => .error .ordinary
    else inspect m p ctx.labels ctx.ro splitPhase n budget go ticks pc s path lp (fetch m pc)

/-- Total branch visits, debited across both successors. -/
def branchBudget := 4096

def runCheck (m : PtxModule) (p : PtxPolicy) (ro splitPhase : Bool) :=
  checkWith ⟨m,p,epochTable m,ro,splitPhase,loopHints m⟩ (m.code.size + 1) branchBudget 0 0 {base := fun _ => .top} [] []

/-- Only a hint. A failed clock invariant falls back to the ordinary
    conservative epoch labels. -/
def tryClock (m : PtxModule) :=
  !m.shared.isEmpty && m.code.count .barrier == 1 && m.code.any (· matches .bra none ..)

def traversal (m : PtxModule) (p : PtxPolicy) (ro : Bool) : Verdict :=
  if tryClock m then
    match runCheck m p ro true with
    | .error .clock => runCheck m p ro false
    | r => r
  else runCheck m p ro false

def needsCoherence (m : PtxModule) (p : PtxPolicy) :=
  match traversal m p false with
  | .error .retry => true
  | _ => false

def chosen (m : PtxModule) (p : PtxPolicy) : Verdict :=
  match traversal m p false with
  | .error .retry => traversal m p true
  | r => r

def explore (m : PtxModule) (p : PtxPolicy) : Option Report := do
  guard (structureOK m p)
  let report ← (chosen m p).toOption
  guard report.back.isEmpty
  return report

def analyze (m : PtxModule) (p : PtxPolicy) : Option Schedule := (explore m p).bind (·.out)

end MallowCert.Ptx
