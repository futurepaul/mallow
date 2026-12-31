import Std

/-! Linux x86-64 seccomp, for the classic BPF subset used by the policy compiler.
    Instruction offsets are in units of sock_filter, data offsets in bytes. -/
namespace MallowCert.Core.SeccompBpf

structure SeccompData where
  nr : UInt32
  arch : UInt32
  ip : UInt64
  args : Fin 6 → UInt64

def high (v : UInt64) : UInt32 := (v >>> 32).toUInt32

def loadSeccompWord (ctx : SeccompData) (off : UInt32) : Option UInt32 :=
  let n := off.toNat
  if n == 0 then some ctx.nr
  else if n == 4 then some ctx.arch
  else if n == 8 then some ctx.ip.toUInt32
  else if n == 12 then some (high ctx.ip)
  else
    let i := (n - 16) / 8
    if h : i < 6 then
      let v := ctx.args ⟨i, h⟩
      if n == 16 + 8*i then some v.toUInt32
      else if n == 20 + 8*i then some (high v)
      else none
    else none

structure SockFilter where
  code : UInt16
  jt : UInt8
  jf : UInt8
  k : UInt32

def SockFilter.bytes (s : SockFilter) : List UInt8 :=
  [s.code.toUInt8, (s.code >>> 8).toUInt8, s.jt, s.jf,
   s.k.toUInt8, (s.k >>> 8).toUInt8, (s.k >>> 16).toUInt8, (s.k >>> 24).toUInt8]

def LD_W_ABS : UInt16 := 0x20
def JEQ : UInt16 := 0x15
def JGE : UInt16 := 0x35
def JGT : UInt16 := 0x25
def JSET : UInt16 := 0x45
def RET_K : UInt16 := 0x06

def SECCOMP_RET_ALLOW : UInt32 := 0x7fff0000
def EPERM : UInt32 := 0x00050001
def ENOSYS : UInt32 := 0x00050026
def KILL_PROCESS : UInt32 := 0x80000000
def AUDIT_ARCH_X86_64 : UInt32 := 0xc000003e
def X32_BIT : UInt32 := 0x40000000
def BPF_MAXINSNS : Nat := 4096

private def taken (code : UInt16) (a k : UInt32) : Option Bool :=
  if code == JEQ then some (a == k)
  else if code == JGE then some (a >= k)
  else if code == JGT then some (a > k)
  else if code == JSET then some (a &&& k != 0)
  else none

/-- The remaining suffix represents the PC. Fetching from the empty suffix fails,
    including after a fall through or a jump to or past the end. -/
private def run (ctx : SeccompData) : Nat → List SockFilter → UInt32 → Option UInt32
  | 0, _, _ | _, [], _ => none
  | fuel + 1, s :: rest, a =>
    if s.code == RET_K then some s.k
    else if s.code == LD_W_ABS then
      match loadSeccompWord ctx s.k with
      | some v => run ctx fuel rest v
      | none => none
    else
      match taken s.code a s.k with
      | some b => run ctx fuel (rest.drop (if b then s.jt else s.jf).toNat) a
      | none => none

def evalBpf (prog : Array SockFilter) (ctx : SeccompData) : Option UInt32 :=
  run ctx prog.size prog.toList 0

inductive ArgPred where
  | eq32 (arg : Fin 6) (val : UInt32)
  | eq64 (arg : Fin 6) (val : UInt64)
  | hasBits32 (arg : Fin 6) (mask : UInt32)
  | noBits32 (arg : Fin 6) (mask : UInt32)
  | noBits64 (arg : Fin 6) (mask : UInt64)
  | eqSelfPid32 (arg : Fin 6)
  | eqSelfPid64 (arg : Fin 6)
  deriving DecidableEq

def ArgPred.holds (selfPid : UInt32) (ctx : SeccompData) : ArgPred → Bool
  | .eq32 i v => (ctx.args i).toUInt32 == v
  | .eq64 i v => ctx.args i == v
  | .hasBits32 i m => (ctx.args i).toUInt32 &&& m != 0
  | .noBits32 i m => (ctx.args i).toUInt32 &&& m == 0
  | .noBits64 i m => ctx.args i &&& m == 0
  | .eqSelfPid32 i => (ctx.args i).toUInt32 == selfPid
  | .eqSelfPid64 i => ctx.args i == selfPid.toUInt64

structure PolicyRule where
  nr : UInt32
  preds : List ArgPred
  action : UInt32

structure SeccompPolicy where
  arch : UInt32
  denyX32 : Bool
  badArchAction : UInt32
  rules : List PolicyRule
  defaultAction : UInt32

def evalRules (pid : UInt32) (ctx : SeccompData) (fallback : UInt32) : List PolicyRule → UInt32
  | [] => fallback
  | r :: rs =>
    if ctx.nr == r.nr && r.preds.all (ArgPred.holds pid ctx) then r.action
    else evalRules pid ctx fallback rs

def evalPolicy (p : SeccompPolicy) (selfPid : UInt32) (ctx : SeccompData) : UInt32 :=
  if ctx.arch != p.arch then p.badArchAction
  else if p.denyX32 && (ctx.nr &&& X32_BIT != 0) then p.badArchAction
  else evalRules selfPid ctx p.defaultAction p.rules

/-! Each block returns its action if all tests pass. A failed test skips the
    remaining pairs of instructions and that return. Every test loads its word
    afresh, including the number after a failed argument test. -/
inductive Word where
  | nr | arch | lo (i : Fin 6) | hi (i : Fin 6)

def Word.offset : Word → UInt32
  | .nr => 0
  | .arch => 4
  | .lo i => (16 + 8*i.val).toUInt32
  | .hi i => (20 + 8*i.val).toUInt32

private def Word.read (ctx : SeccompData) : Word → UInt32
  | .nr => ctx.nr
  | .arch => ctx.arch
  | .lo i => (ctx.args i).toUInt32
  | .hi i => high (ctx.args i)

private theorem Word.load (ctx : SeccompData) (w : Word) :
    loadSeccompWord ctx w.offset = some (w.read ctx) := by
  cases w with
  | nr | arch => rfl
  | lo i | hi i =>
    obtain ⟨n, hn⟩ := i
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases this with h|h|h|h|h|h <;> subst n <;> simp [loadSeccompWord, Word.read, Word.offset]

inductive Cond where
  | eq | ne | set | clear

structure Test where
  word : Word
  cond : Cond
  k : UInt32

def Test.jump (t : Test) (skip : UInt8) : SockFilter :=
  match t.cond with
  | .eq => ⟨JEQ, 0, skip, t.k⟩
  | .ne => ⟨JEQ, skip, 0, t.k⟩
  | .set => ⟨JSET, 0, skip, t.k⟩
  | .clear => ⟨JSET, skip, 0, t.k⟩

private def Test.holds (ctx : SeccompData) (t : Test) : Bool :=
  let v := t.word.read ctx
  match t.cond with
  | .eq => v == t.k
  | .ne => v != t.k
  | .set => v &&& t.k != 0
  | .clear => v &&& t.k == 0

def ArgPred.lower (pid : UInt32) : ArgPred → List Test
  | .eq32 i v => [⟨.lo i, .eq, v⟩]
  | .eq64 i v => [⟨.lo i, .eq, v.toUInt32⟩, ⟨.hi i, .eq, high v⟩]
  | .hasBits32 i m => [⟨.lo i, .set, m⟩]
  | .noBits32 i m => [⟨.lo i, .clear, m⟩]
  | .noBits64 i m => [⟨.lo i, .clear, m.toUInt32⟩, ⟨.hi i, .clear, high m⟩]
  | .eqSelfPid32 i => [⟨.lo i, .eq, pid⟩]
  | .eqSelfPid64 i => [⟨.lo i, .eq, pid⟩, ⟨.hi i, .eq, 0⟩]

structure Block where
  tests : List Test
  action : UInt32

def PolicyRule.lower (pid : UInt32) (r : PolicyRule) : Block :=
  ⟨⟨.nr, .eq, r.nr⟩ :: r.preds.flatMap (ArgPred.lower pid), r.action⟩

def blocks (p : SeccompPolicy) (pid : UInt32) : List Block :=
  ⟨[⟨.arch, .ne, p.arch⟩], p.badArchAction⟩ ::
  (if p.denyX32 then [⟨[⟨.nr, .set, X32_BIT⟩], p.badArchAction⟩] else []) ++
  p.rules.map (PolicyRule.lower pid)

def ret (k : UInt32) : SockFilter := ⟨RET_K, 0, 0, k⟩

def emit (action : UInt32) : List Test → List SockFilter
  | [] => [ret action]
  | t :: ts =>
    ⟨LD_W_ABS, 0, 0, t.word.offset⟩ :: t.jump (2 * ts.length + 1).toUInt8 :: emit action ts

def assemble (fallback : UInt32) : List Block → List SockFilter
  | [] => [ret fallback]
  | b :: bs => emit b.action b.tests ++ assemble fallback bs

/-- With 128 tests the longest skip is 2 * 127 + 1 = 255. -/
def maxTests : Nat := 128

def fits (bs : List Block) : Bool := bs.all fun b => b.tests.length ≤ maxTests

def compilePolicy (p : SeccompPolicy) (selfPid : UInt32) : Option (Array SockFilter) :=
  let bs := blocks p selfPid
  let code := assemble p.defaultAction bs
  if fits bs && code.length ≤ BPF_MAXINSNS then some code.toArray else none

private theorem halves (a b : UInt64) :
    (a.toUInt32 = b.toUInt32 ∧ high a = high b) ↔ a = b := by
  simp only [high, ← UInt32.toNat_inj, ← UInt64.toNat_inj, UInt64.toNat_toUInt32,
    UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  change (_ ∧ a.toNat / 4294967296 % 4294967296 = b.toNat / 4294967296 % 4294967296) ↔ _
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  omega

private theorem lower_exact (pid : UInt32) (ctx : SeccompData) (p : ArgPred) :
    (p.lower pid).all (Test.holds ctx) = p.holds pid ctx := by
  apply Bool.eq_iff_iff.mpr
  cases p <;> simp [ArgPred.lower, ArgPred.holds, Test.holds, Word.read]
  · exact halves _ _
  · simpa [high, UInt64.shiftRight_and] using halves (ctx.args _ &&& _) 0
  · rename_i i
    have h : high pid.toUInt64 = 0 := by
      have := pid.toNat_lt
      simp [high, ← UInt32.toNat_inj, Nat.shiftRight_eq_div_pow]
      omega
    simpa [h] using halves (ctx.args i) pid.toUInt64

@[simp] theorem emit_length (action : UInt32) (ts : List Test) :
    (emit action ts).length = 2 * ts.length + 1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [emit, ih]; omega

/-- A skip of n targets PC + 1 + n. Both targets must fit, even for branches
    that no input can take. A load must have a successor and a valid word. -/
def ValidInsn (s : SockFilter) (remaining : Nat) : Prop :=
  s.code = RET_K ∨
  (s.code = LD_W_ABS ∧ 0 < remaining ∧ ∀ ctx, (loadSeccompWord ctx s.k).isSome) ∨
  (s.code ∈ [JEQ, JGE, JGT, JSET] ∧ s.jt.toNat < remaining ∧ s.jf.toNat < remaining)

def WellFormed (code : List SockFilter) : Prop :=
  ∀ pc (h : pc < code.length), ValidInsn code[pc] (code.length - (pc + 1))

private theorem wf_cons {s : SockFilter} {rest : List SockFilter}
    (hs : ValidInsn s rest.length) (hr : WellFormed rest) : WellFormed (s :: rest) := by
  intro pc h
  cases pc with
  | zero => simpa using hs
  | succ i => simpa using hr i (by simpa using h)

private theorem wf_ret (k : UInt32) {rest : List SockFilter} (h : WellFormed rest) :
    WellFormed (ret k :: rest) :=
  wf_cons (.inl rfl) h

private theorem emit_wf (action : UInt32) (ts : List Test) (ht : ts.length ≤ 128)
    {rest : List SockFilter} (hn : 0 < rest.length) (hw : WellFormed rest) :
    WellFormed (emit action ts ++ rest) := by
  induction ts with
  | nil => exact wf_ret action hw
  | cons t ts ih =>
    simp only [List.length_cons] at ht
    simp only [emit, List.cons_append]
    apply wf_cons
    · exact .inr (.inl ⟨rfl, Nat.succ_pos _, fun ctx => by simp [Word.load]⟩)
    apply wf_cons _ (ih (by omega))
    right; right
    obtain ⟨w, c, k⟩ := t
    cases c <;> simp [Test.jump] <;> omega

private theorem assemble_wf (fallback : UInt32) (bs : List Block) (hf : fits bs) :
    0 < (assemble fallback bs).length ∧ WellFormed (assemble fallback bs) := by
  induction bs with
  | nil => exact ⟨by simp [assemble], wf_ret fallback (by simp [WellFormed])⟩
  | cons b bs ih =>
    simp only [fits, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨hn, hw⟩ := ih hf.2
    exact ⟨by simp [assemble]; omega, emit_wf _ _ hf.1 hn hw⟩

/-- The two independent limits are the only reasons to reject a policy.
    For each rule the syscall comparison skips the entire argument body plus RET. -/
theorem compilePolicy_success_iff (p : SeccompPolicy) (pid : UInt32) :
    (compilePolicy p pid).isSome ↔
      (∀ r ∈ p.rules, 2 * (r.preds.flatMap (ArgPred.lower pid)).length + 1 ≤ 255) ∧
      (assemble p.defaultAction (blocks p pid)).length ≤ 4096 := by
  have hf : fits (blocks p pid) ↔
      ∀ r ∈ p.rules, 2 * (r.preds.flatMap (ArgPred.lower pid)).length + 1 ≤ 255 := by
    cases hx : p.denyX32 <;>
      simp [fits, blocks, hx, List.all_map, -List.all_eq_true, maxTests] <;>
      simp [List.all_eq_true, PolicyRule.lower, show ∀ n, n ≤ 127 ↔ 2*n ≤ 254 by intro n; omega]
  simp only [compilePolicy, Option.isSome_ite, Bool.and_eq_true, hf, BPF_MAXINSNS]
  exact and_congr_right' decide_eq_true_iff

private theorem compiled {p : SeccompPolicy} {pid : UInt32} {prog : Array SockFilter}
    (h : compilePolicy p pid = some prog) :
    fits (blocks p pid) ∧ prog.size ≤ BPF_MAXINSNS ∧
      prog.toList = assemble p.defaultAction (blocks p pid) := by
  simp only [compilePolicy] at h
  split at h
  · rename_i hfit
    simp at hfit h
    subst prog
    simp [hfit]
  · contradiction

theorem compilePolicy_wf {p : SeccompPolicy} {selfPid : UInt32} {prog : Array SockFilter}
    (h : compilePolicy p selfPid = some prog) :
    prog.size ≤ 4096 ∧ 0 < prog.size ∧ WellFormed prog.toList := by
  obtain ⟨hf, hs, he⟩ := compiled h
  exact ⟨hs, by simpa [← he] using assemble_wf p.defaultAction _ hf⟩

private theorem run_test (ctx : SeccompData) (t : Test) (skip : UInt8)
    (fuel : Nat) (rest : List SockFilter) (a : UInt32) :
    run ctx (fuel + 2) (⟨LD_W_ABS, 0, 0, t.word.offset⟩ :: t.jump skip :: rest) a =
    run ctx fuel (if t.holds ctx then rest else rest.drop skip.toNat) (t.word.read ctx) := by
  obtain ⟨w, c, k⟩ := t
  cases c <;>
    simp [run, Test.jump, Test.holds, Word.load, taken, LD_W_ABS, RET_K, JEQ, JGT, JGE, JSET] <;>
    split <;> simp_all

private def Returns (ctx : SeccompData) (code : List SockFilter) (v : UInt32) : Prop :=
  ∀ fuel, code.length ≤ fuel → ∀ a, run ctx fuel code a = some v

private theorem emit_exact (ctx : SeccompData) (action : UInt32) (ts : List Test)
    (ht : ts.length ≤ 128) {rest : List SockFilter} {v : UInt32} (hr : Returns ctx rest v) :
    Returns ctx (emit action ts ++ rest) (if ts.all (Test.holds ctx) then action else v) := by
  induction ts with
  | nil =>
    intro fuel hf a
    cases fuel with
    | zero => simp [emit] at hf
    | succ n => rfl
  | cons t ts ih =>
    intro fuel hf a
    simp only [List.length_cons] at ht
    simp only [List.length_append, emit_length, List.length_cons] at hf
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 2 := ⟨fuel - 2, by omega⟩
    simp only [emit, List.cons_append, run_test, List.all_cons]
    by_cases hx : t.holds ctx = true
    · simp only [hx, ite_true, Bool.true_and]
      exact ih (by omega) n (by simp; omega) _
    · have hs : (2 * ts.length + 1).toUInt8.toNat = (emit action ts).length := by simp; omega
      simp only [hx, Bool.false_eq_true, ite_false, Bool.false_and, hs, List.drop_left]
      exact hr n (by omega) _

private def evalBlocks (ctx : SeccompData) (fallback : UInt32) : List Block → UInt32
  | [] => fallback
  | b :: bs => if b.tests.all (Test.holds ctx) then b.action else evalBlocks ctx fallback bs

private theorem assemble_exact (ctx : SeccompData) (fallback : UInt32) (bs : List Block)
    (hf : fits bs) : Returns ctx (assemble fallback bs) (evalBlocks ctx fallback bs) := by
  induction bs with
  | nil =>
    intro fuel hf a
    cases fuel with
    | zero => simp [assemble] at hf
    | succ n => rfl
  | cons b bs ih =>
    simp only [fits, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact emit_exact ctx b.action b.tests hf.1 (ih hf.2)

private theorem blocks_exact (p : SeccompPolicy) (pid : UInt32) (ctx : SeccompData) :
    evalBlocks ctx p.defaultAction (blocks p pid) = evalPolicy p pid ctx := by
  have rules (rs : List PolicyRule) :
      evalBlocks ctx p.defaultAction (rs.map (PolicyRule.lower pid)) =
      evalRules pid ctx p.defaultAction rs := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, evalBlocks, ih, evalRules, PolicyRule.lower, List.all_cons,
        List.all_flatMap, lower_exact, Test.holds, Word.read]
  cases hx : p.denyX32 <;>
    simp [blocks, evalBlocks, Test.holds, Word.read, evalPolicy, rules, hx]

theorem compilePolicy_exact {p : SeccompPolicy} {selfPid : UInt32} {prog : Array SockFilter}
    (h : compilePolicy p selfPid = some prog) (ctx : SeccompData) :
    evalBpf prog ctx = some (evalPolicy p selfPid ctx) := by
  obtain ⟨hf, _, he⟩ := compiled h
  rw [evalBpf, he, ← blocks_exact]
  exact assemble_exact ctx p.defaultAction _ hf _ (by simp [← he]) 0

private theorem evalRules_allow {pid : UInt32} {ctx : SeccompData} {fallback : UInt32}
    {rs : List PolicyRule} (hd : fallback ≠ SECCOMP_RET_ALLOW)
    (ha : evalRules pid ctx fallback rs = SECCOMP_RET_ALLOW) :
    ∃ r ∈ rs, r.nr = ctx.nr ∧ r.action = SECCOMP_RET_ALLOW ∧
      ∀ pr ∈ r.preds, pr.holds pid ctx := by
  induction rs with
  | nil => exact (hd ha).elim
  | cons r rs ih =>
    rw [evalRules] at ha
    split at ha
    · rename_i he
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at he
      exact ⟨r, by simp, he.1.symm, ha, he.2⟩
    · obtain ⟨s, hm, hs⟩ := ih ha
      exact ⟨s, .tail _ hm, hs⟩

theorem compilePolicy_allow_sound {p : SeccompPolicy} {selfPid : UInt32}
    {prog : Array SockFilter} {ctx : SeccompData}
    (hc : compilePolicy p selfPid = some prog)
    (hb : p.badArchAction ≠ SECCOMP_RET_ALLOW) (hd : p.defaultAction ≠ SECCOMP_RET_ALLOW)
    (ha : evalBpf prog ctx = some SECCOMP_RET_ALLOW) :
    ctx.arch = p.arch ∧ (p.denyX32 = true → ctx.nr &&& 0x40000000 = 0) ∧
    ∃ r ∈ p.rules, r.nr = ctx.nr ∧ r.action = SECCOMP_RET_ALLOW ∧
      ∀ pr ∈ r.preds, pr.holds selfPid ctx := by
  rw [compilePolicy_exact hc, Option.some.injEq, evalPolicy] at ha
  split at ha
  · contradiction
  next harch =>
    split at ha
    · contradiction
    next hx =>
      simp at harch hx
      exact ⟨harch, hx, evalRules_allow hd ha⟩

def GuardsExec (r : PolicyRule) : Prop :=
  (r.nr = 9 ∨ r.nr = 10) → r.action = SECCOMP_RET_ALLOW →
    ArgPred.noBits32 2 4 ∈ r.preds ∨ ArgPred.noBits64 2 4 ∈ r.preds

theorem compilePolicy_no_prot_exec {p : SeccompPolicy} {selfPid : UInt32}
    {prog : Array SockFilter} {ctx : SeccompData}
    (hc : compilePolicy p selfPid = some prog)
    (hb : p.badArchAction ≠ SECCOMP_RET_ALLOW) (hd : p.defaultAction ≠ SECCOMP_RET_ALLOW)
    (hg : ∀ r ∈ p.rules, GuardsExec r) (hn : ctx.nr = 9 ∨ ctx.nr = 10)
    (he : (ctx.args 2).toUInt32 &&& 4 ≠ 0) :
    evalBpf prog ctx ≠ some SECCOMP_RET_ALLOW := by
  intro ha
  obtain ⟨_, _, r, hm, hr, hv, hp⟩ := compilePolicy_allow_sound hc hb hd ha
  rcases hg r hm (hr.symm ▸ hn) hv with h|h
  · exact he (beq_iff_eq.mp (hp _ h))
  · have h64 : ctx.args 2 &&& 4 = 0 := beq_iff_eq.mp (hp _ h)
    apply he
    simpa using congrArg UInt64.toUInt32 h64

/-! The 55 rules in mallow-browser's host/edge/confine/confine.mlw, in order.
    Normal mode uses EPERM for unlisted calls. The policy language tests the x32
    bit. The original prologue uses JGE, which also kills invalid numbers with
    bit 31 set and bit 30 clear. Those fall through to EPERM here. -/
private def allow (nr : UInt32) (preds : List ArgPred := []) : PolicyRule :=
  ⟨nr, preds, SECCOMP_RET_ALLOW⟩

def browserPagePolicy : SeccompPolicy where
  arch := AUDIT_ARCH_X86_64
  denyX32 := true
  badArchAction := KILL_PROCESS
  rules := [
    allow 0, allow 1, allow 17, allow 18, allow 19, allow 20, allow 3, allow 5, allow 8,
    allow 44, allow 45, allow 7,
    allow 72 [.eq32 1 1], allow 72 [.eq32 1 2], allow 72 [.eq32 1 3], allow 72 [.eq32 1 4],
    allow 290, allow 285,
    allow 9 [.noBits32 2 4], allow 10 [.noBits32 2 4],
    allow 11, allow 12, allow 25, allow 27, allow 28,
    allow 56 [.hasBits32 0 0x10000], ⟨435, [], ENOSYS⟩,
    allow 202, allow 449, allow 24, allow 186, allow 273, allow 334, allow 324, allow 204,
    allow 157 [.eq32 0 15], allow 157 [.eq32 0 0x53564d41],
    allow 302 [.eq32 0 0, .eq64 2 0],
    allow 228, allow 229, allow 230, allow 35, allow 219,
    allow 13, allow 14, allow 15, allow 131, allow 39, allow 234 [.eqSelfPid32 0],
    allow 60, allow 231, allow 98, allow 99, allow 318, ⟨257, [], EPERM⟩]
  defaultAction := EPERM

def browserPageProgram (pid : UInt32) : Array SockFilter :=
  (assemble browserPagePolicy.defaultAction (blocks browserPagePolicy pid)).toArray

set_option maxRecDepth 4096 in
theorem browserPage_compile (pid : UInt32) :
    compilePolicy browserPagePolicy pid = some (browserPageProgram pid) := by rfl

set_option maxRecDepth 4096 in
theorem browserPage_size (pid : UInt32) : (browserPageProgram pid).size = 198 := by rfl

theorem browserPage_success (pid : UInt32) :
    (compilePolicy browserPagePolicy pid).isSome ∧ (browserPageProgram pid).size ≤ 4096 := by
  simp [browserPage_compile, browserPage_size]

theorem browserPage_exact (pid : UInt32) (ctx : SeccompData) :
    evalBpf (browserPageProgram pid) ctx = some (evalPolicy browserPagePolicy pid ctx) :=
  compilePolicy_exact (browserPage_compile pid) ctx

theorem browserPage_no_prot_exec (pid : UInt32) (ctx : SeccompData)
    (hn : ctx.nr = 9 ∨ ctx.nr = 10) (he : (ctx.args 2).toUInt32 &&& 4 ≠ 0) :
    evalBpf (browserPageProgram pid) ctx ≠ some SECCOMP_RET_ALLOW := by
  apply compilePolicy_no_prot_exec (browserPage_compile pid) (by decide) (by decide) _ hn he
  simp [browserPagePolicy, GuardsExec, allow]

theorem browserPage_bad_arch (pid : UInt32) (ctx : SeccompData)
    (ha : ctx.arch ≠ AUDIT_ARCH_X86_64 ∨ ctx.nr &&& X32_BIT ≠ 0) :
    evalBpf (browserPageProgram pid) ctx = some KILL_PROCESS := by
  rw [browserPage_exact, evalPolicy]
  change ctx.arch ≠ browserPagePolicy.arch ∨ _ at ha
  rcases ha with h | h <;> simp [h, show browserPagePolicy.denyX32 = true from rfl,
    show browserPagePolicy.badArchAction = KILL_PROCESS from rfl]

-- On a native syscall number, reducing the ordered table leaves only that
-- syscall's predicates. The context (including all 384 argument bits) is free.
private theorem browserPage_native (pid : UInt32) (ctx : SeccompData)
    (ha : ctx.arch = AUDIT_ARCH_X86_64) (hx : ctx.nr &&& X32_BIT = 0) :
    evalBpf (browserPageProgram pid) ctx =
      some (evalRules pid ctx EPERM browserPagePolicy.rules) := by
  rw [browserPage_exact, evalPolicy]
  change ctx.arch = browserPagePolicy.arch at ha
  simp [ha, hx]
  rfl

theorem browserPage_clone3 (pid : UInt32) (ctx : SeccompData)
    (ha : ctx.arch = AUDIT_ARCH_X86_64) (hn : ctx.nr = 435) :
    evalBpf (browserPageProgram pid) ctx = some ENOSYS := by
  rw [browserPage_native pid ctx ha (by rw [hn]; decide)]
  cases ctx
  simp only at hn
  subst_vars
  rfl

theorem browserPage_openat (pid : UInt32) (ctx : SeccompData)
    (ha : ctx.arch = AUDIT_ARCH_X86_64) (hn : ctx.nr = 257) :
    evalBpf (browserPageProgram pid) ctx = some EPERM := by
  rw [browserPage_native pid ctx ha (by rw [hn]; decide)]
  cases ctx
  simp only at hn
  subst_vars
  rfl

theorem browserPage_allow {pid : UInt32} {ctx : SeccompData}
    (ha : evalBpf (browserPageProgram pid) ctx = some SECCOMP_RET_ALLOW) :
    ∃ r ∈ browserPagePolicy.rules, r.nr = ctx.nr ∧ r.action = SECCOMP_RET_ALLOW ∧
      ∀ pr ∈ r.preds, pr.holds pid ctx :=
  (compilePolicy_allow_sound (browserPage_compile pid) (by decide) (by decide) ha).2.2

theorem browserPage_tgkill (pid : UInt32) (ctx : SeccompData) (hn : ctx.nr = 234)
    (ha : evalBpf (browserPageProgram pid) ctx = some SECCOMP_RET_ALLOW) :
    (ctx.args 0).toUInt32 = pid := by
  obtain ⟨r, hm, hr, _, hp⟩ := browserPage_allow ha
  have h : ∀ s ∈ browserPagePolicy.rules, s.nr = 234 → ArgPred.eqSelfPid32 0 ∈ s.preds := by
    simp [browserPagePolicy, allow]
  exact beq_iff_eq.mp (hp _ (h r hm (hr.trans hn)))

theorem browserPage_prlimit64 (pid : UInt32) (ctx : SeccompData) (hn : ctx.nr = 302)
    (ha : evalBpf (browserPageProgram pid) ctx = some SECCOMP_RET_ALLOW) :
    (ctx.args 0).toUInt32 = 0 ∧ ctx.args 2 = 0 := by
  obtain ⟨r, hm, hr, _, hp⟩ := browserPage_allow ha
  have h : ∀ s ∈ browserPagePolicy.rules, s.nr = 302 →
      ArgPred.eq32 0 0 ∈ s.preds ∧ ArgPred.eq64 2 0 ∈ s.preds := by
    simp [browserPagePolicy, allow]
  obtain ⟨h0, h2⟩ := h r hm (hr.trans hn)
  exact ⟨beq_iff_eq.mp (hp _ h0), beq_iff_eq.mp (hp _ h2)⟩


/-! The two JIT tables. Listing mmap or mprotect never creates an unconditional
    second route to them. The API's extra CODE_SYSCALLS precondition stays in Blood. -/
def tabMemoryRules (privateCode : Bool) : List PolicyRule :=
  [allow 9 [.noBits32 2 4], allow 10 [.noBits32 2 4]] ++
  if privateCode then [allow 9 [.eq32 2 5, .eq32 3 2]] else []

def tabPolicy (allowed : List UInt32) (privateCode : Bool) : SeccompPolicy :=
  ⟨AUDIT_ARCH_X86_64, true, EPERM, tabMemoryRules privateCode ++
    ((allowed.filter fun n => n != 9 && n != 10).map fun n => allow n), EPERM⟩

theorem zeroExec_no_prot_exec {allowed : List UInt32} {prog : Array SockFilter}
    (hc : compilePolicy (tabPolicy allowed false) 0 = some prog)
    (ctx : SeccompData) (hn : ctx.nr = 9 ∨ ctx.nr = 10)
    (he : (ctx.args 2).toUInt32 &&& 4 ≠ 0) :
    evalBpf prog ctx ≠ some SECCOMP_RET_ALLOW := by
  have denied : EPERM ≠ SECCOMP_RET_ALLOW := by decide
  apply compilePolicy_no_prot_exec hc denied denied _ hn he
  simp [tabPolicy, tabMemoryRules, allow, GuardsExec]
  grind

theorem tabPolicy_success (allowed : List UInt32) (privateCode : Bool)
    (h : allowed.length ≤ 200) : (compilePolicy (tabPolicy allowed privateCode) 0).isSome := by
  let ns := allowed.filter fun n => n != 9 && n != 10
  have bound : ns.length ≤ 200 := Nat.le_trans (List.length_filter_le _ _) h
  let rules := fun (xs : List UInt32) => (xs.map fun n => allow n).map (PolicyRule.lower 0)
  have size (xs : List UInt32) : (assemble EPERM (rules xs)).length = 3 * xs.length + 1 := by
    induction xs with
    | nil => rfl
    | cons n xs ih =>
      change (emit SECCOMP_RET_ALLOW [⟨.nr, .eq, n⟩] ++ assemble EPERM (rules xs)).length = _
      rw [List.length_append, ih, emit_length]
      simp; omega
  have proof (bs : List Block) (d : UInt32) (hf : fits bs)
      (hs : (assemble d bs).length ≤ BPF_MAXINSNS) :
      (if fits bs && (assemble d bs).length ≤ BPF_MAXINSNS then
        some (assemble d bs).toArray else none).isSome := by simp [hf, hs]
  unfold compilePolicy
  apply proof
  · cases privateCode <;> simp [fits, maxTests, blocks, tabPolicy, tabMemoryRules, PolicyRule.lower, ArgPred.lower, allow]
  · cases privateCode
    · change (assemble EPERM (rules ns)).length + 16 ≤ 4096
      rw [size]; omega
    · change (assemble EPERM (rules ns)).length + 23 ≤ 4096
      rw [size]; omega

end MallowCert.Core.SeccompBpf
