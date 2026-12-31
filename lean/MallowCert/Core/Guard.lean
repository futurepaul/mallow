import MallowCert.Core.SeccompBpf

/-! A protocol for serial, whole calls. The kernel contract below abstracts file
    contents, mappings at object granularity and I/O outside the guard. The loader
    owns the private words and the immutable filter and source buffers. -/
namespace MallowCert.Core.Guard

open SeccompBpf
abbrev BpfPolicy := SeccompPolicy

inductive Phase where
  | starting | locked | dead
  deriving DecidableEq, BEq

def PhaseMono (p q : Phase) : Prop :=
  (p = .locked → q ≠ .starting) ∧ (p = .dead → q = .dead)

theorem PhaseMono.refl (p : Phase) : PhaseMono p p :=
  ⟨fun h => by simp [h], id⟩

structure Rights where
  read : Bool
  write : Bool
  exec : Bool
  deriving DecidableEq

structure MemObj where
  rights : Rights
  sealed : Bool
  trapFilled : Bool
  verified : Bool
  staged : Bool := false -- checked bytes, not yet published
  deriving DecidableEq

structure World where
  phase : Phase
  noNewPrivs : Bool
  filter : Option BpfPolicy
  objects : Nat → MemObj
  hasReadExternal : Bool
  selfPid : UInt32

def absent : MemObj := ⟨⟨false, false, false⟩, false, false, false, false⟩
def fresh : MemObj := ⟨⟨true, true, false⟩, false, false, false, false⟩

def initialWorld (pid : UInt32) : World :=
  ⟨.starting, false, none, fun _ => absent, false, pid⟩

def noProtExec (p : BpfPolicy) : Bool :=
  p.badArchAction != SECCOMP_RET_ALLOW && p.defaultAction != SECCOMP_RET_ALLOW &&
  p.rules.all fun r =>
    decide ((r.nr = 9 ∨ r.nr = 10) → r.action = SECCOMP_RET_ALLOW →
      ArgPred.noBits32 2 4 ∈ r.preds ∨ ArgPred.noBits64 2 4 ∈ r.preds)

def FilterSafe (p : BpfPolicy) (pid : UInt32) : Prop :=
  ∃ prog, compilePolicy p pid = some prog ∧
    (∀ c, evalBpf prog c = some SECCOMP_RET_ALLOW →
      evalPolicy p pid c = SECCOMP_RET_ALLOW) ∧
    (∀ c, (c.nr = 9 ∨ c.nr = 10) → (c.args 2).toUInt32 &&& 4 ≠ 0 →
      evalBpf prog c ≠ some SECCOMP_RET_ALLOW)

theorem filter_safe {p : BpfPolicy} {pid : UInt32}
    (h : noProtExec p) (hc : (compilePolicy p pid).isSome) : FilterSafe p pid := by
  obtain ⟨prog, hprog⟩ := Option.isSome_iff_exists.mp hc
  simp only [noProtExec, Bool.and_eq_true, bne_iff_ne, List.all_eq_true,
    decide_eq_true_eq] at h
  refine ⟨prog, hprog, fun c ha => ?_, fun c hn he =>
    compilePolicy_no_prot_exec hprog h.1.1 h.1.2 h.2 hn he⟩
  rw [compilePolicy_exact hprog] at ha
  exact Option.some.inj ha

def ObjSafe (o : MemObj) : Prop :=
  (o.rights.write = true ∧ o.rights.exec = true → o.trapFilled = true ∧ o.verified = false) ∧
  (o.verified = true → o.sealed = true ∧ o.rights.write = false)

def WorldSafe (w : World) : Prop :=
  (w.hasReadExternal = true → w.phase = .locked ∧ w.noNewPrivs = true ∧
    ∃ p, w.filter = some p ∧ FilterSafe p w.selfPid) ∧ ∀ i, ObjSafe (w.objects i)

inductive LinuxSyscall where
  | read | write | close | mmap | mprotect | munmap | pwrite64 | getpid
  | sendmsg | recvmsg | fcntl | prctl | exit_group | seccomp | memfd_create | close_range
  deriving DecidableEq, BEq

def syscallNr : LinuxSyscall → UInt64
  | .read => 0 | .write => 1 | .close => 3 | .mmap => 9
  | .mprotect => 10 | .munmap => 11 | .pwrite64 => 18 | .getpid => 39
  | .sendmsg => 46 | .recvmsg => 47 | .fcntl => 72 | .prctl => 157
  | .exit_group => 231 | .seccomp => 317 | .memfd_create => 319 | .close_range => 436

def ofNr (n : UInt64) : Option LinuxSyscall :=
  [LinuxSyscall.read, .write, .close, .mmap, .mprotect, .munmap, .pwrite64, .getpid,
    .sendmsg, .recvmsg, .fcntl, .prctl, .exit_group, .seccomp, .memfd_create, .close_range].find?
      (fun sc => syscallNr sc == n)

@[simp] theorem ofNr_syscallNr (sc : LinuxSyscall) : ofNr (syscallNr sc) = some sc := by
  cases sc <;> rfl

structure Args where
  rdi : UInt64
  rsi : UInt64
  rdx : UInt64
  r10 : UInt64
  r8 : UInt64
  r9 : UInt64

def context (nr : UInt64) (a : Args) (ip : UInt64) : SeccompData :=
  ⟨nr.toUInt32, AUDIT_ARCH_X86_64, ip, fun i =>
    match i.val with
    | 0 => a.rdi | 1 => a.rsi | 2 => a.rdx | 3 => a.r10 | 4 => a.r8 | _ => a.r9⟩

def permitted (w : World) (c : SeccompData) : Bool :=
  match w.filter with
  | none => true
  | some p => ((compilePolicy p w.selfPid).bind (evalBpf · c)) == some SECCOMP_RET_ALLOW

-- Fixed loader ABI. The program at filterAddr is compilePolicy p selfPid.
-- The trap page is 4096 copies of INT3 (0xcc). The code buffer is a checked
-- one-byte RET (0xc3), so a positive write of code cannot be partial.
def filterAddr : UInt32 := 0x420000
def nameAddr : UInt32 := 0x421000
def trapAddr : UInt32 := 0x422000
def codeAddr : UInt32 := 0x423000
def inputAddr : UInt32 := 0x424000
-- Separate trusted msghdr/iovec storage. Incoming bytes cannot modify the
-- pointers in these headers or the private words.
def msgAddr : UInt32 := 0x425000

/-- Immutable bytes specified by the loader ABI. The code fixture is a
    complete single instruction. No caller register chooses its contents. -/
def sourceBytes (addr : UInt64) : List UInt8 :=
  if addr == trapAddr.toUInt64 then List.replicate 4096 0xcc
  else if addr == codeAddr.toUInt64 then [0xc3]
  else []

def negative (r : UInt64) : Bool := r.toInt64 < 0
def eperm : UInt64 := 0xffffffffffffffff

def put (w : World) (i : Nat) (o : MemObj) : World :=
  { w with objects := fun j => if j = i then o else w.objects j }

-- File identities and virtual mapping bases occupy disjoint index ranges.
def mapping (base : UInt64) : Nat := 2^64 + base.toNat

def protection (prot : UInt64) : Rights :=
  ⟨prot &&& 1 != 0, prot &&& 2 != 0, prot &&& 4 != 0⟩

/-- Success cases of the kernel contract. Unsupported arguments and impossible
    successes return none. Negative returns are handled before this table.
    Only full trap coverage is tracked. Short fills leave it false. A checked
    payload is staged privately. Only F_ADD_SEALS publishes it as verified. -/
def kernelSuccess (p : BpfPolicy) (w : World) (a : Args) (r : UInt64) :
    LinuxSyscall → Option World
  | .read => if r ≤ a.rdx then some { w with hasReadExternal := true } else none
  | .recvmsg => some { w with hasReadExternal := true }
  | .write => if r ≤ a.rdx then some w else none
  | .sendmsg => some w
  | .getpid => if r = w.selfPid.toUInt64 then some w else none
  | .close => if r = 0 then some w else none
  | .close_range =>
    if r == 0 && a.rdi ≤ a.rsi && a.rsi ≤ 0xffffffff && a.rdx &&& 0xfffffffffffffff9 == 0
    then some w else none
  | .prctl =>
    if r == 0 && a.rdx == 0 && a.r10 == 0 && a.r8 == 0 then
      if a.rdi == 38 && a.rsi == 1 then some { w with noNewPrivs := true }
      else if a.rdi == 1 && a.rsi == 9 then some w else none
    else none
  | .seccomp =>
    if r == 0 && a.rdi == 1 && a.rsi == 0 && a.rdx == filterAddr.toUInt64 &&
        w.noNewPrivs && w.phase == .starting && noProtExec p && (compilePolicy p w.selfPid).isSome
    then some { w with phase := .locked, filter := some p } else none
  | .mmap =>
    if a.rsi != 0 then some (put w (mapping r) { absent with rights := protection a.rdx })
    else none
  | .mprotect =>
    let i := mapping a.rdi
    if r == 0 && a.rsi != 0 then some (put w i { w.objects i with rights := protection a.rdx })
    else none
  | .munmap =>
    if r == 0 && a.rsi != 0 then some (put w (mapping a.rdi) absent) else none
  | .memfd_create =>
    if a.rdi == nameAddr.toUInt64 && a.rsi == 3 && r ≤ 0x7fffffff && decide (w.objects r.toNat = absent)
    then some (put w r.toNat fresh) else none
  | .pwrite64 =>
    let o := w.objects a.rdi.toNat
    if !o.sealed && o.rights.write && a.r10 == 0 && r ≤ a.rdx then
      if a.rsi == trapAddr.toUInt64 && a.rdx == 4096 then
        if r = 4096 then some (put w a.rdi.toNat { o with trapFilled := true, verified := false, staged := false })
        else some w
      else if a.rsi == codeAddr.toUInt64 && a.rdx == 1 && o.trapFilled then
        if r = 1 then some (put w a.rdi.toNat { o with trapFilled := false, verified := false, staged := true })
        else some w
      else none
    else none
  | .fcntl =>
    let o := w.objects a.rdi.toNat
    if r == 0 && a.rsi == 1033 && a.rdx == 15 && !o.sealed && o.rights.write then
      some (put w a.rdi.toNat { o with
        sealed := true, verified := o.staged, staged := false
        rights := { o.rights with write := false } })
    else none
  | .exit_group => if r = 0 then some { w with phase := .dead } else none

structure Reply where
  rax : UInt64
  world : World

/-- The adversary supplies any 64-bit kernel outcome. An installed filter
    mediates even an otherwise successful syscall. Denial is modeled as -EPERM.
    For exit_group, zero denotes the terminal event, not a userspace return. -/
def syscallEffect (p : BpfPolicy) (w : World) (nr : UInt64) (a : Args) (ip r : UInt64) : Reply :=
  if w.phase == .dead || !permitted w (context nr a ip) then ⟨eperm, w⟩
  else if negative r then ⟨r, w⟩
  else match (ofNr nr).bind (kernelSuccess p w a r) with
  | none => ⟨eperm, w⟩
  | some w' => ⟨r, w'⟩

theorem syscall_failure (p w nr a ip r)
    (h : negative (syscallEffect p w nr a ip r).rax) :
    (syscallEffect p w nr a ip r).world = w := by
  unfold syscallEffect at *
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  rename_i hdeny hneg _ _ hk
  simp only [hdeny, hneg, hk] at h
  contradiction

theorem locked_exec_eperm {w : World} {p : BpfPolicy} (hl : w.phase = .locked)
    (hf : w.filter = some p) (hs : FilterSafe p w.selfPid) (a : Args) (ip r : UInt64)
    (sc : LinuxSyscall) (hn : sc = .mmap ∨ sc = .mprotect) (he : a.rdx.toUInt32 &&& 4 ≠ 0) :
    syscallEffect p w (syscallNr sc) a ip r = ⟨eperm, w⟩ := by
  obtain ⟨prog, hc, _, hx⟩ := hs
  have denied := hx (context (syscallNr sc) a ip) (by
    rcases hn with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl) he
  simp [syscallEffect, permitted, hl, hf, hc, denied]

/-! Finite abstract interpretation of the private state word. Many labels may
    have the same meaning, e.g. before and after setting the parent death signal.
    The second word holds the kernel-chosen file descriptor or mapping base. -/
inductive Stage where
  | boot | prepared | locked | created | filled | written | published | dead
  | mapped | readOnly
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

structure Private where
  tag : UInt32
  fd : UInt64 := 0

def slot (fd : UInt64) (o : MemObj) (i : Nat) : MemObj :=
  if i = fd.toNat then o else absent

def mappedPage (base : UInt64) (write : Bool) (i : Nat) : MemObj :=
  if i = mapping base then { absent with rights := ⟨true, write, false⟩ } else absent

def published : MemObj := ⟨⟨true, false, false⟩, true, false, true, false⟩

def realize (p : BpfPolicy) (pid : UInt32) (fd : UInt64) (seen : Bool) : Stage → World
  | .boot => initialWorld pid
  | .prepared => { initialWorld pid with noNewPrivs := true }
  | .locked => ⟨.locked, true, some p, fun _ => absent, seen, pid⟩
  | .created => { initialWorld pid with objects := slot fd fresh }
  | .filled => { initialWorld pid with objects := slot fd { fresh with trapFilled := true } }
  | .written => { initialWorld pid with objects := slot fd { fresh with staged := true } }
  | .published => { initialWorld pid with objects := slot fd published }
  | .dead => { initialWorld pid with phase := .dead }
  | .mapped => { initialWorld pid with objects := mappedPage fd true }
  | .readOnly => { initialWorld pid with objects := mappedPage fd false }

def Matches (p : BpfPolicy) (st : Stage) (fd : UInt64) (w : World) : Prop :=
  w = realize p w.selfPid fd w.hasReadExternal st ∧ (st = .locked → FilterSafe p w.selfPid)

theorem matches_safe {p st fd w} (h : Matches p st fd w) : WorldSafe w := by
  obtain ⟨hw, hf⟩ := h
  rw [hw]
  cases st <;> simp [realize, initialWorld, WorldSafe, ObjSafe, slot, mappedPage, published, fresh, absent]
  all_goals intro i; first | exact hf rfl | split <;> simp

/-- Each constructor specifies one syscall form, or a read-only query. Only
    actions with a checked transfer rule can occur in a certificate. Mapping
    operations reserve an anonymous RW page, downgrade to R, then release it. -/
inductive Action where
  | query (st : Stage)
  | closeRange | parentDeath | setNnp | lock | read | recvmsg
  | create | fill | writeVerified | seal | terminate
  | write | close | getpid | sendmsg | mapPage | protectPage | unmapPage
  deriving DecidableEq

def Action.src : Action → Stage
  | .query st => st
  | .lock => .prepared
  | .read | .recvmsg | .write | .close | .getpid | .sendmsg => .locked
  | .protectPage => .mapped
  | .unmapPage => .readOnly
  | .fill => .created
  | .writeVerified => .filled
  | .seal => .written
  | _ => .boot

def Action.dst : Action → Stage
  | .query st => st
  | .setNnp => .prepared
  | .lock | .read | .recvmsg | .write | .close | .getpid | .sendmsg => .locked
  | .mapPage => .mapped
  | .protectPage => .readOnly
  | .create => .created
  | .fill => .filled
  | .writeVerified => .written
  | .seal => .published
  | .terminate => .dead
  | _ => .boot

/-- none preserves the caller's register. Slot operations always load RDI
    from private storage. R9 is unconstrained in all these syscall forms. -/
structure Requirements where
  sc : LinuxSyscall
  rdi : Option UInt32 := none
  rsi : Option UInt32 := none
  rdx : Option UInt32 := none
  r10 : Option UInt32 := none
  r8 : Option UInt32 := none
  useFd : Bool := false

def Action.request : Action → Option Requirements
  | .query _ => none
  | .closeRange => some { sc := .close_range, rdi := some 3, rsi := some 0xffffffff, rdx := some 0 }
  | .parentDeath => some ⟨.prctl, some 1, some 9, some 0, some 0, some 0, false⟩
  | .setNnp => some ⟨.prctl, some 38, some 1, some 0, some 0, some 0, false⟩
  | .lock => some { sc := .seccomp, rdi := some 1, rsi := some 0, rdx := some filterAddr }
  | .read => some { sc := .read, rsi := some inputAddr, rdx := some 4096 }
  | .recvmsg => some { sc := .recvmsg, rsi := some msgAddr, rdx := some 0 }
  | .write => some { sc := .write, rsi := some inputAddr, rdx := some 4096 }
  | .close => some { sc := .close }
  | .getpid => some { sc := .getpid }
  | .sendmsg => some { sc := .sendmsg, rsi := some msgAddr, rdx := some 0 }
  | .mapPage => some ⟨.mmap, some 0, some 4096, some 3, some 0x22, some 0, false⟩
  | .protectPage => some { sc := .mprotect, useFd := true, rsi := some 4096, rdx := some 1 }
  | .unmapPage => some { sc := .munmap, useFd := true, rsi := some 4096 }
  | .create => some { sc := .memfd_create, rdi := some nameAddr, rsi := some 3 }
  | .fill => some { sc := .pwrite64, useFd := true, rsi := some trapAddr, rdx := some 4096, r10 := some 0 }
  | .writeVerified => some { sc := .pwrite64, useFd := true, rsi := some codeAddr, rdx := some 1, r10 := some 0 }
  | .seal => some { sc := .fcntl, useFd := true, rsi := some 1033, rdx := some 15 }
  | .terminate => some { sc := .exit_group }

def arg (k : Option UInt32) (v : UInt64) : UInt64 := (k.map UInt32.toUInt64).getD v

def Requirements.bindArgs (q : Requirements) (fd : UInt64) (a : Args) : Args :=
  ⟨if q.useFd then fd else arg q.rdi a.rdi, arg q.rsi a.rsi, arg q.rdx a.rdx,
    arg q.r10 a.r10, arg q.r8 a.r8, a.r9⟩

theorem pwrite_source {a : Action} {q : Requirements} (hq : a.request = some q)
    (hsc : q.sc = .pwrite64) (fd : UInt64) (args : Args) :
    let b := q.bindArgs fd args
    b.rdi = fd ∧ b.r10 = 0 ∧
      ((b.rdx = 4096 ∧ sourceBytes b.rsi = List.replicate 4096 0xcc) ∨
       (b.rdx = 1 ∧ sourceBytes b.rsi = [0xc3])) := by
  cases a <;> simp [Action.request] at hq
  all_goals subst q; try contradiction
  · exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, rfl, .inr ⟨rfl, rfl⟩⟩

inductive ReturnTest where
  | nonnegative | equal (n : UInt32)

def Requirements.test (q : Requirements) : ReturnTest :=
  match q.sc with
  | .read | .recvmsg | .memfd_create | .write | .getpid | .sendmsg | .mmap => .nonnegative
  | .pwrite64 => .equal (q.rdx.getD 0)
  | _ => .equal 0

def ReturnTest.accept : ReturnTest → UInt64 → Bool
  | .nonnegative, r => !negative r
  | .equal n, r => r == n.toUInt64

structure GuardOp where
  name : String
  pre : UInt32
  action : Action
  next : UInt32

structure GuardSpec where
  policy : BpfPolicy
  states : List Stage
  init : UInt32
  ops : List GuardOp

def GuardSpec.inv (spec : GuardSpec) (s : Private) (w : World) : Prop :=
  ∃ st, spec.states[s.tag.toNat]? = some st ∧ Matches spec.policy st s.fd w

def checkOp (spec : GuardSpec) (op : GuardOp) : Bool :=
  spec.states[op.pre.toNat]? == some op.action.src &&
  spec.states[op.next.toNat]? == some op.action.dst &&
  (op.action.request.isSome || op.next == op.pre)

def checkGuardSpec (spec : GuardSpec) : Bool :=
  spec.states[spec.init.toNat]? == some Stage.boot && noProtExec spec.policy &&
    decide (spec.ops.map GuardOp.name).Nodup && spec.ops.all (checkOp spec)

structure Call where
  index : Nat
  args : Args
  ip : UInt64
  result : UInt64

def Requirements.saveResult (q : Requirements) : Bool :=
  q.sc == .memfd_create || q.sc == .mmap

def saveFd (q : Requirements) (fd r : UInt64) : UInt64 :=
  if q.saveResult then r else fd

def finish (s : Private) (next : UInt32) (q : Requirements) (out : Reply) : Private × World :=
  (if q.test.accept out.rax then ⟨next, saveFd q s.fd out.rax⟩ else s, out.world)

def invoke (p : BpfPolicy) (op : GuardOp) (s : Private) (w : World) (c : Call) : Private × World :=
  if s.tag = op.pre then
    match op.action.request with
    | none => (s, w)
    | some q => finish s op.next q
        (syscallEffect p w (syscallNr q.sc) (q.bindArgs s.fd c.args) c.ip c.result)
  else (s, w)

def guardStep (spec : GuardSpec) (sw : Private × World) (c : Call) : Private × World :=
  match spec.ops[c.index]? with
  | none => sw
  | some op => invoke spec.policy op sw.1 sw.2 c

def runGuard (spec : GuardSpec) (pid : UInt32) (trace : List Call) : Private × World :=
  trace.foldl (guardStep spec) (⟨spec.init, 0⟩, initialWorld pid)

/-- In addition to the phase order, a sealed object is frozen. Staged code
    may only stay unchanged or become published. -/
def Progress (w v : World) : Prop :=
  PhaseMono w.phase v.phase ∧
    (∀ i, (w.objects i).sealed = true → v.objects i = w.objects i) ∧
    (∀ i, (w.objects i).staged = true → v.objects i = w.objects i ∨ v.objects i = published)

theorem Progress.refl (w : World) : Progress w w :=
  ⟨.refl _, fun _ _ => rfl, fun _ _ => .inl rfl⟩

theorem Progress.trans {u v w} (h : Progress u v) (k : Progress v w) : Progress u w := by
  refine ⟨⟨fun hu => ?_, fun hu => k.1.2 (h.1.2 hu)⟩,
    fun i hi => (k.2.1 i (by rw [h.2.1 i hi]; exact hi)).trans (h.2.1 i hi), fun i hi => ?_⟩
  · have hv := h.1.1 hu
    cases hp : v.phase with
    | starting => contradiction
    | locked => exact k.1.1 hp
    | dead => simp [k.1.2 hp]
  · rcases h.2.2 i hi with e|e
    · simpa only [e] using k.2.2 i (by rw [e]; exact hi)
    · exact .inr ((k.2.1 i (by rw [e]; rfl)).trans e)

private theorem update_slot (fd : UInt64) (o o' : MemObj) :
    (fun i => if i = fd.toNat then o' else slot fd o i) = slot fd o' := by
  funext i
  by_cases hi : i = fd.toNat <;> simp [slot, hi]

private theorem match_realize (p pid fd seen st) (hf : st = .locked → FilterSafe p pid) :
    Matches p st fd (realize p pid fd seen st) := by
  cases st <;> exact ⟨rfl, hf⟩

private theorem transfer_shape (p pid fd seen) (a : Action) (q : Requirements) (args : Args)
    (r : UInt64) (v : World) (hn : negative r = false) (hq : a.request = some q)
    (hf : a.src = .locked → FilterSafe p pid)
    (hk : kernelSuccess p (realize p pid fd seen a.src) (q.bindArgs fd args) r q.sc = some v) :
    if q.test.accept r then
      ∃ b, v = realize p pid (saveFd q fd r) b a.dst ∧ (a.dst = .locked → FilterSafe p pid)
    else v = realize p pid fd seen a.src := by
  cases a <;> simp only [Action.request, Option.some.injEq, reduceCtorEq] at hq
  all_goals subst q
  all_goals
    simp [kernelSuccess, Action.src, Requirements.bindArgs, arg, slot, realize, initialWorld,
      fresh, trapAddr, codeAddr] at hk
  all_goals
    try obtain ⟨hr, hk⟩ := hk
  all_goals
    try split at hk
  all_goals
    try simp only [Option.some.injEq] at hk
    try subst v
    simp [Requirements.test, ReturnTest.accept, Action.dst, Action.src, saveFd, Requirements.saveResult, realize, initialWorld,
      put, update_slot, published, fresh, *]

  case lock => exact filter_safe hr.1.2 hr.2
  case getpid =>
    by_cases hr : r = pid.toUInt64 <;> simp [hr] at hk
    subst v
    exact ⟨by cases seen <;> simp, hf rfl⟩
  case protectPage =>
    change _ = mappedPage fd false
    funext i
    by_cases h : i = mapping fd <;> simp [mappedPage, h] <;> rfl
  case unmapPage =>
    funext i
    by_cases h : i = mapping fd <;> simp [mappedPage, h]
  all_goals first | rfl | exact hf rfl

private theorem action_progress (p pid fd seen fd' seen') (a : Action)
    (q : Requirements) (hq : a.request = some q)
    (hs : a = .seal → fd' = fd) :
    Progress (realize p pid fd seen a.src) (realize p pid fd' seen' a.dst) := by
  cases a <;> simp [Action.request] at hq
  all_goals
    simp [Progress, PhaseMono, Action.src, Action.dst, realize, initialWorld, absent]
  all_goals
    try rw [hs rfl]
  all_goals
    constructor <;> intro i hi <;> by_cases h : i = fd.toNat <;>
      simp [slot, h, absent, fresh, published, mappedPage] at *
  all_goals split at hi <;> contradiction

private theorem negative_reject (a : Action) (q : Requirements) (hq : a.request = some q)
    (r : UInt64) (hn : negative r = true) : q.test.accept r = false := by
  cases a <;> simp [Action.request] at hq
  all_goals
    subst q
    simp [Requirements.test, ReturnTest.accept, hn]
  all_goals intro h; subst r; revert hn; decide

private theorem effect_progress (p : BpfPolicy) (a : Action) (q : Requirements)
    (hq : a.request = some q) (s : Private) (w : World) (hm : Matches p a.src s.fd w)
    (next : UInt32) (c : Call) :
    let out := syscallEffect p w (syscallNr q.sc) (q.bindArgs s.fd c.args) c.ip c.result
    let sw := finish s next q out
    Progress w sw.2 ∧ (sw = (s, w) ∨ sw.1.tag = next ∧ Matches p a.dst sw.1.fd sw.2) := by
  dsimp only
  obtain ⟨hw, hf⟩ := hm
  rw [hw]
  simp only [syscallEffect, ofNr_syscallNr, Option.bind_some]
  split
  · simp [finish, negative_reject a q hq eperm (by decide), Progress.refl]
  split
  · rename_i hn
    simp [finish, negative_reject a q hq _ hn, Progress.refl]
  rename_i hn
  split
  · simp [finish, negative_reject a q hq eperm (by decide), Progress.refl]
  rename_i v hk
  have ht := transfer_shape _ _ _ _ _ _ _ _ _ (Bool.eq_false_iff.mpr hn) hq hf hk
  split at ht
  · rename_i ha
    obtain ⟨b, rfl, hf'⟩ := ht
    simp only [finish, ha, ↓reduceIte]
    refine ⟨action_progress _ _ _ _ _ _ a q hq ?_, .inr ⟨trivial, match_realize _ _ _ _ _ hf'⟩⟩
    rintro rfl
    simp [Action.request] at hq
    subst q
    rfl
  · rename_i ha
    simp [finish, ha, ht, Progress.refl]

theorem init_inv {spec : GuardSpec} (ok : checkGuardSpec spec) (pid : UInt32) :
    spec.inv ⟨spec.init, 0⟩ (initialWorld pid) := by
  simp only [checkGuardSpec, Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨.boot, ok.1.1.1, rfl, by simp⟩

theorem checked_op {spec : GuardSpec} (ok : checkGuardSpec spec) {op : GuardOp}
    (hm : op ∈ spec.ops) :
    spec.states[op.pre.toNat]? = some op.action.src ∧
    spec.states[op.next.toNat]? = some op.action.dst := by
  simp only [checkGuardSpec, Bool.and_eq_true, List.all_eq_true, checkOp, beq_iff_eq] at ok
  exact (ok.2 op hm).1

theorem GuardSpec.inv.safe {spec : GuardSpec} {s w} (hi : spec.inv s w) : WorldSafe w := by
  obtain ⟨_, _, hm⟩ := hi
  exact matches_safe hm

theorem enabled_matches {spec : GuardSpec} (ok : checkGuardSpec spec)
    {s w} (hi : spec.inv s w) {op : GuardOp} (hm : op ∈ spec.ops) (he : s.tag = op.pre) :
    Matches spec.policy op.action.src s.fd w := by
  obtain ⟨st, ht, hw⟩ := hi
  rw [he, (checked_op ok hm).1] at ht
  cases ht
  exact hw

/-- This is a precondition on reaching the instruction, even when the kernel
    will fail or the read will transfer zero bytes. -/
theorem lock_before_read {spec : GuardSpec} (ok : checkGuardSpec spec)
    {s w} (hi : spec.inv s w) {op : GuardOp} (hm : op ∈ spec.ops) (he : s.tag = op.pre)
    {q} (hq : op.action.request = some q) (hr : q.sc = .read ∨ q.sc = .recvmsg) :
    w.phase = .locked ∧ w.noNewPrivs = true ∧ w.filter = some spec.policy ∧
      FilterSafe spec.policy w.selfPid := by
  have hs : op.action.src = .locked := by
    generalize op.action = a at *
    cases a <;> simp [Action.request] at hq
    all_goals subst q; simp [Action.src] at *
  have h := enabled_matches ok hi hm he
  rw [hs] at h
  exact ⟨by rw [h.1]; rfl, by rw [h.1]; rfl, by rw [h.1]; rfl, h.2 rfl⟩

theorem guard_step_safe {spec : GuardSpec} (ok : checkGuardSpec spec)
    (sw : Private × World) (hi : spec.inv sw.1 sw.2) (c : Call) :
    let v := guardStep spec sw c
    spec.inv v.1 v.2 ∧ Progress sw.2 v.2 := by
  unfold guardStep
  split
  · exact ⟨hi, .refl _⟩
  rename_i op he
  have hm := List.mem_of_getElem? he
  unfold invoke
  split
  · rename_i hp
    split
    · exact ⟨hi, .refl _⟩
    rename_i q hq
    have h := effect_progress _ _ _ hq _ _ (enabled_matches ok hi hm hp) op.next c
    refine ⟨?_, h.1⟩
    rcases h.2 with h'|⟨ht, hw⟩
    · rw [h']; exact hi
    · exact ⟨_, by rw [ht]; exact (checked_op ok hm).2, hw⟩
  · exact ⟨hi, .refl _⟩

/-- One trace induction for guards with private state. The caller supplies
    preservation and a transitive observation of the effects of each call. -/
theorem Trace.guard_trace_safe {S C : Type} (step : S → C → S) (inv : S → Prop)
    (progress : S → S → Prop) (refl : ∀ s, progress s s)
    (trans : ∀ {a b c}, progress a b → progress b c → progress a c)
    (preserves : ∀ s, inv s → ∀ c, inv (step s c) ∧ progress s (step s c))
    (s : S) (hi : inv s) (trace : List C) :
    inv (trace.foldl step s) ∧ progress s (trace.foldl step s) := by
  induction trace generalizing s with
  | nil => exact ⟨hi, refl s⟩
  | cons c cs ih =>
    have h := preserves s hi c
    have k := ih _ h.1
    exact ⟨k.1, trans h.2 k.2⟩

theorem guard_steps_safe {spec : GuardSpec} (ok : checkGuardSpec spec)
    (sw : Private × World) (hi : spec.inv sw.1 sw.2) (trace : List Call) :
    let v := trace.foldl (guardStep spec) sw
    spec.inv v.1 v.2 ∧ Progress sw.2 v.2 := by
  exact Trace.guard_trace_safe (guardStep spec) (fun v => spec.inv v.1 v.2)
    (fun a b => Progress a.2 b.2) (fun _ => .refl _) (fun a b => a.trans b)
    (guard_step_safe ok) sw hi trace

/-- Take any prefix as trace. Monotonicity relates its endpoint to *every*
    continuation, including prefixes ending in failed or out-of-order calls. -/
theorem guard_trace_safe {spec : GuardSpec} (ok : checkGuardSpec spec = true)
    (pid : UInt32) (trace : List Call) :
    let v := runGuard spec pid trace
    WorldSafe v.2 ∧ spec.inv v.1 v.2 ∧
      ∀ tail, PhaseMono v.2.phase (runGuard spec pid (trace ++ tail)).2.phase ∧
        Progress v.2 (runGuard spec pid (trace ++ tail)).2 := by
  have hi := (guard_steps_safe ok (⟨spec.init, 0⟩, initialWorld pid) (init_inv ok pid) trace).1
  refine ⟨GuardSpec.inv.safe hi, hi, fun tail => ?_⟩
  have h := (guard_steps_safe ok (runGuard spec pid trace) hi tail).2
  simp only [runGuard, List.foldl_append] at *
  exact ⟨h.1, h⟩

end MallowCert.Core.Guard
