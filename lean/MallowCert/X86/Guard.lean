import MallowCert.Core.Guard
import MallowCert.Object

/-! A narrow x86-64 guard ABI. Procedures occupy 128-byte slots from
    0x400000. The shared private tag and fd are at 0x410000 and 0x410008.
    The loader must isolate these words and the buffers described in Core.Guard,
    expose only entry points and serialize calls. No extension to MachInsn. -/
namespace MallowCert.X86.Guard

open MallowCert.Core.Guard MallowCert.Core.SeccompBpf

structure GuardProc where
  name : String
  text : ByteArray

def entry (index : Nat) : Nat := 0x400000 + index * 128

/-- Branches skip whole instructions. Validation below checks their byte
    displacements against the actual intervening instruction lengths. -/
inductive GuardInsn where
  | loadTag | loadFd | storeTag (k : UInt32) | storeFd
  | mov (reg : Reg) (k : Option UInt32)
  | cmpTag (k : UInt32) | cmpResult (k : UInt32)
  | jne (skip : Nat) | js (skip : Nat)
  | nop | reject | ret | syscall
  deriving DecidableEq

private def bss (width : Width) (off : Int64) : Mach.Mem :=
  ⟨⟨none, none, 1, off, some 0⟩, width⟩

/-- Object checks scalar instructions by canonical encoding. Reuse that exact
    table, including widths, prefixes, ModRM and fixup positions. -/
def GuardInsn.encoding : GuardInsn → Option Encoding
  | .syscall => some { bytes := ⟨#[0x0f, 0x05]⟩ }
  | .loadTag => encodeMachInsnBytes 0 (.loadMem .w32 .rax (bss .w32 0))
  | .loadFd => encodeMachInsnBytes 0 (.loadMem .w64 .rdi (bss .w64 8))
  | .storeTag k => encodeMachInsnBytes 0 (.storeImm .w32 (bss .w32 0) k.toUInt64.toInt64)
  | .storeFd => encodeMachInsnBytes 0 (.storeReg .w64 (bss .w64 8) .rax)
  | .mov reg none => encodeMachInsnBytes 0 (.movReg .w64 reg reg)
  | .mov reg (some k) => encodeMachInsnBytes 0 (.movImm .w32 reg k.toUInt64.toInt64)
  | .cmpTag k => encodeMachInsnBytes 0 (.cmpImm .w32 .rax k.toUInt64.toInt64)
  | .cmpResult k => encodeMachInsnBytes 0 (.cmpImm .w64 .rax k.toUInt64.toInt64)
  | .jne n => encodeMachInsnBytes 0 (.jcc .ne n.toUInt32)
  | .js n => encodeMachInsnBytes 0 (.jcc .sign n.toUInt32)
  | .reject => encodeMachInsnBytes 0 (.movImm .w64 .rax (-1))
  | .nop => encodeMachInsnBytes 0 .nop
  | .ret => encodeMachInsnBytes 0 .ret

private def patch (b : ByteArray) (pos n : Nat) : ByteArray :=
  le (b.extract 0 pos) 4 n.toUInt64 ++ b.extract (pos + 4) b.size

private def relocate (pc : Nat) (e : Encoding) (rest : List Encoding) : Option ByteArray := do
  let stop := pc + e.bytes.size
  if let some f := e.fixup then
    let .global 0 := f.target | failure
    let addr := 0x410000 + f.addend
    guard (stop ≤ addr && addr < 0x80000000 && f.offset + 4 ≤ e.bytes.size)
    return patch e.bytes f.offset (addr.toNat - stop)
  if let some n := e.branch then
    guard (n < rest.length)
    return patch e.bytes (e.bytes.size - 4) (((rest.take n).map (·.bytes.size)).sum)
  return e.bytes

private def flatten (pc : Nat) : List Encoding → Option (List UInt8)
  | [] => some []
  | e :: es => do
    let b ← relocate pc e es
    return b.data.toList ++ (← flatten (pc + b.size) es)

def encodeGuard (index : Nat) (insns : List GuardInsn) : Option (List UInt8) := do
  flatten (entry index) (← insns.mapM GuardInsn.encoding)

/-! Recover operands, then check *all* bytes by re-encoding. Guesses about
    ignored fields, branch targets or lengths cannot bypass this comparison.
    The short query form branches over two instructions, the syscall form
    over twelve. The second branch skips just the two private updates. -/
private def candidate (i : Nat) (shortForm : Bool) : WireDecode GuardInsn := do
  match ← WireReader.byte with
  | 0x8b => discard WireReader.byte; discard WireReader.u32; return .loadTag
  | 0xc7 => discard WireReader.byte; discard WireReader.u32; return .storeTag (← WireReader.u32)
  | 0x81 => discard WireReader.byte; return .cmpTag (← WireReader.u32)
  | 0xb8 => return .mov .rax (some (← WireReader.u32))
  | 0xbf => return .mov .rdi (some (← WireReader.u32))
  | 0xbe => return .mov .rsi (some (← WireReader.u32))
  | 0xba => return .mov .rdx (some (← WireReader.u32))
  | 0x41 =>
    match ← WireReader.byte with
    | 0xba => return .mov .r10 (some (← WireReader.u32))
    | 0xb8 => return .mov .r8 (some (← WireReader.u32))
    | _ => failure
  | 0x4d =>
    guard ((← WireReader.byte) == 0x89)
    match ← WireReader.byte with
    | 0xd2 => return .mov .r10 none
    | 0xc0 => return .mov .r8 none
    | _ => failure
  | 0x48 =>
    match ← WireReader.byte with
    | 0x8b => discard WireReader.byte; discard WireReader.u32; return .loadFd
    | 0x81 => discard WireReader.byte; return .cmpResult (← WireReader.u32)
    | 0xc7 => discard WireReader.byte; discard WireReader.u32; return .reject
    | 0x89 =>
      match ← WireReader.byte with
      | 0x05 => discard WireReader.u32; return .storeFd
      | 0xff => return .mov .rdi none
      | 0xf6 => return .mov .rsi none
      | 0xd2 => return .mov .rdx none
      | _ => failure
    | _ => failure
  | 0x0f =>
    match ← WireReader.byte with
    | 0x05 => return .syscall
    | 0x85 => discard WireReader.u32; return .jne (if i == 2 && !shortForm then 12 else 2)
    | 0x88 => discard WireReader.u32; return .js 2
    | _ => failure
  | 0xc3 => return .ret
  | 0x90 => return .nop
  | _ => failure

private def parse (shortForm : Bool) (i : Nat) (r : WireReader) :
    Nat → Option (List GuardInsn)
  | 0 => if r.remaining == 0 then some [] else none
  | n+1 => do
    let (ins, next) ← candidate i shortForm r
    return ins :: (← parse shortForm (i+1) next n)

def decodeGuard (index : Nat) (text : ByteArray) : Option (List GuardInsn) := do
  guard (index < 512 && text.size ≤ 128)
  let shortForm := text.size == 32
  let code ← parse shortForm 0 ⟨text, 0⟩ (if shortForm then 7 else 17)
  let bytes ← encodeGuard index code
  guard (bytes == text.data.toList)
  return code

def GuardInsn.setup (q : Requirements) : List GuardInsn :=
  [.mov .rax (some (syscallNr q.sc).toUInt32),
   if q.useFd then .loadFd else .mov .rdi q.rdi,
   .mov .rsi q.rsi, .mov .rdx q.rdx, .mov .r10 q.r10, .mov .r8 q.r8]

def testCode : ReturnTest → List GuardInsn
  | .nonnegative => [.cmpResult 0, .js 2]
  | .equal k => [.cmpResult k, .jne 2]

def pattern (op : GuardOp) : List GuardInsn :=
  [.loadTag, .cmpTag op.pre] ++
  match op.action.request with
  | none => [.jne 2, .mov .rax (some 0), .ret, .reject, .ret]
  | some q =>
    [.jne 12] ++ GuardInsn.setup q ++ [.syscall] ++ testCode q.test ++
    [if q.saveResult then .storeFd else .nop, .storeTag op.next, .ret, .reject, .ret]

def checkX86GuardModule (spec : GuardSpec) (procs : List GuardProc) : Bool :=
  checkGuardSpec spec && procs.length == spec.ops.length &&
    (List.range procs.length).all fun i =>
      match procs[i]?, spec.ops[i]? with
      | some proc, some op => proc.name == op.name && decide (decodeGuard i proc.text = some (pattern op))
      | _, _ => false

abbrev Registers := Reg → UInt64

/-- Observable arguments and kernel return, including failed attempts. -/
structure Event where
  nr : UInt64
  args : Args
  result : UInt64

structure GuardMachineState where
  regs : Registers
  bss : Private
  world : World
  zf : Bool := false
  sf : Bool := false
  issued : Option Event := none

structure Invocation where
  index : Nat
  regs : Registers
  result : UInt64
  rcx : UInt64
  r11 : UInt64

def arguments (r : Registers) : Args := ⟨r .rdi, r .rsi, r .rdx, r .r10, r .r8, r .r9⟩

def wr (r : Registers) (dst : Reg) (x : UInt64) : Registers :=
  fun k => if k = dst then x else r k

/-- At most one syscall. Linux records the address *following* SYSCALL.
    RCX and R11 are independently arbitrary clobbers on return. -/
def syscallIp (i : Nat) (code : List GuardInsn) : UInt64 :=
  let before := code.takeWhile fun ins => decide (ins ≠ .syscall)
  let sizes := before.map fun ins => (ins.encoding.map (·.bytes.size)).getD 0
  (entry i + sizes.sum + 2).toUInt64

/-- Result is a forward skip and a machine state. RET stops execution.
    CMP of the state word uses EAX. Only ZF is read. The only sign branch
    follows CMP RAX,0. -/
def step (p : BpfPolicy) (ip : UInt64) (c : Invocation) (m : GuardMachineState) :
    GuardInsn → Nat × GuardMachineState
  | .loadTag => (0, { m with regs := wr m.regs .rax m.bss.tag.toUInt64 })
  | .loadFd => (0, { m with regs := wr m.regs .rdi m.bss.fd })
  | .storeTag k => (0, { m with bss := { m.bss with tag := k } })
  | .storeFd => (0, { m with bss := { m.bss with fd := m.regs .rax } })
  | .mov r k => (0, { m with regs := wr m.regs r (arg k (m.regs r)) })
  | .cmpTag k => (0, { m with zf := (m.regs .rax).toUInt32 == k })
  | .cmpResult k => (0, { m with
      zf := m.regs .rax == k.toUInt64
      sf := negative (m.regs .rax - k.toUInt64) })
  | .jne n => (if m.zf then 0 else n, m)
  | .js n => (if m.sf then n else 0, m)
  | .nop | .ret => (0, m)
  | .reject => (0, { m with regs := wr m.regs .rax eperm })
  | .syscall =>
    let out := syscallEffect p m.world (m.regs .rax) (arguments m.regs) ip c.result
    let regs := wr (wr (wr m.regs .rax out.rax) .rcx c.rcx) .r11 c.r11
    (0, { m with regs, world := out.world, issued := some ⟨m.regs .rax, arguments m.regs, out.rax⟩ })

def execute (p : BpfPolicy) (ip : UInt64) (c : Invocation) :
    Nat → List GuardInsn → GuardMachineState → GuardMachineState
  | 0, _, m | _, [], m | _+1, .ret :: _, m => m
  | fuel+1, ins :: rest, m =>
    let (skip, m') := step p ip c m ins
    execute p ip c fuel (rest.drop skip) m'

def invokeBytes (p : BpfPolicy) (procs : List GuardProc) (m : GuardMachineState)
    (c : Invocation) : GuardMachineState :=
  let start : GuardMachineState := ⟨c.regs, m.bss, m.world, false, false, none⟩
  match procs[c.index]?.bind (fun proc => decodeGuard c.index proc.text) with
  | none => { start with regs := wr c.regs .rax eperm }
  | some code => execute p (syscallIp c.index code) c code.length code start

def runX86 (spec : GuardSpec) (procs : List GuardProc) (pid : UInt32)
    (trace : List Invocation) : GuardMachineState :=
  trace.foldl (invokeBytes spec.policy procs)
    ⟨fun _ => 0, ⟨spec.init, 0⟩, initialWorld pid, false, false, none⟩

def project (m : GuardMachineState) : Private × World := (m.bss, m.world)

private theorem nr32 (sc : LinuxSyscall) : syscallNr sc % 4294967296 = syscallNr sc := by
  cases sc <;> rfl

private theorem epilogue (p ip c) (m : GuardMachineState) (q : Requirements) (next : UInt32) :
    project (execute p ip c 7 (testCode q.test ++
      [if q.saveResult then .storeFd else .nop, .storeTag next, .ret, .reject, .ret]) m) =
    finish m.bss next q ⟨m.regs .rax, m.world⟩ := by
  unfold finish
  cases ht : q.test <;> simp [testCode, execute, step, project, ReturnTest.accept, saveFd]
  all_goals split <;> simp_all [execute]
  all_goals split <;> simp_all [execute, step]

private def body (q : Requirements) (next : UInt32) :=
  GuardInsn.setup q ++ [.syscall] ++ testCode q.test ++
    [if q.saveResult then .storeFd else .nop, .storeTag next, .ret, .reject, .ret]

private theorem body_refines (p ip c) (m : GuardMachineState) (q : Requirements) (next : UInt32) :
    project (execute p ip c 14 (body q next) m) =
    finish m.bss next q
      (syscallEffect p m.world (syscallNr q.sc) (q.bindArgs m.bss.fd (arguments m.regs)) ip c.result) := by
  cases h : q.useFd <;>
    simp [body, GuardInsn.setup, h, execute, step, epilogue, wr, arguments, Requirements.bindArgs,
      show ∀ n x, arg (some n) x = n.toUInt64 by intros; rfl, nr32] <;> rfl

private theorem body_layout (q : Requirements) (next : UInt32) :
    (body q next).length = 14 ∧ (body q next).drop 12 = [.reject, .ret] := by
  unfold body
  cases q.test <;> exact ⟨rfl, rfl⟩

private theorem pattern_call {op : GuardOp} {q} (h : op.action.request = some q) :
    pattern op = .loadTag :: .cmpTag op.pre :: .jne 12 :: body q op.next := by
  simp [pattern, h, body]

theorem early_error (p ip c) (m : GuardMachineState) (op : GuardOp) (hne : m.bss.tag ≠ op.pre) :
    let v := execute p ip c (pattern op).length (pattern op) m
    v.regs .rax = eperm ∧ v.issued = m.issued ∧ project v = project m := by
  cases h : op.action.request with
  | none => simp [pattern, h, execute, step, wr, hne, project]
  | some q =>
    rw [pattern_call h]
    simp [execute, step, wr, hne, (body_layout q op.next).1, (body_layout q op.next).2, project]

private theorem pattern_refines (p ip c) (m : GuardMachineState) (op : GuardOp) :
    project (execute p ip c (pattern op).length (pattern op) m) =
      Core.Guard.invoke p op m.bss m.world ⟨c.index, arguments m.regs, ip, c.result⟩ := by
  by_cases he : m.bss.tag = op.pre
  · cases h : op.action.request with
    | none => simp [pattern, h, execute, step, wr, he, Core.Guard.invoke, project]
    | some q =>
      rw [pattern_call h]
      simp [execute, step, wr, he, (body_layout q op.next).1, body_refines, Core.Guard.invoke, h, arguments]
  · simp only [Core.Guard.invoke, he, ↓reduceIte]
    exact (early_error p ip c m op he).2.2

theorem module_spec {spec : GuardSpec} {procs : List GuardProc}
    (ok : checkX86GuardModule spec procs) : checkGuardSpec spec := by
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

theorem decoded_export {spec : GuardSpec} {procs : List GuardProc}
    (ok : checkX86GuardModule spec procs) (i : Nat) :
    procs[i]?.bind (fun proc => decodeGuard i proc.text) = spec.ops[i]?.map pattern := by
  simp only [checkX86GuardModule, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at ok
  by_cases hi : i < procs.length
  · have h := ok.2 i hi
    cases hp : procs[i]? <;> cases ho : spec.ops[i]? <;> simp [hp, ho] at h
    exact h.2
  · have ho : spec.ops.length ≤ i := ok.1.2 ▸ Nat.le_of_not_lt hi
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hi), List.getElem?_eq_none ho]

def abstractCall (spec : GuardSpec) (c : Invocation) : Call :=
  ⟨c.index, arguments c.regs, syscallIp c.index ((spec.ops[c.index]?.map pattern).getD []), c.result⟩

theorem invokeBytes_refines {spec : GuardSpec} {procs : List GuardProc}
    (ok : checkX86GuardModule spec procs) (m : GuardMachineState) (c : Invocation) :
    project (invokeBytes spec.policy procs m c) =
      guardStep spec (project m) (abstractCall spec c) := by
  simp only [invokeBytes, decoded_export ok, abstractCall, guardStep]
  cases h : spec.ops[c.index]? with
  | none => rfl
  | some op => exact pattern_refines _ _ c ⟨c.regs, m.bss, m.world, false, false, none⟩ op

theorem trace_refines {spec : GuardSpec} {procs : List GuardProc}
    (ok : checkX86GuardModule spec procs) (pid : UInt32) (trace : List Invocation) :
    project (runX86 spec procs pid trace) = runGuard spec pid (trace.map (abstractCall spec)) := by
  suffices ∀ m, project (trace.foldl (invokeBytes spec.policy procs) m) =
      (trace.map (abstractCall spec)).foldl (guardStep spec) (project m) from this _
  induction trace with
  | nil => intro m; rfl
  | cons c cs ih =>
    intro m
    simp only [List.map_cons, List.foldl_cons, ih, invokeBytes_refines ok]

theorem x86_guard_module_trace_safe {spec : GuardSpec} {procs : List GuardProc}
    (ok : checkX86GuardModule spec procs = true) (pid : UInt32) (trace : List Invocation) :
    let m := runX86 spec procs pid trace
    WorldSafe m.world ∧ spec.inv m.bss m.world ∧
      ∀ tail, Progress m.world (runX86 spec procs pid (trace ++ tail)).world := by
  have h := guard_trace_safe (module_spec ok) pid (trace.map (abstractCall spec))
  rw [← trace_refines ok] at h
  refine ⟨h.1, h.2.1, fun tail => ?_⟩
  have k := (h.2.2 (tail.map (abstractCall spec))).2
  rw [← List.map_append, ← trace_refines ok] at k
  exact k

private theorem epilogue_event (p ip c) (m : GuardMachineState) (q : Requirements) (next : UInt32) :
    (execute p ip c 7 (testCode q.test ++
      [if q.saveResult then .storeFd else .nop, .storeTag next, .ret, .reject, .ret]) m).issued =
      m.issued := by
  cases q.test <;> simp [testCode, execute, step]
  all_goals split <;> simp [execute]
  all_goals split <;> rfl

private theorem body_event (p ip c) (m : GuardMachineState) (q : Requirements) (next : UInt32) :
    (execute p ip c 14 (body q next) m).issued =
    some ⟨syscallNr q.sc, q.bindArgs m.bss.fd (arguments m.regs),
      (syscallEffect p m.world (syscallNr q.sc) (q.bindArgs m.bss.fd (arguments m.regs)) ip c.result).rax⟩ := by
  cases h : q.useFd <;>
    simp [body, GuardInsn.setup, h, execute, step, epilogue_event, wr, arguments, Requirements.bindArgs,
      show ∀ n x, arg (some n) x = n.toUInt64 by intros; rfl, nr32]

/-- This also covers attempts that the kernel (or installed filter) denies. -/
theorem issued_effect {spec : GuardSpec} {procs : List GuardProc}
    (ok : checkX86GuardModule spec procs) (m : GuardMachineState) (c : Invocation) (e : Event)
    (he : (invokeBytes spec.policy procs m c).issued = some e) :
    ∃ op ∈ spec.ops, m.bss.tag = op.pre ∧ ∃ q, op.action.request = some q ∧
      e.nr = syscallNr q.sc ∧ e.args = q.bindArgs m.bss.fd (arguments c.regs) ∧
      (q.test.accept e.result → (invokeBytes spec.policy procs m c).bss.tag = op.next) := by
  simp only [invokeBytes, decoded_export ok] at he ⊢
  cases ho : spec.ops[c.index]? with
  | none => simp [ho] at he
  | some op =>
    simp only [ho, Option.map_some] at he ⊢
    let start : GuardMachineState := ⟨c.regs, m.bss, m.world, false, false, none⟩
    by_cases hp : m.bss.tag = op.pre
    · refine ⟨op, List.mem_of_getElem? ho, hp, ?_⟩
      cases hq : op.action.request with
      | none => simp [pattern, hq, execute, step, wr, hp] at he
      | some q =>
        refine ⟨q, rfl, ?_⟩
        generalize syscallIp c.index (pattern op) = ip at he ⊢
        have hb := pattern_refines spec.policy ip c start op
        rw [pattern_call hq] at he
        simp [execute, step, wr, hp, (body_layout q op.next).1, body_event, arguments] at he
        subst e
        refine ⟨rfl, rfl, fun ha => ?_⟩
        have ht := congrArg (fun sw => sw.1.tag) hb
        simp [start, project, Core.Guard.invoke, hp, hq, finish, arguments, ha] at ht
        exact ht
    · have h := (early_error spec.policy (syscallIp c.index (pattern op)) c start op hp).2.1
      have : none = some e := h.symm.trans he
      contradiction

private theorem nr_inj {a b : LinuxSyscall} (h : syscallNr a = syscallNr b) : a = b := by
  have := congrArg ofNr h
  simpa using this

theorem issued_read_locked {spec : GuardSpec} {procs : List GuardProc}
    (ok : checkX86GuardModule spec procs) (m : GuardMachineState) (hi : spec.inv m.bss m.world)
    (c : Invocation) (e : Event) (he : (invokeBytes spec.policy procs m c).issued = some e)
    (hr : e.nr = syscallNr .read ∨ e.nr = syscallNr .recvmsg) :
    m.world.phase = .locked ∧ m.world.noNewPrivs = true ∧
      m.world.filter = some spec.policy ∧ FilterSafe spec.policy m.world.selfPid := by
  obtain ⟨op, hm, hp, q, hq, hn, _⟩ := issued_effect ok m c e he
  rw [hn] at hr
  exact lock_before_read (module_spec ok) hi hm hp hq (hr.imp nr_inj nr_inj)

/-- This syntactic policy on the argument registers also applies before
    installation. After installation locked_exec_eperm covers raw attempts. -/
theorem issued_mapping_nonexec {spec : GuardSpec} {procs : List GuardProc}
    (ok : checkX86GuardModule spec procs) (m : GuardMachineState) (c : Invocation) (e : Event)
    (he : (invokeBytes spec.policy procs m c).issued = some e)
    (hn : e.nr = syscallNr .mmap ∨ e.nr = syscallNr .mprotect) :
    e.args.rdx &&& 4 = 0 := by
  obtain ⟨op, _, _, q, hq, hm, ha, _⟩ := issued_effect ok m c e he
  rw [hm] at hn
  have hsc := hn.imp nr_inj nr_inj
  rw [ha]
  generalize op.action = a at *
  cases a <;> simp [Action.request] at hq
  all_goals subst q; simp [Requirements.bindArgs, arg] at * <;> rfl

def HasCode (w : World) : Prop :=
  ∃ i, (w.objects i).staged = true ∨ (w.objects i).verified = true

theorem no_second_write {spec : GuardSpec} {procs : List GuardProc}
    (ok : checkX86GuardModule spec procs) (pid : UInt32) (trace : List Invocation)
    (hc : HasCode (runX86 spec procs pid trace).world) (tail : List Invocation)
    (c : Invocation) (e : Event)
    (he : (invokeBytes spec.policy procs (runX86 spec procs pid (trace ++ tail)) c).issued = some e) :
    e.nr ≠ syscallNr .pwrite64 := by
  have hs := x86_guard_module_trace_safe ok pid trace
  have hprog := hs.2.2 tail
  have hi := (x86_guard_module_trace_safe ok pid (trace ++ tail)).2.1
  obtain ⟨i, hi'⟩ := hc
  have hcode : HasCode (runX86 spec procs pid (trace ++ tail)).world := by
    refine ⟨i, ?_⟩
    rcases hi' with h|h
    · rcases hprog.2.2 i h with hv|hv
      · exact .inl (hv.symm ▸ h)
      · right; rw [hv]; rfl
    · right; rw [hprog.2.1 i ((hs.1.2 i).2 h).1]; exact h
  obtain ⟨op, hm, hp, q, hq, hn, _⟩ := issued_effect ok _ c e he
  intro hw
  have hsc := nr_inj (hn.symm.trans hw)
  have hsrc : op.action.src = .created ∨ op.action.src = .filled := by
    generalize op.action = a at *
    cases a <;> simp [Action.request] at hq
    all_goals subst q; simp [Action.src] at *
  obtain ⟨hmw, _⟩ := enabled_matches (module_spec ok) hi hm hp
  obtain ⟨j, hj⟩ := hcode
  rw [hmw] at hj
  rcases hsrc with h|h <;> simp [h, realize, slot] at hj <;>
    split at hj <;> simp [absent, fresh] at hj

/-- Even a future *attempt* to pwrite is excluded after the verified write.
    An intervening failed seal does not re-enable the writer. -/
theorem successful_code_write {spec : GuardSpec} {procs : List GuardProc}
    (ok : checkX86GuardModule spec procs) (pid : UInt32) (trace : List Invocation)
    (c : Invocation) (e : Event)
    (he : (invokeBytes spec.policy procs (runX86 spec procs pid trace) c).issued = some e)
    (hn : e.nr = syscallNr .pwrite64) (ha : e.args.rsi = codeAddr.toUInt64) (hr : e.result = 1) :
    HasCode (runX86 spec procs pid (trace ++ [c])).world := by
  obtain ⟨op, hm, _, q, hq, hn', ha', ht⟩ := issued_effect ok _ c e he
  have hsc := nr_inj (hn'.symm.trans hn)
  rw [ha'] at ha
  have h : op.action.dst = .written ∧ q.test.accept e.result = true := by
    generalize op.action = a at *
    cases a <;> simp [Action.request] at hq
    all_goals subst q; simp [Action.dst, Requirements.bindArgs, arg, trapAddr, codeAddr,
      Requirements.test, ReturnTest.accept, hr] at *
  obtain ⟨st, hs, hw, _⟩ := (x86_guard_module_trace_safe ok pid (trace ++ [c])).2.1
  have htag : (runX86 spec procs pid (trace ++ [c])).bss.tag = op.next := by
    simpa only [runX86, List.foldl_append, List.foldl_cons, List.foldl_nil] using ht h.2
  rw [htag, (checked_op (module_spec ok) hm).2, h.1] at hs
  cases hs
  rw [hw]
  refine ⟨(runX86 spec procs pid (trace ++ [c])).bss.fd.toNat, .inl ?_⟩
  simp [realize, slot]

def pageStartSpec : GuardSpec where
  policy := browserPagePolicy
  states := [.boot, .boot, .boot, .prepared, .locked]
  init := 0
  ops := [⟨"guard_close_range", 0, .closeRange, 1⟩,
          ⟨"guard_pdeathsig", 1, .parentDeath, 2⟩,
          ⟨"guard_no_new_privs", 2, .setNnp, 3⟩,
          ⟨"guard_lock_seccomp", 3, .lock, 4⟩,
          ⟨"guard_read", 4, .read, 4⟩]

def slotPublishSpec : GuardSpec where
  policy := browserPagePolicy
  states := [.boot, .created, .filled, .written, .published]
  init := 0
  ops := [⟨"guard_create_slot", 0, .create, 1⟩,
          ⟨"guard_fill_traps", 1, .fill, 2⟩,
          ⟨"guard_write_verified", 2, .writeVerified, 3⟩,
          ⟨"guard_seal_slot", 3, .seal, 4⟩]

/-! Independent GNU as fixtures. Force the full-width CMP and near Jcc forms.
    Each displacement is already resolved for its position in the module. -/

def pageStartGuard : List GuardProc := [
  ⟨"guard_close_range", ⟨#[
    0x8b,0x05,0xfa,0xff,0x00,0x00,0x81,0xf8,0x00,0x00,0x00,0x00,0x0f,0x85,0x35,0x00,
    0x00,0x00,0xb8,0xb4,0x01,0x00,0x00,0xbf,0x03,0x00,0x00,0x00,0xbe,0xff,0xff,0xff,
    0xff,0xba,0x00,0x00,0x00,0x00,0x4d,0x89,0xd2,0x4d,0x89,0xc0,0x0f,0x05,0x48,0x81,
    0xf8,0x00,0x00,0x00,0x00,0x0f,0x85,0x0b,0x00,0x00,0x00,0x90,0xc7,0x05,0xba,0xff,
    0x00,0x00,0x01,0x00,0x00,0x00,0xc3,0x48,0xc7,0xc0,0xff,0xff,0xff,0xff,0xc3 ]⟩⟩,
  ⟨"guard_pdeathsig", ⟨#[
    0x8b,0x05,0x7a,0xff,0x00,0x00,0x81,0xf8,0x01,0x00,0x00,0x00,0x0f,0x85,0x3b,0x00,
    0x00,0x00,0xb8,0x9d,0x00,0x00,0x00,0xbf,0x01,0x00,0x00,0x00,0xbe,0x09,0x00,0x00,
    0x00,0xba,0x00,0x00,0x00,0x00,0x41,0xba,0x00,0x00,0x00,0x00,0x41,0xb8,0x00,0x00,
    0x00,0x00,0x0f,0x05,0x48,0x81,0xf8,0x00,0x00,0x00,0x00,0x0f,0x85,0x0b,0x00,0x00,
    0x00,0x90,0xc7,0x05,0x34,0xff,0x00,0x00,0x02,0x00,0x00,0x00,0xc3,0x48,0xc7,0xc0,
    0xff,0xff,0xff,0xff,0xc3 ]⟩⟩,
  ⟨"guard_no_new_privs", ⟨#[
    0x8b,0x05,0xfa,0xfe,0x00,0x00,0x81,0xf8,0x02,0x00,0x00,0x00,0x0f,0x85,0x3b,0x00,
    0x00,0x00,0xb8,0x9d,0x00,0x00,0x00,0xbf,0x26,0x00,0x00,0x00,0xbe,0x01,0x00,0x00,
    0x00,0xba,0x00,0x00,0x00,0x00,0x41,0xba,0x00,0x00,0x00,0x00,0x41,0xb8,0x00,0x00,
    0x00,0x00,0x0f,0x05,0x48,0x81,0xf8,0x00,0x00,0x00,0x00,0x0f,0x85,0x0b,0x00,0x00,
    0x00,0x90,0xc7,0x05,0xb4,0xfe,0x00,0x00,0x03,0x00,0x00,0x00,0xc3,0x48,0xc7,0xc0,
    0xff,0xff,0xff,0xff,0xc3 ]⟩⟩,
  ⟨"guard_lock_seccomp", ⟨#[
    0x8b,0x05,0x7a,0xfe,0x00,0x00,0x81,0xf8,0x03,0x00,0x00,0x00,0x0f,0x85,0x35,0x00,
    0x00,0x00,0xb8,0x3d,0x01,0x00,0x00,0xbf,0x01,0x00,0x00,0x00,0xbe,0x00,0x00,0x00,
    0x00,0xba,0x00,0x00,0x42,0x00,0x4d,0x89,0xd2,0x4d,0x89,0xc0,0x0f,0x05,0x48,0x81,
    0xf8,0x00,0x00,0x00,0x00,0x0f,0x85,0x0b,0x00,0x00,0x00,0x90,0xc7,0x05,0x3a,0xfe,
    0x00,0x00,0x04,0x00,0x00,0x00,0xc3,0x48,0xc7,0xc0,0xff,0xff,0xff,0xff,0xc3 ]⟩⟩,
  ⟨"guard_read", ⟨#[
    0x8b,0x05,0xfa,0xfd,0x00,0x00,0x81,0xf8,0x04,0x00,0x00,0x00,0x0f,0x85,0x33,0x00,
    0x00,0x00,0xb8,0x00,0x00,0x00,0x00,0x48,0x89,0xff,0xbe,0x00,0x40,0x42,0x00,0xba,
    0x00,0x10,0x00,0x00,0x4d,0x89,0xd2,0x4d,0x89,0xc0,0x0f,0x05,0x48,0x81,0xf8,0x00,
    0x00,0x00,0x00,0x0f,0x88,0x0b,0x00,0x00,0x00,0x90,0xc7,0x05,0xbc,0xfd,0x00,0x00,
    0x04,0x00,0x00,0x00,0xc3,0x48,0xc7,0xc0,0xff,0xff,0xff,0xff,0xc3 ]⟩⟩]

def slotPublishGuard : List GuardProc := [
  ⟨"guard_create_slot", ⟨#[
    0x8b,0x05,0xfa,0xff,0x00,0x00,0x81,0xf8,0x00,0x00,0x00,0x00,0x0f,0x85,0x39,0x00,
    0x00,0x00,0xb8,0x3f,0x01,0x00,0x00,0xbf,0x00,0x10,0x42,0x00,0xbe,0x03,0x00,0x00,
    0x00,0x48,0x89,0xd2,0x4d,0x89,0xd2,0x4d,0x89,0xc0,0x0f,0x05,0x48,0x81,0xf8,0x00,
    0x00,0x00,0x00,0x0f,0x88,0x11,0x00,0x00,0x00,0x48,0x89,0x05,0xc8,0xff,0x00,0x00,
    0xc7,0x05,0xb6,0xff,0x00,0x00,0x01,0x00,0x00,0x00,0xc3,0x48,0xc7,0xc0,0xff,0xff,
    0xff,0xff,0xc3 ]⟩⟩,
  ⟨"guard_fill_traps", ⟨#[
    0x8b,0x05,0x7a,0xff,0x00,0x00,0x81,0xf8,0x01,0x00,0x00,0x00,0x0f,0x85,0x3a,0x00,
    0x00,0x00,0xb8,0x12,0x00,0x00,0x00,0x48,0x8b,0x3d,0x6a,0xff,0x00,0x00,0xbe,0x00,
    0x20,0x42,0x00,0xba,0x00,0x10,0x00,0x00,0x41,0xba,0x00,0x00,0x00,0x00,0x4d,0x89,
    0xc0,0x0f,0x05,0x48,0x81,0xf8,0x00,0x10,0x00,0x00,0x0f,0x85,0x0b,0x00,0x00,0x00,
    0x90,0xc7,0x05,0x35,0xff,0x00,0x00,0x02,0x00,0x00,0x00,0xc3,0x48,0xc7,0xc0,0xff,
    0xff,0xff,0xff,0xc3 ]⟩⟩,
  ⟨"guard_write_verified", ⟨#[
    0x8b,0x05,0xfa,0xfe,0x00,0x00,0x81,0xf8,0x02,0x00,0x00,0x00,0x0f,0x85,0x3a,0x00,
    0x00,0x00,0xb8,0x12,0x00,0x00,0x00,0x48,0x8b,0x3d,0xea,0xfe,0x00,0x00,0xbe,0x00,
    0x30,0x42,0x00,0xba,0x01,0x00,0x00,0x00,0x41,0xba,0x00,0x00,0x00,0x00,0x4d,0x89,
    0xc0,0x0f,0x05,0x48,0x81,0xf8,0x01,0x00,0x00,0x00,0x0f,0x85,0x0b,0x00,0x00,0x00,
    0x90,0xc7,0x05,0xb5,0xfe,0x00,0x00,0x03,0x00,0x00,0x00,0xc3,0x48,0xc7,0xc0,0xff,
    0xff,0xff,0xff,0xc3 ]⟩⟩,
  ⟨"guard_seal_slot", ⟨#[
    0x8b,0x05,0x7a,0xfe,0x00,0x00,0x81,0xf8,0x03,0x00,0x00,0x00,0x0f,0x85,0x37,0x00,
    0x00,0x00,0xb8,0x48,0x00,0x00,0x00,0x48,0x8b,0x3d,0x6a,0xfe,0x00,0x00,0xbe,0x09,
    0x04,0x00,0x00,0xba,0x0f,0x00,0x00,0x00,0x4d,0x89,0xd2,0x4d,0x89,0xc0,0x0f,0x05,
    0x48,0x81,0xf8,0x00,0x00,0x00,0x00,0x0f,0x85,0x0b,0x00,0x00,0x00,0x90,0xc7,0x05,
    0x38,0xfe,0x00,0x00,0x04,0x00,0x00,0x00,0xc3,0x48,0xc7,0xc0,0xff,0xff,0xff,0xff,
    0xc3 ]⟩⟩]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem pageStartGuard_checked : checkX86GuardModule pageStartSpec pageStartGuard = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem slotPublishGuard_checked : checkX86GuardModule slotPublishSpec slotPublishGuard = true := by
  decide +kernel

theorem pageStartGuard_trace_safe (pid : UInt32) (trace : List Invocation) :
    let m := runX86 pageStartSpec pageStartGuard pid trace
    WorldSafe m.world ∧ pageStartSpec.inv m.bss m.world ∧
      ∀ c e, (invokeBytes browserPagePolicy pageStartGuard m c).issued = some e →
        (e.nr = 0 ∨ e.nr = 47) →
        m.world.phase = .locked ∧ m.world.noNewPrivs = true ∧
        m.world.filter = some browserPagePolicy ∧ FilterSafe browserPagePolicy m.world.selfPid := by
  have h := x86_guard_module_trace_safe pageStartGuard_checked pid trace
  exact ⟨h.1, h.2.1, fun c e => issued_read_locked pageStartGuard_checked _ h.2.1 c e⟩

theorem slotPublishGuard_trace_safe (pid : UInt32) (trace : List Invocation) :
    let m := runX86 slotPublishSpec slotPublishGuard pid trace
    WorldSafe m.world ∧ slotPublishSpec.inv m.bss m.world ∧
      ∀ tail, let v := runX86 slotPublishSpec slotPublishGuard pid (trace ++ tail)
              (∀ i, (m.world.objects i).sealed = true → v.world.objects i = m.world.objects i) ∧
              (HasCode m.world → ∀ c e,
                (invokeBytes slotPublishSpec.policy slotPublishGuard v c).issued = some e → e.nr ≠ 18) := by
  have h := x86_guard_module_trace_safe slotPublishGuard_checked pid trace
  exact ⟨h.1, h.2.1, fun tail =>
    ⟨(h.2.2 tail).2.1, fun hc => no_second_write slotPublishGuard_checked pid trace hc tail⟩⟩

/-! Mutate real instruction fields, keeping all other bytes and export names. -/
private def tamper (ps : List GuardProc) (i : Nat) (f : ByteArray → ByteArray) :=
  ps.modify i fun proc => { proc with text := f proc.text }

section
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

-- Turn the initial JNE into a branch to the very next instruction.
theorem reject_unguarded_read :
    checkX86GuardModule pageStartSpec (tamper pageStartGuard 4 (·.set! 14 0)) = false := by
  decide +kernel

-- Compare against state 2, before PR_SET_NO_NEW_PRIVS.
theorem reject_skipped_nnp :
    checkX86GuardModule pageStartSpec (tamper pageStartGuard 3 (·.set! 8 2)) = false := by
  decide +kernel

-- The JS on memfd_create failure would fall into the two stores.
theorem reject_advance_on_error :
    checkX86GuardModule slotPublishSpec (tamper slotPublishGuard 0 (·.set! 53 0)) = false := by
  decide +kernel

theorem reject_openat :
    checkX86GuardModule pageStartSpec
      (tamper pageStartGuard 4 fun b => (b.set! 19 1).set! 20 1) = false := by
  decide +kernel

-- Insert another SYSCALL immediately after the read.
theorem reject_second_syscall :
    checkX86GuardModule pageStartSpec
      (tamper pageStartGuard 4 fun b => b.extract 0 44 ++ ⟨#[0x0f,0x05]⟩ ++ b.extract 44 b.size) =
        false := by
  decide +kernel

-- A successful close instead of fcntl would advance to published without sealing.
theorem reject_unsealed_publish :
    checkX86GuardModule slotPublishSpec (tamper slotPublishGuard 3 (·.set! 19 3)) = false := by
  decide +kernel

theorem reject_missing_write_seal :
    checkX86GuardModule slotPublishSpec (tamper slotPublishGuard 3 (·.set! 36 7)) = false := by
  decide +kernel

-- Changing the specification along with the machine code also fails.
theorem reject_bad_lock_spec :
    checkX86GuardModule { pageStartSpec with
      ops := pageStartSpec.ops.modify 3 fun op => { op with pre := 2 } }
      (tamper pageStartGuard 3 (·.set! 8 2)) = false := by
  decide +kernel

theorem reject_bad_publish_spec :
    checkX86GuardModule { slotPublishSpec with
      ops := slotPublishSpec.ops.modify 2 fun op => { op with next := 4 } }
      (tamper slotPublishGuard 2 (·.set! 71 4)) = false := by
  decide +kernel

end
end MallowCert.X86.Guard
