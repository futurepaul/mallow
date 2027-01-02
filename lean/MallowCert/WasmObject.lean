import MallowCert.Wasm.Requires
import MallowCert.Wasm.Ct
import MallowCert.WasmCertify
import MallowCert.Wasm.EncodeSound

namespace MallowCert.Wasm

private def sized (bs : Bytes) := uleb bs.length ++ bs
private def vec {α} (xs : List α) (enc : α → Bytes) := uleb xs.length ++ xs.flatMap enc
private def encodeSection (id : UInt8) (bs : Bytes) := id :: sized bs
private def magic : Bytes := [0,97,115,109,1,0,0,0]
private def initExpr (n : Nat) := addrConst n ++ [Op.endBlock]
private def memoryExport := sized "memory".toUTF8.toList ++ [2,0]

def encodeBodies (fs : List Func) : Bytes :=
  vec fs fun f =>
    let mode := f.fuel?.map fun _ => (f.sig,f.frameBytes)
    sized (vec f.locals (fun t => [1,t.encoding]) ++ encodeCode mode f.fp f.code)

def encode (m : WasmModule) (shared := false) : ByteArray :=
  let fs := m.funcs
  let ts := vec fs fun f =>
    [funcType] ++ vec f.sig.args (fun t => [t.encoding]) ++ vec f.sig.result.toList (fun t => [t.encoding])
  let ex := uleb (m.exports.length+1) ++ memoryExport ++ m.exports.flatMap fun (name, i) =>
    sized name.toUTF8.toList ++ [0] ++ uleb i
  let code := encodeBodies fs
  let ds := vec m.segments fun d => [0] ++ initExpr d.addr ++ sized d.bytes
  let tbl := if m.table.isEmpty then [] else
    encodeSection Section.table ([1, funcref, 1] ++ uleb m.table.length ++ uleb m.table.length)
  let elem := if m.table.isEmpty then [] else
    encodeSection Section.element ([1, 0] ++ initExpr 0 ++ vec m.table uleb)
  let memory := if shared then [1,3] ++ uleb m.pages ++ uleb m.pages else [1,0] ++ uleb m.pages
  let bs := magic ++ encodeSection Section.type ts ++
    encodeSection Section.function (vec (List.range fs.length) uleb) ++
    tbl ++
    encodeSection Section.memory memory ++
    encodeSection Section.global ([1, WasmValType.i32.encoding, 1] ++ initExpr (m.pages*65536)) ++
    encodeSection Section.export ex ++ elem ++ encodeSection Section.code code ++
    (if m.segments.isEmpty then [] else encodeSection Section.data ds)
  ⟨bs.toArray⟩

def readChunk : Reader Bytes := do
  let n ← readU
  let xs ← get
  let data := xs.take n
  guard (data.length == n)
  set (xs.drop n)
  return data

def sub {α} (r : Reader α) : Reader α := do
  let some x := full r (← readChunk) | failure
  return x

private def sec {α} (id : UInt8) (r : Reader α) : Reader α := do
  expect [id]
  sub r

def readVec {α} (r : Reader α) : Reader (List α) := do many (← readU) r

private def readVal : Reader WasmValType := do
  let b ← byte
  let some t := [WasmValType.i32, .i64, .f32, .f64, .v128].find? (fun t => t.encoding == b) | failure
  return t

def readSig : Reader Signature := do
  expect [funcType]
  let args ← readVec readVal
  let results ← readVec readVal
  guard (results.length ≤ 1)
  return ⟨args, results.head?⟩

private def readInit : Reader Nat := do
  expect [Op.i32Const]
  let x ← readS .w32
  expect [Op.endBlock]
  return (word .w32 x).bits

def readBody (p : Policy) (c : Contract) (sig : Signature) (meter := false) : Reader Func := do
  let locals ← readVec (do expect [1]; readVal)
  let f : Func := ⟨sig, locals, []⟩
  let code ← readCode p c f.fp meter
  return { f with code }

private def readExports : Reader (List (String × Nat)) := do
  let count ← readU
  guard (count > 0)
  expect memoryExport
  many (count-1) do
    let some name := String.fromUTF8? ⟨(← readChunk).toArray⟩ | failure
    expect [0]
    return (name, ← readU)

private def readModule (p : WasmPolicy) : Reader WasmModule := do
  expect magic
  let ts ← sec Section.type (readVec readSig)
  guard (ts.length == p.funcs.length)
  guard ((← sec Section.function (readVec readU)) == List.range ts.length)
  let tblSize ← if p.table.isEmpty then pure 0 else sec Section.table do
    expect [1, funcref, 1]
    let n ← readU
    guard ((← readU) == n && n == p.table.length)
    return n
  let pages ← sec Section.memory do
    if p.shared then
      expect [1,3]
      let n ← readU
      guard ((← readU) == n)
      return n
    expect [1,0]
    readU
  guard ((← sec Section.global (do expect [1,WasmValType.i32.encoding,1]; readInit)) == pages*65536)
  let exports ← sec Section.export readExports
  let table ← if p.table.isEmpty then pure [] else sec Section.element do
    expect [1, 0]
    guard ((← readInit) == 0)
    let es ← readVec readU
    guard (es.length == tblSize)
    return es
  let funcs ← sec Section.code do
    guard ((← readU) == ts.length)
    (p.funcs.zip ts).zipIdx.mapM fun ((c,sig),k) => sub (readBody p.toPolicy c sig (p.mode k).fuel.isSome)
  let segments ← if (← get).isEmpty then pure [] else sec Section.data do
    let ds ← readVec (do expect [0]; return Segment.mk (← readInit) (← readChunk))
    guard (!ds.isEmpty)
    return ds
  return { pages, funcs, exports, segments, table }

def parse (p : WasmPolicy) (bytes : ByteArray) : Option WasmModule :=
  full (readModule p) bytes.toList

def requiresMatch (p : WasmPolicy) (m : WasmModule) : Bool :=
  (List.range m.funcs.length).all fun k =>
    match m.funcs[k]? with
    | none => false
    | some f => Guards.check (p.predicates[k]?.getD []) f

/-- Check the actual slot producer. Unlike checked memory macros, a native
    return_call_indirect traps on a bad slot or type even in metered code.
    Instructions are in reverse order here. No branch may enter the middle
    of the producer or bypass the store before a metered debit. -/
private def slotRange (xs : List WasmInsn) : Option (Nat × Nat) := do
  let (base, rest) ← match xs with
    | .bin .w32 .add :: .iconst .w32 b :: ys => do
      guard (0 ≤ b && b < 2^32)
      pure (b.toNat, ys)
    | ys => pure (0, ys)
  match rest with
  | .iconst .w32 n :: _ =>
    guard (0 ≤ n && n < 2^32)
    return (base + n.toNat, 1)
  | .select :: .cmp .w64 .ltU :: .iconst .w64 n :: ys =>
    guard (0 < n && n ≤ 4096)
    let read := fun (zs : List WasmInsn) => match zs with
      | .get k :: ts => some (k, none, ts)
      | .unary (.extend s) :: .get k :: ts => some (k, some s, ts)
      | _ => none
    let (k, ext, .iconst .w32 n' :: .unary .wrap :: zs) ← read ys | failure
    let (k', ext', _) ← read zs
    guard (n == n' && k == k' && ext == ext')
    return (base, n.toNat + 1)
  | _ => failure

private def tailRange (f : Func) (sig : Signature) (before : List WasmInsn) : Option (Nat × Nat) := do
  let xs := match before with | .leave _ :: rest => rest | _ => before
  if f.fuel?.isNone then return ← slotRange xs
  let .get idx :: ys := xs | failure
  guard (idx < f.counter)
  let h := (fuelHeader f.counter f.sig f.frameBytes).reverse
  let zs := ys.drop sig.args.length
  guard (zs.take h.length == h)
  let .set dst :: rest := zs.drop h.length | failure
  guard (idx == dst)
  slotRange rest

def checkTailSlots (m : WasmModule) (f : Func) : Bool := Id.run do
  let mut before := []
  for i in f.code do
    if let .returnCallIndirect ty := i then
      let some proto := m.funcs[ty]? | return false
      let some (base, n) := tailRange f proto.sig before | return false
      if base + n > m.table.length || base + n > 2^32 then return false
      for index in (m.table.drop base).take n do
        if (m.funcs[index]?.map (·.sig)) != some proto.sig then return false
    before := i :: before
  return true

def metersMatch (p : WasmPolicy) (m : WasmModule) : Bool :=
  let bounded := p.protection.any fun a => a.fuel.isSome
  let costs := if bounded then helperCosts m else #[]
  let fuels := fun j => (p.mode j).fuel
  (!bounded || acyclicCalls m) &&
    (p.funcs.zip m.funcs).zipIdx.all fun ((c,f),k) => checkMeter m fuels costs c f (p.mode k).fuel

/-- The canonical codec has no import section, syscall or host-call
    form. Check all direct/indirect calls, table entries and static grants. -/
def checkHermetic (p : WasmPolicy) (m : WasmModule) : Bool :=
  (p.funcs.all fun c => c.grants.all fun g => match g.region with
    | .static .. => !g.writable
    | _ => true) &&
  m.table.all (· < m.funcs.length) &&
  m.funcs.all fun f => f.code.all fun
    | .call k | .returnCallIndirect k => k < m.funcs.length
    | _ => true

def secretsMatch (p : WasmPolicy) (m : WasmModule) : Bool :=
  (List.range m.funcs.length).all fun k =>
    match p.funcs[k]?, m.funcs[k]? with
    | some c, some f => Ct.accepts c (p.mode k) f
    | _, _ => false

/-- Neither a syntactically valid replacement nor an alternative encoding
    of the same instructions is accepted. The caller supplies both the
    source policy and the independently pinned module. -/
def checkWasmObject (p : WasmPolicy) (m : WasmModule) : ByteArray → Bool :=
  let canonical := encode m p.shared
  fun bytes => decide (bytes = canonical) && decide (parse p bytes = some m) && certify p.toPolicy m &&
    (((!p.hermetic || checkHermetic p m) && secretsMatch p m) && (metersMatch p m && requiresMatch p m && m.funcs.all (checkTailSlots m)))

private theorem protection_checks {p m bytes} (ok : checkWasmObject p m bytes = true) :
    (p.hermetic = true → checkHermetic p m = true) ∧ secretsMatch p m = true ∧
    metersMatch p m = true ∧ requiresMatch p m = true := by
  simp only [checkWasmObject,Bool.and_eq_true] at ok
  obtain ⟨_,⟨guest,ct⟩,⟨meter,guards⟩,_⟩ := ok
  exact ⟨fun h => by simpa [h] using guest,ct,meter,guards⟩

theorem checkWasmObject_sound {p m bytes} (h : checkWasmObject p m bytes = true) :
    bytes = encode m p.shared ∧ parse p bytes = some m ∧ SafeWasmModule p.toPolicy m := by
  simp only [checkWasmObject, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, certify_sound h.1.2⟩

/-- The checked object pins every function and hence the module used by
    calls, even when the candidate modules were supplied independently. -/
theorem wasm_checked_step_eq {p m₁ m₂ bytes}
    (h₁ : checkWasmObject p m₁ bytes = true) (h₂ : checkWasmObject p m₂ bytes = true) :
    m₁ = m₂ ∧ ∀ s, step m₁ s = step m₂ s := by
  simp only [checkWasmObject, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
  have eq := Option.some.inj (h₁.1.1.2.symm.trans h₂.1.1.2)
  exact ⟨eq, fun s => congrArg (fun m => step m s) eq⟩

/-! ## Byte-level consequences of the execution invariant -/

section
variable {p : Policy} {m : WasmModule} {s z : WasmMachine} {i : WasmInsn}
  {limits : List (Span × Bool)} {root : Nat} {result : List WasmValType}

private theorem bind_ok {α β : Type} {v : Exec α} {k : α → Exec β} {z : β} :
    (v >>= k) = .ok z ↔ ∃ a, v = .ok a ∧ k a = .ok z := by
  cases v <;> simp [bind,Except.bind]

private theorem pure_ok {α : Type} {a b : α} : (pure a : Exec α) = .ok b ↔ a = b :=
  by simp [pure,Except.pure]

def writes : WasmInsn → Bool
  | .mem op _ _ => op.write
  | .zeroFrame _ => true
  | _ => false

theorem execute_read (ok : execute m s i = .ok z) (ro : writes i = false) :
    z.mem.read = s.mem.read := by
  cases i <;> simp only [writes] at ro <;> try contradiction
  all_goals
    simp only [execute,branch,finish,bind_ok,pure_ok] at ok
    repeat' first
      | rfl
      | obtain ⟨_,_,ok⟩ := ok
      | subst z; rfl
      | contradiction
      | simp only [bind_ok,pure_ok,access,ro] at ok
      | split at ok

theorem execute_changes {j : Nat} (ok : execute m s i = .ok z)
    (safe : AccessWithin p limits root s i) (changed : z.mem.read j ≠ s.mem.read j) :
    ∃ addr n, InBounds p limits root addr n true ∧ addr ≤ j ∧ j < addr+n := by
  have wr : writes i = true := by
    cases h : writes i
    · exact False.elim (changed (congrFun (execute_read ok h) j))
    · rfl
  have store {m : Memory} {addr n data : Nat}
      (diff : (m.store addr n data).read j ≠ m.read j) : addr ≤ j ∧ j < addr+n := by
    by_cases h : addr ≤ j ∧ j < addr+n
    · exact h
    · simp [Memory.store,h] at diff
  cases i <;> simp only [writes] at wr <;> try contradiction
  case zeroFrame n =>
    simp only [execute] at ok
    split at ok
    · contradiction
    · cases ok
      exact ⟨_,_,safe,store changed⟩
  case mem op off cap =>
    simp only [execute,bind_ok,wr,ite_true] at ok
    obtain ⟨addr,h,data,_,ok⟩ := ok
    cases e : s.stack[1]? <;> simp [fetch,e] at h
    subst addr
    simp only [AccessWithin,wr,ite_true,e,Option.map_some,Option.getD_some] at safe
    refine ⟨_,_,safe,?_⟩
    simp only [access,wr,ite_true] at ok
    repeat' first | contradiction | (cases ok; exact store changed) | split at ok

/-- Even when fuel expires inside a callee, every changed byte belongs to
    a writable export grant or the private stack arena. -/
theorem WasmSafeExec.changed_byte {n j : Nat}
    (safe : WasmSafeExec p m limits root result n s) (exec : steps m s n = .ok z)
    (diff : z.mem.read j ≠ s.mem.read j) :
    ∃ addr size, InBounds p limits root addr size true ∧ addr ≤ j ∧ j < addr+size := by
  induction safe with
  | fuel =>
    cases exec
    contradiction
  | @done s n done _ _ _ =>
    rw [Fuel.stable m done] at exec
    cases exec
    contradiction
  | trap _ trap => simp [steps,trap,bind,Except.bind] at exec
  | @more s t n live next effects _ ih =>
    simp only [steps,next,bind,Except.bind] at exec
    by_cases h : t.mem.read j = s.mem.read j
    · exact ih exec (by rwa [h])
    · rcases effects with ⟨raw,i,head,inside,_⟩ | ⟨_,_,_,read⟩
      · have ok : execute m {s with todo := s.todo.tail} i = .ok t := by
          simpa [rawStep,live,head,fetch,bind,Except.bind] using raw
        apply execute_changes ok _ h
        cases i <;> exact inside
      · exact False.elim (h (congrFun read j))

private theorem write_disjoint {j : Nat} {c : Contract} {g : Grant}
    (wf : MemWF p c.external s) (grant : g ∈ c.external.grants)
    (ro : g.writable = false) (idx : j < (g.region.span s).len)
    (changed : ∃ addr size, InBounds p (c.grants.filterMap (authority s)) root addr size true ∧
      addr ≤ (g.region.span s).base+j ∧ (g.region.span s).base+j < addr+size) : False := by
  obtain ⟨addr,size,⟨_,allowed⟩,lo,hi⟩ := changed
  rcases allowed with stack | ⟨r,w,mem,write,perm⟩
  · have := wf.external_bounds grant
    omega
  · obtain ⟨a,ha,eq⟩ := List.mem_filterMap.mp mem
    simp [authority] at eq
    obtain ⟨ext,rfl,rfl⟩ := eq
    have writable := write rfl
    have sep := wf.distinct (List.mem_filter.mpr ⟨ha,ext⟩) grant
      (by rintro rfl; simp [ro] at writable) (.inl writable)
    simp only [Span.permits,Bool.and_eq_true,decide_eq_true_eq] at perm
    unfold Span.disjoint at sep
    omega

/-- Read-only slices, pointers and static grants retain every byte across
    the whole trace. This includes prefixes ending inside a nested call. -/
theorem WasmSafeExec.readonly {n j : Nat} {c : Contract} {g : Grant}
    (safe : WasmSafeExec p m (c.grants.filterMap (authority s)) root result n s)
    (wf : MemWF p c.external s) (exec : steps m s n = .ok z)
    (grant : g ∈ c.external.grants) (ro : g.writable = false) (idx : j < (g.region.span s).len) :
    z.mem.read ((g.region.span s).base+j) = s.mem.read ((g.region.span s).base+j) := by
  apply Classical.byContradiction
  intro diff
  exact write_disjoint wf grant ro idx (safe.changed_byte exec diff)

end

/-- Every policy-conforming invocation starts, and every finite execution
    prefix respects the original grants. The concrete interpreter may
    exhaust fuel, return with a balanced stack, or explicitly trap. -/
theorem wasm_export_safe {p m bytes name args mem c}
    (ok : checkWasmObject p m bytes = true) (entry : WasmPolicyEntry p.toPolicy name args mem c) :
    ∃ s, start m mem name args = .ok s ∧ MemWF p.toPolicy c.external s ∧ ∀ n,
      WasmSafeExec p.toPolicy m (c.grants.filterMap (authority s)) mem.sp c.sig.result.toList n s ∧
      SafeResult p.toPolicy mem.sp c.sig.result.toList (run m s n) := by
  have layout := (checkWasmObject_sound ok).2.2
  obtain ⟨s,started,wf,state⟩ := layout.start_safe entry
  refine ⟨s,started,wf,fun n => ?_⟩
  have safe := state.execute_safe layout n
  exact ⟨safe,safe.run_safe⟩

theorem wasm_checkObject_sound {p m bytes} (ok : checkWasmObject p m bytes = true) :
    bytes = encode m p.shared ∧ parse p bytes = some m ∧
      ∀ name args mem c, WasmPolicyEntry p.toPolicy name args mem c →
        ∃ s, start m mem name args = .ok s ∧ MemWF p.toPolicy c.external s ∧ ∀ n,
          WasmSafeExec p.toPolicy m (c.grants.filterMap (authority s)) mem.sp c.sig.result.toList n s ∧
          SafeResult p.toPolicy mem.sp c.sig.result.toList (run m s n) := by
  obtain ⟨canonical,parsed,_⟩ := checkWasmObject_sound ok
  exact ⟨canonical,parsed,fun _ _ _ _ => wasm_export_safe ok⟩

theorem wasm_hermetic_policy_sound {p m bytes} (ok : checkWasmObject p m bytes = true)
    (guest : p.hermetic = true) :
    bytes = encode m p.shared ∧ parse p bytes = some m ∧ SafeWasmModule p.toPolicy m ∧
    (∀ c ∈ p.funcs, ∀ g ∈ c.grants, ∀ b n, g.region = .static b n → g.writable = false) ∧
    (∀ f ∈ m.funcs, ∀ k, WasmInsn.call k ∈ f.code → k < m.funcs.length) ∧
    ∀ name args mem c, WasmPolicyEntry p.toPolicy name args mem c →
      ∃ s, start m mem name args = .ok s ∧ MemWF p.toPolicy c.external s ∧ ∀ n,
        WasmSafeExec p.toPolicy m (c.grants.filterMap (authority s)) mem.sp c.sig.result.toList n s ∧
        SafeResult p.toPolicy mem.sp c.sig.result.toList (run m s n) := by
  obtain ⟨file,parsed,safe⟩ := checkWasmObject_sound ok
  have h := (protection_checks ok).1 guest
  simp only [checkHermetic,Bool.and_eq_true,List.all_eq_true] at h
  refine ⟨file,parsed,safe,?_,?_,(wasm_checkObject_sound ok).2.2⟩
  · intro c hc g hg b n eq
    simpa [eq] using h.1.1 c hc g hg
  · intro f hf k hk
    simpa using h.2 f hf _ hk

theorem reject_changed_bytes {p m bytes other}
    (ok : checkWasmObject p m bytes = true) (diff : other ≠ bytes) :
    checkWasmObject p m other = false := by
  have eq := (checkWasmObject_sound ok).1
  simp [checkWasmObject, show other ≠ encode m p.shared by rwa [← eq]]


private theorem export_start {p : WasmPolicy} {m name args mem c k s}
    (layout : SafeWasmModule p.toPolicy m) (entry : WasmPolicyEntry p.toPolicy name args mem c)
    (exported : p.exports.lookup name = some k) (started : start m mem name args = .ok s) :
    ∃ f, p.funcs[k]? = some c ∧ m.funcs[k]? = some f ∧ SafeFunc p.toPolicy c f ∧
      args.map Value.ty = f.sig.args ∧ s = entryState f args mem [] := by
  have member : (name,k) ∈ p.exports := by
    obtain ⟨l,r,e,_⟩ := List.lookup_eq_some_iff.mp exported
    simp [e]
  obtain ⟨a,f,idx,found,safe⟩ := layout.exports _ member
  change p.funcs[k]? = some a at idx
  change m.funcs[k]? = some f at found
  obtain ⟨j,lookup,target⟩ := entry.exported
  rw [exported] at lookup
  cases lookup
  rw [target] at idx
  cases idx
  have types := entry.types.trans (congrArg Signature.args safe.abi.symm)
  have pin : s = entryState f args mem [] := by
    simpa [start,layout.abi,exported,found,fetch,types,pure,Except.pure,bind,Except.bind,
      entryState,eq_comm] using started
  exact ⟨f,target,found,safe,types,pin⟩

/-- For each pair of successful starts of a protected export, all
    architectural trace prefixes agree. Public arguments include handle
    addresses and sizes. Memory contents and return values may differ. -/
theorem wasm_const_time_noninterference {p m bytes name args args' mem mem' c k s t}
    (ok : checkWasmObject p m bytes = true)
    (entry : WasmPolicyEntry p.toPolicy name args mem c)
    (entry' : WasmPolicyEntry p.toPolicy name args' mem' c)
    (exported : p.exports.lookup name = some k) (secret : (p.mode k).secret ≠ [])
    (left : start m mem name args = .ok s) (right : start m mem' name args' = .ok t)
    (agree : Ct.Locals (Ct.initial c (p.mode k)) args args') (n : Nat) :
    Ct.trace m n s = Ct.trace m n t := by
  have safe := (checkWasmObject_sound ok).2.2
  obtain ⟨f,idx,found,sf,_,rfl⟩ := export_start safe entry exported left
  obtain ⟨g,_,found',_,_,rfl⟩ := export_start safe entry' exported right
  rw [found] at found'
  cases found'
  have checks := (protection_checks ok).2.1
  have h := List.all_eq_true.mp checks k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp found).choose)
  simp [idx,found,Ct.accepts,secret] at h
  apply Ct.noninterference
  exact .live h.1 (Ct.check_sound h.2) (agree.append _) .nil
    ((entry.layout f sf.abi).size.trans (entry'.layout f sf.abi).size.symm)

/-- A failed export contract reaches literal unreachable through only
    operand reads, integer operations and structured control. -/
theorem wasm_requires_violated_traps {p m bytes name args mem c k s}
    (ok : checkWasmObject p m bytes = true) (entry : WasmPolicyEntry p.toPolicy name args mem c)
    (exported : p.exports.lookup name = some k) (started : start m mem name args = .ok s)
    (bad : Core.evalRequires (fun a => (Guards.value s a).bits) (p.predicates[k]?.getD []) = false) :
    Guards.Traps m s := by
  obtain ⟨f,_,found,_,types,rfl⟩ := export_start (checkWasmObject_sound ok).2.2 entry exported started
  have checks := (protection_checks ok).2.2.2
  have h := List.all_eq_true.mp checks k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp found).choose)
  simp only [found] at h
  exact Guards.checked h (by simp [entryState,← types]) rfl rfl rfl bad

private theorem bounded_checks {p m bytes k r}
    (ok : checkWasmObject p m bytes = true) (tag : (p.mode k).fuel = some r) :
    acyclicCalls m ∧ (p.funcs.zip m.funcs).zipIdx.all fun ((c,f),j) =>
      checkMeter m (fun idx => (p.mode idx).fuel) (helperCosts m) c f (p.mode j).fuel := by
  have bounded : (p.protection.any fun a => a.fuel.isSome) = true := by
    unfold WasmPolicy.mode at tag
    cases h : p.protection[k]? with
    | none => simp [h] at tag
    | some a =>
      simp only [h,Option.getD_some] at tag
      exact List.any_eq_true.mpr ⟨a,List.mem_of_getElem? h,by simp [tag]⟩
  have meters := (protection_checks ok).2.2.1
  simpa only [metersMatch,bounded,↓reduceIte,Bool.not_true,Bool.false_or,Bool.and_eq_true] using meters

theorem wasm_bounded_calls_acyclic {p m bytes k r}
    (ok : checkWasmObject p m bytes = true) (tag : (p.mode k).fuel = some r) :
    WellFounded (Callee m) :=
  acyclicCalls_sound (bounded_checks ok tag).1

private theorem metered_group {p m bytes k r} {root : Func}
    (ok : checkWasmObject p m bytes = true) (tag : (p.mode k).fuel = some r) :
    Fuel.MeteredGroup m (fun idx => (p.mode idx).fuel) r (Fuel.passCost m root) := by
  have layout := (checkWasmObject_sound ok).2.2
  have all := List.all_eq_true.mp (bounded_checks ok tag).2
  refine ⟨fun j fn hmem hfn hfuel => ?_⟩
  have hjLt : j < m.funcs.length := (List.getElem?_eq_some_iff.mp hfn).choose
  have hjPLt : j < p.funcs.length := by rw [← layout.count]; exact hjLt
  let cj := p.funcs[j]
  have hfnEq : m.funcs[j] = fn := Option.some.inj (by rw [← List.getElem?_eq_getElem hjLt, hfn])
  have hpair : (p.funcs.zip m.funcs)[j]? = some (cj, fn) :=
    List.getElem?_eq_some_iff.mpr ⟨by rw [List.length_zip]; omega, by simp [cj, hfnEq]⟩
  have hchk := all ((cj, fn), j) (List.mk_mem_zipIdx_iff_getElem?.mpr hpair)
  simp only [checkMeter, hfuel, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hmet, ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hcode⟩, hne⟩, hfr⟩, _⟩, hready⟩, hbody⟩⟩ := hchk
  refine ⟨hmet, hne, hready, hcode, ?_, Fuel.table_bodyCost_le_passCost hmem hfn⟩
  rw [hfr]
  exact meterCode_sound hbody

private theorem metered_start {p m bytes name args mem c k r s} {F : UInt64}
    (ok : checkWasmObject p m bytes = true) (entry : WasmPolicyEntry p.toPolicy name args mem c)
    (exported : p.exports.lookup name = some k) (tag : (p.mode k).fuel = some r)
    (fuel : args[r]? = some ⟨.i64,F.toNat⟩) (started : start m mem name args = .ok s) :
    s.f.fuel?.isSome ∧ s.f.counter ≠ s.f.fp ∧ callsReady (helperCosts m) s.f ∧
    ∃ t, steps m s 2 = .ok t ∧
      Fuel.Position r (tableMeterOk m (fun idx => (p.mode idx).fuel) r) s.f c.frame ⟨.i64,F.toNat⟩ t ∧
      t.todo.length ≤ s.f.code.length := by
  have layout := (checkWasmObject_sound ok).2.2
  obtain ⟨f,target,found,safe,types,pin⟩ := export_start layout entry exported started
  subst s
  have all := List.all_eq_true.mp (bounded_checks ok tag).2
  have pair : (p.funcs.zip m.funcs)[k]? = some (c,f) := by
    have ⟨pc,hc⟩ := List.getElem?_eq_some_iff.mp target
    have ⟨pf,hf⟩ := List.getElem?_eq_some_iff.mp found
    exact List.getElem?_eq_some_iff.mpr ⟨by rw [List.length_zip]; omega,by simp [hc,hf]⟩
  have check : checkMeter m (fun idx => (p.mode idx).fuel) (helperCosts m) c f (p.mode k).fuel = true :=
    all ((c,f),k) (List.mk_mem_zipIdx_iff_getElem?.mpr pair)
  simp only [checkMeter,tag,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨meter,⟨⟨⟨⟨⟨⟨⟨_,_⟩,code⟩,ne⟩,_⟩,_⟩,ready⟩,body⟩⟩ := check
  let u := entryState f args mem []
  let v : Value := ⟨.i64,F.toNat⟩
  let t := { u with locals := u.locals.set f.counter v,todo := f.code.drop 2 }
  have index : r < args.length := (List.getElem?_eq_some_iff.mp fuel).choose
  have slot : f.counter < u.locals.length := by
    have fp := safe.fp.2
    have len := congrArg List.length types
    rw [List.length_map] at len
    simp only [u,entryState,List.length_append,List.length_map,Func.counter]; omega
  have get : u.locals[r]? = some v := by
    simpa [u,entryState,List.getElem?_append_left index,v] using fuel
  have init : u.todo = .get r :: .set f.counter :: f.code.drop 2 := code
  refine ⟨show f.fuel?.isSome = true by simp [meter],ne,ready,t,?_,?_,?_⟩
  · change steps m u 2 = .ok t
    have live : u.done = false := rfl
    simp [steps,step,resolveGuard,rawStep,live,init,execute,fetch,bind,Except.bind,pure,Except.pure,get,t]
  · exact ⟨rfl,rfl,by change (u.locals.set f.counter v)[f.counter]? = some v; simp [slot],trivial,trivial,meterCode_sound body⟩
  · change (f.code.drop 2).length ≤ f.code.length
    simp

/-- Termination is on the same decoded machine as the safety theorem.
    Instructions after a clean halt stutter. Thus the final state is the
    result both of the bounded interpreter and of the complete step trace. -/
theorem wasm_bounded_export_terminates {p m bytes name args mem c k r} {F : UInt64}
    (ok : checkWasmObject p m bytes = true) (entry : WasmPolicyEntry p.toPolicy name args mem c)
    (exported : p.exports.lookup name = some k) (tag : (p.mode k).fuel = some r)
    (fuel : args[r]? = some ⟨.i64,F.toNat⟩) :
    ∃ s z, start m mem name args = .ok s ∧ MemWF p.toPolicy c.external s ∧
      (∀ n, WasmSafeExec p.toPolicy m (c.grants.filterMap (authority s)) mem.sp c.sig.result.toList n s ∧
        SafeResult p.toPolicy mem.sp c.sig.result.toList (run m s n)) ∧
      (let bound := Fuel.passCost m s.f * (F.toNat + 1)
       run m s bound = .ok (some z) ∧ z.done ∧ z.calls = [] ∧ MemoryOK p.toPolicy mem.sp z.mem ∧
       z.stack.map Value.ty = c.sig.result.toList ∧
       ∀ g ∈ c.external.grants, g.writable = false → ∀ j < (g.region.span s).len,
         z.mem.read ((g.region.span s).base+j) = s.mem.read ((g.region.span s).base+j)) := by
  have layout := (checkWasmObject_sound ok).2.2
  obtain ⟨s,started,wf,state⟩ := layout.start_safe entry
  obtain ⟨meter,ne,ready,t,init,point,le⟩ := metered_start ok entry exported tag fuel started
  have hpass := Fuel.bodyCost_le_passCost m s.f
  let n := Fuel.passCost m s.f * (F.toNat + 1)
  have bound : Fuel.passCost m s.f * F.toNat + t.todo.length * stepCost (helperCosts m) s.f + 8 ≤ n - 2 := by
    have := Nat.mul_le_mul_right (stepCost (helperCosts m) s.f) le
    simp only [Fuel.bodyCost] at hpass
    unfold n; rw [Nat.mul_succ]; omega
  obtain ⟨z,halt,done⟩ := Fuel.finish_by layout (metered_group (root := s.f) ok tag) meter ne ready
    hpass (n-2) (Fuel.after_steps layout state init) point F.toNat_lt le bound
  have eq : steps m s n = .ok z := by
    have h2 : 2 ≤ n := by
      simp only [Fuel.bodyCost] at hpass
      unfold n; rw [Nat.mul_succ]; omega
    rw [← Nat.add_sub_of_le h2, steps_add,init]
    exact halt
  have safe := state.execute_safe layout
  have ⟨calls,clean,result⟩ := (Fuel.after_steps layout state eq).completed done
  exact ⟨s,z,started,wf,fun i => ⟨safe i,(safe i).run_safe⟩,Fuel.run_done eq done,done,
    calls,clean,result,fun _ hg ro _ hj => (safe n).readonly wf eq hg ro hj⟩


/-! ## Shared linear memory -/

/-- Shared addresses are fixed at the export boundary. In particular a
    callee changing its local numbers cannot change the worker's authority. -/
def sharedAt (a : Protection) (c : Contract) (initial : WasmMachine) (j : Nat) : Bool :=
  c.external.grants.any fun g =>
    (a.grant g).volatile && (g.region.span initial).permits j 1

def refresh (a : Protection) (c : Contract) (initial s : WasmMachine) (data : Nat → UInt8) :
    WasmMachine :=
  { s with mem.read := fun j => if sharedAt a c initial j then data j else s.mem.read j }

/-- Ordinary read-only handles may alias. A host granting external write
    access must additionally separate those bytes from protected readers
    and data segments. Other writable regions are already disjoint by MemWF. -/
structure SharedLayout (p : Policy) (a : Protection) (c : Contract) (initial : WasmMachine) : Prop where
  data : ∀ d ∈ p.segments, ∀ j < d.bytes.length, sharedAt a c initial (d.addr+j) = false
  privateReads : ∀ g ∈ c.external.grants, g.writable = false → (a.grant g).volatile = false →
    ∀ j < (g.region.span initial).len, sharedAt a c initial ((g.region.span initial).base+j) = false

def PrivateBytes (a : Protection) (c : Contract) (initial s : WasmMachine) : Prop :=
  ∀ g ∈ c.external.grants, g.writable = false → (a.grant g).volatile = false →
    ∀ j < (g.region.span initial).len,
      s.mem.read ((g.region.span initial).base+j) = initial.mem.read ((g.region.span initial).base+j)

/-- Quantify afresh before each instruction, including calls and returns.
    A failed guard performs no access. On normal completion the shadow stack
    has its original height and the result has the declared signature. -/
def WasmConcurrentSafe (p : Policy) (m : WasmModule) (a : Protection) (c : Contract)
    (initial : WasmMachine) : Nat → WasmMachine → Prop
  | 0, s => PrivateBytes a c initial s ∧
      SafeState p (c.grants.filterMap (authority initial)) initial.mem.sp c.sig.result.toList s
  | n+1, s => PrivateBytes a c initial s ∧
    if s.done then s.calls = [] ∧ MemoryOK p initial.mem.sp s.mem ∧
      s.stack.map Value.ty = c.sig.result.toList
    else ∀ data : Nat → UInt8,
      let t := refresh a c initial s data
      PrivateBytes a c initial t ∧ (∀ j ≥ p.floor, t.mem.read j = s.mem.read j) ∧
      (step m t = .error .explicit ∨ ∃ z, step m t = .ok z ∧
        StepEffects p m (c.grants.filterMap (authority initial)) initial.mem.sp t z ∧
        WasmConcurrentSafe p m a c initial n z)

section
variable {p : Policy} {m : WasmModule} {a : Protection} {c : Contract}
    {initial s : WasmMachine} {data : Nat → UInt8}

theorem refresh_volatile {g j} (hg : g ∈ c.external.grants)
    (shared : (a.grant g).volatile = true) (hj : j < (g.region.span initial).len) :
    let addr := (g.region.span initial).base+j
    (refresh a c initial s data).mem.read addr = data addr := by
  have yes : sharedAt a c initial ((g.region.span initial).base+j) := by
    refine List.any_eq_true.mpr ⟨g,hg,?_⟩
    simp [shared,Span.permits]
    omega
  simp [refresh,yes]

theorem refresh_stack {j} (wf : MemWF p c.external initial) (above : p.floor ≤ j) :
    (refresh a c initial s data).mem.read j = s.mem.read j := by
  have no : sharedAt a c initial j = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨g,mem,ok⟩ := List.any_eq_true.mp yes
    have := wf.external_bounds mem
    simp only [Span.permits,Bool.and_eq_true,decide_eq_true_eq] at ok
    omega
  simp [refresh,no]

private theorem refresh_state {limits root result}
    (sep : SharedLayout p a c initial) (safe : SafeState p limits root result s) :
    SafeState p limits root result (refresh a c initial s data) := by
  have change {sp} (ok : MemoryOK p sp s.mem) :
      MemoryOK p sp (refresh a c initial s data).mem := by
    refine ⟨ok.size,ok.pointer,fun d hd j hj => ?_⟩
    simp [refresh,sep.data d hd j hj,ok.data d hd j hj]
  cases safe with
  | running atCode calls =>
    exact .running ⟨atCode.toActive.change _ (change atCode.memory),atCode.code,atCode.sub⟩ calls
  | returning live head ty ok calls => exact .returning live head ty (change ok) calls
  | tailCalling live head mem safeC scope wf ops hsp lv body calls =>
    exact .tailCalling live head mem safeC (scope.copy fun _ _ => rfl)
      (wf.change (change ⟨wf.size, rfl, wf.rodata⟩) fun g _ => by cases g.region <;> rfl)
      ⟨ops.types, ops.height, ops.origins⟩ hsp lv body calls
  | finished done calls ok ty => exact .finished done calls (change ok) ty

private theorem concurrent (layout : SafeWasmModule p m)
    (wf : MemWF p c.external initial) (sep : SharedLayout p a c initial)
    (safe : SafeState p (c.grants.filterMap (authority initial)) initial.mem.sp c.sig.result.toList s)
    (keep : PrivateBytes a c initial s) (n : Nat) : WasmConcurrentSafe p m a c initial n s := by
  induction n generalizing s with
  | zero => exact ⟨keep,safe⟩
  | succ n ih =>
    rw [WasmConcurrentSafe]
    refine ⟨keep,?_⟩
    split
    · exact safe.completed (by assumption)
    · rename_i live
      intro data
      let t := refresh a c initial s data
      have state : SafeState p _ _ _ t := refresh_state sep safe
      have same : PrivateBytes a c initial t := by
        intro g hg ro fixed j hj
        simp [t,refresh,sep.privateReads g hg ro fixed j hj,keep g hg ro fixed j hj]
      refine ⟨same,fun _ hj => refresh_stack wf hj,?_⟩
      have running : t.done = false := Bool.eq_false_iff.mpr live
      rcases state.step_safe layout running with trap | ⟨z,next,eff,post⟩
      · exact .inl trap
      refine .inr ⟨z,next,eff,ih post ?_⟩
      intro g hg ro fixed j hj
      refine Eq.trans ?_ (same g hg ro fixed j hj)
      apply Classical.byContradiction
      intro diff
      have eq : steps m t 1 = .ok z := by simp [steps,next,bind,Except.bind]
      exact write_disjoint wf hg ro hj ((state.execute_safe layout 1).changed_byte eq diff)

end

theorem wasm_export_safe_concurrent {p m bytes name args mem c k}
    (ok : checkWasmObject p m bytes = true) (entry : WasmPolicyEntry p.toPolicy name args mem c)
    (exported : p.exports.lookup name = some k)
    (sep : ∀ f : Func, f.sig = c.sig →
      SharedLayout p.toPolicy (p.mode k) c (entryState f args mem [])) :
    ∃ s, start m mem name args = .ok s ∧ MemWF p.toPolicy c.external s ∧
      ∀ n, WasmConcurrentSafe p.toPolicy m (p.mode k) c s n s := by
  have layout := (checkWasmObject_sound ok).2.2
  obtain ⟨s,started,wf,state⟩ := layout.start_safe entry
  obtain ⟨f,_,_,safe,_,pin⟩ := export_start layout entry exported started
  subst s
  exact ⟨_,started,wf,concurrent layout wf (sep f safe.abi) state (fun _ _ _ _ _ _ => rfl)⟩

end MallowCert.Wasm
