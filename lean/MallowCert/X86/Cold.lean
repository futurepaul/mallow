import MallowCert.X86.State
import MallowCert.Core.ColdFrame
import MallowCert.Mach

namespace MallowCert.X86.Cold
open Core.ColdFrame

def count := 15
def registers := (List.range count).map fun i => Fin.ofNat 32 (i+1)
def bank (s : MachineState) : Bank := fun i => (s.vregs (Fin.ofNat 32 (i+1))).truncate 64

def coldAt (prog : Array Insn) (pc : Nat) : Bool :=
  match prog[pc]? with
  | some (.callSafe _ _ _ false result) => result.cold
  | _ => false

def writes (code : Array MachInsn) (prog : Array Insn) (pc : Nat) (r : Fin 32) : Bool :=
  match code[pc]? with
  | some (.callSafe ..) => !coldAt prog pc
  | some i => i.vectorDst == some r
  | none => false

def saved (code : Array MachInsn) (prog : Array Insn) :=
  selected registers 0 code.size (writes code prog)

section
variable (xs : List (Fin 32))

def lane (frame : Nat) (save : Bool) (v : Mach.VecOperand) (m : Mach.VecMem) : Action :=
  let j := xs.idxOf v.index
  if m.addr.base == some .rsp && m.addr.index.isNone && m.addr.globalRid.isNone &&
      m.bytes == 8 && v.w == .w128 && j < xs.length &&
      m.addr.disp.toInt + 8 * ((j : Int)+1) == frame then
    if save then .save j else .restore j
  else .invalid

def plain (frame : Nat) (early : Bool) (i : Insn) : Action :=
  let endAt := fun (off : Int) (size : Nat) =>
    if off + size + 8*xs.length ≤ (frame : Int) then Action.body else .invalid
  match i with
  | .stackStore _ _ true => .enter
  | .movReg w d _ => if early && w == .w64 && d == .rbp then .enter else .body
  | .stackLoad _ _ true => .leave
  | .adjRsp d => if d == frame then .leave else if d == -(frame : Int) then .enter else .invalid
  | .vecStore _ m => if m.stack then endAt m.addr.disp m.size.bytes else .body
  | .stackStore _ d false => endAt d 8
  | .stackZero n => endAt 0 n
  | .tailCallTable .. | .callSafe _ _ _ true _ => .invalid
  | .ret => .ret
  | _ => .body

def action (frame : Nat) (early : Bool) (i : MachInsn) : Action :=
  match i with
  | .vecStore .movsd false r m =>
    if m.addr.base == some .rsp then lane xs frame true r m else plain xs frame early i.toInsn
  | .vecLoad .movsd false r m =>
    if m.addr.base == some .rsp then lane xs frame false r m else plain xs frame early i.toInsn
  | _ => plain xs frame early i.toInsn

def row (code : Array MachInsn) (frame start pc : Nat) : Row :=
  match code[pc]? with
  | none => ⟨.invalid,[]⟩
  | some i => ⟨action xs frame (pc < start) i, fuelSucc pc i.toInsn⟩

def layout (code : Array MachInsn) : Option (Nat × Nat × Nat) := Id.run do
  let mut pushes := 0
  for pc in [:code.size] do
    match code[pc]? with
    | some (.stackStore _ _ true) => pushes := pushes+1
    | some (.movReg .w64 .rbp _) => continue
    | some (.adjRsp d) => return some (pc,(-d.toInt).toNat,pushes)
    | _ => return some (pc,0,pushes)
  return none

def valid (code : Array MachInsn) (arrays : List StackArray) : Bool :=
  match layout code with
  | none => false
  | some (pc,frame,pushes) =>
    frame ≥ xs.length*8 && arrays.all (fun a => a.base + a.len + 8*(pushes+xs.length) ≤ (0 : Int)) &&
      check xs.length 0 code.size (row xs code frame pc)

theorem restores_xmm {code arrays pc frame pushes entry exit s}
    (ok : valid xs code arrays = true) (shape : layout code = some (pc,frame,pushes))
    (run : Reach (row xs code frame pc) 0 entry exit s)
    (ret : (row xs code frame pc exit).action = .ret) :
    ∀ i < xs.length, s.reg i = entry i := by
  simp only [valid,shape,Bool.and_eq_true] at ok
  exact restored ok.2 run ret

/-- Concrete payload semantics for the scalar frame projection. -/
private theorem andLow (x : BitVec 64) : x &&& 18446744073709551615#64 = x := by
  change x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

theorem callVectors_cold {s : MachineState} {bound : RetBound} {i : Fin 32}
    (cold : bound.cold = true) (lo : 0 < i.val) (hi : i.val ≤ 15) :
    ((s.callVectors bound) i).truncate 64 = (s.vregs i).truncate 64 := by
  simp [MachineState.callVectors,cold,lo,hi,BitVec.truncate,BitVec.setWidth_or,BitVec.setWidth_and,andLow]

theorem store_payload {s t : MachineState} {code : Array MachInsn} {rid} {v : Mach.VecOperand} {m : Mach.VecMem}
    (atPc : code[s.pc]? = some (.vecStore .movsd false v m)) (stack : m.toMem.stack = true)
    (width : m.bytes = 8) (run : stepScalar code s rid = .next t) :
    t.slots (s.mem.spDelta + m.toMem.addr.disp) = some ((s.vregs v.index).truncate 64) := by
  have size : m.toMem.size.bytes = 8 := by simp [Mach.VecMem.toMem,width,VecWidth.bytes,Width.bytes]
  simp only [stepScalar,stepConcrete,scalarOracle,Array.getElem?_map,atPc,Option.map_some,
    MachInsn.toInsn,Insn.stackSafe,Bool.not_true,Bool.false_eq_true,stack,↓reduceIte] at run
  split at run <;> try contradiction
  cases run
  have ni : (MachInsn.vecStore .movsd false v m).integerResult s rid = none := by rfl
  have res : (MachInsn.vecStore .movsd false v m).scalarResult s rid = some {bank := s.vregs, data := s.vregs v.index} := by rfl
  simp [MachineState.vecStoreSlot,VecMem.disjoint,size,ni,res,MachInsn.commitVector]
  omega

theorem load_payload {s t : MachineState} {code : Array MachInsn} {rid} {v : Mach.VecOperand} {m : Mach.VecMem}
    (atPc : code[s.pc]? = some (.vecLoad .movsd false v m)) (stack : m.toMem.stack = true)
    (width : m.bytes = 8) {x} (slot : s.slots (s.mem.spDelta + m.toMem.addr.disp) = some x)
    (run : stepScalar code s rid = .next t) : (t.vregs v.index).truncate 64 = x := by
  simp only [stepScalar,stepConcrete,scalarOracle,Array.getElem?_map,atPc,Option.map_some,
    MachInsn.toInsn,Insn.stackSafe,Bool.not_true,Bool.false_eq_true,↓reduceIte] at run
  split at run <;> try contradiction
  cases run
  have ni : (MachInsn.vecLoad .movsd false v m).integerResult s rid = none := by
    unfold MachInsn.integerResult
    simp only [MachInsn.simdRow,Option.bind_some,Mach.SimdRow.resolve]
    cases s.vectorRead m.toMem rid <;> rfl
  simp only [MachineState.vecStep,MachInsn.commitVector,MachInsn.vectorDst,ni,beq_self_eq_true,MachInsn.scalarResult,
    Mach.fpRow,stack,slot,width,↓reduceIte]
  change (if v.index == v.index then ((s.vregs v.index &&& ~~~(0xffffffffffffffffffffffffffffffff#512)) &&& ~~~(0xffffffffffffffff#512)) |||
    (x.toNat.toUInt64.toBitVec.zeroExtend 512 &&& 0xffffffffffffffff#512) else s.vregs v.index).truncate 64 = x
  simp [BitVec.truncate,BitVec.setWidth_or,BitVec.setWidth_and,BitVec.zeroExtend,andLow]


def compactBank (s : MachineState) : Bank := fun i => (s.vregs (xs.getD i 0)).truncate 64

abbrev atSlot (f : Nat) (s : MachineState) (i : Nat) : Int :=
  s.mem.spDelta + f - 8 * ((i : Int) + 1)

def slots (f : Nat) (s : MachineState) : Slots := fun i => s.slots (atSlot f s i)

private theorem masked {n wr lane reg k z m j s t}
    (h : maskedLanes n wr lane reg k z m j s = some t) (f : Nat) :
    slots f t = slots f s := by
  induction j generalizing s with
  | zero => cases h; rfl
  | succ j ih =>
    rw [maskedLanes] at h
    dsimp only at h
    split at h
    · split at h <;> (have hh := ih h; exact hh)
    · split at h
      · contradiction
      split at h
      · contradiction
      split at h <;> (have hh := ih h; exact hh)

def ArrayBound (f : Nat) (s : MachineState) : Insn → Prop
  | .arrStore m .. => m.stackAddr s + m.width.bytes + 8*xs.length ≤ s.mem.spDelta + (f : Int)
  | _ => True

private theorem mark_sp {addr rid mem t}
    (h : stepConcrete.mark addr rid mem = some t) : t.spDelta = mem.spDelta := by
  induction rid with
  | zero => contradiction
  | succ rid ih =>
    rw [stepConcrete.mark] at h
    split at h
    · split at h
      · cases h; rfl
      exact ih h
    exact ih h

private theorem unmark_sp {s addr rid mem t}
    (h : stepConcrete.unmark s addr rid mem = some t) : t.spDelta = mem.spDelta := by
  induction rid with
  | zero => contradiction
  | succ rid ih =>
    rw [stepConcrete.unmark] at h
    split at h
    · split at h
      · cases h; rfl
      exact ih h
    exact ih h

variable {xs}

private theorem plain_step {prog s rid i t f early}
    (frame : xs.length*8 ≤ f) (fetch : prog[s.pc]? = some i)
    (bounds : ArrayBound xs f s i) (ok : allowed xs.length (plain xs f early i) = true)
    (run : stepConcrete prog s rid = .next t) :
    Effect xs.length (compactBank xs s) (compactBank xs t) (slots f s) (slots f t) (plain xs f early i) := by
  simp only [stepConcrete,fetch] at run
  split at run
  · contradiction
  rename_i safe
  cases i <;> try dsimp only at run
  case stackStore r d push =>
    cases push <;> simp only [plain,Bool.false_eq_true,↓reduceIte] at ok run ⊢ <;> split at run <;> try contradiction
    · split at ok <;> try contradiction
      rename_i fit
      cases run
      rw [ite_eq_left fit]
      intro j hj
      simp only [slots,atSlot,setSlot]
      split <;> first | rfl | omega
    · cases run; exact fun _ _ => rfl
  case stackLoad r d pop =>
    cases pop <;> simp only [plain] at ok ⊢ <;> split at run <;> try contradiction
    all_goals split at run <;> try contradiction
    all_goals cases run
    · intro j hj
      simp [slots,atSlot,keepSlots]; omega
    · exact fun _ _ => rfl
  case adjRsp =>
    simp only [plain] at ok ⊢
    split at ok
    · rename_i h; rw [ite_eq_left h]; cases run; exact fun _ _ => rfl
    · rename_i h; rw [ite_eq_right h]
      split at ok <;> try contradiction
      rename_i h'; rw [ite_eq_left h']; cases run; exact fun _ _ => rfl
  case movReg =>
    simp only [plain] at ok ⊢
    split at run <;> try contradiction
    cases run
    split <;> exact fun _ _ => rfl
  case stackZero =>
    simp only [plain] at ok ⊢
    split at run <;> try contradiction
    split at ok <;> try contradiction
    rename_i fit
    rw [ite_eq_left fit]
    cases run
    intro j hj
    simp only [slots,atSlot]
    split <;> first | rfl | omega
  case arrStore =>
    split at run <;> try contradiction
    cases run
    intro j hj
    simp only [ArrayBound] at bounds
    simp [MachineState.storeArray,slots,atSlot]; omega
  case maskedMove =>
    split at run <;> try contradiction
    rename_i h
    cases run
    exact fun j _ => congrFun (masked h f) j
  case vecStore a m =>
    simp only [plain] at ok ⊢
    split at run
    · rename_i stack
      simp only [stack,↓reduceIte] at ok ⊢
      split at ok <;> try contradiction
      rename_i fit
      rw [ite_eq_left fit]
      split at run <;> try contradiction
      cases run
      intro j hj
      have dj : m.disjoint s.mem.spDelta (atSlot f s j) = true := by
        simp only [VecMem.disjoint,atSlot,decide_eq_true_eq]
        omega
      change s.vecStoreSlot m (atSlot f s j) = _
      simp only [MachineState.vecStoreSlot,dj,↓reduceIte]
      rfl
    · rename_i ns
      rw [ite_eq_right ns]
      split at run <;> try contradiction
      split at run <;> try contradiction
      cases run; exact fun _ _ => rfl
  case ioSubmit =>
    split at run <;> try contradiction
    rename_i h
    cases run
    intro j _
    simp only [slots,atSlot,mark_sp h]
  case ioReclaim =>
    split at run <;> try contradiction
    rename_i h
    cases run
    intro j _
    simp only [slots,atSlot,unmark_sp h]
  case callSafe _ _ _ tail _ =>
    cases tail <;> try contradiction
    split at run <;> try contradiction
    split at run <;> try contradiction
    cases run; exact fun _ _ => rfl
  all_goals
    repeat' first | contradiction | (cases run; exact fun _ _ => rfl) | split at run

private theorem lane_info {f save v m} (ok : allowed xs.length (lane xs f save v m) = true) :
    m.toMem.stack = true ∧ m.bytes = 8 ∧ xs.idxOf v.index < xs.length ∧
    m.toMem.addr.disp + 8 * ((xs.idxOf v.index : Int)+1) = f ∧
    lane xs f save v m = (if save then .save (xs.idxOf v.index) else .restore (xs.idxOf v.index)) := by
  simp only [lane] at ok ⊢
  split at ok <;> try contradiction
  rename_i good
  rw [ite_eq_left good]
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Option.isNone_iff_eq_none] at good
  obtain ⟨⟨⟨⟨⟨⟨base,idx⟩,glob⟩,width⟩,_⟩,hi⟩,disp⟩ := good
  exact ⟨by simp [VecMem.stack,Mach.VecMem.toMem,Mach.Address.toMem,base,idx,glob],width,hi,disp,rfl⟩

variable (nd : xs.Nodup)
include nd in
private theorem save_step {code s t rid v m f}
    (fetch : code[s.pc]? = some (.vecStore .movsd false v m))
    (ok : allowed xs.length (lane xs f true v m) = true)
    (run : stepScalar code s rid = .next t) :
    Effect xs.length (compactBank xs s) (compactBank xs t) (slots f s) (slots f t) (lane xs f true v m) := by
  obtain ⟨stack,w,hi,disp,act⟩ := lane_info ok
  have data := store_payload fetch stack w run
  have width : m.toMem.size.bytes = 8 := by simp [Mach.VecMem.toMem,w,VecWidth.bytes,Width.bytes]
  simp only [stepScalar,stepConcrete,scalarOracle,Array.getElem?_map,fetch,Option.map_some,
    MachInsn.toInsn,Insn.stackSafe,Bool.not_true,Bool.false_eq_true,stack,↓reduceIte] at run
  split at run <;> try contradiction
  cases run
  rw [act]
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · unfold slots
    have off : atSlot f s (xs.idxOf v.index) = s.mem.spDelta + m.toMem.addr.disp := by
      unfold atSlot; omega
    simp only [atSlot] at off ⊢
    rw [off,compactBank,(index_iff nd hi 0 v.index hi).mpr rfl]
    exact data
  · intro j hj
    have dj : m.toMem.disjoint s.mem.spDelta (atSlot f s j) = true := by
      simp only [VecMem.disjoint,atSlot,decide_eq_true_eq,width]
      omega
    unfold slots
    simp only [MachineState.vecStoreSlot,atSlot] at *
    simp only [dj,↓reduceIte]

include nd in
private theorem load_step {code s t rid v m f}
    (fetch : code[s.pc]? = some (.vecLoad .movsd false v m))
    (ok : allowed xs.length (lane xs f false v m) = true)
    (run : stepScalar code s rid = .next t) :
    Effect xs.length (compactBank xs s) (compactBank xs t) (slots f s) (slots f t) (lane xs f false v m) := by
  obtain ⟨stack,w,hi,disp,act⟩ := lane_info ok
  have off : atSlot f s (xs.idxOf v.index) = s.mem.spDelta + m.toMem.addr.disp := by
    unfold atSlot; omega
  rw [act]
  refine ⟨?_,?_,?_⟩
  · intro x slot i h ne
    rw [slots,off] at slot
    have neq := mt (index_iff nd h 0 v.index hi).mp ne
    simp only [stepScalar,stepConcrete,scalarOracle,Array.getElem?_map,fetch,Option.map_some,
      MachInsn.toInsn,Insn.stackSafe,Bool.not_true,Bool.false_eq_true,↓reduceIte] at run
    split at run <;> try contradiction
    cases run
    have ni : (MachInsn.vecLoad .movsd false v m).integerResult s rid = none := by
      unfold MachInsn.integerResult
      simp only [MachInsn.simdRow,Option.bind_some,Mach.SimdRow.resolve]
      cases s.vectorRead m.toMem rid <;> rfl
    simp only [compactBank,MachineState.vecStep,MachInsn.commitVector,MachInsn.vectorDst,ni,beq_self_eq_true,MachInsn.scalarResult,
      Mach.fpRow,stack,w,↓reduceIte]
    rw [slot]
    simp only [Option.some.injEq,beq_iff_eq,Ne.symm neq,↓reduceIte]
    split <;> simp [BitVec.truncate]
  · intro x hx
    rw [compactBank,(index_iff nd hi 0 v.index hi).mpr rfl]
    rw [slots,off] at hx
    exact load_payload fetch stack w hx run
  · simp only [stepScalar,stepConcrete,scalarOracle,Array.getElem?_map,fetch,Option.map_some,
      MachInsn.toInsn,Insn.stackSafe,Bool.not_true,Bool.false_eq_true,↓reduceIte] at run
    split at run <;> try contradiction
    cases run
    exact fun _ _ _ => rfl

/-- Check indexed stack writes against the frame depth at the actual PC.
    This binds the earlier layout check to the expanded safety certificate. -/
def verified (xs : List (Fin 32)) (code : Array MachInsn) (cert : Certificate) : Bool :=
  valid xs code cert.arrays && match layout code with
  | none => false
  | some (_,f,_) => (List.range code.size).all fun pc =>
    match code[pc]?, cert.invs[pc]? with
    | some i, some a =>
      match i.toInsn with
      | .arrStore m .. => checkArray cert.arrays a m &&
          cert.arrays.all fun q => q.base + q.len + 8*xs.length ≤ a.spDelta + (f : Int)
      | _ => true
    | _,_ => false

private theorem array_bound {code cert start f pushes s i a env}
    (checked : verified xs code cert = true) (shape : layout code = some (start,f,pushes))
    (fetch : code[s.pc]? = some i) (inv : cert.invs[s.pc]? = some a)
    (hs : Satisfies cert.maxRid cert.globals s a env) :
    ArrayBound xs f s i.toInsn := by
  simp only [verified,shape,Bool.and_eq_true,List.all_eq_true] at checked
  have check := checked.2 s.pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp fetch).choose)
  simp only [fetch,inv] at check
  generalize i.toInsn = op at check ⊢
  cases op <;> try trivial
  simp only [ArrayBound,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at check ⊢
  obtain ⟨_,⟨q,hq,_,hi⟩,_⟩ := checkArray_sound hs check.1
  have := check.2 q hq
  rw [hs.spDelta]
  omega

include nd in
private theorem native_step {code cert start f pushes s i t a env}
    (checked : verified xs code cert = true) (shape : layout code = some (start,f,pushes))
    (fetch : code[s.pc]? = some i) (inv : cert.invs[s.pc]? = some a)
    (hs : Satisfies cert.maxRid cert.globals s a env)
    (ok : allowed xs.length (action xs f (s.pc < start) i) = true)
    (run : stepScalar code s cert.maxRid = .next t) :
    Effect xs.length (compactBank xs s) (compactBank xs t) (slots f s) (slots f t) (action xs f (s.pc < start) i) := by
  have ordinary (good : allowed xs.length (plain xs f (s.pc < start) i.toInsn) = true) :
      Effect xs.length (compactBank xs s) (compactBank xs t) (slots f s) (slots f t) (plain xs f (s.pc < start) i.toInsn) := by
    have size := (Bool.and_eq_true_iff.mp checked).1
    simp only [valid,shape,Bool.and_eq_true,decide_eq_true_eq] at size
    have atPc : (code.map (·.toInsn))[(scalarOracle code s cert.maxRid).pc]? = some i.toInsn := by
      change (code.map (·.toInsn))[s.pc]? = _
      simp [fetch]
    have bound := array_bound checked shape fetch inv hs
    have bs : ArrayBound xs f (scalarOracle code s cert.maxRid) i.toInsn := by
      generalize i.toInsn = op at bound ⊢
      cases op <;> exact bound
    have result := plain_step (s := scalarOracle code s cert.maxRid) (rid := cert.maxRid) size.1.1 atPc bs good run
    exact result
  revert ok
  unfold action
  split
  · split
    · exact fun ok => save_step nd fetch ok run
    exact ordinary
  · split
    · exact fun ok => load_step nd fetch ok run
    exact ordinary
  exact ordinary

/-- An ordinary instruction uses the scalar payload oracle. Completed calls
    preserve the caller's frame. Certified cold calls also preserve the
    protected low lanes, as proved recursively in ColdSound. -/
inductive Next (prog : Array Insn) (code : Array MachInsn) (cert : Certificate) : Nat → MachineState → Nat → MachineState → Prop
  | localStep {s t i a env} : code[s.pc]? = some i → prog[s.pc]? = some i.toInsn → cert.invs[s.pc]? = some a →
      Satisfies cert.maxRid cert.globals s a env → stepScalar code s cert.maxRid = .next t →
      Next prog code cert s.pc s t.pc t
  | call {s t : MachineState} {id io args} : code[s.pc]? = some (.callSafe id io args false) →
      t.pc = s.pc+1 → t.mem.spDelta = s.mem.spDelta →
      (∀ k, s.mem.spDelta ≤ k → t.slots k = s.slots k) →
      (coldAt prog s.pc = true → ∀ r ∈ registers, (t.vregs r).truncate 64 = (s.vregs r).truncate 64) →
      Next prog code cert s.pc s t.pc t

include nd in
private theorem restores_selected {prog code cert start f pushes entry exit t}
    (checked : verified xs code cert = true) (shape : layout code = some (start,f,pushes))
    (run : Path (row xs code f start) (Next prog code cert) 0 entry exit t)
    (ret : code[exit]? = some .ret) : ∀ i < xs.length, compactBank xs t i = compactBank xs entry i := by
  have validCode := (Bool.and_eq_true_iff.mp checked).1
  simp only [valid,shape,Bool.and_eq_true,decide_eq_true_eq] at validCode
  refine native_restored (compactBank xs) (slots f) validCode.2 run ?_ (by simp [row,ret,action,plain,MachInsn.toInsn])
  intro pc s dst u step ok
  cases step with
  | localStep fetch _ inv hs st =>
    simp only [row,fetch] at ok ⊢
    exact native_step nd checked shape fetch inv hs ok st
  | call fetch _ sp keep _ =>
    simp only [row,fetch,action,MachInsn.toInsn,plain,Effect]
    intro i hi
    have size := validCode.1.1
    simp only [slots,atSlot,sp]
    apply keep
    omega

private theorem step_edge {p s rid i t} (fetch : p[s.pc]? = some i)
    (run : stepConcrete p s rid = .next t) : t.pc ∈ fuelSucc s.pc i := by
  simp only [stepConcrete,fetch] at run
  split at run <;> try contradiction
  cases i <;> try dsimp only at run
  all_goals
    repeat' first
      | contradiction
      | (cases run; exact List.mem_singleton_self _)
      | (cases run; solve | simp [fuelSucc,Array.mem_toList_iff,Array.getElem_mem])
      | split at run

theorem next_edge {prog code cert f start pc s dst t} (h : Next prog code cert pc s dst t) :
    dst ∈ (row xs code f start pc).succ := by
  cases h with
  | @localStep s t i _ _ fetch _ _ _ run =>
    simp only [row,fetch]
    have atPc : (code.map (·.toInsn))[(scalarOracle code s cert.maxRid).pc]? = some i.toInsn := by
      change (code.map (·.toInsn))[s.pc]? = _
      simp [fetch]
    exact step_edge (s := scalarOracle code s cert.maxRid) (rid := cert.maxRid) atPc run
  | call fetch pc _ _ _ => simp [row,fetch,pc,MachInsn.toInsn,fuelSucc]

end

private theorem masked_keep {n wr lane reg k z m j s t r}
    (ok : wr = true ∨ reg ≠ r) (h : maskedLanes n wr lane reg k z m j s = some t) :
    t.vregs r = s.vregs r := by
  induction j generalizing s with
  | zero => cases h; rfl
  | succ j ih =>
    rw [maskedLanes] at h
    dsimp only at h
    split at h
    · split at h
      · rw [ih h]
        have ne : r ≠ reg := Ne.symm (ok.resolve_left (by simp_all))
        simp only [MachineState.putLane,beq_iff_eq,ne,↓reduceIte]
      exact ih h
    · split at h
      · contradiction
      split at h
      · contradiction
      split at h
      · have same := ih h; exact same
      rw [ih h]
      have ne : r ≠ reg := Ne.symm (ok.resolve_left (by simp_all))
      simp only [MachineState.putLane,beq_iff_eq,ne,↓reduceIte]

private theorem quiet {p s t rid r i} (get : p[s.pc]? = some i)
    (noCall : ∀ name io args tail res, i ≠ Insn.callSafe name io args tail res)
    (mask : ∀ wr l d k z m, i = Insn.maskedMove wr l d k z m → wr = true ∨ d ≠ r)
    (same : ((s.vecOracle s.vecCount).bank r).truncate 64 = (s.vregs r).truncate 64)
    (run : stepConcrete p s rid = .next t) :
    (t.vregs r).truncate 64 = (s.vregs r).truncate 64 := by
  simp only [stepConcrete,get] at run
  split at run <;> try contradiction
  cases i <;> try dsimp only at run
  case callSafe => exact False.elim (noCall _ _ _ _ _ rfl)
  case maskedMove =>
    split at run <;> try contradiction
    rename_i h
    cases run
    have same := masked_keep (mask _ _ _ _ _ _ rfl) h
    exact congrArg (BitVec.truncate 64) same
  all_goals repeat' first | contradiction | (cases run; first | rfl | exact same) | split at run

private theorem untouched {code prog s t rid i r}
    (get : code[s.pc]? = some i) (fetch : prog[s.pc]? = some i.toInsn)
    (keep : writes code prog s.pc r = false) (run : stepScalar code s rid = .next t) :
    (t.vregs r).truncate 64 = (s.vregs r).truncate 64 := by
  have no : i.vectorDst ≠ some r ∧
      (∀ name io args tail res, i.toInsn ≠ Insn.callSafe name io args tail res) ∧
      (∀ wr l d k z m, i.toInsn = Insn.maskedMove wr l d k z m → wr = true ∨ d ≠ r) := by
    cases i <;> simp [writes,get,coldAt,fetch,MachInsn.vectorDst,MachInsn.toInsn] at keep ⊢
    case scalarReg op _ _ _ | scalarMem op _ _ => cases op <;> simp [Mach.ScalarOp.project]
    case callSafe tail => cases tail <;> contradiction
    case vecLoadMasked => grind
    all_goals first | exact keep | simp_all [RetBound.none] | skip
    all_goals repeat' first | split | constructor | intro
    all_goals try contradiction
  have hit : (code.map (·.toInsn))[(scalarOracle code s rid).pc]? = some i.toInsn := by
    change (code.map (·.toInsn))[s.pc]? = _
    simp [get]
  refine quiet (s := scalarOracle code s rid) hit no.2.1 no.2.2 ?_ run
  simp only [scalarOracle,get,↓reduceIte,MachInsn.commitVector,beq_iff_eq,no.1]
  split <;> simp [BitVec.truncate]

theorem concrete_xmm {prog code cert start f pushes entry exit t}
    (checked : verified (saved code prog) code cert = true) (shape : layout code = some (start,f,pushes))
    (run : Core.ColdFrame.Exec (Next prog code cert) 0 entry exit t)
    (ret : code[exit]? = some .ret) : ∀ i < count, bank t i = bank entry i := by
  have nd : (saved code prog).Nodup := List.Pairwise.filter _ (show registers.Nodup by decide)
  have path := run.path (next_edge (xs := saved code prog) (f := f) (start := start))
  have result := restores_selected nd checked shape path ret
  have ok := (Bool.and_eq_true_iff.mp checked).1
  simp only [valid,shape,Bool.and_eq_true] at ok
  have all := complete (fun s : MachineState => fun r => (s.vregs r).truncate 64) 0 ok.2 path result
  have keep : ∀ r ∈ registers, (t.vregs r).truncate 64 = (entry.vregs r).truncate 64 := by
    apply all
    intro pc s dst u st r hr hw
    cases st with
    | localStep get fetch _ _ step => exact untouched get fetch hw step
    | call get _ _ _ cold => exact cold (by simpa [writes,get] using hw) r hr
  exact fun i hi => keep _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

end MallowCert.X86.Cold
