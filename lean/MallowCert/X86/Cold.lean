import MallowCert.X86.State
import MallowCert.Core.ColdFrame
import MallowCert.Mach

namespace MallowCert.X86.Cold
open Core.ColdFrame

def count := 15

def lane (frame : Nat) (save : Bool) (v : Mach.VecOperand) (m : Mach.VecMem) : Action :=
  let r := v.number.toNat
  if m.addr.base == some .rsp && m.addr.index.isNone && m.addr.globalRid.isNone &&
      m.bytes == 8 && v.w == .w128 && 1 ≤ r && r ≤ count &&
      m.addr.disp.toInt + 8 * (r : Int) == frame then
    if save then .save (r-1) else .restore (r-1)
  else .invalid

def plain (frame : Nat) (early : Bool) (i : Insn) : Action :=
  let endAt := fun (off : Int) (size : Nat) =>
    if off + size + 8*count ≤ (frame : Int) then Action.body else .invalid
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
    if m.addr.base == some .rsp then lane frame true r m else plain frame early i.toInsn
  | .vecLoad .movsd false r m =>
    if m.addr.base == some .rsp then lane frame false r m else plain frame early i.toInsn
  | _ => plain frame early i.toInsn

def row (code : Array MachInsn) (frame start pc : Nat) : Row :=
  match code[pc]? with
  | none => ⟨.invalid,[]⟩
  | some i => ⟨action frame (pc < start) i, fuelSucc pc i.toInsn⟩

def layout (code : Array MachInsn) : Option (Nat × Nat × Nat) := Id.run do
  let mut pushes := 0
  for pc in [:code.size] do
    match code[pc]? with
    | some (.stackStore _ _ true) => pushes := pushes+1
    | some (.movReg .w64 .rbp _) => continue
    | some (.adjRsp d) => return some (pc,(-d.toInt).toNat,pushes)
    | _ => break
  return none

def valid (code : Array MachInsn) (arrays : List StackArray) : Bool :=
  match layout code with
  | none => false
  | some (pc,frame,pushes) =>
    frame ≥ count*8 && arrays.all (fun a => a.base + a.len + 8*(pushes+count) ≤ (0 : Int)) &&
      check count 0 code.size (row code frame pc)

theorem restores_xmm {code arrays pc frame pushes entry exit s}
    (ok : valid code arrays = true) (shape : layout code = some (pc,frame,pushes))
    (run : Reach (row code frame pc) 0 entry exit s)
    (ret : (row code frame pc exit).action = .ret) :
    ∀ i < count, s.reg i = entry i := by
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
  simp [MachineState.vecStoreSlot,VecMem.disjoint,size,ni,res]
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
  simp only [MachineState.vecStep,Option.bind_some,ni,beq_self_eq_true,MachInsn.scalarResult,
    Mach.fpRow,stack,slot,width,↓reduceIte]
  change (if v.index == v.index then ((s.vregs v.index &&& ~~~(0xffffffffffffffffffffffffffffffff#512)) &&& ~~~(0xffffffffffffffff#512)) |||
    (x.toNat.toUInt64.toBitVec.zeroExtend 512 &&& 0xffffffffffffffff#512) else s.vregs v.index).truncate 64 = x
  simp [BitVec.truncate,BitVec.setWidth_or,BitVec.setWidth_and,BitVec.zeroExtend,andLow]


def bank (s : MachineState) : Bank := fun i => (s.vregs (Fin.ofNat 32 (i+1))).truncate 64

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
  | .arrStore m .. => m.stackAddr s + m.width.bytes + 8*count ≤ s.mem.spDelta + (f : Int)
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

private theorem plain_step {prog s rid i t f early}
    (frame : count*8 ≤ f) (fetch : prog[s.pc]? = some i)
    (bounds : ArrayBound f s i) (ok : allowed count (plain f early i) = true)
    (run : stepConcrete prog s rid = .next t) :
    Effect count (bank s) (bank t) (slots f s) (slots f t) (plain f early i) := by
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

private theorem lane_info {f save v m} (ok : allowed count (lane f save v m) = true) :
    m.toMem.stack = true ∧ m.bytes = 8 ∧ 1 ≤ v.number.toNat ∧ v.number.toNat ≤ count ∧
    m.toMem.addr.disp + 8 * (v.number.toNat : Int) = f ∧
    lane f save v m = (if save then .save (v.number.toNat-1) else .restore (v.number.toNat-1)) := by
  simp only [lane] at ok ⊢
  split at ok <;> try contradiction
  rename_i good
  rw [ite_eq_left good]
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Option.isNone_iff_eq_none] at good
  obtain ⟨⟨⟨⟨⟨⟨⟨base,idx⟩,glob⟩,width⟩,_⟩,lo⟩,hi⟩,disp⟩ := good
  exact ⟨by simp [VecMem.stack,Mach.VecMem.toMem,Mach.Address.toMem,base,idx,glob],width,lo,hi,disp,rfl⟩

private theorem lane_id {v : Mach.VecOperand} {i : Nat} (hi : i < count)
    (lo : 1 ≤ v.number.toNat) (up : v.number.toNat ≤ count) :
    Fin.ofNat 32 (i+1) = v.index ↔ i = v.number.toNat-1 := by
  simp only [Fin.ext_iff,Fin.ofNat,Mach.VecOperand.index]
  unfold count at *
  omega

private theorem save_step {code s t rid v m f}
    (fetch : code[s.pc]? = some (.vecStore .movsd false v m))
    (ok : allowed count (lane f true v m) = true)
    (run : stepScalar code s rid = .next t) :
    Effect count (bank s) (bank t) (slots f s) (slots f t) (lane f true v m) := by
  obtain ⟨stack,w,lo,hi,disp,act⟩ := lane_info ok
  have data := store_payload fetch stack w run
  have width : m.toMem.size.bytes = 8 := by simp [Mach.VecMem.toMem,w,VecWidth.bytes,Width.bytes]
  simp only [stepScalar,stepConcrete,scalarOracle,Array.getElem?_map,fetch,Option.map_some,
    MachInsn.toInsn,Insn.stackSafe,Bool.not_true,Bool.false_eq_true,stack,↓reduceIte] at run
  split at run <;> try contradiction
  cases run
  rw [act]
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · unfold slots
    have off : atSlot f s (v.number.toNat-1) = s.mem.spDelta + m.toMem.addr.disp := by
      unfold atSlot; omega
    simp only [atSlot] at off ⊢
    rw [off,bank,(lane_id (by omega) lo hi).mpr rfl]
    exact data
  · intro j hj
    have dj : m.toMem.disjoint s.mem.spDelta (atSlot f s j) = true := by
      simp only [VecMem.disjoint,atSlot,decide_eq_true_eq,width]
      omega
    unfold slots
    simp only [MachineState.vecStoreSlot,atSlot] at *
    simp only [dj,↓reduceIte]

private theorem load_step {code s t rid v m f}
    (fetch : code[s.pc]? = some (.vecLoad .movsd false v m))
    (ok : allowed count (lane f false v m) = true)
    (run : stepScalar code s rid = .next t) :
    Effect count (bank s) (bank t) (slots f s) (slots f t) (lane f false v m) := by
  obtain ⟨stack,w,lo,hi,disp,act⟩ := lane_info ok
  have off : atSlot f s (v.number.toNat-1) = s.mem.spDelta + m.toMem.addr.disp := by
    unfold atSlot; omega
  rw [act]
  refine ⟨?_,?_,?_⟩
  · intro x slot i h ne
    rw [slots,off] at slot
    have neq := mt (lane_id h lo hi).mp ne
    simp only [stepScalar,stepConcrete,scalarOracle,Array.getElem?_map,fetch,Option.map_some,
      MachInsn.toInsn,Insn.stackSafe,Bool.not_true,Bool.false_eq_true,↓reduceIte] at run
    split at run <;> try contradiction
    cases run
    have ni : (MachInsn.vecLoad .movsd false v m).integerResult s rid = none := by
      unfold MachInsn.integerResult
      simp only [MachInsn.simdRow,Option.bind_some,Mach.SimdRow.resolve]
      cases s.vectorRead m.toMem rid <;> rfl
    simp only [bank,MachineState.vecStep,Option.bind_some,ni,beq_self_eq_true,MachInsn.scalarResult,
      Mach.fpRow,stack,w,↓reduceIte]
    rw [slot]
    let j := Fin.ofNat 32 (i+1)
    change (if j == v.index then ((s.vregs v.index &&& ~~~(0xffffffffffffffffffffffffffffffff#512)) &&& ~~~(0xffffffffffffffff#512)) |||
      (x.toNat.toUInt64.toBitVec.zeroExtend 512 &&& 0xffffffffffffffff#512) else s.vregs j).truncate 64 = _
    rw [ite_eq_right (fun eq => neq (eq_of_beq eq))]
  · intro x hx
    rw [bank,(lane_id (by omega) lo hi).mpr rfl]
    rw [slots,off] at hx
    exact load_payload fetch stack w hx run
  · simp only [stepScalar,stepConcrete,scalarOracle,Array.getElem?_map,fetch,Option.map_some,
      MachInsn.toInsn,Insn.stackSafe,Bool.not_true,Bool.false_eq_true,↓reduceIte] at run
    split at run <;> try contradiction
    cases run
    exact fun _ _ _ => rfl

/-- Check indexed stack writes against the frame depth at the actual PC.
    This binds the earlier layout check to the expanded safety certificate. -/
def verified (code : Array MachInsn) (cert : Certificate) : Bool :=
  valid code cert.arrays && match layout code with
  | none => false
  | some (_,f,_) => (List.range code.size).all fun pc =>
    match code[pc]?, cert.invs[pc]? with
    | some i, some a =>
      match i.toInsn with
      | .arrStore m .. => checkArray cert.arrays a m &&
          cert.arrays.all fun q => q.base + q.len + 8*count ≤ a.spDelta + (f : Int)
      | _ => true
    | _,_ => false

private theorem array_bound {code cert start f pushes s i a env}
    (checked : verified code cert = true) (shape : layout code = some (start,f,pushes))
    (fetch : code[s.pc]? = some i) (inv : cert.invs[s.pc]? = some a)
    (hs : Satisfies cert.maxRid cert.globals s a env) :
    ArrayBound f s i.toInsn := by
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

private theorem native_step {code cert start f pushes s i t a env}
    (checked : verified code cert = true) (shape : layout code = some (start,f,pushes))
    (fetch : code[s.pc]? = some i) (inv : cert.invs[s.pc]? = some a)
    (hs : Satisfies cert.maxRid cert.globals s a env)
    (ok : allowed count (action f (s.pc < start) i) = true)
    (run : stepScalar code s cert.maxRid = .next t) :
    Effect count (bank s) (bank t) (slots f s) (slots f t) (action f (s.pc < start) i) := by
  have ordinary (good : allowed count (plain f (s.pc < start) i.toInsn) = true) :
      Effect count (bank s) (bank t) (slots f s) (slots f t) (plain f (s.pc < start) i.toInsn) := by
    have size := (Bool.and_eq_true_iff.mp checked).1
    simp only [valid,shape,Bool.and_eq_true,decide_eq_true_eq] at size
    have atPc : (code.map (·.toInsn))[(scalarOracle code s cert.maxRid).pc]? = some i.toInsn := by
      change (code.map (·.toInsn))[s.pc]? = _
      simp [fetch]
    have bound := array_bound checked shape fetch inv hs
    have bs : ArrayBound f (scalarOracle code s cert.maxRid) i.toInsn := by
      generalize i.toInsn = op at bound ⊢
      cases op <;> exact bound
    have result := plain_step (s := scalarOracle code s cert.maxRid) (rid := cert.maxRid) size.1.1 atPc bs good run
    exact result
  revert ok
  unfold action
  split
  · split
    · exact fun ok => save_step fetch ok run
    exact ordinary
  · split
    · exact fun ok => load_step fetch ok run
    exact ordinary
  exact ordinary

/-- The ordinary instruction executes with the scalar payload oracle. A
    completed helper may clobber every vector register. Only the caller's
    frame survives, as in Module.resume. -/
inductive Next (code : Array MachInsn) (cert : Certificate) : Nat → MachineState → Nat → MachineState → Prop
  | localStep {s t i a env} : code[s.pc]? = some i → cert.invs[s.pc]? = some a →
      Satisfies cert.maxRid cert.globals s a env → stepScalar code s cert.maxRid = .next t →
      Next code cert s.pc s t.pc t
  | call {s t : MachineState} {id io args} : code[s.pc]? = some (.callSafe id io args false) →
      t.pc = s.pc+1 → t.mem.spDelta = s.mem.spDelta →
      (∀ k, s.mem.spDelta ≤ k → t.slots k = s.slots k) → Next code cert s.pc s t.pc t

theorem restores_native {code cert start f pushes entry exit t}
    (checked : verified code cert = true) (shape : layout code = some (start,f,pushes))
    (run : Path (row code f start) (Next code cert) 0 entry exit t)
    (ret : code[exit]? = some .ret) : ∀ i < count, bank t i = bank entry i := by
  have validCode := (Bool.and_eq_true_iff.mp checked).1
  simp only [valid,shape,Bool.and_eq_true,decide_eq_true_eq] at validCode
  refine native_restored bank (slots f) validCode.2 run ?_ (by simp [row,ret,action,plain,MachInsn.toInsn])
  intro pc s dst u step ok
  cases step with
  | localStep fetch inv hs st =>
    simp only [row,fetch] at ok ⊢
    exact native_step checked shape fetch inv hs ok st
  | call fetch _ sp keep =>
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

theorem next_edge {code cert f start pc s dst t} (h : Next code cert pc s dst t) :
    dst ∈ (row code f start pc).succ := by
  cases h with
  | @localStep s t i _ _ fetch _ _ run =>
    simp only [row,fetch]
    have atPc : (code.map (·.toInsn))[(scalarOracle code s cert.maxRid).pc]? = some i.toInsn := by
      change (code.map (·.toInsn))[s.pc]? = _
      simp [fetch]
    exact step_edge (s := scalarOracle code s cert.maxRid) (rid := cert.maxRid) atPc run
  | call fetch pc _ _ => simp [row,fetch,pc,MachInsn.toInsn,fuelSucc]

theorem concrete_xmm {code cert start f pushes entry exit t}
    (checked : verified code cert = true) (shape : layout code = some (start,f,pushes))
    (run : Core.ColdFrame.Exec (Next code cert) 0 entry exit t)
    (ret : code[exit]? = some .ret) : ∀ i < count, bank t i = bank entry i :=
  restores_native checked shape (run.path next_edge) ret

end MallowCert.X86.Cold
