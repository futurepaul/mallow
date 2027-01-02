import MallowCert.X86.CtCheck
import MallowCert.X86.Concurrent

namespace MallowCert.X86.Ct
open Core

def Bases (s t : MachineState) :=
  ∀ i, (s.mem.regions i).map Region.base = (t.mem.regions i).map Region.base

variable {s t u v : MachineState} {a : Flow} {i : Insn} {z : Aux}

theorem bases_unchanged {m n : Mem} (eff : MemEffect m n) (i) :
    (n.regions i).map Region.base = (m.regions i).map Region.base := by
  cases h : m.regions i with
  | none =>
    have eq := eff i
    simp [h,RegionEffect] at eq
    rw [eq]
  | some r =>
    obtain ⟨_,_,eq,_⟩ := eff.present h
    rw [eq]; rfl

theorem Low.addr (h : Low a s t) (bases : Bases s t) {m : MemOp} (pub : a.addr m = .pub) :
    evalMemAddr s.regs s.mem m = evalMemAddr t.regs t.mem m := by
  obtain ⟨b,x⟩ := flowJoin_pub.mp pub
  unfold evalMemAddr
  have ix : m.index.map s.regs.get = m.index.map t.regs.get := h.opt x
  have ib : m.base.map s.regs.get = m.base.map t.regs.get := h.opt b
  cases hg : m.global with
  | some g =>
    have eq := bases g
    cases hl : s.mem.regions g <;> cases hr : t.mem.regions g <;>
      cases hx : m.index <;> simp_all
  | none => cases hb : m.base <;> cases hx : m.index <;> simp_all

theorem Low.stackAddr (h : Low a s t) {m : MemOp} (pub : a.addr m = .pub) :
    m.stackAddr s = m.stackAddr t := by
  have ix := h.opt (flowJoin_pub.mp pub).2
  unfold MemOp.stackAddr MemOp.stackIndex
  cases hm : m.index <;> simp_all [h.left,h.right]

/-- Entry RSP is 16 * stackBlock + 8 in the frame model. Managed spill
    instructions use signed entry-relative offsets. A zeroing loop touches
    a fixed list of descending qwords. Include prefetch even though the
    safety projection treats it as a NOP. -/
def stackAddresses (s : MachineState) (i : Insn) : List Nat :=
  let addr := fun off : Int => (16 * (s.stackBlock : Int) + 8 + off).toNat
  match i with
  | .stackLoad _ d _ => [addr (s.mem.spDelta + d)]
  | .stackStore _ d push => [addr ((if push then s.mem.spDelta-8 else s.mem.spDelta)+d)]
  | .callerStackLoad _ _ off => [addr (8 + off.toNat)]
  | .stackZero n => (List.range (n/8)).reverse.map fun j : Nat => addr (s.mem.spDelta + (8*j : Nat))
  | .ret => [addr 0]
  | _ => []

def address (s : MachineState) (m : MemOp) : Nat :=
  if m.base == some .rsp then (16 * (s.stackBlock : Int) + 8 + m.stackAddr s).toNat
  else (evalMemAddr s.regs s.mem m).toNat

def event (s : MachineState) (z : Aux) (i : Insn) : CtEvent :=
  { pc := s.pc
    branch := (branch i).map fun c => evalCond c s.flags
    addresses := ((access z i).map (address s)).toList ++ stackAddresses s i ++
      ((tableIdx i).map fun r => (s.regs.get r).toNat).toList
    division := (divisor i).map fun r =>
      ((s.regs.get .rdx).toNat * 2^64 + (s.regs.get .rax).toNat,(s.regs.get r).toNat) }

theorem Low.event (h : Low a s t) (pc : s.pc = t.pc) (bases : Bases s t)
    (obs : observed a z i = .pub) : event s z i = event t z i := by
  simp only [observed,flowJoin_pub] at obs
  have stack : stackAddresses s i = stackAddresses t i := by
    unfold stackAddresses
    rw [h.stack,h.left,h.right]
  have addr : (access z i).map (address s) = (access z i).map (address t) := by
    cases hm : access z i with
    | none => rfl
    | some m =>
      have pub : a.addr m = .pub := by simpa [hm] using obs.1
      simp [address,h.addr bases pub,h.stackAddr pub,h.stack]
  have branches : (branch i).map (fun c => evalCond c s.flags) =
      (branch i).map (fun c => evalCond c t.flags) := by
    cases hb : branch i with
    | none => rfl
    | some c => rw [h.flags (by simpa [hb] using obs.2.1)]
  unfold Ct.event
  rw [stack,pc,addr,branches]
  cases hd : divisor i with
  | some r =>
    have hti : tableIdx i = none := by cases i <;> simp [divisor] at hd <;> rfl
    have pub := obs.2.2.2
    simp [hd] at pub
    simp only [Option.map_some,hti,Option.map_none,h.get .rax pub.1,h.get .rdx pub.2.1,h.get r pub.2.2]
  | none =>
    have htb : ((tableIdx i).map fun r => (s.regs.get r).toNat) =
        ((tableIdx i).map fun r => (t.regs.get r).toNat) := by
      cases hti : tableIdx i with
      | none => rfl
      | some r =>
        have pub : a.x r = .pub := by simpa [hd,hti,Flow.opt] using obs.2.2.2
        simp [h.get r pub]
    simp only [Option.map_none,htb]

theorem Low.mem (h : Low a s t) (pub : a.heap = .pub) : s.mem = t.mem := by
  have eq := h.heap pub
  have ext : ∀ x y : Mem, x.regions = y.regions → x.spDelta = y.spDelta → x = y := by
    rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl
  exact ext _ _ eq (h.left.trans h.right.symm)

theorem Low.load (h : Low a s t) (bases : Bases s t) {m : MemOp} (pub : a.addr m = .pub)
    {k r r' x y}
    (hs : findValidRegion s.mem (evalMemAddr s.regs s.mem m) m.width.bytes false k = some (x,r))
    (ht : findValidRegion t.mem (evalMemAddr t.regs t.mem m) m.width.bytes false k = some (y,r'))
    (heap : a.heap = .pub) : r = r' := by
  rw [h.addr bases pub,h.mem heap,ht] at hs
  cases hs; rfl

theorem Low.read (h : Low a s t) (bases : Bases s t) (src : ScalarSrc) {x y k}
    (hs : readScalar s k src = some x) (ht : readScalar t k src = some y)
    (mem : ∀ m, src = .mem m → a.addr m = .pub) (pub : a.source src = .pub) : x = y := by
  cases src with
  | reg w r => simp [readScalar,h.get r pub] at hs ht; exact hs.symm.trans ht
  | mem m =>
    simp only [readScalar] at hs ht
    rw [h.addr bases (mem m rfl),h.mem pub] at hs
    exact Option.some.inj (hs.symm.trans ht)

end MallowCert.X86.Ct
