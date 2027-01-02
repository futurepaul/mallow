import MallowCert.Arm64.CtMemory
import MallowCert.Arm64.Step

namespace MallowCert.Arm64.Ct
open Core

/-- Arithmetic does not change SP except for explicit immediate frame
    adjustments. Reject dynamic adjustments and calls without a summary. -/
def Flow.write (a : Flow) (d : R) (l : FlowLevel) (literal : Bool := false) : Option Flow :=
  if d = .sp then none else
  let out := a.putX d l
  some {out with literals := if literal then d :: out.literals else out.literals}

def Flow.carry (a : Flow) (op : Carry) (n m : R) :=
  flowJoin (flowJoin (a.x n) (a.x m)) (if op.withInput then a.flags else .pub)

def update (p : Arm64Policy) (a : Flow) : Arm64Insn → Option Flow
  | .alu _ _ d n m | .addShift _ d n m _ => a.write d (flowJoin (a.x n) (a.x m))
  | .madd _ _ d n m r => a.write d (flowJoin (a.x n) (flowJoin (a.x m) (a.x r)))
  | .shiftImm _ _ d n _ | .mvn _ d n | .bitOne _ d n
  | .bitop _ _ d n | .extend _ d n | .addLo12 d n _ => a.write d (a.x n)
  | .mov _ d n => a.write d (a.x n) (a.literal n)
  | .movz _ d .. => a.write d .pub true
  | .adrp d _ => a.write d .pub
  | .adr d _ => a.write d .pub
  | .movk _ d .. => a.write d (a.x d) (a.literal d)
  | .addImm sub w d n k =>
    if d = .sp then do
      guard (w = .w64 ∧ n = .sp ∧ fits p a sub (k.zeroExtend 64).toNat)
      return a.resize sub (k.zeroExtend 64).toNat
    else a.write d (a.x n)
  | .cmpSigned _ n m | .cmp _ n m | .tst _ n m => some (a.setF (flowJoin (a.x n) (a.x m)))
  | .cmpImm _ n _ | .tstByte n => some (a.setF (a.x n))
  | .cset _ d _ => a.write d a.flags
  | .csel _ d n m _ => a.write d (flowJoin a.flags (flowJoin (a.x n) (a.x m)))
  | .carry op d n m => (a.setF (a.carry op n m)).write d (a.carry op n m)
  | .vec8 _ d n => some (a.putV d (a.v n))
  | .crypto2 op d n =>
    some (a.putV d (if op.readsDst then flowJoin (a.v d) (a.v n) else a.v n))
  | .crypto3 op d n m =>
    let src := flowJoin (a.v n) (a.v m)
    some (a.putV d (if op.readsDst then flowJoin (a.v d) src else src))
  | .neon op _ d n m =>
    some (a.putV d (flowJoin (a.v d) (flowJoin (a.v n) (flowJoin (a.v m) (a.v (tableNext op n))))))
  | .extractV _ d n m _ => some (a.putV d (flowJoin (a.v n) (a.v m)))
  | .shiftV op d n _ => some (a.putV d (if op.readsDst then flowJoin (a.v d) (a.v n) else a.v n))
  | .fcvtz _ _ _ d _ => a.write d .priv
  | .fromF _ d n => a.write d (a.v n)
  | .fp _ d (.bits n) => some (a.putV d (a.x n))
  | .fcmp .. => some (a.setF .priv)
  | .mem op r n off =>
    if op.shape.2.1 then store a n off op.shape.1 (a.x r) (a.literal r)
    else a.write r (a.load n off op.shape.1)
  | .memF w wr r n off =>
    if wr then store a n off (w.bits/8) (a.v r) false
    else some (a.putV r (a.load n off (w.bits/8)))
  | .ldrQ r n off => some (a.putV r (a.load n off 16))
  | .strQ r n off => store a n off 16 (a.v r) false
  | .stp r q => do
    guard (fits p a true 16)
    return (a.resize true 16).spill 0 16 (flowJoin (a.x r) (a.x q)) (a.literal r && a.literal q)
  | .ldp r q => do
    guard (fits p a false 16 ∧ r ≠ .sp ∧ q ≠ .sp)
    let l := a.slot 0 16
    return ((a.putX r l).putX q l).resize false 16
  | _ => none

/-- Check secret outputs against the same prepared abstract state that
    justified the memory instruction in the safety graph. -/
def storage (p : Arm64Policy) (A : Abs) (a : Flow) : Arm64Insn → Bool
  | .mem op r n off => !op.shape.2.1 || storeOK p A n off op.shape.1 (a.x r)
  | .memF w wr r n off => !wr || storeOK p A n off (w.bits/8) (a.v r)
  | .strQ r n off => storeOK p A n off 16 (a.v r)
  | _ => true

/-- The trace contains the actual checked effective address, the decision
    (even for delta 1), and both operands at the instruction's width. -/
def event (im : Image) (s : State) (i : Arm64Insn) : CtEvent :=
  let mem := fun n off size wr => (address im s n off size wr).toList
  let test := fun b => CtEvent.mk s.pc (some b) [] none
  match i with
  | .bCond c _ => test (s.nzcv.holds c)
  | .cbz w n _ => test (clip w (s.read n) == 0)
  | .cbnz w n _ => test (!(clip w (s.read n) == 0))
  | .tbnz63 n _ => test (s.read n).msb
  | .tb nz n k _ => test ((s.read n).getLsbD k.toNat == nz)
  | .br n => { pc := s.pc, addresses := [(s.read n).toNat] }
  | .alu op w _ n m =>
    let pair := ((clip w (s.read n)).toNat, (clip w (s.read m)).toNat)
    { pc := s.pc, division := if op == .udiv || op == .sdiv then some pair else none }
  | .mem op _ n off => { pc := s.pc, addresses := mem n off op.shape.1 op.shape.2.1 }
  | .memF w wr _ n off => { pc := s.pc, addresses := mem n off (w.bits/8) wr }
  | .ldrQ _ n off => { pc := s.pc, addresses := mem n off 16 false }
  | .strQ _ n off => { pc := s.pc, addresses := mem n off 16 true }
  | .stp .. => { pc := s.pc, addresses := [s.sp.toNat-16,s.sp.toNat-8] }
  | .ldp .. => { pc := s.pc, addresses := [s.sp.toNat,s.sp.toNat+8] }
  | _ => { pc := s.pc }

def observed (a : Flow) : Arm64Insn → FlowLevel
  | .bCond .. => a.flags
  | .cbz _ n _ | .cbnz _ n _ | .tbnz63 n _ | .tb _ n .. | .br n => a.x n
  | .ret => a.x .x30
  | .alu op _ _ n m => if op == .udiv || op == .sdiv then flowJoin (a.x n) (a.x m) else .pub
  | .mem _ _ n off | .memF _ _ _ n off | .ldrQ _ n off | .strQ _ n off => a.addr n off
  | _ => .pub

variable {im : Image} {p : Arm64Policy} {e s t u v : State} {a b : Flow} {i : Arm64Insn}

theorem Low.event (h : Low im e a s t) (pc : s.pc = t.pc) (ok : observed a i = .pub) :
    event im s i = event im t i := by
  cases i <;> simp only [observed] at ok <;> simp only [Ct.event,pc,h.sp] <;> try rfl
  case bCond => rw [h.flags ok]
  case alu =>
    split at ok
    · rename_i hd
      obtain ⟨hn,hm⟩ := flowJoin_pub.mp ok
      rw [h.x _ hn,h.x _ hm]
    · rename_i hn; simp only [ite_eq_right hn]
  case mem | memF | ldrQ | strQ => rw [h.addr ok]
  all_goals rw [h.x _ ok]

def Post (im : Image) (e : State) (b : Flow) (s t u v : State) :=
  u.pc = s.pc + 4 ∧ v.pc = t.pc + 4 ∧ Low im e b u v

theorem Low.write (h : Low im e a s t) {d l x y lit} (ok : a.write d l lit = some b)
    (eq : l = .pub → x = y) : Low im e b (s.put d x) (t.put d y) := by
  unfold Flow.write at ok
  split at ok
  · contradiction
  cases ok
  exact {h.putX (d := d) (by assumption) eq with}

set_option maxHeartbeats 1800000 in
theorem Low.advance (h : Low im e a s t) (wf : MemWF im) (he : Entry p im e)
    {ν A} (ha : Holds im e ν A s) (safe : storage p A a i = true)
    (pc : s.pc = t.pc)
    (valid : i.valid = true) (obs : observed a i = .pub) (ok : update p a i = some b)
    (hs : step im s i = some u) (ht : step im t i = some v) : Post im e b s t u v := by
  have st := ha.stack
  have h' := h.atPc (s.pc+4) (t.pc+4)
  cases i <;> simp only [update] at ok <;> try contradiction
  case fp w d expr =>
    cases expr <;> dsimp only at ok <;> try contradiction
    simp [step,valid,guard] at hs ht
    subst u v; cases ok
    exact ⟨rfl,rfl,h'.putV fun hl => by simp only [evalFP,h.x _ hl]⟩
  case mem op r n off =>
    have addr := h.addr (n := n) (off := off) obs op.shape.1 op.shape.2.1
    simp only [step,valid,guard,ite_true,Option.bind_eq_bind,pure,Option.bind_some,← addr] at hs ht
    cases hp : address im s n off op.shape.1 op.shape.2.1 <;> rw [hp] at hs ht
    · contradiction
    simp only [storage] at safe
    cases wr : op.shape.2.1 <;> rw [wr] at ok hs ht hp safe <;> simp at ok hs ht <;> subst u v
    · refine ⟨by simp,by simp,h'.write ok ?_⟩
      intro hl
      rw [h.load st hp hl]
    · exact ⟨rfl,rfl,h'.store wf he (ha.atPc _) (by simpa using safe) ok hp (fun hl => by rw [h.x _ hl])⟩
  case memF w wr r n off =>
    have addr := h.addr (n := n) (off := off) obs (w.bits/8) wr
    simp [step,valid,guard,Option.bind_eq_some_iff,← addr] at hs ht
    obtain ⟨pos,hp,rfl⟩ := hs
    simp [hp] at ht
    subst v
    cases wr <;> simp at ok ⊢
    · subst b
      exact ⟨rfl,rfl,h'.putV (h.load st hp)⟩
    · exact ⟨rfl,rfl,h'.store wf he (ha.atPc _) (by simpa [storage] using safe) ok hp (h.v _)⟩
  case ldrQ r n off =>
    have addr := h.addr (n := n) (off := off) obs 16 false
    simp [step,valid,guard,Option.bind_eq_some_iff,← addr] at hs ht
    obtain ⟨pos,hp,rfl⟩ := hs
    simp [hp] at ht
    subst v; cases ok
    exact ⟨rfl,rfl,h'.putV (h.load st hp)⟩
  case strQ r n off =>
    have addr := h.addr (n := n) (off := off) obs 16 true
    simp [step,valid,guard,Option.bind_eq_some_iff,← addr] at hs ht
    obtain ⟨pos,hp,rfl⟩ := hs
    simp [hp] at ht
    subst v
    exact ⟨rfl,rfl,h'.store wf he (ha.atPc _) (by simpa [storage] using safe) ok hp (h.v _)⟩
  case adrp | addLo12 =>
    simp [step,valid,guard,Option.bind_eq_some_iff] at hs ht
    obtain ⟨pos,hp,rfl⟩ := hs
    simp [hp] at ht
    subst v
    refine ⟨by simp,by simp,h'.write ok ?_⟩
    intro hl
    first | rfl | rw [h.x _ hl]
  case adr d delta =>
    simp [step,valid,guard,Option.bind_eq_some_iff] at hs ht
    obtain ⟨_,rfl⟩ := hs
    obtain ⟨_,rfl⟩ := ht
    exact ⟨by simp,by simp,h'.write ok fun _ => by rw [pc]⟩
  case alu =>
    simp [step,valid,guard,Option.bind_eq_some_iff] at hs ht
    obtain ⟨_,rfl⟩ := hs; obtain ⟨_,rfl⟩ := ht
    refine ⟨by simp,by simp,h'.write ok ?_⟩
    intro hl
    rw [h.x _ (flowJoin_pub.mp hl).1,h.x _ (flowJoin_pub.mp hl).2]
  case stp r q =>
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨fit,rfl⟩ := ok
    simp [step,valid,guard,Option.bind_eq_some_iff] at hs ht
    obtain ⟨lo,rfl⟩ := hs; obtain ⟨_,rfl⟩ := ht
    have hh := h'.resize he (size := 16) (sub := true) fit
    have pos : (s.sp - 16).toNat = s.sp.toNat - 16 := by
      have := s.sp.isLt
      simp [BitVec.toNat_sub]; omega
    refine ⟨rfl,rfl,?_⟩
    rw [← h.sp,← pos]
    simp only [h.sp] at hh ⊢
    apply hh.spill (by simp [Flow.resize])
    intro hl
    rw [h.x _ (flowJoin_pub.mp hl).1,h.x _ (flowJoin_pub.mp hl).2]
  case ldp r q =>
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨fit,nr,nq⟩,rfl⟩ := ok
    simp [step,valid,guard,Option.bind_eq_some_iff,← h.sp] at hs ht
    obtain ⟨_,rfl⟩ := hs; obtain ⟨_,rfl⟩ := ht
    have load : a.slot 0 16 = .pub → s.load s.sp.toNat 16 = t.load s.sp.toNat 16 :=
      h.slot st (show 0+16 ≤ a.depth from fit)
    have putsp (s : State) (r : R) (x : X) (hr : r ≠ .sp) : (s.put r x).sp = s.sp := by
      simp [State.put,hr]; split <;> rfl
    have both := ((h'.putX nr (l := a.slot 0 16) (u := (s.load s.sp.toNat 16).truncate 64)
      (v := (t.load s.sp.toNat 16).truncate 64) (fun hl => by rw [load hl])).putX nq
      (l := a.slot 0 16) (u := (s.load s.sp.toNat 16 >>> 64).truncate 64)
      (v := (t.load s.sp.toNat 16 >>> 64).truncate 64) (fun hl => by rw [load hl]))
    have resized := both.resize he (sub := false) (size := 16) fit
    simp only [put_pc,putsp _ _ _ nq,putsp _ _ _ nr,← h.sp] at resized
    exact ⟨by simp,by simp,resized⟩
  all_goals
    simp [step,valid,guard] at hs ht
    subst u v
    refine ⟨by simp [State.putV],by simp [State.putV],?_⟩
  case addImm sub w d n k =>
    split at ok
    · subst d
      simp [guard,Option.bind_eq_some_iff] at ok
      obtain ⟨⟨rfl,rfl,fit⟩,rfl⟩ := ok
      simpa [State.put,State.read,clip] using h'.resize he (sub := sub) (size := k.zeroExtend 64) (by simpa using fit)
    · exact h'.write ok fun hl => by rw [h.x _ hl]
  case csel w d n m c =>
    apply h'.write ok
    intro hl
    simp only [flowJoin_pub] at hl
    rw [h.flags hl.1]
    split <;> simp only [h.x n hl.2.1,h.x m hl.2.2]
  case carry op d n m =>
    have eq : a.carry op n m = .pub →
        carryResult op (s.read n) (s.read m) s.nzcv.c = carryResult op (t.read n) (t.read m) t.nzcv.c := by
      intro hl
      simp only [Flow.carry,flowJoin_pub] at hl
      rw [h.x _ hl.1.1,h.x _ hl.1.2]
      cases op <;> simp [carryResult,Carry.withInput] at hl ⊢ <;> simp [h.flags hl.2]
    exact (h'.setF (l := a.carry op n m) (fun hl => congrArg Prod.snd (eq hl))).write ok
      (fun hl => congrArg Prod.fst (eq hl))
  case cmpSigned | cmp | tst | cmpImm | tstByte | fcmp =>
    cases ok; apply h'.setF
    intro hl
    first | contradiction | rw [h.x _ hl] | rw [h.x _ (flowJoin_pub.mp hl).1,h.x _ (flowJoin_pub.mp hl).2]
  case vec8 =>
    cases ok
    exact h'.putV fun hl => by rw [h.v _ hl]
  case crypto2 op d n =>
    cases ok; apply h'.putV
    intro hl
    cases op <;> simp [Crypto2.readsDst,flowJoin_pub] at hl
    · rw [h.v _ hl.1,h.v _ hl.2]
    · simp only [crypto2Result,h.v n hl]
    · rw [h.v _ hl.1,h.v _ hl.2]
  case crypto3 op d n m =>
    cases ok; apply h'.putV
    intro hl
    cases op <;> simp [Crypto3.readsDst,flowJoin_pub] at hl
    · simp only [crypto3Result,h.v n hl.1,h.v m hl.2]
    · simp only [crypto3Result,h.v n hl.1,h.v m hl.2]
    all_goals rw [h.v _ hl.1,h.v _ hl.2.1,h.v _ hl.2.2]
  case neon =>
    cases ok; apply h'.putV
    intro hl
    simp only [flowJoin_pub] at hl
    rw [h.v _ hl.1,h.v _ hl.2.1,h.v _ hl.2.2.1,h.v _ hl.2.2.2]
  case shiftV op d n imm =>
    cases ok; apply h'.putV
    intro hl
    split at hl
    · rw [h.v d (flowJoin_pub.mp hl).1,h.v n (flowJoin_pub.mp hl).2]
    · rw [h.v n hl]
      cases op with
      | lane k full => cases k <;> first | rfl | contradiction
      | _ => first | rfl | contradiction
  case extractV =>
    cases ok; apply h'.putV
    intro hl
    simp only [flowJoin_pub] at hl
    rw [h.v _ hl.1,h.v _ hl.2]
  case madd =>
    apply h'.write ok
    intro hl
    simp only [flowJoin_pub] at hl
    rw [h.x _ hl.1,h.x _ hl.2.1,h.x _ hl.2.2]
  all_goals
    apply h'.write ok
    intro hl
    first | contradiction | rw [h.x _ hl] | rw [h.flags hl] | rw [h.v _ hl]
          | rw [h.x _ (flowJoin_pub.mp hl).1,h.x _ (flowJoin_pub.mp hl).2]
          | rfl

end MallowCert.Arm64.Ct
