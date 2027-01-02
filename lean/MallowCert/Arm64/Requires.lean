import MallowCert.Arm64.EncodeSound
import MallowCert.Arm64.Sound

namespace MallowCert.Arm64.Guards
open Core

def cond : ReqOp → Arm64Cond
  | .eq => .eq | .ne => .ne
  | .ltU => .lo | .leU => .ls | .gtU => .hi | .geU => .hs
  | .ltS => .lt | .leS => .le | .gtS => .gt | .geS => .ge

theorem test (op : ReqOp) (x y : X) :
    (flags .w64 false x y).holds (cond op) = op.test x.toNat y.toNat := by
  rw [← requires_flags]
  have carry : decide (x ≥ y) = !decide (x.toNat < y.toNat) := by
    apply Bool.eq_iff_iff.mpr; simp [BitVec.le_def]
  have msb (v : X) : v.getLsbD (Arm64Width.w64.bits - 1) = v.msb := rfl
  simp only [flags,show ∀ v, clip .w64 v = v from fun _ => rfl,msb,carry,Bool.not_false,
    Bool.true_and,Bool.false_eq_true,↓reduceIte]
  generalize (x-y == 0) = z
  generalize decide (x.toNat < y.toNat) = u
  generalize (x-y).msb = n
  rw [show (n != x.msb) = (x.msb != n) by cases n <;> cases x.msb <;> rfl]
  generalize ((x.msb != y.msb) && (x.msb != n)) = v
  cases op <;> simp [cond,NZCV.holds,ReqOp.fromFlags] <;> cases n <;> cases v <;> rfl

def access : ReqKind → Access
  | .u8 | .bool => .ldrb | .i8 => .ldrsb | .u16 => .ldrh | .i16 => .ldrsh
  | .u32 => .ldr .w32 | .i32 => .ldrsw | .word => .ldr .w64

def fromStack (s : State) (i : Nat) (op : Access) : X :=
  let n := op.shape.1
  let v := s.load (s.sp.toNat + i) n
  if op.shape.2.2 then (v.truncate (n*8)).signExtend 64 else v.truncate 64

def boolean (x : X) : X := clip .w32 (if (flags .w32 true x 255).holds .ne then 1 else 0)

def norm (x : X) : ReqKind → X
  | .u8 => extend x .uxtb | .i8 => extend x .sxtb
  | .u16 => extend x .uxth | .i16 => extend x .sxth
  | .u32 => clip .w32 x | .i32 => extend x .sxtw
  | .bool => boolean x | .word => x

def value (e : State) : ReqAtom → X
  | .lit x => x
  | .arg true i k =>
    let x := fromStack e i (access k)
    if k = .bool then boolean x else x
  | .arg false i k => norm (e.read (regs[i]?.getD .xzr)) k

abbrev Env := R → ReqAtom
def init : Env := fun r => if r = .xzr then .lit 0 else .arg false r.code.toNat .word
def put (a : Env) (d : R) (v : ReqAtom) : Env := fun r => if r = d then v else a r

def pureOp : Arm64Insn → Bool
  | .movz .. | .movk .. | .mvn .. | .extend .. | .mov .. | .cmp .. | .cmpImm ..
  | .tstByte .. | .cset .. | .bCond .. => true
  | .mem op _ .sp (.scaled _) => !op.shape.2.1
  | _ => false

inductive Traps (im : Image) : State → Prop where
  | stop {s} : fetch im s = some (.brk 1) → exec im s (.brk 1) = .trap s 1 → Traps im s
  | next {s t i} : fetch im s = some i → pureOp i → step im s i = some t → Traps im t → Traps im s

structure At (im : Image) (e s : State) (pc : Nat) (a : Env) : Prop where
  safe : Safe im e
  layout : Layout im
  reach : Reachable im e [e] s
  addr : s.pc = im.base + 4*pc
  stack : s.sp = e.sp
  mem : s.bytes = e.bytes
  read : ∀ r, s.read r = value e (a r)

variable {im : Image} {e s t : State} {pc : Nat} {a : Env} {i : Arm64Insn}

theorem At.progress (h : At im e s pc a) (hi : im.code[pc]? = some i) (pure : pureOp i) :
    ∃ t, step im s i = some t := by
  obtain ⟨_,_,_,_,j,hj,_,_,ok⟩ := h.safe _ _ _ h.reach
  rw [Ct.fetch_at h.layout h.addr hi] at hj
  cases hj
  obtain ⟨t,st,_⟩ := ok.resolve_right (by rintro ⟨k,rfl⟩; contradiction)
  exact ⟨t,st⟩

theorem At.advance (h : At im e s pc a) (hi : im.code[pc]? = some i) (pure : pureOp i)
    (st : step im s i = some t) (tail : Reachable im e [e] t → Traps im t) : Traps im s := by
  have f := Ct.fetch_at h.layout h.addr hi
  exact .next f pure st (tail (.next h.reach f (by rintro rfl; contradiction)
    (by rintro _ rfl; contradiction) st))

theorem At.write (h : At im e s pc a) {d : R} {v : ReqAtom} (hd : d ≠ .sp ∧ d ≠ .xzr)
    (reach : Reachable im e [e] (({s with pc := s.pc+4} : State).put d (value e v))) :
    At im e (({s with pc := s.pc+4} : State).put d (value e v)) (pc+1) (put a d v) := by
  refine ⟨h.safe,h.layout,reach,?_,?_,?_,?_⟩
  · simp [State.put,hd.1,hd.2,h.addr]; omega
  · simp [State.put,hd.1,hd.2,h.stack]
  · simp [State.put,hd.1,hd.2,h.mem]
  intro r
  by_cases eq : r = d
  · subst r; simp [put,State.read,State.put,hd.1,hd.2]
  · simpa [put,State.read,State.put,hd.1,hd.2,eq] using h.read r

inductive Prep where
  | zero (n : UInt16) (hw : BitVec 2)
  | keep (n : UInt16) (hw : BitVec 2)
  | invert
  | stack (k : ReqKind) (units : BitVec 12)
  | narrow (k : ReqKind) (src : R)

def Prep.ins (d : R) : Prep → Arm64Insn
  | .zero n hw => .movz .w64 d n hw
  | .keep n hw => .movk .w64 d n hw
  | .invert => .mvn .w64 d d
  | .stack k u => .mem (access k) d .sp (.scaled u)
  | .narrow k n => match k with
    | .u8 => .extend .uxtb d n | .i8 => .extend .sxtb d n
    | .u16 => .extend .uxth d n | .i16 => .extend .sxth d n
    | .i32 => .extend .sxtw d n | _ => .mov .w32 d n

def prep : Option Arm64Insn → Option (R × Prep)
  | some (.movz _ d n hw) => some (d,.zero n hw)
  | some (.movk _ d n hw) => some (d,.keep n hw)
  | some (.mvn _ d _) => some (d,.invert)
  | some (.mov _ d n) => some (d,.narrow .u32 n)
  | some (.extend ext d n) => some (d,.narrow (match ext with
    | .uxtb => .u8 | .sxtb => .i8 | .uxth => .u16 | .sxth => .i16 | .sxtw => .i32) n)
  | some (.mem op d _ (.scaled u)) => some (d,.stack (match op with
    | .ldrb => .u8 | .ldrsb => .i8 | .ldrh => .u16 | .ldrsh => .i16
    | .ldrsw => .i32 | .ldr .w32 => .u32 | _ => .word) u)
  | _ => none

def Prep.result (a : Env) (d : R) : Prep → Option ReqAtom
  | .zero n hw => some (.lit (BitVec.ofNat 64 n.toNat <<< (hw.toNat * 16)))
  | .keep n hw => match a d with
    | .lit x => some (.lit ((x &&& ~~~(65535#64 <<< (hw.toNat * 16))) |||
        (BitVec.ofNat 64 n.toNat <<< (hw.toNat * 16))))
    | _ => none
  | .invert => match a d with
    | .lit x => some (.lit (~~~x))
    | _ => none
  | .stack k u => if k = .bool then none else some (.arg true (u.toNat * (access k).shape.1) k)
  | .narrow k n => match a n with
    | .arg false j .word => if k = .word ∨ k = .bool then none else some (.arg false j k)
    | _ => none

theorem Prep.pure (op : Prep) (d : R) : pureOp (op.ins d) := by
  cases op <;> first | rfl | rename_i k n; cases k <;> rfl

theorem Prep.correct {op : Prep} {d v} (h : At im e s pc a) (valid : (op.ins d).valid)
    (res : op.result a d = some v) (st : step im s (op.ins d) = some t) :
    t = ({s with pc := s.pc+4} : State).put d (value e v) := by
  simp only [step, valid, guard, ↓reduceIte, bind, Option.bind] at st
  cases op with
  | zero n hw =>
    cases res
    simp [Prep.ins,clip] at st
    exact st.symm
  | keep n hw =>
    simp only [Prep.result] at res
    split at res <;> try contradiction
    rename_i x hx
    cases res
    simp [Prep.ins,clip,h.read,hx,value] at st
    exact st.symm
  | invert =>
    simp only [Prep.result] at res
    split at res <;> try contradiction
    rename_i x hx
    cases res
    simp [Prep.ins,clip,h.read,hx,value] at st
    exact st.symm
  | narrow k n =>
    simp only [Prep.result] at res
    split at res <;> try contradiction
    rename_i j hj
    split at res <;> try contradiction
    rename_i good
    cases res
    cases k <;> simp [Prep.ins,h.read,hj,value,norm] at good st ⊢ <;> exact st.symm
  | stack k u =>
    simp only [Prep.result] at res
    split at res <;> try contradiction
    rename_i good
    cases res
    have readOnly : (access k).shape.2.1 = false := by cases k <;> rfl
    simp only [Prep.ins,readOnly,Bool.false_eq_true,↓reduceIte] at st
    cases addr : address im s .sp (.scaled u) (access k).shape.1 false with
    | none => simp [addr] at st
    | some pos =>
      simp [addr] at st
      simp [address,State.read,guard,Option.bind_eq_some_iff] at addr
      simp [value,good,fromStack,State.load,← h.stack,← h.mem]
      rw [addr.2]; exact st.symm

def compares (a : Env) (q : RequiresPred) : Option Arm64Insn → Bool
  | some (.cmp .w64 l r) => decide (a l = q.lhs ∧ a r = q.rhs)
  | some (.cmpImm .w64 l n) => decide (a l = q.lhs ∧ .lit (n.zeroExtend 64) = q.rhs)
  | _ => false

def compareState (s e : State) (q : RequiresPred) : State :=
  {s with pc := s.pc+4, nzcv := flags .w64 false (value e q.lhs) (value e q.rhs)}

theorem compare_sound {q} (h : At im e s pc a) (hc : compares a q im.code[pc]?) :
    ∃ i, im.code[pc]? = some i ∧ pureOp i = true ∧ step im s i = some (compareState s e q) := by
  unfold compares at hc
  split at hc
  · rename_i l r ins
    obtain ⟨x,y⟩ := of_decide_eq_true hc
    obtain ⟨t,st⟩ := h.progress ins rfl
    refine ⟨_,ins,rfl,?_⟩
    simp only [step,guard,bind,Option.bind] at st ⊢
    split at st <;> simp_all [compareState,h.read]
  · rename_i l n ins
    obtain ⟨x,y⟩ := of_decide_eq_true hc
    obtain ⟨t,st⟩ := h.progress ins rfl
    refine ⟨_,ins,rfl,?_⟩
    simp only [step,guard,bind,Option.bind] at st ⊢
    split at st <;> simp [compareState,h.read,x,← y,value] at st ⊢
  · contradiction

def boolAtom : ReqAtom → Option ReqAtom
  | .arg false i .word => some (.arg false i .bool)
  | .arg true i .u8 => some (.arg true i .bool)
  | _ => none

theorem bool_correct {x y} (ok : boolAtom x = some y) :
    boolean (value e x) = value e y := by
  unfold boolAtom at ok
  split at ok <;> cases ok <;> rfl

theorem bool_sound {n d v} (h : At im e s pc a)
    (first : im.code[pc]? = some (.tstByte n)) (second : im.code[pc+1]? = some (.cset .w32 d .ne))
    (hd : d ≠ .sp ∧ d ≠ .xzr) (res : boolAtom (a n) = some v)
    (tail : ∀ t, At im e t (pc+2) (put a d v) → Traps im t) : Traps im s := by
  let t := {s with pc := s.pc+4,nzcv := flags .w32 true (s.read n) 255}
  obtain ⟨_,st⟩ := h.progress first rfl
  have hn : n ≠ .sp := by
    rintro rfl
    simp [step,guard,Arm64Insn.valid] at st
    contradiction
  have ht : step im s (.tstByte n) = some t := by simp [step,guard,Arm64Insn.valid,hn,t]
  apply h.advance first rfl ht
  intro reach
  have next : At im e t (pc+1) a :=
    ⟨h.safe,h.layout,reach,by simp [t,h.addr]; omega,h.stack,h.mem,h.read⟩
  have hu : step im t (.cset .w32 d .ne) =
      some (({t with pc := t.pc+4} : State).put d (value e v)) := by
    rw [← bool_correct res,← h.read]
    simp [step,guard,Arm64Insn.valid,hd.1,t,boolean]
  exact next.advance second rfl hu fun hr => tail _ (next.write hd hr)

def scan (code : Array Arm64Insn) : Nat → Nat → Env → List RequiresPred → Option Nat
  | _, pc, _, [] => some pc
  | 0, _, _, _::_ => none
  | fuel+1, pc, a, q::qs =>
    match prep code[pc]? with
    | some (d,op) =>
      if d ≠ .sp ∧ d ≠ .xzr ∧ code[pc]? = some (op.ins d) ∧ (op.ins d).valid = true then
        match op.result a d with
        | some v => scan code fuel (pc+1) (put a d v) (q::qs)
        | none => none
      else none
    | none =>
      match code[pc]?, code[pc+1]? with
      | some (.tstByte n), some (.cset .w32 d .ne) =>
        if d ≠ .sp ∧ d ≠ .xzr then
          match boolAtom (a n) with
          | some v => scan code fuel (pc+2) (put a d v) (q::qs)
          | none => none
        else none
      | _, _ =>
        if compares a q code[pc]? = true ∧ code[pc+1]? = some (.bCond (cond q.op) 2) ∧
            code[pc+2]? = some (.brk 1) then scan code fuel (pc+3) a qs else none

theorem branch_sound {q} (h : At im e s pc a) (hc : compares a q im.code[pc]?)
    (jump : im.code[pc+1]? = some (.bCond (cond q.op) 2)) (trap : im.code[pc+2]? = some (.brk 1))
    (tail : q.op.test (value e q.lhs).toNat (value e q.rhs).toNat = true →
      ∀ t, At im e t (pc+3) a → Traps im t) : Traps im s := by
  obtain ⟨i,hi,pure,st⟩ := compare_sound h hc
  apply h.advance hi pure st
  intro reach
  let t := compareState s e q
  have next : At im e t (pc+1) a :=
    ⟨h.safe,h.layout,reach,by simp [t,compareState,h.addr]; omega,h.stack,h.mem,h.read⟩
  obtain ⟨u,hu⟩ := next.progress jump rfl
  apply next.advance jump rfl hu
  intro reached
  simp [step,Arm64Insn.valid,branch,guard,Option.bind_eq_some_iff,t,compareState,test] at hu
  split at hu
  · rename_i pass
    obtain ⟨_,rfl⟩ := hu
    exact tail pass _ ⟨h.safe,h.layout,reached,by have := h.addr; simp; omega,h.stack,h.mem,h.read⟩
  · obtain ⟨_,rfl⟩ := hu
    exact .stop (Ct.fetch_at h.layout (by have := h.addr; simp; omega) trap) rfl

theorem scan_sound {fuel ps stop} (h : At im e s pc a)
    (ok : scan im.code fuel pc a ps = some stop)
    (bad : evalRequires (fun x => (value e x).toNat) ps = false) : Traps im s := by
  induction fuel generalizing pc ps a s with
  | zero => cases ps <;> contradiction
  | succ n ih =>
    cases ps with
    | nil => contradiction
    | cons q qs =>
      rw [scan] at ok
      split at ok
      · rename_i d op _
        split at ok <;> try contradiction
        rename_i good
        obtain ⟨hd,hz,ins,valid⟩ := good
        split at ok <;> try contradiction
        rename_i v res
        obtain ⟨t,st⟩ := h.progress ins (op.pure d)
        have eq := Prep.correct h valid res st
        subst t
        exact h.advance ins (op.pure d) st fun reach => ih (h.write ⟨hd,hz⟩ reach) ok bad
      · split at ok
        · rename_i src d i₁ i₂
          split at ok <;> try contradiction
          rename_i hd
          split at ok <;> try contradiction
          rename_i v res
          exact bool_sound h i₁ i₂ hd res fun _ ht => ih ht ok bad
        · split at ok <;> try contradiction
          rename_i good
          apply branch_sound h good.1 good.2.1 good.2.2
          intro pass t ht
          rw [requires_cons,pass,Bool.true_and] at bad
          exact ih ht ok bad

def guardEnd (q : Arm64Policy) (code : Array Arm64Insn) :=
  scan code code.size q.start init q.predicates

theorem checked {q} (ok : (guardEnd q im.code).isSome) (safe : Safe im e)
    (layout : Layout im) (entry : Entry q im e)
    (bad : evalRequires (fun x => (value e x).toNat) q.predicates = false) : Traps im e := by
  obtain ⟨stop,h⟩ := Option.isSome_iff_exists.mp ok
  have hs : At im e e q.start init :=
    ⟨safe,layout,.start,entry.pc,rfl,rfl,fun r => by cases r <;> rfl⟩
  exact scan_sound hs h bad

end MallowCert.Arm64.Guards
