import MallowCert.X86.Sound
import MallowCert.Core.Requires

namespace MallowCert.X86.Guards
open Core

def cond : ReqOp → Cond
  | .eq => .eq | .ne => .ne
  | .ltU => .ltU | .leU => .leU | .gtU => .gtU | .geU => .geU
  | .ltS => .ltS | .leS => .leS | .gtS => .gtS | .geS => .geS

theorem test (op : ReqOp) (x y : BitVec 64) :
    evalCond (cond op).neg (cmpFlags .w64 x y) = !op.test x.toNat y.toNat := by
  have sign (v : BitVec 64) : ((v &&& Width.w64.signBit) != 0#64) = v.msb := by
    change ((v &&& BitVec.twoPow 64 63) != 0#64) = v.getLsbD 63
    rw [BitVec.and_twoPow]
    cases v.getLsbD 63 <;> decide
  rw [evalCond_neg,← requires_flags]
  have mask (v : BitVec 64) : v &&& Width.w64.mask64 = v := by
    exact BitVec.and_allOnes
  simp only [cmpFlags,readBits,mask,sign]
  generalize (x-y == 0) = z
  generalize decide (x.toNat < y.toNat) = u
  generalize (x-y).msb = n
  generalize ((x.msb != y.msb) && (n != x.msb)) = v
  cases op <;> simp [cond,evalCond,ReqOp.fromFlags] <;> cases n <;> cases v <;> rfl

abbrev W := BitVec 64

def norm (x : W) : ReqKind → W
  | .word => x
  | .u32 => writeBits .w32 0 x
  | .u8 => writeBits .w32 0 (readBits .w8 x)
  | .u16 => writeBits .w32 0 (readBits .w16 x)
  | .i8 => signExtendBits .w8 x
  | .i16 => signExtendBits .w16 x
  | .i32 => signExtendBits .w32 x
  | .bool => if evalCond .ne (cmpFlags .w32 (writeBits .w32 0 (readBits .w8 x)) 0) then 1 else 0

def value (e : MachineState) : ReqAtom → W
  | .lit x => x
  | .arg true i k => norm ((e.slots (8 + i)).getD 0) k
  | .arg false i k => norm (e.regs.get ((Reg.ofNat? i).getD .rsp)) k

abbrev Env := Reg → ReqAtom
def init : Env := fun r => .arg false r.toNat .word

def put (a : Env) (d : Reg) (v : ReqAtom) : Env := fun r => if r = d then v else a r

def Models (e s : MachineState) (a : Env) : Prop :=
  s.slots = e.slots ∧ ∀ r, s.regs.get r = value e (a r)

theorem test_zero (w : Width) (x : W) : testFlags w x x = cmpFlags w x 0 := by
  simp [testFlags,cmpFlags,readBits,BitVec.and_assoc]

def pureOp : Option Insn → Bool
  | some (.movImm ..) | some (.movReg ..) | some (.movzxReg ..) | some (.movsxReg ..)
  | some (.callerStackLoad ..) | some (.cmpImm ..) | some (.cmpReg ..)
  | some (.testReg ..) | some (.aluReg .xor ..) | some (.cmovReg ..) | some (.jcc ..) => true
  | _ => false

inductive Traps (prog : Array Insn) (rid : Nat) : MachineState → Prop where
  | stop {s : MachineState} : prog[s.pc]? = some .trap → stepConcrete prog s rid = .trap → Traps prog rid s
  | next {s t : MachineState} : pureOp prog[s.pc]? → stepConcrete prog s rid = .next t →
      Traps prog rid t → Traps prog rid s

def Safe (prog : Array Insn) (rid : Nat) (s : MachineState) :=
  ∀ n, runsSafely prog rid n s

theorem advance {p r s t} (safe : Safe p r s) (step : stepConcrete p s r = .next t) : Safe p r t := by
  intro n
  have h := (runsSafely.eq_2 .. ▸ safe (n+1))
  simpa only [step] using h.2

inductive Prep where
  | zero (d : Reg)
  | imm (d : Reg) (n : Int)
  | stack (d : Reg) (off : UInt32) (small : Bool)
  | extend (d src : Reg) (k : ReqKind)
  | boolean (d : Reg)

def Prep.ins : Prep → Insn
  | .zero d => .aluReg .xor .w32 d d
  | .imm d n => .movImm .w64 d n
  | .stack d off small => .callerStackLoad (if small then .w32 else .w64) d off
  | .extend d n k => match k with
    | .u8 => .movzxReg .w32 .w8 d n | .u16 => .movzxReg .w32 .w16 d n
    | .i8 => .movsxReg .w64 .w8 d n | .i16 => .movsxReg .w64 .w16 d n
    | .i32 => .movsxReg .w64 .w32 d n | _ => .movReg .w32 d n
  | .boolean d => .testReg .w32 d d

def prep : Option Insn → Option Prep
  | some (.movImm _ d n) => some (.imm d n)
  | some (.callerStackLoad w d off) => some (.stack d off (w == .w32))
  | some (.movzxReg _ w d n) => some (.extend d n (if w == .w8 then .u8 else .u16))
  | some (.movsxReg _ w d n) => some (.extend d n (match w with
    | .w8 => .i8 | .w16 => .i16 | _ => .i32))
  | some (.movReg _ d n) => some (.extend d n .u32)
  | some (.testReg .w32 d _) => some (.boolean d)
  | some (.aluReg .xor _ d _) => some (.zero d)
  | _ => none

def Prep.update (p : Array Insn) (pc : Nat) (a : Env) : Prep → Option (Nat × Env)
  | .zero d => some (pc+1,put a d (.lit 0))
  | .imm d n => some (pc+1,put a d (.lit (BitVec.ofInt 64 n)))
  | .stack d off small => some (pc+1,put a d (.arg true off.toNat (if small then .u32 else .word)))
  | .extend d src k => match a src with
    | .arg b i .word =>
      if k = .word ∨ k = .bool then none else some (pc+1,put a d (.arg b i k))
    | _ => none
  | .boolean d => match a d with
    | .arg b i .u8 =>
      if d ≠ .r11 ∧ p[pc+1]? = some (.movImm .w32 d 0) ∧ p[pc+2]? = some (.movImm .w32 .r11 1) ∧
          p[pc+3]? = some (.cmovReg .ne .w32 d .r11) then
        some (pc+4,put (put a .r11 (.lit 1)) d (.arg b i .bool))
      else none
    | _ => none

theorem models_put {e s a} (h : Models e s a) (d : Reg) (v : ReqAtom) (pc : Nat) (f : Flags) :
    Models e {s with regs := s.regs.set d (value e v), pc, flags := f} (put a d v) := by
  refine ⟨h.1,fun r => ?_⟩
  simp [put,RegFile.set,apply_ite (value e),h.2]

variable {p : Array Insn} {rid : Nat} {s e : MachineState} {a : Env}

private theorem single {d v} (h : Models e s a) (safe : Safe p rid s)
    (pure : pureOp p[s.pc]?)
    (exec : stepConcrete p s rid = .next {s with pc := s.pc+1, regs := s.regs.set d (value e v)})
    (tail : ∀ t : MachineState, t.pc = s.pc+1 → Models e t (put a d v) → Safe p rid t → Traps p rid t) :
    Traps p rid s :=
  .next pure exec (tail _ rfl (models_put h d v _ _) (advance safe exec))

theorem prep_sound {op : Prep} {pc b} (h : Models e s a) (safe : Safe p rid s)
    (ins : p[s.pc]? = some op.ins) (upd : op.update p s.pc a = some (pc,b))
    (tail : ∀ t : MachineState, t.pc = pc → Models e t b → Safe p rid t → Traps p rid t) :
    Traps p rid s := by
  have progress : stepConcrete p s rid ≠ .fault := by
    intro hf
    have h' := safe 1
    simp [runsSafely,hf] at h'
  cases op with
  | zero d =>
    cases upd
    have hd : d ≠ .rsp := by
      intro eq; subst d; simp [stepConcrete,ins,Prep.ins,Insn.stackSafe] at progress
    let f := aluFlags .xor .w32 (s.regs.get d) (s.regs.get d) s.flags
    have st : stepConcrete p s rid = .next {s with pc := s.pc+1,regs := s.regs.set d 0,flags := f} := by
      simp [stepConcrete,ins,Prep.ins,Insn.stackSafe,hd,evalAlu,writeBits,f]
    exact .next (by rw [ins]; rfl) st (tail _ rfl (models_put h d (.lit 0) _ _) (advance safe st))
  | imm d n =>
    simp only [Prep.update,Option.some.injEq,Prod.mk.injEq] at upd
    obtain ⟨rfl,rfl⟩ := upd
    apply single h safe _ _ tail
    · rw [ins]; rfl
    · simp only [stepConcrete,ins,Prep.ins,Insn.stackSafe,Bool.not_true,Bool.false_eq_true,↓reduceIte] at progress ⊢
      split at progress <;> simp_all [value,RegFile.write,writeBits]
  | stack d off small =>
    simp only [Prep.update,Option.some.injEq,Prod.mk.injEq] at upd
    obtain ⟨rfl,rfl⟩ := upd
    apply single h safe _ _ tail
    · rw [ins]; rfl
    · simp only [stepConcrete,ins,Prep.ins,Insn.stackSafe,Bool.not_true,Bool.false_eq_true,↓reduceIte] at progress ⊢
      split at progress
      · contradiction
      · rename_i valid
        rw [ite_eq_right valid]
        split at progress
        · contradiction
        · rename_i x hx
          cases small <;> simp [value,← h.1,hx,norm,RegFile.write,writeBits]
  | extend d src k =>
    simp only [Prep.update] at upd
    split at upd <;> try contradiction
    rename_i stack i hs
    split at upd <;> try contradiction
    rename_i good
    cases upd
    apply single h safe _ _ tail
    · rw [ins]; cases k <;> rfl
    · have rd := (h.2 src).trans (congrArg (value e) hs)
      simp only [stepConcrete,ins] at progress ⊢
      have hd : (d == .rsp) = false ∧ (src != .rsp) = true := by
        cases k <;> simp [Prep.ins,Insn.stackSafe] at progress <;> grind
      cases k <;> try contradiction
      all_goals
        cases stack <;> simp [Prep.ins,Insn.stackSafe,hd.1,hd.2,rd,value,norm,RegFile.write,writeBits] at good ⊢
  | boolean d =>
    simp only [Prep.update] at upd
    split at upd <;> try contradiction
    rename_i stack i hs
    split at upd <;> try contradiction
    rename_i ok
    obtain ⟨hne,i₁,i₂,i₃⟩ := ok
    cases upd
    have rd := (h.2 d).trans (congrArg (value e) hs)
    have hd : d ≠ .rsp := by
      intro eq; subst d; simp [stepConcrete,ins,Prep.ins,Insn.stackSafe] at progress
    let f := cmpFlags .w32 (s.regs.get d) 0
    let t := {s with pc := s.pc+1, flags := f}
    let u := {t with pc := s.pc+2, regs := s.regs.set d 0}
    let v := {u with pc := s.pc+3, regs := u.regs.set .r11 1}
    let w := {s with pc := s.pc+4, flags := f, regs := (s.regs.set .r11 1).set d (value e (.arg stack i .bool))}
    have st : stepConcrete p s rid = .next t := by
      simp [stepConcrete,ins,Prep.ins,Insn.stackSafe,hd,t,f,test_zero]
    have tu : stepConcrete p t rid = .next u := by
      simp [stepConcrete,t,i₁,Insn.stackSafe,hd,u]; rfl
    have uv : stepConcrete p u rid = .next v := by
      simp only [stepConcrete,show p[u.pc]? = _ from i₂]; rfl
    have vw : stepConcrete p v rid = .next w := by
      simp only [stepConcrete,show p[v.pc]? = _ from i₃,Insn.stackSafe]
      simp [hd,v,u,t,w,f,RegFile.write,writeBits,RegFile.set,rd,hne]
      split <;> congr 2 <;> funext r <;> cases stack <;> simp_all [value,norm] <;> grind
    refine .next (by rw [ins]; rfl) st (.next (by change pureOp p[s.pc+1]?; rw [i₁]; rfl) tu
      (.next (by change pureOp p[s.pc+2]?; rw [i₂]; rfl) uv
      (.next (by change pureOp p[s.pc+3]?; rw [i₃]; rfl) vw (tail w rfl ?_ ?_))))
    · exact models_put (models_put h .r11 (.lit 1) s.pc f) _ _ _ _
    · exact advance (advance (advance (advance safe st) tu) uv) vw

def compares (a : Env) (q : RequiresPred) : Option Insn → Bool
  | some (.testReg .w64 l r) => l != .rsp && decide (l = r ∧ a l = q.lhs ∧ .lit 0 = q.rhs)
  | some (.cmpReg .w64 l r) => l != .rsp && r != .rsp && decide (a l = q.lhs ∧ a r = q.rhs)
  | some (.cmpImm .w64 l n) => l != .rsp && decide (a l = q.lhs ∧ .lit (BitVec.ofInt 64 n) = q.rhs)
  | _ => false

theorem compare_sound {q} (h : Models e s a) (hc : compares a q p[s.pc]?) :
    pureOp p[s.pc]? = true ∧ stepConcrete p s rid = .next
      {s with pc := s.pc+1, flags := cmpFlags .w64 (value e q.lhs) (value e q.rhs)} := by
  unfold compares at hc
  split at hc
  · rename_i l r ins
    obtain ⟨hd,eq,x,y⟩ := (show l ≠ .rsp ∧ l = r ∧ a l = q.lhs ∧ .lit 0 = q.rhs by simpa using hc)
    subst r
    rw [ins]
    exact ⟨rfl,by simp [stepConcrete,ins,Insn.stackSafe,hd,test_zero,h.2,x,← y,value]⟩
  · rename_i l r ins
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    rw [ins]
    exact ⟨rfl,by simp only [stepConcrete,ins,Insn.stackSafe,hc.1.1,hc.1.2,h.2,hc.2.1,hc.2.2]; rfl⟩
  · rename_i l n ins
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    rw [ins]
    exact ⟨rfl,by simp only [stepConcrete,ins,Insn.stackSafe,hc.1,h.2,hc.2.1,← hc.2.2]; rfl⟩
  · contradiction

def branch (p : Array Insn) (q : RequiresPred) : Option Insn → Bool
  | some (.jcc c t) => decide (c = (cond q.op).neg ∧ p[t]? = some .trap)
  | _ => false

/-- Follow the successful fall-through only. Every rejected comparison
    must branch directly to a checked UD2, including on a cold shared path. -/
def scan (p : Array Insn) : Nat → Nat → Env → List RequiresPred → Bool
  | _, _, _, [] => true
  | 0, _, _, _::_ => false
  | fuel+1, pc, a, q::qs =>
    match prep p[pc]? with
    | some op => decide (p[pc]? = some op.ins) &&
      match op.update p pc a with
      | some (next,b) => scan p fuel next b (q::qs)
      | none => false
    | none => compares a q p[pc]? && branch p q p[pc+1]? && scan p fuel (pc+2) a qs

theorem scan_sound {fuel ps} (safe : Safe p rid s) (h : Models e s a)
    (ok : scan p fuel s.pc a ps) (bad : evalRequires (fun x => (value e x).toNat) ps = false) :
    Traps p rid s := by
  induction fuel generalizing ps a s with
  | zero => cases ps <;> contradiction
  | succ n ih =>
    cases ps with
    | nil => contradiction
    | cons q qs =>
      rw [scan] at ok
      split at ok
      · obtain ⟨ins,ok⟩ := Bool.and_eq_true_iff.mp ok
        split at ok
        · rename_i next b upd
          apply prep_sound h safe (of_decide_eq_true ins) upd
          intro t ht ht' safe'
          exact ih safe' ht' (ht.symm ▸ ok) bad
        · contradiction
      · simp only [Bool.and_eq_true] at ok
        obtain ⟨⟨hc,hb⟩,ok⟩ := ok
        obtain ⟨pure,exec⟩ := compare_sound (rid := rid) h hc
        refine .next pure exec ?_
        unfold branch at hb
        split at hb <;> try contradiction
        rename_i c target ins
        obtain ⟨rfl,trap⟩ := of_decide_eq_true hb
        let t := {s with pc := s.pc+1, flags := cmpFlags .w64 (value e q.lhs) (value e q.rhs)}
        have j : p[t.pc]? = some (.jcc (cond q.op).neg target) := ins
        have jump : stepConcrete p t rid = .next {t with pc := if q.op.test (value e q.lhs).toNat (value e q.rhs).toNat then s.pc+2 else target} := by
          simp only [stepConcrete,j,Insn.stackSafe]
          simp [t,test]
          cases q.op.test (value e q.lhs).toNat (value e q.rhs).toNat <;> rfl
        refine .next (by change pureOp p[t.pc]?; rw [j]; rfl) jump ?_
        rw [requires_cons] at bad
        split
        · rename_i pass
          simp only [pass,Bool.true_and] at bad
          rw [ite_eq_left pass] at jump
          exact ih (advance (advance safe exec) jump) h ok bad
        · exact .stop trap (by simp only [stepConcrete,trap]; rfl)

def check (p : Array Insn) (ps : List RequiresPred) := scan p p.size 0 init ps

theorem checked {ps} (ok : check p ps) (safe : Safe p rid e) (pc : e.pc = 0)
    (bad : evalRequires (fun x => (value e x).toNat) ps = false) : Traps p rid e := by
  have h : Models e e init := ⟨rfl, fun r => by cases r <;> rfl⟩
  exact scan_sound (fuel := p.size) safe h (by rw [pc]; exact ok) bad

end MallowCert.X86.Guards
