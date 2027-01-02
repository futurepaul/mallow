import MallowCert.Core.ConstTime
import MallowCert.Wire

namespace MallowCert.X86.Ct
open Core

abbrev V := Fin 32
abbrev Word := BitVec 64

def level (b : Bool) : FlowLevel := if b then .priv else .pub

/-- Dirty qwords use signed offsets from entry RSP. Deallocating a slot
    loses its value in the safety model but never erases its obligation. -/
structure Flow where
  xs : List Reg := []
  vs : List V := []
  flags : FlowLevel := .pub
  heap : FlowLevel := .pub
  caller : FlowLevel := .pub
  sp : Int := 0
  dirty : List Int := []
  deriving DecidableEq

def initial (mask : Nat) : Flow :=
  { xs := Reg.all.filter fun r => mask.testBit r.toNat
    vs := (List.finRange 32).filter fun v => mask.testBit (32+v.val)
    heap := level (mask.testBit 16)
    caller := level (mask.testBit 17) }

def lookup {α} [DecidableEq α] (xs : List α) (r : α) := level (decide (r ∈ xs))

def Flow.x (a : Flow) (r : Reg) := lookup a.xs r
def Flow.v (a : Flow) (r : V) := lookup a.vs r
def Flow.env (a : Flow) : CtEnv Reg := ⟨a.x⟩
def Flow.slot (a : Flow) (k : Int) := if 0 < k then a.caller else lookup a.dirty k
def mark {α} [DecidableEq α] (xs : List α) (d : α) (l : FlowLevel) :=
  (if l = .priv then [d] else []) ++ xs.filter (· != d)

def Flow.put (a : Flow) (d : Reg) (l : FlowLevel) := {a with xs := mark a.xs d l}
def Flow.write (a : Flow) (d : Reg) (w : Width) (l : FlowLevel) :=
  a.put d (match w with | .w8 | .w16 => flowJoin (a.x d) l | _ => l)
def Flow.setF (a : Flow) (l : FlowLevel) := {a with flags := l}
def Flow.resize (a : Flow) (sp : Int) := {a with sp}
def Flow.spill (a : Flow) (off : Int) (r : Reg) :=
  {a with dirty := mark a.dirty off (a.x r)}
def Flow.clear (a : Flow) (n : Nat) :=
  {a with dirty := a.dirty.filter fun k => !(a.sp ≤ k && k + 8 ≤ a.sp + n)}

def RegEq (a : Flow) (s t : RegFile) := a.env.LowEquiv (V := fun _ => Word) s.get t.get

structure Low (a : Flow) (s t : MachineState) : Prop where
  regs : RegEq a s.regs t.regs
  vec : ∀ r, a.v r = .pub → s.vregs r = t.vregs r
  flags : a.flags = .pub → s.flags = t.flags
  left : s.mem.spDelta = a.sp
  right : t.mem.spDelta = a.sp
  stack : s.stackBlock = t.stackBlock
  slots : ∀ k, a.slot k = .pub → s.slots k = t.slots k
  heap : a.heap = .pub → s.mem.regions = t.mem.regions

variable {a : Flow} {s t : MachineState}

theorem Low.get (h : Low a s t) (r : Reg) (pub : a.x r = .pub) :
    s.regs.get r = t.regs.get r := h.regs r pub

theorem Low.release (h : Low a s t) (r : Reg) :
    (a.env.declassify r).LowEquiv (V := fun _ => Word) s.regs.get t.regs.get ↔
      s.regs.get r = t.regs.get r := ct_declassify_sound h.regs r

theorem mark_level {α} [DecidableEq α] (xs : List α) (d i : α) (l : FlowLevel) :
    lookup (mark xs d l) i = if i = d then l else lookup xs i := by
  by_cases same : i = d <;> cases l <;> simp [lookup,mark,level,same]

theorem RegEq.put {r q : RegFile} (h : RegEq a r q) (d : Reg) (l : FlowLevel) {x y : Word}
    (eq : l = .pub → x = y) :
    RegEq (a.put d l) (r.set d x) (q.set d y) := by
  intro i hi
  change (a.put d l).x i = .pub at hi
  simp only [Flow.put,Flow.x,mark_level] at hi
  by_cases same : i = d
  · simpa [RegFile.set,same] using eq (by simpa [same] using hi)
  · simpa [RegFile.set,same] using h i (by simpa [Flow.env,Flow.x,same] using hi)

theorem RegEq.write {r q : RegFile} (h : RegEq a r q) (d : Reg) (w : Width) (l : FlowLevel) {x y : Word}
    (eq : l = .pub → x = y) :
    RegEq (a.write d w l) (r.write d w x) (q.write d w y) := by
  apply h.put
  cases w <;> simp only [flowJoin_pub,writeBits] <;> intro ok
  all_goals first | rw [h d ok.1,eq ok.2] | rw [eq ok]

theorem RegEq.same (h : Low a s t) (d : Reg) {x y : Word} (eq : a.x d = .pub → x = y) :
    RegEq a (s.regs.set d x) (t.regs.set d y) := by
  intro i hi
  by_cases same : i = d
  · subst i; simpa [RegFile.set] using eq hi
  simpa [RegFile.set,same] using h.get i hi

theorem Low.spill (h : Low a s t) (r : Reg) (sp off : Int) (neg : off ≤ 0) :
    Low ((a.resize sp).spill off r)
      {s with mem := {s.mem with spDelta := sp}, slots := setSlot s.slots off (s.regs.get r)}
      {t with mem := {t.mem with spDelta := sp}, slots := setSlot t.slots off (t.regs.get r)} := by
  refine {h with left := rfl,right := rfl,slots := ?_}
  intro k hk
  simp only [Flow.spill,Flow.slot,Flow.resize,mark_level] at hk
  by_cases same : k = off
  · subst k
    simp only [show ¬ 0 < off by omega,↓reduceIte] at hk
    simpa [setSlot] using h.get r hk
  simpa [setSlot,same] using h.slots k (by simpa [Flow.slot,same] using hk)

/-- The opaque x86 vector bank used for safety permits independent results.
    For timing, specialize it to any deterministic function at each PC of
    the decoded operand values. Memory payloads may vary independently. -/
structure Aux where
  dst : Option V := none
  src : List V := []
  gp : Option Reg := none
  load : Bool := false
  upper : Bool := false
  prefetch : Option MemOp := none
  allowed : Bool := true

def aux : MachInsn → Aux
  | .prefetcht0 m => {prefetch := some (m.toMem .w8)}
  | .gprToVec _ d r _ => {dst := some d.index,src := [d.index],gp := some r}
  | .vecToGpr _ _ r .. | .vecStore _ _ r _ => {src := [r.index]}
  | .vecPtestMem r _ => {src := [r.index],load := true}
  | .vecLoad op _ d _ => {dst := some d.index,src := [d.index],load := true,allowed := op != .vsqrtps}
  | .vecAluMem op d l _ => {dst := some d.index,src := [d.index,l.index],load := true,allowed := op != .vdivps}
  | .vecPure (.sha op d r) =>
    {dst := some d.index,src := [d.index,r.index] ++ if op == .sha256rnds2 then [0] else []}
  | .vecPure (.sse op d r) =>
    {dst := some d.index,src := [d.index,r.index],
     allowed := ![Mach.SseOp.divss,.divsd,.sqrtss,.sqrtsd].contains op}
  | .vecPure (.rr .vptest d r) => {src := [d.index,r.index]}
  | .vecPure (.rr op d r) => {dst := some d.index,src := [r.index],allowed := op != .vsqrtps}
  | .vecPure (.rri _ d r _) => {dst := some d.index,src := [r.index]}
  | .vecPure (.rrr op d l r) =>
    {dst := some d.index,src := [l.index,r.index] ++
      (if op == .vfmadd231ps || op == .vpdpbusd || op == .vpermi2b then [d.index] else []),
     allowed := op != .vdivss && op != .vdivps}
  | .vecPure (.rrri _ d l r _) => {dst := some d.index,src := [l.index,r.index]}
  | .vecPure (.vpblendvb d l r k) => {dst := some d.index,src := [l.index,r.index,k.index]}
  | .vecPure (.maskRR _ d r _ z) =>
    {dst := some d.index,src := [r.index] ++ (if z then [] else [d.index]),allowed := false}
  | .vecPure .vzeroupper => {upper := true}
  | _ => {}

abbrev VectorFn := Nat → List (BitVec 512) → Option Word → Option (BitVec 512) → VecResult

def Aux.result (z : Aux) (fn : VectorFn) (s : MachineState) : VecResult :=
  let x := fn s.pc (z.src.map s.vregs) (z.gp.map s.regs.get)
    (if z.load then some (s.vecOracle s.vecCount).data else none)
  {x with bank := fun i => if z.dst = some i then x.data
    else if z.upper && i.val < 16 then (s.vregs i).truncate 128 |>.zeroExtend 512 else s.vregs i}

def Aux.install (z : Aux) (fn : VectorFn) (s : MachineState) : MachineState :=
  {s with vecOracle := fun _ => z.result fn s}

def Flow.opt (a : Flow) (r : Option Reg) := (r.map a.x).getD .pub
def Flow.inputs (a : Flow) (z : Aux) :=
  flowJoin (a.opt z.gp) (level (z.load || z.src.any fun v => a.v v == .priv))

def Flow.vector (a : Flow) (z : Aux) : Flow :=
  {a with vs := match z.dst with | some d => mark a.vs d (a.inputs z) | none => a.vs}

theorem Low.opt (h : Low a s t) {r} (pub : a.opt r = .pub) :
    r.map s.regs.get = r.map t.regs.get := by
  cases r with
  | none => rfl
  | some r => exact congrArg some (h.get r pub)

structure Oracle (a : Flow) (z : Aux) (s t : MachineState) : Prop where
  bank : ∀ i, (a.vector z).v i = .pub →
    (s.vecOracle s.vecCount).bank i = (t.vecOracle t.vecCount).bank i
  data : a.inputs z = .pub → (s.vecOracle s.vecCount).data = (t.vecOracle t.vecCount).data
  flags : a.inputs z = .pub → (s.vecOracle s.vecCount).flags = (t.vecOracle t.vecCount).flags

theorem Low.oracle (h : Low a s t) (pc : s.pc = t.pc) (fn : VectorFn) (z : Aux) :
    Oracle a z (z.install fn s) (z.install fn t) := by
  have eq (pub : a.inputs z = .pub) :
      fn s.pc (z.src.map s.vregs) (z.gp.map s.regs.get) (if z.load then some (s.vecOracle s.vecCount).data else none) =
      fn t.pc (z.src.map t.vregs) (z.gp.map t.regs.get) (if z.load then some (t.vecOracle t.vecCount).data else none) := by
    simp [Flow.inputs,level] at pub
    have ev : z.src.map s.vregs = z.src.map t.vregs := by
      apply List.map_congr_left
      intro i hi
      exact h.vec i (by have := pub.2.2 i hi; cases hv : a.v i <;> simp_all)
    simp only [pc,ev,h.opt pub.1,pub.2.1,Bool.false_eq_true,↓reduceIte]
  refine ⟨?_,fun pub => by have hd := congrArg VecResult.data (eq pub); exact hd,
    fun pub => by have hf := congrArg VecResult.flags (eq pub); exact hf⟩
  intro i pub
  simp only [Aux.install,Aux.result]
  by_cases same : z.dst = some i
  · simp only [Flow.vector,same,Flow.v,mark_level,↓reduceIte] at pub
    rw [eq pub]; simp [same]
  · have old : a.v i = .pub := by
      cases hd : z.dst with
      | none => simpa [Flow.vector,hd,Flow.v] using pub
      | some d =>
        have ne : i ≠ d := by rintro rfl; contradiction
        simpa [Flow.vector,hd,Flow.v,mark_level,ne] using pub
    simp [same,h.vec i old]

end MallowCert.X86.Ct
