import MallowCert.Core.ColdFrame
import MallowCert.Arm64.Fuel
import MallowCert.Arm64.Step

namespace MallowCert.Arm64

def coldTarget (targets : List ProcGrant) (name : String) :=
  targets.any fun q => q.name == name && q.cold && !q.exported

namespace Cold
open Core.ColdFrame

def registers : List Arm64VReg :=
  [.v1,.v2,.v3,.v4,.v5,.v6,.v7,.v16,.v17,.v18,.v19,.v20,.v21,.v22,.v23,
   .v24,.v25,.v26,.v27,.v28,.v29,.v30,.v31]
def lanes := registers.map (·.code.toNat)
def count := lanes.length

def writes (p : Arm64Policy) (code : Array Arm64Insn) (pc : Nat) (r : Arm64VReg) : Bool :=
  match code[pc]? with
  | some (.bl name) => !coldTarget p.targets name
  | some (.crypto2 _ d _) | some (.crypto3 _ d ..) | some (.ldrQ d ..)
  | some (.memF _ false d ..) | some (.fp _ d _) | some (.neon _ _ d ..)
  | some (.extractV _ d ..) | some (.shiftV _ d ..) | some (.vec8 _ d _) => r == d
  | _ => false

def saved (p : Arm64Policy) (code : Array Arm64Insn) :=
  selected registers p.start p.stop (writes p code)

section
variable (xs : List Arm64VReg)

/-- Use the same address analysis as the safety checker, including
    indirectly addressed stack arrays. -/
def apart (p : Arm64Policy) (a : Abs) (frame : Nat) (base : R) (off : Offset) (size : Nat) : Bool :=
  let pl := match off with
    | .unscaled _ => none
    | .scaled k => place p a base (k.toNat*size) size true
    | .index m scale => placeIndex p a base m (if scale then size else 1) size true
  match pl with
  | some .region => true
  | some (.slot o) => o+size+8*xs.length ≤ frame
  | some (.range _ hi) => hi+8*xs.length ≤ frame
  | none => false

def lane (frame : Nat) (save : Bool) (t : Arm64VReg) (k : BitVec 12) : Action :=
    let j := xs.idxOf t
    if j < xs.length && (k.toNat+j+1)*8 == frame then
      if save then .save j else .restore j
    else if save && (k.toNat+1+xs.length)*8 > frame then .invalid else .body

def action (p : Arm64Policy) (facts : Nat → List Abs) (frame start pc : Nat) (i : Arm64Insn) : Action :=
  let store := fun base off size =>
    if (facts pc).all (fun a => apart xs p (prep p pc i a) frame base off size)
      then Action.body else .invalid
  match i with
  | .stp .. => .enter
  | .mov .w64 .x15 _ | .mov .w64 .x29 .sp | .addImm false .w64 .x29 .sp _ =>
      if pc < start then .enter else .body
  | .addImm sub .w64 .sp .sp k =>
      if k.toNat != frame then .invalid else if sub then .enter else .leave
  | .adjustSP .. => .invalid
  | .ldp .. => .leave
  | .b k => if ((pc : Int) + k.toInt).toNat == p.start then .invalid else .body
  | .ret => .ret
  | .memF w save t base off =>
    match w,base,off with
    | .w64,.sp,.scaled k => lane xs frame save t k
    | _,_,_ => if save then store base off (w.bits / bitsPerByte) else .body
  | .strQ _ base off => store base off 16
  | .mem op _ base off => if op.shape.2.1 then store base off op.shape.1 else .body
  | _ => .body

def row (p : Arm64Policy) (code : Array Arm64Insn) (facts : Nat → List Abs)
    (frame start pc : Nat) : Row :=
  match code[pc]? with
  | none => ⟨.invalid,[]⟩
  | some i => ⟨action xs p facts frame start pc i,exits code pc i⟩

def layout (p : Arm64Policy) (code : Array Arm64Insn) : Option (Nat × Nat) := Id.run do
  for pc in [p.start:p.stop] do
    match code[pc]? with
    | some (.stp ..) | some (.mov .w64 .x15 _) | some (.mov .w64 .x29 .sp)
    | some (.addImm false .w64 .x29 .sp _) => continue
    | some (.addImm true .w64 .sp .sp k) => return some (pc,k.toNat)
    | _ => return some (pc,0)
  return none

/-- Use a fixed position relative to entry SP, even across branches and
    calls. Every live frame must agree with the depth at allocation. -/
def depth (facts : Nat → List Abs) (start frame : Nat) : Nat :=
  ((facts start).head?.map Abs.depth).getD 0 + frame

def needsFrame : Arm64Insn → Bool
  | .mem .. | .memF .. | .strQ .. | .bl .. => true
  | _ => false

def anchored (facts : Nat → List Abs) (start frame pc : Nat) (i : Arm64Insn) : Bool :=
  !needsFrame i || (facts pc).all fun a => a.depth == depth facts start frame && a.locals == frame

def validFrame (p : Arm64Policy) (code : Array Arm64Insn) (facts : Nat → List Abs) : Bool :=
  match layout p code with
  | none => false
  | some (pc,frame) => frame ≥ xs.length*8 &&
    (List.range code.size).all (fun j =>
      code[j]?.all (anchored facts pc frame j)) &&
    check xs.length p.start p.stop (row xs p code facts frame pc)

def valid (p : Arm64Policy) (code : Array Arm64Insn) (facts : Nat → List Abs) : Bool :=
  validFrame (saved p code) p code facts

theorem restores_d {p code facts pc frame entry exit s}
    (ok : validFrame xs p code facts = true) (shape : layout p code = some (pc,frame))
    (run : Reach (row xs p code facts frame pc) p.start entry exit s)
    (ret : (row xs p code facts frame pc exit).action = .ret) :
    ∀ i < xs.length, s.reg i = entry i := by
  simp only [validFrame,shape,Bool.and_eq_true] at ok
  exact restored ok.2 run ret

/-- Concrete payload semantics for the scalar frame projection. -/
theorem store_payload {im : Image} {s t : State} {v : Arm64VReg} {k}
    (run : step im s (.memF .w64 true v .sp (.scaled k)) = some t) :
    word t.bytes (s.sp.toNat + k.toNat*8) = (s.v v).truncate 64 := by
  simp [step,guard,address,Option.bind_eq_some_iff,State.read,Arm64Width.bits] at run
  obtain ⟨_,_,⟨_,rfl⟩,rfl⟩ := run
  exact word_store s _ _

theorem load_payload {im : Image} {s t : State} {v : Arm64VReg} {k}
    (run : step im s (.memF .w64 false v .sp (.scaled k)) = some t) :
    (t.v v).truncate 64 = word s.bytes (s.sp.toNat + k.toNat*8) := by
  simp [step,guard,address,Option.bind_eq_some_iff,State.read,Arm64Width.bits] at run
  obtain ⟨_,_,⟨_,rfl⟩,rfl⟩ := run
  simp [State.putV,State.load,word]


def bank (s : Arm64.State) : Bank :=
  fun j => (s.v (xs.getD j .v0)).truncate 64

def bottom (facts : Nat → List Abs) (start f : Nat) (e : Arm64.State) :=
  e.sp.toNat - depth facts start f

def offset (base f j : Nat) := base + f - 8*(j+1)

def slots (base f : Nat) (s : Arm64.State) : Slots :=
  fun i => some (word s.bytes (offset base f i))

variable {xs} in
private theorem apart_sound {im p e ν a s base off n pos f}
    (wf : MemWF im) (he : Entry p im e) (h : Arm64.Holds im e ν a s)
    (ok : apart xs p a f base off n = true) (nz : 0 < n)
    (addr : address im s base off n true = some pos) :
    pos + n + 8*xs.length ≤ s.sp.toNat + f ∨ pos + n ≤ s.sp.toNat ∨ im.stackHi ≤ pos := by
  have nb : base ≠ Arm64Reg.xzr := by
    intro eq
    simp [address,eq,guard,Option.bind_eq_some_iff] at addr
  have finish {pl : Place} (span : Span im a s pos n true pl)
      (fit : (match some pl with
        | some .region => true
        | some (.slot o) => decide (o+n+8*xs.length ≤ f)
        | some (.range _ hi) => decide (hi+8*xs.length ≤ f)
        | none => false) = true) :
      pos + n + 8*xs.length ≤ s.sp.toNat + f ∨ pos + n ≤ s.sp.toNat ∨ im.stackHi ≤ pos := by
    have info := span.2.2.2
    cases pl <;> simp only [Place.spans,decide_eq_true_eq] at fit info <;> omega
  cases off with
  | unscaled => contradiction
  | scaled k =>
    simp only [apart] at ok
    generalize eq : place p a base (k.toNat*n) n true = pl at ok
    cases pl <;> try contradiction
    obtain ⟨ha,sp⟩ := scaled_sound wf he h nb eq
    rw [ha] at addr
    cases addr
    exact finish sp ok
  | index m scale =>
    simp only [apart] at ok
    generalize eq : placeIndex p a base m (if scale then n else 1) n true = pl at ok
    cases pl <;> try contradiction
    obtain ⟨ha,sp⟩ := index_sound wf he h nb nz eq
    rw [ha] at addr
    cases addr
    exact finish sp ok

private theorem store_same {s : Arm64.State} {pos size v loc}
    (disj : pos + size ≤ loc ∨ loc + 8 ≤ pos) :
    word (s.store pos size v).bytes loc = word s.bytes loc := by
  apply word_same
  intro i hi
  simp only [Arm64.State.store]
  split <;> first | rfl | omega

variable {xs} in
private theorem body_store {im p e ν a s base off n pos f pc ins facts start}
    (wf : MemWF im) (he : Entry p im e) (h : Arm64.Holds im e ν a s)
    (mem : a ∈ facts pc) (frame : xs.length*8 ≤ f) (atBase : bottom facts start f e = s.sp.toNat)
    (high : s.sp.toNat + f ≤ im.stackHi)
    (ok : (facts pc).all (fun b => apart xs p (prep p pc ins b) f base off n) = true)
    (nz : 0 < n) (addr : address im s base off n true = some pos) (v : Q) :
    ∀ i < xs.length, slots (bottom facts start f e) f (s.store pos n v) i =
      slots (bottom facts start f e) f s i := by
  obtain ⟨_,hh⟩ := prep_sound (p := p) h pc ins
  have disj := apart_sound wf he hh (List.all_eq_true.mp ok a mem) nz addr
  intro i hi
  rw [atBase]
  exact congrArg some (store_same (by unfold offset; omega))

variable {xs} (nd : xs.Nodup)
include nd in
private theorem lane_step {im : Image} {s t : Arm64.State} {v k f save}
    (size : xs.length*8 ≤ f) (ok : allowed xs.length (lane xs f save v k) = true)
    (run : Arm64.step im s (.memF .w64 save v .sp (.scaled k)) = some t) :
    Effect xs.length (bank xs s) (bank xs t) (slots s.sp.toNat f s) (slots s.sp.toNat f t)
      (lane xs f save v k) := by
  cases save
  · have payload := load_payload run
    simp [Arm64.step,guard,address,Option.bind_eq_some_iff,Arm64.State.read,Arm64Width.bits] at run
    obtain ⟨_,_,⟨_,rfl⟩,rfl⟩ := run
    simp [lane]
    split
    · next good =>
        refine ⟨?_,?_,fun _ _ _ => rfl⟩
        · intro x hx i hi ne
          simp only [bank,Arm64.State.putV,beq_iff_eq,ite_eq_right (mt (index_iff nd hi .v0 v good.1).mp ne)]
        · intro x hx
          rw [bank,(index_iff nd good.1 .v0 v good.1).mpr rfl,payload]
          simp only [slots,Option.some.injEq] at hx
          rw [← hx,show offset s.sp.toNat f (xs.idxOf v) =
            s.sp.toNat + k.toNat*8 by unfold offset; omega]
    · exact fun _ _ => rfl
  · have payload := store_payload run
    simp [Arm64.step,guard,address,Option.bind_eq_some_iff,Arm64.State.read,Arm64Width.bits] at run
    obtain ⟨_,_,⟨_,rfl⟩,rfl⟩ := run
    simp [lane] at ok ⊢
    split
    · next good =>
        refine ⟨fun _ _ => rfl,?_,?_⟩
        · rw [bank,(index_iff nd good.1 .v0 v good.1).mpr rfl,slots,show offset s.sp.toNat f (xs.idxOf v) =
            s.sp.toNat + k.toNat*8 by unfold offset; omega,payload]
        · intro i hi
          apply congrArg some
          apply store_same
          unfold offset
          omega
    · next bad =>
        split
        · next over => simp [bad,over,allowed] at ok
        · intro i hi
          apply congrArg some
          apply store_same
          unfold offset
          omega

private theorem put_bytes (s : Arm64.State) (r : R) (x : X) : (s.put r x).bytes = s.bytes := by
  unfold Arm64.State.put
  split <;> try split <;> rfl
  rfl

private theorem put_v (s : Arm64.State) (r : R) (x : X) : (s.put r x).v = s.v := by
  unfold Arm64.State.put
  split <;> try split <;> rfl
  rfl

private theorem at_frame {facts start f pc i im e ν a s}
    (stack : e.sp.toNat ≤ im.stackHi) (h : Arm64.Holds im e ν a s)
    (mem : a ∈ facts pc) (anchor : anchored facts start f pc i = true)
    (req : needsFrame i = true) :
    bottom facts start f e = s.sp.toNat ∧ s.sp.toNat + f ≤ im.stackHi := by
  simp only [anchored,req,Bool.not_true,Bool.false_or,List.all_eq_true,Bool.and_eq_true,
    beq_iff_eq] at anchor
  obtain ⟨dep,loc⟩ := anchor a mem
  have := h.depth
  unfold Abs.depth at dep
  unfold bottom
  omega

include nd in
private theorem native_step {im p e ν a s t i pc facts start f}
    (wf : MemWF im) (he : Entry p im e) (h : Arm64.Holds im e ν a s)
    (mem : a ∈ facts pc) (size : xs.length*8 ≤ f)
    (anchor : anchored facts start f pc i = true)
    (ok : allowed xs.length (action xs p facts f start pc i) = true)
    (st : Arm64.step im s i = some t) :
    Effect xs.length (bank xs s) (bank xs t) (slots (bottom facts start f e) f s)
      (slots (bottom facts start f e) f t) (action xs p facts f start pc i) := by
  have loc := at_frame he.stack.2.1 h mem anchor
  have valid : i.valid = true := by
    by_cases hv : i.valid = true
    · exact hv
    simp [Arm64.step,guard,hv,Option.bind_eq_some_iff] at st
  cases i
  case mem op r n off =>
    obtain ⟨base,high⟩ := loc rfl
    cases wr : op.shape.2.1 <;> simp [Arm64.step,valid,guard,wr,Option.bind_eq_some_iff] at st
    · obtain ⟨_,_,rfl⟩ := st
      simp [action,wr,Effect,slots,put_bytes]
    · obtain ⟨pos,addr,rfl⟩ := st
      simp only [action,wr,ite_true] at ok ⊢
      split at ok
      · next apart =>
          rw [ite_eq_left apart]
          exact body_store wf he h mem size base high apart
            (by cases op <;> first | decide | rename_i w; cases w <;> decide) addr ((s.read r).zeroExtend 128)
      · contradiction
  case strQ v n off =>
    obtain ⟨base,high⟩ := loc rfl
    simp [Arm64.step,valid,guard,Option.bind_eq_some_iff] at st
    obtain ⟨pos,addr,rfl⟩ := st
    simp only [action] at ok ⊢
    split at ok
    · next apart =>
        rw [ite_eq_left apart]
        exact body_store wf he h mem size base high apart (by decide) addr (s.v v)
    · contradiction
  case memF w save v n off =>
    obtain ⟨base,high⟩ := loc rfl
    revert ok
    simp only [action]
    split
    · rw [base]
      exact fun ok => lane_step nd size ok st
    · cases save <;> simp [Arm64.step,valid,guard,Option.bind_eq_some_iff] at st
      · obtain ⟨_,_,rfl⟩ := st
        exact fun _ _ _ => rfl
      · obtain ⟨pos,addr,rfl⟩ := st
        simp only [ite_true]
        split
        · next apart =>
            exact fun _ => body_store wf he h mem size base high apart
              (by cases w <;> decide) addr (s.v v)
        · intro ok; contradiction
  all_goals
    simp only [Arm64.step,valid,guard,ite_true,pure,Option.bind_eq_bind,Option.bind_some,
      branch,Option.bind_eq_some_iff,Option.some.injEq] at st
    try (guard_hyp st : ∃ _, _; obtain ⟨_,_,st⟩ := st)
    try simp only [Option.some.injEq] at st
    try subst t
    try contradiction
  all_goals
    simp only [action]
    repeat' first | contradiction | split
    all_goals simp [Effect,bank,slots,put_bytes,put_v,Arm64.State.putV,Arm64.State.store]

private theorem branch_pc {s t : Arm64.State} {take : Bool} {k : Int} {base pc : Nat}
    (hp : s.pc = base + 4*pc) (st : branch s take k = some t) :
    (t.pc-base)/4 = ((pc : Int) + if take then k else 1).toNat := by
  simp [branch,guard,Option.bind_eq_some_iff] at st
  obtain ⟨_,rfl⟩ := st
  cases take <;> simp <;> omega

theorem step_edge {im : Image} {s t : Arm64.State} {pc i}
    (hp : s.pc = im.base + 4*pc) (nr : i ≠ .ret) (nc : ∀ name, i ≠ .bl name)
    (st : Arm64.step im s i = some t)
    (hbr : ∀ n, i = .br n → (t.pc-im.base)/4 ∈ exits im.code pc i) :
    (t.pc-im.base)/4 ∈ exits im.code pc i := by
  have valid : i.valid = true := by
    by_cases h : i.valid = true
    · exact h
    simp [Arm64.step,guard,h,Option.bind_eq_some_iff] at st
  cases i
  case br n => exact hbr n rfl
  case ret => contradiction
  case bl => exact False.elim (nc _ rfl)
  all_goals
    simp only [Arm64.step,valid,guard,ite_true,pure,Option.bind_eq_bind,Option.bind_some] at st
    simp only [exits,List.mem_cons,List.not_mem_nil,or_false]
  case brk => contradiction
  case b => exact branch_pc hp st
  case cbz | cbnz | tb | tbnz63 | bCond =>
    rw [branch_pc hp st]
    split <;> simp
  all_goals
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at st
    try (guard_hyp st : ∃ _, _; obtain ⟨_,_,st⟩ := st)
  case' mem | memF => split at st
  all_goals
    try simp only [Option.some.injEq] at st
    subst t
    try simp only [put_pc,Arm64.State.putV,Arm64.State.store]
    omega

/-- One instruction or the return from a helper. Calls preserve memory at
    SP and above. ColdSound also establishes low-lane preservation for
    nested calls to certified cold helpers. -/
inductive Next (p : Arm64Policy) (im : Image) (e : Arm64.State) (facts : Nat → List Abs) :
    Nat → Arm64.State → Nat → Arm64.State → Prop
  | localStep {pc s i a ν t} : im.code[pc]? = some i → a ∈ facts pc →
      Arm64.Holds im e ν a s → Arm64.step im s i = some t →
      Next p im e facts pc s ((t.pc - im.base)/4) t
  | call {pc s name a ν t} : im.code[pc]? = some (.bl name) → a ∈ facts pc →
      Arm64.Holds im e ν a s → Caller im s t →
      (coldTarget p.targets name = true → ∀ v ∈ registers,
        (t.v v).truncate 64 = (s.v v).truncate 64) → Next p im e facts pc s (pc+1) t

include nd in
private theorem restores_selected {im p e facts start f exit t}
    (wf : MemWF im) (he : Entry p im e)
    (checked : validFrame xs p im.code facts = true) (shape : layout p im.code = some (start,f))
    (run : Path (row xs p im.code facts f start) (Next p im e facts) p.start e exit t)
    (ret : im.code[exit]? = some .ret) : ∀ i < xs.length, bank xs t i = bank xs e i := by
  simp only [validFrame,shape,Bool.and_eq_true,decide_eq_true_eq] at checked
  have size := checked.1.1
  have anchor {pc i} (get : im.code[pc]? = some i) : anchored facts start f pc i = true := by
    have lt := (Array.getElem?_eq_some_iff.mp get).choose
    have := List.all_eq_true.mp checked.1.2 pc (List.mem_range.mpr lt)
    simpa [get] using this
  refine native_restored (bank xs) (slots (bottom facts start f e) f) checked.2 run ?_
    (by simp [row,ret,action])
  intro pc s dst u step ok
  cases step with
  | localStep get mem hs st =>
    simp only [row,get] at ok ⊢
    exact native_step nd wf he hs mem size (anchor get) ok st
  | call get mem hs keep _ =>
    obtain ⟨base,high⟩ := at_frame he.stack.2.1 hs mem (anchor get) rfl
    simp only [row,get,action,Effect,slots,base]
    intro j hj
    apply congrArg some
    apply word_same
    intro k hk
    exact (keep _ (by unfold offset; omega) (by unfold offset; omega)).1

end

private theorem untouched {im : Image} {s t : Arm64.State} {i p pc r}
    (get : im.code[pc]? = some i) (keep : writes p im.code pc r = false)
    (st : Arm64.step im s i = some t) : t.v r = s.v r := by
  have valid : i.valid = true := by
    by_cases hv : i.valid = true
    · exact hv
    simp [Arm64.step,guard,hv,Option.bind_eq_some_iff] at st
  cases i <;> simp only [Arm64.step,valid,guard,ite_true,pure,Option.bind_eq_bind,
    Option.bind_some,branch,Option.bind_eq_some_iff,Option.some.injEq] at st
  case' mem | memF => split at st
  all_goals
    try (guard_hyp st : ∃ _, _; obtain ⟨_,_,st⟩ := st)
    try simp only [Option.some.injEq] at st
    try subst t
    try contradiction
    try simp only [writes,get,beq_eq_false_iff_ne] at keep
  all_goals simp_all [Arm64.State.putV,put_v,Arm64.State.store]

theorem restores_native {im p e facts start f exit t}
    (wf : MemWF im) (he : Entry p im e)
    (checked : valid p im.code facts = true) (shape : layout p im.code = some (start,f))
    (run : Path (row (saved p im.code) p im.code facts f start) (Next p im e facts) p.start e exit t)
    (ret : im.code[exit]? = some .ret) :
    ∀ v ∈ registers, (t.v v).truncate 64 = (e.v v).truncate 64 := by
  have nd : (saved p im.code).Nodup := List.Pairwise.filter _ (show registers.Nodup by decide)
  have result := restores_selected nd wf he checked shape run ret
  simp only [valid,validFrame,shape,Bool.and_eq_true] at checked
  refine complete (fun s : Arm64.State => fun v => (s.v v).truncate 64) .v0 checked.2 run result ?_
  intro pc s dst u st r hr keep
  cases st with
  | localStep get _ _ step => rw [untouched get keep step]
  | call get _ _ _ cold => exact cold (by simpa [writes,get] using keep) r hr

end Cold
end MallowCert.Arm64
