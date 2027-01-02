import MallowCert.Arm64.Stack

namespace MallowCert.Arm64

variable {p : Arm64Policy} {im : Image} {e s : State} {ν : Nat → X} {a : Abs}

/-- SP offset of a constant stack address, from SP or a frame pointer. -/
def frameAt (a : Abs) (base : R) (off : Nat) : Option Nat :=
  if base = .sp then some off else
  match a.reg base with
  | .localAddr depth i _ d => if i = Sym.zero ∧ depth ≤ a.depth then some (a.depth-depth+d+off) else none
  | _ => none

/-- Constant offsets may address the frame or a declared caller argument. -/
def slotOK (p : Arm64Policy) (a : Abs) (o n : Nat) (wr : Bool) : Bool :=
  (o+n ≤ a.locals && (wr || hasInit a o n)) ||
    (!wr && p.args.any fun arg => a.depth+arg.1 ≤ o && o+n ≤ a.depth+arg.1+arg.2)

theorem slot_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e ν a s)
    {base off o n wr} (hf : frameAt a base off = some o) (ok : slotOK p a o n wr = true) :
    Span im a s ((s.read base).toNat + off) n wr (.slot o) := by
  have dep := h.depth
  have top := he.stack.2.1
  have lim := wf.2.1
  have eqd : s.sp.toNat + a.depth = e.sp.toNat := by unfold Abs.depth; omega
  have room : s.sp.toNat+o+n ≤ im.stackHi ∧ (wr = true → o+n ≤ a.locals) ∧
      (wr = true ∨ ∀ i < n, s.initialized (s.sp.toNat+o+i) = true) := by
    simp only [slotOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.any_eq_true] at ok
    rcases ok with ⟨fit,init⟩ | ⟨rfl,arg,ha,lo,hi⟩
    · exact ⟨by omega,fun _ => fit,init.imp_right (hasInit_sound h)⟩
    · obtain ⟨cap,init⟩ := he.args arg ha
      refine ⟨by omega,by simp,.inr ?_⟩
      intro i hi'
      have good := init (o-(a.depth+arg.1)+i) (by omega)
      rw [show s.sp.toNat+o+i = e.sp.toNat+arg.1+(o-(a.depth+arg.1)+i) by omega]
      exact (h.caller _ (by omega) (by omega)).2 good
  have pos : (s.read base).toNat + off = s.sp.toNat + o := by
    unfold frameAt at hf
    split at hf
    · subst base
      cases hf
      simp [State.read]
    · rename_i nb
      have hr := h.reg base nb
      split at hf <;> try contradiction
      rename_i depth i k d hv
      split at hf <;> try contradiction
      rename_i ok
      obtain ⟨rfl,le⟩ := ok
      cases hf
      rw [hv,Value.den,env_zero,env_sp] at hr
      rw [hr]
      simp only [BitVec.zero_shiftLeft,BitVec.add_zero,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show depth < 2^64 by omega)]
      rw [show 2^64-depth+e.sp.toNat = e.sp.toNat-depth+2^64 by omega,Nat.add_mod_right]
      repeat rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [pos]
  refine ⟨?_,by omega,fun hw => .inl (by have := room.2.1 hw; omega),rfl,room.1⟩
  simp only [Image.access,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  exact .inl ⟨⟨by omega,room.1⟩,room.2.2⟩

def ptrOK (p : Arm64Policy) (id : Sym) (off n : Nat) (wr : Bool) : Bool :=
  p.ptrs.any fun l => id == l.base.id && off+n ≤ l.size && (!wr || l.write)

theorem fixed_span_span (wf : MemWF im) (h : Holds im e ν a s) {r : Region} (hm : r ∈ im.regions)
    (live : r.alive = true) (free : r.inFlight = false) {pos n wr}
    (write : wr = true → r.writable = true ∧ r.fields = [])
    (lo : r.base.toNat ≤ pos) (hi : pos+n ≤ r.base.toNat+r.span) :
    Span im a s pos n wr .region := by
  obtain ⟨lim,sep⟩ := wf.2.2.2 r hm
  have := h.stack.1
  refine ⟨?_, by omega, fun _ => by omega, by unfold Place.spans; omega⟩
  rw [Image.access,Bool.or_eq_true]
  right
  apply List.any_eq_true.mpr
  refine ⟨r,hm,?_⟩
  cases wr
  · simp [live,free,lo,hi]
  · obtain ⟨w,f⟩ := write rfl
    simp [live,free,lo,hi,w,f,rawWriteOK]

theorem fixed_span (wf : MemWF im) (h : Holds im e ν a s) {r : Region} (hm : r ∈ im.regions)
    (live : r.alive = true) (free : r.inFlight = false) {pos n wr}
    (write : wr = true → r.writable = true ∧ r.fields = [])
    (lo : r.base.toNat ≤ pos) (hi : pos+n ≤ r.base.toNat+r.len) :
    Span im a s pos n wr .region :=
  fixed_span_span wf h hm live free write lo (Nat.le_trans hi (Nat.add_le_add_left r.len_le_span _))

theorem ptr_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e ν a s)
    {b off n wr} (ok : ptrOK p b off n wr = true) :
    Span im a s ((env e ν b).toNat + off) n wr .region ∧ (env e ν b).toNat + off < 2^64 := by
  simp [ptrOK] at ok
  obtain ⟨l,hl,⟨rfl,fit⟩,write⟩ := ok
  obtain ⟨hb,r,hm,rb,rl,live,free,perm⟩ := he.ptrs l hl
  rw [env_loc e ν hb,← rb]
  have := (wf.2.2.2 r hm).1
  have := r.len_le_span
  refine ⟨fixed_span wf h hm live free ?_ (by omega) (by omega),by omega⟩
  intro hw
  exact perm (by simpa [hw] using write)

/-- `x + y + n ≤ c`, shown through a bound on the difference `c - x`. -/
def splitOK (es : List SymEdge) (c x y : Sym) (n : Nat) : Bool :=
  c.canCombine x && prove es x c 0 && prove es y (Sym.diff c x) n

theorem split_sound {e : State} {ν : Nat → X} {es : List SymEdge} (h : ∀ d ∈ es, d.holds (env e ν)) {c x y : Sym} {n : Nat}
    (ok : splitOK es c x y n = true) : (env e ν x + env e ν y).toNat + n ≤ (env e ν c).toNat := by
  simp only [splitOK,Bool.and_eq_true] at ok
  obtain ⟨⟨_,order⟩,diff⟩ := ok
  have le := prove_sound h order
  have lt := prove_sound h diff
  rw [env_diff,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)] at lt
  rw [BitVec.toNat_add]
  have := Nat.mod_le ((env e ν x).toNat + (env e ν y).toNat) (2^64)
  omega

/-- Each way of proving a sum bound carries its own justification. -/
structure SumRule where
  name : String
  test : List SymEdge → Sym → Sym → Sym → Nat → Bool
  sound : ∀ {e : State} {ν : Nat → X} {es : List SymEdge}, (∀ d ∈ es, d.holds (env e ν)) →
    ∀ {c x y : Sym} {n : Nat}, test es c x y n = true →
      (env e ν x + env e ν y).toNat + n ≤ (env e ν c).toNat

private theorem sum_upper {es : List SymEdge} (h : ∀ d ∈ es, d.holds (env e ν)) (x y : Sym) :
    (env e ν x + env e ν y).toNat ≤ upper es x + upper es y := by
  rw [BitVec.toNat_add]
  exact Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add (upper_sound h x) (upper_sound h y))

namespace SumRule

def swap (rule : SumRule) : SumRule where
  name := rule.name ++ " (swapped)"
  test es c x y n := rule.test es c y x n
  sound := by
    intro e ν es h c x y n ok
    rw [BitVec.add_comm]
    exact rule.sound h ok

def difference : SumRule where
  name := "difference"
  test := splitOK
  sound := split_sound

def constants : SumRule where
  name := "constant bounds"
  test es c x y n := upper es x + upper es y + n ≤ lower es c
  sound := by
    intro e ν es h c x y n ok
    exact Nat.le_trans (Nat.add_le_add_right (sum_upper h x y) n)
      (Nat.le_trans (of_decide_eq_true ok) (lower_sound h c))

/-- A guard on the W sum applies to the X sum only when it fits in 32 bits. -/
def wordSum : SumRule where
  name := "checked W sum"
  test es c x y n := upper es x + upper es y < 2^32 && x.canCombine y && prove es (Sym.sum x y) c n
  sound := by
    intro e ν es h c x y n ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨small,_⟩,ok⟩ := ok
    have le := prove_sound h ok
    rw [env_sum] at le
    have hi := Nat.lt_of_le_of_lt (sum_upper h x y) small
    have : clip .w32 (env e ν x + env e ν y) = env e ν x + env e ν y := by
      apply BitVec.eq_of_toNat_eq
      change (_ &&& 0xffffffff#64).toNat = _
      rw [BitVec.toNat_and]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 32).trans (Nat.mod_eq_of_lt hi)
    rwa [this] at le

def offset : SumRule where
  name := "bounded offset"
  test es c x y n := prove es x c (upper es y + n)
  sound := by
    intro e ν es h c x y n ok
    have := prove_sound h ok
    have := upper_sound h y
    rw [BitVec.toNat_add]
    have := Nat.mod_le ((env e ν x).toNat + (env e ν y).toNat) (2^64)
    omega

end SumRule

def sumRules : List SumRule :=
  [.difference, .swap .difference, .constants, .wordSum, .offset, .swap .offset]

def sumOK (es : List SymEdge) (c x y : Sym) (n : Nat) : Bool :=
  sumRules.any (·.test es c x y n)

theorem sum_within {e : State} {ν : Nat → X} {es : List SymEdge} (h : ∀ d ∈ es, d.holds (env e ν)) {c x y : Sym} {n : Nat}
    (ok : sumOK es c x y n = true) : (env e ν x + env e ν y).toNat + n ≤ (env e ν c).toNat := by
  obtain ⟨rule, _, accepted⟩ := List.any_eq_true.mp ok
  exact rule.sound h accepted

-- Each pair exercises one table entry at the exact limit and one past it.
-- Difference in either order: x1 ≤ x3 and x2 + 2 ≤ (x3 - x1).
#guard sumOK [⟨.reg 1,.reg 3,0⟩, ⟨.reg 2,.diff (.reg 3) (.reg 1),2⟩] (.reg 3) (.reg 1) (.reg 2) 2
#guard !sumOK [⟨.reg 1,.reg 3,0⟩, ⟨.reg 2,.diff (.reg 3) (.reg 1),2⟩] (.reg 3) (.reg 1) (.reg 2) 3
#guard sumOK [⟨.reg 1,.reg 3,0⟩, ⟨.reg 2,.diff (.reg 3) (.reg 1),2⟩] (.reg 3) (.reg 2) (.reg 1) 2
#guard !sumOK [⟨.reg 1,.reg 3,0⟩, ⟨.reg 2,.diff (.reg 3) (.reg 1),2⟩] (.reg 3) (.reg 2) (.reg 1) 3

-- Constant bounds: two byte symbols each have upper bound 255.
#guard sumOK [] (.const 512) (.trunc .byte (.reg 0)) (.trunc .byte (.reg 1)) 2
#guard !sumOK [] (.const 512) (.trunc .byte (.reg 0)) (.trunc .byte (.reg 1)) 3

-- W sum: adding zero to a full W register fits, adding one can wrap.
#guard sumOK [⟨.sum (.trunc .u32 (.reg 0)) (.reg 1),.reg 3,2⟩, ⟨.reg 1,.const 0,0⟩]
  (.reg 3) (.trunc .u32 (.reg 0)) (.reg 1) 2
#guard !sumOK [⟨.sum (.trunc .u32 (.reg 0)) (.reg 1),.reg 3,2⟩, ⟨.reg 1,.const 0,0⟩]
  (.reg 3) (.trunc .u32 (.reg 0)) (.reg 1) 3
#guard !sumOK [⟨.sum (.trunc .u32 (.reg 0)) (.reg 1),.reg 3,2⟩, ⟨.reg 1,.const 1,0⟩]
  (.reg 3) (.trunc .u32 (.reg 0)) (.reg 1) 2

-- Bounded offset in either order: a byte consumes 255 of the 257 units.
#guard sumOK [⟨.reg 1,.reg 3,257⟩] (.reg 3) (.reg 1) (.trunc .byte (.reg 0)) 2
#guard !sumOK [⟨.reg 1,.reg 3,257⟩] (.reg 3) (.reg 1) (.trunc .byte (.reg 0)) 3
#guard sumOK [⟨.reg 1,.reg 3,257⟩] (.reg 3) (.trunc .byte (.reg 0)) (.reg 1) 2
#guard !sumOK [⟨.reg 1,.reg 3,257⟩] (.reg 3) (.trunc .byte (.reg 0)) (.reg 1) 3

/-- Bound a byte cursor by any reachable element product. The other
    summand can be a masked runtime displacement. -/
private def bytesOK (es : List SymEdge) (l : Slice) (cursor extra : Sym) (bytes : Nat) : Bool :=
  (reach es cursor).any fun d =>
    match d.1 with
    | .diff (.scaled i k) (.const cut) =>
      i == l.count.id && k == l.stride && extra == Sym.zero &&
        decide (cut ≤ lower es i * k) && decide (bytes ≤ d.2 + cut)
    | .scaled i k =>
      let add := if extra == Sym.zero then 0 else upper es extra
      let need := Core.elements (add + bytes - d.2) k
      0 < k && k == l.stride && (prove es i l.count.id need ||
        (l.guarded && decide (upper es i + need ≤ 2^32)))
    | _ => false

private theorem bytes_sound {es : List SymEdge} (h : ∀ d ∈ es, d.holds (env e ν))
    {l : Slice} {x y bytes span}
    (nowrap : span < 2^64) (len : (env e ν l.count.id).toNat * l.stride ≤ span)
    (gd : l.guarded = true → 2^32 * l.stride ≤ span)
    (ok : bytesOK es l x y bytes = true) :
    (env e ν x + env e ν y).toNat + bytes ≤ span := by
  obtain ⟨d,hd,ok⟩ := List.any_eq_true.mp ok
  have bound := reach_sound h x d hd
  split at ok <;> try contradiction
  · rename_i i k cut eq
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,fits⟩,enough⟩ := ok
    have floor := Nat.mul_le_mul_right l.stride (lower_sound h l.count.id)
    have stride : l.stride < 2^64 ∨ (env e ν l.count.id).toNat = 0 := by
      by_cases z : (env e ν l.count.id).toNat = 0
      · exact .inr z
      have := Nat.le_mul_of_pos_left l.stride (show 0 < (env e ν l.count.id).toNat by omega)
      omega
    have prod : (env e ν (.scaled l.count.id l.stride)).toNat = (env e ν l.count.id).toNat * l.stride := by
      rw [env,BitVec.toNat_mul,BitVec.toNat_ofNat]
      rcases stride with small | z
      · rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (by omega)]
      simp [z]
    rw [eq,env_diff,env_const,BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def,prod,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega),
      prod,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at bound
    rw [env_zero,BitVec.add_zero]
    omega
  rename_i i k eq
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.or_eq_true] at ok
  obtain ⟨⟨pos,rfl⟩,ok⟩ := ok
  let add := if y = Sym.zero then 0 else upper es y
  have extra : (env e ν y).toNat ≤ add := by
    unfold add
    split
    · rename_i hy
      simp [hy,env_zero]
    exact upper_sound h y
  let need := Core.elements (add + bytes - d.2) l.stride
  have fit : ((env e ν i).toNat + need) * l.stride ≤ span := by
    rcases ok with ok | ⟨guarded,ok⟩
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (prove_sound h ok)) len
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans
        (Nat.add_le_add_right (upper_sound h i) _) ok)) (gd guarded)
  have pad : add + bytes - d.2 ≤ need * l.stride := Core.elements_cover pos
  have mul := Nat.mul_le_mul_left (env e ν i).toNat (Nat.mod_le l.stride (2^64))
  rw [eq,env,BitVec.toNat_mul,BitVec.toNat_ofNat] at bound
  have := Nat.mod_le ((env e ν i).toNat * (l.stride % 2^64)) (2^64)
  rw [Nat.add_mul] at fit
  rw [BitVec.toNat_add]
  have := Nat.mod_le ((env e ν x).toNat + (env e ν y).toNat) (2^64)
  omega

/-- Index within a slice, or below the constant extent of a pointee. -/
def elemOK (p : Arm64Policy) (es : List SymEdge) (b low i : Sym) (k d n : Nat) (wr : Bool) : Bool :=
  decide (0 < k ∧ k < 2^64) && ((p.slices.any fun l =>
    b == l.base.id && (!wr || l.write) && (
    (k == 1 && (bytesOK es l i low (d+n) || bytesOK es l low i (d+n))) ||
    (k == l.stride &&
    let units := Core.elements (d+n) l.stride
    (if low == Sym.zero then prove es i l.count.id units || splitOK es l.count.id i (Sym.const 0) units ||
        (l.guarded && decide (upper es i + units ≤ 2^32))
     else sumOK es l.count.id low i units ||
        (l.guarded && decide (upper es low + upper es i + units ≤ 2^32)))))) ||
   (p.ptrs.any fun l => b == l.base.id && (!wr || l.write) &&
     (upper es low + upper es i)*k + d + n ≤ l.size))

theorem elem_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e ν a s)
    {b low i k d n wr} {x : X} (hx : x = env e ν b + (env e ν low + env e ν i) * BitVec.ofNat 64 k + BitVec.ofNat 64 d)
    {off : Nat} (ok : elemOK p a.edges b low i k (d+off) n wr = true) :
    Span im a s (x.toNat + off) n wr .region ∧
      x.toNat = (env e ν b).toNat + (env e ν low + env e ν i).toNat * k + d := by
  simp only [elemOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨kpos,klim⟩,ok⟩ := ok
  rcases ok with ⟨l,hl,⟨rfl,write⟩,diff⟩ | ⟨l,hl,⟨rfl,write⟩,fit⟩
  · obtain ⟨hb,hc,_,r,hm,rb,rl,live,free,perm,guardH⟩ := he.slices l hl
    have nowrap := (wf.2.2.2 r hm).1
    rcases diff with ⟨rfl,ok⟩ | ⟨rfl,diff⟩
    · have len : (env e ν l.count.id).toNat * l.stride ≤ r.span := by
        rw [env_loc e ν hc,← rl]
        exact r.len_le_span
      have gd := fun g => Nat.le_trans (guardH g).2 r.guardLen_le_span
      have fit : (env e ν low + env e ν i).toNat + (d+off+n) ≤ r.span := by
        rcases ok with ok | ok
        · rw [BitVec.add_comm]; exact bytes_sound h.edges (by omega) len gd ok
        exact bytes_sound h.edges (by omega) len gd ok
      rw [env_loc e ν hb,← rb] at hx ⊢
      have loc : x.toNat = r.base.toNat + (env e ν low + env e ν i).toNat * 1 + d := by
        rw [hx,BitVec.mul_one,Nat.mul_one,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat]
        repeat rw [Nat.mod_eq_of_lt (by omega)]
      refine ⟨?_,loc⟩
      rw [loc]
      refine fixed_span_span wf h hm live free ?_ (by omega) (by omega)
      intro hw
      exact perm (by simpa [hw] using write)
    have pad := Core.elements_cover (n := d+off+n) kpos
    have fitSpan : (env e ν low + env e ν i).toNat * l.stride + (d+off+n) ≤ r.span := by
      split at diff
      · subst low
        simp only [env_zero,BitVec.zero_add,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at diff ⊢
        rcases diff with (diff | diff) | ⟨hgd, hup⟩
        · have bound := prove_sound h.edges diff
          rw [env_loc e ν hc] at bound
          have fit := Nat.mul_le_mul_right l.stride bound
          rw [Nat.add_mul,← rl] at fit
          have hsp := r.len_le_span
          omega
        · have bound : (env e ν i).toNat + Core.elements (d + off + n) l.stride ≤ (env e ν l.count.id).toNat := by
            simpa [env_const] using split_sound h.edges diff
          rw [env_loc e ν hc] at bound
          have fit := Nat.mul_le_mul_right l.stride bound
          rw [Nat.add_mul,← rl] at fit
          have hsp := r.len_le_span
          omega
        · have hi := upper_sound h.edges i
          have hmul := Nat.mul_le_mul_right l.stride (show (env e ν i).toNat + Core.elements (d + off + n) l.stride ≤ 2^32 by omega)
          rw [Nat.add_mul] at hmul
          have hgdLen := (guardH hgd).2
          have hsp := r.guardLen_le_span
          omega
      · simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at diff
        rcases diff with diff | ⟨hgd, hup⟩
        · have bound := sum_within h.edges diff
          rw [env_loc e ν hc] at bound
          have fit := Nat.mul_le_mul_right l.stride bound
          rw [Nat.add_mul,← rl] at fit
          have hsp := r.len_le_span
          omega
        · have hi := sum_upper h.edges low i
          have hmul := Nat.mul_le_mul_right l.stride (show (env e ν low + env e ν i).toNat + Core.elements (d + off + n) l.stride ≤ 2^32 by omega)
          rw [Nat.add_mul] at hmul
          have hgdLen := (guardH hgd).2
          have hsp := r.guardLen_le_span
          omega
    rw [env_loc e ν hb,← rb] at hx ⊢
    have loc : x.toNat = r.base.toNat + (env e ν low + env e ν i).toNat * l.stride + d := by
      rw [hx,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt klim,BitVec.toNat_ofNat]
      repeat rw [Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_,loc⟩
    rw [loc]
    refine fixed_span_span wf h hm live free ?_ (by omega) (by omega)
    intro hw
    exact perm (by simpa [hw] using write)
  · obtain ⟨hb,r,hm,rb,rl,live,free,perm⟩ := he.ptrs l hl
    have nowrap := (wf.2.2.2 r hm).1
    have hsp := r.len_le_span
    have mul := Nat.mul_le_mul_right k (sum_upper h.edges low i)
    rw [env_loc e ν hb,← rb] at hx ⊢
    have loc : x.toNat = r.base.toNat + (env e ν low + env e ν i).toNat * k + d := by
      rw [hx,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt klim,BitVec.toNat_ofNat]
      repeat rw [Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_,loc⟩
    rw [loc]
    refine fixed_span wf h hm live free ?_ (by omega) (by omega)
    intro hw
    exact perm (by simpa [hw] using write)

/-- A constant offset from the start of a slice, below a proven length. -/
def headOK (p : Arm64Policy) (es : List SymEdge) (b : Sym) (d n : Nat) (wr : Bool) : Bool :=
  p.slices.any fun l => b == l.base.id && elemOK p es b Sym.zero (Sym.const 0) l.stride d n wr

theorem head_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e ν a s)
    {b d n wr} {x : X} (hx : x = env e ν b + BitVec.ofNat 64 d)
    {off : Nat} (ok : headOK p a.edges b (d+off) n wr = true) :
    Span im a s (x.toNat + off) n wr .region := by
  simp only [headOK,List.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨l,_,_,ok⟩ := ok
  exact (elem_sound wf he h (by rw [hx,env_zero,env_const]; simp) ok).1

def place (p : Arm64Policy) (a : Abs) (base : R) (off n : Nat) (wr : Bool) : Option Place :=
  match frameAt a base off with
  | some o => if slotOK p a o n wr then some (.slot o) else none
  | none =>
    if base = .sp then none else
    match a.reg base with
    | .ref b => if ptrOK p b off n wr || headOK p a.edges b (0+off) n wr then some .region else none
    | .plus b v => if ptrOK p b (v.toNat+off) n wr || headOK p a.edges b (v.toNat+off) n wr then some .region else none
    | .localAddr depth i k d =>
      let size := upper a.edges i * 2^k + n
      if depth = a.depth ∧ d+off+size ≤ a.locals ∧ (wr = true ∨ hasInit a (d+off) size = true) then
        some (.range (d+off) (d+off+size)) else none
    | .dataAddr name i k d => if p.globals.any fun l =>
        name == l.name && upper a.edges i * 2^k + d + off + n ≤ l.size && (!wr || l.write) then some .region else none
    | .addr b low i k d => if elemOK p a.edges b low i k (d+off) n wr then some .region else none
    | _ => none

theorem addr_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e ν a s)
    {base off n wr pl} (ok : place p a base off n wr = some pl) :
    Span im a s ((s.read base).toNat + off) n wr pl := by
  unfold place at ok
  split at ok
  · rename_i o hf
    split at ok <;> try contradiction
    cases ok
    exact slot_sound wf he h hf (by assumption)
  split at ok <;> try contradiction
  rename_i nb
  have hr := h.reg base nb
  split at ok <;> try contradiction
  · rename_i b hv
    split at ok <;> try contradiction
    rename_i good
    cases ok
    rw [hv,Value.den] at hr
    rcases Bool.or_eq_true_iff.mp good with good | good
    · rw [hr]
      exact (ptr_sound wf he h good).1
    · exact head_sound wf he h (by simpa using hr) good
  · rename_i b v hv
    split at ok <;> try contradiction
    rename_i good
    cases ok
    rw [hv,Value.den] at hr
    rcases Bool.or_eq_true_iff.mp good with good | good
    case inr => exact head_sound wf he h (by simpa using hr) good
    obtain ⟨span,lim⟩ := ptr_sound wf he h good
    rw [hr,BitVec.toNat_add,Nat.mod_eq_of_lt (by omega),Nat.add_assoc]
    exact span
  · rename_i depth i k d hv
    rw [hv,Value.den,env_sp] at hr
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i good
    cases ok
    obtain ⟨dep,fit,init⟩ := good
    have hd := h.depth
    have eqd : s.sp.toNat + depth = e.sp.toNat := by rw [dep]; unfold Abs.depth; omega
    have := he.stack.2.1
    have := wf.2.1
    have bound := Nat.mul_le_mul_right (2^k) (upper_sound h.edges i)
    have eq : (s.read base).toNat = s.sp.toNat + (env e ν i).toNat * 2^k + d := by
      rw [hr,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_sub,
        BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show depth < 2^64 by omega)]
      rw [show 2^64-depth+e.sp.toNat = s.sp.toNat+2^64 by omega,Nat.add_mod_right]
      repeat rw [Nat.mod_eq_of_lt (by omega)]
    rw [eq]
    refine ⟨?_, by omega, fun _ => by omega, by unfold Place.spans; omega⟩
    rw [Image.access,Bool.or_eq_true]
    left
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,List.all_eq_true,List.mem_range]
    refine ⟨⟨by omega,by omega⟩,init.imp_right ?_⟩
    intro good r hr'
    rw [show s.sp.toNat + (env e ν i).toNat * 2^k + d + off + r =
        s.sp.toNat + (d+off)+((env e ν i).toNat * 2^k+r) by omega]
    exact hasInit_sound h good _ (by omega)
  · rename_i name i k d hv
    split at ok <;> try contradiction
    rename_i good
    cases ok
    rw [hv,Value.den] at hr
    obtain ⟨v,resolve,eq⟩ := hr
    simp [List.any_eq_true] at good
    obtain ⟨l,hl,⟨rfl,fit⟩,write⟩ := good
    obtain ⟨r,hm,rb,rl,live,free,perm,rw'⟩ := he.globals l hl
    rw [rb] at resolve
    cases resolve
    have := (wf.2.2.2 r hm).1
    have := r.len_le_span
    have bound := Nat.mul_le_mul_right (2^k) (upper_sound h.edges i)
    rw [eq,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
    repeat rw [Nat.mod_eq_of_lt (by omega)]
    refine fixed_span wf h hm live free ?_ (by omega) (by omega)
    intro hw
    have yes : l.write = true := by simp [hw] at write; exact write
    exact ⟨perm.trans yes,rw' yes⟩
  · rename_i b low i k d hv
    split at ok <;> try contradiction
    rename_i good
    cases ok
    rw [hv,Value.den] at hr
    exact (elem_sound wf he h hr good).1

theorem scaled_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e ν a s)
    {base} {off : BitVec 12} {n wr pl} (nb : base ≠ Arm64Reg.xzr)
    (ok : place p a base (off.toNat*n) n wr = some pl) :
    let pos := (s.read base).toNat + off.toNat*n
    address im s base (.scaled off) n wr = some pos ∧ Span im a s pos n wr pl := by
  have good := addr_sound wf he h ok
  refine ⟨?_,good⟩
  have hi := good.2.1
  simp [address,guard,nb,good.1,hi]

/-- An index register as a sum of two symbols and a constant. -/
def indexParts : Value → Option (Sym × Sym × Nat)
  | .ref i => some (Sym.zero,i,0)
  | .lit c => some (Sym.zero,Sym.const c.toNat,0)
  | .plus i j => some (Sym.zero,i,j.toNat)
  | .addr low Sym.zero i 1 d => some (low,i,d)
  | _ => none

theorem indexParts_sound {v : Value} {x : X} (hv : v.den im (env e ν) x) {low i : Sym} {j : Nat}
    (ok : indexParts v = some (low,i,j)) : x = env e ν low + env e ν i + BitVec.ofNat 64 j := by
  unfold indexParts at ok
  split at ok <;> simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at ok
  all_goals
    obtain ⟨rfl,rfl,rfl⟩ := ok
    simp only [Value.den,env_zero,env_const] at hv ⊢
    simp [hv]

/-- Register offsets. The sum of base and scaled index must stay inside the
    region as an integer, because the machine address does not wrap. -/
def placeIndex (p : Arm64Policy) (a : Abs) (base m : R) (k n : Nat) (wr : Bool) : Option Place :=
  if base = .sp ∨ m = .sp then none else
  match indexParts (a.reg m) with
  | none => none
  | some (low,i,j) =>
    match a.reg base with
    | .ref b => if elemOK p a.edges b low i k (j*k) n wr then some .region else none
    | .dataAddr name Sym.zero 0 0 => if (p.globals.any fun l =>
        name == l.name && (upper a.edges low + upper a.edges i + j)*k + n ≤ l.size && (!wr || l.write)) = true then some .region else none
    | .localAddr depth Sym.zero 0 d =>
      let size := (upper a.edges i + j)*k + n
      if low = Sym.zero ∧ depth = a.depth ∧ d+size ≤ a.locals ∧ (wr = true ∨ hasInit a d size = true) then
        some (.range d (d+size)) else none
    | _ => none

theorem index_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e ν a s)
    {base m : R} {scale : Bool} {n wr pl} (nb : base ≠ Arm64Reg.xzr) (pos : 0 < n)
    (ok : placeIndex p a base m (if scale then n else 1) n wr = some pl) :
    let pos := (s.read base).toNat + (s.read m).toNat * (if scale then n else 1)
    address im s base (.index m scale) n wr = some pos ∧ Span im a s pos n wr pl := by
  have kpos : 0 < (if scale then n else 1) := by split <;> omega
  generalize hk : (if scale then n else 1) = k at ok kpos
  unfold placeIndex at ok
  split at ok
  · contradiction
  rename_i nsp
  simp only [not_or] at nsp
  have span : Span im a s ((s.read base).toNat + (s.read m).toNat * k) n wr pl := by
    split at ok
    · contradiction
    rename_i low i j parts
    have hm := indexParts_sound (h.reg m nsp.2) parts
    have hb := h.reg base nsp.1
    split at ok <;> try contradiction
    · rename_i b eq
      split at ok <;> try contradiction
      rename_i good
      cases ok
      rw [eq,Value.den] at hb
      obtain ⟨sp,loc⟩ := elem_sound (off := 0) wf he h
        (x := env e ν b + (env e ν low + env e ν i) * BitVec.ofNat 64 k + BitVec.ofNat 64 (j*k)) rfl good
      have lim := sp.2.1
      rw [Nat.add_zero,loc] at sp lim
      have total : ((env e ν low + env e ν i).toNat + j) * k < 2^64 := by rw [Nat.add_mul]; omega
      have le := Nat.le_mul_of_pos_right ((env e ν low + env e ν i).toNat + j) kpos
      have idx : (s.read m).toNat = (env e ν low + env e ν i).toNat + j := by
        rw [hm,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hb,idx,Nat.add_mul,← Nat.add_assoc]
      exact sp
    · rename_i name eq
      split at ok <;> try contradiction
      rename_i good
      cases ok
      rw [eq,Value.den,env_zero] at hb
      obtain ⟨v,resolve,hb⟩ := hb
      simp only [BitVec.zero_shiftLeft,BitVec.add_zero] at hb
      simp [List.any_eq_true] at good
      obtain ⟨l,hl,⟨rfl,fit⟩,write⟩ := good
      obtain ⟨r,hr,rb,rl,live,free,perm,rw'⟩ := he.globals l hl
      rw [rb] at resolve
      cases resolve
      have lim := (wf.2.2.2 r hr).1
      have := r.len_le_span
      have bound := Nat.mul_le_mul_right k (Nat.add_le_add_right (sum_upper h.edges low i) j)
      have le := Nat.le_mul_of_pos_right ((env e ν low + env e ν i).toNat + j) kpos
      have idx : (s.read m).toNat = (env e ν low + env e ν i).toNat + j := by
        rw [hm,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hb,idx]
      refine fixed_span wf h hr live free ?_ (by omega) (by omega)
      intro hw
      have yes : l.write = true := by simp [hw] at write; exact write
      exact ⟨perm.trans yes,rw' yes⟩
    · rename_i depth d eq
      dsimp only at ok
      split at ok <;> try contradiction
      rename_i good
      cases ok
      obtain ⟨rfl,dep,fit,init⟩ := good
      rw [eq,Value.den,env_sp,env_zero] at hb
      simp only [BitVec.zero_shiftLeft,BitVec.add_zero] at hb
      have hd := h.depth
      have eqd : s.sp.toNat + depth = e.sp.toNat := by rw [dep]; unfold Abs.depth; omega
      have := he.stack.2.1
      have := wf.2.1
      have bound := Nat.mul_le_mul_right k (Nat.add_le_add_right (upper_sound h.edges i) j)
      have le := Nat.le_mul_of_pos_right ((env e ν i).toNat + j) kpos
      have idx : (s.read m).toNat = (env e ν i).toNat + j := by
        rw [hm,env_zero,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega)]
        simp only [BitVec.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      have at_ : (s.read base).toNat = s.sp.toNat + d := by
        rw [hb,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show depth < 2^64 by omega)]
        rw [show 2^64-depth+e.sp.toNat = s.sp.toNat+2^64 by omega,Nat.add_mod_right]
        repeat rw [Nat.mod_eq_of_lt (by omega)]
      rw [at_,idx]
      refine ⟨?_, by omega, fun _ => by omega, by unfold Place.spans; omega⟩
      rw [Image.access,Bool.or_eq_true]
      left
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,List.all_eq_true,List.mem_range]
      refine ⟨⟨by omega,by omega⟩,init.imp_right ?_⟩
      intro good r hr'
      rw [show s.sp.toNat + d + ((env e ν i).toNat + j) * k + r =
          s.sp.toNat + d + (((env e ν i).toNat + j) * k + r) by omega]
      exact hasInit_sound h good _ (by omega)
  dsimp only
  refine ⟨?_,span⟩
  have hi := span.2.1
  simp [address,guard,nb,nsp.2,hk,span.1,hi]

/-- The word at a frame slot, or the projection of a caller argument. -/
def loadVal (a : Abs) (pl : Place) (n : Nat) (sx : Bool) : Value :=
  let rest : Value := if n < 8 then .bits ⟨0,BitVec.ofNat 64 (2^(bitsPerByte * n)-1)⟩ .unknown else .top
  if sx then .signedWord else
  match pl with
  | .slot o =>
    if n = 8 ∧ (a.mem.lookup o).isSome then (a.mem.lookup o).getD .top else
    if a.depth ≤ o ∧ o < a.depth + callerLimit then
      let id := Sym.caller (o-a.depth)
      if n = 8 then .ref id else if n = 4 then .ref (.trunc .u32 id) else if n = 2 then .ref (.trunc .u16 id) else
      if n = 1 then .ref (.trunc .byte id) else rest
    else rest
  | _ => rest

theorem lookup_mem {l : List (Nat × Value)} {o : Nat} {v : Value} (h : l.lookup o = some v) : (o,v) ∈ l := by
  induction l with
  | nil => contradiction
  | cons m l ih =>
    obtain ⟨k,w⟩ := m
    rw [List.lookup_cons] at h
    split at h
    · rename_i eq
      simp at eq h
      subst eq h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem mask_bit (k i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 (2^k-1)).getLsbD i = decide (i < k) := by
  rw [BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one]
  simp [hi]

theorem load_mask {f g : Nat → UInt8} {p n : Nat} (hn : n ≤ 8) (same : ∀ i < n, f (p+i) = g (p+i)) :
    (loadBytes f p n).truncate 64 = word g p &&& BitVec.ofNat 64 (2^(bitsPerByte * n)-1) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [BitVec.getLsbD_and,word_bit,mask_bit _ _ hi]
  simp only [BitVec.truncate,BitVec.getLsbD_setWidth]
  rw [load_bit _ _ (by omega)]
  by_cases lt : i < bitsPerByte * n
  · rw [same (i / bitsPerByte) (by omega)]; simp [hi,lt]
  · simp [lt]

theorem loadVal_sound (h : Holds im e ν a s) {pos n pl}
    (hs : Span im a s pos n false pl) (hn : n ≤ 8) :
    Value.den im (env e ν) ((s.load pos n).truncate 64) (loadVal a pl n false) := by
  have rest : Value.den im (env e ν) ((s.load pos n).truncate 64)
      (if n < 8 then .bits ⟨0,BitVec.ofNat 64 (2^(bitsPerByte * n)-1)⟩ .unknown else .top) := by
    split
    · rw [State.load,load_mask hn (g := s.bytes) (fun _ _ => rfl)]
      refine ⟨⟨by simp [BitVec.le_def],?_⟩,?_⟩
      · rw [BitVec.le_def,BitVec.toNat_and]
        exact Nat.and_le_right
      · change _ &&& ~~~(BitVec.allOnes 64) = 0
        simp
    · trivial
  unfold loadVal
  simp only [Bool.false_eq_true,ite_false]
  split
  · rename_i o
    obtain ⟨_,_,_,rfl,hi⟩ := hs
    split
    · rename_i good
      obtain ⟨rfl,some⟩ := good
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp some
      rw [hv]
      exact (h.mem _ (lookup_mem hv)).2
    split
    · rename_i good
      have dep := h.depth
      have eqd : s.sp.toNat + a.depth = e.sp.toNat := by unfold Abs.depth; omega
      have loc : env e ν (Sym.caller (o-a.depth)) = word e.bytes (s.sp.toNat+o) := by
        have := env_loc e ν (l := .stack (o-a.depth)) (by unfold Loc.ok; omega)
        rw [Loc.id] at this
        rw [this,Loc.read,show e.sp.toNat+(o-a.depth) = s.sp.toNat+o by omega]
      have masked := load_mask (f := s.bytes) (g := e.bytes) (p := s.sp.toNat+o) hn
        (fun i hi' => (h.caller _ (by omega) (by omega)).1)
      split
      · subst n
        rw [Value.den,loc,State.load,masked]
        exact BitVec.and_allOnes
      split
      · subst n; rw [Value.den,env_kind,loc,State.load,masked]; rfl
      split
      · subst n; rw [Value.den,env_kind,loc,State.load,masked]; rfl
      split
      · subst n; rw [Value.den,env_kind,loc,State.load,masked]; rfl
      · exact rest
    · exact rest
  · exact rest

end MallowCert.Arm64
