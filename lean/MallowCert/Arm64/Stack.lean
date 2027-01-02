import MallowCert.Arm64.State

namespace MallowCert.Arm64

variable {p : Arm64Policy} {im : Image} {e s : State} {ν : Nat → X} {a : Abs}

theorem Holds.putQ {d : Arm64VReg} {x : Q} (h : Holds im e ν a s) (hd : d ∉ savedV) :
    Holds im e ν a (s.putV d x) := by
  refine {h with vec := ?_}
  intro r hr
  have ne : r ≠ d := by rintro rfl; contradiction
  simpa [State.putV,ne] using h.vec r hr

theorem Saved.same {f g : Nat → UInt8} {pos pairs}
    (h : Saved e f pos pairs) (hg : ∀ i, pos ≤ i → g i = f i) : Saved e g pos pairs := by
  induction pairs generalizing pos with
  | nil => trivial
  | cons ab tail ih =>
    simp only [Saved] at *
    refine ⟨?_, ih h.2 (fun i hi => hg i (by omega))⟩
    rw [← h.1]
    unfold loadBytes
    congr 1
    funext acc i
    rw [hg _ (by omega)]

private theorem byte_cast (x : Q) : BitVec.ofNat 128 x.toNat.toUInt8.toNat = (x.truncate 8).zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate,BitVec.zeroExtend,Nat.toUInt8,UInt8.ofNat, UInt8.toNat]

-- Keep units visible in byte and slot arithmetic while exposing numerals to omega.
scoped notation "bitsPerByte" => (8 : Nat)
scoped notation "wordBytes" => (8 : Nat)

/-- A little endian load, bit by bit. Narrow loads are truncations of wide ones. -/
theorem load_bit (f : Nat → UInt8) (p : Nat) {n : Nat} (hn : n ≤ 16) (i : Nat) :
    (loadBytes f p n).getLsbD i = (decide (i < bitsPerByte * n) && (f (p + i / bitsPerByte)).toNat.testBit (i % bitsPerByte)) := by
  induction n with
  | zero => simp [loadBytes]
  | succ n ih =>
    have byte (j : Nat) (hj : 8 ≤ j) : (f (p+n)).toNat.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (f (p+n)).toNat_lt (Nat.pow_le_pow_right (by decide) hj))
    unfold loadBytes at *
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,BitVec.getLsbD_or,ih (by omega)]
    simp only [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ofNat]
    by_cases lt : i < bitsPerByte * n
    · simp [lt,show i < bitsPerByte * (n+1) by omega]
    · by_cases ub : i < bitsPerByte * (n+1)
      · have q : i / bitsPerByte = n := by omega
        simp [lt,ub,show i < 128 by omega,q,show i - bitsPerByte * n = i % bitsPerByte by omega,
          show i % bitsPerByte < 128 by omega]
      · simp [lt,ub,byte (i - bitsPerByte * n) (by omega)]

theorem store_load (s : State) (pos : Nat) (v : Q) :
    loadBytes (s.store pos 16 v).bytes pos 16 = v := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [load_bit _ _ (by decide)]
  have hb : (s.store pos 16 v).bytes (pos + i / bitsPerByte) = (v >>> (bitsPerByte * (i / bitsPerByte))).toNat.toUInt8 := by
    simp [State.store,show i / bitsPerByte < 16 by omega]
  have eq := congrArg (fun x : Q => x.getLsbD (i % bitsPerByte)) (byte_cast (v >>> (bitsPerByte * (i / bitsPerByte))))
  simp only [BitVec.getLsbD_ofNat,BitVec.truncate,BitVec.zeroExtend,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight] at eq
  rw [hb]
  simpa [show i < bitsPerByte * 16 by omega,show i % bitsPerByte < 128 by omega,
    show i % bitsPerByte < 8 by omega,show bitsPerByte * (i / bitsPerByte) + i % bitsPerByte = i by omega] using eq

theorem word_bit (f : Nat → UInt8) (p i : Nat) :
    (word f p).getLsbD i = (decide (i < 64) && (f (p + i / bitsPerByte)).toNat.testBit (i % bitsPerByte)) := by
  simp only [word,BitVec.truncate,BitVec.getLsbD_setWidth]
  rw [load_bit _ _ (by decide)]
  by_cases h : i < 64 <;> simp [h]

theorem word_same {f g : Nat → UInt8} {p : Nat} (h : ∀ i < 8, g (p+i) = f (p+i)) : word g p = word f p := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [word_bit,word_bit,h _ (by omega)]

theorem word_store (s : State) (pos : Nat) (v : Q) :
    word (s.store pos 8 v).bytes pos = v.truncate 64 := by
  have eq : word (s.store pos 8 v).bytes pos = word (s.store pos 16 v).bytes pos :=
    word_same fun i hi => by simp [State.store,hi,show i < 16 by omega]
  rw [eq]
  have full := store_load s pos v
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  have bit := congrArg (fun x : Q => x.getLsbD i) full
  simp only [load_bit _ _ (show 16 ≤ 16 by decide)] at bit
  rw [word_bit]
  simp only [BitVec.truncate,BitVec.getLsbD_setWidth,← bit]
  simp [hi,show i < 128 by omega]

theorem ro_stack (wf : MemWF im) (h : ReadOnly im e s.bytes im.shared)
    {pos n} (lo : im.stackLo ≤ pos) (hi : pos + n ≤ im.stackHi) (v : Q) :
    ReadOnly im e (s.store pos n v).bytes im.shared := by
  intro r hr hw i hi₁ hi₂ fixed
  have sep := (wf.2.2.2 r hr).2
  have hsp := r.len_le_span
  simp [State.store, show ¬ (pos ≤ i ∧ i < pos+n) by omega, h r hr hw i hi₁ hi₂ fixed]

def pushPair (p : Arm64Policy) (a : Abs) (u v : R) : Option Abs := do
  guard (a.locals = 0 ∧ (a.pairs.length + 1)*16 ≤ p.stackBytes ∧ u ≠ .sp ∧ v ≠ .sp ∧
    a.reg u = .ref u.entryId ∧ a.reg v = .ref v.entryId)
  return {a with init := 0, mem := [], pairs := (u,v) :: a.pairs}

theorem Holds.pristine (h : Holds im e ν a s) {r : R} (hr : r ≠ .sp)
    (hv : a.reg r = .ref r.entryId) : s.read r = e.read r := by
  simpa [hv,Value.den,env_entry e ν r hr] using h.reg r hr

theorem push_sound (wf : MemWF im) (he : Entry p im e) (h : Holds im e ν a s)
    {u v b} (ok : pushPair p a u v = some b) :
    im.stackLo + 16 ≤ s.sp.toNat ∧ Holds im e ν b
      (({s with sp := s.sp - 16} : State).store (s.sp.toNat-16) 16 (s.read v ++ s.read u)) := by
  simp [pushPair,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨hl,hs,hu,hv,ru,rv⟩,rfl⟩ := ok
  obtain ⟨_,hi,al⟩ := h.stack
  have dep := h.depth
  have := he.space
  have lo : im.stackLo + 16 ≤ s.sp.toNat := by omega
  have sp : (s.sp - 16).toNat = s.sp.toNat - 16 := by
    rw [BitVec.toNat_sub]; simp; omega
  refine ⟨lo, ?_, h.cmp, h.edges, ?_, ?_, ?_, ?_, h.platform, by simp, ?_, h.vec, by simp⟩
  · intro r hr
    simpa [State.store,State.read,hr] using h.reg r hr
  · simp only [stackOK,State.store,sp]; omega
  · simp only [State.store, sp,List.length_cons]; omega
  · simp only [State.store,sp,hl,Nat.add_zero,Saved]
    constructor
    · rw [h.pristine hu ru,h.pristine hv rv]
      exact store_load s _ _
    · have old := h.saved
      rw [hl,Nat.add_zero] at old
      rw [show s.sp.toNat - 16 + 16 = s.sp.toNat by omega]
      exact old.same fun i hi' => by simp; omega
  · exact ro_stack (s := s) (pos := s.sp.toNat-16) (n := 16) wf h.ro (by omega) (by omega) _

  · intro i hi₁ hi₂
    have old := h.caller i hi₁ hi₂
    simp [State.store,show ¬i < s.sp.toNat - 16 + 16 by omega,old.1]
    exact old.2

def popPair (a : Abs) (u v : R) : Option Abs := do
  guard (a.locals = 0 ∧ a.pairs = (u,v) :: a.pairs.tail ∧ u ≠ .sp ∧ v ≠ .sp)
  let t ← put a u (.ref u.entryId)
  let b ← put t v (.ref v.entryId)
  return {b with init := 0, mem := [], pairs := a.pairs.tail}

theorem put_frame {d v b} (ok : put a d v = some b) :
    b.locals = a.locals ∧ b.pairs = a.pairs ∧ ∀ s x, (State.put s d x).sp = s.sp := by
  unfold put at ok
  split at ok
  · contradiction
  rename_i hd
  simp at hd
  split at ok <;> simp only [Option.some.injEq] at ok <;> subst b <;>
    simp [State.put,hd.1] <;> grind

theorem pop_sound (he : Entry p im e) (h : Holds im e ν a s) {u v b}
    (ok : popPair a u v = some b) :
    s.sp.toNat + 16 ≤ im.stackHi ∧
    let w := s.load s.sp.toNat 16
    Holds im e ν b { (s.put u (w.truncate 64)).put v ((w >>> 64).truncate 64) with sp := s.sp + 16 } := by
  simp [popPair,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨hl,hp,hu,hv⟩, t,ht,b,hb,rfl⟩ := ok
  have old := h.saved
  have dep := h.depth
  rw [hl,Nat.add_zero,hp,Saved] at old
  rw [hl,hp,List.length_cons] at dep
  obtain ⟨lo,_,al⟩ := h.stack
  have hi := he.stack.2.1
  have lim := e.sp.isLt
  have sp : (s.sp + 16).toNat = s.sp.toNat + 16 := by
    rw [BitVec.toNat_add]; simp; omega
  have halves (x y : X) :
      (y ++ x).truncate 64 = x ∧ ((y ++ x) >>> 64).truncate 64 = y := by
    constructor <;> apply BitVec.eq_of_getLsbD_eq_iff.mpr <;> intro i hi <;>
      simp only [BitVec.truncate,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,hi,decide_true,Bool.true_and] <;>
      rw [BitVec.getLsbD_append] <;> simp [hi]
  simp only [State.load,old.1,(halves _ _).1,(halves _ _).2]
  have mid := h.putX (v := .ref u.entryId) (x := e.read u) (env_entry e ν u hu).symm ht
  have fin := mid.putX (v := .ref v.entryId) (x := e.read v) (env_entry e ν v hv).symm hb
  refine ⟨by omega, ?_,fin.cmp,fin.edges,?_,?_,?_,fin.ro,fin.platform,by simp,fin.caller,fin.vec,by simp⟩
  · intro r hr
    simpa [State.read,hr] using fin.reg r hr
  · simp only [stackOK,sp]; omega
  · simp only [sp,(put_frame hb).1,(put_frame ht).1]; omega
  · simp only [sp,(put_frame hb).1,(put_frame ht).1,hl,Nat.add_zero]
    have hs := fin.saved
    rw [(put_frame hb).2.2,(put_frame ht).2.2,(put_frame hb).1,(put_frame ht).1,
        hl,Nat.add_zero,(put_frame hb).2.1,(put_frame ht).2.1,hp,Saved] at hs
    exact hs.2

def adjust (p : Arm64Policy) (a : Abs) (sub : Bool) (n : Nat) : Option Abs := do
  guard (n % 16 = 0 ∧ (if sub then a.locals + n + a.pairs.length*16 ≤ p.stackBytes else n ≤ a.locals))
  return {a with init := 0, mem := [], locals := if sub then a.locals+n else a.locals-n}

theorem adjust_sound (he : Entry p im e) (h : Holds im e ν a s)
    {sub b} {v : X} (ok : adjust p a sub v.toNat = some b) :
    Holds im e ν b {s with sp := if sub then s.sp - v else s.sp + v} := by
  simp [adjust,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨al,lim⟩,rfl⟩ := ok
  obtain ⟨lo,hi,al'⟩ := h.stack
  have dep := h.depth
  have := he.space
  have := e.sp.isLt
  have := he.stack.2.1
  have eq : (if sub then s.sp-v else s.sp+v).toNat +
      (if sub then a.locals+v.toNat else a.locals-v.toNat) = s.sp.toNat+a.locals ∧
      stackOK im {s with sp := if sub then s.sp-v else s.sp+v} := by
    cases sub <;> simp [stackOK,BitVec.toNat_sub,BitVec.toNat_add] at lim ⊢ <;> omega
  refine {h with reg := ?_, stack := eq.2, depth := eq.1 ▸ ?_, saved := ?_, init := by simp, mem := by simp}
  · intro r hr
    simpa [State.read,hr] using h.reg r hr
  · exact h.depth
  · simpa only [eq.1] using h.saved

-- A region write cannot touch an immutable physical alias, even when
-- the region list also contains several overlapping immutable entries.
theorem separated {rs : List Region} {r t : Region}
    (hw : r.writable = true) (ht : t.writable = false)
    (hp : rs.Pairwise Region.separated) (hr : r ∈ rs) (hm : t ∈ rs)
    (nr : 0 < r.span) (nt : 0 < t.span) :
    r.base.toNat + r.span ≤ t.base.toNat ∨ t.base.toNat + t.span ≤ r.base.toNat := by
  induction rs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hr with rfl | hrr <;> rcases List.mem_cons.mp hm with rfl | hmm
    · simp_all
    · exact (head _ hmm (.inl hw)).2 nr nt
    · exact ((head _ hrr (.inr hw)).2 nt nr).symm
    · exact ih tail hrr hmm

/-- What a checked access touches: a fixed SP offset, a range of the current
    frame, or a live region that the stack never overlaps. -/
inductive Place where
  | slot (o : Nat)
  | range (lo hi : Nat)
  | region

def Place.spans (im : Image) (s : State) (pos n : Nat) : Place → Prop
  | .slot o => pos = s.sp.toNat + o ∧ pos + n ≤ im.stackHi
  | .range lo hi => s.sp.toNat + lo ≤ pos ∧ pos + n ≤ s.sp.toNat + hi
  | .region => pos + n ≤ s.sp.toNat ∨ im.stackHi ≤ pos

def Span (im : Image) (a : Abs) (s : State) (pos n : Nat) (wr : Bool) (pl : Place) : Prop :=
  im.access s pos n wr = true ∧ pos+n < 2^64 ∧
  (wr = true → pos+n ≤ s.sp.toNat+a.locals ∨ im.stackHi ≤ pos) ∧ pl.spans im s pos n

def hasInit (a : Abs) (o n : Nat) : Bool := (a.init >>> o) &&& (2^n-1) == 2^n-1

theorem hasInit_sound (h : Holds im e ν a s) {o n : Nat} (ok : hasInit a o n = true) :
    ∀ i < n, s.initialized (s.sp.toNat+o+i) = true := by
  intro i hi
  rw [Nat.add_assoc]
  apply h.init
  have eq := congrArg (Nat.testBit · i) (beq_iff_eq.mp ok)
  simpa [Nat.testBit_and,Nat.testBit_two_pow_sub_one,hi,Nat.testBit_shiftRight] using eq

/-- Forget overlapping slots, then record the new word. -/
def Abs.wrote (a : Abs) (pl : Place) (n : Nat) (v : Value) : Abs :=
  match pl with
  | .slot o => {a with
      init := a.init ||| ((2^n-1) <<< o)
      mem := (if n = 8 ∧ v ≠ .top then [(o,v)] else []) ++ a.mem.filter fun m => m.1+8 ≤ o || o+n ≤ m.1}
  | .range lo hi => {a with mem := a.mem.filter fun m => m.1+8 ≤ lo || hi ≤ m.1}
  | .region => a

theorem Holds.store {pos n v pl} (h : Holds im e ν a s) (wf : MemWF im)
    (he : Entry p im e) (hs : Span im a s pos n true pl) : Holds im e ν {a with mem := []} (s.store pos n v) := by
  obtain ⟨acc,_,sep,_⟩ := hs
  have := h.depth
  have top := he.stack.2.1
  have bound := sep rfl
  refine {h with saved := ?_, ro := ?_, init := ?_, caller := ?_, mem := by simp}
  · rcases bound with l | l
    · exact h.saved.same (fun i hi => by simp [State.store]; omega)
    · have same (pairs : List (R × R)) (start : Nat) (room : start + pairs.length * 16 ≤ pos)
          (old : Saved e s.bytes start pairs) : Saved e (s.store pos n v).bytes start pairs := by
        induction pairs generalizing start with
        | nil => trivial
        | cons head tail ih =>
          simp only [Saved,List.length_cons] at old room ⊢
          refine ⟨?_,ih _ (by omega) old.2⟩
          rw [← old.1]
          unfold loadBytes
          have hb (i : Nat) (hi : i < 16) : (s.store pos n v).bytes (start+i) = s.bytes (start+i) := by
            simp [State.store,show ¬pos ≤ start+i by omega]
          rw [show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by decide]
          simp only [List.foldl_cons,List.foldl_nil]
          simp (disch := decide) only [hb]
      exact same a.pairs (s.sp.toNat+a.locals) (by omega) h.saved
  · rcases access_sound h.stack acc with ⟨lo,lb,ub⟩ | ⟨r,hr,_,_,lb,ub,hw⟩
    · exact ro_stack (s := s) wf h.ro (Nat.le_trans lo lb) ub v
    · intro t ht wt i il iu fixed
      have miss : ¬ (pos ≤ i ∧ i < pos+n) := by
        intro hit
        have hsp_t := t.len_le_span
        have := separated (hw rfl).1 wt wf.2.2.1 hr ht (by omega) (by omega)
        omega
      simp [State.store,miss,h.ro t ht wt i il iu fixed]

  · intro i hi
    simp [State.store,h.init i hi]
  · intro i il iu
    have old := h.caller i il iu
    simp [State.store,show ¬(pos ≤ i ∧ i < pos+n) by omega,old.1]
    exact old.2

theorem Holds.wrote {pos n x v pl} (h : Holds im e ν a s) (wf : MemWF im)
    (he : Entry p im e) (hs : Span im a s pos n true pl)
    (hv : n = 8 → Value.den im (env e ν) (x.truncate 64) v) :
    Holds im e ν (a.wrote pl n v) (s.store pos n x) := by
  have u := h.store (v := x) wf he hs
  obtain ⟨_,_,sep,sp⟩ := hs
  have dep := h.depth
  have top := he.stack.2.1
  have keep {m : Nat × Value} (hm : m ∈ a.mem) (miss : ∀ i < 8, ¬(pos ≤ s.sp.toNat+m.1+i ∧ s.sp.toNat+m.1+i < pos+n)) :
      m.1 + 8 ≤ a.locals ∧ Value.den im (env e ν) (word (s.store pos n x).bytes (s.sp.toNat+m.1)) m.2 := by
    obtain ⟨fit,old⟩ := h.mem m hm
    refine ⟨fit,?_⟩
    rw [word_same (f := s.bytes)]
    · exact old
    · intro i hi; simp [State.store,miss i hi]
  cases pl with
  | slot o =>
    obtain ⟨rfl,hi⟩ := sp
    refine {u with init := ?_, mem := ?_}
    · intro i hi
      simp only [Abs.wrote,Nat.testBit_or,Bool.or_eq_true] at hi
      rcases hi with old | new
      · exact u.init i old
      · simp [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one] at new
        simp [State.store]; omega
    · intro m hm
      simp only [Abs.wrote,List.mem_append,List.mem_filter,Bool.or_eq_true,decide_eq_true_eq] at hm
      rcases hm with new | ⟨old,miss⟩
      · split at new
        · rename_i n8
          obtain ⟨rfl,_⟩ := n8
          simp at new
          subst m
          have := sep rfl
          refine ⟨?_,?_⟩
          · change o + 8 ≤ a.locals
            omega
          · change Value.den im (env e ν) (word (s.store (s.sp.toNat+o) 8 x).bytes (s.sp.toNat+o)) v
            rw [word_store]; exact hv rfl
        · contradiction
      · exact keep old (by omega)
  | range lo hi =>
    refine {u with mem := ?_}
    intro m hm
    simp only [Abs.wrote,List.mem_filter,Bool.or_eq_true,decide_eq_true_eq] at hm
    unfold Place.spans at sp
    exact keep hm.1 (by omega)
  | region =>
    refine {u with mem := ?_}
    intro m hm
    have := (h.mem m hm).1
    unfold Place.spans at sp
    exact keep hm (by omega)

end MallowCert.Arm64
