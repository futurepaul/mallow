import MallowCert.Ptx.Check
import MallowCert.Ptx.Linear
import MallowCert.Ptx.Extents

/-! Access summaries, static and launch-specific race checks, and certificate acceptance. -/

namespace MallowCert.Ptx
open Core (AccessKind AccessSpace)
open Core.RaceFree (coalesce coalesce_covers)

/- Conflict disjointness within one dispatch.

   Every logged site describes the address of an access for all lanes at once.
   Two engines show that distinct lanes never conflict on a byte. `linear`
   reads the element index as a number in mixed radix whose digits include the
   lane and the group, in time independent of the grid. `listed` evaluates the
   remaining, bit-permuted indices for every invocation of a concrete launch. -/

/-- Numbers known before any launch, and numbers known at one launch. -/
def atLaunch (a : Launch) : Known := fun t =>
  if t.const then some (t.val ⟨a,0,0,fun _ _ => 0,fun _ => 0⟩) else none

def atCompile : Known := fun t =>
  if t.literal then some (t.literalValue) else none

theorem atLaunch_sound (a : Launch) : (atLaunch a).sound a := by
  intro t n h u hu
  unfold atLaunch at h
  split at h <;> try contradiction
  rename_i c
  cases Option.some.inj h
  exact const_val c hu

theorem atCompile_sound (a : Launch) : atCompile.sound a := by
  intro t n h u _
  unfold atCompile at h
  split at h <;> try contradiction
  rename_i c
  cases Option.some.inj h
  exact literal_val c _ _

/-- The elements of stride `n` that a store covers, by its first element. -/
def Site.cells (k : Shape) (n : Nat) (s : Site) : Option Cells := do
  let (i,c) ← elementAt n s.offset
  guard (word i && 0 < n && n ≤ 2^31 && c < 2^32)
  return ⟨k.form s.path i,(c + s.width + n - 1) / n⟩

/-- The terms that all invocations of a launch agree on, or all the others. -/
def Lin.part (l : Lin) (fixed : Bool) : List (Nat × Term) := l.xs.filter (·.2.const == fixed)

theorem dot_part (u : Input) (l : Lin) : dot u l.xs = dot u (l.part true) + dot u (l.part false) := by
  unfold Lin.part
  induction l.xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [dot] at ih ⊢
    cases h : x.2.const <;> simp [h] at ih ⊢ <;> omega

theorem dot_fixed {u v : Input} (same : u.launch = v.launch) (l : Lin) :
    dot u (l.part true) = dot v (l.part true) := by
  unfold dot
  congr 1
  refine List.map_congr_left fun x hx => ?_
  have c : x.2.const = true := by simpa using (List.mem_filter.mp hx).2
  rw [const_val c same]

def Cells.vary (a : Cells) : Cells := {a with form := ⟨a.form.c,a.form.part false⟩}

abbrev Region := Core.RaceFree.Region (Path × List (Nat × Term))

def region (s : Site) (a : Cells) : Region := ⟨(s.path,a.form.xs),s.kind,a.form.c,a.span⟩

def Region.cells (r : Region) : Cells := ⟨⟨r.lo,r.key.2⟩,r.span⟩

def Shape.pair (k : Shape) (localOnly : Bool) (s t : Region) : Bool :=
  let a := s.cells
  let b := t.cells
  k.disjoint localOnly s.key.1 t.key.1 a b || k.disjoint localOnly t.key.1 s.key.1 b a ||
    (a.form.part true == b.form.part true && k.disjoint localOnly s.key.1 t.key.1 a.vary b.vary)

theorem cells_sound {k : Shape} {v} {s : Site} {n} {a : Cells} (sv : k.sound v) (h : Holds v s.path)
    (ok : s.cells k n = some a) :
    ∃ i, i % 2^32 = a.form.val v % 2^32 ∧ 0 < n ∧
      ∀ x, s.offset.val v ≤ x → x < s.offset.val v + s.width → ∃ j, x / n = i + j ∧ j < a.span := by
  simp only [Site.cells,guard,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨i,c⟩,he,_,hg,ok⟩ := ok
  split at hg <;> try contradiction
  rename_i hg'
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hg'
  obtain ⟨⟨⟨hw,pos⟩,hn⟩,hc⟩ := hg'
  cases Option.some.inj ok
  have small := word_sound v hw
  have room := Nat.mul_le_mul (Nat.le_of_lt small) hn
  have eq := element_at_sound v he (by omega)
  refine ⟨i.val v,(form_sound sv h i).symm,pos,fun x lo hi => ?_⟩
  rw [eq] at lo hi
  refine ⟨(x - i.val v * n) / n,?_,?_⟩
  · have : x = n * i.val v + (x - i.val v * n) := by rw [Nat.mul_comm n]; omega
    rw [this,Nat.mul_add_div pos,← this]
  · refine Nat.div_lt_of_lt_mul (?_ : _ < n * ((c + s.width + n - 1) / n))
    have := Nat.div_add_mod (c + s.width + n - 1) n
    have := Nat.mod_lt (c + s.width + n - 1) pos
    omega

/-- Move a covered cell into the enclosing run, preserving its residue even
    when adding the constant offset wraps the 32-bit index. -/
theorem Region.contains_cell {s : Site} {k : Shape} {n a x} {r : Region} {u : Input}
    (su : k.sound u) (hs : Holds u s.path) (ha : s.cells k n = some a)
    (cover : r.covers (region s a)) (lo : s.offset.val u ≤ x) (hi : x < s.offset.val u + s.width) :
    Holds u r.key.1 ∧ ∃ i < r.cells.span, (r.cells.form.val u + i) % 2^32 = x / n % 2^32 := by
  obtain ⟨j,eq,_,cell⟩ := cells_sound su hs ha
  obtain ⟨l,el,lt⟩ := cell x lo hi
  obtain ⟨key,_,lower,upper⟩ := cover
  have path : s.path = r.key.1 := congrArg Prod.fst key
  have xs : a.form.xs = r.key.2 := congrArg Prod.snd key
  dsimp only [region] at lower upper
  simp only [Region.cells]
  refine ⟨path ▸ hs,a.form.c - r.lo + l,by omega,?_⟩
  simp only [Lin.val,xs] at eq ⊢
  omega

theorem pair_sound {k : Shape} {n u v} {s t : Site} {a b : Cells} {r w : Region}
    (su : k.sound u) (sv : k.sound v) (launch : u.launch = v.launch) (hs : Holds u s.path)
    (ht : Holds v t.path) (ha : s.cells k n = some a) (hb : t.cells k n = some b)
    (ra : r.covers (region s a)) (wb : w.covers (region t b))
    (localOnly : Bool) (cta : localOnly → u.cta = v.cta) (ok : k.pair localOnly r w) (ne : (u.cta,u.tid) ≠ (v.cta,v.tid))
    (sw : 0 < s.width) (tw : 0 < t.width) :
    s.offset.val u + s.width ≤ t.offset.val v ∨ t.offset.val v + t.width ≤ s.offset.val u := by
  by_cases meet : s.offset.val u + s.width ≤ t.offset.val v ∨ t.offset.val v + t.width ≤ s.offset.val u
  · exact meet
  exfalso
  let x := max (s.offset.val u) (t.offset.val v)
  obtain ⟨hs,p,lp,ep⟩ := Region.contains_cell (x := x) su hs ha ra (by omega) (by omega)
  obtain ⟨ht,q,lq,eq⟩ := Region.contains_cell (x := x) sv ht hb wb (by omega) (by omega)
  have same := ep.trans eq.symm
  apply ne
  simp only [Shape.pair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with (h | h) | ⟨fixed,h⟩
  · obtain ⟨e,f⟩ := disjoint_sound su sv hs ht cta h lp lq same
    rw [e,f]
  · obtain ⟨e,f⟩ := disjoint_sound sv su ht hs (fun h => (cta h).symm) h lq lp same.symm
    rw [e,f]
  · have ea := dot_part u r.cells.form
    have eb := dot_part v w.cells.form
    rw [← fixed,← dot_fixed launch] at eb
    obtain ⟨e,f⟩ := disjoint_sound su sv hs ht cta h (i := p) (j := q) lp lq (by
      simp only [Lin.val,Cells.vary] at same ⊢
      omega)
    rw [e,f]

/-- An address built from memory contents, or from a loop counter that only
    memory contents bound. No launch condition can describe such a store. -/
def Term.loaded (t : Term) : Bool :=
  (unknowns t).any fun x => x matches .load .. | .low (.load ..)

def Site.scattered (s : Site) : Bool :=
  (unknowns s.offset).any fun x => x.loaded ||
    ((boundOf s.path x).isNone && s.path.any fun
      | .bin .lt y b => y == x && b.loaded
      | _ => false)

/-- Exchange two ghost snapshots, to compare sites found on different paths. -/
def swapId (i j n : Nat) : Nat := if n = i then j else if n = j then i else n

def Term.swap (i j : Nat) : Term → Term
  | .sym n r => .sym (swapId i j n) r
  | .idx n r => .idx (swapId i j n) r
  | .load n r => .load (swapId i j n) r
  | .low x => .low (x.swap i j)
  | .bin op x y => .bin op (x.swap i j) (y.swap i j)
  | .tri op x y z => .tri op (x.swap i j) (y.swap i j) (z.swap i j)
  | t => t

def Site.swap (i j : Nat) (s : Site) : Site :=
  {s with offset := s.offset.swap i j,path := s.path.map (·.swap i j)}

theorem swapId_twice (i j n) : swapId i j (swapId i j n) = n := by
  unfold swapId
  repeat' split
  all_goals omega

theorem swap_val (i j : Nat) (t : Term) (u : Input) :
    (t.swap i j).val {u with ghosts := fun n => u.ghosts (swapId i j n)} = t.val u := by
  unfold Term.val
  induction t <;> simp_all [Term.swap,Term.eval,swapId_twice]

theorem swap_hits {s : Site} {u sp kind x w} (i j) (h : s.hits u sp kind x w) : (s.swap i j).hits u sp kind x w := by
  obtain ⟨space,mode,hw,g,ρ,hp,eq⟩ := h
  have e := swap_val i j s.offset {u with ghosts := g, rounds := ρ}
  refine ⟨space,mode,hw,fun n => g (swapId i j n),ρ,?_,?_⟩
  · intro t ht
    obtain ⟨t',mem,rfl⟩ := List.mem_map.mp ht
    rw [swap_val i j t' {u with ghosts := g, rounds := ρ}]
    exact hp t' mem
  · exact eq.trans e.symm

def ghostId : Term → Nat
  | .low x => ghostId x
  | .sym n _ | .idx n _ | .load n _ => n
  | _ => 0

/-- Number the snapshots of an offset in order of appearance. -/
def Site.canonical (s : Site) : Site :=
  let count := ((unknowns s.offset).map ghostId).eraseDups.length
  (List.range count).foldl (fun s k =>
    match (((unknowns s.offset).map ghostId).eraseDups)[k]? with
    | some id => s.swap id k
    | none => s) s

theorem canonical_hits {s : Site} {u sp kind x w} (h : s.hits u sp kind x w) : s.canonical.hits u sp kind x w := by
  unfold Site.canonical
  dsimp only
  generalize List.range _ = ks
  induction ks generalizing s with
  | nil => exact h
  | cons k ks ih =>
    rw [List.foldl_cons]
    apply ih
    split
    · exact swap_hits _ _ h
    · exact h

/-- Keep the disjunction of paths to a store. In particular, two ways to
    short-circuit a conjunction can have the same offset but different guards.
    The traversal already bounds the number of paths by its branch budget. -/
def summarize (sites : List Site) : List Site := sites.map Site.canonical

theorem summarize_hits {sites : List Site} {s u sp kind x w} (mem : s ∈ sites) (h : s.hits u sp kind x w) :
    ∃ t ∈ summarize sites, t.hits u sp kind x w := by
  exact ⟨_,List.mem_map_of_mem (f := Site.canonical) mem,canonical_hits h⟩

/-- The non-atomic tracked accesses of the kernel, one entry per path. -/
def stores (m : PtxModule) (p : PtxPolicy) : List Site := ((explore m p).map Report.sites).getD []

/-- No exception list: loading an index can never remove a buffer from
    either the all-launch proof or the exact-launch proof. -/
def tracked (m : PtxModule) (p : PtxPolicy) := summarize (stores m p)

open Core.RaceFree (Bits coords Layout)

def Shape.gid (k : Shape) : Term :=
  .bin .add32 (.bin .mul32 (.low .cta) (.num k.lanes)) (.low .tid)

theorem Shape.gid_val {k : Shape} {u : Input} (su : k.sound u) :
    k.gid.val u = (u.cta*k.lanes + u.tid) % 2^32 := by
  have := su.cta
  have := su.grid
  have := su.tid
  have := su.lanes
  simp only [gid,Term.val,Term.eval,Bin.eval]
  rw [Nat.mod_eq_of_lt (show u.cta < 2^32 by omega),Nat.mod_eq_of_lt (show u.tid < 2^32 by omega),
    Nat.mod_add_mod]

theorem Shape.gid_bound {k : Shape} {u path} (su : k.sound u) (h : Holds u path) :
    (u.cta*k.lanes + u.tid) % 2^32 < k.bound path k.gid := by
  have lt := bound_sound (x := k.gid) su h
  rwa [gid_val su,Nat.mod_mod] at lt

def Shape.bits (k : Shape) (path : Path) : Term → Bits
  | .tid => Bits.source .lane k.lanes
  | .cta => Bits.source .group (k.bound path .cta)
  | .num n => Bits.mask Bits.unknown n
  | .low x => k.bits path x
  | .bin .band x (.num n) => Bits.mask (k.bits path x) n
  | .bin .shl x (.num n) => Bits.left (k.bits path x) (min 32 n)
  | .bin .shr x (.num n) => Bits.right (k.bits path x) (min 32 n)
  | .bin .mul32 x (.num n) => Bits.scale (k.bits path x) n
  | .bin .bor x y => Bits.union (k.bits path x) (k.bits path y)
  | .bin .add32 x y =>
    if Term.bin .add32 x y = k.gid then Bits.source .gid (k.bound path k.gid)
    else Bits.plus (k.bits path x) (k.bits path y)
  | x => Bits.bounded (k.bound path x)

theorem Shape.group_bound {k : Shape} {u path} (su : k.sound u) (h : Holds u path) :
    u.cta < k.bound path .cta := by
  have lt := bound_sound (x := .cta) su h
  have := su.cta
  have := su.grid
  change u.cta % 2^32 < _ at lt
  rwa [Nat.mod_eq_of_lt (by omega)] at lt

theorem Shape.bits_sound {k : Shape} {u path} (su : k.sound u) (h : Holds u path) (t : Term) :
    Bits.Valid (coords u.cta u.tid k.lanes) (t.val u) (k.bits path t) := by
  induction t using Shape.bits.induct k <;> rw [Shape.bits] <;> try assumption
  · exact Bits.source_valid (axis := .lane) su.tid
  · exact Bits.source_valid (axis := .group) (group_bound su h)
  · rename_i n
    simpa only [Nat.and_self,Term.val,Term.eval] using
      (Bits.opaque_valid (v := coords u.cta u.tid k.lanes) (x := n)).mask n
  · rename_i x ih; exact ih.low
  · rename_i x n ih; exact (ih.mask n).low
  · rename_i x n ih; exact (ih.left (min 32 n)).low
  · rename_i x n ih; exact ih.right (min 32 n)
  · rename_i x n ih; exact (ih.scale n).low
  · rename_i x y ih jh; exact (ih.union jh).low
  · rename_i x y eq
    rw [ite_eq_left eq,eq,gid_val su]
    exact Bits.source_valid (axis := .gid) (gid_bound su h)
  · rename_i x y ne ih jh; rw [ite_eq_right ne]; exact ih.plus jh
  · exact Bits.bounded_valid (bound_sound su h)

/-- Exactly one element per site. Vector and multi-element coverage
    remains the responsibility of the interval engine. -/
def Shape.partition (k : Shape) (s : Site) : Option Layout := do
  let (i,c) ← elementAt 4 s.offset
  guard (word i && c + s.width ≤ 4)
  return Bits.layout (k.bits s.path i) (k.bound s.path .cta) k.lanes (k.bound s.path k.gid)

def partitioned (k : Shape) (g : List Site) (localOnly : Bool) : Bool :=
  (g.head?.bind k.partition).any fun l =>
    l.check (decide (k.grid*k.lanes ≤ 2^32)) localOnly && g.all (fun s => k.partition s == some l)

theorem Shape.partition_sound {k : Shape} {u l} {s : Site} (su : k.sound u) (h : Holds u s.path)
    (ok : k.partition s = some l) :
    ∃ i c, l.Owns u.cta u.tid k.lanes i ∧ s.offset.val u = i*4+c ∧ c+s.width ≤ 4 := by
  simp only [partition,guard,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨i,c⟩,he,_,hg,ok⟩ := ok
  split at hg <;> try contradiction
  rename_i tests
  simp only [Bool.and_eq_true,decide_eq_true_eq] at tests
  cases Option.some.inj ok
  have := word_sound u tests.1
  exact ⟨_,c,Bits.owns (bits_sound su h i) (group_bound su h) su.tid (gid_bound su h),
    element_at_sound u he (by omega),tests.2⟩

theorem partitioned_sound {k g u v localOnly} {s t : Site} (ok : partitioned k g localOnly)
    (cta : localOnly → u.cta = v.cta)
    (ms : s ∈ g) (mt : t ∈ g) (su : k.sound u) (sv : k.sound v)
    (hs : Holds u s.path) (ht : Holds v t.path) (ne : (u.cta,u.tid) ≠ (v.cta,v.tid)) :
    s.offset.val u + s.width ≤ t.offset.val v ∨ t.offset.val v + t.width ≤ s.offset.val u := by
  simp only [partitioned,Option.any_eq_true,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  obtain ⟨l,_,check,all⟩ := ok
  obtain ⟨i,c,hi,ei,ci⟩ := Shape.partition_sound su hs (all s ms)
  obtain ⟨j,d,hj,ej,dj⟩ := Shape.partition_sound sv ht (all t mt)
  have fits {w : Input} (h : k.sound w) (bound : k.grid*k.lanes ≤ 2^32) :
      w.cta*k.lanes+w.tid < 2^32 := by
    have := Nat.mul_le_mul_right k.lanes h.cta
    rw [Nat.succ_mul] at this
    have := h.tid
    omega
  have diff : i ≠ j := by
    rintro rfl
    exact ne (l.unique hi hj check cta su.tid sv.tid fun h =>
      ⟨fits su (of_decide_eq_true h),fits sv (of_decide_eq_true h)⟩)
  omega

def regions (k : Shape) (n : Nat) (g : List Site) : Option (List Region) :=
  g.mapM fun s => (s.cells k n).map (region s)

def pairs (k : Shape) (localOnly : Bool) (rs : List Region) :=
  Core.RaceFree.pairs (·.kind) (k.pair localOnly) rs

/-- Shared words have stride four. The choice of unit only affects
    completeness, as cells_sound proves coverage independently of the ABI. -/
def linear (k : Shape) (p : PtxPolicy) (g : List Site) (localOnly : Bool := false) : Bool :=
  let n := if localOnly then 4 else
    (g.head?.bind fun s => (p.buffers.find? (·.name == s.name)).map BufferSpec.stride).getD 4
  ((regions k n g).any fun rs => pairs k localOnly (coalesce rs) || pairs k localOnly rs) ||
    partitioned k g localOnly

theorem linear_sound {k : Shape} {p g u v localOnly} {s t : Site} (ok : linear k p g localOnly)
    (ms : s ∈ g) (mt : t ∈ g) (su : k.sound u) (sv : k.sound v) (launch : u.launch = v.launch)
    (hs : Holds u s.path) (ht : Holds v t.path) (ne : (u.cta,u.tid) ≠ (v.cta,v.tid))
    (cta : localOnly → u.cta = v.cta) (conflict : s.kind.conflicts t.kind)
    (sw : 0 < s.width) (tw : 0 < t.width) :
    s.offset.val u + s.width ≤ t.offset.val v ∨ t.offset.val v + t.width ≤ s.offset.val u := by
  rcases Bool.or_eq_true_iff.mp ok with ok | ok
  case inr => exact partitioned_sound ok cta ms mt su sv hs ht ne
  simp only [Option.any_eq_true,regions,Bool.or_eq_true] at ok
  obtain ⟨rs,hr,checked⟩ := ok
  obtain ⟨_,ma,hma⟩ := mapM_get hr ms
  obtain ⟨_,mb,hmb⟩ := mapM_get hr mt
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hma
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hmb
  rcases checked with merged | exact_
  · obtain ⟨r,mr,ra⟩ := coalesce_covers ma
    obtain ⟨w,mw,wb⟩ := coalesce_covers mb
    have conflict' : r.kind.conflicts w.kind := by rw [← ra.2.1,← wb.2.1]; exact conflict
    exact pair_sound su sv launch hs ht ha hb ra wb localOnly cta
      (Core.RaceFree.pairs_sound merged mr mw conflict') ne sw tw
  · exact pair_sound su sv launch hs ht ha hb (Core.RaceFree.Region.covers_refl _) (Core.RaceFree.Region.covers_refl _) localOnly cta
      (Core.RaceFree.pairs_sound exact_ ma mb conflict) ne sw tw

/-- After ruling out impossible launch guards, try listing the union of
    paths to each store once. Dropping path facts can only add extents.
    Retain the original paths for a precise retry if the larger set overlaps. -/
def addStore (s : Site) : List Site → List Site
  | [] => [s]
  | t :: ts =>
    if s.pc == t.pc && s.kind == t.kind && s.width == t.width && s.offset == t.offset then
      {t with path := t.path.filter s.path.contains} :: ts
    else s :: t :: ts

def compact (sites : List Site) : List Site :=
  (sites.mergeSort fun s t => s.pc ≤ t.pc).foldr addStore []

theorem compact_mem {x : Site} {g : List Site} (mem : x ∈ g) :
    ∃ s ∈ compact g, s.offset = x.offset ∧ s.width = x.width ∧ s.kind = x.kind ∧ s.path ⊆ x.path := by
  rw [← List.mem_mergeSort (le := fun s t : Site => decide (s.pc ≤ t.pc))] at mem
  unfold compact
  generalize List.mergeSort _ _ = xs at mem ⊢
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    rw [List.foldr_cons]
    generalize List.foldr _ _ as = rest at ih ⊢
    cases rest with
    | nil =>
      rcases List.mem_cons.mp mem with rfl | h
      · exact ⟨_,List.mem_cons_self,rfl,rfl,rfl,List.Subset.refl _⟩
      · obtain ⟨_,m,_⟩ := ih h; contradiction
    | cons b bs =>
      rw [addStore]
      split
      · rename_i same
        obtain ⟨⟨⟨_,kind⟩,width⟩,offset⟩ := by simpa only [Bool.and_eq_true,beq_iff_eq] using same
        rcases List.mem_cons.mp mem with rfl | h
        · exact ⟨_,List.mem_cons_self,offset.symm,width.symm,kind.symm,fun _ m =>
            List.contains_iff_mem.mp (List.mem_filter.mp m).2⟩
        · obtain ⟨s,m,e,w,k,sub⟩ := ih h
          rcases List.mem_cons.mp m with rfl | m
          · exact ⟨_,List.mem_cons_self,e,w,k,fun _ h => sub (List.mem_filter.mp h).1⟩
          · exact ⟨_,List.mem_cons_of_mem _ m,e,w,k,sub⟩
      · rcases List.mem_cons.mp mem with rfl | h
        · exact ⟨_,List.mem_cons_self,rfl,rfl,rfl,List.Subset.refl _⟩
        · obtain ⟨s,m,h⟩ := ih h
          exact ⟨s,List.mem_cons_of_mem _ m,h⟩

def enumerate (m : PtxModule) (a : Launch) (sp : AccessSpace) (g : List Site) : Bool :=
  (extents a m.threads g).any (checkedExtents sp)

def listed (m : PtxModule) (a : Launch) (sp : AccessSpace) (g : List Site) : Bool :=
  let merged := compact g
  (merged.length < g.length && enumerate m a sp merged) || enumerate m a sp g

theorem listed_sound {m a g sp} (ok : listed m a sp g) {s t : Site} (ms : s ∈ g) (mt : t ∈ g)
    {u v : Input} (lu : u.launch = a) (lv : v.launch = a) (cu : u.cta < a.blocks) (cv : v.cta < a.blocks)
    (tu : u.tid < m.threads) (tv : v.tid < m.threads) (ne : sp.distinct (u.cta,u.tid) (v.cta,v.tid))
    (conflict : s.kind.conflicts t.kind)
    (pu : Holds u s.path) (pv : Holds v t.path) :
    s.offset.val u + s.width ≤ t.offset.val v ∨ t.offset.val v + t.width ≤ s.offset.val u := by
  simp only [listed,enumerate,Bool.or_eq_true,Bool.and_eq_true,Option.any_eq_true] at ok
  rcases ok with ⟨_,es,he,ok⟩ | ⟨es,he,ok⟩
  · obtain ⟨s',ms',os,ws,ks,ps⟩ := compact_mem ms
    obtain ⟨t',mt',ot,wt,kt,pt⟩ := compact_mem mt
    rw [← os,← ws,← ot,← wt]
    exact checkedExtents_sound ok (extents_sound he ms' lu cu tu fun f h => pu f (ps h))
      (extents_sound he mt' lv cv tv fun f h => pv f (pt h)) ne (by simp only [ks,kt]; exact conflict)
  · exact checkedExtents_sound ok (extents_sound he ms lu cu tu pu) (extents_sound he mt lv cv tv pv) ne conflict

/-- Discard a path only if a launch-wide fact refutes it. -/
def Site.possible (a : Launch) (s : Site) : Bool :=
  s.path.all fun f => atLaunch a f != some 0

theorem possible_of_holds {s : Site} {a} {u : Input} (lu : u.launch = a) (h : Holds u s.path) :
    s.possible a := by
  simp only [Site.possible,List.all_eq_true,bne_iff_ne]
  exact fun f hf e => h f hf (atLaunch_sound a f 0 e u lu)

def raceOn (m : PtxModule) (p : PtxPolicy) (a : Launch) (sites : List Site) : Bool :=
  Core.RaceFree.groups Site.space Site.kind (fun sp g =>
    let live := g.filter (Site.possible a)
    linear ⟨atLaunch a,a.blocks,m.threads⟩ p live sp.localOnly || listed m a sp live) sites

/-- All conflicting accesses at the actual launch. -/
def raceOK (m : PtxModule) (p : PtxPolicy) (a : Launch) : Bool := raceOn m p a (tracked m p)

def staticOn (m : PtxModule) (p : PtxPolicy) (grid : Nat) (sites : List Site) : Bool :=
  grid ≤ 2^31 && Core.RaceFree.groups Site.space Site.kind (fun sp g =>
    linear ⟨atCompile,grid,m.threads⟩ p g sp.localOnly) sites

/-- The same for every launch of at most `grid` groups, whatever its scalars,
    buffer sizes and addresses. Only literals of the kernel are used. -/
def raceStatic (m : PtxModule) (p : PtxPolicy) (grid : Nat) : Bool := staticOn m p grid (tracked m p)

/- A certificate must not hold a kernel that races in every launch. Scalars
   can decide whether indices overlap, so a kernel that is not disjoint for
   all of them must witness every live goal in a race-free launch. The
   candidates below are ordinary launches. Choosing them is a heuristic, but
   each one is checked with the same predicates as any other launch. -/

private def namedScalar : Term → List String
  | .low x => namedScalar x
  | .scalar n => [n]
  | _ => []

private def scalarHints (pick : Term → List String) (t : Term) : List String :=
  pick t ++ match t with
    | .low x => scalarHints pick x
    | .bin _ x y => scalarHints pick x ++ scalarHints pick y
    | .tri _ x y z => scalarHints pick x ++ scalarHints pick y ++ scalarHints pick z
    | _ => []

def scalesOf := scalarHints fun
  | .bin .mul32 x y => namedScalar x ++ namedScalar y
  | _ => []

/-- In a range test like `i - start < length`, making every argument
    equal can force the difference to wrap on every trial. -/
private def offsetsOf := scalarHints fun
  | .bin .sub32 _ y | .bin .sub64 _ y => namedScalar y
  | _ => []

/-- Also try the other layout of a store selected by a scalar flag. -/
private def selectorsOf := scalarHints fun
  | .tri .sel _ _ (.bin .lt (.num 0) y) => namedScalar y
  | _ => []

def place (count : Nat) : Nat → List BufferSpec → List Buffer
  | _,[] => []
  | base,b :: bs =>
    let b' : Buffer := ⟨b.name,base,count,b.stride,b.writable⟩
    b' :: place count ((base + b'.bytes + 15) / 16 * 16) bs

def Term.scalarEq : Term → Option (String × Nat)
  | .bin .eq (.low (.scalar n)) (.num k) | .bin .eq (.num k) (.low (.scalar n))
  | .bin .eq (.scalar n) (.num k) | .bin .eq (.num k) (.scalar n) => some (n,k)
  | _ => none

def Term.alternatives : Term → List (String × Nat)
  | .bin .bor x y => x.alternatives ++ y.alternatives
  | t => t.scalarEq.toList

/-- Keep required equalities together. Also try each literal in a disjunction
    as a separate hint, without forming a Cartesian product of branches. The
    full predicate still decides feasibility and which sites must be checked. -/
def Site.pinSets (s : Site) : List (List (String × Nat)) :=
  let pins := s.path.filterMap Term.scalarEq
  let choices := s.path.flatMap fun
    | .bin .bor x y => x.alternatives ++ y.alternatives
    | _ => []
  let offsets := (s.path.flatMap offsetsOf).eraseDups.map (·,0)
  let flags := (selectorsOf s.offset).eraseDups.map (·,0)
  let sets := pins :: choices.map (fun pin => pin :: pins)
  if offsets.isEmpty && flags.isEmpty then sets else
    -- Explicit path equalities take precedence. Try all offsets together
    -- and at most one additional flag tuple, retaining the original trials.
    let hints := [offsets,offsets ++ flags,[]].eraseDups
    sets.flatMap fun ps => hints.map (ps ++ ·)

def candidate (p : PtxPolicy) (scales : List String) (pins : List (String × Nat))
    (blocks count small large : Nat) : Launch :=
  ⟨blocks,place ((p.buffers.map (·.maxCount)).foldl min count) 4096 p.buffers,fun _ => 0,
    fun n => (pins.lookup n).getD (if scales.contains n then large else small)⟩

/-- Some invocation of the launch can take the branches that lead to this
    store, as far as the launch, the group and the lane decide them. Below a
    bound of zero there is no value at all, as in a loop that never runs. -/
def Site.feasible (m : PtxModule) (a : Launch) (s : Site) : Bool :=
  let facts := s.path.filterMap fun
    | .bin .lt x b => if x.closed then guard b.closed *> some (.bin .lt x b) else if b.closed then some b else none
    | t => if t.closed then some t else none
  s.possible a && (invocations a m.threads).any fun u => facts.all fun f => f.val u != 0

/-- No launch reaches this store, such as one that needs a second grid row. -/
def Site.dead (s : Site) : Bool := s.path.any fun f => atCompile f == some 0

def readsGroup (m : PtxModule) : Bool :=
  m.code.any fun
    | .alu _ _ _ args => args.contains (.special .ctaid_x)
    | _ => false

/-- Several groups, unless the kernel ignores its group number and is meant for
    one. The short buffers hold two groups, which is enough for the length
    guards to silence the groups beyond the planes of a multi-plane kernel.
    An odd length leaves a tail behind the whole vectors. -/
def candidates (m : PtxModule) (p : PtxPolicy) (sites : List Site) : List Launch :=
  let scales := (sites.flatMap fun s => scalesOf s.offset).eraseDups
  -- Try the smaller multi-group sweep first. Coverage is unchanged.
  let shapes := (if readsGroup m then [2,3] else [1]).flatMap fun b =>
    [(b,2^28),(b,2*m.threads),(b,2*m.threads+3)]
  let values := if p.scalars.all (·.1 == .f32) then [(0,0)]
    else [(64,4096),(1024,4096),(4,1024),(2,1024),(1,1024),(16,16),(0,0)]
  -- Products of several large strides can wrap even on a three-block grid.
  -- Try the small, uniform tuple first in this case.
  let values := if scales.length > 1 then (16,16) :: values else values
  let args := (sites.flatMap Site.pinSets).eraseDups.flatMap fun pins =>
    values.map fun (small,large) =>
      p.scalars.map fun (_,n) => (n,(pins.lookup n).getD (if scales.contains n then large else small))
  let args := args.eraseDups
  let limit := (p.buffers.map (·.maxCount)).foldl min (2^28)
  (shapes.map fun (blocks,count) => (blocks,min count limit)).eraseDups.flatMap fun (blocks,count) =>
    args.map fun pins => candidate p [] pins blocks count 0 0

/-- Global instructions are witnessed individually. Shared storage is
    witnessed per array, epoch and access kind. A launch may switch off
    scalar-guarded scratch operations, but must exercise the epoch, and
    raceOn always checks *all* feasible operations in the launch. -/
def Site.goal (s : Site) : Nat ⊕ (AccessSpace × AccessKind) :=
  if s.space.localOnly then .inr (s.space,s.kind) else .inl s.pc

def reachedGoals (m : PtxModule) (a : Launch) (todo : List Site) :=
  (todo.map Site.goal).eraseDups.filter fun goal => todo.any fun s => s.goal == goal && s.feasible m a

/-- One successful launch witnesses every goal it reaches. Prefer the
    conflicting destination over an input when explaining a failure. -/
def uncovered (m : PtxModule) (p : PtxPolicy) (sites : List Site) :
    List Launch → List Site → Option Site
  | [],todo => (todo.find? (·.kind == .write)).or todo.head?
  | a :: rest,todo =>
    if todo.isEmpty then none else
    let reached := reachedGoals m a todo
    if !reached.isEmpty && launchOK p a && raceOn m p a sites then
      uncovered m p sites rest (todo.filter fun s => !reached.contains s.goal)
    else uncovered m p sites rest todo

/-- Require a static proof across the entire non-wrapping dispatch range
    for any destination whose address depends on memory. Include reads
    and all other writes to that allocation, even on different paths. -/
def scatterIssue (m : PtxModule) (p : PtxPolicy) (sites : List Site) : Option Site :=
  let grid := min (2^31) (2^32 / m.threads)
  sites.find? fun s => s.kind == .write && s.scattered &&
    !linear ⟨atCompile,grid,m.threads⟩ p (sites.filter (·.space == s.space)) s.space.localOnly

def raceIssue (m : PtxModule) (p : PtxPolicy) (sites : List Site) : Option Site :=
  match scatterIssue m p sites with
  | some s => some s
  | none =>
    if staticOn m p 3 sites then none
    else uncovered m p sites (candidates m p sites) (sites.filter fun s => !s.dead)

/- Horizontal strips described by an immutable command buffer. Recover
   the row from the high product and the lane from the column residue.
   Guard facts, including pitch and multiplication bounds, must be present
   on each path. No host promise about valid command contents is needed. -/
namespace Strip

/-- A nonnegative operand of a word-sized bitwise union is bounded by it. -/
def part (x : Term) : Term → Bool
  | .low y => part x y
  | .bin .bor a b => part x a || part x b
  | t => x == t

theorem part_sound {x t} (h : part x t) (u : Input) : x.val u % 2^32 ≤ t.val u % 2^32 := by
  induction t using part.induct with
  | case1 y ih => simpa only [Term.val,Term.eval,Nat.mod_mod] using ih h
  | case2 a b ih jh =>
    change _ ≤ ((a.val u ||| b.val u) % 2^32) % 2^32
    rw [Nat.mod_mod,Nat.or_mod_two_pow]
    exact (Bool.or_eq_true_iff.mp h).elim
      (fun ha => Nat.le_trans (ih ha) Nat.left_le_or)
      (fun hb => Nat.le_trans (jh hb) Nat.right_le_or)
  | case3 t h₁ h₂ =>
    rw [part] at h <;> try assumption
    rw [beq_iff_eq.mp h]; exact Nat.le_refl _

def small (path : Path) (key : String) := path.any fun
  | .bin .le t (.num 32767) => part (.scalar key) t
  | _ => false

theorem small_sound {path key u} (facts : Holds u path) (ok : small path key) :
    u.launch.scalar key % 2^32 ≤ 32767 := by
  obtain ⟨t,mem,h⟩ := List.any_eq_true.mp ok
  split at h <;> try contradiction
  rename_i y
  have test : y.val u ≤ 32767 := test_true (facts _ mem)
  exact Nat.le_trans (part_sound h u) (Nat.le_trans (Nat.mod_le ..) test)

def inside (path : Path) (pitch right : String) := path.any fun
  | .bin .eq (.low (.bin .shr x (.num 31))) (.num 0) =>
    part (.bin .sub32 (.low (.scalar pitch)) (.low (.scalar right))) x
  | _ => false

theorem inside_sound {path pitch right u} (facts : Holds u path) (ok : inside path pitch right)
    (size : small path right) : u.launch.scalar right % 2^32 ≤ u.launch.scalar pitch % 2^32 := by
  obtain ⟨t,mem,h⟩ := List.any_eq_true.mp ok
  split at h <;> try contradiction
  rename_i x
  have test : ((x.val u % 2^32) >>> (min 32 31)) % 2^32 = 0 := test_true (facts _ mem)
  have high := part_sound h u
  have lim := small_sound facts size
  rw [Nat.shiftRight_eq_div_pow,show 2^(min 32 31) = 2147483648 by decide] at test
  simp only [Term.val,Term.eval,Bin.eval,Nat.mod_mod] at high test
  omega

def limit (path : Path) (t : Term) := path.findSome? fun
  | .bin .lt x (.low (.scalar key)) => if x = t then some key else none
  | _ => none

theorem limit_sound {path t key u} (facts : Holds u path) (ok : limit path t = some key) :
    t.val u < u.launch.scalar key % 2^32 := by
  obtain ⟨x,mem,h⟩ := List.exists_of_findSome?_eq_some ok
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i e
  cases Option.some.inj h
  subst t
  exact test_true (facts _ mem)

structure Layout where
  y0 : String
  pitch : String
  x0 : String
  deriving DecidableEq, Repr

def Layout.row (l : Layout) : Term := .low (.bin .add32 (.scalar l.y0) (.low .cta))
def Layout.col (l : Layout) (k : Term) : Term :=
  .low (.bin .add32 (.bin .add32 (.low (.scalar l.x0)) (.bin .mul32 k (.num 256))) (.low .tid))
def Layout.offset (l : Layout) (k : Term) : Term :=
  .bin .wide (.low (.bin .add32 (.bin .mul32 l.row (.low (.scalar l.pitch))) (l.col k))) (.num 4)

def parse : Term → Option (Layout × Term)
  | .bin .wide (.low (.bin .add32
      (.bin .mul32 (.low (.bin .add32 (.scalar y) _)) (.low (.scalar w)))
      (.low (.bin .add32 (.bin .add32 (.low (.scalar x)) (.bin .mul32 k _)) _)))) _ =>
    some (⟨y,w,x⟩,k)
  | _ => none

def check (l : Layout) (s : Site) : Bool := ((do
  let (_,k) ← parse s.offset
  guard (s.width == 4 && !s.space.localOnly && s.offset == l.offset k)
  let bottom ← limit s.path l.row
  let right ← limit s.path (l.col k)
  guard (small s.path l.pitch && small s.path bottom && small s.path right &&
    inside s.path l.pitch right)
  return ()) : Option Unit).isSome

def Layout.width (l : Layout) (a : Launch) := a.scalar l.pitch % 2^32

def Layout.Owns (l : Layout) (u : Input) (off : Nat) :=
  ∃ y x, y = (u.launch.scalar l.y0 + u.cta) % 2^32 ∧
    x % 256 = (u.launch.scalar l.x0 + u.tid) % 256 ∧ x < l.width u.launch ∧
    off = (y * l.width u.launch + x) * 4

theorem check_sound {l s u} (ok : check l s) (facts : Holds u s.path)
    (group : u.cta < 2^32) :
    s.width = 4 ∧ s.space.localOnly = false ∧ l.Owns u (s.offset.val u) := by
  simp only [check,Option.isSome_iff_exists,guard,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,⟨_,k⟩,_,_,test,bottom,hb,right,hr,_,bounds,_⟩ := ok
  split at test <;> try contradiction
  split at bounds <;> try contradiction
  rename_i tests sizes
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at tests sizes
  obtain ⟨⟨width,global⟩,offset⟩ := tests
  obtain ⟨⟨⟨w,b⟩,r⟩,ins⟩ := sizes
  have row := Nat.lt_of_lt_of_le (limit_sound facts hb) (small_sound facts b)
  have col := Nat.lt_of_lt_of_le (limit_sound facts hr) (inside_sound facts ins r)
  dsimp only at col
  have pitch := small_sound facts w
  have fit : l.row.val u * l.width u.launch + (l.col k).val u < 2^32 := by
    have prod := Nat.mul_le_mul (Nat.le_of_lt row) pitch
    unfold Layout.width
    omega
  refine ⟨width,global,l.row.val u,(l.col k).val u,?_,?_,col,?_⟩
  · simp [Layout.row,Term.val,Term.eval,Bin.eval,Nat.mod_eq_of_lt group]
  · simp only [Layout.col,Term.val,Term.eval,Bin.eval]
    omega
  · rw [offset]
    change ((((l.row.val u * l.width u.launch) % 2^32 + (l.col k).val u) % 2^32) % 2^32 % 2^32) *
      (4 % 2^32) = _
    rw [Nat.mod_add_mod,Nat.mod_mod,Nat.mod_mod,Nat.mod_eq_of_lt fit]

theorem unique {l : Layout} {u v x y} (p : l.Owns u x) (q : l.Owns v y)
    (same : u.launch = v.launch) (gu : u.cta < 2^32) (gv : v.cta < 2^32)
    (tu : u.tid < 256) (tv : v.tid < 256) (diff : (u.cta,u.tid) ≠ (v.cta,v.tid)) :
    Core.RaceFree.Apart x 4 y 4 := by
  obtain ⟨i,j,hi,hj,lj,rfl⟩ := p
  obtain ⟨k,n,hk,hn,ln,rfl⟩ := q
  rw [same] at hi hj lj ⊢
  unfold Core.RaceFree.Apart
  by_cases eq : i * l.width v.launch + j = k * l.width v.launch + n
  · obtain ⟨rfl,rfl⟩ := Core.RaceFree.split_row lj ln eq
    exact False.elim (diff (Prod.ext (by omega) (by omega)))
  · omega

end Strip

/-- A second, strictly static pass for row-strided kernels. The ordinary
    safety pass always runs first and assumes arbitrary load results. -/
def stripProof (m : PtxModule) (p : PtxPolicy) : Bool :=
  m.threads == 256 && m.shared.isEmpty && m.code.toList.all (fun i => !(i matches .atom ..)) &&
  (checkWith m p (epochTable m) true (m.code.size + 1) branchBudget 0 (fun _ => .top) [] []).any fun rep =>
    rep.back.isEmpty && rep.out.isSome && (rep.sites.head?.bind (Strip.parse ·.offset)).any fun info =>
      rep.sites.all (Strip.check info.1)

def certify (m : PtxModule) (p : PtxPolicy) : Bool :=
  (explore m p).any fun rep => rep.out.isSome && ((raceIssue m p (summarize rep.sites)).isNone || stripProof m p)

/-- Atomic events remain distinct from the ordinary race log. -/
def certifyLaunch (m : PtxModule) (p : PtxPolicy) (a : Launch) : Bool :=
  launchOK p a &&
  (m.shared.all fun (name,size) => a.sharedBase name % 16 == 0 && a.sharedBase name + size < 2^64) &&
  (m.code.toList.all fun i => !(i matches .atom ..)) &&
  (explore m p).any fun rep =>
    let sites := summarize rep.sites
    rep.out.isSome && (raceIssue m p sites).isNone && raceOn m p a sites

def certifyText (text : String) (p : PtxPolicy) : Option PtxModule := do
  let m ← decodePtx text
  guard (certify m p)
  return m

theorem certifyText_sound {text p m} (ok : certifyText text p = some m) :
    renderPtx m = text ∧ certify m p = true := by
  simp [certifyText,guard,Option.bind_eq_some_iff] at ok
  grind [decode_exact]

end MallowCert.Ptx
