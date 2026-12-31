import MallowCert.Ptx.Check
import MallowCert.Ptx.Linear
import MallowCert.Ptx.Extents

/-! Store summaries, static and launch-specific race checks, and certificate acceptance. -/

namespace MallowCert.Ptx

/- Write disjointness within one dispatch.

   Every logged site describes the address of a store for all lanes at once.
   Two engines show that distinct lanes never write a common byte. `linear`
   reads the element index as a number in mixed radix whose digits include the
   lane and the group, in time independent of the grid. `listed` evaluates the
   remaining, bit-permuted indices for every invocation of a concrete launch. -/

/-- Numbers known before any launch, and numbers known at one launch. -/
def Term.literal : Term → Bool
  | .num .. => true
  | .low x => x.literal
  | .bin _ x y => x.literal && y.literal
  | .tri _ x y z => x.literal && y.literal && z.literal
  | _ => false

def atLaunch (a : Launch) : Known := fun t =>
  if t.const then some (t.val ⟨a,0,0,fun _ _ => 0,fun _ => 0⟩) else none

def atCompile : Known := fun t =>
  if t.literal then some (t.val ⟨⟨0,[],fun _ => 0,fun _ => 0⟩,0,0,fun _ _ => 0,fun _ => 0⟩) else none

theorem atLaunch_sound (a : Launch) : (atLaunch a).sound a := by
  intro t n h u hu
  unfold atLaunch at h
  split at h <;> try contradiction
  rename_i c
  cases Option.some.inj h
  exact const_val c hu

theorem literal_val {t : Term} (h : t.literal) (u v : Input) : t.val u = t.val v := by
  unfold Term.val
  induction t <;> simp_all [Term.literal,Term.eval]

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

/-- A run of stores with the same path and symbolic digits. The constant
    and span enclose their element intervals, including any gaps. -/
structure Region where
  path : Path
  cells : Cells

def Region.covers (b a : Region) : Prop :=
  a.path = b.path ∧ a.cells.form.xs = b.cells.form.xs ∧ b.cells.form.c ≤ a.cells.form.c ∧
    a.cells.form.c + a.cells.span ≤ b.cells.form.c + b.cells.span

theorem Region.covers_refl (a : Region) : a.covers a := ⟨rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩

def coalesce (rs : List Region) : List Region :=
  rs.foldr (fun a rest => match rest with
    | [] => [a]
    | b :: bs =>
      if a.path == b.path && a.cells.form.xs == b.cells.form.xs then
        let lo := min a.cells.form.c b.cells.form.c
        let hi := max (a.cells.form.c + a.cells.span) (b.cells.form.c + b.cells.span)
        ⟨a.path,⟨⟨lo,a.cells.form.xs⟩,hi - lo⟩⟩ :: bs
      else a :: b :: bs) []

theorem coalesce_covers {g : List Region} {x} (mem : x ∈ g) : ∃ b ∈ coalesce g, b.covers x := by
  unfold coalesce
  induction g with
  | nil => contradiction
  | cons a as ih =>
    rw [List.foldr_cons]
    split
    · rename_i h
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_,List.mem_cons_self,Region.covers_refl _⟩
      · obtain ⟨_,m,_⟩ := ih mem; rw [h] at m; contradiction
    · rename_i b bs h
      rw [h] at ih
      split
      · rename_i same
        obtain ⟨path,xs⟩ := by simpa only [Bool.and_eq_true,beq_iff_eq] using same
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨_,List.mem_cons_self,rfl,rfl,by dsimp; omega,by dsimp; omega⟩
        · obtain ⟨c,m,hc⟩ := ih mem
          rcases List.mem_cons.mp m with rfl | m
          · obtain ⟨p,e,lo,hi⟩ := hc
            exact ⟨_,List.mem_cons_self,p.trans path.symm,e.trans xs.symm,by dsimp; omega,by dsimp; omega⟩
          · exact ⟨_,List.mem_cons_of_mem _ m,hc⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨_,List.mem_cons_self,Region.covers_refl _⟩
        · obtain ⟨c,m,hc⟩ := ih mem
          exact ⟨_,List.mem_cons_of_mem _ m,hc⟩

def Shape.pair (k : Shape) (s t : Region) : Bool :=
  let a := s.cells
  let b := t.cells
  k.disjoint s.path t.path a b || k.disjoint t.path s.path b a ||
    (a.form.part true == b.form.part true && k.disjoint s.path t.path a.vary b.vary)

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
    (cover : r.covers ⟨s.path,a⟩) (lo : s.offset.val u ≤ x) (hi : x < s.offset.val u + s.width) :
    Holds u r.path ∧ ∃ i < r.cells.span, (r.cells.form.val u + i) % 2^32 = x / n % 2^32 := by
  obtain ⟨j,eq,_,cell⟩ := cells_sound su hs ha
  obtain ⟨l,el,lt⟩ := cell x lo hi
  obtain ⟨path,xs,lower,upper⟩ := cover
  dsimp only at path xs lower upper
  refine ⟨path ▸ hs,a.form.c - r.cells.form.c + l,by omega,?_⟩
  simp only [Lin.val,xs] at eq ⊢
  omega

theorem pair_sound {k : Shape} {n u v} {s t : Site} {a b : Cells} {r w : Region}
    (su : k.sound u) (sv : k.sound v) (launch : u.launch = v.launch) (hs : Holds u s.path)
    (ht : Holds v t.path) (ha : s.cells k n = some a) (hb : t.cells k n = some b)
    (ra : r.covers ⟨s.path,a⟩) (wb : w.covers ⟨t.path,b⟩)
    (ok : k.pair r w) (ne : (u.cta,u.tid) ≠ (v.cta,v.tid))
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
  · obtain ⟨e,f⟩ := disjoint_sound su sv hs ht h lp lq same
    rw [e,f]
  · obtain ⟨e,f⟩ := disjoint_sound sv su ht hs h lq lp same.symm
    rw [e,f]
  · have ea := dot_part u r.cells.form
    have eb := dot_part v w.cells.form
    rw [← fixed,← dot_fixed launch] at eb
    obtain ⟨e,f⟩ := disjoint_sound su sv hs ht h (i := p) (j := q) lp lq (by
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

theorem swap_hits {s : Site} {u x w} (i j) (h : s.hits u x w) : (s.swap i j).hits u x w := by
  obtain ⟨hw,mem,wr,small,g,ρ,hp,eq,fit⟩ := h
  have e := swap_val i j s.offset {u with ghosts := g, rounds := ρ}
  refine ⟨hw,mem,wr,small,fun n => g (swapId i j n),ρ,?_,?_,?_⟩
  · intro t ht
    obtain ⟨t',mem,rfl⟩ := List.mem_map.mp ht
    rw [swap_val i j t' {u with ghosts := g, rounds := ρ}]
    exact hp t' mem
  · exact eq.trans (congrArg _ e.symm)
  · exact Nat.le_trans (Nat.le_of_eq (congrArg (· + w) e)) fit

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

theorem canonical_hits {s : Site} {u x w} (h : s.hits u x w) : s.canonical.hits u x w := by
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

theorem summarize_hits {sites : List Site} {s u x w} (mem : s ∈ sites) (h : s.hits u x w) :
    ∃ t ∈ summarize sites, t.hits u x w := by
  exact ⟨_,List.mem_map_of_mem (f := Site.canonical) mem,canonical_hits h⟩

/-- The non-atomic global stores of the kernel, one entry per path. -/
def stores (m : PtxModule) (p : PtxPolicy) : List Site := ((explore m p).map Report.sites).getD []

/-- Buffers that are written at an address read from memory. Nothing is
    claimed about the stores into these. -/
def outside (raw : List Site) : List String := ((raw.filter Site.scattered).map Site.name).eraseDups

/-- The other stores, with their distinct path conditions. -/
def inside (raw : List Site) : List Site :=
  let out := outside raw
  (summarize raw).filter fun s => !out.contains s.name

def scattered (m : PtxModule) (p : PtxPolicy) : List String := outside (stores m p)
def tracked (m : PtxModule) (p : PtxPolicy) : List Site := inside (stores m p)

def regions (k : Shape) (n : Nat) (g : List Site) : Option (List Region) :=
  g.mapM fun s => (s.cells k n).map (Region.mk s.path)

def pairs (k : Shape) (rs : List Region) := rs.all fun r => rs.all (k.pair r)

/-- Normalize each site just once. Try one interval per run first and retain
    the precise checks when a gap in a run matters for separation. -/
def linear (k : Shape) (p : PtxPolicy) (g : List Site) : Bool :=
  g.head?.all fun first => (p.buffers.find? (·.name == first.name)).any fun b =>
    (regions k b.stride g).any fun rs => pairs k (coalesce rs) || pairs k rs

theorem linear_sound {k : Shape} {p g u v} {s t : Site} (ok : linear k p g)
    (ms : s ∈ g) (mt : t ∈ g) (su : k.sound u) (sv : k.sound v) (launch : u.launch = v.launch)
    (hs : Holds u s.path) (ht : Holds v t.path) (ne : (u.cta,u.tid) ≠ (v.cta,v.tid))
    (sw : 0 < s.width) (tw : 0 < t.width) :
    s.offset.val u + s.width ≤ t.offset.val v ∨ t.offset.val v + t.width ≤ s.offset.val u := by
  cases g with
  | nil => contradiction
  | cons first rest =>
    simp only [linear,List.head?_cons,Option.all_some,Option.any_eq_true,regions,Bool.or_eq_true] at ok
    obtain ⟨b,_,rs,hr,checked⟩ := ok
    obtain ⟨_,ma,hma⟩ := mapM_get hr ms
    obtain ⟨_,mb,hmb⟩ := mapM_get hr mt
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hma
    obtain ⟨b',hb,rfl⟩ := Option.map_eq_some_iff.mp hmb
    rcases checked with merged | exact_
    · obtain ⟨_,mr,ra⟩ := coalesce_covers ma
      obtain ⟨_,mw,wb⟩ := coalesce_covers mb
      exact pair_sound su sv launch hs ht ha hb ra wb
        (List.all_eq_true.mp (List.all_eq_true.mp merged _ mr) _ mw) ne sw tw
    · exact pair_sound su sv launch hs ht ha hb (Region.covers_refl _) (Region.covers_refl _)
        (List.all_eq_true.mp (List.all_eq_true.mp exact_ _ ma) _ mb) ne sw tw

/-- After ruling out impossible launch guards, try listing the union of
    paths to each store once. Dropping path facts can only add extents.
    Retain the original paths for a precise retry if the larger set overlaps. -/
def addStore (s : Site) : List Site → List Site
  | [] => [s]
  | t :: ts =>
    if s.pc == t.pc && s.width == t.width && s.offset == t.offset then
      {t with path := t.path.filter s.path.contains} :: ts
    else s :: t :: ts

def compact (sites : List Site) : List Site :=
  (sites.mergeSort fun s t => s.pc ≤ t.pc).foldr addStore []

theorem compact_mem {x : Site} {g : List Site} (mem : x ∈ g) :
    ∃ s ∈ compact g, s.offset = x.offset ∧ s.width = x.width ∧ s.path ⊆ x.path := by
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
      · exact ⟨_,List.mem_cons_self,rfl,rfl,List.Subset.refl _⟩
      · obtain ⟨_,m,_⟩ := ih h; contradiction
    | cons b bs =>
      rw [addStore]
      split
      · rename_i same
        obtain ⟨⟨_,width⟩,offset⟩ := by simpa only [Bool.and_eq_true,beq_iff_eq] using same
        rcases List.mem_cons.mp mem with rfl | h
        · exact ⟨_,List.mem_cons_self,offset.symm,width.symm,fun _ m =>
            List.contains_iff_mem.mp (List.mem_filter.mp m).2⟩
        · obtain ⟨s,m,e,w,sub⟩ := ih h
          rcases List.mem_cons.mp m with rfl | m
          · exact ⟨_,List.mem_cons_self,e,w,fun _ h => sub (List.mem_filter.mp h).1⟩
          · exact ⟨_,List.mem_cons_of_mem _ m,e,w,sub⟩
      · rcases List.mem_cons.mp mem with rfl | h
        · exact ⟨_,List.mem_cons_self,rfl,rfl,List.Subset.refl _⟩
        · obtain ⟨s,m,h⟩ := ih h
          exact ⟨s,List.mem_cons_of_mem _ m,h⟩

def enumerate (m : PtxModule) (a : Launch) (g : List Site) : Bool :=
  (extents a m.threads g).any apart

def listed (m : PtxModule) (a : Launch) (g : List Site) : Bool :=
  let merged := compact g
  (merged.length < g.length && enumerate m a merged) || enumerate m a g

theorem listed_sound {m a g} (ok : listed m a g) {s t : Site} (ms : s ∈ g) (mt : t ∈ g)
    {u v : Input} (lu : u.launch = a) (lv : v.launch = a) (cu : u.cta < a.blocks) (cv : v.cta < a.blocks)
    (tu : u.tid < m.threads) (tv : v.tid < m.threads) (ne : (u.cta,u.tid) ≠ (v.cta,v.tid))
    (pu : Holds u s.path) (pv : Holds v t.path) :
    s.offset.val u + s.width ≤ t.offset.val v ∨ t.offset.val v + t.width ≤ s.offset.val u := by
  simp only [listed,enumerate,Bool.or_eq_true,Bool.and_eq_true,Option.any_eq_true] at ok
  rcases ok with ⟨_,es,he,ok⟩ | ⟨es,he,ok⟩
  · obtain ⟨s',ms',os,ws,ps⟩ := compact_mem ms
    obtain ⟨t',mt',ot,wt,pt⟩ := compact_mem mt
    rw [← os,← ws,← ot,← wt]
    exact apart_sound ok (extents_sound he ms' lu cu tu fun f h => pu f (ps h))
      (extents_sound he mt' lv cv tv fun f h => pv f (pt h)) ne
  · exact apart_sound ok (extents_sound he ms lu cu tu pu) (extents_sound he mt lv cv tv pv) ne

/-- Discard a path only if a launch-wide fact refutes it. -/
def Site.possible (a : Launch) (s : Site) : Bool :=
  s.path.all fun f => atLaunch a f != some 0

theorem possible_of_holds {s : Site} {a} {u : Input} (lu : u.launch = a) (h : Holds u s.path) :
    s.possible a := by
  simp only [Site.possible,List.all_eq_true,bne_iff_ne]
  exact fun f hf e => h f hf (atLaunch_sound a f 0 e u lu)

def raceOn (m : PtxModule) (p : PtxPolicy) (a : Launch) (sites : List Site) : Bool :=
  (sites.map Site.name).eraseDups.all fun n =>
    let g := (sites.filter (·.name == n)).filter (Site.possible a)
    linear ⟨atLaunch a,a.blocks,m.threads⟩ p g || listed m a g

/-- No two invocations of the launch `a` store to a common byte. -/
def raceOK (m : PtxModule) (p : PtxPolicy) (a : Launch) : Bool := raceOn m p a (tracked m p)

def staticOn (m : PtxModule) (p : PtxPolicy) (grid : Nat) (sites : List Site) : Bool :=
  grid ≤ 2^31 && (sites.map Site.name).eraseDups.all fun n =>
    linear ⟨atCompile,grid,m.threads⟩ p (sites.filter (·.name == n))

/-- The same for every launch of at most `grid` groups, whatever its scalars,
    buffer sizes and addresses. Only literals of the kernel are used. -/
def raceStatic (m : PtxModule) (p : PtxPolicy) (grid : Nat) : Bool := staticOn m p grid (tracked m p)

/- A certificate must not hold a kernel that races in every launch. Scalars
   can decide whether indices overlap, so a kernel that is not disjoint for
   all of them must show a launch without a race for each of its stores. The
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
  let shapes := (if readsGroup m then [3,2] else [1]).flatMap fun b =>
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

/-- The first feasible path to a PC suffices even if the traversal logged
    that store on many paths through unrelated earlier branches. -/
def reachedPCs (m : PtxModule) (a : Launch) (todo : List Site) : List Nat :=
  (todo.map Site.pc).eraseDups.filter fun pc => todo.any fun s => s.pc == pc && s.feasible m a

/-- One successful launch witnesses every store PC that it reaches. Try each
    distinct argument tuple once, stopping when every live PC is covered. -/
def uncovered (m : PtxModule) (p : PtxPolicy) (sites : List Site) :
    List Launch → List Site → Option Site
  | [],todo => todo.head?
  | a :: rest,todo =>
    if todo.isEmpty then none else
    let reached := reachedPCs m a todo
    if !reached.isEmpty && launchOK p a && raceOn m p a sites then
      uncovered m p sites rest (todo.filter fun s => !reached.contains s.pc)
    else uncovered m p sites rest todo

/-- The first store without a race-free launch that reaches it. -/
def racy (m : PtxModule) (p : PtxPolicy) (sites : List Site) : Option Site :=
  if staticOn m p 3 sites then none
  else uncovered m p sites (candidates m p sites) (sites.filter fun s => !s.dead)

def certify (m : PtxModule) (p : PtxPolicy) : Bool :=
  (explore m p).any fun rep => rep.out.isSome && (racy m p (inside rep.sites)).isNone

/-- Concrete launches must account for every global destination. Reject
    scatter and atomics here, since neither is logged as an ordinary tracked
    store. Reuse the traversal and normalized sites for both checks. -/
def certifyLaunch (m : PtxModule) (p : PtxPolicy) (a : Launch) : Bool :=
  launchOK p a &&
  (m.shared.all fun (name,size) => a.sharedBase name % 16 == 0 && a.sharedBase name + size < 2^64) &&
  (m.code.toList.all fun i => !(i matches .atom ..)) &&
  (explore m p).any fun rep =>
    let sites := inside rep.sites
    rep.out.isSome && (outside rep.sites).isEmpty && (racy m p sites).isNone && raceOn m p a sites

def certifyText (text : String) (p : PtxPolicy) : Option PtxModule := do
  let m ← decodePtx text
  guard (certify m p)
  return m

theorem certifyText_sound {text p m} (ok : certifyText text p = some m) :
    renderPtx m = text ∧ certify m p = true := by
  simp [certifyText,guard,Option.bind_eq_some_iff] at ok
  grind [decode_exact]

end MallowCert.Ptx
