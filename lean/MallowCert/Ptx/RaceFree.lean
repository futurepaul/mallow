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
  if t.const && t.closed then some (t.val ⟨a,0,0,fun _ _ => 0,fun _ => 0⟩) else none

def atCompile : Known := fun t =>
  if t.literal then some (t.literalValue) else none

theorem atLaunch_sound (a : Launch) : (atLaunch a).sound a := by
  intro t n h u hu
  unfold atLaunch at h
  split at h <;> try contradiction
  rename_i c
  cases Option.some.inj h
  exact const_val (Bool.and_eq_true_iff.mp c).1 hu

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
  (unknowns t).any fun
    | .scalar name => imageKey name
    | .load .. | .low (.load ..) | .ro .. | .low (.ro ..) => true
    | _ => false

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
  | .ro name a => .ro name (a.swap i j)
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

/-- Return the bit function as data, so each addition checks for carries
    once. Otherwise native code repeats the 32-bit check for each queried
    bit, recursively through every nested addition in a tiled address. -/
structure BitSummary where
  read : Bits

def BitSummary.add (x y : BitSummary) : BitSummary :=
  if (List.range 32).all (fun i => x.read i == .zero || y.read i == .zero)
  then ⟨Bits.union x.read y.read⟩ else ⟨Bits.unknown⟩

theorem BitSummary.read_add (x y : BitSummary) :
    (x.add y).read = Bits.plus x.read y.read := by
  unfold BitSummary.add Bits.plus
  split <;> rfl

def Shape.bits (k : Shape) (path : Path) : Term → BitSummary
  | .tid => ⟨Bits.source .lane k.lanes⟩
  | .cta => ⟨Bits.source .group (k.bound path .cta)⟩
  | .num n => ⟨Bits.mask Bits.unknown n⟩
  | .low x => k.bits path x
  | .bin .band x (.num n) => ⟨Bits.mask (k.bits path x).read n⟩
  | .bin .xor32 x (.num n) => ⟨Bits.xorMask (k.bits path x).read n⟩
  | .bin .shl x (.num n) => ⟨Bits.left (k.bits path x).read (min 32 n)⟩
  | .bin .shr x (.num n) => ⟨Bits.right (k.bits path x).read (min 32 n)⟩
  | .bin .mul32 x (.num n) => ⟨Bits.scale (k.bits path x).read n⟩
  | .bin .bor x y => ⟨Bits.union (k.bits path x).read (k.bits path y).read⟩
  | .bin .add32 x y =>
    if Term.bin .add32 x y = k.gid then ⟨Bits.source .gid (k.bound path k.gid)⟩
    else (k.bits path x).add (k.bits path y)
  | x => ⟨Bits.bounded (k.bound path x)⟩

theorem Shape.group_bound {k : Shape} {u path} (su : k.sound u) (h : Holds u path) :
    u.cta < k.bound path .cta := by
  have lt := bound_sound (x := .cta) su h
  have := su.cta
  have := su.grid
  change u.cta % 2^32 < _ at lt
  rwa [Nat.mod_eq_of_lt (by omega)] at lt

theorem Shape.bits_sound {k : Shape} {u path} (su : k.sound u) (h : Holds u path) (t : Term) :
    Bits.Valid (coords u.cta u.tid k.lanes) (t.val u) (k.bits path t).read := by
  induction t using Shape.bits.induct k <;> rw [Shape.bits] <;> try assumption
  · exact Bits.source_valid (axis := .lane) su.tid
  · exact Bits.source_valid (axis := .group) (group_bound su h)
  · rename_i n
    simpa only [Nat.and_self,Term.val,Term.eval] using
      (Bits.opaque_valid (v := coords u.cta u.tid k.lanes) (x := n)).mask n
  · rename_i x ih; exact ih.low
  · rename_i x n ih; exact (ih.mask n).low
  · rename_i x n ih; exact (ih.xorMask n).low
  · rename_i x n ih; exact (ih.left (min 32 n)).low
  · rename_i x n ih; exact ih.right (min 32 n)
  · rename_i x n ih; exact (ih.scale n).low
  · rename_i x y ih jh; exact (ih.union jh).low
  · rename_i x y eq
    rw [ite_eq_left eq,eq,gid_val su]
    exact Bits.source_valid (axis := .gid) (gid_bound su h)
  · rename_i x y ne ih jh; rw [ite_eq_right ne,BitSummary.read_add]; exact ih.plus jh
  · exact Bits.bounded_valid (bound_sound su h)

/-- Exactly one element per site. Vector and multi-element coverage
    remains the responsibility of the interval engine. -/
def Shape.partition (k : Shape) (s : Site) : Option Layout := do
  let (i,c) ← elementAt 4 s.offset
  guard (word i && c + s.width ≤ 4)
  return Bits.layout (k.bits s.path i).read (k.bound s.path .cta) k.lanes (k.bound s.path k.gid)

def partitioned (k : Shape) (g : List Site) (localOnly : Bool) : Bool :=
  (g.mapM k.partition).any fun ls => ls.head?.any fun l =>
    ls.all (·.within l) && (l.common ls).check (decide (k.grid*k.lanes ≤ 2^32)) localOnly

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
  simp only [partitioned,Option.any_eq_true,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨ls,mapped,l,_,all,check⟩ := ok
  obtain ⟨a,ma,ha⟩ := mapM_get mapped ms
  obtain ⟨b,mb,hb⟩ := mapM_get mapped mt
  obtain ⟨i,c,hi,ei,ci⟩ := Shape.partition_sound su hs ha
  obtain ⟨j,d,hj,ej,dj⟩ := Shape.partition_sound sv ht hb
  have fits {w : Input} (h : k.sound w) (bound : k.grid*k.lanes ≤ 2^32) :
      w.cta*k.lanes+w.tid < 2^32 := by
    have := Nat.mul_le_mul_right k.lanes h.cta
    rw [Nat.succ_mul] at this
    have := h.tid
    omega
  have diff : i ≠ j := by
    rintro rfl
    exact ne ((l.common ls).unique (hi.common ma (all a ma)) (hj.common mb (all b mb))
      check cta su.tid sv.tid fun h =>
      ⟨fits su (of_decide_eq_true h),fits sv (of_decide_eq_true h)⟩)
  rw [ei,ej]
  exact Core.RaceFree.cells_apart diff ci dj

namespace Packed
/-- The split need not assume a perfect rectangle. Two equal quotients
    and two equal modular residuals determine the original group. -/
def major (p : Term) : Term := .low (.bin .div32 (.low .cta) p)
def minor (p : Term) : Term := .low (.bin .sub32 (.low .cta) (.bin .mul32 (major p) p))
end Packed

/- A vector tile uses 16 columns of four words, advancing 64 token rows
    per quotient. Both the divisor and pitch may vary between launches. -/
namespace Grid
open Core.RaceFree (gridRank gridRank_unique grid_inner_lt)
open Packed (major minor)

def short : Bin → Bool
  | .sub64 | .xor64 | .add64 | .wide | .mul64 => false
  | _ => true

theorem short_lt {op : Bin} (h : short op) (x y : Nat) : op.eval x y < 2^32 := by
  cases op <;> simp only [short,Bool.false_eq_true] at h <;> simp only [Bin.eval]
  case shr =>
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (Nat.mod_lt _ (by decide))
  case div32 => exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (Nat.mod_lt _ (by decide))
  case rem32 => exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (Nat.mod_lt _ (by decide))
  all_goals first | (split <;> decide) | omega

/-- A named lease adds a move, and a move adds a truncation. Drop it when
    the operation already gives a u32, so inlining a lease changes nothing. -/
def plain : Term → Term
  | .low x => match plain x with
    | .bin op a b => if short op then .bin op a b else .low (.bin op a b)
    | y => .low y
  | .bin op x y => .bin op (plain x) (plain y)
  | x => x

theorem plain_val (x : Term) (u : Input) : (plain x).val u = x.val u := by
  unfold Term.val
  induction x with
  | low x ih =>
    rw [plain,Term.eval,← ih]
    generalize plain x = y
    split
    · split
      · rename_i h
        exact (Nat.mod_eq_of_lt (short_lt h ..)).symm
      · rfl
    · rfl
  | bin op x y ih jh => rw [plain,Term.eval,Term.eval,ih,jh]
  | _ => rfl

def has (path : Path) (x : Term) : Bool := path.any (plain · == plain x)

theorem has_sound {path x u} (hs : Holds u path) (ok : has path x) : x.val u ≠ 0 := by
  obtain ⟨y,mem,eq⟩ := List.any_eq_true.mp ok
  rw [← plain_val,← beq_iff_eq.mp eq,plain_val]
  exact hs y mem

structure Tile where
  divisor : Term
  pitch : Term

def Tile.token (r : Tile) : Term :=
  .low (.bin .add32 (.bin .shl (major r.divisor) (.num 6)) (.low (.bin .shr (.low .tid) (.num 4))))

def Tile.offset (r : Tile) : Term :=
  .bin .wide (.low (.bin .shl (.bin .add32
    (.bin .add32 (.bin .mul32 r.token r.pitch) (.bin .shl (minor r.divisor) (.num 4)))
    (.low (.bin .band (.low .tid) (.num 15)))) (.num 2))) (.num 4)

/-- Read the dimensions off a plain offset. `Tile.check` compares all of it. -/
def parse : Term → Option Tile
  | .bin .wide (.bin .shl (.bin .add32 (.bin .add32
      (.bin .mul32 (.bin .add32 (.bin .shl (.bin .div32 _ m) _) _) pitch) _) _) _) _ =>
    some ⟨narrow m,narrow pitch⟩
  | _ => none

/-- Either both dimensions come from the same row count, or a path
    comparison proves enough room for all remainder tiles, including padding. -/
def Tile.room (r : Tile) (k : Shape) (path : Path) : Bool :=
  (match r.divisor with
   | .low (.bin .shr x (.num 6)) => r.pitch == .low (.bin .shr x (.num 2))
   | _ => false) ||
  (k.bound path r.divisor ≤ 2^28 &&
    has path (.bin .le (.bin .shl r.divisor (.num 4)) r.pitch))

theorem Tile.room_sound {r : Tile} {k path u} (su : k.sound u) (hs : Holds u path)
    (mw : word r.divisor) (ok : r.room k path) : r.divisor.val u * 16 ≤ r.pitch.val u := by
  rcases Bool.or_eq_true_iff.mp ok with same | guard
  · split at same <;> try contradiction
    rename_i x h
    rw [h,beq_iff_eq.mp same]
    simp only [Term.val,Term.eval,Bin.eval,Nat.shiftRight_eq_div_pow,
      show min 32 6 = 6 by decide,show min 32 2 = 2 by decide]
    omega
  · obtain ⟨bound,mem⟩ := Bool.and_eq_true_iff.mp guard
    have lt := Nat.lt_of_lt_of_le (bound_sound su hs) (of_decide_eq_true bound)
    rw [Nat.mod_eq_of_lt (word_sound u mw)] at lt
    have h : (r.divisor.val u <<< 4) % 2^32 ≤ r.pitch.val u := test_true (has_sound hs mem)
    rw [Nat.shiftLeft_eq] at h
    omega

/-- Bound the full product *before* truncation. A bound on the final
    shifted address cannot distinguish a wrapped write from a low one.
    The path must give a nonzero divisor `m`, `16*m ≤ pitch` (or both as
    shifts of one row count), and `Q*64*P ≤ 2^30` for `⌊cta/m⌋ < Q` and
    `pitch ≤ P`. Then every word index `4*rank` is below `2^32`. For
    `pitch = rows/4`, `rows ≤ 65536` with `⌊cta/m⌋ < 1024` is enough. -/
def Tile.check (r : Tile) (k : Shape) (s : Site) :=
  plain s.offset == plain r.offset && s.width ≤ 16 && k.lanes ≤ 1024 &&
  r.divisor.const && r.pitch.const && word r.divisor && word r.pitch &&
  has s.path (.bin .ne r.divisor (.num 0)) && r.room k s.path &&
  k.bound s.path (major r.divisor) * 64 * (k.bound s.path r.pitch - 1) ≤ 2^30

theorem digits {m : Term} {u : Input} (g : u.cta < 2^32) (mw : word m) :
    (major m).val u = u.cta / m.val u ∧ (minor m).val u = u.cta % m.val u := by
  have q : (major m).val u = u.cta / m.val u := by
    change (u.cta % 2^32 % 2^32 / (m.val u % 2^32)) % 2^32 = _
    rw [Nat.mod_mod,Nat.mod_eq_of_lt g,Nat.mod_eq_of_lt (word_sound u mw),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) g)]
  refine ⟨q,?_⟩
  change ((u.cta % 2^32 % 2^32 + 2^32 - ((major m).val u * m.val u) % 2^32 % 2^32) % 2^32) % 2^32 = _
  rw [q,Nat.mod_eq_sub_div_mul (x := u.cta) (k := m.val u)]
  have := Nat.div_mul_le_self u.cta (m.val u)
  omega

theorem Tile.offset_val {r : Tile} {u : Input} (g : u.cta < 2^32) (t : u.tid < 1024)
    (mw : word r.divisor) :
    r.offset.val u = (gridRank (r.divisor.val u) (r.pitch.val u) 64 16 u.cta u.tid * 4 % 2^32) * 4 := by
  obtain ⟨q,rem⟩ := digits g mw
  have row : (Term.low (.bin .shr (.low .tid) (.num 4))).val u = u.tid / 16 := by
    change ((u.tid % 2^32 % 2^32) >>> 4) % 2^32 = _
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have col : (Term.low (.bin .band (.low .tid) (.num 15))).val u = u.tid % 16 := by
    change (u.tid % 2^32 &&& 2^4-1) % 2^32 % 2^32 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have tok : r.token.val u = (u.cta / r.divisor.val u * 64 + u.tid / 16) % 2^32 := by
    change (((major r.divisor).val u <<< 6) % 2^32 +
      (Term.low (.bin .shr (.low .tid) (.num 4))).val u) % 2^32 % 2^32 = _
    rw [row,q,Nat.shiftLeft_eq,Nat.mod_mod,Nat.mod_add_mod]
  change (((((r.token.val u * r.pitch.val u) % 2^32 +
    ((minor r.divisor).val u <<< 4) % 2^32) % 2^32 +
    (Term.low (.bin .band (.low .tid) (.num 15))).val u) % 2^32) <<< 2) % 2^32 % 2^32 % 2^32 * 4 = _
  simp only [tok,rem,col,gridRank,Nat.shiftLeft_eq,Nat.mod_mod,Nat.mod_mul_mod,
    Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]

structure Tile.Owns (r : Tile) (s : Site) (u : Input) : Prop where
  fixedM : r.divisor.const
  fixedP : r.pitch.const
  pos : 0 < r.divisor.val u
  room : r.divisor.val u * 16 ≤ r.pitch.val u
  lane : u.tid / 16 < 64
  width : s.width ≤ 16
  addr : s.offset.val u = gridRank (r.divisor.val u) (r.pitch.val u) 64 16 u.cta u.tid * 16

theorem Tile.check_sound {r : Tile} {s k u} (su : k.sound u) (hs : Holds u s.path)
    (ok : r.check k s) : r.Owns s u := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨addr,width⟩,lanes⟩,fm⟩,fp⟩,mw⟩,pw⟩,nz⟩,space⟩,bound⟩ := ok
  have pos : r.divisor.val u ≠ 0 := test_true (has_sound hs nz)
  have room := room_sound su hs mw space
  have g := Nat.lt_of_lt_of_le su.cta su.grid
  have t := Nat.lt_of_lt_of_le su.tid lanes
  refine ⟨fm,fp,Nat.pos_of_ne_zero pos,room,by omega,width,?_⟩
  have q := bound_sound (x := major r.divisor) su hs
  rw [Nat.mod_eq_of_lt (word_sound u (x := major r.divisor) rfl),(digits (by omega) mw).1] at q
  have p := bound_sound (x := r.pitch) su hs
  rw [Nat.mod_eq_of_lt (word_sound u pw)] at p
  have token : u.cta / r.divisor.val u * 64 + u.tid / 16 < k.bound s.path (major r.divisor) * 64 := by omega
  have high := Nat.mul_le_mul token (show r.pitch.val u ≤ k.bound s.path r.pitch - 1 by omega)
  rw [Nat.succ_mul] at high
  have inner := grid_inner_lt (Nat.pos_of_ne_zero pos) (by decide) room u.cta u.tid
  have fit : gridRank (r.divisor.val u) (r.pitch.val u) 64 16 u.cta u.tid * 4 < 2^32 := by
    unfold gridRank
    omega
  rw [← plain_val,addr,plain_val,offset_val (by omega) t mw,Nat.mod_eq_of_lt fit,Nat.mul_assoc]

def check (k : Shape) (g : List Site) :=
  (g.head?.bind (parse <| plain ·.offset)).any fun r => g.all (r.check k)

theorem check_sound {k g u v} {s t : Site} (ok : check k g)
    (ms : s ∈ g) (mt : t ∈ g) (su : k.sound u) (sv : k.sound v) (same : u.launch = v.launch)
    (hs : Holds u s.path) (ht : Holds v t.path) (ne : (u.cta,u.tid) ≠ (v.cta,v.tid)) :
    Core.RaceFree.Apart (s.offset.val u) s.width (t.offset.val v) t.width := by
  simp only [check,Option.any_eq_true,List.all_eq_true] at ok
  obtain ⟨r,_,all⟩ := ok
  have a := Tile.check_sound su hs (all s ms)
  have b := Tile.check_sound sv ht (all t mt)
  rw [a.addr,b.addr,← const_val a.fixedM same,← const_val a.fixedP same]
  exact Core.RaceFree.cells_apart (a := 0) (b := 0)
    (fun eq => ne (gridRank_unique a.pos (by decide) a.room a.lane b.lane eq))
    (by simpa using a.width) (by simpa using b.width)

end Grid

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
    partitioned k g localOnly || Grid.check k g

theorem linear_sound {k : Shape} {p g u v localOnly} {s t : Site} (ok : linear k p g localOnly)
    (ms : s ∈ g) (mt : t ∈ g) (su : k.sound u) (sv : k.sound v) (launch : u.launch = v.launch)
    (hs : Holds u s.path) (ht : Holds v t.path) (ne : (u.cta,u.tid) ≠ (v.cta,v.tid))
    (cta : localOnly → u.cta = v.cta) (conflict : s.kind.conflicts t.kind)
    (sw : 0 < s.width) (tw : 0 < t.width) :
    s.offset.val u + s.width ≤ t.offset.val v ∨ t.offset.val v + t.width ≤ s.offset.val u := by
  rcases Bool.or_eq_true_iff.mp ok with ok | ok
  case inr => exact Grid.check_sound ok ms mt su sv launch hs ht ne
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

/-- A launch fails as a whole. Attribute a missing witness to the write
    whose allocation failed static checking, preferring a store that
    already fails by itself. The fallback is only for an uncovered goal.
    Choosing a diagnostic never changes whether any goal was covered. -/
def failedWrite (m : PtxModule) (p : PtxPolicy) (sites todo : List Site) : Option Site :=
  let k : Shape := ⟨atCompile,3,m.threads⟩
  let writes := todo.filter (·.kind == .write)
  let failed := (writes.map Site.space).eraseDups.filter fun sp =>
    !linear k p (sites.filter (·.space == sp)) sp.localOnly
  let suspects := writes.filter fun s => failed.contains s.space
  (suspects.find? fun s => !linear k p [s] s.space.localOnly).orElse fun _ =>
    -- If each store is injective, locate a write that conflicts with
    -- another access to the same allocation (including a read).
    (suspects.find? fun s => sites.any fun t =>
      t.space == s.space && !linear k p [s,t] s.space.localOnly).or
        (suspects.head?.or writes.head?)

/-- One successful launch witnesses every goal it reaches. Prefer the
    conflicting destination over an input when explaining a failure. -/
def uncovered (m : PtxModule) (p : PtxPolicy) (sites : List Site) :
    List Launch → List Site → Option Site
  | [],[] => none
  | [],s :: todo => some ((failedWrite m p sites (s :: todo)).getD s)
  | a :: rest,todo =>
    if todo.isEmpty then none else
    let reached := reachedGoals m a todo
    if !reached.isEmpty && launchOK p a && raceOn m p a sites then
      uncovered m p sites rest (todo.filter fun s => !reached.contains s.goal)
    else uncovered m p sites rest todo

def nonWrappingGrid (m : PtxModule) : Nat := min (2^31) (2^32 / m.threads)

/-- Require a static proof across the entire non-wrapping dispatch range
    for any destination whose address depends on memory. Include reads
    and all other writes to that allocation, even on different paths. -/
def scatterIssue (m : PtxModule) (p : PtxPolicy) (sites : List Site) : Option Site :=
  let grid := nonWrappingGrid m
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

/- A tiled rectangular array, with two independent intra-tile digits.
   The pitch and both coordinates are in elements, not bytes. -/
namespace Packed

open Core.RaceFree (split_row)

def tile (a b pitch x y : Nat) :=
  ((x/a * (pitch/b) + y/b)*a + x%a)*b + y%b

theorem tile_injective {a b pitch x y x' y' : Nat} (ha : 0 < a) (hb : 0 < b)
    (ly : y/b < pitch/b) (ly' : y'/b < pitch/b)
    (eq : tile a b pitch x y = tile a b pitch x' y') : x = x' ∧ y = y' := by
  obtain ⟨e,ey⟩ := split_row (Nat.mod_lt y hb) (Nat.mod_lt y' hb) eq
  obtain ⟨e,ex⟩ := split_row (Nat.mod_lt x ha) (Nat.mod_lt x' ha) e
  obtain ⟨qx,qy⟩ := split_row ly ly' e
  exact ⟨by simpa only [← qx,← ex,Nat.div_add_mod] using
    (Nat.div_add_mod x' a), by simpa only [← qy,← ey,Nat.div_add_mod] using
    (Nat.div_add_mod y' b)⟩

theorem join_lt {i j n p : Nat} (hi : i < n) (hj : j < p) : i*p+j < n*p := by
  have h := Nat.mul_le_mul_right p hi
  rw [Nat.succ_mul] at h
  omega

theorem div_lt {x n a : Nat} (ha : 0 < a) (da : a ∣ n) (hx : x < n) : x/a < n/a := by
  rwa [Nat.div_lt_iff_lt_mul ha,Nat.div_mul_cancel da]

theorem tile_lt {a b pitch rows x y : Nat} (ha : 0 < a) (hb : 0 < b)
    (da : a ∣ rows) (hx : x < rows) (hy : y/b < pitch/b) :
    tile a b pitch x y < rows * pitch := by
  have h := join_lt (join_lt (join_lt (div_lt ha da hx) hy)
    (Nat.mod_lt x ha)) (Nat.mod_lt y hb)
  rw [Nat.mul_right_comm (rows/a),Nat.div_mul_cancel da,Nat.mul_assoc] at h
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))

/-- Equivalent spelling when the row is given as an aligned base plus
    a variable position and the low position bits are added separately. -/
theorem tile_block {a base : Nat} (da : a ∣ base) (b pitch x y : Nat) :
    tile a b pitch (base+x) y =
      ((base + (x - x%a)) * (pitch/b) + y/b*a + x%a)*b + y%b := by
  have rem : (base+x)%a = x%a := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd da]; simp
  have eq : (base+x)/a*a = base + (x-x%a) := by
    have := Nat.div_add_mod (base+x) a
    rw [rem,Nat.mul_comm] at this
    have := Nat.mod_le x a
    omega
  rw [tile,rem,Nat.add_mul _ _ a,Nat.mul_right_comm _ (pitch/b),eq]

def first (p start : Term) : Term := .bin .sub32 (minor p) start
def second (p bias : Term) : Term := .low (.bin .add32 bias (major p))

theorem group_unique {p : Term} {u v : Input} (same : u.launch = v.launch) (hp : p.const)
    (gu : u.cta < 2^32) (gv : v.cta < 2^32)
    (q : (major p).val u = (major p).val v) (r : (minor p).val u = (minor p).val v) :
    u.cta = v.cta := by
  change ((u.cta % 2^32 % 2^32 + 2^32 - ((major p).val u * p.val u) % 2^32 % 2^32) % 2^32) % 2^32 =
    ((v.cta % 2^32 % 2^32 + 2^32 - ((major p).val v * p.val v) % 2^32 % 2^32) % 2^32) % 2^32 at r
  rw [q,const_val hp same] at r
  omega

theorem digits_unique {p start bias : Term} {u v : Input} (same : u.launch = v.launch)
    (hp : p.const) (hs : start.const) (hb : bias.const)
    (gu : u.cta < 2^32) (gv : v.cta < 2^32)
    (i : (first p start).val u = (first p start).val v)
    (j : (second p bias).val u = (second p bias).val v) : u.cta = v.cta := by
  have hi (t : Input) : (minor p).val t < 2^32 := word_sound _ rfl
  have hj (t : Input) : (major p).val t < 2^32 := word_sound _ rfl
  change ((minor p).val u % 2^32 + 2^32 - start.val u % 2^32) % 2^32 =
    ((minor p).val v % 2^32 + 2^32 - start.val v % 2^32) % 2^32 at i
  change (bias.val u + (major p).val u) % 2^32 % 2^32 =
    (bias.val v + (major p).val v) % 2^32 % 2^32 at j
  rw [const_val hs same] at i
  rw [const_val hb same] at j
  exact group_unique same hp gu gv (by have := hj u; have := hj v; omega)
    (by have := hi u; have := hi v; omega)

def limit (path : Path) (x : Term) : Option Nat :=
  match x with
  | .num n => some n
  | _ => factual path x

def fits (path : Path) (x y z : Term) :=
  (limit path x).any fun i => (limit path y).any fun j => (limit path z).any fun k =>
    (i+1)*j*k ≤ 2^32

theorem fits_sound {path x y z u} (facts : Holds u path) (ok : fits path x y z) :
    (x.val u+1)*y.val u*z.val u ≤ 2^32 := by
  have bound {t n} (e : limit path t = some n) : t.val u ≤ n := by
    unfold limit at e
    split at e
    · cases Option.some.inj e; exact Nat.le_refl _
    · exact factual_sound facts _ _ e
  simp only [fits,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,i,_,j,_,k,le⟩ := ok
  exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_succ (bound i)) (bound j)) (bound k)) le

def sh (x : Term) (k : Nat) : Term := .bin .shl x (.num k)
def high (x : Term) (k : Nat) : Term := .bin .shr x (.num k)
def lowBits (x : Term) (k : Nat) : Term := .bin .band x (.num (2^k-1))
def aligned (path : Path) (x : Term) (k : Nat) :=
  path.contains (.bin .eq (.low (lowBits x k)) (.num 0))

theorem low_val (x : Term) (k : Nat) (u : Input) (hx : x.val u < 2^32) :
    (lowBits x k).val u = x.val u % 2^k := by
  change (x.val u &&& 2^k-1) % 2^32 = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) hx)]

theorem high_val {x : Term} {k : Nat} {u : Input} (hx : x.val u < 2^32) (hk : k ≤ 32) :
    (high x k).val u = x.val u / 2^k := by
  change (x.val u % 2^32) >>> min 32 k = _
  rw [Nat.mod_eq_of_lt hx,Nat.min_eq_right hk,Nat.shiftRight_eq_div_pow]

theorem aligned_sound {path u x k} (facts : Holds u path) (ok : aligned path x k)
    (hx : x.val u < 2^32) : 2^k ∣ x.val u := by
  have h : (lowBits x k).val u % 2^32 = 0 := test_true (facts _ (List.contains_iff_mem.mp ok))
  rw [low_val _ _ _ hx,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) hx)] at h
  exact Nat.dvd_of_mod_eq_zero h

inductive Order where
  | plain
  | lanes (a b k : Nat)
  | rows (a b : Nat)
  deriving Repr

/-- Split the grid into two digits. Optionally rebase both by launch
    constants, including immutable input words. The address must match
    exactly on every path to every access of this allocation. -/
structure Rect where
  order : Order
  divisor : Term
  start : Term
  bias : Term
  pitch : Term
  width : Term
  deriving Repr

def Rect.x (r : Rect) := match r.order with
  | .plain => major r.divisor
  | _ => first r.divisor r.start
def Rect.y (r : Rect) := match r.order with
  | .plain => minor r.divisor
  | _ => second r.divisor r.bias

def add := Term.bin .add32
def mul := Term.bin .mul32
def packedIndex (a b : Nat) (p x y : Term) :=
  add (sh (add (sh (add (mul (high x a) (high p b)) (high y b)) a) (lowBits x a)) b) (lowBits y b)

def Order.index (p w x y : Term) : Order → Term
  | .plain => add (mul (add (mul x p) y) w) tidTerm
  | .lanes a b k => packedIndex a b p (.low (add (sh x k) tidTerm)) y
  | .rows a b =>
    let base := add (mul x p) (.bin .sub32 y (lowBits y a))
    add (sh (add (add (mul base (high w b)) (sh (high tidTerm b) a)) (lowBits y a)) b)
      (lowBits tidTerm b)

def Rect.offset (r : Rect) :=
  Term.bin .wide (.low (r.order.index r.pitch r.width r.x r.y)) (.num 4)

def Order.rank (p w x y t : Nat) : Order → Nat
  | .plain => (x*p+y)*w+t
  | .lanes a b _ => tile (2^a) (2^b) p (x*w+t) y
  | .rows a b => tile (2^a) (2^b) w (x*p+y) t

def Order.valid (p w y : Nat) : Order → Prop
  | .plain => True
  | .lanes a b k => a ≤ 32 ∧ b ≤ 32 ∧ k ≤ 32 ∧ w = 2^k ∧ 2^a ∣ w ∧ 2^b ≤ p ∧ y/2^b < p/2^b
  | .rows a b => a ≤ 32 ∧ b ≤ 32 ∧ 2^a ∣ p ∧ 2^b ∣ w

theorem Order.unique {o : Order} {x y t x' y' t' p w : Nat}
    (ok : o.valid p w y) (ok' : o.valid p w y') (hy : y < p) (ht : t < w) (hy' : y' < p) (ht' : t' < w)
    (eq : o.rank p w x y t = o.rank p w x' y' t') : x = x' ∧ y = y' ∧ t = t' := by
  cases o with
  | plain =>
    obtain ⟨e,et⟩ := split_row ht ht' eq
    exact and_assoc.mp ⟨split_row hy hy' e,et⟩
  | lanes a b k =>
    obtain ⟨_,_,_,_,_,_,ly⟩ := ok
    obtain ⟨_,_,_,_,_,_,ly'⟩ := ok'
    obtain ⟨e,ey⟩ := tile_injective (Nat.two_pow_pos a) (Nat.two_pow_pos b) ly ly' eq
    obtain ⟨ex,et⟩ := split_row ht ht' e
    exact ⟨ex,ey,et⟩
  | rows a b =>
    obtain ⟨_,_,_,db⟩ := ok
    obtain ⟨e,et⟩ := tile_injective (Nat.two_pow_pos a) (Nat.two_pow_pos b)
      (div_lt (Nat.two_pow_pos b) db ht) (div_lt (Nat.two_pow_pos b) db ht') eq
    exact and_assoc.mp ⟨split_row hy hy' e,et⟩

theorem Order.bound {o : Order} {x y t p w : Nat}
    (ok : o.valid p w y) (hy : y < p) (ht : t < w) :
    o.rank p w x y t < (x+1)*p*w := by
  have row := join_lt (Nat.lt_succ_self x) hy
  cases o with
  | plain => exact join_lt row ht
  | lanes a b k =>
    obtain ⟨_,_,_,_,da,_,ly⟩ := ok
    rw [Nat.mul_right_comm]
    exact tile_lt (Nat.two_pow_pos a) (Nat.two_pow_pos b) (Nat.dvd_mul_left_of_dvd da _)
      (join_lt (Nat.lt_succ_self x) ht) ly
  | rows a b =>
    obtain ⟨_,_,da,db⟩ := ok
    exact tile_lt (Nat.two_pow_pos a) (Nat.two_pow_pos b) (Nat.dvd_mul_left_of_dvd da _) row
      (div_lt (Nat.two_pow_pos b) db ht)

theorem add_val (x y : Term) (u : Input) : (add x y).val u = (x.val u + y.val u) % 2^32 := rfl
theorem mul_val (x y : Term) (u : Input) : (mul x y).val u = (x.val u * y.val u) % 2^32 := rfl
theorem sh_val {k : Nat} (x : Term) (u : Input) (hk : k ≤ 32) :
    (sh x k).val u = (x.val u * 2^k) % 2^32 := by
  change (x.val u <<< min 32 k) % 2^32 = _
  rw [Nat.min_eq_right hk,Nat.shiftLeft_eq]
theorem sub_val {y : Term} {a : Nat} {u : Input} (hy : y.val u < 2^32) :
    (Term.bin .sub32 y (lowBits y a)).val u = y.val u - y.val u % 2^a := by
  change (y.val u % 2^32 + 2^32 - (lowBits y a).val u % 2^32) % 2^32 = _
  rw [low_val _ _ _ hy]
  have := Nat.mod_le (y.val u) (2^a)
  omega

theorem Order.index_val {o : Order} {u : Input} {x y p w : Term}
    (ok : o.valid (p.val u) (w.val u) (y.val u)) (py : y.val u < p.val u) (tw : tidTerm.val u < w.val u)
    (hp : p.val u < 2^32) (hw : w.val u < 2^32)
    (fit : (x.val u+1)*p.val u*w.val u ≤ 2^32) :
    (o.index p w x y).val u = o.rank (p.val u) (w.val u) (x.val u) (y.val u) (tidTerm.val u) := by
  have small := Nat.lt_of_lt_of_le (Order.bound ok py tw) fit
  rw [← Nat.mod_eq_of_lt small]
  have hy := Nat.lt_trans py hp
  have ht := Nat.lt_trans tw hw
  cases o with
  | plain => simp only [index,rank,add_val,mul_val,Nat.mod_mul_mod,Nat.mod_add_mod]
  | lanes a b k =>
    obtain ⟨ha,hb,hk,ew,_,pitch,_⟩ := ok
    let i := Term.low (add (sh x k) tidTerm)
    have hi : i.val u = x.val u * w.val u + tidTerm.val u := by
      have lt := join_lt (Nat.lt_succ_self (x.val u)) tw
      have le := Nat.mul_le_mul_right (w.val u)
        (Nat.le_mul_of_pos_right (x.val u+1) (Nat.lt_of_lt_of_le (Nat.two_pow_pos b) pitch))
      change (add (sh x k) tidTerm).val u % 2^32 = _
      rw [add_val,sh_val _ _ hk,← ew,Nat.mod_add_mod,Nat.mod_mod,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt (Nat.le_trans le fit))]
    have wi : i.val u < 2^32 := word_sound _ (x := i) rfl
    change (packedIndex a b p i y).val u = _
    simp only [packedIndex,rank,tile,add_val,mul_val,sh_val _ _ ha,sh_val _ _ hb,
      high_val wi ha,high_val hp hb,high_val hy hb,low_val i a u wi,low_val y b u hy,hi,
      Nat.mod_mul_mod,Nat.mod_add_mod]
  | rows a b =>
    obtain ⟨ha,hb,da,_⟩ := ok
    simp only [index,rank,tile_block (Nat.dvd_mul_left_of_dvd da (x.val u)),add_val,mul_val,
      sub_val hy,sh_val _ _ ha,sh_val _ _ hb,high_val hw hb,high_val ht hb,
      low_val y a u hy,low_val tidTerm b u ht,Nat.mod_mul_mod,Nat.mod_add_mod,Nat.add_mod_mod]

/-- Extract candidate dimensions only. Equality against the entire term
    below checks all repeated operands, masks, shifts and word truncations. -/
def parse : Term → Option Rect
  | .bin .wide (.low (.bin .add32 (.bin .mul32
      (.bin .add32 (.bin .mul32 (.low (.bin .div32 _ p)) pitch) _) w) _)) _ =>
    some ⟨.plain,p,.num 0,.num 0,pitch,w⟩
  | .bin .wide (.low (.bin .add32 (.bin .shl
      (.bin .add32 (.bin .shl (.bin .add32
        (.bin .mul32 (.bin .shr (.low (.bin .add32
          (.bin .shl (.bin .sub32 _ start) (.num k)) _)) (.num a)) (.bin .shr pitch _))
        (.bin .shr (.low (.bin .add32 bias (.low (.bin .div32 _ p)))) _)) _) _)
      (.num b)) _)) _ =>
    some ⟨.lanes a b k,p,start,bias,pitch,.num (2^(min 32 k))⟩
  | .bin .wide (.low (.bin .add32 (.bin .shl
      (.bin .add32 (.bin .add32 (.bin .mul32 (.bin .add32
        (.bin .mul32 (.bin .sub32 _ start) pitch)
        (.bin .sub32 (.low (.bin .add32 bias (.low (.bin .div32 _ p)))) _))
        (.bin .shr w _)) (.bin .shl _ (.num a))) _) (.num b)) _)) _ =>
    some ⟨.rows a b,p,start,bias,pitch,w⟩
  | _ => none

def Order.check (path : Path) (threads : Nat) (p w y : Term) : Order → Bool
  | .plain => path.contains (.bin .lt tidTerm w)
  | .lanes a b k => a ≤ 32 && b ≤ 32 && k ≤ 32 && w == .num (2^k) && threads ≤ 2^k &&
      decide (2^a ∣ 2^k) && path.contains (.bin .lt (.num (2^b-1)) p) &&
      (aligned path p b || path.contains (.bin .lt (.low (high y b)) (.low (high p b))))
  | .rows a b => a ≤ 32 && b ≤ 32 && aligned path p a && aligned path w b &&
      path.contains (.bin .lt tidTerm w)

theorem Order.check_sound {u path threads p w y o} (facts : Holds u path)
    (tid : u.tid < threads) (ok : Order.check path threads p w y o) (py : y.val u < p.val u)
    (hp : p.val u < 2^32) (hw : w.val u < 2^32) :
    o.valid (p.val u) (w.val u) (y.val u) ∧ tidTerm.val u < w.val u := by
  cases o <;> simp only [check,valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.contains_iff_mem] at ok ⊢
  · exact ⟨trivial,test_true (facts _ ok)⟩
  · rename_i a b k
    obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hk⟩,rfl⟩,size⟩,da⟩,minp⟩,guarded⟩ := ok
    have minp : 2^b-1 < p.val u := test_true (facts _ minp)
    refine ⟨⟨ha,hb,hk,rfl,da,by omega,?_⟩,
      Nat.lt_of_le_of_lt (Nat.mod_le ..) (Nat.lt_of_lt_of_le tid size)⟩
    rcases Bool.or_eq_true_iff.mp guarded with al|lt
    · exact div_lt (Nat.two_pow_pos b) (aligned_sound facts al hp) py
    · have h : (high y b).val u % 2^32 < (high p b).val u % 2^32 :=
        test_true (facts _ (List.contains_iff_mem.mp lt))
      have hy := Nat.lt_trans py hp
      rw [high_val hy hb,high_val hp hb,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) hy),
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) hp)] at h
      exact h
  · obtain ⟨⟨⟨⟨ha,hb⟩,a⟩,b⟩,lt⟩ := ok
    exact ⟨⟨ha,hb,aligned_sound facts a hp,aligned_sound facts b hw⟩,test_true (facts _ lt)⟩

def Rect.check (r : Rect) (threads : Nat) (s : Site) :=
  r.order.check s.path threads r.pitch r.width r.y && s.width == 4 && s.offset == r.offset &&
    r.divisor.const && r.start.const && r.bias.const && r.pitch.const && r.width.const &&
    word r.pitch && word r.width && s.path.contains (.bin .lt r.y r.pitch) &&
    fits s.path (narrow r.x) r.pitch r.width

structure Rect.Owns (r : Rect) (u : Input) (s : Site) : Prop where
  divisor : r.divisor.const
  start : r.start.const
  bias : r.bias.const
  pitch : r.pitch.const
  width : r.width.const
  valid : r.order.valid (r.pitch.val u) (r.width.val u) (r.y.val u)
  inside : r.y.val u < r.pitch.val u
  lane : tidTerm.val u < r.width.val u
  size : s.width = 4
  rank : s.offset.val u =
    r.order.rank (r.pitch.val u) (r.width.val u) (r.x.val u) (r.y.val u) (tidTerm.val u) * 4

theorem Rect.check_sound {r : Rect} {s threads u} (ok : r.check threads s)
    (facts : Holds u s.path) (tid : u.tid < threads) : r.Owns u s := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨order,size⟩,off⟩,d⟩,start⟩,bias⟩,p⟩,w⟩,pw⟩,ww⟩,py⟩,fit⟩ := ok
  have hp := word_sound u pw
  have hw := word_sound u ww
  have py : r.y.val u < r.pitch.val u := test_true (facts _ py)
  obtain ⟨valid,tw⟩ := Order.check_sound facts tid order py hp hw
  refine ⟨d,start,bias,p,w,valid,py,tw,size,?_⟩
  have fit := fits_sound facts fit
  have small : r.x.val u < 2^32 := by
    unfold x; split
    · exact word_sound _ rfl
    · simp only [first,Term.val,Term.eval,Bin.eval]; omega
  rw [narrow_val,Nat.mod_eq_of_lt small] at fit
  rw [off]
  change (r.order.index r.pitch r.width r.x r.y).val u % 2^32 % 2^32 * 4 = _
  rw [Order.index_val valid py tw hp hw fit,Nat.mod_mod,Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le (Order.bound valid py tw) fit)]

theorem Rect.unique {r : Rect} {u v : Input} {s t : Site} (hs : r.Owns u s) (ht : r.Owns v t)
    (same : u.launch = v.launch) (gu : u.cta < 2^32) (gv : v.cta < 2^32)
    (tu : u.tid < 2^32) (tv : v.tid < 2^32) (ne : (u.cta,u.tid) ≠ (v.cta,v.tid)) :
    Core.RaceFree.Apart (s.offset.val u) s.width (t.offset.val v) t.width := by
  unfold Core.RaceFree.Apart
  rw [hs.rank,ht.rank,hs.size,ht.size]
  have valid := ht.valid
  have py := ht.inside
  have tw := ht.lane
  rw [← const_val hs.pitch same] at valid py ⊢
  rw [← const_val hs.width same] at valid tw ⊢
  suffices r.order.rank (r.pitch.val u) (r.width.val u) (r.x.val u) (r.y.val u) (tidTerm.val u) ≠
      r.order.rank (r.pitch.val u) (r.width.val u) (r.x.val v) (r.y.val v) (tidTerm.val v) by omega
  intro eq
  obtain ⟨x,y,lane⟩ := Order.unique hs.valid valid hs.inside hs.lane py tw eq
  apply ne
  refine Prod.ext ?_ (by simpa [tidTerm,Term.val,Term.eval,Nat.mod_eq_of_lt tu,Nat.mod_eq_of_lt tv] using lane)
  unfold Rect.x at x
  unfold Rect.y at y
  cases ho : r.order <;> rw [ho] at x y
  · exact group_unique same hs.divisor gu gv x y
  all_goals exact digits_unique same hs.divisor hs.start hs.bias gu gv x y

def check (threads : Nat) (g : List Site) :=
  (g.head?.bind (parse ·.offset)).any fun r => g.all (r.check threads)

end Packed

/-- In the coherent pass, shared epochs still use the ordinary static
    proof. A global group must have one checked layout for all paths and
    accesses, or be independently disjoint for arbitrary data. -/
def coherentGroup (m : PtxModule) (p : PtxPolicy) (sp : AccessSpace) (g : List Site) : Bool :=
  linear ⟨atCompile,2^31,m.threads⟩ p g sp.localOnly ||
    (!sp.localOnly && (Packed.check m.threads g ||
      (m.threads == 256 && (g.head?.bind (Strip.parse ·.offset)).any fun info =>
        g.all (Strip.check info.1))))

theorem coherentGroup_sound {m p sp g u v} {s t : Site} (ok : coherentGroup m p sp g)
    (ms : s ∈ g) (mt : t ∈ g) (su : Shape.sound ⟨atCompile,2^31,m.threads⟩ u)
    (sv : Shape.sound ⟨atCompile,2^31,m.threads⟩ v) (launch : u.launch = v.launch)
    (hs : Holds u s.path) (ht : Holds v t.path) (ne : (u.cta,u.tid) ≠ (v.cta,v.tid))
    (cta : sp.localOnly → u.cta = v.cta) (conflict : s.kind.conflicts t.kind)
    (sw : 0 < s.width) (tw : 0 < t.width) :
    Core.RaceFree.Apart (s.offset.val u) s.width (t.offset.val v) t.width := by
  rcases Bool.or_eq_true_iff.mp ok with lin|ok
  · exact linear_sound lin ms mt su sv launch hs ht ne cta conflict sw tw
  have gu : u.cta < 2^31 := su.cta
  have gv : v.cta < 2^31 := sv.cta
  have tu : u.tid < m.threads := su.tid
  have tv : v.tid < m.threads := sv.tid
  have size : m.threads ≤ 2^31 := su.lanes
  simp only [Packed.check,Bool.and_eq_true,Bool.or_eq_true,Option.any_eq_true,List.all_eq_true,
    beq_iff_eq] at ok
  rcases ok.2 with ⟨r,_,all⟩|⟨eq,⟨r,k⟩,_,all⟩
  · exact Packed.Rect.unique (Packed.Rect.check_sound (all s ms) hs tu)
      (Packed.Rect.check_sound (all t mt) ht tv) launch (by omega) (by omega) (by omega) (by omega) ne
  · obtain ⟨ws,_,os⟩ := Strip.check_sound (all s ms) hs (by omega)
    obtain ⟨wt,_,ot⟩ := Strip.check_sound (all t mt) ht (by omega)
    rw [ws,wt]
    exact Strip.unique os ot launch (by omega) (by omega) (by omega) (by omega) ne

/-- A strictly static pass under coherent immutable reads. -/
def stripProof (m : PtxModule) (p : PtxPolicy) : Bool :=
  m.threads ≤ 1024 && m.code.toList.all (fun i => !(i matches .atom ..)) &&
  (runCheck m p true false).toOption.any fun rep =>
    rep.back.isEmpty && rep.out.isSome &&
      Core.RaceFree.groups Site.space Site.kind (coherentGroup m p) rep.sites

def certify (m : PtxModule) (p : PtxPolicy) : Bool :=
  (explore m p).any fun rep => rep.out.isSome && ((raceIssue m p (summarize rep.sites)).isNone || stripProof m p)

/-- Scope of the non-atomic access proof for a certified module. The
    ordinary tiers retain the traversal's own immutable-read contract. -/
inductive RaceScope where
  | allGrids | allGridsCoherent | nonWrappingGrids | bounded3Cta | witnessOnly
  deriving BEq, Repr

def raceScope (m : PtxModule) (p : PtxPolicy) : RaceScope :=
  if raceStatic m p (2^31) then .allGrids
  else if stripProof m p then .allGridsCoherent
  else if raceStatic m p (nonWrappingGrid m) then .nonWrappingGrids
  else if raceStatic m p 3 then .bounded3Cta
  else .witnessOnly

/-- Atomic events remain distinct from the ordinary race log. -/
def certifyLaunch (m : PtxModule) (p : PtxPolicy) (a : Launch) : Bool :=
  launchOK p a &&
  (m.shared.all fun (name,size) => a.sharedBase name % 16 == 0 && a.sharedBase name + size < 2^64) &&
  (m.code.toList.all fun i => !(i matches .atom ..)) &&
  (explore m p).any fun rep =>
    -- PTL1 carries no immutable image. Keep its arbitrary-oracle contract.
    let sites := summarize rep.sites
    !needsCoherence m p && rep.out.isSome && (raceIssue m p sites).isNone && raceOn m p a sites

def certifyText (text : String) (p : PtxPolicy) : Option PtxModule := do
  let m ← decodePtx text
  guard (certify m p)
  return m

theorem certifyText_sound {text p m} (ok : certifyText text p = some m) :
    renderPtx m = text ∧ certify m p = true := by
  simp [certifyText,guard,Option.bind_eq_some_iff] at ok
  grind [decode_exact]

end MallowCert.Ptx
