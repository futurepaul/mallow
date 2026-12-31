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

def Shape.pair (k : Shape) (n : Nat) (s t : Site) : Bool :=
  match s.cells k n,t.cells k n with
  | some a,some b =>
    k.disjoint s.path t.path a b || k.disjoint t.path s.path b a ||
      (a.form.part true == b.form.part true && k.disjoint s.path t.path a.vary b.vary)
  | _,_ => false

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

theorem pair_sound {k : Shape} {n u v} {s t : Site} (su : k.sound u) (sv : k.sound v)
    (launch : u.launch = v.launch) (hs : Holds u s.path)
    (ht : Holds v t.path) (ok : k.pair n s t) (ne : (u.cta,u.tid) ≠ (v.cta,v.tid))
    (sw : 0 < s.width) (tw : 0 < t.width) :
    s.offset.val u + s.width ≤ t.offset.val v ∨ t.offset.val v + t.width ≤ s.offset.val u := by
  unfold Shape.pair at ok
  split at ok <;> try contradiction
  rename_i a b ha hb
  obtain ⟨i,hi,_,ci⟩ := cells_sound su hs ha
  obtain ⟨j,hj,_,cj⟩ := cells_sound sv ht hb
  by_cases meet : s.offset.val u + s.width ≤ t.offset.val v ∨ t.offset.val v + t.width ≤ s.offset.val u
  · exact meet
  exfalso
  let x := max (s.offset.val u) (t.offset.val v)
  obtain ⟨p,ep,lp⟩ := ci x (by omega) (by omega)
  obtain ⟨q,eq,lq⟩ := cj x (by omega) (by omega)
  have same : (a.form.val u + p) % 2^32 = (b.form.val v + q) % 2^32 := by omega
  apply ne
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with (h | h) | ⟨fixed,h⟩
  · obtain ⟨e,f⟩ := disjoint_sound su sv hs ht h lp lq same
    rw [e,f]
  · obtain ⟨e,f⟩ := disjoint_sound sv su ht hs h lq lp same.symm
    rw [e,f]
  · have ea := dot_part u a.form
    have eb := dot_part v b.form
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

/-- Keep one site per address expression, with the facts common to all paths. -/
def join (s : Site) : List Site → List Site
  | [] => [s]
  | t :: ts =>
    if s.name == t.name && s.width == t.width && s.offset == t.offset then
      {t with path := t.path.filter s.path.contains} :: ts
    else t :: join s ts

theorem hits_weaken {s : Site} {u x w} (path : Path) (sub : ∀ t ∈ path, t ∈ s.path)
    (h : s.hits u x w) : ({s with path} : Site).hits u x w := by
  obtain ⟨hw,mem,wr,small,g,ρ,hp,rest⟩ := h
  exact ⟨hw,mem,wr,small,g,ρ,fun t ht => hp t (sub t ht),rest⟩

theorem join_hits {s : Site} {ts : List Site} {u x w} (h : s.hits u x w ∨ ∃ t ∈ ts, t.hits u x w) :
    ∃ t ∈ join s ts, t.hits u x w := by
  induction ts with
  | nil => exact ⟨s,by simp [join],h.resolve_right (by simp)⟩
  | cons t ts ih =>
    unfold join
    split
    · rename_i same
      simp only [Bool.and_eq_true,beq_iff_eq] at same
      obtain ⟨⟨en,ew⟩,eo⟩ := same
      rcases h with h | ⟨r,hr,h⟩
      · refine ⟨_,List.mem_cons_self,?_⟩
        obtain ⟨pc,name,offset,width,path⟩ := s
        dsimp only at en ew eo
        subst en ew eo
        exact hits_weaken (s := ⟨pc,t.name,t.offset,t.width,path⟩) _ (by simp) h
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨_,List.mem_cons_self,hits_weaken _ (by simp; exact fun _ h _ => h) h⟩
        · exact ⟨r,List.mem_cons_of_mem _ hr,h⟩
    · rcases h with h | ⟨r,hr,h⟩
      · obtain ⟨r,hr,h⟩ := ih (.inl h)
        exact ⟨r,List.mem_cons_of_mem _ hr,h⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨r,List.mem_cons_self,h⟩
        · obtain ⟨r,hr,h⟩ := ih (.inr ⟨r,hr,h⟩)
          exact ⟨r,List.mem_cons_of_mem _ hr,h⟩

def summarize (sites : List Site) : List Site := sites.foldr (fun s ts => join s.canonical ts) []

theorem summarize_hits {sites : List Site} {s u x w} (mem : s ∈ sites) (h : s.hits u x w) :
    ∃ t ∈ summarize sites, t.hits u x w := by
  induction sites with
  | nil => contradiction
  | cons r rs ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact join_hits (.inl (canonical_hits h))
    · exact join_hits (.inr (ih mem))

/-- The non-atomic global stores of the kernel, one entry per path. -/
def stores (m : PtxModule) (p : PtxPolicy) : List Site := ((explore m p).map Report.sites).getD []

/-- Buffers that are written at an address read from memory. Nothing is
    claimed about the stores into these. -/
def outside (raw : List Site) : List String := ((raw.filter Site.scattered).map Site.name).eraseDups

/-- The other stores, one entry per address. -/
def inside (raw : List Site) : List Site :=
  let out := outside raw
  (summarize raw).filter fun s => !out.contains s.name

def scattered (m : PtxModule) (p : PtxPolicy) : List String := outside (stores m p)
def tracked (m : PtxModule) (p : PtxPolicy) : List Site := inside (stores m p)

/-- Every pair of stores to one buffer, by the arithmetic of the indices. -/
def linear (k : Shape) (p : PtxPolicy) (g : List Site) : Bool :=
  g.all fun s => (p.buffers.find? (·.name == s.name)).any fun b => g.all fun t => k.pair b.stride s t

/-- Every pair of stores to one buffer, by listing one whole dispatch. -/
def listed (m : PtxModule) (a : Launch) (g : List Site) : Bool :=
  (extents a m.threads g).any apart

def raceOn (m : PtxModule) (p : PtxPolicy) (a : Launch) (sites : List Site) : Bool :=
  (sites.map Site.name).eraseDups.all fun n =>
    let g := sites.filter (·.name == n)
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

def scalesOf : Term → List String
  | .bin .mul32 x y => named x ++ named y ++ scalesOf x ++ scalesOf y
  | .low x => scalesOf x
  | .bin _ x y => scalesOf x ++ scalesOf y
  | .tri _ x y z => scalesOf x ++ scalesOf y ++ scalesOf z
  | _ => []
where named
  | .low (.scalar n) | .scalar n => [n]
  | _ => []

def place (count : Nat) : Nat → List BufferSpec → List Buffer
  | _,[] => []
  | base,b :: bs =>
    let b' : Buffer := ⟨b.name,base,count,b.stride,b.writable⟩
    b' :: place count ((base + b'.bytes + 15) / 16 * 16) bs

/-- Scalars that the path to a store compares with a literal. -/
def Site.pins (s : Site) : List (String × Nat) :=
  s.path.filterMap fun
    | .bin .eq (.low (.scalar n)) (.num k) => some (n,k)
    | _ => none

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
  (invocations a m.threads).any fun u => facts.all fun f => f.val u != 0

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
def freeLaunch (m : PtxModule) (p : PtxPolicy) (sites : List Site) (s : Site) : Option Launch :=
  let scales := (sites.flatMap fun s => scalesOf s.offset).eraseDups
  let shapes := (if readsGroup m then [3,2] else [1]).flatMap fun b =>
    [(b,2^28),(b,2*m.threads),(b,2*m.threads+3)]
  let values := if p.scalars.all (·.1 == .f32) then [(0,0)]
    else [(64,4096),(1024,4096),(4,1024),(2,1024),(1,1024),(16,16),(0,0)]
  shapes.findSome? fun (blocks,count) =>
    values.findSome? fun (small,large) =>
      let a := candidate p scales s.pins blocks count small large
      if launchOK p a && s.feasible m a && raceOn m p a sites then some a else none

/-- The first store without a race-free launch that reaches it. -/
def racy (m : PtxModule) (p : PtxPolicy) (sites : List Site) : Option Site :=
  if staticOn m p 3 sites then none
  else sites.find? fun s => !s.dead &&
    !(sites.any fun t => t.pc == s.pc && (freeLaunch m p sites t).isSome)

def certify (m : PtxModule) (p : PtxPolicy) : Bool :=
  (explore m p).any fun rep => rep.out.isSome && (racy m p (inside rep.sites)).isNone

def certifyText (text : String) (p : PtxPolicy) : Option PtxModule := do
  let m ← decodePtx text
  guard (certify m p)
  return m

theorem certifyText_sound {text p m} (ok : certifyText text p = some m) :
    renderPtx m = text ∧ certify m p = true := by
  simp [certifyText,guard,Option.bind_eq_some_iff] at ok
  grind [decode_exact]

end MallowCert.Ptx
