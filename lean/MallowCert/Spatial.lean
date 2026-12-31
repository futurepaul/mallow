import MallowCert.Policy

namespace MallowCert

/-- Element bounds are half-open. Offsets in the machine memory model are bytes. -/
structure Window where
  lo : Nat
  hi : Nat

def Window.valid (w : Window) (n : Nat) := w.lo ≤ w.hi ∧ w.hi ≤ n

def Window.disjoint (a b : Window) := a.hi ≤ b.lo ∨ b.hi ≤ a.lo

def Window.region (w : Window) (r : Region) (stride : Nat) : Region :=
  { r with base := BitVec.ofNat 64 (r.base.toNat + w.lo * stride)
           len := (w.hi - w.lo) * stride
           bytes := fun k => r.bytes (w.lo * stride + k) }

/-- A nonempty child also has a representable base if the parent's
    exclusive upper endpoint is exactly 2^64. -/
theorem Window.inside_nonempty {w : Window} {n stride} {r : Region}
    (hw : w.valid n) (size : r.len = n * stride) (nowrap : r.base.toNat + r.len ≤ 2^64)
    (pos : 0 < (w.region r stride).len) :
    (w.region r stride).base.toNat = r.base.toNat + w.lo * stride ∧
    (w.region r stride).base.toNat + (w.region r stride).len = r.base.toNat + w.hi * stride ∧
    r.base.toNat + w.hi * stride ≤ r.base.toNat + r.len := by
  have h := Nat.mul_le_mul_right stride hw.2
  simp only [region, BitVec.toNat_ofNat, Nat.sub_mul] at pos ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem Window.inside {w : Window} {n stride} {r : Region}
    (hw : w.valid n) (size : r.len = n * stride) (nowrap : r.base.toNat + r.len < 2^64) :
    (w.region r stride).base.toNat = r.base.toNat + w.lo * stride ∧
    (w.region r stride).base.toNat + (w.region r stride).len = r.base.toNat + w.hi * stride ∧
    r.base.toNat + w.hi * stride ≤ r.base.toNat + r.len := by
  have l := Nat.mul_le_mul_right stride hw.1
  have h := Nat.mul_le_mul_right stride hw.2
  simp only [region, BitVec.toNat_ofNat, Nat.sub_mul]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem Window.before {a b : Window} {n stride} {r : Region}
    (size : r.len = n * stride) (nowrap : r.base.toNat + r.len ≤ 2^64)
    (sa : a.valid n) (sb : b.valid n) (ord : a.hi ≤ b.lo)
    (pa : 0 < (a.region r stride).len) (pb : 0 < (b.region r stride).len) :
    (a.region r stride).base.toNat + (a.region r stride).len ≤ (b.region r stride).base.toNat := by
  rw [(inside_nonempty sa size nowrap pa).2.1, (inside_nonempty sb size nowrap pb).1]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right stride ord) _

/-- Zero-length borrows do not enter the physical map. Region.separated
    requires unique writable bases even when one of the lengths is zero. -/
theorem Window.separated {a b : Window} {n stride} {r : Region}
    (size : r.len = n * stride) (nowrap : r.base.toNat + r.len ≤ 2^64)
    (sa : a.valid n) (sb : b.valid n) (ord : a.disjoint b)
    (pa : 0 < (a.region r stride).len) (pb : 0 < (b.region r stride).len) :
    (a.region r stride).separated (b.region r stride) := by
  intro _
  rcases ord with h | h
  · have hb := before size nowrap sa sb h pa pb
    exact ⟨fun eq => by rw [eq] at hb; omega, fun _ _ => .inl hb⟩
  · have hb := before size nowrap sb sa h pb pa
    exact ⟨fun eq => by rw [eq] at hb; omega, fun _ _ => .inr hb⟩

theorem Window.pair_wf {a b : Window} {n stride} {r : Region}
    (size : r.len = n * stride) (nowrap : r.base.toNat + r.len ≤ 2^64)
    (sa : a.valid n) (sb : b.valid n) (ord : a.disjoint b)
    (pa : 0 < (a.region r stride).len) (pb : 0 < (b.region r stride).len) :
    MemWF 2 [] ⟨fun i => if i = 0 then some (a.region r stride)
      else if i = 1 then some (b.region r stride) else none, 0⟩ := by
  refine ⟨?_, by simp⟩
  intro i j x y hi hj ne fi fj
  rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simp at fi fj; subst x; subst y
  · exact separated size nowrap sa sb ord pa pb
  · exact separated size nowrap sb sa (Or.symm ord) pb pa

def chunkCount (n width : Nat) := n / width + if n % width = 0 then 0 else 1

theorem chunkCount_spec {n width i : Nat} (hw : 0 < width) :
    i < chunkCount n width ↔ i * width < n := by
  have eq := Nat.div_add_mod n width
  rw [Nat.mul_comm] at eq
  have bound := Nat.lt_mul_div_succ n hw
  rw [Nat.mul_comm] at bound
  by_cases lt : i < n / width
  · have := Nat.mul_lt_mul_of_pos_right lt hw
    unfold chunkCount
    omega
  by_cases gt : n / width < i
  · have : (n / width + 1) * width ≤ i * width := Nat.mul_le_mul_right width gt
    unfold chunkCount
    split <;> omega
  have same : i = n / width := by omega
  subst i
  unfold chunkCount
  split <;> omega

theorem chunkCount_le {n width : Nat} (hw : 0 < width) : chunkCount n width ≤ n := by
  apply Nat.le_of_not_gt
  intro lt
  have := (chunkCount_spec hw).mp lt
  exact Nat.not_lt_of_ge (Nat.le_mul_of_pos_right n hw) this

def Window.chunk (n width i : Nat) : Window := ⟨i * width, min n ((i+1) * width)⟩

theorem Window.scratch_slot {n width cap i} (space : chunkCount n width ≤ cap)
    (live : i < chunkCount n width) : chunk cap 1 i = ⟨i, i+1⟩ := by
  simp [chunk, Nat.min_eq_right (show i + 1 ≤ cap by omega)]

theorem Window.chunk_valid {n width i} (h : i * width < n) :
    (chunk n width i).valid n := by
  simp only [chunk, valid, Nat.add_mul, Nat.one_mul]
  omega

theorem Window.chunk_disjoint (n width : Nat) {i j : Nat} (ne : i ≠ j) :
    (chunk n width i).disjoint (chunk n width j) := by
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact .inl (Nat.le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_right width lt))
  · exact .inr (Nat.le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_right width gt))

def Window.partition (r : Region) (n width stride : Nat) : Mem :=
  ⟨fun i => if i * width < n then some ((chunk n width i).region r stride) else none, 0⟩

theorem Window.partition_wf {n width stride} {r : Region}
    (size : r.len = n * stride) (nowrap : r.base.toNat + r.len ≤ 2^64)
    (hw : 0 < width) (hs : 0 < stride) (count : Nat) :
    MemWF count [] (partition r n width stride) := by
  refine ⟨?_, by simp⟩
  intro i j x y _ _ ne fi fj
  simp only [partition] at fi fj
  split at fi <;> try contradiction
  split at fj <;> try contradiction
  cases fi
  cases fj
  apply separated size nowrap (chunk_valid (by assumption)) (chunk_valid (by assumption)) (chunk_disjoint _ _ ne)
  all_goals
    apply Nat.mul_pos _ hs
    simp only [chunk, Nat.add_mul, Nat.one_mul]
    exact Nat.sub_pos_of_lt (Nat.lt_min.mpr ⟨by assumption, Nat.lt_add_of_pos_right hw⟩)

def Window.patch (w : Window) (stride : Nat) (data old : Nat → UInt8) (k : Nat) : UInt8 :=
  if w.lo * stride ≤ k ∧ k < w.hi * stride then data (k - w.lo * stride) else old k

theorem Window.write_exact {w : Window} {stride k : Nat} (data old : Nat → UInt8)
    (hk : k < (w.hi - w.lo) * stride) :
    w.patch stride data old (w.lo * stride + k) = data k := by
  rw [Nat.sub_mul] at hk
  unfold patch
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem Window.write_frame {w : Window} {stride k : Nat} (data old : Nat → UInt8)
    (hk : k < w.lo * stride ∨ w.hi * stride ≤ k) : w.patch stride data old k = old k :=
  ite_eq_right (by omega)

theorem Window.patch_wf {m : Mem} {rid r count gs} (wf : MemWF count gs m)
    (hr : m.regions rid = some r) (plain : r.fields = [])
    (w : Window) (stride : Nat) (data : Nat → UInt8) :
    MemWF count gs { m with regions := fun i => if i = rid then some { r with bytes := w.patch stride data r.bytes } else m.regions i } := by
  refine MemEffect.wf ?_ wf
  intro i
  by_cases eq : i = rid
  · subst i
    simp only [hr, ↓reduceIte]
    exact ⟨_, _, rfl, by simp [plain]⟩
  · simp only [eq, ↓reduceIte]
    exact RegionEffect.refl _

theorem Window.patch_commute {a b : Window} (ord : a.disjoint b)
    (stride : Nat) (x y old : Nat → UInt8) :
    a.patch stride x (b.patch stride y old) = b.patch stride y (a.patch stride x old) := by
  funext k
  unfold patch
  have dis : a.hi * stride ≤ b.lo * stride ∨ b.hi * stride ≤ a.lo * stride :=
    ord.imp (Nat.mul_le_mul_right _) (Nat.mul_le_mul_right _)
  split <;> split <;> first | rfl | omega

/-- Each step may read and update both its own chunk and its scratch slot.
    Immutable captures are fixed parameters of the deterministic update.
    Bank false is the output and bank true is optional scratch (width 1). -/
abbrev Banks := Bool → Nat → UInt8
structure ChunkEvent where
  worker : Nat
  update : Banks → Banks

def Window.read (w : Window) (stride : Nat) (bytes : Nat → UInt8) (k : Nat) :=
  if w.lo * stride + k < w.hi * stride then bytes (w.lo * stride + k) else 0

theorem Window.read_other {a b : Window} (ord : a.disjoint b) (stride : Nat)
    (data old : Nat → UInt8) :
    a.read stride (b.patch stride data old) = a.read stride old := by
  have dis : a.hi * stride ≤ b.lo * stride ∨ b.hi * stride ≤ a.lo * stride :=
    ord.imp (Nat.mul_le_mul_right _) (Nat.mul_le_mul_right _)
  funext k
  unfold read
  split
  · exact write_frame data old (by omega)
  · rfl

structure Partition where
  len : Bool → Nat
  width : Bool → Nat
  stride : Bool → Nat

def Partition.window (p : Partition) (i : Nat) (b : Bool) :=
  Window.chunk (p.len b) (p.width b) i

def Partition.read (p : Partition) (i : Nat) (old : Banks) : Banks :=
  fun b => (p.window i b).read (p.stride b) (old b)

def ChunkEvent.apply (e : ChunkEvent) (p : Partition) (old : Banks) : Banks :=
  fun b => (p.window e.worker b).patch (p.stride b) (e.update (p.read e.worker old) b) (old b)

theorem Partition.unaffected {i : Nat} {e : ChunkEvent} (ne : i ≠ e.worker)
    (p : Partition) (old : Banks) : p.read i (e.apply p old) = p.read i old := by
  funext b
  exact Window.read_other (Window.chunk_disjoint _ _ ne) _ _ _

theorem ChunkEvent.commute {a b : ChunkEvent} (ne : a.worker ≠ b.worker) (p : Partition)
    (old : Banks) : b.apply p (a.apply p old) = a.apply p (b.apply p old) := by
  funext k
  change (p.window b.worker k).patch _ (b.update _ k) _ =
    (p.window a.worker k).patch _ (a.update _ k) _
  rw [Partition.unaffected ne.symm, Partition.unaffected ne]
  exact Window.patch_commute (Window.chunk_disjoint _ _ ne.symm) _ _ _ _

inductive Interleaves : List ChunkEvent → List ChunkEvent → Prop
  | refl (xs) : Interleaves xs xs
  | head (e) {xs ys} : Interleaves xs ys → Interleaves (e::xs) (e::ys)
  | swap (a b : ChunkEvent) (xs) : a.worker ≠ b.worker → Interleaves (a::b::xs) (b::a::xs)
  | trans {xs ys zs} : Interleaves xs ys → Interleaves ys zs → Interleaves xs zs

def runChunks (p : Partition) (xs : List ChunkEvent) (bytes : Banks) :=
  xs.foldl (fun old e => e.apply p old) bytes

theorem interleaving_deterministic {xs ys} (h : Interleaves xs ys)
    (p : Partition) (bytes : Banks) :
    runChunks p xs bytes = runChunks p ys bytes := by
  induction h generalizing bytes with
  | refl => rfl
  | head _ _ ih => exact ih _
  | swap a b xs ne =>
    simp only [runChunks, List.foldl_cons]
    rw [ChunkEvent.commute ne]
  | trans _ _ ih jh => exact (ih bytes).trans (jh bytes)

/-- Bytes outside the supplied parent extent are unchanged for any
    schedule, including a shortened last chunk. -/
theorem runChunks_frame (p : Partition) (xs : List ChunkEvent) (start : Banks)
    (bank : Bool) (k : Nat) (out : p.len bank * p.stride bank ≤ k) :
    runChunks p xs start bank k = start bank k := by
  induction xs generalizing start with
  | nil => rfl
  | cons e rest ih =>
    change runChunks p rest (e.apply p start) bank k = start bank k
    rw [ih]
    exact Window.write_frame _ _ (Or.inr (Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) out))

/-- Any prefix of a schedule preserves the parent memory layout, including
    all global and foreign regions. Only the parent's bytes may change. -/
theorem runChunks_wf {m : Mem} {rid r count gs} (wf : MemWF count gs m)
    (hr : m.regions rid = some r) (plain : r.fields = [])
    (p : Partition) (xs : List ChunkEvent) (start : Banks) (bank : Bool) :
    MemWF count gs { m with regions := fun i => if i = rid then some { r with bytes := runChunks p xs start bank } else m.regions i } := by
  refine MemEffect.wf ?_ wf
  intro i
  by_cases eq : i = rid
  · subst i
    simp only [hr, ↓reduceIte]
    exact ⟨_, _, rfl, by simp [plain]⟩
  · simp only [eq, ↓reduceIte]
    exact RegionEffect.refl _

/-- The executor supplies a fresh stack and the advertised ABI for each
    worker. Its scheduling order is irrelevant to each individual safety proof. -/
theorem certified_workers {p : PublicPolicy} {m : ProgramModule}
    (ok : checkModuleWithPolicy p m = true) {x : ExportPolicy} (hx : x ∈ p.exports)
    (n width : Nat) (states : Nat → MachineState) (words : Nat → ValId → BitVec 64) :
    ∃ b ∈ m.procs, b.name = x.name ∧ ∀ i, i < chunkCount n width →
      PolicyEntry p x b.cert.maxRid (states i) (words i) →
      ∀ fuel, callStackSafe m b (states i) fuel { cur := b, active := states i } := by
  obtain ⟨b, hb, _, name, _, _, _, safe⟩ := (checkModuleWithPolicy_sound ok).2.2.2.2 x hx
  exact ⟨b, hb, name, fun i _ entry => (safe _ _ entry).1⟩


/-- The two arithmetic obligations are unconditional. Physical partitioning
    uses the parent extent and the usual ABI no-wrap guarantee. Worker entry
    states and the host's obligation to run and join them are separate. -/
structure DispatchSafe (p : PublicPolicy) (m : ProgramModule) (worker : ExportPolicy)
    (n width : Nat) (scratch : Option Nat) : Prop where
  positive : 0 < width
  capacity : ∀ cap, scratch = some cap → chunkCount n width ≤ cap
  slot : ∀ cap, scratch = some cap → ∀ i, i < chunkCount n width →
    Window.chunk cap 1 i = ⟨i,i+1⟩
  disjoint : ∀ i j, i ≠ j → (Window.chunk n width i).disjoint (Window.chunk n width j)
  layout : ∀ r : Region, ∀ stride, r.len = n * stride → r.base.toNat + r.len ≤ 2^64 →
    0 < stride → MemWF (chunkCount n width) [] (Window.partition r n width stride)
  workers : ∀ (states : Nat → MachineState) (words : Nat → ValId → BitVec 64), ∃ b ∈ m.procs, b.name = worker.name ∧
    ∀ i, i < chunkCount n width → PolicyEntry p worker b.cert.maxRid (states i) (words i) →
    ∀ fuel, callStackSafe m b (states i) fuel {cur := b,active := states i}

theorem certified_dispatch {p m worker n width scratch}
    (ok : checkModuleWithPolicy p m = true) (hx : worker ∈ p.exports) (hw : 0 < width)
    (space : ∀ cap, scratch = some cap → chunkCount n width ≤ cap) :
    DispatchSafe p m worker n width scratch :=
  ⟨hw, space, fun cap h _ => Window.scratch_slot (space cap h),
    fun _ _ => Window.chunk_disjoint _ _, fun _ _ size nowrap stride =>
      Window.partition_wf size nowrap hw stride _, certified_workers ok hx n width⟩

end MallowCert
