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
           guardLen := 0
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
  have hspa : (a.region r stride).span = (a.region r stride).len := by
    simp [Region.span, Window.region]
  have hspb : (b.region r stride).span = (b.region r stride).len := by
    simp [Region.span, Window.region]
  rw [hspa, hspb]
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

end MallowCert
