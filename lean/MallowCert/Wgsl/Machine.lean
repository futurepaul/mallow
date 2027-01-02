import MallowCert.Wgsl.Mach
import MallowCert.Metal.Machine

/-! The shader sees the runtime array length of each storage binding,
    independent of the size of the backing GPUBuffer. A partial trailing
    element is never accessible. Workgroup storage is private to each group.
    ShaderText.Step includes the atomicCompareExchangeWeak retry transition. -/
namespace MallowCert.Wgsl
open Spirv

structure Dispatch where
  group : Nat
  bindingBytes : Nat → Nat
  words : Core.GpuScalar.Words
  regions : Core.Regions
  base : Nat → BitVec 64

def Dispatch.length (d : Dispatch) (p : Policy) (k : Nat) :=
  d.bindingBytes k / (p.buffers[k]?.getD default).stride

def Dispatch.launch (d : Dispatch) (p : Policy) : Launch :=
  ⟨d.group,d.length p,d.words,d.regions,d.base⟩

structure Conforms (p : Policy) (d : Dispatch) : Prop where
  group : d.group < 2^32
  scalars : Core.GpuScalar.Conforms p.scalars d.words (d.length p) d.regions
    (region false p.buffers.length) (d.base (region false p.buffers.length))
  storage : ∀ k b, p.buffers[k]? = some b →
    d.length p k < 2^32 ∧ d.length p b.atLeast ≤ d.length p k ∧
    Core.Grant d.regions (region false k) (d.base (region false k)) (d.bindingBytes k) b.writable
  arrays : ∀ k n, p.shared[k]? = some n →
    Core.Grant d.regions (region true k) (d.base (region true k)) (n*4) true

theorem arrayLength {p d k b} (v : Conforms p d) (hb : p.buffers[k]? = some b) (u) :
    (Term.len k).eval p (d.launch p) u = d.bindingBytes k / b.stride := by
  simp only [Term.eval,Dispatch.launch,Nat.mod_eq_of_lt (v.storage k b hb).1]
  simp [Dispatch.length,hb]

theorem Conforms.grants {p d} (v : Conforms p d) : Spirv.Conforms p (d.launch p) := by
  refine ⟨v.group,v.scalars,?_,v.arrays⟩
  intro k b hb
  obtain ⟨size,le,g⟩ := v.storage _ _ hb
  refine ⟨size,le,?_⟩
  have fit : d.length p k * b.stride ≤ d.bindingBytes k := by
    simp only [Dispatch.length,hb,Option.getD_some]
    exact Nat.div_mul_le_self ..
  simpa [Dispatch.launch] using g.part (off := 0) (k := d.length p k * b.stride)
    (write := b.writable) (by simpa using fit) id

def SafeShader (p : Policy) (m : Module) : Prop :=
  ∀ d, Conforms p d → ∀ inputs : Fin p.threads → Input, (∀ i, (inputs i).lane = i.val) →
    ∀ mem, ShaderText.SafeGroup p (d.launch p) (initial p (d.launch p) m.code inputs mem)

end MallowCert.Wgsl
