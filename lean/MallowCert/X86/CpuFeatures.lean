import MallowCert.Mach

/-! Feature requirements of the concrete x86 instruction stream, before
projection to safety instructions. The proofs establish propagation of the
classification below. The classification itself is an ISA table. -/
namespace MallowCert.X86.CpuFeatures

open Mach

abbrev FeatureMask := UInt32

-- dispatch.blood reserves bit 0 for MW_READY. MW_AVX512 bundles F and BW.
def featBaseline : FeatureMask := 0
def featAvx2 : FeatureMask := 2
def featAvx512 : FeatureMask := 4
def featFma : FeatureMask := 8
def featVl : FeatureMask := 16
def featPopcnt : FeatureMask := 32
def featCrc32 : FeatureMask := 64
def featBmi1 : FeatureMask := 128
def featLzcnt : FeatureMask := 256
def featVbmi : FeatureMask := 512
def featVbmi2 : FeatureMask := 1024

-- The C dispatcher gates both vector tiers on
-- AVX state and BMI2, and has no independent flags for these requirements.
def featBmi2 : FeatureMask := 2048
def featVnni : FeatureMask := 4096
def featAvx : FeatureMask := 8192
def featF16c : FeatureMask := 16384
def featSha : FeatureMask := 32768
def featAes : FeatureMask := 65536
def featPclmulqdq : FeatureMask := 131072

private def scalarFeatures : ScalarOp → FeatureMask
  | .crc32 => featCrc32
  | .popcnt => featPopcnt
  | .tzcnt => featBmi1
  | .lzcnt => featLzcnt
  | .bsf | .bsr => featBaseline

private def evex : Mach.VecWidth → FeatureMask
  | .w512 => featAvx512
  | .w128 | .w256 => featAvx512 ||| featVl

-- Like Object.vector, select EVEX for a high register in *any* position.
private def vector (d : VecOperand) (othersVex : Bool) (vexMask : FeatureMask) :=
  if d.vex && othersVex then vexMask else evex d.w

private def packedInt : Mach.VecWidth → FeatureMask
  | .w128 => featAvx
  | .w256 => featAvx2
  | .w512 => featAvx512

private def loadFeatures (d : VecOperand) : VecLoadOp → FeatureMask
  | .movd | .movq | .movss | .movsd => featBaseline
  | .vmovdqu8 | .vmovdqu32 | .vmovdqu64 | .vmovdqa32 | .vmovdqa64 => evex d.w
  | .vpmovzxbd | .vpmovzxbw | .vpmovsxbd | .vpmovsxbw => vector d true (packedInt d.w)
  | .vpbroadcastb | .vpbroadcastw | .vpbroadcastd | .vpbroadcastq
  | .vbroadcasti128 => vector d true featAvx2
  | .vcvtph2ps => vector d true (featAvx ||| featF16c)
  | .vmovdqa | .vmovdqu | .vmovd | .vmovq | .vmovss | .vmovsd | .vmovups | .vmovaps
  | .vbroadcastss | .vcvtdq2ps | .vcvtps2dq | .vsqrtps => vector d true featAvx

private def storeFeatures (s : VecOperand) : VecStoreOp → FeatureMask
  | .movd | .movq | .movss | .movsd => featBaseline
  | .vmovdqu8 | .vmovdqu32 | .vmovdqu64 | .vmovdqa32 | .vmovdqa64 | .vpmovdb => evex s.w
  | .vmovdqa | .vmovdqu | .vmovd | .vmovq | .vmovss | .vmovsd | .vmovups | .vmovaps =>
    vector s true featAvx

private def rrFeatures (d s : VecOperand) : VecRROp → FeatureMask
  | .vpmovdb => evex s.w
  | .vmovdqu8 | .vmovdqu32 | .vmovdqu64 | .vmovdqa32 | .vmovdqa64 => evex d.w
  | .vmovdqa | .vmovdqu | .vmovq | .vmovups | .vmovaps | .vptest
  | .vcvtdq2ps | .vcvtps2dq | .vsqrtps => vector d s.vex featAvx
  | .vcvtph2ps => vector d s.vex (featAvx ||| featF16c)
  | .vpbroadcastb | .vpbroadcastw | .vpbroadcastd | .vpbroadcastq | .vbroadcastss =>
    vector d s.vex featAvx2
  | .vpmovzxbd | .vpmovzxbw | .vpmovsxbd | .vpmovsxbw | .vpabsw | .vpabsb
  | .vpmovsxwd | .vpmovzxwd => vector d s.vex (packedInt d.w)

private def rrrFeatures (d : VecOperand) (othersVex : Bool) : VecRRROp → FeatureMask
  | .vpermb | .vpermi2b => evex d.w ||| featVbmi
  | .vpdpbusd => evex d.w ||| featVnni
  | .vpandd | .vpord | .vpxord => evex d.w
  -- Only VEX FMA requires the independent FMA bit. EVEX uses AVX-512F.
  | .vfmadd231ps => vector d othersVex (if d.w == .w256 then featFma ||| featAvx2 else featFma)
  | .vaesenc | .vaesenclast => featAvx ||| featAes
  | .vaddss | .vsubss | .vmulss | .vminss | .vmaxss | .vdivss | .vmovss | .vmovsd
  | .vaddps | .vsubps | .vmulps | .vminps | .vmaxps | .vdivps | .vaddpd =>
    vector d othersVex featAvx
  | .vpermd | .vpsllvd | .vpsravd | .vpsrlvd => vector d othersVex featAvx2
  | .vpand | .vpandn | .vpor | .vpxor | .vpcmpeqb | .vpcmpeqw | .vpcmpeqd | .vpcmpeqq
  | .vpaddb | .vpaddw | .vpaddd | .vpaddq | .vpsubb | .vpsubw | .vpsubd | .vpsubq
  | .vpmulld | .vpmaddubsw | .vpmaddwd | .vpsadbw | .vpshufb | .vpunpcklbw | .vpunpckhbw
  | .vpslld | .vpsrld | .vpsrad | .vpminub | .vpmaxub | .vpminsd | .vpmaxsd
  | .vpminsw | .vpmaxsw | .vpcmpgtw | .vpsignb | .vpackssdw | .vpacksswb
  | .vpsllw | .vpsrlw | .vpmullw | .vpackuswb | .vpcmpgtb | .vpcmpgtd
  | .vpunpcklwd | .vpunpckhwd | .vpunpckldq | .vpunpckhdq | .vpunpcklqdq | .vpunpckhqdq
  | .vpackusdw | .vpmulhrsw | .vpmulhuw | .vpmulhw | .vpmuludq | .vpavgb
  | .vpaddsw | .vpaddusb | .vpsubsw | .vpsubusb | .vpmaxsb | .vpminsb
  | .vpminuw | .vphaddd | .vpsignw | .vpsraw => vector d othersVex (packedInt d.w)

private def pureFeatures : VecPureOp → FeatureMask
  | .sse .. => featBaseline
  | .sha .. => featSha
  | .vzeroupper => featAvx
  | .rr op d s => rrFeatures d s op
  | .rrr op d l r => rrrFeatures d (l.vex && r.vex) op
  | .rri op d s _ =>
    match op with
    | .vextracti64x4 => evex s.w
    | .vextracti128 | .vpermq => featAvx2
    | .vaeskeygenassist => featAvx ||| featAes
    | .vpshufd | .vpslld | .vpsrld | .vpsrad | .vpsllw | .vpsrlw | .vpsraw
    | .vpshuflw | .vpslldq | .vpsrldq | .vpsrlq => vector d s.vex (packedInt d.w)
  | .rrri op d .. =>
    match op with
    | .vpalignr | .vpblendw => packedInt d.w
    | .vpblendd | .vperm2i128 | .vinserti128 => featAvx2
    | .vpclmulqdq => featAvx ||| featPclmulqdq
  | .vpblendvb d .. => packedInt d.w
  | .maskRR op d .. =>
    match op with
    | .vpcompressb | .vpexpandb => evex d.w ||| featVbmi2

/-- Exhaustive on MachInsn. Classify encodable forms, leaving operand
    validation to the machine checker. Call edges are handled separately. -/
def insnFeatures : MachInsn → FeatureMask
  | .nop | .trap | .ret | .fence .. | .prefetcht0 .. | .movReg .. | .movImm ..
  | .movzxReg .. | .movsxReg .. | .cmovReg .. | .xchg .. | .movzxMem .. | .movsxMem ..
  | .loadMem .. | .storeReg .. | .storeImm .. | .lea .. | .aluReg .. | .aluImm .. | .aluMem ..
  | .incDec .. | .unaryNot .. | .neg .. | .bswap .. | .rotateCL .. | .imulReg .. | .imulImm ..
  | .cqo .. | .divU .. | .divS .. | .mul .. | .cmpReg .. | .cmpImm .. | .cmpMem .. | .testReg ..
  | .jmp .. | .jcc .. | .jmpTable .. | .stackStore .. | .stackLoad .. | .stackArrLoad ..
  | .stackArrStore .. | .callerStackLoad .. | .stackZero .. | .adjRsp .. | .callSafe ..
  | .tailCallTable .. | .assertOrder .. | .ioSubmit .. | .ioReclaim .. | .setcc .. | .adcReg .. =>
    featBaseline
  | .scalarReg op .. | .scalarMem op .. => scalarFeatures op
  | .shlx .. | .bzhi .. | .shrx .. | .sarx .. => featBmi2
  | .kmovFromGpr .. | .kmovToGpr .. | .maskAlu .. => featAvx512
  | .vecLoadMasked _ v .. | .vecStoreMasked _ v .. | .vecToMask _ v | .vecCmpMask _ _ v _ =>
    evex v.w
  | .vecLoad op _ d _ => loadFeatures d op
  | .vecStore op _ s _ => storeFeatures s op
  | .gprToVec op .. =>
    match op with
    | .vmovd | .vmovq => featAvx
    | .movd | .movq | .cvtsi2ss | .cvtsi2sd => featBaseline
  | .vecToGpr op _ s .. =>
    match op with
    | .vmovd | .vmovq | .vmovmskpd | .vmovmskps => featAvx
    | .movd | .movq | .cvttss2si | .cvttsd2si => featBaseline
    | .vpmovmskb => packedInt s.w
  | .vecPure op => pureFeatures op
  | .vecPtestMem .. => featAvx
  | .vecAluMem op d l _ => rrrFeatures d l.vex op.rrr

/-! ### Call graph

Names are MWM1 symbol IDs (indices in the wire name array, not positions in
the procedure list). Only defined bodies contribute. Imported code needs its
own contract. Repeated definitions conservatively contribute all their bits. -/

structure Proc where
  name : UInt32
  body : List MachInsn

def callees : MachInsn → List UInt32
  | .callSafe id .. => [id]
  | .tailCallTable _ _ _ fallback targets .. => fallback :: targets.toList
  | _ => []

private def unionOf {α : Type} (xs : List α) (f : α → FeatureMask) : FeatureMask :=
  xs.foldl (fun acc x => acc ||| f x) 0

def procLocalFeatures (p : Proc) := unionOf p.body insnFeatures

structure Summary where
  name : UInt32
  bits : FeatureMask
  calls : List UInt32

def summarize (p : Proc) : Summary :=
  ⟨p.name, procLocalFeatures p, p.body.flatMap callees⟩

abbrev Table := List (UInt32 × FeatureMask)

def lookup (t : Table) (id : UInt32) : FeatureMask :=
  unionOf t fun row => if row.1 == id then row.2 else 0

/-- Materialize each round once, sharing the previous table at all calls. -/
def stepClosure (graph : List Summary) (prev : Table) : Table :=
  graph.map fun s => (s.name, s.bits ||| unionOf s.calls (lookup prev))

def rounds (graph : List Summary) : Nat → Table
  | 0 => []
  | n+1 => stepClosure graph (rounds graph n)

/-- Share the fixed point across all exported roots. -/
def moduleTable (ps : List Proc) : Table :=
  rounds (ps.map summarize) ps.length

def moduleFeatures (ps : List Proc) : UInt32 → FeatureMask :=
  lookup (moduleTable ps)

/-! ### Bit containment -/

def MaskSubset (a b : FeatureMask) : Prop := a &&& b = a

private theorem MaskSubset.refl (a : FeatureMask) : MaskSubset a a := UInt32.and_self

private theorem MaskSubset.trans {a b c : FeatureMask} (ab : MaskSubset a b) (bc : MaskSubset b c) : MaskSubset a c := by
  unfold MaskSubset at *
  calc
    a &&& c = (a &&& b) &&& c := congrArg (· &&& c) ab.symm
    _ = a := by rw [UInt32.and_assoc, bc, ab]

private theorem zero_sub (a : FeatureMask) : MaskSubset 0 a := UInt32.zero_and

private theorem sub_or_left (a b : FeatureMask) : MaskSubset a (a ||| b) := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp
  cases a.toBitVec.getLsbD i <;> simp

private theorem or_sub {a b c : FeatureMask} :
    MaskSubset (a ||| b) c ↔ MaskSubset a c ∧ MaskSubset b c := by
  constructor
  · intro h
    refine ⟨(sub_or_left a b).trans h, ?_⟩
    rw [UInt32.or_comm] at h
    exact (sub_or_left b a).trans h
  · rintro ⟨ha, hb⟩
    have dist : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) :=
      UInt32.toBitVec_inj.mp (BitVec.and_or_distrib_right)
    unfold MaskSubset at *
    rw [dist, ha, hb]

private theorem union_sub {α : Type} {xs : List α} {f : α → FeatureMask} {b : FeatureMask} :
    MaskSubset (unionOf xs f) b ↔ ∀ x ∈ xs, MaskSubset (f x) b := by
  have aux (acc : FeatureMask) :
      MaskSubset (xs.foldl (fun a x => a ||| f x) acc) b ↔ MaskSubset acc b ∧ ∀ x ∈ xs, MaskSubset (f x) b := by
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons, ih, or_sub, List.forall_mem_cons, and_assoc]
  simp only [unionOf, aux, zero_sub, true_and]

theorem procLocal_covers_insn {p : Proc} {i : MachInsn} (hi : i ∈ p.body) :
    insnFeatures i &&& procLocalFeatures p = insnFeatures i :=
  (union_sub.mp (MaskSubset.refl (unionOf p.body insnFeatures))) i hi

theorem baseline_proc_zero {p : Proc} (h : ∀ i ∈ p.body, insnFeatures i = 0) :
    procLocalFeatures p = 0 := by
  have hs : MaskSubset (procLocalFeatures p) 0 := union_sub.mpr fun i hi => by
    rw [h i hi]; exact zero_sub _
  exact hs.symm.trans UInt32.and_zero

private def mask (ps : List Proc) (n : Nat) := lookup (rounds (ps.map summarize) n)

private theorem step_sub {ps : List Proc} {n : Nat} {id : UInt32} {b : FeatureMask} :
    MaskSubset (mask ps (n+1) id) b ↔
      ∀ p ∈ ps, p.name = id → MaskSubset (procLocalFeatures p) b ∧
        ∀ q ∈ p.body.flatMap callees, MaskSubset (mask ps n q) b := by
  unfold mask
  rw [rounds, stepClosure, lookup, union_sub]
  simp only [List.forall_mem_map, summarize]
  constructor
  · intro h p hp he
    simpa [he, or_sub, union_sub] using h p hp
  · intro h p hp
    by_cases he : p.name = id
    · simpa [he, or_sub, union_sub] using h p hp he
    · simp [he, zero_sub]

private theorem previous_sub {ps : List Proc} {n : Nat} {id : UInt32} {b : FeatureMask}
    (h : MaskSubset (mask ps (n+1) id) b) : MaskSubset (mask ps n id) b := by
  induction n generalizing id with
  | zero => exact zero_sub _
  | succ n ih =>
    apply step_sub.mpr
    intro p hp he
    obtain ⟨hl, hc⟩ := step_sub.mp h p hp he
    exact ⟨hl, fun q hq => ih (hc q hq)⟩

/-- If a bound first fails in round n+1, some callee first failed it in
    round n. The distinct first-failure times give n+1 distinct symbols. -/
private theorem fresh_names {ps : List Proc} {n : Nat} {id : UInt32} {b : FeatureMask}
    (old : MaskSubset (mask ps n id) b) (new : ¬ MaskSubset (mask ps (n+1) id) b) :
    ∃ xs : List UInt32, xs.Nodup ∧ xs ⊆ ps.map Proc.name ∧ xs.length = n+1 ∧
      ∀ x ∈ xs, ¬ MaskSubset (mask ps (n+1) x) b := by
  induction n generalizing id with
  | zero =>
    have hm : id ∈ ps.map Proc.name := by
      apply Classical.byContradiction
      intro miss
      exact new (step_sub.mpr fun p hp he => False.elim (miss (List.mem_map.mpr ⟨p, hp, he⟩)))
    exact ⟨[id], by simp, by simpa using hm, rfl, by simpa using new⟩
  | succ n ih =>
    have edge : ∃ q, id ∈ ps.map Proc.name ∧ MaskSubset (mask ps n q) b ∧
        ¬ MaskSubset (mask ps (n+1) q) b := by
      apply Classical.byContradiction
      intro none
      apply new
      apply step_sub.mpr
      intro p hp he
      obtain ⟨hl, hc⟩ := step_sub.mp old p hp he
      refine ⟨hl, fun q hq => ?_⟩
      apply Classical.byContradiction
      intro bad
      exact none ⟨q, List.mem_map.mpr ⟨p, hp, he⟩, hc q hq, bad⟩
    obtain ⟨q, hm, hq, hbad⟩ := edge
    obtain ⟨xs, nd, sub, len, fails⟩ := ih hq hbad
    have fresh : id ∉ xs := fun hin => fails id hin old
    refine ⟨id :: xs, List.nodup_cons.mpr ⟨fresh, nd⟩, List.cons_subset.mpr ⟨hm, sub⟩,
      by simp [len], ?_⟩
    exact List.forall_mem_cons.mpr ⟨new, fun x hx h => fails x hx (previous_sub h)⟩

private theorem stable {ps : List Proc} (id : UInt32) :
    mask ps (ps.length+1) id = moduleFeatures ps id := by
  have le : MaskSubset (mask ps (ps.length+1) id) (mask ps ps.length id) := by
    apply Classical.byContradiction
    intro h
    obtain ⟨xs, nd, sub, len, _⟩ := fresh_names (MaskSubset.refl _) h
    have tooLong := nd.length_le_of_subset sub
    simp [len] at tooLong
    exact Nat.not_succ_le_self _ tooLong
  have ge := previous_sub (MaskSubset.refl (mask ps (ps.length+1) id))
  exact le.symm.trans ((UInt32.and_comm _ _).trans ge)

/-- The computed table is a fixed point, pointwise even for unknown IDs. -/
theorem closure_fixed (ps : List Proc) (id : UInt32) :
    lookup (stepClosure (ps.map summarize) (rounds (ps.map summarize) ps.length)) id =
      moduleFeatures ps id := stable id

private theorem covers_step {ps : List Proc} {p : Proc} (hp : p ∈ ps) :
    MaskSubset (procLocalFeatures p) (moduleFeatures ps p.name) ∧
    ∀ q ∈ p.body.flatMap callees, MaskSubset (moduleFeatures ps q) (moduleFeatures ps p.name) := by
  have h : MaskSubset (mask ps (ps.length+1) p.name) (moduleFeatures ps p.name) := by
    rw [stable]; exact MaskSubset.refl _
  exact step_sub.mp h p hp rfl

theorem closure_covers_local {ps : List Proc} {p : Proc} (hp : p ∈ ps) :
    procLocalFeatures p &&& moduleFeatures ps p.name = procLocalFeatures p :=
  (covers_step hp).1

def Calls (p : Proc) (q : UInt32) : Prop := ∃ i ∈ p.body, q ∈ callees i

theorem closure_covers_callee {ps : List Proc} {p : Proc} {q : UInt32}
    (hp : p ∈ ps) (hc : Calls p q) :
    moduleFeatures ps q &&& moduleFeatures ps p.name = moduleFeatures ps q :=
  (covers_step hp).2 q (List.mem_flatMap.mpr hc)

inductive Reachable (ps : List Proc) (root : UInt32) : UInt32 → Prop where
  | refl : Reachable ps root root
  | step {p : Proc} {q : UInt32} :
    Reachable ps root p.name → p ∈ ps → Calls p q → Reachable ps root q

private theorem path_sub {ps : List Proc} {root id : UInt32} (path : Reachable ps root id) :
    MaskSubset (moduleFeatures ps id) (moduleFeatures ps root) := by
  induction path with
  | refl => exact MaskSubset.refl _
  | step _ hp hc ih => exact MaskSubset.trans (closure_covers_callee hp hc) ih

theorem closure_covers_reachable {ps : List Proc} {root : UInt32} {p : Proc} {i : MachInsn}
    (path : Reachable ps root p.name) (hp : p ∈ ps) (hi : i ∈ p.body) :
    insnFeatures i &&& moduleFeatures ps root = insnFeatures i :=
  MaskSubset.trans (procLocal_covers_insn hi) (MaskSubset.trans (closure_covers_local hp) (path_sub path))

/-- Leastness: any bound on the instructions in reachable bodies also
    bounds the result. In particular, unreachable bodies cannot add bits. -/
theorem closure_least {ps : List Proc} {root : UInt32} {b : FeatureMask}
    (h : ∀ p ∈ ps, Reachable ps root p.name → ∀ i ∈ p.body, MaskSubset (insnFeatures i) b) :
    MaskSubset (moduleFeatures ps root) b := by
  have aux (n : Nat) (id : UInt32) (path : Reachable ps root id) : MaskSubset (mask ps n id) b := by
    induction n generalizing id with
    | zero => exact zero_sub _
    | succ n ih =>
      apply step_sub.mpr
      rintro p hp rfl
      exact ⟨union_sub.mpr (h p hp path), fun q hq =>
        ih q (.step path hp (List.mem_flatMap.mp hq))⟩
  exact aux ps.length root .refl

theorem baseline_closure_zero {ps : List Proc} {root : UInt32}
    (h : ∀ p ∈ ps, Reachable ps root p.name → ∀ i ∈ p.body, insnFeatures i = 0) :
    moduleFeatures ps root = 0 := by
  have hs : MaskSubset (moduleFeatures ps root) 0 := closure_least fun p hp path i hi => by
    rw [h p hp path i hi]; exact zero_sub _
  exact hs.symm.trans UInt32.and_zero

end MallowCert.X86.CpuFeatures
