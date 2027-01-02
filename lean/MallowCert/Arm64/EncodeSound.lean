import MallowCert.Arm64.State

/-! The wire reader and the object checker share one inverse. A candidate must
    re-encode exactly, including all reserved bits. The object check additionally
    requires the instruction used by the proof to be the deterministic winner. -/
namespace MallowCert.Arm64

private def conds : List Arm64Cond :=
  [.eq,.ne,.hs,.lo,.mi,.pl,.vs,.vc,.hi,.ls,.ge,.lt,.gt,.le]

/-- Reuse the encoder as the final opcode and reserved-bit check. The
    register-31 interpretation is specific to each candidate. No fallback
    for unknown words or relocation placeholders. -/
private def decodeBase (word : UInt32) : Option Arm64Insn := Id.run do
  let bits := fun (start : Nat) => word.toNat >>> start
  let g := fun (start : Nat) => (regs[(bits start) % 32]?).getD .xzr
  let x := fun (start : Nat) => if g start == .sp then Arm64Reg.xzr else g start
  let v := fun (start : Nat) => (vecRegs[(bits start) % 32]?).getD .v0
  let cc := fun (i : Nat) => (conds[i%16]?).getD .eq
  let w := if bits 31 == 1 then Arm64Width.w64 else .w32
  let d := x 0
  let n := x 5
  let m := x 16
  let imm := BitVec.ofNat 12 (bits 10)
  let off := Offset.scaled imm
  let index := Offset.index m (bits 12 % 2 == 1)
  let delta := BitVec.ofNat 19 (bits 5)
  let shift := fun (op : Alu) (k : Nat) => Arm64Insn.shiftImm op w d n (BitVec.ofNat 6 k)
  -- Prefer MOV over ORR with XZR and ADD over its shifted-by-zero
  -- alias so the abstract transfer keeps the most precise facts.
  let basic : List Arm64Insn := [
    .ret, .stp d (x 10), .ldp d (x 10), .mov w d m,
    .movk w d (bits 5).toUInt16 (BitVec.ofNat 2 (bits 21)),
    .mvn w d m, .bitOne false d n, .bitOne true d n, .tstByte n, .tst w n m,
    .brk (bits 5).toUInt16, .tbnz63 d (BitVec.ofNat 14 (bits 5)),
    .tb (bits 24 % 2 == 1) d (BitVec.ofNat 6 (bits 19 % 32 + 32 * bits 31)) (BitVec.ofNat 14 (bits 5)),
    .adjustSP false m, .adjustSP true m,
    .movz w d (bits 5).toUInt16 (BitVec.ofNat 2 (bits 21)),
    .cmpSigned true n m, .cmpSigned false n m,
    .cmp w n m, .cmpImm w (g 5) imm, .csel w d n m (cc (bits 12)),
    .cset w d (cc (bits 12 ^^^ 1)), .alu .add w d n m, .addShift w d n m (BitVec.ofNat 6 (bits 10)),
    .addImm true w (g 0) (g 5) imm, .addImm false w (g 0) (g 5) imm,
    .b (BitVec.ofNat 26 word.toNat), .bCond (cc word.toNat) delta,
    .cbz w d delta, .cbnz w d delta,
    .adr d (BitVec.ofNat 21 (((bits 5 &&& 0x7ffff) <<< 2) ||| (bits 29 &&& 3))),
    .br n]
  let alu := [Alu.sub,.and,.orr,.eor,.mul,.umulh,.smulh,.smull,.umull,.udiv,.sdiv,.lsl,.lsr,.asr]
  let ext := [Ext.uxtb,.uxth,.sxtb,.sxth,.sxtw]
  let mem := [Access.ldr .w64,.ldr .w32,.str .w64,.str .w32,.ldrb,.strb,.ldrh,.strh,.ldrsb,.ldrsh,.ldrsw]
  let fp : List Arm64Insn := [Arm64Width.w32,.w64].flatMap fun fw =>
    let unary := [FPUnary.mov,.neg,.sqrt,.floor,.ceil,.trunc,.convert]
    let binary := [ScalarFP.fadd,.fsub,.fmul,.fdiv,.fmin,.fmax]
    [.memF fw false (v 0) (g 5) off,.memF fw true (v 0) (g 5) off,
     .memF fw false (v 0) (g 5) index,.memF fw true (v 0) (g 5) index,
     .fp fw (v 0) (.select (v 5) (v 16) (cc (bits 12))),
     .fp fw (v 0) (.bits n),.fromF fw d (v 5),
     .fp fw (v 0) (.int true w n),.fp fw (v 0) (.int false w n),
     .fcvtz fw w false d (v 5),.fcvtz fw w true d (v 5),
     .fcmp fw (v 5) none,.fcmp fw (v 5) (some (v 16)),.fp fw (v 0) (.fma (v 5) (v 16) (v 10))] ++
     unary.map (fun op => .fp fw (v 0) (.unary op (v 5))) ++
     binary.map (fun op => .fp fw (v 0) (.binary op (v 5) (v 16)))
  let candidates := basic ++ alu.map (fun op => .alu op w d n m) ++
    [shift .lsr (bits 16),shift .asr (bits 16),shift .lsl (w.bits - 1 - bits 10 % 64)] ++
    ext.map (fun op => .extend op d n) ++ mem.map (fun op => .mem op d (g 5) off) ++
    mem.map (fun op => .mem op d (g 5) index) ++
    fp ++
    [.madd true w d n m (x 10),.madd false w d n m (x 10)] ++
    [BitOp.rbit,.rev16,.rev,.clz].map (fun op => .bitop op w d n) ++
    [Vec8.cnt,.addv].map (fun op => .vec8 op (v 0) (v 5))
  return candidates.find? fun i => encodeArm64 i == word && i.valid

/-- SUBS XZR,Xn,Xm is CMP. Preserve the comparison facts used by
    the existing branch refinement and bounds proofs. -/
def preferCompare : Arm64Insn → Arm64Insn
  | .carry .subs32 .xzr n m => .cmp .w32 n m
  | .carry .subs .xzr n m => .cmp .w64 n m
  | i => i

private theorem preferCompare_sound {i : Arm64Insn} (ok : i.valid = true) :
    encodeArm64 (preferCompare i) = encodeArm64 i ∧ (preferCompare i).valid = true := by
  unfold preferCompare
  split
  · simp [Arm64Insn.valid] at ok
    exact ⟨rfl,by simp [Arm64Insn.valid,Ne.symm ok.1,Ne.symm ok.2]⟩
  · simp [Arm64Insn.valid] at ok
    exact ⟨rfl,by simp [Arm64Insn.valid,Ne.symm ok.1,Ne.symm ok.2]⟩
  · exact ⟨rfl,ok⟩

def decodeArm64Word (word : UInt32) : Option Arm64Insn :=
  match decodeExtension word with
  | some i => some (preferCompare i)
  | none => decodeBase word

/-- A decoded instruction re-encodes to exactly the checked word. -/
theorem decode_sound {word : UInt32} {i : Arm64Insn} (h : decodeArm64Word word = some i) :
    encodeArm64 i = word ∧ i.valid = true := by
  unfold decodeArm64Word at h
  split at h
  · cases h
    rename_i he
    unfold decodeExtension at he
    have info := (Option.filter_eq_some_iff.mp he).2
    simp only [Bool.and_eq_true,beq_iff_eq] at info
    obtain ⟨enc,valid⟩ := preferCompare_sound info.2
    exact ⟨enc.trans info.1,valid⟩
  · simpa using List.find?_some h

theorem decode_crypto2 (op d n) :
    decodeArm64Word (encodeArm64 (.crypto2 op d n)) = some (.crypto2 op d n) := by
  simp [decodeArm64Word,crypto2_roundtrip,preferCompare]

theorem decode_crypto3 (op d n m) :
    decodeArm64Word (encodeArm64 (.crypto3 op d n m)) = some (.crypto3 op d n m) := by
  simp [decodeArm64Word,crypto3_roundtrip,preferCompare]

theorem decode_q_index (t n m b) (hn : n ≠ Arm64Reg.xzr) (hm : m ≠ Arm64Reg.sp) :
    let off := Offset.index m b
    decodeArm64Word (encodeArm64 (.ldrQ t n off)) = some (.ldrQ t n off) ∧
    decodeArm64Word (encodeArm64 (.strQ t n off)) = some (.strQ t n off) := by
  simp [decodeArm64Word,q_index_roundtrip t n m b hn hm,preferCompare]

theorem decode_q_scaled (t n k) (hn : n ≠ Arm64Reg.xzr) :
    let off := Offset.scaled k
    decodeArm64Word (encodeArm64 (.ldrQ t n off)) = some (.ldrQ t n off) ∧
    decodeArm64Word (encodeArm64 (.strQ t n off)) = some (.strQ t n off) := by
  simp [decodeArm64Word,q_scaled_roundtrip t n k hn,preferCompare]

theorem decode_neon (op : Neon) (a : Lanes) (d n m) (h : op.valid a = true) :
    decodeArm64Word (encodeArm64 (.neon op a d n m)) = some (.neon op a d n m) := by
  simp [decodeArm64Word,neon_roundtrip op a d n m h,preferCompare]

theorem decode_extractV (full : Bool) (d n m) (k : BitVec 4) (h : (full || k.toNat < 8) = true) :
    decodeArm64Word (encodeArm64 (.extractV full d n m k)) = some (.extractV full d n m k) := by
  simp [decodeArm64Word,extract_roundtrip full d n m k h,preferCompare]

theorem decode_shiftV (op : VShift) (d n) (i : BitVec 7) (h : op.valid i = true) :
    decodeArm64Word (encodeArm64 (.shiftV op d n i)) = some (.shiftV op d n i) := by
  simp [decodeArm64Word,shiftV_roundtrip op d n i h,preferCompare]

theorem decode_carry (op d n m) (hd : d ≠ .sp) (hn : n ≠ .sp) (hm : m ≠ .sp) :
    decodeArm64Word (encodeArm64 (.carry op d n m)) = some (preferCompare (.carry op d n m)) := by
  simp [decodeArm64Word,carry_roundtrip op d n m hd hn hm]

/-- Top opcode byte. It separates BRK from every candidate tried before it. -/
private def top (x : UInt32) : Nat := x.toNat >>> 24

private theorem top_or (x y : UInt32) : top (x ||| y) = top x ||| top y := by
  simp [top, Nat.shiftRight_or_distrib]

private theorem top_reg (r : R) : top r.code = 0 ∧ top (r.code <<< 5) = 0 ∧
    top (r.code <<< 10) = 0 ∧ top (r.code <<< 16) = 0 := by
  cases r <;> decide

private theorem top_hw (k : BitVec 2) : top (k.toNat.toUInt32 <<< 21) = 0 := by
  revert k; decide

private theorem imm_nat (k : UInt16) : (k.toUInt32 <<< 5).toNat = k.toNat * 32 := by
  have := k.toNat_lt
  simp [Nat.shiftLeft_eq]; omega

private theorem top_imm (k : UInt16) : top (k.toUInt32 <<< 5) = 0 := by
  have := k.toNat_lt
  rw [top, imm_nat, Nat.shiftRight_eq_div_pow]; omega

private theorem brk_imm (k : UInt16) : ((encodeArm64 (.brk k)).toNat >>> 5).toUInt16 = k := by
  apply UInt16.toNat_inj.mp
  have := k.toNat_lt
  rw [encodeArm64, UInt32.toNat_or, imm_nat, Nat.shiftRight_or_distrib]
  rw [Nat.shiftRight_eq_div_pow (k.toNat * 32), show k.toNat * 32 / 2^5 = k.toNat by omega]
  change ((0x6a10000 ||| k.toNat) % 2^16) = k.toNat
  rw [Nat.or_mod_two_pow]
  simp

private theorem top_brk (k : UInt16) : top (encodeArm64 (.brk k)) = 0xd4 := by
  rw [encodeArm64, top_or, top_imm]; decide

/-- The candidates tried before BRK, for arbitrary operands. -/
private theorem top_earlier : top (encodeArm64 .ret) ≠ 0xd4 ∧
    (∀ a b, top (encodeArm64 (.stp a b)) ≠ 0xd4 ∧ top (encodeArm64 (.ldp a b)) ≠ 0xd4) ∧
    (∀ w a b, top (encodeArm64 (.mov w a b)) ≠ 0xd4 ∧ top (encodeArm64 (.mvn w a b)) ≠ 0xd4 ∧
      top (encodeArm64 (.tst w a b)) ≠ 0xd4) ∧
    (∀ w a k hw, top (encodeArm64 (.movk w a k hw)) ≠ 0xd4) ∧
    (∀ x a b, top (encodeArm64 (.bitOne x a b)) ≠ 0xd4) ∧ ∀ a, top (encodeArm64 (.tstByte a)) ≠ 0xd4 := by
  simp only [encodeArm64, r3, wide, top_or, top_reg, top_hw, top_imm]
  refine ⟨by decide,fun _ _ => by decide,?_,fun w _ _ _ => by cases w <;> decide,
    fun x _ _ => by cases x <;> decide,fun _ => by decide⟩
  intro w a b
  refine ⟨?_,by cases w <;> decide⟩
  split <;> simp only [top_or, top_reg] <;> cases w <;> decide

/-- Every immediate survives the wire: the decoder returns exactly the BRK
    whose word the encoder produced, never an earlier alias. -/
theorem brk_roundtrip (k : UInt16) :
    decodeArm64Word (encodeArm64 (.brk k)) = some (.brk k) := by
  have skip {i : Arm64Insn} {rest} (h : top (encodeArm64 i) ≠ 0xd4) :
      (i :: rest).find? (fun i => encodeArm64 i == encodeArm64 (.brk k) && i.valid) =
        rest.find? (fun i => encodeArm64 i == encodeArm64 (.brk k) && i.valid) := by
    have : encodeArm64 i ≠ encodeArm64 (.brk k) := fun eq => h (eq ▸ top_brk k)
    simp [this]
  have skipExt : decodeExtension (encodeArm64 (.brk k)) = none := by
    exact decodeExtension_brk (top_brk k)
  simp only [decodeArm64Word, skipExt]
  unfold decodeBase
  simp only [Id.run, pure, List.cons_append]
  iterate 10 refine (skip (by simp [top_earlier])).trans ?_
  rw [brk_imm, List.find?_cons_of_pos (by simp [Arm64Insn.valid])]

/-- Only these three instructions have linker-owned fields. Local branch
    targets are signed displacements in the checked word itself. -/
inductive Relocation where
  | call (name : String)
  | page (name : String)
  | lo12 (name : String)
  deriving DecidableEq

def relocation : Arm64Insn → Option Relocation
  | .bl name => some (.call name)
  | .adrp _ name => some (.page name)
  | .addLo12 _ _ name => some (.lo12 name)
  | _ => none

def decodeWithRelocation (w : UInt32) (rel : Option Relocation) : Option Arm64Insn := do
  let some target := rel | decodeArm64Word w
  let d ← regs[w.toNat % 32]?
  let n ← regs[(w.toNat >>> 5) % 32]?
  let i := match target with
    | .call name => Arm64Insn.bl name
    | .page name => .adrp d name
    | .lo12 name => .addLo12 d n name
  guard (i.valid && encodeArm64 i == w)
  return i

-- Ext already derives BEq. Keep this instance local so the CFG algebra
-- can continue deriving its own DecidableEq independently.
local instance : DecidableEq Ext := fun x y =>
  decidable_of_iff (x == y) (by cases x <;> cases y <;> constructor <;> intro h <;> first | rfl | contradiction)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
deriving instance DecidableEq for Offset, Access, ScalarFP, FPUnary, FPExpr, Arm64Insn

/-- Check the inverse even for an ObjectSpec supplied directly in Lean.
    Ambiguous spellings are accepted only in their decoded form, e.g. CMP
    for SUBS XZR. This is the same representation consumed by safety and TV. -/
def checkedEncoding (i : Arm64Insn) : Bool :=
  i.valid && decide (decodeWithRelocation (encodeArm64 i) (relocation i) = some i)

theorem checkedEncoding_sound {i : Arm64Insn} (h : checkedEncoding i = true) :
    i.valid = true ∧ decodeWithRelocation (encodeArm64 i) (relocation i) = some i := by
  simpa only [checkedEncoding,Bool.and_eq_true,decide_eq_true_eq] using h

/-- Equal checked words with equal linker metadata have identical semantics
    for every image, resolver and machine state, including faulting steps. -/
theorem arm64_encode_eq_imp_step_eq {i j : Arm64Insn}
    (hi : checkedEncoding i = true) (hj : checkedEncoding j = true)
    (word : encodeArm64 i = encodeArm64 j) (target : relocation i = relocation j) :
    ∀ im s, step im s i = step im s j := by
  have inv := (checkedEncoding_sound hi).2
  rw [word,target,(checkedEncoding_sound hj).2] at inv
  cases inv
  exact fun _ _ => rfl

end MallowCert.Arm64
