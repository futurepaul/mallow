import MallowCert.Mach

/-! Inverse check on each relocatable instruction of a certified procedure.

The encoder is also the source of the generated Blood emitter. Build an
opcode index from it once, then recover the operands from the *bytes*.
A candidate is only a hint. Its entire canonical encoding must match, and
the procedure checker compares the deterministic winner with the original
instruction. An encoder collision thus rejects at least one side unless
the two projections provably have the same concrete step.

The unit here is a framed Mach instruction before local branch patching.
Proof instructions have length zero. A stack clear is a macro whose first
instruction is a perfectly ordinary MOV. Neither is a prefix code. -/

namespace MallowCert
namespace Mach
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
deriving instance DecidableEq for VecReg, VecWidth, ScalarOp, VecLoadOp, VecStoreOp, GprToVecOp, VecToGprOp,
  VecRROp, VecRRROp, VecMaskRROp, VecMemAluOp, VecRRIOp, VecRRRIOp, FenceOp, VecOperand, Address,
  Mem, VecMem, SseOp, ShaOp, VecPureOp, CallArg, MachInsn
end Mach

namespace X86
open Mach

inductive Target where
  | global (rid : Nat)
  | callee (id : Nat)
  | tableCallee (id : Nat)
  deriving DecidableEq

structure Fixup where
  offset : Nat
  target : Target
  addend : Int
  deriving DecidableEq

structure TableFixup where
  jaeOffset : Nat
  tblOffset : Nat
  defaultPc : Nat
  targets : Array Nat
  isCallee : Bool := false
  deriving DecidableEq

structure Encoding where
  bytes : ByteArray
  fixup : Option Fixup := none
  branch : Option Nat := none
  table : Option TableFixup := none
  deriving DecidableEq

/-- The erased part of a Mach instruction. Only caller slots need the
    certified SP delta. All hardware operands, including the callee and
    the tail-call bit, must be recovered from bytes and relocations. -/
inductive Annotation where
  | ordinary
  | caller (sp : Int)
  | call (io : Bool) (args : Array CallArg)
  | tailTable (io : Bool) (args : Array CallArg)
  | order (x y : Reg) (strict : Bool)
  | submit (r : Reg)
  | reclaim (r : Reg)
  deriving DecidableEq

def annotation (sp : Int) : MachInsn → Annotation
  | .callerStackLoad .. => .caller sp
  | .callSafe _ io args _ => .call io args
  | .tailCallTable _ _ _ _ _ io args => .tailTable io args
  | .assertOrder x y strict => .order x y strict
  | .ioSubmit r => .submit r
  | .ioReclaim r => .reclaim r
  | _ => .ordinary

abbrev Emitter := Int → MachInsn → Option Encoding

namespace Inverse

private def values (wire : WireType α) : List α :=
  wire.ctors.filterMap fun c => (c.read.run ⟨.empty,0⟩).map Prod.fst

private def regs : Array Reg :=
  #[.rax,.rcx,.rdx,.rbx,.rsp,.rbp,.rsi,.rdi,.r8,.r9,.r10,.r11,.r12,.r13,.r14,.r15]
private def vectors := (values vecRegWire).toArray
private def masks := (values maskRegWire).toArray

private def gp (n : Nat) := regs[n]?.getD .rax
private def vec (n : Nat) (w : Mach.VecWidth) : VecOperand := ⟨vectors[n]?.getD .v0,w⟩

/-- Fields may overlap (e.g. a trailing immediate versus ModRM). The
    full re-encoding check rejects truncated or superfluous fields. -/
structure Fields where
  op : Nat := 0
  r : Nat := 1
  m : Nat := 2
  v : Nat := 3
  k : MaskReg := .k1
  z : Bool := false
  address : Address := ⟨some .rax,some .rcx,1,0,none⟩
  compressed : Bool := false
  bytes : ByteArray := .empty
  branch : UInt32 := 0
  callee : UInt32 := 0

private def byte (b : ByteArray) (n : Nat) := (b.data[n]?.getD 0).toNat

private def little (b : ByteArray) (start n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => 256 * acc + byte b (start+i)) 0

private def signed32 (n : Nat) : Int64 := n.toUInt32.toInt32.toInt.toInt64

private def Fields.imm (f : Fields) (w : Width) : Int64 :=
  let n := min 4 w.bytes
  let value := little f.bytes (f.bytes.size-n) n
  if w == .w64 then signed32 value else value.toInt64

private def Fields.mem (f : Fields) (n : UInt8) : Mach.VecMem :=
  ⟨if f.compressed then {f.address with disp := f.address.disp * n.toNat.toInt64} else f.address,n⟩

private structure Head where
  pos : Nat
  ext : Nat
  v : Nat := 0
  evex : Bool := false
  flags : Nat := 0

/-- Uninvert the extension bits and vvvv. Legacy F2 may precede 66
    (CRC32 word). The opcode map need not be guessed from an operand. -/
private def head (b : ByteArray) : Head := Id.run do
  let x := byte b 0
  let y := byte b 1
  let z := byte b 2
  let h := byte b 3
  if x == 0xc5 then return ⟨2,4-(y/128)*4,15-y/8%16,false,0⟩
  if x == 0xc4 then return ⟨3,7-y/32,15-z/8%16,false,0⟩
  if x == 0x62 then return ⟨4,7-y/32 + (1-y/16%2)*8,15-z/8%16 + (1-h/8%2)*16,true,h⟩
  let i := if x == 0xf2 || x == 0xf3 then 1 else 0
  let i := if byte b i == 0x66 then i+1 else i
  let rex := byte b i
  let has := 0x40 ≤ rex && rex < 0x50
  let i := if has then i+1 else i
  let i := if byte b i != 0x0f then i else if byte b (i+1) == 0x38 then i+2 else i+1
  return {pos := i, ext := if has then rex%8 else 0}

def fields (e : Encoding) : Fields := Id.run do
  let b := e.bytes
  let h := head b
  let modrm := byte b (h.pos+1)
  let mode := modrm/64
  let rm := modrm%8
  let sib := rm == 4 && mode != 3
  let s := byte b (h.pos+2)
  let base := (if sib then s%8 else rm) + h.ext%2*8
  let index := s/8%8 + h.ext/2%2*8
  let pos := if sib then h.pos+3 else h.pos+2
  let disp := if mode == 1 then (byte b pos).toUInt8.toInt8.toInt.toInt64
    else if mode == 2 then signed32 (little b pos 4) else 0
  let a := match e.fixup with
    | some ⟨_,.global id,d⟩ => Address.mk none none 1 d.toInt64 (some id.toUInt32)
    | _ => ⟨some (gp base),if sib && index != 4 then some (gp index) else none,
      if sib then (2^(s/64) : Nat).toUInt8 else 1,disp,none⟩
  let callee := match e.fixup with | some ⟨_,.callee id,_⟩ => id.toUInt32 | _ => 0
  return ⟨byte b h.pos,modrm/8%8 + h.ext/4*8,rm + h.ext%4*8,h.v,
    masks[h.flags%8]?.getD .k0,h.flags ≥ 128,a,h.evex && mode == 1,b,
    (e.branch.getD 0).toUInt32,callee⟩

abbrev Pattern := Fields → MachInsn

private def scalarPatterns (w : Width) : List Pattern :=
  let one : List Pattern := [
    fun f => .movReg w (gp f.m) (gp f.r),
    fun f => .loadMem w (gp f.r) ⟨f.address,w⟩,
    fun f => .storeReg w ⟨f.address,w⟩ (gp f.r),
    fun f => .storeImm w ⟨f.address,w⟩ (f.imm w),
    fun f => .lea w (gp f.r) ⟨f.address,w⟩,
    fun f => .xchg w (gp f.m) (gp f.r),
    fun f => .neg w (gp f.m),
    fun f => .bzhi w (gp f.r) (gp f.m) (gp f.v),
    fun f => .shlx w (gp f.r) (gp f.m) (gp f.v),
    fun f => .shrx w (gp f.r) (gp f.m) (gp f.v),
    fun f => .sarx w (gp f.r) (gp f.m) (gp f.v),
    fun f => .imulReg w (gp f.r) (gp f.m),
    fun f => .imulImm w (gp f.r) (gp f.m) (f.imm w),
    fun _ => .cqo w,
    fun f => .divU w (gp f.m),
    fun f => .divS w (gp f.m),
    fun f => .mul w (gp f.m),
    fun f => .cmpReg w (gp f.m) (gp f.r),
    fun f => .cmpImm w (gp f.m) (f.imm w),
    fun f => .testReg w (gp f.m) (gp f.r),
    fun f => .stackArrLoad w (gp f.r) f.address.disp (f.address.index.getD .rsp) f.address.scale,
    fun f => .stackArrStore w f.address.disp (f.address.index.getD .rsp) f.address.scale (gp f.r)]
  one ++ ([false,true].flatMap fun b => [
    fun f => .cmpMem (gp f.r) ⟨f.address,w⟩ b,
    fun f => .adcReg b w (gp f.m) (gp f.r),
    fun f => .incDec b w (gp f.m),
    fun f => .rotateCL b w (gp f.m)]) ++
  (regs.toList.flatMap fun r => [
    fun f => .movImm w r (f.imm w),
    fun _ => .bswap w r]) ++
  ((values widthWire).flatMap fun v => [
    fun f => .movzxReg w v (gp f.r) (gp f.m),
    fun f => .movsxReg w v (gp f.r) (gp f.m),
    fun f => .movzxMem w (gp f.r) ⟨f.address,v⟩,
    fun f => .movsxMem w (gp f.r) ⟨f.address,v⟩]) ++
  ((values scalarOpWire).flatMap fun op => [
    fun f => .scalarReg op w (gp f.r) (gp f.m),
    fun f => .scalarMem op (gp f.r) ⟨f.address,w⟩]) ++
  ((values condWire).map fun c f => .setcc (gp f.m) c) ++
  ((values condWire).map fun c f => .cmovReg c w (gp f.r) (gp f.m)) ++
  ((values aluOpWire).flatMap fun op => [
    fun f => .aluReg op w (gp f.m) (if isShift op then .rcx else gp f.r),
    fun f => .aluImm op w (gp f.m) (f.imm (if isShift op then .w8 else w)),
    fun f => .aluMem op (gp f.r) ⟨f.address,w⟩] ++
    if isShift op then [fun f => .aluImm op w (gp f.m) 1] else [])

private def simple : List Pattern :=
  [fun _ => .nop, fun _ => .trap, fun _ => .ret, fun f => .prefetcht0 f.address,
   fun f => .unaryNot (gp f.m),fun f => .jmp f.branch,
   fun f => .stackLoad (gp f.r) f.address.disp false,
   fun f => .stackStore (gp f.r) f.address.disp false,
   fun f => .stackZero ((little f.bytes 2 4)*8).toUInt32,
   fun f => .adjRsp (f.imm .w64), fun f => .adjRsp (-(f.imm .w64)),
   fun _ => .vecPure .vzeroupper] ++
  ((values fenceOpWire).map fun op _ => .fence op) ++
  ((values condWire).map fun c f => .jcc c f.branch) ++
  (regs.toList.flatMap fun r => [
    fun _ => .stackLoad r 0 true, fun _ => .stackStore r 0 true,
    fun f => .movImm .w64 r (little f.bytes (f.bytes.size-8) 8).toInt64]) ++
  ((values maskWidthWire).map fun w f => .kmovFromGpr w (masks[f.r]?.getD .k0) (gp f.m)) ++
  ((values maskWidthWire).map fun w f => .kmovToGpr w (gp f.r) (masks[f.m]?.getD .k0)) ++
  ((values maskWidthWire).flatMap fun w => (values maskAluOpWire).map fun op f =>
    .maskAlu op w (masks[f.r]?.getD .k0)
      (if op == .knot then masks[f.m]?.getD .k0 else masks[f.v]?.getD .k0) (masks[f.m]?.getD .k0)) ++
  ((values sseOpWire).map fun op f => .vecPure (.sse op (vec f.r .w128) (vec f.m .w128))) ++
  ((values shaOpWire).map fun op f => .vecPure (.sha op (vec f.r .w128) (vec f.m .w128)))

private def Fields.lastByte (f : Fields) := (byte f.bytes (f.bytes.size-1)).toUInt8

private def vectorPatterns (w : Mach.VecWidth) : List Pattern := Id.run do
  let mut ps : List Pattern := [fun f => .vecPtestMem (vec f.r w) (f.mem w.bytes),
    fun f => .vecPure (.vpblendvb (vec f.r w) (vec f.v w) (vec f.m w) (vec (f.lastByte.toNat/16) w))]
  for op in values vecRRROpWire do
    let rw := if op.countShift then Mach.VecWidth.w128 else w
    ps := (fun f => .vecPure (.rrr op (vec f.r w) (vec f.v w) (vec f.m rw))) :: ps
  for op in values vecMaskRROpWire do
    ps := (fun f => match op with
      | .vpcompressb => .vecPure (.maskRR op (vec f.m w) (vec f.r w) f.k f.z)
      | .vpexpandb => .vecPure (.maskRR op (vec f.r w) (vec f.m w) f.k f.z)) :: ps
  ps := (fun f => .vecToMask (masks[f.r]?.getD .k0) (vec f.m w)) :: ps
  for gt in [false,true] do
    ps := (fun f => .vecCmpMask gt (masks[f.r]?.getD .k0) (vec f.v w) (vec f.m w)) :: ps
  for op in values vecMemAluOpWire do
    for n in [w.bytes,4] do
      ps := (fun f => .vecAluMem op (vec f.r w) (vec f.v w) (f.mem n)) :: ps
  for sw in values vecWidthWire do
    for op in values vecRROpWire do
      ps := (fun f =>
        if op == .vpmovdb then .vecPure (.rr op (vec f.m w) (vec f.r sw))
        else .vecPure (.rr op (vec f.r w) (vec f.m sw))) :: ps
    for op in values vecRRIOpWire do
      ps := (fun f =>
        let (d,s) := match op with
          | .vextracti128 | .vextracti64x4 => (f.m,f.r)
          | .vaeskeygenassist | .vpermq | .vpshufd | .vpshuflw => (f.r,f.m)
          | _ => (f.v,f.m)
        .vecPure (.rri op (vec d w) (vec s sw) f.lastByte)) :: ps
    for op in values vecRRRIOpWire do
      ps := (fun f => .vecPure (.rrri op (vec f.r w) (vec f.v w) (vec f.m sw) f.lastByte)) :: ps
  for width in [Width.w32,.w64] do
    for op in values gprToVecOpWire do
      ps := (fun f => .gprToVec op (vec f.r w) (gp f.m) width) :: ps
    for op in values vecToGprOpWire do
      for out in values widthWire do
        if op.valid w width out then
          ps := (fun f => match op with
            | .movd | .vmovd | .movq | .vmovq => .vecToGpr op (gp f.m) (vec f.r w) width out
            | _ => .vecToGpr op (gp f.r) (vec f.m w) width out) :: ps
  for op in values vecLoadOpWire do
    if op.maskLane > 0 && w == .w512 then
      ps := (fun f => .vecLoadMasked op (vec f.r w) f.k f.z (f.mem 64)) :: ps
    for n in [1,2,4,8,16,32,64] do
      for aligned in [true,false] do
        if op.valid aligned w n then
          ps := (fun f => .vecLoad op aligned (vec f.r w) (f.mem n)) :: ps
  for op in values vecStoreOpWire do
    if op.maskLane > 0 && w == .w512 then
      ps := (fun f => .vecStoreMasked op (vec f.r w) f.k (f.mem 64)) :: ps
    for n in [1,2,4,8,16,32,64] do
      for aligned in [true,false] do
        if op.valid aligned w n then
          ps := (fun f => .vecStore op aligned (vec f.r w) (f.mem n)) :: ps
  return ps

/-- No completeness or injectivity of the opcode index is assumed. -/
def patterns := simple ++ (values widthWire).flatMap scalarPatterns ++
  (values vecWidthWire).flatMap vectorPatterns

/-- Select the long MOV, non-unit shift, lane zero of VEXTRACTI64X4,
    aligned nonzero adjustment, or eight-byte clear, as applicable. -/
def sample : Fields := {bytes := ⟨#[0,0,1,0,0,0,1,0]⟩}

abbrev Index := Array (List Pattern)

def buildIndex (emit : Emitter) : Index := Id.run do
  let mut index := Array.replicate 256 []
  for pattern in patterns do
    if let some e := emit 0 (pattern sample) then
      index := index.modify (fields e).op (pattern :: ·)
  return index

private def candidates (index : Index) (f : Fields) : Annotation → List Pattern
  | .ordinary => index[f.op]?.getD []
  | .caller sp => [Width.w32,.w64].map fun w _ =>
    .callerStackLoad w (gp f.r) (sp + f.address.disp.toInt - 8).toNat.toUInt32
  | .call io args => [false,true].map fun tail _ => .callSafe f.callee io args tail
  | .tailTable .. => []
  | .order x y strict => [fun _ => .assertOrder x y strict]
  | .submit r => [fun _ => .ioSubmit r]
  | .reclaim r => [fun _ => .ioReclaim r]

def decode (emit : Emitter) (index : Index) (a : Annotation) (e : Encoding) : Option MachInsn :=
  match e.table with
  | some tf =>
    let b := e.bytes
    let idx := gp ((byte b 0 % 2) * 8 + byte b 2 % 8)
    let base := gp ((byte b 13 / 4 % 2) * 8 + byte b 15 / 8 % 8)
    let scratch := gp ((byte b 20 / 4 % 2) * 8 + byte b 22 / 8 % 8)
    let i? : Option MachInsn :=
      if tf.isCallee then
        match a with
        | .tailTable io args =>
          some (.tailCallTable idx scratch base tf.defaultPc.toUInt32 (tf.targets.map Nat.toUInt32) io args)
        | _ => none
      else if a == .ordinary then
        some (.jmpTable idx scratch base tf.defaultPc.toUInt32 (tf.targets.map Nat.toUInt32))
      else none
    match i? with
    | some i => if i.wellFormed && decide (emit 0 i = some e) then some i else none
    | none => none
  | none =>
    let f := fields e
    let sp := match a with | .caller sp => sp | _ => 0
    (candidates index f a).findSome? fun pattern =>
      let i := pattern f
      if i.wellFormed && decide (emit sp i = some e) then some i else none

end Inverse

private def bits (w : Width) (n : Int64) := readBits w (BitVec.ofInt 64 n.toInt)

private def octet (n : Int64) (i : Nat) :=
  UInt8.ofNat (((BitVec.ofInt 64 n.toInt).toNat >>> (i*8)) % 256)

/-- Exhaustive alias allowlist. Shifts have an unsigned imm8 and do
    not need normalization. LEA observes no memory width. -/
def aliases (i j : MachInsn) : Bool :=
  decide (i = j) || match i,j with
  | .movImm w d n,.movImm v r m
  | .cmpImm w d n,.cmpImm v r m => decide (w = v ∧ d = r ∧ bits w n = bits w m)
  | .imulImm w d s n,.imulImm v r t m =>
    decide (w = v ∧ d = r ∧ s = t ∧ bits w n = bits w m)
  | .aluImm op w d n,.aluImm op' v r m =>
    decide (w = v ∧ d = r ∧ op = op' ∧ isShift op = false ∧ bits w n = bits w m)
  | .storeImm w a n,.storeImm v b m =>
    decide (w = v ∧ a = b) && (List.range a.width.bytes).all fun k => decide (octet n k = octet m k)
  | .lea w d a,.lea v r b => decide (w = v ∧ d = r ∧ a.addr = b.addr)
  | _,_ => false

private theorem sameWrite {w x y} (h : readBits w x = readBits w y) (old) :
    writeBits w old x = writeBits w old y := by
  cases w <;> simp only [readBits,Width.mask64,writeBits] at h ⊢
  all_goals try rw [h]
  change x &&& BitVec.allOnes 64 = y &&& BitVec.allOnes 64 at h
  simpa only [BitVec.and_allOnes] using h

private theorem sameAlu {w x y} (h : readBits w x = readBits w y) (op a) :
    evalAlu op w a x = evalAlu op w a y := by
  unfold evalAlu
  rw [h]

private theorem sameFlags {w x y op} (h : readBits w x = readBits w y)
    (shift : isShift op = false) (a f) :
    aluFlags op w a x f = aluFlags op w a y f := by
  cases op <;> simp only [isShift] at shift <;> try contradiction
  all_goals simp only [aluFlags,arithResult,sameAlu h,h]

private theorem sameStore {n m : Int64} {size : Nat}
    (same : ∀ k ∈ List.range size, octet n k = octet m k) (r off) :
    storeBytesToRegion r off size (BitVec.ofInt 64 n.toInt) =
    storeBytesToRegion r off size (BitVec.ofInt 64 m.toInt) := by
  unfold storeBytesToRegion
  congr 1
  funext idx
  split
  · rename_i h
    simp at h
    exact same (idx-off) (List.mem_range.mpr (by omega))
  · rfl

/-- Replace the fetched instruction at an arbitrary PC. The remainder
    of the array is irrelevant to a single step. -/
def stepInsn (i : MachInsn) (s : MachineState) (n : Nat) (name : String := "") :=
  stepConcrete (Array.replicate (s.pc+1) (i.toInsn name)) s n

theorem fetched_step {p : Array Insn} {s : MachineState} {i : MachInsn} {name : String}
    (pc : p[s.pc]? = some (i.toInsn name)) (n : Nat) : stepConcrete p s n = stepInsn i s n name := by
  have get : (Array.replicate (s.pc+1) (i.toInsn name))[s.pc]? = some (i.toInsn name) := by simp
  unfold stepInsn stepConcrete
  rw [pc,get]

private theorem get_step (s : MachineState) (i : Insn) :
    (Array.replicate (s.pc+1) i)[s.pc]? = some i := by simp

set_option maxHeartbeats 1200000 in
theorem aliases_step {i j : MachInsn} (ok : aliases i j) (s : MachineState) (n : Nat) (name : String) :
    stepInsn i s n name = stepInsn j s n name := by
  simp only [aliases,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with rfl|ok
  · rfl
  split at ok <;> try contradiction
  all_goals try replace ok := of_decide_eq_true ok
  all_goals try simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,bits] at ok
  · obtain ⟨rfl,rfl,h⟩ := ok
    simp only [stepInsn,stepConcrete,get_step,Insn.stackSafe,MachInsn.toInsn,RegFile.write,sameWrite h]; rfl
  · obtain ⟨rfl,rfl,h⟩ := ok
    simp only [stepInsn,stepConcrete,get_step,Insn.stackSafe,MachInsn.toInsn,cmpFlags,h]; rfl
  · obtain ⟨rfl,rfl,rfl,h⟩ := ok
    simp only [stepInsn,stepConcrete,get_step,Insn.stackSafe,MachInsn.toInsn,productFlags,h]
  · obtain ⟨rfl,rfl,rfl,shift,h⟩ := ok
    simp only [stepInsn,stepConcrete,get_step,Insn.stackSafe,MachInsn.toInsn,sameAlu h,sameFlags h shift]
  · obtain ⟨⟨rfl,rfl⟩,h⟩ := ok
    simp only [stepInsn,stepConcrete,get_step,Insn.stackSafe,MachInsn.toInsn,Mem.toMem,Address.toMem,sameStore h]
  · obtain ⟨rfl,rfl,h⟩ := ok
    simp only [stepInsn,stepConcrete,get_step,Insn.stackSafe,MachInsn.toInsn,Mem.toMem,h,
      Address.toMem,evalMemAddr]; rfl

/-- Fail closed when the bytes decode as a different instruction. -/
def checked (emit : Emitter) (index : Inverse.Index) (sp : Int) (i : MachInsn) : Option Encoding := do
  let e ← emit sp i
  let j ← Inverse.decode emit index (annotation sp i) e
  guard (aliases i j)
  return e

theorem checked_sound {emit index sp i e} (ok : checked emit index sp i = some e) :
    emit sp i = some e ∧ ∃ j, Inverse.decode emit index (annotation sp i) e = some j ∧
      aliases i j ∧ ∀ s n name, stepInsn i s n name = stepInsn j s n name := by
  simp only [checked,guard,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,raw,j,inv,_,test,eq⟩ := ok
  split at test <;> try contradiction
  rename_i safe
  cases Option.some.inj eq
  exact ⟨raw,j,inv,safe,aliases_step safe⟩

theorem checked_collision {emit index sp₁ sp₂ i₁ i₂ e₁ e₂}
    (h₁ : checked emit index sp₁ i₁ = some e₁) (h₂ : checked emit index sp₂ i₂ = some e₂)
    (bytes : e₁.bytes = e₂.bytes) (fixup : e₁.fixup = e₂.fixup)
    (target : e₁.branch = e₂.branch) (table : e₁.table = e₂.table)
    (annotations : annotation sp₁ i₁ = annotation sp₂ i₂) :
    ∀ s n name, stepInsn i₁ s n name = stepInsn i₂ s n name := by
  have eq : e₁ = e₂ := by cases e₁; cases e₂; simp_all only
  subst e₂
  obtain ⟨_,j,hj,_,sj⟩ := checked_sound h₁
  obtain ⟨_,k,hk,_,sk⟩ := checked_sound h₂
  rw [annotations,hk] at hj
  cases Option.some.inj hj
  exact fun s n name => (sj s n name).trans (sk s n name).symm

end X86
end MallowCert
