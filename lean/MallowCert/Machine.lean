/-
  MallowCert/Machine.lean
  Formal BitVec-64 x86-64 operational semantics with capability-bounded memory
  and hardware trap modeling (#DE divide/overflow, OOB, InFlight, Stack escape).
  Differential-tested directly against real x86-64 silicon!
-/

import MallowCert.Core.Ieee754
import MallowCert.Core.ArithFlags

namespace MallowCert

/-- 16 canonical x86-64 general-purpose register families. -/
inductive Reg where
  | rax | rbx | rcx | rdx | rsi | rdi | rbp | rsp
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr, BEq, Ord, Inhabited

def Reg.toNat : Reg → Nat
  | .rax => 0  | .rbx => 1  | .rcx => 2  | .rdx => 3
  | .rsi => 4  | .rdi => 5  | .rbp => 6  | .rsp => 7
  | .r8  => 8  | .r9  => 9  | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

def Reg.ofNat? : Nat → Option Reg
  | 0  => some .rax | 1  => some .rbx | 2  => some .rcx | 3  => some .rdx
  | 4  => some .rsi | 5  => some .rdi | 6  => some .rbp | 7  => some .rsp
  | 8  => some .r8  | 9  => some .r9  | 10 => some .r10 | 11 => some .r11
  | 12 => some .r12 | 13 => some .r13 | 14 => some .r14 | 15 => some .r15
  | _  => none

def Reg.isCallerSaved : Reg → Bool
  | .rax | .rcx | .rdx | .rsi | .rdi | .r8 | .r9 | .r10 | .r11 => true
  | _ => false

/-- Register operand bit widths on x86-64. -/
inductive Width where
  | w8 | w16 | w32 | w64
  deriving DecidableEq, Repr, BEq, Inhabited

def Width.bits : Width → Nat
  | .w8 => 8 | .w16 => 16 | .w32 => 32 | .w64 => 64

def Width.bytes : Width → Nat
  | .w8 => 1 | .w16 => 2 | .w32 => 4 | .w64 => 8

def Width.mask64 : Width → BitVec 64
  | .w8  => 0x00000000000000FF#64
  | .w16 => 0x000000000000FFFF#64
  | .w32 => 0x00000000FFFFFFFF#64
  | .w64 => 0xFFFFFFFFFFFFFFFF#64

/-- Read sub-register value zero-extended to 64 bits. -/
def readBits (w : Width) (v : BitVec 64) : BitVec 64 :=
  v &&& w.mask64

/-- Exact x86-64 sub-register write semantics:
    - w64: replaces all 64 bits
    - w32: zero-extends bits 31..0 into bits 63..0!
    - w16 / w8: modifies low 16/8 bits and PRESERVES upper bits! -/
def writeBits (w : Width) (oldVal newVal : BitVec 64) : BitVec 64 :=
  match w with
  | .w64 => newVal
  | .w32 => newVal &&& 0x00000000FFFFFFFF#64
  | .w16 => (oldVal &&& 0xFFFFFFFFFFFF0000#64) ||| (newVal &&& 0x000000000000FFFF#64)
  | .w8  => (oldVal &&& 0xFFFFFFFFFFFFFF00#64) ||| (newVal &&& 0x00000000000000FF#64)

/-- Register file stored as total function `Reg → BitVec 64`. -/
structure RegFile where
  get : Reg → BitVec 64

def RegFile.set (rf : RegFile) (r : Reg) (v : BitVec 64) : RegFile :=
  ⟨fun r' => if r' = r then v else rf.get r'⟩

def RegFile.write (rf : RegFile) (r : Reg) (w : Width) (v : BitVec 64) : RegFile :=
  rf.set r (writeBits w (rf.get r) v)

/-- CPU flags relevant to unsigned/zero/signed branches. -/
structure Flags where
  zf : Bool := false
  cf : Bool := false
  sf : Bool := false
  of : Bool := false
  deriving DecidableEq, Repr, BEq, Inhabited

def Width.signBit : Width → BitVec 64
  | .w8 => 0x80#64
  | .w16 => 0x8000#64
  | .w32 => 0x80000000#64
  | .w64 => 0x8000000000000000#64

/-- Compute exact x86-64 flags for `cmp lhs, rhs` (subtraction `lhs - rhs` at width `w`). -/
def cmpFlags (w : Width) (lhs rhs : BitVec 64) : Flags :=
  let a := readBits w lhs
  let b := readBits w rhs
  let diff := (a - b) &&& w.mask64
  let signBit := w.signBit
  let sa := (a &&& signBit) != 0#64
  let sb := (b &&& signBit) != 0#64
  let sd := (diff &&& signBit) != 0#64
  { zf := diff == 0#64
    cf := a.toNat < b.toNat
    sf := sd
    of := (sa != sb) && (sd != sa) }

/-- Compute exact x86-64 flags for `test a, b` (`a & b` at width `w`). -/
def testFlags (w : Width) (lhs rhs : BitVec 64) : Flags :=
  let res := (readBits w lhs) &&& (readBits w rhs)
  let signBit := w.signBit
  { zf := res == 0#64
    cf := false
    sf := (res &&& signBit) != 0#64
    of := false }

/-- ALU operations supported in the certified x86-64 core. -/
inductive AluOp where
  | add | sub | and | or | xor | shl | shr | sar
  deriving DecidableEq, Repr, BEq

/-- Exact x86-64 width-aware ALU evaluation (returns new full 64-bit register value). -/
def evalAlu (op : AluOp) (w : Width) (oldDst rhs : BitVec 64) : BitVec 64 :=
  let a := readBits w oldDst
  let b := readBits w rhs
  let res := match op with
    | .add => a + b
    | .sub => a - b
    | .and => a &&& b
    | .or  => a ||| b
    | .xor => a ^^^ b
    | .shl =>
        let sh := match w with | .w64 => b &&& 63#64 | _ => b &&& 31#64
        a <<< sh
    | .shr =>
        let sh := match w with | .w64 => b &&& 63#64 | _ => b &&& 31#64
        a >>> sh
    | .sar =>
        let sh := match w with | .w64 => b.toNat % 64 | _ => b.toNat % 32
        match w with
        | .w8  => BitVec.signExtend 64 ((a.truncate 8).sshiftRight sh)
        | .w16 => BitVec.signExtend 64 ((a.truncate 16).sshiftRight sh)
        | .w32 => BitVec.signExtend 64 ((a.truncate 32).sshiftRight sh)
        | .w64 => a.sshiftRight sh
  writeBits w oldDst res

/-- Hardware flags at the operand width, before architectural zero extension. -/
def arithResult (sub : Bool) (w : Width) (lhs rhs : BitVec 64) (cin : Bool) : BitVec 64 × Flags :=
  let a := lhs.truncate w.bits
  let b := (readBits w rhs).truncate w.bits
  let (r,cf) := if sub then Core.ArithFlags.subBorrowU a b cin else Core.ArithFlags.addCarryU a b cin
  let ov := (a.msb == (b.msb ^^ sub)) && (r.msb != a.msb)
  (r.zeroExtend 64, {zf := r == 0, sf := r.msb, cf, of := ov})

def productFlags (signed : Bool) (w : Width) (lhs rhs : BitVec 64) : Flags :=
  let a := lhs.truncate w.bits
  let b := (readBits w rhs).truncate w.bits
  let ov := if signed then (Core.ArithFlags.mulOvfS a b).2 else (Core.ArithFlags.mulOvfU a b).2
  {cf := ov, of := ov}

/-- The four modeled flags. For shifts, retain the old flags on a
    masked count of zero. OF is architecturally defined only for count one. -/
def aluFlags (op : AluOp) (w : Width) (lhs rhs : BitVec 64) (old : Flags) : Flags :=
  let a := readBits w lhs
  let res := readBits w (evalAlu op w lhs rhs)
  let f := testFlags w res res
  let sign := fun (x : BitVec 64) => x.getLsbD (w.bits - 1)
  let n := rhs.toNat % (if w == .w64 then 64 else 32)
  match op with
  | .add => (arithResult false w lhs rhs false).2
  | .sub => (arithResult true w lhs rhs false).2
  | .and | .or | .xor => f
  | .shl | .shr | .sar =>
    if n == 0 then old else
    let carry := if op == .shl then a.getLsbD (w.bits - n)
                 else if op == .sar && n ≥ w.bits then sign a else a.getLsbD (n-1)
    { f with cf := carry, of := n == 1 && (if op == .shl then sign res != carry else op == .shr && sign a) }

/-- Branch condition codes. -/
inductive Cond where
  | sign | notSign | eq | ne | ltU | geU | gtU | leU | ltS | geS | gtS | leS | overflow | noOverflow
  deriving DecidableEq, Repr, BEq

def evalCond (c : Cond) (f : Flags) : Bool :=
  match c with
  | .overflow => f.of | .noOverflow => !f.of
  | .sign => f.sf | .notSign => !f.sf
  | .eq  => f.zf
  | .ne  => !f.zf
  | .ltU => f.cf
  | .geU => !f.cf
  | .gtU => !f.cf && !f.zf
  | .leU => f.cf || f.zf
  | .ltS => f.sf != f.of
  | .geS => f.sf == f.of
  | .gtS => !f.zf && (f.sf == f.of)
  | .leS => f.zf || (f.sf != f.of)

/-- SSE UCOMIS under masked MXCSR exceptions. The magnitude encoding is
monotone except for NaNs. PF is not observed by our condition codes:
ZF && CF uniquely identifies unordered, ZF && !CF identifies equality. -/
def ucomisFlags (dbl : Bool) (a b : BitVec 512) : Flags :=
  let f := if dbl then Core.Ieee754.FpFormat.binary64 else .binary32
  let x := a.truncate f.width
  let y := b.truncate f.width
  let p := Core.Ieee754.x86SseProfile
  let nan := f.cmpUnordered p x y
  { zf := nan || f.cmpEq p x y, cf := nan || f.cmpLt p x y }

#guard ucomisFlags true 0x8000000000000000 0 == { zf := true }
#guard ucomisFlags false 0x7f800001 1 == { zf := true, cf := true }
#guard ucomisFlags true 0xfff0000000000000 0xbff0000000000000 == { cf := true }

/-- Region identifiers for non-stack objects (slices, structs and globals). -/
abbrev RegionId := Nat

/-- Half-open byte spans occupied by pointer fields, relative to a region base. -/
abbrev FieldSpans := List (Nat × Nat)

/-- All possible writes from byte `lo` through (exclusive) `stop` miss every field. -/
def rawWriteOK (fields : FieldSpans) (lo stop : Nat) : Bool :=
  fields.all fun f => decide (stop ≤ f.1 ∨ f.2 ≤ lo)

structure Region where
  base     : BitVec 64
  len      : Nat
  writable : Bool
  inFlight : Bool
  alive    : Bool
  bytes    : Nat → UInt8
  fields   : FieldSpans := []
  /-- Reserved contiguous virtual span (committed + PROT_NONE guard pages).
      Zero for ordinary regions; >= `2^32 * elemSize` for `guarded_u32` slices. -/
  guardLen : Nat := 0

/-- Full contiguous virtual span covered by a region (live bytes plus any MMU guard zone). -/
def Region.span (r : Region) : Nat := max r.len r.guardLen

theorem Region.len_le_span (r : Region) : r.len ≤ r.span := Nat.le_max_left _ _

theorem Region.guardLen_le_span (r : Region) : r.guardLen ≤ r.span := Nat.le_max_right _ _

/-- Concurrency is an entry grant, separate from the physical record so
    existing positional Region constructors keep their ABI. The grant follows
    the physical buffer through region renaming and read-only reborrows. -/
structure RegionSpec where
  rid : RegionId
  volatile : Bool := false
  deriving DecidableEq, Repr

/-- I/O ownership lookup needs a unique writable base, even for empty
    buffers. Read-only views may share any bytes, including their base. -/
def Region.separated (a b : Region) : Prop :=
  (a.writable = true ∨ b.writable = true) →
  a.base ≠ b.base ∧
  (0 < a.span → 0 < b.span →
    a.base.toNat + a.span ≤ b.base.toNat ∨ b.base.toNat + b.span ≤ a.base.toNat)

theorem Region.readOnly_alias (r : Region) (h : r.writable = false) : r.separated r := by
  simp [Region.separated, h]

/-- Memory maps RegionIds to regions, with non-wraparound base+len invariant. -/
structure Mem where
  regions : RegionId → Option Region
  /-- Concrete hardware stack depth delta (in bytes; 0 at entry/return). -/
  spDelta : Int := 0

/-- Check whether `[addr, addr + accessBytes)` is strictly within live, non-InFlight region `rid`. -/
def Mem.canAccess (m : Mem) (rid : RegionId) (addr : BitVec 64) (accessBytes : Nat) (isWrite : Bool) : Bool :=
  match m.regions rid with
  | none => false
  | some r =>
      r.alive && !r.inFlight && (!isWrite || r.writable) &&
      (addr.toNat ≥ r.base.toNat) &&
      (let off := addr.toNat - r.base.toNat
       off + accessBytes ≤ r.span && r.base.toNat + r.span < 2^64 &&
       (!isWrite || rawWriteOK r.fields off (off + accessBytes)))

/-- Check if ANY live, non-InFlight region covers `[addr, addr + accessBytes)` safely! -/
def Mem.hasValidRegion (m : Mem) (addr : BitVec 64) (accessBytes : Nat) (isWrite : Bool) : Prop :=
  ∃ rid, m.canAccess rid addr accessBytes isWrite = true

/-- Memory addressing operand `[base + index*scale + disp]` or `[rel global]`. -/
structure MemOp where
  base   : Option Reg := none
  index  : Option Reg := none
  scale  : Nat := 1
  disp   : Int := 0
  global : Option RegionId := none
  width  : Width := .w64
  deriving DecidableEq, Repr, BEq

/-- Compute concrete 64-bit effective address (mod 2^64) for a `MemOp`. -/
def evalMemAddr (rf : RegFile) (m : Mem) (op : MemOp) : BitVec 64 :=
  let baseVal : BitVec 64 := match op.global with
    | some gid => match m.regions gid with | some r => r.base | none => 0#64
    | none => match op.base with | some b => rf.get b | none => 0#64
  let idxVal : BitVec 64 := match op.index with
    | some ix => rf.get ix * BitVec.ofNat 64 op.scale
    | none => 0#64
  let dispBv : BitVec 64 := BitVec.ofInt 64 op.disp
  baseVal + idxVal + dispBv

/-- x86-64 unsigned `div` / signed `idiv` concrete execution: returns `none` on `#DE` hardware fault! -/
def execDivU (w : Width) (raxVal rdxVal divVal : BitVec 64) : Option (BitVec 64 × BitVec 64) :=
  let d := (readBits w divVal).toNat
  if d == 0 then none
  else
    let bits := w.bits
    let maxQ := (2 ^ bits) - 1
    let dividend : Nat :=
      if w == .w8 then (readBits .w16 raxVal).toNat
      else ((readBits w rdxVal).toNat * (2 ^ bits)) + (readBits w raxVal).toNat
    let q := dividend / d
    let r := dividend % d
    if q > maxQ then none
    else
      if w == .w8 then
        let axNew := BitVec.ofNat 64 ((r % 256) * 256 + (q % 256))
        some (writeBits .w16 raxVal axNew, rdxVal)
      else
        some (writeBits w raxVal (BitVec.ofNat 64 q), writeBits w rdxVal (BitVec.ofNat 64 r))

def toSignedInt (w : Width) (v : BitVec 64) : Int :=
  let n := (readBits w v).toNat
  let half := 2 ^ (w.bits - 1)
  if n < half then Int.ofNat n else Int.ofNat n - Int.ofNat (2 ^ w.bits)

def execDivS (w : Width) (raxVal rdxVal divVal : BitVec 64) : Option (BitVec 64 × BitVec 64) :=
  let d := toSignedInt w divVal
  if d == 0 then none
  else
    let bits := w.bits
    let half : Int := Int.ofNat (2 ^ (bits - 1))
    let minQ : Int := -half
    let maxQ : Int := half - 1
    let dividend : Int :=
      if w == .w8 then toSignedInt .w16 raxVal
      else
        let hi := toSignedInt w rdxVal
        let lo := Int.ofNat (readBits w raxVal).toNat
        hi * Int.ofNat (2 ^ bits) + lo
    let q := dividend.tdiv d
    let r := dividend.tmod d
    if q < minQ || q > maxQ then none
    else
      if w == .w8 then
        let qb := (BitVec.ofInt 64 q).toNat % 256
        let rb := (BitVec.ofInt 64 r).toNat % 256
        some (writeBits .w16 raxVal (BitVec.ofNat 64 (rb * 256 + qb)), rdxVal)
      else
        some (writeBits w raxVal (BitVec.ofInt 64 q), writeBits w rdxVal (BitVec.ofInt 64 r))

/-- Exact x86-64 sign-extension from `srcW` to 64 bits. -/
def signExtendBits (srcW : Width) (v : BitVec 64) : BitVec 64 :=
  match srcW with
  | .w8  => BitVec.signExtend 64 (v.truncate 8)
  | .w16 => BitVec.signExtend 64 (v.truncate 16)
  | .w32 => BitVec.signExtend 64 (v.truncate 32)
  | .w64 => v

/-- SIMD access sizes are separate from scalar subregister widths. -/
inductive VecWidth where
  | narrow (w : Width) | w128 | w256 | w512
  deriving DecidableEq, Repr, BEq

def VecWidth.bytes : VecWidth → Nat
  | .narrow w => w.bytes | .w128 => 16 | .w256 => 32 | .w512 => 64

structure VecMem where
  addr : MemOp
  size : VecWidth
  deriving DecidableEq, Repr, BEq

inductive MaskReg where
  | k0 | k1 | k2 | k3 | k4 | k5 | k6 | k7
  deriving DecidableEq, Repr, BEq

def MaskReg.index : MaskReg → Fin 8
  | .k0 => 0 | .k1 => 1 | .k2 => 2 | .k3 => 3
  | .k4 => 4 | .k5 => 5 | .k6 => 6 | .k7 => 7

abbrev MaskBank := Fin 8 → BitVec 64

inductive MaskWidth where
  | w16 | w32 | w64
  deriving DecidableEq, Repr, BEq

def MaskWidth.width : MaskWidth → Width
  | .w16 => .w16 | .w32 => .w32 | .w64 => .w64

inductive MaskAluOp where
  | kand | kor | kxor | knot
  deriving DecidableEq, Repr, BEq

def evalMaskAlu (op : MaskAluOp) (w : MaskWidth) (a b : BitVec 64) : BitVec 64 :=
  readBits w.width <| match op with
    | .kand => a &&& b
    | .kor  => a ||| b
    | .kxor => a ^^^ b
    | .knot => ~~~a

/-- BitVec shifts saturate at 64. BZHI reads just the low byte of the index. -/
def bzhiBits (w : Width) (src count : BitVec 64) : BitVec 64 :=
  readBits w src &&& ~~~(0xffffffffffffffff#64 <<< (count &&& 255#64))

def bzhiFlags (w : Width) (v count : BitVec 64) : Flags :=
  { cf := decide (w.bits ≤ (count &&& 255#64).toNat), zf := v == 0, sf := v.getLsbD (w.bits-1) }

inductive ScalarSrc where
  | reg (w : Width) (src : Reg)
  | mem (addr : MemOp)
  deriving DecidableEq, Repr, BEq

def ScalarSrc.width : ScalarSrc → Width
  | .reg w _ => w | .mem addr => addr.width

inductive CountOp where
  | popcnt | tzcnt | lzcnt | bsf | bsr
  deriving DecidableEq, Repr, BEq

def CountOp.isScan : CountOp → Bool
  | .bsf | .bsr => true | _ => false

def CountOp.bound (op : CountOp) (w : Width) : Nat :=
  if op.isScan then w.bits - 1 else w.bits

/-- A scan is only executed for a nonzero operand. Its last possible
    set bit is implicit if all the preceding bits were zero. -/
def countBits (op : CountOp) (w : Width) (x : BitVec 64) : Nat :=
  let indices := List.range (op.bound w)
  match op with
  | .popcnt => (indices.filter x.getLsbD).length
  | .tzcnt | .bsf => (indices.takeWhile (fun i => !x.getLsbD i)).length
  | .lzcnt => (indices.reverse.takeWhile (fun i => !x.getLsbD i)).length
  | .bsr => w.bits - 1 -
      (indices.takeWhile (fun i => !x.getLsbD (w.bits - 1 - i))).length

def swapBytes (w : Width) (x : BitVec 64) : BitVec 64 :=
  (List.range w.bytes).foldl (fun v i => (v <<< 8) ||| ((x >>> (8*i)) &&& 0xff)) 0

/-- Reflected CRC-32C, low bit first. No initial or final complement.
    Even the REX.W encoding writes a zero-extended 32-bit accumulator. -/
def crc32c (acc data : BitVec 64) (w : Width) : BitVec 64 :=
  let result := (List.range w.bits).foldl (fun (v : BitVec 32) i =>
    if v.getLsbD 0 != data.getLsbD i then (v >>> 1) ^^^ 0x82f63b78 else v >>> 1)
    (acc.truncate 32)
  result.zeroExtend 64

/-- Callee argument contract checked at safe `call` sites. -/
inductive CallArgCheck where
  | scalar
  | ptrRegion (reg : Reg) (minBytes : Nat) (needWrite : Bool) (fields : FieldSpans)
  | sliceRegion (ptrReg : Reg) (lenReg : Reg) (elemSize : Nat) (needWrite : Bool)
  deriving DecidableEq, Repr, BEq

/-- A mutable borrow preserves the field protections in the callee's view.
    Passing a pointer to a typed callee does not itself write the whole object. -/
def Mem.canBorrow (m : Mem) (maxRid : Nat) (addr : BitVec 64) (n : Nat)
    (wr : Bool) (fields : FieldSpans) : Bool :=
  (List.range maxRid).any fun rid =>
    match m.regions rid with
    | none => false
    | some r => r.alive && !r.inFlight && addr == r.base && decide (n ≤ r.len) &&
        decide (r.base.toNat + r.len < 2^64) && (!wr || (r.writable && decide (r.fields = fields)))

def CallArgCheck.holds (m : Mem) (maxRid : Nat) (rf : RegFile) : CallArgCheck → Bool
  | .scalar => true
  | .ptrRegion r n wr fields => m.canBorrow maxRid (rf.get r) n wr fields
  | .sliceRegion p l es wr => m.canBorrow maxRid (rf.get p) ((rf.get l).toNat * es) wr []

/-- Width is part of the assertion. A nonzero RAX need not have a nonzero AL. -/
structure FactReg where
  w : Width
  reg : Reg
  deriving DecidableEq, Repr, BEq

inductive AssertFact where
  | ltUnsigned (lhs rhs : FactReg)
  | leUnsigned (lhs rhs : FactReg)
  | ltConst (r : FactReg) (bound : Nat)
  | geConst (r : FactReg) (bound : Nat)
  | nonZero (r : FactReg)
  | aligned (r : FactReg) (align : BitVec 64)
  deriving DecidableEq, Repr, BEq

/-- A local call summary refers to the *incoming* register file. The
    module checker discharges it at every return, and forbids summaries on imports. -/
inductive RetFact where
  | none
  | atMost (limit : BitVec 64)
  | below (arg : Reg)
  deriving DecidableEq, Repr, BEq, Inhabited

structure RetBound where
  fact : RetFact
  cold : Bool := false
  deriving DecidableEq, Repr, BEq, Inhabited

def RetBound.none : RetBound := { fact := .none }
def RetBound.atMost (limit : BitVec 64) : RetBound := { fact := .atMost limit }
def RetBound.below (arg : Reg) : RetBound := { fact := .below arg }

/-- Private cold calls return a word in RAX. Argument setup precedes the call. -/
def RetBound.clobbers (bound : RetBound) (r : Reg) : Bool :=
  r.isCallerSaved && (r == .rax || !bound.cold)

def RetBound.accepts (entry : RegFile) (result : BitVec 64) (b : RetBound) : Bool :=
  match b.fact with
  | .none => true
  | .atMost k => decide (result ≤ k)
  | .below r => decide (result < entry.get r)

/-- Core x86-64 MIR instruction set modeled by the Lean certifier. -/
inductive Insn where
  | nop
  | assertFact (f : AssertFact)
  | movReg    (w : Width) (dst src : Reg)
  | movImm    (w : Width) (dst : Reg) (imm : Int)
  | movzxReg  (dstW srcW : Width) (dst src : Reg)
  | movzxMem  (dstW : Width) (dst : Reg) (mem : MemOp)
  | movsxReg  (dstW srcW : Width) (dst src : Reg)
  | movsxMem  (dstW : Width) (dst : Reg) (mem : MemOp)
  | cmovReg   (cond : Cond) (w : Width) (dst src : Reg)
  | loadMem   (w : Width) (dst : Reg) (mem : MemOp)
  | storeReg  (w : Width) (mem : MemOp) (src : Reg)
  | storeImm  (w : Width) (mem : MemOp) (imm : Int)
  | lea       (w : Width) (dst : Reg) (mem : MemOp)
  | aluReg    (op : AluOp) (w : Width) (dst src : Reg)
  | aluImm    (op : AluOp) (w : Width) (dst : Reg) (imm : Int)
  | imulReg   (w : Width) (dst src : Reg)
  | imulImm   (w : Width) (dst src : Reg) (imm : Int)
  | mul (w : Width) (src : Reg)
  | xchg (w : Width) (lhs rhs : Reg)
  | neg (w : Width) (dst : Reg)
  | incDec    (isInc : Bool) (w : Width) (dst : Reg)
  | cmpMem (lhs : Reg) (mem : MemOp) (reverse : Bool)
  | adcReg (sub : Bool) (w : Width) (dst src : Reg)
  /-- SETcc followed by MOVZX of the same byte, one framed instruction. -/
  | setcc (dst : Reg) (cond : Cond)
  | unary64 (dst : Reg) (rotate : Option Nat)
  | rotateCL (right : Bool) (w : Width) (dst : Reg)
  | cmpReg    (w : Width) (lhs rhs : Reg)
  | cmpImm    (w : Width) (lhs : Reg) (imm : Int)
  | testReg   (w : Width) (lhs rhs : Reg)
  | cqo       (w : Width) -- w64 = cqo, w32 = cdq
  | divU      (w : Width) (divisor : Reg)
  | divS      (w : Width) (divisor : Reg)
  | jmp       (target : Nat)
  | jcc       (cond : Cond) (target : Nat)
  | jmpTable  (idx scratch base : Reg) (defaultPc : Nat) (targets : Array Nat)
  | stackStore (r : Reg) (disp : Int) (push : Bool)
  | stackLoad  (r : Reg) (disp : Int) (pop : Bool)
  | callerStackLoad (w : Width) (dst : Reg) (callerOff : UInt32)
  | arrLoad (dstW : Width) (dst : Reg) (m : MemOp)
  | arrStore (m : MemOp) (src : Option Reg) (imm : Int)
  | bswap (w : Width) (dst : Reg)
  | count (op : CountOp) (dst : Reg) (src : ScalarSrc)
  | crc32 (dst : Reg) (src : ScalarSrc)
  | aluMem (op : AluOp) (dst : Reg) (mem : MemOp)
  | vecLoad (aligned : Bool) (mem : VecMem)
  | vecStore (aligned : Bool) (mem : VecMem)
  | vecPure
  | ucomis (dbl : Bool) (lhs rhs : Fin 32)
  | vecPtest (aligned : Bool) (mem : Option VecMem)
  | vecToGpr (dst : Reg) (dstW outBits : Width)
  | gprToVec (src : Reg)
  | bzhi (w : Width) (dst src count : Reg)
  | kmovFromGpr (w : MaskWidth) (dst : MaskReg) (src : Reg)
  | kmovToGpr (w : MaskWidth) (dst : Reg) (src : MaskReg)
  | maskAlu (op : MaskAluOp) (w : MaskWidth) (dst lhs rhs : MaskReg)
  | vecToMask (dst : MaskReg)
  | maskedMove (write : Bool) (lane : Nat) (reg : Fin 32) (mask : MaskReg) (zeroing : Bool) (mem : VecMem)
  | shrx (w : Width) (dst src count : Reg)
  | shlx (w : Width) (dst src count : Reg)
  | sarx (w : Width) (dst src count : Reg)
  | stackZero (bytes : Nat) -- fixed descending qword loop, clobbers R11 and flags
  | adjRsp    (delta : Int) -- managed prologue/epilogue stack alignment padding (`sub rsp, 8` / `add rsp, 8`)
  | callSafe (callee : String) (io : Bool) (args : List CallArgCheck) (tailCall : Bool) (bound : RetBound := .none)
  | tailCallTable (idx scratch base : Reg) (defaultCallee : String) (targets : Array String)
      (io : Bool) (args : List CallArgCheck)
  | ioSubmit  (r : Reg)
  | ioReclaim (r : Reg)
  | trap      -- `ud2` intentional safe <Check> trap
  | ret
  | unsafeOp  -- raw syscall, indirect jmp/call, direct rsp write, unknown insn -> ALWAYS faults in safe mode!
  deriving DecidableEq, Repr, BEq

/-- The certified fragment keeps stack provenance confined to RSP. Physical
    RSP is only observed by the dedicated frame, slot and vector operations.
    In particular no LEA, spill or arithmetic operand can materialize stack
    bits in an ordinary register or slot, even on a path through a join. -/
def Insn.stackSafe : Insn → Bool
  | .arrLoad _ _ m => m.index != some .rsp
  | .arrStore m src _ => src != some .rsp && m.index != some .rsp
  | .lea _ _ m => m.base != some .rsp && m.index != some .rsp
  | .movReg _ _ r | .movzxReg _ _ _ r | .movsxReg _ _ _ r | .cmovReg _ _ _ r
  | .adcReg _ _ _ r | .storeReg _ _ r | .aluReg _ _ _ r | .imulReg _ _ r | .imulImm _ _ r _
  | .mul _ r | .divU _ r | .divS _ r | .stackStore r _ _ | .gprToVec r | .cmpImm _ r _ | .cmpMem r _ _
  | .count _ _ (.reg _ r) | .crc32 _ (.reg _ r) => r != .rsp
  | .kmovFromGpr _ _ r => r != .rsp
  | .maskedMove _ _ _ _ _ m => m.addr.base != some .rsp && m.addr.index != some .rsp
  | .bzhi _ _ r c | .xchg _ r c
  | .shrx _ _ r c | .shlx _ _ r c | .sarx _ _ r c | .cmpReg _ r c | .testReg _ r c => r != .rsp && c != .rsp
  | .jmpTable idx scratch base _ _
  | .tailCallTable idx scratch base _ _ _ _ => idx != .rsp && scratch != .rsp && base != .rsp
  | .count _ _ (.mem _) | .crc32 _ (.mem _)
  | .nop | .assertFact .. | .movImm .. | .movzxMem .. | .movsxMem .. | .loadMem .. | .storeImm ..
  | .aluImm .. | .incDec .. | .setcc .. | .unary64 .. | .rotateCL .. | .cqo .. | .jmp ..
  | .jcc .. | .stackLoad .. | .bswap .. | .aluMem .. | .vecLoad .. | .vecStore .. | .vecPure | .ucomis ..
  | .vecPtest .. | .vecToGpr .. | .kmovToGpr .. | .maskAlu .. | .vecToMask .. | .stackZero .. | .adjRsp .. | .callSafe .. | .ioSubmit .. | .ioReclaim ..
  | .neg .. | .callerStackLoad .. | .trap | .ret | .unsafeOp => true

abbrev VecBank := Fin 32 → BitVec 512

/-- Vector data is opaque. Every choice of register results, stored data,
    extracted bits and PTEST flags is covered by the safety theorem. -/
structure VecResult where
  bank : VecBank := fun _ => 0
  data : BitVec 512 := 0
  flags : Flags := {}

/-- Complete concrete x86-64 machine state. -/
structure MachineState where
  pc        : Nat
  regs      : RegFile
  flags     : Flags
  mem       : Mem
  /-- Aligned qwords, addressed by signed byte offset from entry RSP.
      The physical RSP is regs.rsp + mem.spDelta. -/
  slots : Int → Option (BitVec 64) := fun _ => none
  /-- Little-endian scalar stack storage. Initial bytes are arbitrary. The
      checker reserves these ranges disjointly from spills for the whole proc. -/
  stackInit : Int → Bool := fun _ => false
  stackBytes : Int → UInt8 := fun _ => 0
  entry : RegFile := ⟨fun _ => 0#64⟩
  kregs : MaskBank := fun _ => 0
  maskOracle : Nat → MaskBank := fun _ _ => 0
  vregs : VecBank := fun _ => 0
  vecCount : Nat := 0
  vecOracle : Nat → VecResult := fun _ => {}
  /-- Arbitrary SysV frame base in units of 16 bytes, plus the return
      address residue 8. Stack slots are offsets relative to that base. -/
  stackBlock : Nat := 0
  /-- Universal oracle for arbitrary caller-saved register clobbers/return values of safe `call`s. -/
  callCount : Nat := 0
  /-- One-shot completion receipts for buffers lent to an I/O call. A call can
      return a buffer synchronously or leave it in flight. Both require reclaim. -/
  ioCompleted : BitVec 64 → Bool := fun _ => false
  callOracle : Nat → Reg → BitVec 64 := fun _ _ => 0#64

def FactReg.read (r : FactReg) (s : MachineState) : BitVec 64 :=
  readBits r.w (s.regs.get r.reg)

def concreteFact (s : MachineState) : AssertFact → Bool
  | .ltUnsigned l r => decide ((l.read s).toNat < (r.read s).toNat)
  | .leUnsigned l r => decide ((l.read s).toNat ≤ (r.read s).toNat)
  | .ltConst r n => decide ((r.read s).toNat < n)
  | .geConst r n => decide (n ≤ (r.read s).toNat)
  | .nonZero r => r.read s != 0#64
  | .aligned r n => decide n.toNat.isPowerOfTwo && (r.read s &&& (n - 1#64)) == 0#64

/-- Operational step outcome:
    - `next s'` : safe step to next state
    - `halted`  : clean `ret`
    - `trap`    : intentional safe `<Check>` abort (`ud2`)
    - `fault`   : MEMORY SAFETY OR HARDWARE TRAP VIOLATION (the thing our theorem proves IMPOSSIBLE!) -/
inductive StepResult where
  | next (s : MachineState)
  | halted
  | trap
  | fault

/-- Read little-endian bytes from memory region (when `canAccess` holds). -/
def loadBytesFromRegion (r : Region) (off : Nat) (n : Nat) : BitVec 64 :=
  let rec go (i : Nat) (acc : Nat) : Nat :=
    match i with
    | 0 => acc
    | k + 1 =>
        let b := (r.bytes (off + k)).toNat
        go k (acc * 256 + b)
  BitVec.ofNat 64 (go n 0)

/-- Write little-endian bytes to memory region. -/
def storeBytesToRegion {bits : Nat} (r : Region) (off : Nat) (n : Nat) (v : BitVec bits) : Region :=
  { r with
    bytes := fun idx =>
      if idx ≥ off && idx < off + n then
        let shift := (idx - off) * 8
        UInt8.ofNat ((v.toNat >>> shift) % 256)
      else
        r.bytes idx }

/-- Find the first valid region `< maxRid` covering `[addr, addr + accessBytes)`. -/
def findValidRegion (m : Mem) (addr : BitVec 64) (accessBytes : Nat) (isWrite : Bool) : Nat → Option (RegionId × Region)
  | 0 => none
  | k + 1 =>
      if m.canAccess k addr accessBytes isWrite then
        match m.regions k with | some r => some (k, r) | none => findValidRegion m addr accessBytes isWrite k
      else findValidRegion m addr accessBytes isWrite k

/-- Little-endian payload for a successful contiguous SIMD request.
Stack spill storage stays private to the safety projection. -/
def MachineState.vectorRead (s : MachineState) (m : VecMem) (maxRid : Nat) : Option (BitVec 512) := do
  guard (m.addr.base != some .rsp)
  let addr := evalMemAddr s.regs s.mem m.addr
  let (_,r) ← findValidRegion s.mem addr m.size.bytes false maxRid
  let off := addr.toNat - r.base.toNat
  return (List.range m.size.bytes).foldl (fun bits i =>
    bits ||| ((r.bytes (off+i)).toBitVec.zeroExtend 512 <<< (8*i))) 0

/-- If `rid < maxRid` has `m.canAccess rid addr n isWrite = true`, then `findValidRegion` succeeds! -/
theorem findValidRegion_isSome {m : Mem} {addr : BitVec 64} {n : Nat} {isWrite : Bool}
    {rid maxRid : Nat} (hlt : rid < maxRid) (hacc : m.canAccess rid addr n isWrite = true) :
    (findValidRegion m addr n isWrite maxRid).isSome = true := by
  induction maxRid with
  | zero => omega
  | succ k ih =>
      unfold findValidRegion
      by_cases hk : m.canAccess k addr n isWrite = true
      · simp only [hk, ↓reduceIte]
        unfold Mem.canAccess at hk
        cases hreg : m.regions k with
        | none => simp [hreg] at hk
        | some r => simp
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        have hlt' : rid < k := by
          have : rid ≠ k := fun heq => hk (heq ▸ hacc)
          omega
        exact ih hlt'

def keepSlots (slots : Int → Option (BitVec 64)) (sp : Int) : Int → Option (BitVec 64) :=
  fun k => if sp ≤ k then slots k else none

def setSlot (slots : Int → Option (BitVec 64)) (off : Int) (v : BitVec 64) : Int → Option (BitVec 64) :=
  fun k => if k = off then some v else slots k

def Reg.saved : List Reg := [.rbx, .rbp, .r12, .r13, .r14, .r15]

def readScalar (s : MachineState) (maxRid : Nat) : ScalarSrc → Option (BitVec 64)
  | .reg w src => some (readBits w (s.regs.get src))
  | .mem m => do
    let addr := evalMemAddr s.regs s.mem m
    let (_, r) ← findValidRegion s.mem addr m.width.bytes false maxRid
    return loadBytesFromRegion r (addr.toNat - r.base.toNat) m.width.bytes

/-- Qword loads can cross the frame boundary only for non-popping reads
    strictly above the return address. The checker also requires a declaration. -/
def invalidStackLoad (r : Reg) (disp addr : Int) (pop : Bool) : Bool :=
  r == .rsp || disp < 0 || disp ≥ 2^31 || disp % 8 != 0 || (addr + 8 > 0 && (addr < 8 || pop))

def MemOp.stackIndex (m : MemOp) (s : MachineState) : BitVec 64 :=
  match m.index with | none => 0 | some r => s.regs.get r

/-- Address relative to entry RSP, with hardware-width index scaling. -/
def MemOp.stackAddr (m : MemOp) (s : MachineState) : Int :=
  s.mem.spDelta + m.disp + (m.stackIndex s * BitVec.ofNat 64 m.scale).toNat

def MemOp.inFrame (m : MemOp) (s : MachineState) : Bool :=
  decide (s.mem.spDelta ≤ m.stackAddr s ∧ m.stackAddr s + m.width.bytes ≤ 0)

def stackRead (bytes : Int → UInt8) (off : Int) (w : Width) : BitVec 64 :=
  let value := (List.range w.bytes).foldr (fun (i : Nat) (v : Nat) => v * 256 + (bytes (off + i)).toNat) 0
  readBits w (BitVec.ofNat 64 value)

def stackWrite (bytes : Int → UInt8) (off : Int) (n : Nat) (v : BitVec 64) : Int → UInt8 :=
  fun k => if off ≤ k ∧ k < off + n then
    UInt8.ofNat (v.toNat >>> ((k - off).toNat * 8))
  else bytes k

def markBytes (old : Int → Bool) (off : Int) (n : Nat) : Int → Bool :=
  fun k => decide (off ≤ k ∧ k < off + n) || old k

def MemOp.initialized (m : MemOp) (s : MachineState) : Bool :=
  (List.range m.width.bytes).all fun i => s.stackInit (m.stackAddr s + i)

/-- Invalidate overlapping qword facts even for an unchecked concrete store. -/
def MachineState.storeArray (s : MachineState) (m : MemOp) (src : Option Reg) (imm : Int) : MachineState :=
  let off := m.stackAddr s
  let v := match src with | some r => s.regs.get r | none => BitVec.ofInt 64 imm
  { s with pc := s.pc+1, stackInit := markBytes s.stackInit off m.width.bytes,
           stackBytes := stackWrite s.stackBytes off m.width.bytes v,
           slots := fun k => if k + 8 ≤ off ∨ off + m.width.bytes ≤ k then s.slots k else none }

def VecMem.stack (m : VecMem) : Bool :=
  m.addr.base == some .rsp && m.addr.index.isNone && m.addr.global.isNone

def VecMem.inFrame (m : VecMem) (sp : Int) : Bool :=
  decide (0 ≤ m.addr.disp ∧ sp + m.addr.disp + m.size.bytes ≤ 0)

def VecMem.stackAligned (m : VecMem) (block : Nat) (sp : Int) : Bool :=
  decide ((16 * (block : Int) + 8 + sp + m.addr.disp) % m.size.bytes = 0)

def VecMem.disjoint (m : VecMem) (sp off : Int) : Bool :=
  decide (off + 8 ≤ sp + m.addr.disp ∨ sp + m.addr.disp + m.size.bytes ≤ off)

/-- Qword vector stores carry the actual low lane. Overlapping typed
    slots still lose their abstract value and capability in vecStorePost. -/
def MachineState.vecStoreSlot (s : MachineState) (m : VecMem) (k : Int) : Option (BitVec 64) :=
  if m.disjoint s.mem.spDelta k then s.slots k
  else if m.size.bytes == 8 && k == s.mem.spDelta + m.addr.disp then
    some ((s.vecOracle s.vecCount).data.truncate 64)
  else none

/-- Calls may replace every upper lane, including on a scalar cold call. -/
def MachineState.callVectors (s : MachineState) (bound : RetBound) : VecBank := fun i =>
  let out := (s.vecOracle s.vecCount).bank i
  if bound.cold && 0 < i.val && i.val ≤ 15 then
    (out &&& ~~~(0xffffffffffffffff#512)) ||| (s.vregs i &&& 0xffffffffffffffff#512)
  else out

/-- The vector payload is unconstrained, but the exact access must succeed. -/
def vecReadable (s : MachineState) (maxRid : Nat) (aligned : Bool) (m : VecMem) : Bool :=
  if m.stack then
    m.inFrame s.mem.spDelta && (!aligned || m.stackAligned s.stackBlock s.mem.spDelta)
  else
    let addr := evalMemAddr s.regs s.mem m.addr
    (!aligned || addr.toNat % m.size.bytes == 0) &&
      (findValidRegion s.mem addr m.size.bytes false maxRid).isSome

def MachineState.vecStep (s : MachineState) : MachineState :=
  { s with pc := s.pc+1, vregs := (s.vecOracle s.vecCount).bank, vecCount := s.vecCount+1 }

/-- Integer SIMD, including blends with a fourth vector register, consumes
    one oracle result without changing flags, masks, addresses or memory. -/
theorem MachineState.vecStep_effects (s : MachineState) :
    s.vecStep.vregs = (s.vecOracle s.vecCount).bank ∧
    s.vecStep.regs = s.regs ∧ s.vecStep.flags = s.flags ∧
    s.vecStep.kregs = s.kregs ∧ s.vecStep.mem = s.mem :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def MachineState.kmov (s : MachineState) (w : MaskWidth) (k : MaskReg) (r : Reg) : MachineState :=
  { s with pc := s.pc+1, kregs := fun i =>
      if i == k.index then readBits w.width (s.regs.get r) else s.kregs i }

def MachineState.putLane (s : MachineState) (reg : Fin 32) (off n : Nat) (v : BitVec 64) : MachineState :=
  let mask := (1#512 <<< (8*n)) - 1
  let bits := (s.vregs reg &&& ~~~(mask <<< (8*off))) ||| ((v.zeroExtend 512 &&& mask) <<< (8*off))
  { s with vregs := fun i => if i == reg then bits else s.vregs i }

/-- Fault suppression precedes even address validation. Each active lane
    independently checks its entire byte range, including protected fields. -/
def maskedLanes (maxRid : Nat) (wr : Bool) (lane : Nat) (reg : Fin 32)
    (k : MaskReg) (z : Bool) (m : VecMem) : Nat → MachineState → Option MachineState
  | 0, s => some s
  | j+1, s =>
    let off := j*lane
    let rest := maskedLanes maxRid wr lane reg k z m j
    if !(s.kregs k.index).getLsbD j then
      rest (if !wr && z then s.putLane reg off lane 0 else s)
    else
      let start := (evalMemAddr s.regs s.mem m.addr).toNat + off
      if start + lane ≥ 2^64 then none else
      match findValidRegion s.mem (BitVec.ofNat 64 start) lane wr maxRid with
      | none => none
      | some (rid,r) =>
        let pos := start - r.base.toNat
        if wr then
          let r' := storeBytesToRegion r pos lane (s.vregs reg >>> (8*off))
          rest { s with mem := { s.mem with regions := fun i => if i == rid then some r' else s.mem.regions i } }
        else rest (s.putLane reg off lane (loadBytesFromRegion r pos lane))

def CallArgCheck.ptr : CallArgCheck → Option Reg
  | .scalar => none
  | .ptrRegion r .. | .sliceRegion r .. => some r

def MachineState.afterCall (s : MachineState) (io : Bool) (args : List CallArgCheck)
    (addr : BitVec 64) : Bool :=
  s.ioCompleted addr || (io && args.any fun arg => arg.ptr.any (fun r => s.regs.get r == addr))

/-- One modeled machine step, with calls summarized by the caller-saved register oracle. -/
def stepConcrete (prog : Array Insn) (s : MachineState) (maxRid : Nat := 16) : StepResult :=
  match prog[s.pc]? with
  | none => .fault
  | some ins =>
      if !ins.stackSafe then .fault else
      match ins with
      | .assertFact f => if concreteFact s f then .next { s with pc := s.pc + 1 } else .fault
      | .nop => .next { s with pc := s.pc + 1 }
      | .movReg w dst src =>
          if dst == .rsp then .fault
          else .next { s with pc := s.pc + 1, regs := s.regs.write dst w (s.regs.get src) }
      | .movImm w dst imm =>
          if dst == .rsp then .fault
          else .next { s with pc := s.pc + 1, regs := s.regs.write dst w (BitVec.ofInt 64 imm) }
      | .movzxReg dstW srcW dst src =>
          if dst == .rsp then .fault
          else
            let v := readBits srcW (s.regs.get src)
            .next { s with pc := s.pc + 1, regs := s.regs.write dst dstW v }
      | .movzxMem dstW dst memOp =>
          if dst == .rsp then .fault
          else
            let addr := evalMemAddr s.regs s.mem memOp
            let n := memOp.width.bytes
            match findValidRegion s.mem addr n false maxRid with
            | none => .fault
            | some (_, r) =>
                let off := addr.toNat - r.base.toNat
                let loaded := loadBytesFromRegion r off n
                .next { s with pc := s.pc + 1, regs := s.regs.write dst dstW loaded }
      | .movsxReg dstW srcW dst src =>
          if dst == .rsp then .fault
          else
            let v := signExtendBits srcW (s.regs.get src)
            .next { s with pc := s.pc + 1, regs := s.regs.write dst dstW v }
      | .movsxMem dstW dst memOp =>
          if dst == .rsp then .fault
          else
            let addr := evalMemAddr s.regs s.mem memOp
            let n := memOp.width.bytes
            match findValidRegion s.mem addr n false maxRid with
            | none => .fault
            | some (_, r) =>
                let off := addr.toNat - r.base.toNat
                let loaded := signExtendBits memOp.width (loadBytesFromRegion r off n)
                .next { s with pc := s.pc + 1, regs := s.regs.write dst dstW loaded }
      | .cmovReg cond w dst src =>
          if dst == .rsp then .fault
          else
            let regs' :=
              if evalCond cond s.flags then s.regs.write dst w (s.regs.get src)
              else s.regs.write dst w (s.regs.get dst)
            .next { s with pc := s.pc + 1, regs := regs' }
      | .loadMem w dst memOp =>
          if dst == .rsp then .fault
          else
            let addr := evalMemAddr s.regs s.mem memOp
            let n := memOp.width.bytes
            match findValidRegion s.mem addr n false maxRid with
            | none => .fault
            | some (_, r) =>
                let off := addr.toNat - r.base.toNat
                let loaded := loadBytesFromRegion r off n
                .next { s with pc := s.pc + 1, regs := s.regs.write dst w loaded }
      | .storeReg w memOp src =>
          let addr := evalMemAddr s.regs s.mem memOp
          let n := memOp.width.bytes
          match findValidRegion s.mem addr n true maxRid with
          | none => .fault
          | some (rid, r) =>
              let off := addr.toNat - r.base.toNat
              let r' := storeBytesToRegion r off n (readBits w (s.regs.get src))
              let mem' := { s.mem with regions := fun k => if k == rid then some r' else s.mem.regions k }
              .next { s with pc := s.pc + 1, mem := mem' }
      | .storeImm _ memOp imm =>
          let addr := evalMemAddr s.regs s.mem memOp
          let n := memOp.width.bytes
          match findValidRegion s.mem addr n true maxRid with
          | none => .fault
          | some (rid, r) =>
              let off := addr.toNat - r.base.toNat
              let r' := storeBytesToRegion r off n (BitVec.ofInt 64 imm)
              let mem' := { s.mem with regions := fun k => if k == rid then some r' else s.mem.regions k }
              .next { s with pc := s.pc + 1, mem := mem' }
      | .lea w dst memOp =>
          if dst == .rsp then .fault
          else
            let addr := evalMemAddr s.regs s.mem memOp
            .next { s with pc := s.pc + 1, regs := s.regs.write dst w addr }
      | .aluReg op w dst src =>
          if dst == .rsp then .fault
          else
            let v' := evalAlu op w (s.regs.get dst) (s.regs.get src)
            let f := aluFlags op w (s.regs.get dst) (s.regs.get src) s.flags
            .next { s with pc := s.pc + 1, regs := s.regs.set dst v', flags := f }
      | .aluImm op w dst imm =>
          if dst == .rsp then .fault
          else
            let v' := evalAlu op w (s.regs.get dst) (BitVec.ofInt 64 imm)
            let f := aluFlags op w (s.regs.get dst) (BitVec.ofInt 64 imm) s.flags
            .next { s with pc := s.pc + 1, regs := s.regs.set dst v', flags := f }
      | .adcReg sub w dst src =>
          if dst == .rsp then .fault else
          let z := arithResult sub w (s.regs.get dst) (s.regs.get src) s.flags.cf
          .next { s with pc := s.pc + 1, regs := s.regs.set dst z.1, flags := z.2 }
      | .imulReg w dst src =>
          if dst == .rsp then .fault
          else
            let prod := readBits w (s.regs.get dst) * readBits w (s.regs.get src)
            .next { s with pc := s.pc + 1, regs := s.regs.write dst w prod,
                           flags := productFlags true w (s.regs.get dst) (s.regs.get src) }
      | .imulImm w dst src imm =>
          if dst == .rsp then .fault
          else
            let prod := readBits w (s.regs.get src) * readBits w (BitVec.ofInt 64 imm)
            .next { s with pc := s.pc + 1, regs := s.regs.write dst w prod,
                           flags := productFlags true w (s.regs.get src) (BitVec.ofInt 64 imm) }
      | .mul w src =>
          let prod := (readBits w (s.regs.get .rax)).toNat * (readBits w (s.regs.get src)).toNat
          let hi := BitVec.ofNat 64 (prod >>> w.bits)
          let lo := BitVec.ofNat 64 prod
          let regs := if w == .w8 then s.regs.write .rax .w16 lo else
            (s.regs.write .rax w lo).write .rdx w hi
          .next { s with pc := s.pc + 1, regs, flags := productFlags false w (s.regs.get .rax) (s.regs.get src) }
      | .xchg w l r =>
          let regs := (s.regs.write l w (s.regs.get r)).write r w (s.regs.get l)
          .next { s with pc := s.pc + 1, regs }
      | .neg w dst =>
          if dst == .rsp then .fault else
          let v := s.regs.get dst
          .next { s with pc := s.pc + 1, regs := s.regs.write dst w (0 - v),
                         flags := cmpFlags w 0 v }
      | .incDec isInc w dst =>
          if dst == .rsp then .fault
          else
            let op := if isInc then AluOp.add else AluOp.sub
            let v' := evalAlu op w (s.regs.get dst) 1#64
            let f := aluFlags op w (s.regs.get dst) 1#64 s.flags
            .next { s with pc := s.pc + 1, regs := s.regs.set dst v', flags :=  { f with cf := s.flags.cf } }
      | .cmpMem lhs memOp reverse =>
          let addr := evalMemAddr s.regs s.mem memOp
          match findValidRegion s.mem addr memOp.width.bytes false maxRid with
          | none => .fault
          | some (_, r) =>
            let loaded := loadBytesFromRegion r (addr.toNat - r.base.toNat) memOp.width.bytes
            let value := s.regs.get lhs
            let flags := if reverse then cmpFlags memOp.width loaded value else cmpFlags memOp.width value loaded
            .next { s with pc := s.pc + 1, flags }
      | .setcc dst cond =>
          if dst == .rsp then .fault else
          let result := if evalCond cond s.flags then 1#64 else 0#64
          .next { s with pc := s.pc + 1, regs := s.regs.set dst result }
      | .rotateCL right w dst =>
          if dst == .rsp then .fault else
          let n := (s.regs.get .rcx).toNat % w.bits
          let v := (s.regs.get dst).truncate w.bits
          let result := if right then v.rotateRight n else v.rotateLeft n
          let carry := if right then result.msb else result.getLsbD 0
          -- OF is defined only for count one. The checker forgets all flags.
          let overflow := result.msb != (if right then result.getLsbD (w.bits - 2) else carry)
          let flags := if n == 0 then s.flags else { s.flags with cf := carry, of := overflow }
          .next { s with pc := s.pc + 1, regs := s.regs.write dst w (result.setWidth 64), flags }
      | .unary64 dst rotate =>
          if dst == .rsp then .fault else
          let v := s.regs.get dst
          let result := match rotate with | some n => v.rotateLeft (n % 64) | none => ~~~v
          let flags := match rotate with
            | some n => if n % 64 == 0 then s.flags else
                { s.flags with cf := result.getLsbD 0, of := result.msb != result.getLsbD 0 }
            | none => s.flags
          .next { s with pc := s.pc + 1, regs := s.regs.set dst result, flags }
      | .cmpReg w lhs rhs =>
          .next { s with pc := s.pc + 1, flags := cmpFlags w (s.regs.get lhs) (s.regs.get rhs) }
      | .cmpImm w lhs imm =>
          .next { s with pc := s.pc + 1, flags := cmpFlags w (s.regs.get lhs) (BitVec.ofInt 64 imm) }
      | .testReg w lhs rhs =>
          .next { s with pc := s.pc + 1, flags := testFlags w (s.regs.get lhs) (s.regs.get rhs) }
      | .cqo w =>
          let raxV := s.regs.get .rax
          let sign := match w with
            | .w32 => if (raxV &&& 0x80000000#64) != 0#64 then 0x00000000FFFFFFFF#64 else 0#64
            | _    => if (raxV &&& 0x8000000000000000#64) != 0#64 then 0xFFFFFFFFFFFFFFFF#64 else 0#64
          .next { s with pc := s.pc + 1, regs := s.regs.set .rdx sign }
      | .divU w divisor =>
          match execDivU w (s.regs.get .rax) (s.regs.get .rdx) (s.regs.get divisor) with
          | none => .fault
          | some (newRax, newRdx) =>
              .next { s with pc := s.pc + 1, regs := (s.regs.set .rax newRax).set .rdx newRdx, flags := {} }
      | .divS w divisor =>
          match execDivS w (s.regs.get .rax) (s.regs.get .rdx) (s.regs.get divisor) with
          | none => .fault
          | some (newRax, newRdx) =>
              .next { s with pc := s.pc + 1, regs := (s.regs.set .rax newRax).set .rdx newRdx, flags := {} }
      | .jmp target =>
          .next { s with pc := target }
      | .jcc cond target =>
          let nextPc := if evalCond cond s.flags then target else s.pc + 1
          .next { s with pc := nextPc }
      | .jmpTable idx scratch base defaultPc targets =>
          let iv := s.regs.get idx
          let k := iv.toNat
          let fl := cmpFlags .w64 iv (BitVec.ofNat 64 targets.size)
          if h : k < targets.size then
            let t := targets[k]
            .next { s with pc := t,
                           regs := (s.regs.set scratch (BitVec.ofNat 64 k)).set base (BitVec.ofNat 64 t),
                           flags := fl }
          else
            .next { s with pc := defaultPc, flags := fl }
      | .stackStore r disp push =>
          let sp := if push then s.mem.spDelta - 8 else s.mem.spDelta
          let addr := sp + disp
          if disp < 0 || disp % 8 != 0 || addr + 8 > 0 then .fault else
          .next { s with pc := s.pc + 1, slots := setSlot s.slots addr (s.regs.get r),
                         mem := { s.mem with spDelta := sp } }
      | .stackLoad r disp pop =>
          let addr := s.mem.spDelta + disp
          let sp := if pop then s.mem.spDelta + 8 else s.mem.spDelta
          if invalidStackLoad r disp addr pop then .fault else
          match s.slots addr with
          | none => .fault
          | some v =>
            .next { s with pc := s.pc + 1, regs := s.regs.set r v, slots := keepSlots s.slots sp,
                           stackInit := fun k => decide (sp ≤ k) && s.stackInit k,
                           mem := { s.mem with spDelta := sp } }
      | .callerStackLoad w dst off =>
          -- Unlike a local spill, this offset is relative to entry RSP + 8.
          let addr : Int := 8 + off.toNat
          if invalidStackLoad dst (addr - s.mem.spDelta) addr false then .fault else
          match s.slots addr with
          | none => .fault
          | some v => .next { s with pc := s.pc + 1, regs := s.regs.write dst w v }
      | .arrLoad w dst m =>
          if dst == .rsp || !m.inFrame s || !m.initialized s then .fault else
          let v := stackRead s.stackBytes (m.stackAddr s) m.width
          .next { s with pc := s.pc+1, regs := s.regs.write dst w v }
      | .arrStore m src imm =>
          if !m.inFrame s then .fault else
          .next (s.storeArray m src imm)
      | .stackZero n =>
          if s.mem.spDelta + n > 0 then .fault else
          .next { s with pc := s.pc+1, regs := s.regs.set .r11 0, flags := { zf := true, cf := s.flags.cf },
                         stackInit := markBytes s.stackInit s.mem.spDelta n,
                         stackBytes := stackWrite s.stackBytes s.mem.spDelta n 0,
                         slots := fun k => if k + 8 ≤ s.mem.spDelta ∨ s.mem.spDelta + n ≤ k then s.slots k else none }
      | .adjRsp delta =>
          let sp := s.mem.spDelta + delta
          .next { s with pc := s.pc + 1, slots := keepSlots s.slots (max sp s.mem.spDelta),
                         stackInit := fun k => decide (max sp s.mem.spDelta ≤ k) && s.stackInit k,
                         mem := { s.mem with spDelta := sp },
                         flags := aluFlags (if delta < 0 then .sub else .add) .w64 (s.regs.get .rsp + BitVec.ofInt 64 s.mem.spDelta)
                           (BitVec.ofNat 64 delta.natAbs) s.flags }
      | .bswap w dst =>
          if dst == .rsp then .fault else
          .next { s with pc := s.pc+1, regs := s.regs.write dst w (swapBytes w (s.regs.get dst)) }
      | .count op dst src =>
          if dst == .rsp then .fault else
          match readScalar s maxRid src with
          | none => .fault
          | some x =>
            -- Reject the architecturally undefined destination of BSF/BSR on zero.
            if op.isScan && x == 0 then .fault else
            let v := BitVec.ofNat 64 (countBits op src.width x)
            let flags : Flags := match op with
              | .bsf | .bsr | .popcnt => { zf := x == 0 }
              | .tzcnt | .lzcnt => { cf := x == 0, zf := v == 0 }
            .next { s with pc := s.pc+1, regs := s.regs.write dst src.width v, flags }
      | .crc32 dst src =>
          if dst == .rsp then .fault else
          match readScalar s maxRid src with
          | none => .fault
          | some x =>
            .next { s with pc := s.pc+1, regs := s.regs.write dst .w32 (crc32c (s.regs.get dst) x src.width) }
      | .aluMem op dst m =>
          if dst == .rsp then .fault else
          match readScalar s maxRid (.mem m) with
          | none => .fault
          | some x =>
            .next { s with pc := s.pc+1, regs := s.regs.set dst (evalAlu op m.width (s.regs.get dst) x),
                           flags := aluFlags op m.width (s.regs.get dst) x s.flags }
      | .vecPure => .next s.vecStep
      | .ucomis dbl l r =>
          .next { s with pc := s.pc+1, flags := ucomisFlags dbl (s.vregs l) (s.vregs r) }
      | .gprToVec src => if src == .rsp then .fault else .next s.vecStep
      | .vecLoad aligned m =>
          if vecReadable s maxRid aligned m then .next s.vecStep else .fault
      | .vecPtest aligned mem =>
          if mem.all (vecReadable s maxRid aligned) then
            .next { s with pc := s.pc+1, flags := (s.vecOracle s.vecCount).flags, vecCount := s.vecCount+1 }
          else .fault
      | .vecToGpr dst dstW outBits =>
          if dst == .rsp then .fault else
          let v := readBits outBits ((s.vecOracle s.vecCount).data.truncate 64)
          .next { s with pc := s.pc+1, regs := s.regs.write dst dstW v, vecCount := s.vecCount+1 }
      | .vecStore aligned m =>
          let post := { s with pc := s.pc+1, vecCount := s.vecCount+1 }
          if m.stack then
            if m.inFrame s.mem.spDelta && (!aligned || m.stackAligned s.stackBlock s.mem.spDelta) then
              .next { post with slots := s.vecStoreSlot m }
            else .fault
          else
            let addr := evalMemAddr s.regs s.mem m.addr
            if aligned && addr.toNat % m.size.bytes != 0 then .fault else
            match findValidRegion s.mem addr m.size.bytes true maxRid with
            | none => .fault
            | some (rid, r) =>
              let r' := storeBytesToRegion r (addr.toNat - r.base.toNat) m.size.bytes (s.vecOracle s.vecCount).data
              .next { post with mem := { s.mem with regions := fun k => if k == rid then some r' else s.mem.regions k } }
      | .bzhi w dst src count =>
          if dst == .rsp then .fault else
          let v := bzhiBits w (s.regs.get src) (s.regs.get count)
          .next { s with pc := s.pc+1, regs := s.regs.set dst v, flags := bzhiFlags w v (s.regs.get count) }
      | .kmovFromGpr w k r => .next (s.kmov w k r)
      | .kmovToGpr w dst k =>
          if dst == .rsp then .fault else
          let dstW := if w == .w64 then Width.w64 else .w32
          .next { s with pc := s.pc+1, regs := s.regs.write dst dstW (readBits w.width (s.kregs k.index)) }
      | .maskAlu op w dst lhs rhs =>
          let v := evalMaskAlu op w (s.kregs lhs.index) (s.kregs rhs.index)
          .next { s with pc := s.pc+1, kregs := fun i => if i == dst.index then v else s.kregs i }
      | .vecToMask dst =>
          let m := (s.vecOracle s.vecCount).data.truncate 64
          .next { s with pc := s.pc+1, kregs := fun i => if i == dst.index then m else s.kregs i, vecCount := s.vecCount+1 }
      | .maskedMove wr lane reg k z m =>
          match maskedLanes maxRid wr lane reg k z m (m.size.bytes / lane) s with
          | none => .fault
          | some t => .next { t with pc := s.pc+1 }
      | .shrx w dst src count =>
          if dst == .rsp then .fault else
          .next { s with pc := s.pc + 1, regs := s.regs.set dst (evalAlu .shr w (s.regs.get src) (s.regs.get count)) }
      | .shlx w dst src count =>
          if dst == .rsp then .fault else
          .next { s with pc := s.pc + 1, regs := s.regs.set dst (evalAlu .shl w (s.regs.get src) (s.regs.get count)) }
      | .sarx w dst src count =>
          if dst == .rsp then .fault else
          .next { s with pc := s.pc + 1, regs := s.regs.set dst (evalAlu .sar w (s.regs.get src) (s.regs.get count)) }
      | .callSafe _ io argChecks _ bound =>
          let argsOk := argChecks.all (CallArgCheck.holds s.mem maxRid s.regs)
          if !argsOk then .fault
          else
            let clobber := s.callOracle s.callCount
            let regs' : RegFile := ⟨fun r => if bound.clobbers r then clobber r else s.regs.get r⟩
            -- Only the single-procedure model consults an oracle. A real
            -- internal return is shown to take the next branch in writeBack_preserves.
            if !bound.accepts s.regs (clobber .rax) then .trap else
            .next { s with pc := s.pc + 1, regs := regs', flags := {}, callCount := s.callCount + 1,
                           kregs := s.maskOracle s.callCount, ioCompleted := s.afterCall io argChecks,
                           vregs := s.callVectors bound, vecCount := s.vecCount+1 }
      | .tailCallTable idx scratch base _ targets _ argChecks =>
          if idx == .rsp || scratch == .rsp || base == .rsp ||
             idx == scratch || idx == base || scratch == base ||
             targets.isEmpty || targets.size > 4096 ||
             s.mem.spDelta != 0 ||
             !(Reg.saved.all fun r => s.regs.get r == s.entry.get r) ||
             !(argChecks.all (CallArgCheck.holds s.mem maxRid s.regs)) then .fault
          else .halted
      | .ioSubmit r =>
          let addr := s.regs.get r
          let rec mark (i : Nat) (m : Mem) : Option Mem :=
            match i with
            | 0 => none
            | k + 1 =>
                match m.regions k with
                | some reg =>
                    if reg.alive && !reg.inFlight && addr == reg.base then
                      some { m with regions := fun j => if j == k then some { reg with inFlight := true } else m.regions j }
                    else mark k m
                | none => mark k m
          match mark maxRid s.mem with
          | none => .fault
          | some mem' => .next { s with pc := s.pc + 1, mem := mem' }
      | .ioReclaim r =>
          let addr := s.regs.get r
          let rec unmark (i : Nat) (m : Mem) : Option Mem :=
            match i with
            | 0 => none
            | k + 1 =>
                match m.regions k with
                | some reg =>
                    if reg.alive && (reg.inFlight || s.ioCompleted addr) && addr == reg.base then
                      some { m with regions := fun j => if j == k then some { reg with inFlight := false } else m.regions j }
                    else unmark k m
                | none => unmark k m
          match unmark maxRid s.mem with
          | none => .fault
          | some mem' => .next { s with pc := s.pc + 1, mem := mem', ioCompleted := fun a => a != addr && s.ioCompleted a }
      | .trap => .trap
      | .ret =>
          if s.mem.spDelta != 0 || !(Reg.saved.all fun r => s.regs.get r == s.entry.get r) then .fault
          else .halted
      | .unsafeOp => .fault

end MallowCert
