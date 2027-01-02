import MallowCert.Core.ArithFlags
import MallowCert.Arm64.Crypto
import MallowCert.Core.ScalarFp

namespace MallowCert.Arm64

abbrev X := BitVec 64
abbrev Q := BitVec 128

structure NZCV where
  n : Bool := false
  z : Bool := false
  c : Bool := false
  v : Bool := false

def Carry.withInput : Carry → Bool
  | .adcs | .sbcs | .adcs32 | .sbcs32 => true
  | _ => false

def Carry.width : Carry → Arm64Width
  | .adds32 | .subs32 | .adcs32 | .sbcs32 => .w32
  | _ => .w64

/-- AddWithCarry. For subtraction C means no borrow. -/
def carryResult (op : Carry) (a b : X) (c : Bool) : X × NZCV :=
  let sub := op == .subs || op == .sbcs || op == .subs32 || op == .sbcs32
  let cin := if op.withInput then c else sub
  let lhs := a.truncate op.width.bits
  let rhs := b.truncate op.width.bits
  let (x,cout,ov) := Core.ArithFlags.arm64AddWithCarry lhs (if sub then ~~~rhs else rhs) cin
  (x.zeroExtend 64, ⟨x.msb, x == 0, cout, ov⟩)

def NZCV.holds (f : NZCV) : Arm64Cond → Bool
  | .eq => f.z | .ne => !f.z | .hs => f.c | .lo => !f.c
  | .mi => f.n | .pl => !f.n | .vs => f.v | .vc => !f.v
  | .hi => f.c && !f.z | .ls => !f.c || f.z
  | .ge => f.n == f.v | .lt => f.n != f.v
  | .gt => !f.z && f.n == f.v | .le => f.z || f.n != f.v

/-- The stack interval is reserved exclusively for the activation chain.
    All views use one physical byte map, including overlapping immutable views. -/
structure Image where
  code : Array Arm64Insn
  base : Nat := 0
  resolve : String → Option X := fun _ => none
  regions : List Region := []
  stackLo : Nat
  stackHi : Nat
  -- Proof parameter only. Execution, address checks and the loader contract
  -- ignore this mask. The concurrent proof instantiates it from entry grants.
  shared : Nat → Bool := fun _ => false

structure State where
  x : Arm64Reg → X := fun _ => 0
  sp : X
  nzcv : NZCV := {}
  v : Arm64VReg → Q := fun _ => 0
  pc : Nat := 0
  bytes : Nat → UInt8 := fun _ => 0
  initialized : Nat → Bool := fun _ => false

def State.read (s : State) (r : Arm64Reg) : X :=
  if r == .sp then s.sp else if r == .xzr then 0 else s.x r

def clip (w : Arm64Width) (a : X) : X :=
  if w == .w32 then a &&& 0xffffffff else a

def signed (w : Arm64Width) (a : X) : X :=
  if w == .w32 then (a.truncate 32).signExtend 64 else a

def State.put (s : State) (r : Arm64Reg) (a : X) : State :=
  if r == .sp then { s with sp := a }
  else if r == .xzr then s else { s with x := fun t => if t == r then a else s.x t }

def State.putV (s : State) (r : Arm64VReg) (a : Q) : State :=
  { s with v := fun t => if t == r then a else s.v t }

def flags (w : Arm64Width) (test : Bool) (l r : X) : NZCV :=
  let a := clip w l
  let b := clip w r
  let y := if test then a &&& b else clip w (a - b)
  let sign := fun (x : X) => x.getLsbD (w.bits - 1)
  ⟨sign y, y == 0, !test && a >= b, !test && sign a != sign b && sign a != sign y⟩

def aluResult (w : Arm64Width) (l r : X) (op : Alu) : X :=
  let a := clip w l
  let b := clip w r
  let k := b.toNat % w.bits
  clip w (match op with
    | .add => a + b | .sub => a - b | .mul => a * b
    | .smulh => Core.ArithFlags.mulHiS a b
    | .smull => (signed .w32 a) * (signed .w32 b)
    | .umull => (clip .w32 a) * (clip .w32 b)
    | .umulh => BitVec.ofNat 64 (a.toNat * b.toNat / 2^64)
    | .and => a &&& b | .orr => a ||| b | .eor => a ^^^ b
    | .lsl => a <<< k | .lsr => a >>> k | .asr => (signed w a).sshiftRight k
    | .udiv => a / b | .sdiv => (signed w a).sdiv (signed w b))

def extend (a : X) : Ext → X
  | .uxtb => a &&& 255 | .uxth => a &&& 65535
  | .sxtb => (a.truncate 8).signExtend 64 | .sxth => (a.truncate 16).signExtend 64
  | .sxtw => signed .w32 a

def byteAt (a : X) (i : Nat) : X := (a >>> (8*i)) &&& 255

/-- Result of a one-source bit operation on the low `w.bits` bits. -/
def bitResult (op : BitOp) (w : Arm64Width) (a : X) : X :=
  let a := clip w a
  let bytes := w.bits / 8
  match op with
  | .rbit => if w == .w32 then (a.truncate 32).reverse.zeroExtend 64 else a.reverse
  | .clz => if w == .w32 then (a.truncate 32).clz.zeroExtend 64 else a.clz
  | .rev => (List.range bytes).foldl (fun acc i => acc ||| (byteAt a (bytes-1-i) <<< (8*i))) 0
  | .rev16 => (List.range bytes).foldl (fun acc i => acc ||| (byteAt a (i ^^^ 1) <<< (8*i))) 0

def popByte (b : X) : Nat := (List.range 8).foldl (fun n i => n + (if b.getLsbD i then 1 else 0)) 0

/-- CNT and ADDV of eight byte lanes. Both clear the upper half of Vd. -/
def vec8Result (op : Vec8) (a : Q) : Q :=
  let lane := fun i => byteAt (a.truncate 64) i
  match op with
  | .cnt => (List.range 8).foldl (fun acc i => acc ||| (BitVec.ofNat 128 (popByte (lane i)) <<< (8*i))) 0
  | .addv => BitVec.ofNat 128 (((List.range 8).foldl (fun n i => n + (lane i).toNat) 0) % 256)

-- Default FP environment. Keep each operand at binary32, including the
-- single rounding of FMLA. FMIN/FMAX propagate NaNs and order signed zeros.
private def extremum (lo : Bool) (a b : Float32) : Float32 :=
  if a.isNaN || b.isNaN then a + b
  else if a == b then Float32.ofBits (if lo then a.toBits ||| b.toBits else a.toBits &&& b.toBits)
  else if (a < b) == lo then a else b

private def lanes (bits count : Nat) (f : Nat → Int) : Q :=
  (List.range count).foldl (fun acc i =>
    acc ||| ((BitVec.ofInt bits (f i)).zeroExtend 128 <<< (bits*i))) 0

private def lane (a : Q) (bits i : Nat) : Nat :=
  ((a >>> (bits*i)).truncate bits).toNat

private def signedLane (a : Q) (bits i : Nat) : Int :=
  ((a >>> (bits*i)).truncate bits).toInt

/-- TBL wraps the implicit second table register modulo 32. -/
def tableNext (op : Neon) (n : Arm64VReg) : Arm64VReg :=
  if op == .tbl2 then vecRegs[(n.code.toNat + 1) % 32]?.getD .v0 else n

def Lanes.width : Lanes → Core.Simd.LaneWidth
  | .b8 | .b16 => .b8 | .h4 | .h8 => .w16 | .s2 | .s4 => .d32 | .d2 => .q64

/-- The 64-bit arrangements clear the high half of Q. -/
def integerResult (op : Core.Simd.Bin) (arr : Lanes) (a b : Q) : Q :=
  let x := Core.Simd.binary .v128 arr.width op (a.zeroExtend 512) (b.zeroExtend 512)
  if arr.full then x.truncate 128 else (x.truncate 64).zeroExtend 128

def neonResult (op : Neon) (arr : Lanes) (d a b : Q) (next : Q := 0) : Q :=
  let w := arr.bits
  let count := (if arr.full then 128 else 64) / w
  let pick := fun i => if i % 2 == 0 then a else b
  let lo := fun (x : Q) => if arr.full then x else x &&& 0xffffffffffffffff
  match op with
  | .tbl | .tbl2 => lanes 8 count fun i =>
    let j := lane b 8 i
    if j < 16 then lane a 8 j else if op == .tbl2 && j < 32 then lane next 8 (j-16) else 0
  | .zip1 | .zip2 => lanes w count fun i =>
    lane (pick i) w (i/2 + if op == .zip2 then count/2 else 0)
  | .uzp1 | .uzp2 => lanes w count fun i =>
    lane (if i < count/2 then a else b) w (2*i % count + if op == .uzp2 then 1 else 0)
  | .trn1 | .trn2 => lanes w count fun i =>
    lane (pick i) w (2*(i/2) + if op == .trn2 then 1 else 0)
  | .umull | .umull2 | .umlal | .umlsl | .smlal => lanes (2*w) (64/w) fun i =>
    let j := i + if op == .umull2 then 64/w else 0
    let prod := lane a w j * lane b w j
    let acc : Int := lane d (2*w) i
    if op == .smlal then acc + signedLane a w j * signedLane b w j
    else if op == .umlal then acc + prod else if op == .umlsl then acc - prod else prod
  | .udot | .usdot => lanes 32 (count/4) fun i =>
    (List.range 4).foldl (fun acc k =>
      let j := 4*i + k
      let y : Int := if op == .usdot then signedLane b 8 j else lane b 8 j
      acc + (lane a 8 j : Int) * y) (lane d 32 i)
  | .and => integerResult .and arr a b
  | .orr => integerResult .or arr a b
  | .eor => integerResult .xor arr a b
  | .cmeq => integerResult .cmpeq arr a b
  | .bsl => lo ((d &&& a) ||| (~~~d &&& b))
  | .fadd | .fmin | .fmax | .fmul | .fmla => lanes 32 4 fun i =>
    let x := Float32.ofBits (lane a 32 i).toUInt32
    let y := Float32.ofBits (lane b 32 i).toUInt32
    let z := if op == .fadd then x + y else if op == .fmul then x * y
      else if op == .fmla then x.fma y (Float32.ofBits (lane d 32 i).toUInt32)
      else extremum (op == .fmin) x y
    z.toBits.toNat
  | .sqrdmulh => lanes w count fun i =>
    let limit : Int := 2^(w-1)
    min (limit-1) ((2 * signedLane a w i * signedLane b w i + limit) / (2*limit))
  | .add => integerResult .add arr a b
  | .sub => integerResult .sub arr a b
  | .urhadd => lanes w count fun i => (lane a w i + lane b w i + 1) / 2
  | .uqadd => integerResult .satAddU arr a b
  | .uqsub => integerResult .satSubU arr a b
  | .uabd => integerResult .absDiff arr a b
  | .umin => integerResult .minU arr a b
  | .umax => integerResult .maxU arr a b
  | .cmhi => integerResult .cmpgtU arr a b

def extractResult (full : Bool) (a b : Q) (k : Nat) : Q :=
  let count := if full then 16 else 8
  lanes 8 count fun i => if i+k < count then lane a 8 (i+k) else lane b 8 (i+k-count)

def shiftVResult (op : VShift) (d a : Q) (imm : Nat) : Q :=
  let w := shiftWidth imm
  match op with
  | .lane kind full =>
    let k := if op.left then imm - w else 2*w - imm
    lanes w ((if full then 128 else 64) / w) fun i =>
      let x := lane a w i
      match kind with
      | .shl => x <<< k
      | .ushr => x >>> k
      | .sshr => signedLane a w i / 2^k
      | .sli => (x <<< k) ||| (lane d w i % 2^k)
      | .sri => (x >>> k) ||| ((lane d w i >>> (w-k)) <<< (w-k))
  | .uxtl => lanes (2*w) (64/w) fun i => lane a w i
  | .sqrshrun | .sqrshrun2 =>
    let k := 2*w - imm
    let narrowed := lanes w (64/w) fun i =>
      min (2^w-1) (max 0 ((signedLane a (2*w) i + 2^(k-1)) / 2^k))
    if op == .sqrshrun2 then (d &&& 0xffffffffffffffff) ||| (narrowed <<< 64) else narrowed

def loadBytes (bytes : Nat → UInt8) (p size : Nat) : Q :=
  (List.range size).foldl (fun acc i =>
    acc ||| (BitVec.ofNat 128 (bytes (p+i)).toNat <<< (8*i))) 0

def State.load (s : State) := loadBytes s.bytes

def State.store (s : State) (p size : Nat) (a : Q) : State :=
  { s with
    bytes := fun i => if p ≤ i ∧ i < p + size then
      (a >>> (8 * (i-p))).toNat.toUInt8 else s.bytes i
    initialized := fun i => (p ≤ i && i < p + size) || s.initialized i }

def Image.access (im : Image) (s : State) (p size : Nat) (write : Bool) : Bool :=
  (s.sp.toNat ≤ p && p + size ≤ im.stackHi &&
    (write || (List.range size).all fun i => s.initialized (p+i))) || im.regions.any fun r =>
    r.alive && !r.inFlight && r.base.toNat ≤ p && p + size ≤ r.base.toNat + r.span &&
    (!write || (r.writable && rawWriteOK r.fields (p-r.base.toNat) (p+size-r.base.toNat)))

def address (im : Image) (s : State) (n : Arm64Reg) (off : Offset)
    (size : Nat) (write : Bool) : Option Nat := do
  guard (n != .xzr)
  let p ← match off with
    | .scaled u => pure ((s.read n).toNat + u.toNat * size)
    | .unscaled k => do
      let x := Int.ofNat (s.read n).toNat + k.toInt
      guard (0 ≤ x)
      pure x.toNat
    | .index r scale => do
      guard (r != .sp)
      pure ((s.read n).toNat + (s.read r).toNat * (if scale then size else 1))
  guard (p + size < 2^64 && im.access s p size write)
  return p

def Access.shape : Access → Nat × Bool × Bool
  | .ldr w => (w.bits/8, false, false) | .str w => (w.bits/8, true, false)
  | .ldrb => (1,false,false) | .strb => (1,true,false)
  | .ldrh => (2,false,false) | .strh => (2,true,false)
  | .ldrsb => (1,false,true) | .ldrsh => (2,false,true) | .ldrsw => (4,false,true)

def branch (s : State) (take : Bool) (delta : Int) : Option State := do
  let target := Int.ofNat s.pc + (if take then 4 * delta else 4)
  guard (0 ≤ target && target < 2^64)
  return { s with pc := target.toNat }

open Core.Ieee754

def ScalarFP.scalar : ScalarFP → Core.ScalarFp.Op
  | .fadd => .add | .fsub => .sub | .fmul => .mul | .fdiv => .div
  | .fmin => .min | .fmax => .max

def FPExpr.row (w : Arm64Width) (d : Arm64VReg) : FPExpr → Option Core.ScalarFp.Row
  | .binary op n m => some ⟨op.scalar,w == .w64,d.code.toNat,n.code.toNat,m.code.toNat,0⟩
  | .fma n m a => some ⟨.fma,w == .w64,d.code.toNat,n.code.toNat,m.code.toNat,a.code.toNat⟩
  | .unary .sqrt n => some ⟨.sqrt,w == .w64,d.code.toNat,n.code.toNat,0,0⟩
  | .unary .neg n => some ⟨.neg,w == .w64,d.code.toNat,n.code.toNat,0,0⟩
  | .unary .convert n => some ⟨.convert,w == .w64,d.code.toNat,n.code.toNat,0,0⟩
  | _ => none

def fpFormat (w : Arm64Width) := Core.ScalarFp.format (w == .w64)

-- FRINTM, FRINTP and FRINTZ remain opaque to the scalar IEEE checker.
private def roundIntegral (w : Arm64Width) (op : FPUnary) (x : Q) : Q :=
  if w == .w32 then
    let a := Float32.ofBits x.toNat.toUInt32
    let v := match op with
      | .floor => a.floor | .ceil => a.ceil | _ => if a < 0 then a.ceil else a.floor
    BitVec.ofNat 128 v.toBits.toNat
  else
    let a := Float.ofBits x.toNat.toUInt64
    let v := match op with
      | .floor => a.floor | .ceil => a.ceil | _ => if a < 0 then a.ceil else a.floor
    BitVec.ofNat 128 v.toBits.toNat

def evalFP (s : State) (w : Arm64Width) (expr : FPExpr) : Q :=
  let bits := fun n => (clip w ((s.v n).truncate 64)).zeroExtend 128
  let read := fun n => (s.v n).truncate 64
  let compute := fun (op : Core.ScalarFp.Op) x y z =>
    (op.eval arm64DefaultProfile (fpFormat w) x y z).zeroExtend 128
  match expr with
  | .bits n => (clip w (s.read n)).zeroExtend 128
  | .select n m c => bits (if s.nzcv.holds c then n else m)
  | .unary .mov n => bits n
  | .unary .neg n => compute .neg (read n) 0 0
  | .unary .sqrt n => compute .sqrt (read n) 0 0
  | .unary .convert n => compute .convert (read n) 0 0
  | .unary op n => roundIntegral w op (s.v n)
  | .binary op n m => compute op.scalar (read n) (read m) 0
  | .fma n m a => compute .fma (read n) (read m) (read a)
  | .int u iw n =>
    let a := (s.read n).truncate iw.bits
    ((fpFormat w).fromInt .rne (if u then a.toNat else a.toInt)).zeroExtend 128

def fpFlags (s : State) (w : Arm64Width) (n : Arm64VReg) (m : Option Arm64VReg) : NZCV :=
  let f := fpFormat w
  let a := (s.v n).truncate f.width
  let b := ((m.map s.v).getD 0).truncate f.width
  let p := arm64DefaultProfile
  let lt := f.cmpLt p a b
  ⟨lt,f.cmpEq p a b,!lt,f.cmpUnordered p a b⟩

def fpInteger (s : State) (w iw : Arm64Width) (u : Bool) (n : Arm64VReg) : X :=
  let f := fpFormat w
  (f.trunc arm64DefaultProfile iw.bits (!u) ((s.v n).truncate f.width)).zeroExtend 64

/-- Checked small step. Undefined encodings, unresolved references,
    wrapped addresses and Mallow division by zero have no successful step.
    A64 itself returns zero for a zero divisor. BRK has no successor either:
    `exec` below distinguishes that deliberate stop from a fault. -/
def step (im : Image) (s : State) (i : Arm64Insn) : Option State := do
  guard i.valid
  let t := { s with pc := s.pc + 4 }
  let r := s.read
  let write := fun (w : Arm64Width) (d : Arm64Reg) (v : X) => t.put d (clip w v)
  match i with
  | .crypto2 op d n => return t.putV d (crypto2Result op (s.v d) (s.v n))
  | .crypto3 op d n m => return t.putV d (crypto3Result op (s.v d) (s.v n) (s.v m))
  | .carry op d n m =>
    let z := carryResult op (r n) (r m) s.nzcv.c
    return ({t with nzcv := z.2} : State).put d z.1
  | .tb nz n bit k => branch s ((r n).getLsbD bit.toNat == nz) k.toInt
  | .alu op w d n m =>
    guard (!(op == .udiv || op == .sdiv) || clip w (r m) != 0)
    return t.put d (aluResult w (r n) (r m) op)
  | .shiftImm op w d n k => return t.put d (aluResult w (r n) (k.zeroExtend 64) op)
  | .addShift w d n m k =>
    return write w d (r n + (r m <<< k.toNat))
  | .adjustSP sub m => return { t with sp := if sub then s.sp - r m else s.sp + r m }
  | .mvn w d n => return write w d (~~~(r n))
  | .bitOne xor d n => return write .w32 d (if xor then r n ^^^ 1 else r n &&& 1)
  | .addImm sub w d n k =>
    let v := k.zeroExtend 64
    return write w d (if sub then r n - v else r n + v)
  | .madd sub w d n m a =>
    let p := r n * r m
    return write w d (if sub then r a - p else r a + p)
  | .mov w d n =>
    return write w d (r n)
  | .movz w d k hw | .movk w d k hw =>
    let shift := hw.toNat * 16
    let prev := if let .movk .. := i then r d &&& ~~~(65535#64 <<< shift) else 0
    return write w d (prev ||| (BitVec.ofNat 64 k.toNat <<< shift))
  | .cmpSigned sxtw n m =>
    let rhs := if sxtw then extend (r m) .sxtw else (r m).sshiftRight 63
    return { t with nzcv := flags .w64 false (r n) rhs }
  | .cmp w n m | .tst w n m =>
    return { t with nzcv := flags w (if let .tst .. := i then true else false) (r n) (r m) }
  | .cmpImm w n k =>
    return { t with nzcv := flags w false (r n) (k.zeroExtend 64) }
  | .tstByte n =>
    return { t with nzcv := flags .w32 true (r n) 255 }
  | .cset w d c =>
    return write w d (if s.nzcv.holds c then 1 else 0)
  | .csel w d n m c =>
    return write w d (r (if s.nzcv.holds c then n else m))
  | .extend e d n =>
    return t.put d (extend (r n) e)
  | .mem op a n off =>
    let size := op.shape.1
    let store := op.shape.2.1
    let sx := op.shape.2.2
    let p ← address im s n off size store
    if store then return t.store p size ((r a).zeroExtend 128)
    let v := s.load p size
    return t.put a (if sx then (v.truncate (size*8)).signExtend 64 else v.truncate 64)
  | .ldrQ a n off =>
    let p ← address im s n off 16 false
    return t.putV a (s.load p 16)
  | .strQ a n off =>
    let p ← address im s n off 16 true
    return t.store p 16 (s.v a)
  | .stp a b =>
    guard (im.stackLo + 16 ≤ s.sp.toNat)
    let p := s.sp.toNat - 16
    return ({ t with sp := s.sp - 16 } : State).store p 16 ((r b) ++ (r a))
  | .ldp a b =>
    guard (s.sp.toNat + 16 ≤ im.stackHi)
    let v := s.load s.sp.toNat 16
    let u := (t.put a (v.truncate 64)).put b ((v >>> 64).truncate 64)
    return { u with sp := s.sp + 16 }
  | .b k => branch s true k.toInt
  | .bCond c k => branch s (s.nzcv.holds c) k.toInt
  | .cbz w n k | .cbnz w n k =>
    let zero := clip w (r n) == 0
    branch s (if let .cbz .. := i then zero else !zero) k.toInt
  | .tbnz63 n k =>
    branch s (r n).msb k.toInt
  | .bl name =>
    let target ← im.resolve name
    return { t.put .x30 (BitVec.ofNat 64 t.pc) with pc := target.toNat }
  | .ret => return { t with pc := (r .x30).toNat }
  | .adrp d name =>
    let p ← im.resolve name
    return t.put d (p &&& 0xfffffffffffff000)
  | .addLo12 d n name =>
    let p ← im.resolve name
    return t.put d (r n + (p &&& 4095))
  | .adr d delta =>
    let addr := Int.ofNat s.pc + delta.toInt
    guard (0 ≤ addr && addr < 2^64)
    return t.put d (BitVec.ofNat 64 addr.toNat)
  | .br n =>
    let target := (r n).toNat
    guard (im.base ≤ target && target % 4 == 0 && (target - im.base) / 4 < im.code.size)
    return { s with pc := target }
  | .brk _ => none
  | .memF w store a n off =>
    let size := w.bits/8
    let p ← address im s n off size store
    return if store then t.store p size (s.v a) else t.putV a (s.load p size)
  | .fp w d expr => return t.putV d (evalFP s w expr)
  | .fcmp w n m => return { t with nzcv := fpFlags s w n m }
  | .fromF w d n => return write w d ((s.v n).truncate 64)
  | .fcvtz w iw u d n => return t.put d (fpInteger s w iw u n)
  | .neon op arr d n m =>
    return t.putV d (neonResult op arr (s.v d) (s.v n) (s.v m) (s.v (tableNext op n)))
  | .extractV full d n m k => return t.putV d (extractResult full (s.v n) (s.v m) k.toNat)
  | .shiftV op d n imm => return t.putV d (shiftVResult op (s.v d) (s.v n) imm.toNat)
  | .bitop op w d n => return t.put d (bitResult op w (r n))
  | .vec8 op d n => return t.putV d (vec8Result op (s.v n))

/-- `trap` is the synchronous debug exception of a violated `requires` or
    `check`. It carries the unchanged state: BRK writes no register, no flag
    and no memory. `fault` is what the certifier must exclude. -/
inductive Outcome where
  | next (s : State)
  | trap (s : State) (code : UInt16)
  | fault

def exec (im : Image) (s : State) (i : Arm64Insn) : Outcome :=
  match i with
  | .brk k => .trap s k
  | i => match step im s i with
    | some t => .next t
    | none => .fault

theorem exec_step {im : Image} {s t : State} {i : Arm64Insn} (h : step im s i = some t) :
    exec im s i = .next t := by
  cases i <;> simp only [exec, h]
  simp [step] at h

/-- Execution ends at BRK. No later state is reachable through it. -/
theorem brk_terminal (im : Image) (s : State) (k : UInt16) :
    exec im s (.brk k) = .trap s k ∧ ∀ t, step im s (.brk k) ≠ some t := by
  simp [exec, step]

end MallowCert.Arm64
