import MallowCert.Arm64Mach

namespace MallowCert.Arm64

abbrev X := BitVec 64
abbrev Q := BitVec 128

structure NZCV where
  n : Bool := false
  z : Bool := false
  c : Bool := false
  v : Bool := false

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

structure State where
  x : Arm64Reg → X := fun _ => 0
  sp : X
  nzcv : NZCV := {}
  v : Arm64VReg → Q := fun _ => 0
  pc : Nat := 0
  bytes : Nat → UInt8 := fun _ => 0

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
    | .and => a &&& b | .orr => a ||| b | .eor => a ^^^ b
    | .lsl => a <<< k | .lsr => a >>> k | .asr => (signed w a).sshiftRight k
    | .udiv => a / b | .sdiv => (signed w a).sdiv (signed w b))

def extend (a : X) : Ext → X
  | .uxtb => a &&& 255 | .uxth => a &&& 65535
  | .sxtb => (a.truncate 8).signExtend 64 | .sxth => (a.truncate 16).signExtend 64
  | .sxtw => signed .w32 a

-- Default FP environment. Keep each operand at binary32, including the
-- single rounding of FMLA. FMIN/FMAX propagate NaNs and order signed zeros.
private def extremum (lo : Bool) (a b : Float32) : Float32 :=
  if a.isNaN || b.isNaN then a + b
  else if a == b then Float32.ofBits (if lo then a.toBits ||| b.toBits else a.toBits &&& b.toBits)
  else if (a < b) == lo then a else b

private def lane (op : Neon) (d a b : UInt32) : UInt32 :=
  let x := Float32.ofBits a
  let y := Float32.ofBits b
  match op with
  | .add16b => (a + b) &&& 255
  | .add4s => a + b
  | .fadd4s => (x + y).toBits
  | .fmin4s => (extremum true x y).toBits
  | .fmax4s => (extremum false x y).toBits
  | .fmul4s => (x * y).toBits
  | .fmla4s => (x.fma y (Float32.ofBits d)).toBits

def neonResult (op : Neon) (d a b : Q) : Q :=
  let bits := if op == .add16b then 8 else 32
  (List.range (128 / bits)).foldl (fun acc i =>
    let get := fun (x : Q) => (x >>> (i * bits)).toNat.toUInt32
    acc ||| (BitVec.ofNat 128 (lane op (get d) (get a) (get b)).toNat <<< (i * bits))) 0

def loadBytes (bytes : Nat → UInt8) (p size : Nat) : Q :=
  (List.range size).foldl (fun acc i =>
    acc ||| (BitVec.ofNat 128 (bytes (p+i)).toNat <<< (8*i))) 0

def State.load (s : State) := loadBytes s.bytes

def State.store (s : State) (p size : Nat) (a : Q) : State :=
  { s with bytes := fun i => if p ≤ i ∧ i < p + size then
      (a >>> (8 * (i-p))).toNat.toUInt8 else s.bytes i }

def Image.access (im : Image) (s : State) (p size : Nat) (write : Bool) : Bool :=
  (s.sp.toNat ≤ p && p + size ≤ im.stackHi) || im.regions.any fun r =>
    r.alive && !r.inFlight && r.base.toNat ≤ p && p + size ≤ r.base.toNat + r.len &&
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

private def State.single (s : State) (n : Arm64VReg) : Float32 :=
  Float32.ofBits (s.v n).toNat.toUInt32

private def State.putSingle (s : State) (d : Arm64VReg) (a : Float32) : State :=
  s.putV d (BitVec.ofNat 128 a.toBits.toNat)

private def scalarResult (a b : Float32) : ScalarFP → Float32
  | .fadd => a + b | .fsub => a - b | .fmul => a * b | .fdiv => a / b
  | .fmin => extremum true a b | .fmax => extremum false a b

/-- Checked small step. Undefined encodings, unresolved references, traps,
    wrapped addresses and Mallow division by zero have no successful step.
    A64 itself returns zero for a zero divisor. -/
def step (im : Image) (s : State) (i : Arm64Insn) : Option State := do
  guard i.valid
  let t := { s with pc := s.pc + 4 }
  let r := s.read
  let write := fun (w : Arm64Width) (d : Arm64Reg) (v : X) => t.put d (clip w v)
  match i with
  | .alu op w d n m =>
    guard (!(op == .udiv || op == .sdiv) || clip w (r m) != 0)
    return t.put d (aluResult w (r n) (r m) op)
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
  | .brk _ => none
  | .memS store a n off =>
    let p ← address im s n off 4 store
    return if store then t.store p 4 (s.v a) else t.putV a (s.load p 4)
  | .scalar op d n m => return t.putSingle d (scalarResult (s.single n) (s.single m) op)
  | .fmadd d n m a => return t.putSingle d ((s.single n).fma (s.single m) (s.single a))
  | .fneg d n => return t.putSingle d (-(s.single n))
  | .fsqrt d n => return t.putSingle d (s.single n).sqrt
  | .fcmp n m =>
    let a := s.single n
    let b := (m.map s.single).getD 0
    let unordered := a.isNaN || b.isNaN
    return { t with nzcv := ⟨decide (a < b), a == b, unordered || a ≥ b, unordered⟩ }
  | .fmov d n => return t.putV d (s.v n &&& 0xffffffff)
  | .toS d n => return t.putV d ((clip .w32 (r n)).zeroExtend 128)
  | .fromS d n => return write .w32 d ((s.v n).truncate 64)
  | .cvtf u d n =>
    let a := (r n).toNat.toUInt64
    return t.putSingle d (if u then a.toFloat32 else a.toInt64.toFloat32)
  | .fcvtz u d n =>
    let a := s.single n
    return t.put d (if u then BitVec.ofNat 64 a.toUInt64.toNat else BitVec.ofInt 64 a.toInt64.toInt)
  | .neon op d n m => return t.putV d (neonResult op (s.v d) (s.v n) (s.v m))

end MallowCert.Arm64
