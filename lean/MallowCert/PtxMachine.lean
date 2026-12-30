/- Safety projection of PTX. Data returned by *any* global/shared read,
   floating-point arithmetic or shuffle is opaque. In particular, racing
   writes cannot invalidate a certificate. An opaque address, branch, trap
   guard or divisor fails closed. No floating-point accuracy or data-race
   freedom is asserted. Launches are 1-D, with actual device byte addresses. -/
import MallowCert.PtxMach
import MallowCert.Domain

namespace MallowCert.Ptx

structure Buffer where
  name : String
  base : Nat
  count : Nat
  stride : Nat
  writable : Bool
  deriving BEq, Repr

def Buffer.bytes (b : Buffer) := b.count * b.stride

structure Launch where
  blocks : Nat
  buffers : List Buffer
  /-- Exact integer parameter values. Floating parameters remain opaque. -/
  scalars : List (String × Nat) := []
  fuel : Nat := 4096
  deriving Repr

inductive Region where
  | global (buf : Buffer)
  | shared (name : String) (bytes : Nat)
  deriving BEq, Repr

def Region.base : Region → Nat
  | .global b => b.base
  | .shared .. => 0

def Region.bytes : Region → Nat
  | .global b => b.bytes
  | .shared _ n => n

def Region.writable : Region → Bool
  | .global b => b.writable
  | .shared .. => true

def Region.isShared : Region → Bool
  | .global .. => false
  | .shared .. => true

def PtxType.bytes : PtxType → Nat
  | .pred | .u8 | .s8 => 1
  | .u16 | .s16 | .b16 | .f16 => 2
  | .u32 | .s32 | .b32 | .f32 => 4
  | .u64 | .s64 | .b64 => 8
  | .v4_u32 | .v4_f32 => 16

def PtxType.modulus (t : PtxType) := if t == .pred then 2 else 2 ^ (8 * t.bytes)
def PtxType.signed (t : PtxType) := [.s8,.s16,.s32,.s64].contains t
def PtxType.floating (t : PtxType) := [.f16,.f32,.v4_f32].contains t

/-- An exact per-lane value, with provenance for pointers. The varying bit
    propagates local-id dependencies through ALU operations and predicates. -/
structure Value where
  bits : Option Nat
  varying : Bool
  origin : Option Region := none
  deriving Inhabited, Repr

def unknown : Value := ⟨none,true,none⟩
def literal (n : Nat) : Value := ⟨some n,false,none⟩
def pointer (r : Region) : Value := ⟨some 0,false,some r⟩

structure Access where
  space : Space
  region : Region
  offset : Nat
  ty : PtxType
  write : Bool
  deriving Repr

def Access.width (x : Access) := x.ty.bytes

/-- Events retain the exact sync PC, including repeated visits in a loop.
    Full-mask shuffles conservatively require the whole CTA to participate. -/
inductive Event where
  | access (a : Access)
  | divide (divisor : Nat) (overflow : Bool)
  | sync (pc : Nat)
  | branch (pc : Nat) (varying taken : Bool)
  | trap
  deriving Repr

def Event.syncPC : Event → Option Nat
  | .sync pc => some pc
  | .access .. | .divide .. | .branch .. | .trap => none

structure Lane where
  tid : Nat
  cta : Nat
  pc : Nat := 0
  active : Bool := true
  varyingPC : Bool := false
  regs : List (PtxReg × Value) := []
  events : List Event := []

def Lane.put (l : Lane) (r : PtxReg) (v : Value) : Lane :=
  -- Implicit flows count too: a literal assigned in just one branch
  -- may differ across lanes, even after they reconverge.
  {l with regs := (r,{v with varying := v.varying || l.varyingPC}) :: l.regs}
def Lane.emit (l : Lane) (e : Event) : Lane := {l with events := e :: l.events}

def Lane.get (l : Lane) (r : PtxReg) : Value :=
  ((l.regs.find? (·.1 == r)).map Prod.snd).getD unknown

def Lane.read (l : Lane) (m : PtxModule) : Arg → Value
  | .reg r => l.get r
  | .floatBits .. => unknown
  | .imm n => literal n
  | .symbol s =>
    match m.shared.lookup s with
    | some bytes => pointer (.shared s bytes)
    | none => unknown
  | .special sp =>
    match sp with
    | .tid_x => ⟨some l.tid,true,none⟩
    | .ctaid_x => literal l.cta
    | .ntid_x => literal m.threads
    | .tid_y | .tid_z | .ctaid_y | .ctaid_z => literal 0
    | .ntid_y | .ntid_z => literal 1

def Value.number (v : Value) : Option Nat := if v.origin.isSome then none else v.bits

def Lane.test (l : Lane) : Option PtxPred → Option (Bool × Bool)
  | none => some (true,false)
  | some (.positive r) => (l.get r).number.map fun n => (n != 0,(l.get r).varying)
  | some (.negative r) => (l.get r).number.map fun n => (n == 0,(l.get r).varying)

def parameter (a : Launch) (t : PtxType) (name : String) : Option Value := do
  for b in a.buffers do
    if name == "param_" ++ b.name ++ "_ptr" then
      guard (t == .u64)
      return pointer (.global b)
    if name == "param_" ++ b.name ++ "_len" then
      guard (t == .u64)
      return literal b.count
  if t.floating then return ⟨none,false,none⟩
  let n ← a.scalars.lookup name
  guard (n < t.modulus)
  return literal n

def asInt (t : PtxType) (x : Nat) : Int :=
  let n := x % t.modulus
  if t.signed && n ≥ t.modulus / 2 then Int.ofNat n - t.modulus else Int.ofNat n

def compareValue (c : Cmp) (t : PtxType) (a b : Value) : Value := Id.run do
  if t.floating then return unknown
  let some x := a.number | return unknown
  let some y := b.number | return unknown
  let u := asInt t x
  let v := asInt t y
  let yes : Bool := match c with
    | .eq => u == v
    | .ne | .neu => u != v
    | .lt => u < v
    | .le => u ≤ v
    | .gt => u > v
    | .ge => u ≥ v
  return ⟨some (if yes then 1 else 0), a.varying || b.varying, none⟩

def aluValue (op : Op) (t : PtxType) (vs : List Value) : Value := Id.run do
  let a := vs[0]?.getD unknown
  let b := vs[1]?.getD unknown
  let c := vs[2]?.getD unknown
  let varying := vs.any (·.varying)
  if t.floating then return ⟨none,varying,none⟩
  if op == .mov && t.bytes == 8 && a.origin.isSome then return a
  if op == .selp then
    let some cond := c.number | return unknown
    let val := if cond != 0 then a else b
    if val.origin.isSome && t.bytes != 8 then return unknown
    if val.origin.isSome then return {val with varying}
    return ⟨val.bits.map (· % t.modulus),varying,none⟩
  if op == .addOp && t == .u64 && a.origin.isSome then
    let some offset := a.bits | return unknown
    let some delta := b.number | return unknown
    -- Keep the *unwrapped* offset, so that wraparound never regains authority.
    return ⟨some (offset + delta),varying,a.origin⟩
  let some raw := a.number | return unknown
  let m := t.modulus
  let x := raw % m
  let out := fun n => Value.mk (some (n % m)) varying none
  if op == .mov then return out x
  if op == .neg then return out (m - x)
  if op == .notOp then return out (m - 1 - x)
  let some rhs := b.number | return unknown
  let y := rhs % m
  match op with
  | .addOp => return out (x + y)
  | .subOp => return out (x + m - y)
  | .mul_lo | .mulOp => return out (x * y)
  | .mul_wide =>
    if t != .u32 then return unknown
    return ⟨some (x * y),varying,none⟩
  | .mad_lo =>
    let some z := c.number | return unknown
    return out (x * y + z)
  | .andOp => return out (x &&& y)
  | .orOp => return out (x ||| y)
  | .xorOp => return out (x ^^^ y)
  | .shl => return out (x <<< min (8*t.bytes) y)
  | .shr => return out (((asInt t x >>> min (8*t.bytes) y) % m).toNat)
  | .minOp => return out (if asInt t x < asInt t y then x else y)
  | .maxOp => return out (if asInt t x > asInt t y then x else y)
  | .divOp | .rem =>
    let z := if op == .divOp then (asInt t x).tdiv (asInt t y) else (asInt t x).tmod (asInt t y)
    return out ((z % m).toNat)
  | .mov | .selp | .neg | .notOp | .div_rn | .fma_rn | .rsqrt_approx | .rcp_approx
  | .ex2_approx | .sqrt_rn | .sin_approx | .cos_approx | .lg2_approx | .sqrt_approx
  | .absOp | .clz | .popc | .brev => return unknown

def step (m : PtxModule) (a : Launch) (l : Lane) : Option Lane := do
  let next := {l with pc := l.pc + 1}
  let read := l.read m
  match ← m.code[l.pc]? with
  | .ret => return {next with active := false}
  | .label .. => return next
  | .trap p =>
    let (hit,_) ← l.test p
    return if hit then (next.emit .trap) else next
  | .barrier => return next.emit (.sync l.pc)
  | .warp _op d _args =>
    guard (m.threads % 32 == 0)
    return (next.put d unknown).emit (.sync l.pc)
  | .bra p dest =>
    let (hit,varying) ← l.test p
    let n := {next with varyingPC := l.varyingPC || varying}
    let n := n.emit (.branch l.pc varying hit)
    if !hit then return n
    let pc ← m.code.findIdx? (· == .label dest)
    return {n with pc}
  | .param t d name =>
    guard (m.params.contains (t,name))
    return next.put d (← parameter a t name)
  | .unpack lo hi _src => return (next.put lo unknown).put hi unknown
  | .cvt _ dt st d src =>
    let v := read src
    let bits := if dt.floating || st.floating then none else
      v.number.map fun x => (asInt st x % dt.modulus).toNat
    return next.put d ⟨bits,v.varying,none⟩
  | .setp cmp t d x y => return next.put d (compareValue cmp t (read x) (read y))
  | .alu op t d args =>
    let vs := args.map read
    let result := next.put d (aluValue op t vs)
    if (op == .divOp || op == .rem) && !t.floating then
      let y := (← (← vs[1]?).number) % t.modulus
      let x := (← vs[0]?).number
      let overflow := t.signed && y == t.modulus - 1 &&
        (x.map (fun n => n % t.modulus == t.modulus / 2)).getD true
      return result.emit (.divide y overflow)
    return result
  | .mem w sp t addr rs =>
    let v := l.get addr
    let r ← v.origin
    let offset ← v.bits
    guard (rs.length == (if t.bytes == 16 then 4 else 1))
    let n := next.emit (.access ⟨sp,r,offset,t,w⟩)
    return if w then n else rs.foldl (fun lane d => lane.put d unknown) n

/-- Fuel exhaustion, falling off the entry and unresolved control fail
    certification. Only an actual ret ends a successful execution. -/
def runLane (m : PtxModule) (a : Launch) : Nat → Lane → Option (List Event)
  | 0, l => if l.active then none else some l.events.reverse
  | n+1, l => if l.active then (step m a l).bind (runLane m a n) else some l.events.reverse

def laneTrace (m : PtxModule) (a : Launch) (cta tid : Nat) :=
  runLane m a a.fuel { tid, cta }

def syncs (es : List Event) := es.filterMap Event.syncPC

/-- Global memory is shared across CTAs, shared arrays are CTA-local.
    The data abstraction allows every possible byte on a store and read. -/
structure PtxMachine (n : Nat) where
  remaining : Fin n → List Event
  globalMem : Nat → UInt8
  sharedMem : String → Nat → UInt8

def PtxMachine.active {n} (s : PtxMachine n) (i : Fin n) := !(s.remaining i).isEmpty

def PtxMachine.commit {n} (s : PtxMachine n) (e : Event) (data : Nat → UInt8) : PtxMachine n :=
  match e with
  | .access a =>
    let start := a.region.base + a.offset
    let update := fun (old : Nat → UInt8) (p : Nat) =>
      if a.write && start ≤ p && p < start + a.width then data (p - start) else old p
    match a.region with
    | .global .. => {s with globalMem := update s.globalMem}
    | .shared name _size =>
      {s with sharedMem := fun k => if k == name then update (s.sharedMem k) else s.sharedMem k}
  | .sync .. | .branch .. | .divide .. | .trap => s

/-- Arbitrary interleavings between rendezvous. No lane can cross a barrier
    alone, including when another lane has already returned. -/
inductive Step {n : Nat} (s : PtxMachine n) : PtxMachine n → Prop where
  | localStep (i : Fin n) (e : Event) (tail : List Event) (data : Nat → UInt8)
      (head : s.remaining i = e :: tail) (localOnly : e.syncPC = none) :
      Step s {s.commit e data with remaining := fun j => if j = i then tail else s.remaining j}
  | rendezvous (pc : Nat) (tails : Fin n → List Event)
      (all : ∀ i, s.remaining i = .sync pc :: tails i) :
      Step s {s with remaining := tails}

end MallowCert.Ptx
