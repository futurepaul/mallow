import Lean
import MallowCert.Core.ArithFlags

open MallowCert.Core.ArithFlags

/-! ## Automated Module Audit (0 sorry, 0 forbidden axioms, strict standard axioms) -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut stated := 0
  let mut used : List Name := []
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `MallowCert.Core.ArithFlags do continue
    if ci matches .axiomInfo _ then throwError "Unexpected axiom {name}"
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete declaration {name}"
    if ci.isTheorem then
      total := total + 1
      if (← Elab.Command.liftCoreM (findDeclarationRanges? name)).isSome then stated := stated + 1
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
        unless used.contains ax do used := ax :: used
  unless stated > 0 do throwError "Missing ArithFlags theorems"
  logInfo m!"Audited {total} ArithFlags theorems ({stated} in source), 0 sorry, 0 forbidden axioms"
  logInfo m!"Axioms used {used}"

/-! ## Headline Theorem Axiom Printouts -/

#print axioms addOvfS_iff_int
#print axioms addOvfS_exact
#print axioms addOvfS_comm
#print axioms addOvfS_eq_xor_and_msb
#print axioms subOvfS_iff_int
#print axioms subOvfS_exact
#print axioms subOvfS_slt
#print axioms subOvfS_eq_xor_and_msb
#print axioms negOvfS_iff_intMin
#print axioms mulOvfS_iff_int
#print axioms mulOvfS_exact
#print axioms mulOvfS_comm
#print axioms mulOvfS_eq_arm64_hi
#print axioms addCarryU_exact
#print axioms addOvfU_iff_nat
#print axioms addOvfU_cf_eq_lt
#print axioms addCarryU_wasm_eq
#print axioms addCarryU_chain
#print axioms addCarryLimbs_exact
#print axioms addCarryU_256_exact
#print axioms subBorrowU_exact
#print axioms subOvfU_iff_nat
#print axioms subBorrowU_arm64_polarity
#print axioms subBorrowU_wasm_eq
#print axioms arm64SubCarryLimbs_polarity
#print axioms subOvfS_eq_arm64_v
#print axioms subBorrowU_chain
#print axioms subBorrowLimbs_exact
#print axioms subBorrowU_256_exact
#print axioms mulOvfU_iff_nat
#print axioms mulOvfU_exact
#print axioms mulOvfU_exact_split
#print axioms mulOvfU_eq_wide_ne_zext

/-! ## Exhaustive 8-bit (`256 × 256`) Truth-Table Verification -/

private def checkAll8 : Bool := Id.run do
  for i in [:256] do
    let a : BitVec 8 := BitVec.ofNat 8 i
    for j in [:256] do
      let b : BitVec 8 := BitVec.ofNat 8 j
      -- Signed addition overflow + exactness + branchless Wasm32 formula
      let (sa, sao) := addOvfS a b
      if sao != decide (a.toInt + b.toInt < -128 ∨ a.toInt + b.toInt ≥ 128) then return false
      if !sao && sa.toInt != a.toInt + b.toInt then return false
      if ((a ^^^ sa) &&& (b ^^^ sa)).msb != sao then return false
      -- Signed subtraction overflow + exactness + signed lt + ARM64 V + branchless Wasm32 formula
      let (ss, sso) := subOvfS a b
      if sso != decide (a.toInt - b.toInt < -128 ∨ a.toInt - b.toInt ≥ 128) then return false
      if !sso && ss.toInt != a.toInt - b.toInt then return false
      if (ss.msb != sso) != a.slt b then return false
      if (arm64AddWithCarry a (~~~b) true).2.2 != sso then return false
      if ((a ^^^ b) &&& (a ^^^ ss)).msb != sso then return false
      -- Signed multiplication overflow + exactness + ARM64 SMULH/ASR equivalence
      let (sm, smo) := mulOvfS a b
      if smo != decide (a.toInt * b.toInt < -128 ∨ a.toInt * b.toInt ≥ 128) then return false
      if !smo && sm.toInt != a.toInt * b.toInt then return false
      if smo != (mulHiS a b != (a * b).sshiftRight 7) then return false
      -- Unsigned multiplication overflow + exactness + ARM64 UMULL/uxtw equivalence
      let (um, umo) := mulOvfU a b
      if umo != decide (a.toNat * b.toNat ≥ 256) then return false
      if !umo && um.toNat != a.toNat * b.toNat then return false
      if umo != ((a * b).zeroExtend 16 != a.zeroExtend 16 * b.zeroExtend 16) then return false
      -- Unsigned add-with-carry & sub-with-borrow (both carry/borrow-in values) + ARM64 polarity
      for cin in [false, true] do
        let (ac, aco) := addCarryU a b cin
        if ac.toNat + (if aco then 256 else 0) != a.toNat + b.toNat + (if cin then 1 else 0) then
          return false
        let (sb, sbo) := subBorrowU a b cin
        if (sb.toNat : Int) - (if sbo then 256 else 0) !=
            (a.toNat : Int) - (b.toNat : Int) - (if cin then 1 else 0) then
          return false
        if arm64SubCarryU a b (!cin) != (sb, !sbo) then return false
        let s1 := a + b
        let s2 := s1 + (if cin then 1 else 0)
        if (s2, decide (s1 < a) || decide (s2 < s1)) != (ac, aco) then return false
        let d1 := a - b
        let d2 := d1 - (if cin then 1 else 0)
        if (d2, decide (a < b) || decide (d1 < (if cin then 1 else 0))) != (sb, sbo) then return false
      if (addOvfU a b).2 != decide (a + b < a) then return false
  return true

#guard checkAll8

/-! ## Boundary Truth-Table Witnesses Across Widths `8, 16, 32, 64` -/

private def checkBoundaryWidth (n : Nat) : Bool :=
  let intMin : BitVec n := BitVec.intMin n
  let intMax : BitVec n := BitVec.intMax n
  let negOne : BitVec n := BitVec.allOnes n
  let uintMax : BitVec n := BitVec.allOnes n
  let zero : BitVec n := 0
  let one : BitVec n := 1
  let samples : List (BitVec n) :=
    [intMin, intMin + 1, intMax, intMax - 1, negOne, zero, one, 2, -2, uintMax - 1]
  samples.all fun a =>
    samples.all fun b =>
      let (sa, sao) := addOvfS a b
      let (ss, sso) := subOvfS a b
      let (sm, smo) := mulOvfS a b
      let (um, umo) := mulOvfU a b
      let (ac0, aco0) := addCarryU a b false
      let (ac1, aco1) := addCarryU a b true
      let (sb0, sbo0) := subBorrowU a b false
      let (sb1, sbo1) := subBorrowU a b true
      (sao == decide (outOfSignedRange n (a.toInt + b.toInt))) &&
      (sao || sa.toInt == a.toInt + b.toInt) &&
      (sso == decide (outOfSignedRange n (a.toInt - b.toInt))) &&
      (sso || ss.toInt == a.toInt - b.toInt) &&
      ((ss.msb != sso) == a.slt b) &&
      ((arm64AddWithCarry a (~~~b) true).2.2 == sso) &&
      (smo == decide (outOfSignedRange n (a.toInt * b.toInt))) &&
      (smo || sm.toInt == a.toInt * b.toInt) &&
      (smo == (mulHiS a b != (a * b).sshiftRight (n - 1))) &&
      (umo == decide (a.toNat * b.toNat ≥ 2 ^ n)) &&
      (umo || um.toNat == a.toNat * b.toNat) &&
      (ac0.toNat + (if aco0 then 2 ^ n else 0) == a.toNat + b.toNat) &&
      (ac1.toNat + (if aco1 then 2 ^ n else 0) == a.toNat + b.toNat + 1) &&
      (aco0 == decide (a + b < a)) &&
      ((sb0.toNat : Int) - (if sbo0 then (2 ^ n : Int) else 0) == (a.toNat : Int) - (b.toNat : Int)) &&
      ((sb1.toNat : Int) - (if sbo1 then (2 ^ n : Int) else 0) == (a.toNat : Int) - (b.toNat : Int) - 1) &&
      (arm64SubCarryU a b true == (sb0, !sbo0)) &&
      (arm64SubCarryU a b false == (sb1, !sbo1))

#guard checkBoundaryWidth 8
#guard checkBoundaryWidth 16
#guard checkBoundaryWidth 32
#guard checkBoundaryWidth 64

-- Explicit signed/unsigned corner-case witnesses across all four widths
#guard (addOvfS (BitVec.intMax 8) 1).2 && (addOvfS (BitVec.intMax 8) 1).1 == BitVec.intMin 8
#guard (addOvfS (BitVec.intMin 8) (-1)).2 && (addOvfS (BitVec.intMin 8) (-1)).1 == BitVec.intMax 8
#guard (subOvfS (BitVec.intMin 16) 1).2 && (subOvfS 0 (BitVec.intMin 16)).2
#guard !(subOvfS (-1 : BitVec 16) (BitVec.intMin 16)).2
#guard (mulOvfS (BitVec.intMin 32) (-1)).2 && (mulOvfS (BitVec.intMin 32) (BitVec.intMin 32)).2
#guard (mulOvfS (BitVec.intMin 64) (-1)).2 && (mulOvfS (BitVec.intMax 64) 2).2
#guard !(mulOvfS (BitVec.intMin 64) 1).2 && !(mulOvfS (BitVec.intMax 64) (-1)).2
#guard (negOvfS (BitVec.intMin 64)).2 && !(negOvfS (BitVec.intMax 64)).2
#guard (addOvfU (BitVec.allOnes 64) 1) == (0, true)
#guard (subOvfU (0 : BitVec 64) 1) == (BitVec.allOnes 64, true)
#guard (subBorrowU (0 : BitVec 64) 0 true) == (BitVec.allOnes 64, true)
#guard (subBorrowU (0 : BitVec 64) (BitVec.allOnes 64) true) == (0, true)
#guard (arm64SubCarryU (0 : BitVec 64) 1 true) == (BitVec.allOnes 64, false)
#guard (arm64SubCarryU (1 : BitVec 64) 1 true) == (0, true)
#guard (mulOvfU (BitVec.allOnes 64) 2).2 && !(mulOvfU (0x100000000#64) (0xffffffff#64)).2
#guard (mulOvfU (0x100000000#64) (0x100000000#64)) == (0, true)

-- Multi-limb 256-bit `adc` / `sbb` / ARM64 `sbcs` full carry/borrow ripple checks
#guard
  let max := BitVec.allOnes 64
  addCarry256 max max max max 1 0 0 0 false == ((0, 0, 0, 0), true)

#guard
  let max := BitVec.allOnes 64
  addCarry256 max max max max 0 0 0 0 true == ((0, 0, 0, 0), true)

#guard
  let max := BitVec.allOnes 64
  subBorrow256 0 0 0 0 1 0 0 0 false == ((max, max, max, max), true)

#guard
  let max := BitVec.allOnes 64
  subBorrow256 0 0 0 0 0 0 0 0 true == ((max, max, max, max), true)

#guard
  let as := [0#64, 0#64, 0#64, 1#64]
  let bs := [1#64, 0#64, 0#64, 0#64]
  let (rs, bout) := subBorrowLimbs as bs false
  let (rsArm, cOut) := arm64SubCarryLimbs as bs true
  rs == [BitVec.allOnes 64, BitVec.allOnes 64, BitVec.allOnes 64, 0#64] &&
  !bout && rsArm == rs && cOut == !bout
