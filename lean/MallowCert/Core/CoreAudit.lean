import Lean
import MallowCert.Core.ScalarFp
import MallowCert.Core.ColdFrame
import MallowCert.Core.Requires
import MallowCert.Core.CfgTv
import MallowCert.Core.Caps
import MallowCert.Core.ConstTime

open MallowCert MallowCert.Core
#print axioms MallowCert.Core.ColdFrame.refine_path
#print axioms MallowCert.Core.ColdFrame.native_restored

-- Every declaration is complete, and every theorem uses only the three core axioms.
open Lean in
run_cmd do
  let env ← getEnv
  let modules := [`MallowCert.Core.Requires, `MallowCert.Core.CfgTv, `MallowCert.Core.Abi, `MallowCert.Core.DiffGraph, `MallowCert.Core.Caps, `MallowCert.Core.ConstTime, `MallowCert.Core.ScalarFp, `MallowCert.Core.ColdFrame]
  let mut total : Nat := 0
  let mut stated : Nat := 0
  let mut seen : List Name := []
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let module := env.header.moduleNames[idx.toNat]!
    unless modules.contains module do continue
    unless seen.contains module do seen := module :: seen
    if ci matches .axiomInfo _ then throwError "Unexpected Core axiom {name}"
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete Core declaration {name}"
    if ci.isTheorem then
      total := total + 1
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
      if (← Elab.Command.liftCoreM (findDeclarationRanges? name)).isSome then stated := stated + 1
  unless seen.length == modules.length do throwError "A Core module is missing from the audit: {seen}"
  logInfo m!"Audited {total} Core theorems, 0 forbidden axioms, 0 unexpected axioms, 0 sorry ({stated} stated in source, the rest generated)"

-- A renamed or weakened headline theorem should break here, not in a later lane.
example := @CfgTv.cfgTv_simulation
#print axioms MallowCert.Core.CfgTv.cfgTv_simulation
example := @placeParams_aligned
example := @placeParams_no_overlap
example := @placeParams_gp_regs_disjoint
example := @placeParams_fp_regs_disjoint
example := @placeParams_in_bounds
example := @DiffGraph.refineCmp_sound
example := @DiffGraph.pruneDead_complete
example := @accessInBounds_sound
example := @reload_sound
example := @CallerCapSpec.slots_sound
example := @flowJoin_assoc
example := @flowJoin_comm
example := @flowJoin_le
example := @ct_trace_eq_of_low_equiv
example := @ct_declassify_sound

/-! ABI samples beyond the closed theorems. `ir/abi_gen_tests.blood` compares the generated
    tables with clang on all four targets. -/

private def words (n : Nat) : List AbiParamShape := List.replicate n (.scalar .u64)
-- Win64 numbers both register classes together, and the fifth argument follows the shadow space.
#guard argLocs .win64X64 [.scalar .f64, .scalar .u32, .scalar .f32, .ptr, .scalar .u8] ==
  [.fpReg 0, .gpReg 1, .fpReg 2, .gpReg 3, .stack 32 1 8]
#guard frameBytes .win64X64 [] == 32 && frameBytes .sysvX64 (words 6) == 0
#guard argLocs .sysvX64 (words 5 ++ [.slice]) |>.drop 5 |> (· == [.gpReg 5, .stack 0 8 8])
-- Full general registers leave the floating-point ones available.
#guard argLocs .darwinArm64 (words 9 ++ [.scalar .f32]) |>.drop 8 |> (· == [.stack 0 8 8, .fpReg 0])
-- Darwin still inserts natural alignment padding.
#guard argLocs .darwinArm64 (words 8 ++ [.scalar .u8, .scalar .u16, .scalar .u64]) |>.drop 8 |>
  (· == [.stack 0 1 1, .stack 2 2 2, .stack 8 8 8])

/-! The patterns of mallow-browser's certificate battery, as a certifier would replay them.
    Values: i, len, then temporaries and constants by number. -/

private abbrev i := 0
private abbrev len := 1
private def graph (consts : List (ValId × Nat)) : DiffGraph := consts.foldl (fun g c => g.addConst c.1 c.2) {}
private def bytes (stride : Nat := 1) : CoreCap := .sliceRegion 0 len stride false
private def loads (g : DiffGraph) (x : ValId) (n : Nat := 1) (disp : Nat := 0) : Bool :=
  accessInBounds g [] bytes { index := some x, disp, bytes := n }

-- if i < s.len { s[i] } and if i >= s.len { return } s[i], with 64-bit and 32-bit indices
#guard loads ((graph []).refineCmp .lt i len true) i
#guard loads ((graph []).refineCmp .ge i len false) i
#guard loads ((graph []).refineCmp .le len i false) i
#guard !loads ((graph []).refineCmp .ge i len true) i
#guard !loads ((graph []).refineCmp .gt i len false) i
#guard !loads ((graph []).refineCmp .lt i len true) i 2
#guard !loads (graph []) i
-- A 32-bit comparison says nothing about a value that may have high bits set.
#guard !loads ((graph []).refineCmp .lt i len true 32) i
#guard loads ((((graph []).addRange i 0 0xffffffff).addRange len 0 0xffffffff).refineCmp .lt i len true 32) i

-- if s.len - i >= k { load(s, i) }
private def rest (k : Nat) : DiffGraph :=
  (((graph [(9, k)]).refineCmp .le i len true).stepSubVar 2 len i).refineCmp .ge 2 9 true
#guard loads (rest 4) i 4 && loads (rest 8) i 8 && !loads (rest 4) i 5
#guard (List.range 4).all (loads (rest 4) i 1 ·) && !loads (rest 4) i 1 4
-- if s.len - i > 2 { s[i + 2] }, where the index is a new value
private def plus2 (k : Nat) : DiffGraph :=
  ((((graph [(9, 2)]).refineCmp .lt i len true).stepSubVar 2 len i).refineCmp .gt 2 9 true).stepAddConst 3 i k
#guard loads (plus2 2) 3 && !loads (plus2 3) 3
-- Without i <= s.len the subtraction may wrap, so it proves nothing.
#guard !loads (((graph [(9, 4)]).stepSubVar 2 len i).refineCmp .ge 2 9 true) i 4
-- if s.len >= 3 { if i <= s.len - 3 { s[i + 2] } }
private def subn (k : Nat) : DiffGraph :=
  ((((graph [(9, 3)]).refineCmp .ge len 9 true).stepSubConst 2 len 3).refineCmp .le i 2 true).stepAddConst 3 i k
#guard loads (subn 2) 3 && !loads (subn 3) 3
-- if s.len >= 4 { s[0] + s[3] }
private def atLeast4 : DiffGraph := (graph [(9, 4)]).refineCmp .ge len 9 true
#guard accessInBounds atLeast4 [] bytes { disp := 3, bytes := 1 }
#guard !accessInBounds atLeast4 [] bytes { disp := 4, bytes := 1 }
#guard atLeast4.proveDiffLe 9 len 0 && ((graph [(8, 3)]).assume .ge len 8).proveDiffLe 8 len 0

private def nonEmpty : DiffGraph := (graph [(9, 0)]).refineCmp .gt len 9 true
-- s[min(h, s.len - 1)], s[h & (s.len - 1)] and s[h % s.len]
#guard loads ((nonEmpty.stepSubConst 2 len 1).stepMin 3 i 2) 3
#guard loads ((nonEmpty.stepSubConst 2 len 1).stepAndMask 3 i 2) 3
#guard loads (nonEmpty.stepRem 3 i len) 3
#guard !loads (((graph []).stepSubConst 2 len 1).stepAndMask 3 i 2) 3
#guard !loads ((graph []).stepRem 3 i len) 3
-- The temporary s.len - 1 may be dead by the time of the access.
#guard loads (((nonEmpty.stepSubConst 2 len 1).stepMin 3 i 2).pruneDead [3, len]) 3
-- for i in 0..min(s.len, d.len)
#guard loads (((graph []).stepMin 3 len 4).refineCmp .lt i 3 true) i
-- while n > 0 { n -= 1; s[n] } from n = s.len
#guard loads ((((graph [(9, 0)]).refineCmp .le 2 len true).refineCmp .gt 2 9 true).stepSubConst 3 2 1) 3
#guard !loads (((graph [(9, 0)]).refineCmp .le 2 len true).stepSubConst 3 2 1) 3
-- while i < s.len { i += 1 } keeps i <= s.len and cannot wrap
#guard (((graph []).refineCmp .lt i len true).stepAddConst 3 i 1).proveDiffLe 3 len 0
#guard !((graph []).stepAddConst 3 i 1).proveDiffLe i 3 1
-- if off <= s.len { if n <= s.len - off { for j in 0..n { s[off + j] } } }
private def subrange (strict : Bool) : DiffGraph :=
  let g := ((graph []).refineCmp .le 2 len true).stepSubVar 4 len 2
  ((g.refineCmp .le 3 4 true).refineCmp (if strict then .lt else .le) i 3 true).stepAddVar 5 2 i
#guard loads (subrange true) 5 && !loads (subrange false) 5

-- a / b behind a guard, by a constant, and unguarded
#guard ((graph [(9, 0)]).refineCmp .gt 2 9 true).divGuardOk 2
#guard ((graph [(9, 0)]).refineCmp .ne 2 9 true).divGuardOk 2
#guard ((graph [(9, 0)]).refineCmp .eq 2 9 false).divGuardOk 2
#guard (graph [(2, 10)]).divGuardOk 2 32 && nonEmpty.divGuardOk len
#guard !(graph []).divGuardOk 2 && !(graph [(2, 0)]).divGuardOk 2
-- 2^32 is nonzero but its low word is not.
#guard !(graph [(2, 2^32)]).divGuardOk 2 32

-- Arrays inside ptr<C> with h at 8 (64 x u32) and q at 264 (4 x u64), size 296
private def fields : CoreCap := .ptr 0 296 true
private def elem (g : DiffGraph) (size off : Nat) : Bool :=
  accessInBounds g [] fields { index := some 2, scale := size, disp := off, bytes := size, write := true }
#guard accessInBounds {} [] fields { disp := 8 + 3 * 4, bytes := 4 }
#guard !accessInBounds {} [] fields { disp := 296, bytes := 4 }
#guard elem ((graph []).stepAndConst 2 i 63) 4 8 && elem ((graph []).stepAndConst 2 i 3) 8 264
#guard elem ((graph [(9, 64)]).refineCmp .lt 2 9 true) 4 8
#guard elem ((graph [(9, 64)]).refineCmp .ge 2 9 false) 4 8
#guard !elem ((graph []).stepAndConst 2 i 7) 8 264 && !elem (graph []) 4 8
-- Rodata is a read-only pointer of fixed size.
private def table (size : Nat) (g : DiffGraph) (write : Bool) (n : Nat := 4) : Bool :=
  accessInBounds g [] (.ptr 1 size false) { index := some 2, scale := n, bytes := n, write }
#guard table 16 ((graph []).stepAndConst 2 i 3) false && !table 16 ((graph []).stepAndConst 2 i 3) true
#guard table 256 ((graph []).addRange 2 0 255) false 1 && !table 255 ((graph []).addRange 2 0 255) false 1
-- slot s: [u32; 16] with s[i & 15]
#guard (Access.mk (some 2) 4 0 4 true).fits ((graph []).stepAndConst 2 i 15) 64
#guard !(Access.mk (some 2) 4 0 4 true).fits ((graph []).stepAndConst 2 i 16) 64
-- pool<N> with a 12-byte stride: the scaled index was computed by a multiply
private def pool (disp : Nat) : Bool :=
  accessInBounds ((graph []).refineCmp .ge i len false) [⟨2, i, 12, 0⟩] (bytes 12) { index := some 2, disp, bytes := 4 }
#guard pool 0 && pool 8 && !pool 9

/-! Stack slots and pruning -/

private def slots0 := spill {} [] 16 8 3 (bytes 1)
#guard reload slots0 16 8 == some (3, bytes 1)
#guard reload (spill {} slots0 24 8 4 .scalar) 16 8 == some (3, bytes 1)
#guard reload (spill {} slots0 20 8 4 .scalar) 16 8 == none
#guard reload slots0 16 4 == none && reload (clobber slots0 0 64) 16 8 == none
#guard reload [⟨0, 8, ⟨false, 3, .scalar⟩⟩] 0 8 == none
-- A narrow store keeps only values that fit.
#guard reload (spill {} [] 0 4 3 .scalar) 0 4 == none
#guard reload (spill (graph [(3, 7)]) [] 0 4 3 .scalar) 0 4 == some (3, .scalar)
-- Five slices on ARM64: the fifth arrives entirely on the stack with its capability.
#guard (CallerCapSpec.slots ⟨.darwinArm64, (List.range 5).map fun k => .slice (2*k) (2*k+1) k 1 false⟩ 0) ==
  [⟨0, 8, true, 8, .sliceRegion 4 9 1 false⟩, ⟨8, 8, true, 9, .scalar⟩]

-- A chain of dead temporaries longer than a query can follow still connects its ends.
private def chain (n : Nat) : DiffGraph := { diffs := (List.range n).map fun k => ⟨k, k + 1, 1⟩ }
#guard !(chain 40).proveDiffLe 0 40 1
#guard ((chain 40).pruneDead [0, 40]).diffs == [⟨0, 40, 40⟩]
-- Pruning twice adds nothing.
private def pruned : DiffGraph := (rest 4).pruneDead [i, len, 2]
#guard (pruned.pruneDead [i, len, 2]).diffs.length == pruned.diffs.length
#guard loads ((rest 4).pruneDead [i, len]) i 4 && loads ((rest 4).pruneDead [i, len, 2]) i 4

-- Unrolled guarded loads off one index: facts grow linearly, and stay constant when pruned.
private def unrolled (n : Nat) (prune : Bool) : DiffGraph × Bool := Id.run do
  let mut g := (graph []).refineCmp .lt i len true
  let mut ok := true
  for k in List.range n do
    g := (g.stepAddConst (k + 2) i 1).refineCmp .lt (k + 2) len true
    ok := ok && loads g (k + 2)
    if prune then g := g.pruneDead [i, len, k + 2]
  return (g, ok)
#guard let (g, ok) := unrolled 40 false; ok && g.diffs.length ≤ 3 * 40 + 1
#guard let (g, ok) := unrolled 1000 true; ok && g.diffs.length ≤ 9
#print axioms MallowCert.Core.requires_signed_lt
