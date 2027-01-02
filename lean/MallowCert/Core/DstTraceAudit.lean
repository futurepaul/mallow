import Lean
import MallowCert.Core.DstTrace

open MallowCert.Core.DstTrace

/-! ## Automated Module Audit (0 sorry, 0 forbidden axioms, strict standard axioms) -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut stated := 0
  let mut used : List Name := []
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `MallowCert.Core.DstTrace do continue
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
  unless stated > 0 do throwError "Missing DstTrace theorems"
  logInfo m!"Audited {total} DstTrace theorems ({stated} in source), 0 sorry, 0 forbidden axioms"
  logInfo m!"Axioms used {used}"

/-! ## Headline Theorem Axiom Printouts -/

#print axioms runTrace_deterministic
#print axioms diff_eq_dst_one_step
#print axioms runTrace_prefix_failure
#print axioms runTrace_append_pass
#print axioms runTrace_append_counts
#print axioms deleteChunk_lt
#print axioms shrinkStep_sound
#print axioms shrinkLoop_sound
#print axioms shrinkLoop_strict
#print axioms shrinkLoop_strict_single
#print axioms coverage_complete_iff

/-! ## Stateful replay and shrinking -/

private inductive Action where
  | A | B | C | idle
  deriving DecidableEq

private def reference (s : Nat) : Action → StepResult Nat Nat
  | .A => .ok 0 1
  | .B => .ok 0 (if s == 1 then 2 else 0)
  | .C => .ok 0 0
  | .idle => .ok 0 s

-- A bails cleanly. ABC returns the wrong value. Removing B exposes a
-- different bug on the very same operation C, which must be rejected.
private def toy : Machine Nat Action Nat where
  fastInit := 0
  refInit := 0
  bailSentinel := some 99
  ref := reference
  fast s op := match op with
    | .A => .ok 99 s
    | .C => if s == 2 then .ok 7 0 else if s == 1 then .ok 99 0 else .ok 0 0
    | _ => reference s op

private def noisy : List Action :=
  List.replicate 8 .idle ++ [.A, .B, .C] ++ List.replicate 9 .idle
private def original : Failure Action := ⟨10, some .C, .retMismatch⟩
private def minimal : List Action := [.A, .B, .C]
private def shrunk := shrinkLoop toy original noisy.length noisy

#guard noisy.length == 20
#guard runTrace toy noisy == .failed original
#guard shrunk == minimal
#guard runTrace toy shrunk == .failed ⟨2, some .C, .retMismatch⟩
#guard reproduces toy original shrunk
#guard shrinkLoop toy original 0 noisy == noisy
#guard runTrace toy (deleteChunk minimal 1 1) == .failed ⟨1, some .C, .dirtyBail⟩
#guard !reproduces toy original (deleteChunk minimal 1 1)
#guard shrinkStep toy original minimal == none
#guard !SameFailure original ⟨10, some .B, .retMismatch⟩

-- The reference advances the state on A. B observes that post-state.
#guard toy.fast 0 .A == .ok 99 0
#guard diff toy .A == runTrace toy [.A]
#guard diff toy .A == .passed 1 1 0
#guard runTrace toy [.A, .B] == .passed 2 1 1
#guard runTrace toy [.A, .C, .A, .B, .C] == .failed ⟨1, some .C, .dirtyBail⟩
#guard runTrace { toy with bailSentinel := none } [.A] == .failed ⟨0, some .A, .retMismatch⟩
#guard runTrace { toy with refInit := 1 } [] == .failed ⟨0, none, .initMismatch⟩
#guard diff { toy with fast := fun _ _ => .trapped } .A == .failed ⟨0, some .A, .fastTrap⟩
#guard diff { toy with ref := fun _ _ => .trapped } .A == .failed ⟨0, some .A, .refTrap⟩
#guard diff { toy with fast := fun _ _ => .ok 0 2 } .A == .failed ⟨0, some .A, .stateMismatch⟩
#guard diff { toy with invariant := (· == 0) } .A == .failed ⟨0, some .A, .invariantViolated⟩
#guard runTrace { toy with invariant := (· > 0) } [] == .failed ⟨0, none, .invariantViolated⟩

/-! ## Coverage -/

private def variants : List Action := [.A, .B, .C, .idle]
private def sample : List Action := [.C, .idle, .A, .B]

#guard runTrace toy sample == .passed 2 1 3
#guard coverageComplete variants (fun op => sample.count op) true 1 3
#guard !coverageComplete variants (fun op => minimal.count op) true 1 2
#guard !coverageComplete variants (fun op => sample.count op) true 0 4
#guard !coverageComplete variants (fun op => sample.count op) true 4 0
#guard coverageComplete variants (fun op => sample.count op) false 0 4
