import Lean
import MallowCert.Core.SeccompBpf

open MallowCert.Core.SeccompBpf

-- Include generated and private theorems. Native decision procedures would
-- add axioms outside this list and fail the build.
open Lean in
run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut stated := 0
  let mut used : List Name := []
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `MallowCert.Core.SeccompBpf do continue
    if ci matches .axiomInfo _ then throwError "Unexpected Seccomp axiom {name}"
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete Seccomp declaration {name}"
    if ci.isTheorem then
      total := total + 1
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
        unless used.contains ax do used := ax :: used
      if (← Elab.Command.liftCoreM (findDeclarationRanges? name)).isSome then stated := stated + 1
  if total == 0 then throwError "SeccompBpf missing from audit"
  logInfo m!"Audited {total} Seccomp theorems, 0 native bv_decide checks, 0 forbidden axioms, 0 unexpected axioms, 0 sorry ({stated} stated in source, the rest generated). Axioms used: {used}"

example := @compilePolicy_success_iff
example := @compilePolicy_wf
example := @compilePolicy_exact
example := @compilePolicy_allow_sound
example := @compilePolicy_no_prot_exec
example := @browserPage_success
example := @browserPage_exact
example := @browserPage_no_prot_exec
example := @browserPage_clone3
example := @browserPage_openat
example := @browserPage_tgkill
example := @browserPage_prlimit64
example := @tabPolicy_success
example := @zeroExec_no_prot_exec

private def ctx : SeccompData :=
  ⟨0x80000000, AUDIT_ARCH_X86_64, 0x1234567887654321, fun i => 0xabcdef0100000000 + i.val.toUInt64⟩

#guard browserPagePolicy.rules.length == 55
#guard (List.range 68).all fun n =>
  (loadSeccompWord ctx n.toUInt32).isSome == (n < 64 && n % 4 == 0)
#guard loadSeccompWord ctx 8 == some 0x87654321 && loadSeccompWord ctx 12 == some 0x12345678
#guard loadSeccompWord ctx 56 == some 5 && loadSeccompWord ctx 60 == some 0xabcdef01
#guard loadSeccompWord ctx 0xffffffff == none
#guard (SockFilter.mk 0xabcd 1 2 0x12345678).bytes == [0xcd, 0xab, 1, 2, 0x78, 0x56, 0x34, 0x12]
#guard evalBpf #[] ctx == none
#guard evalBpf #[⟨LD_W_ABS, 0, 0, 0⟩] ctx == none
#guard evalBpf #[⟨LD_W_ABS, 0, 0, 2⟩, ret 1] ctx == none
#guard evalBpf #[⟨LD_W_ABS, 0, 0, 64⟩, ret 1] ctx == none
#guard evalBpf #[⟨0xffff, 0, 0, 0⟩, ret 1] ctx == none
#guard evalBpf #[⟨JEQ, 1, 0, 0⟩, ret 1] ctx == none
#guard evalBpf #[⟨JEQ, 0, 255, 1⟩, ret 1] ctx == none

private def cmp (op : UInt16) (k : UInt32) :=
  evalBpf #[⟨LD_W_ABS, 0, 0, 0⟩, ⟨op, 0, 1, k⟩, ret 1, ret 0] ctx
#guard cmp JGE 0x80000000 == some 1 && cmp JGT 0x80000000 == some 0
#guard cmp JGT 0x7fffffff == some 1 && cmp JGE 0xffffffff == some 0

private def longRule (n : Nat) : SeccompPolicy :=
  { browserPagePolicy with rules := [⟨9, List.replicate n (.eq32 0 0), EPERM⟩] }
#guard (compilePolicy (longRule 127) 0).isSome
#guard (compilePolicy (longRule 128) 0).isNone
private def manyRules (n : Nat) : SeccompPolicy :=
  { browserPagePolicy with rules := List.replicate n ⟨9, [], EPERM⟩ }
#guard ((compilePolicy (manyRules 1363) 0).map Array.size) == some 4096
#guard (compilePolicy (manyRules 1364) 0).isNone
