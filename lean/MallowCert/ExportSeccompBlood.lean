import Lean
import MallowCert.Core.SeccompBpf

/-! Generate the predicate switch from ArgPred.lower's equation theorems.
    Evaluate the word offsets, jumps, policy tables and a byte-for-byte test
    in Lean. The Blood loops implement emit and assemble on bounded vectors. -/
namespace MallowCert.ExportSeccomp
open Lean Meta Core.SeccompBpf

private def list (xs : List String) := "[" ++ ", ".intercalate xs ++ "]"

private def pred : ArgPred → String
  | .eq32 i v => s!".Eq32 \{ arg: {i}, val: {v} }"
  | .eq64 i v => s!".Eq64 \{ arg: {i}, val: {v} }"
  | .hasBits32 i m => s!".HasBits32 \{ arg: {i}, mask: {m} }"
  | .noBits32 i m => s!".NoBits32 \{ arg: {i}, mask: {m} }"
  | .noBits64 i m => s!".NoBits64 \{ arg: {i}, mask: {m} }"
  | .eqSelfPid32 i => s!".EqSelfPid32({i})"
  | .eqSelfPid64 i => s!".EqSelfPid64({i})"

private def rule (r : PolicyRule) :=
  s!"SeccompRule \{ nr: {r.nr}, preds: {list (r.preds.map pred)}, action: {r.action} }"

private def table (p : SeccompPolicy) (rules : String) :=
  s!"SeccompPolicy \{
        arch: {p.arch}
        deny_x32: {p.denyX32}
        bad_arch_action: {p.badArchAction}
        rules: {rules}
        default_action: {p.defaultAction}
    }"

private def literal (p : SeccompPolicy) :=
  table p ("[\n" ++ ",\n".intercalate (p.rules.map fun r => "            " ++ rule r) ++ "\n        ]")

private def testExpr (offset : String) (c : Cond) (k : String) :=
  let j := (Test.mk .nr c 0).jump 1
  s!"SeccompTest \{ offset: {offset}, code: {j.code}, skip_true: {j.jt == 1}, k: {k} }"

private def operand (k pid val : Expr) (field : String) : MetaM String := do
  if k == pid then return "self_pid"
  if k == val then return field
  if k.isAppOf ``UInt64.toUInt32 && k.appArg! == val then return s!"{field}.to_u32()"
  if k.isAppOf ``high && k.appArg! == val then return s!"({field} >> 32).to_u32()"
  if k.isAppOf ``OfNat.ofNat then
    if let some n := k.getAppArgs[1]!.rawNatLit? then return toString n
  throwError "Unsupported seccomp operand {k}"

private def lowerTest (t pid arg val : Expr) (field : String) : MetaM String := do
  let some (word, c, k) := t.app3? ``Test.mk | throwError "Expected Test, got {t}"
  let offset ← if word == mkApp (mkConst ``Word.lo) arg then pure "ARG_LO[arg.to_u64()]"
    else if word == mkApp (mkConst ``Word.hi) arg then pure "ARG_HI[arg.to_u64()]"
    else throwError "Unsupported argument load {word}"
  let cond ← if c.isConstOf ``Cond.eq then pure Cond.eq
    else if c.isConstOf ``Cond.set then pure Cond.set
    else if c.isConstOf ``Cond.clear then pure Cond.clear
    else throwError "Unsupported predicate branch {c}"
  return testExpr offset cond (← operand k pid val field)

private def predicateDecls : MetaM (String × String) := do
  let some eqns ← getEqnsFor? ``ArgPred.lower | throwError "Missing predicate equations"
  let .inductInfo ty ← getConstInfo ``ArgPred | throwError "Expected ArgPred enum"
  let mut decls := #[]
  let mut arms := #[]
  let mut seen := #[]
  for n in eqns do
    let (ctor, decl, arm) ← forallTelescope (← getConstInfo n).type fun _ e => do
      let some (_, lhs, rhs) := e.eq? | throwError "Expected predicate equation"
      let some (pid, pattern) := lhs.app2? ``ArgPred.lower | throwError "Expected ArgPred.lower"
      let some ctor := pattern.getAppFn.constName? | throwError "Unsupported predicate {pattern}"
      let name := ctor.getString!.capitalize
      let args := pattern.getAppArgs
      let arg := args[0]!
      let argTy ← inferType arg
      unless argTy.isAppOf ``Fin do throwError "Expected a Fin argument"
      let some count := argTy.appArg!.getAppArgs[1]!.rawNatLit? | throwError "Expected a fixed argument count"
      unless count == 6 do throwError "Expected six syscall arguments"
      let val := args.back!
      let field ← forallTelescope (← getConstInfo ctor).type fun xs _ =>
        return (← xs.back!.fvarId!.getUserName).getString!
      let (fields, binders) ← if args.size == 1 then pure ("(u32)", "(arg)") else do
        let vty ← inferType val
        let width ← if vty.isConstOf ``UInt32 then pure "u32"
          else if vty.isConstOf ``UInt64 then pure "u64" else throwError "Unsupported type {vty}"
        pure (s!" \{ arg: u32, {field}: {width} }", s!" \{ arg, {field} }")
      let mut body := s!"            if arg >= {count} \{ return false }\n"
      let mut tests := rhs
      while !tests.isAppOf ``List.nil do
        let some (_, t, tail) := tests.app3? ``List.cons | throwError "Expected test list {tests}"
        body := body ++ s!"            tests.push({← lowerTest t pid arg val field})\n"
        tests := tail
      return (ctor, s!"    {name}{fields}", s!"        .{name}{binders} => \{\n{body}        }")
    seen := seen.push ctor
    decls := decls.push decl
    arms := arms.push arm
  unless seen.toList == ty.ctors do throwError "Incomplete predicate lowering"
  return ("\n".intercalate decls.toList, "\n".intercalate arms.toList)

private def types (decls : String) := "/// Argument indices are 0 through 5. The compiler rejects other indices.
@derive(Copy, Eq, Show)
pub enum SeccompArgPred {
" ++ decls ++ "
}

@derive(Eq, Show)
pub struct SeccompRule {
    pub nr: u32
    pub preds: Vec<SeccompArgPred>
    pub action: u32
}

@derive(Eq, Show)
pub struct SeccompPolicy {
    pub arch: u32
    pub deny_x32: bool
    pub bad_arch_action: u32
    pub rules: Vec<SeccompRule>
    pub default_action: u32
}

@derive(Copy)
priv struct SeccompTest {
    offset: u32
    code: u16
    skip_true: bool
    k: u32
}"

private def constants :=
  let offsets := fun f => list ((List.finRange 6).map fun i => toString (Word.offset (f i)))
  s!"const ARG_LO: [u32; 6] = {offsets Word.lo}
const ARG_HI: [u32; 6] = {offsets Word.hi}
const X32_BIT: u32 = {X32_BIT}
const AUDIT_ARCH_X86_64: u32 = {AUDIT_ARCH_X86_64}
const RET_ALLOW: u32 = {SECCOMP_RET_ALLOW}
const RET_EPERM: u32 = {EPERM}
const LOAD_WORD: u16 = {LD_W_ABS}
const JUMP_EQ: u16 = {JEQ}
const JUMP_SET: u16 = {JSET}
const RETURN: u16 = {RET_K}
const DATA_NR: u32 = {Word.nr.offset}
const DATA_ARCH: u32 = {Word.arch.offset}"

/-- Read the skip calculation from the cons equation of emit. The suffix in
    the Blood loop consists of the tests strictly after the current index. -/
private partial def renderSkip (e ts : Expr) : MetaM String := do
  if e.isAppOf ``List.length && e.appArg! == ts then return "(tests.len() - i - 1)"
  if e.isAppOf ``OfNat.ofNat then
    if let some n := e.getAppArgs[1]!.rawNatLit? then return toString n
  if e.isAppOf ``Nat.toUInt8 then return s!"{← renderSkip e.appArg! ts}.to_u8()"
  let op ← if e.isAppOf ``HAdd.hAdd then pure "+"
    else if e.isAppOf ``HMul.hMul then pure "*" else throwError "Unsupported jump arithmetic {e}"
  return s!"({← renderSkip e.appFn!.appArg! ts} {op} {← renderSkip e.appArg! ts})"

private def skipExpr : MetaM String := do
  let some #[_, cons] ← getEqnsFor? ``emit | throwError "Expected two emit equations"
  forallTelescope (← getConstInfo cons).type fun _ eq => do
    let some (_, lhs, rhs) := eq.eq? | throwError "Expected emit equation"
    let some (_, t, ts) := lhs.appArg!.app3? ``List.cons | throwError "Expected a test"
    let some (_, _, rest) := rhs.app3? ``List.cons | throwError "Expected a load"
    let some (_, j, tail) := rest.app3? ``List.cons | throwError "Expected a jump"
    unless j.isAppOf ``Test.jump && j.appFn!.appArg! == t &&
        tail.isAppOf ``emit && tail.appArg! == ts do throwError "Unexpected block lowering"
    renderSkip j.appArg! ts

private def compiler (arms : String) : MetaM String := do
  let [arch, x32] := blocks { browserPagePolicy with rules := [] } 0
    | throwError "Expected two header blocks"
  let [a] := arch.tests | throwError "Expected architecture test"
  let [x] := x32.tests | throwError "Expected x32 test"
  let [nr] := (PolicyRule.mk 0 [] 0).lower 0 |>.tests | throwError "Expected number test"
  let header := testExpr (toString a.word.offset) a.cond "policy.arch"
  let guardX32 := testExpr (toString x.word.offset) x.cond (toString x.k)
  let number := testExpr (toString nr.word.offset) nr.cond "r.nr"
  return "priv fn seccomp_lower(mut tests: Vec<SeccompTest>, p: SeccompArgPred, self_pid: u32) -> bool {
    match p {
" ++ arms ++ "
    }
    true
}

priv fn seccomp_step(mut out: Vec<u8>, code: u16, jt: u8, jf: u8, k: u32) {
    out.push_u16_le(code)
    out.push(jt)
    out.push(jf)
    out.push_u32_le(k)
}

// Each failed test skips the remaining pairs and the action.
priv fn seccomp_emit(mut out: Vec<u8>, tests: [SeccompTest], action: u32) {
    for i in 0..tests.len() {
        let t = tests[i]
        let skip = " ++ (← skipExpr) ++ "
        seccomp_step(mut out, LOAD_WORD, 0, 0, t.offset)
        if t.skip_true {
            seccomp_step(mut out, t.code, skip, 0, t.k)
        } else {
            seccomp_step(mut out, t.code, 0, skip, t.k)
        }
    }
    seccomp_step(mut out, RETURN, 0, 0, action)
}

/// Returns little-endian Linux sock_filter bytes. The first matching rule wins.
pub fn compile_seccomp_policy(policy: SeccompPolicy, self_pid: u32) -> Option<Vec<u8>> {
    let out: Vec<u8> = []
    seccomp_emit(mut out, [" ++ header ++ "], policy.bad_arch_action)
    if policy.deny_x32 {
        seccomp_emit(mut out, [" ++ guardX32 ++ "], policy.bad_arch_action)
    }
    let tests: Vec<SeccompTest> = []
    for r in policy.rules {
        tests.clear()
        tests.push(" ++ number ++ ")
        for p in r.preds {
            if !seccomp_lower(mut tests, p, self_pid) || tests.len() > " ++ toString maxTests ++ " { return .None }
        }
        seccomp_emit(mut out, tests, r.action)
        if out.len() >= " ++ toString (8 * BPF_MAXINSNS) ++ " { return .None } // Reserve the default return.
    }
    seccomp_step(mut out, RETURN, 0, 0, policy.default_action)
    .Some(move out)
}"

private def tables :=
  let p := tabPolicy [] false
  let extra := (tabMemoryRules true).drop p.rules.length
  let push := fun r => "rules.push(" ++ rule r ++ ")"
  "pub fn browser_page_policy() -> SeccompPolicy {
    " ++ literal browserPagePolicy ++ "
}

priv fn tab_policy(allowed: [u32], private_code: bool) -> SeccompPolicy {
    let rules: Vec<SeccompRule> = []
    " ++ "\n    ".intercalate (p.rules.map push) ++ "
    if private_code {
        " ++ "\n        ".intercalate (extra.map push) ++ "
    }
    for nr in allowed {
        if nr != SYS_MMAP && nr != SYS_MPROTECT {
            rules.push(SeccompRule { nr, preds: [], action: RET_ALLOW })
        }
    }
    " ++ table p "move rules" ++ "
}"

/-- Include all seven predicates, both word positions, and a second rule. -/
private def fixture : MetaM String := do
  let p : SeccompPolicy := ⟨AUDIT_ARCH_X86_64, false, KILL_PROCESS, [
    ⟨42, [.eq32 0 7, .eq64 1 0x123456789abcdef0, .hasBits32 2 8, .noBits32 3 16,
      .noBits64 4 0xff01ff0280308040, .eqSelfPid32 5, .eqSelfPid64 0], SECCOMP_RET_ALLOW⟩,
    ⟨42, [], ENOSYS⟩], EPERM⟩
  let pid := 0x12345678
  let some prog := compilePolicy p pid | throwError "Invalid seccomp fixture"
  let rows := prog.toList.map fun s => "        " ++ ", ".intercalate (s.bytes.map toString)
  return "test \"the generated seccomp compiler reproduces Lean's sock_filter bytes\" {
    let policy = " ++ literal p ++ "
    let expected: Vec<u8> = [
" ++ ",\n".intercalate rows ++ "
    ]
    assert compile_seccomp_policy(policy, " ++ toString pid ++ ") == .Some(move expected)
}"

private def generate : MetaM String := do
  let (decls, arms) ← predicateDecls
  return "\n\n".intercalate [
    "// GENERATED FROM lean/MallowCert/Core/SeccompBpf.lean — DO NOT EDIT BY HAND\nnamespace mallow_jit",
    constants, types decls, ← compiler arms, tables, ← fixture] ++ "\n"

elab "seccompBlood%" : term => return mkStrLit (← generate)

end MallowCert.ExportSeccomp

def MallowCert.exportSeccompBlood : String := seccompBlood%
