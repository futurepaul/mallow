/-
  Main.lean
  Native CLI `mallow-cert`:
    1. `mallow-cert diff-exec <cases_file>`
         Executes concrete single-instruction test cases through `stepConcrete`
         (used by `tests/lean_silicon_diff.rs` to verify bit-for-bit equality
         against real x86-64 silicon!).
    2. `mallow-cert certify <cert_file>`
         Parses emitted post-expansion Mallow MIR + invariant certificates
         and runs the Lean-proved `certifyModule` checker.
-/
import MallowCert.Parser

open MallowCert

/-! ## Subcommand 1: `diff-exec` (Silicon Differential Test Driver) -/

def runDiffExec (path : String) : IO UInt32 := do
  let content ← IO.FS.readFile path
  for rawLine in content.splitOn "\n" do
    let line := trimWS rawLine
    if line.isEmpty || line.startsWith "#" then
      continue
    match line.splitOn "|" with
    | [lhs, rhs] =>
        let ltoks := splitWS lhs
        match ltoks with
        | "CASE" :: rest =>
            if rest.length != 20 then
              IO.eprintln s!"BAD CASE header (need 20 fields, got {rest.length}): {line}"
              return 2
            let vals := rest.take 16 |>.map (fun t => (parseBv64? t).getD 0#64) |>.toArray
            let fl := rest.drop 16
            let flags : Flags :=
              { zf := parseBool01 (fl.getD 0 "0")
                cf := parseBool01 (fl.getD 1 "0")
                sf := parseBool01 (fl.getD 2 "0")
                of := parseBool01 (fl.getD 3 "0") }
            match (rhs.splitOn ";").mapM (fun item => parseInsn (splitWS (trimWS item))) with
            | none =>
                IO.eprintln s!"BAD INSN: {rhs}"
                return 2
            | some insns =>
                let rf : RegFile := ⟨fun r => vals.getD r.toNat 0#64⟩
                let st : MachineState :=
                  { pc := 0, regs := rf, flags := flags, mem := { regions := fun _ => none } }
                let prog := insns.toArray
                let result := insns.foldl (fun res _ => match res with
                  | .next state => stepConcrete prog state 16
                  | _ => res) (.next st : StepResult)
                match result with
                | .fault => IO.println "FAULT"
                | .trap => IO.println "TRAP"
                | .halted => IO.println "HALTED"
                | .next s' =>
                    let regStrs := Reg.all.map (fun r => toString (s'.regs.get r).toNat)
                    let fStr := s!"{if s'.flags.zf then 1 else 0} {if s'.flags.cf then 1 else 0} {if s'.flags.sf then 1 else 0} {if s'.flags.of then 1 else 0}"
                    IO.println s!"OK {" ".intercalate regStrs} {fStr} {s'.pc}"
        | _ =>
            IO.eprintln s!"BAD LINE: {line}"
            return 2
    | _ =>
        IO.eprintln s!"BAD LINE (missing |): {line}"
        return 2
  return 0

def runCertify (path : String) : IO UInt32 := do
  let content ← IO.FS.readFile path
  match certifyText content with
  | .error msg =>
      IO.eprintln s!"CERTIFY PARSE ERROR: {msg}"
      return 2
  | .ok (m, accepted) =>
      if accepted then
        for b in m.procs do
          IO.println s!"CERTIFIED OK: {b.name} ({b.prog.size} ops)"
        return 0
      IO.eprintln "CERTIFY FAILED: module rejected"
      for b in m.procs do
        if !checkStack m b then IO.eprintln s!"{b.name}: invalid stack bound or call rank"
        if !checkEntry b then IO.eprintln s!"{b.name}: invalid entry contract"
        if !certifyProgram b.prog b.cert then IO.eprintln s!"{b.name}: invalid invariant or instruction"
        for pc in List.range b.prog.size do
          if let some ins := b.prog[pc]? then
            if !checkLink m b pc then IO.eprintln s!"{b.name} pc={pc}: contract mismatch for {repr ins}"
            if !checkInsn b.prog b.cert pc ins then IO.eprintln s!"{b.name} pc={pc}: {repr ins}"
      return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["diff-exec", path] => runDiffExec path
  | ["certify", path]   => runCertify path
  | _ =>
      IO.eprintln "Usage: mallow-cert <diff-exec|certify> <file>"
      return 2
