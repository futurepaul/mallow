import MallowCert.ExportBlood

def main (args : List String) : IO UInt32 := do
  let path := "../compiler/src/isa/x86_mach_gen.blood"
  let generated := MallowCert.exportBlood
  match args with
  | [] | ["--write"] =>
    IO.FS.writeFile path generated
    return 0
  | ["--check"] =>
    if (← System.FilePath.pathExists path) && (← IO.FS.readFile path) == generated then return 0
    IO.eprintln s!"Stale {path}. Run lake exe mw-gen-blood from lean/."
    return 1
  | _ =>
    IO.eprintln "usage: mw-gen-blood [--write|--check]"
    return 2
