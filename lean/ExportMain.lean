import MallowCert.ExportBlood
import MallowCert.ExportLangBlood
import MallowCert.ExportArm64Blood
import MallowCert.ExportWasmBlood
import MallowCert.ExportPolicyBlood
import MallowCert.ExportCfgTvBlood
import MallowCert.ExportAbiBlood
import MallowCert.ExportSeccompBlood

def main (args : List String) : IO UInt32 := do
  unless args == [] || args == ["--write"] || args == ["--check"] do
    IO.eprintln "usage: mw-gen-blood [--write|--check]"
    return 2
  let mut status := 0
  for (path, generated) in [
      ("../compiler/src/isa/x86_mach_gen.blood", MallowCert.exportBlood),
      ("../compiler/src/ir/lang_gen.blood", MallowCert.exportLangBlood),
      ("../compiler/src/isa/arm64_mach_gen.blood", MallowCert.exportArm64Blood),
      ("../compiler/src/isa/wasm_mach_gen.blood", MallowCert.exportWasmBlood),
      ("../compiler/src/verify/policy_wire_gen.blood", MallowCert.exportPolicyBlood),
      ("../compiler/src/emit/cfg_tv_gen.blood", MallowCert.exportCfgTvBlood),
      ("../compiler/src/ir/abi_gen.blood", MallowCert.exportAbiBlood),
      ("../pkg/jit/src/seccomp_gen.blood", MallowCert.exportSeccompBlood)] do
    if ← System.FilePath.pathExists path then
      if (← IO.FS.readBinFile path) == generated.toUTF8 then
        continue
    if args == ["--check"] then
      IO.eprintln s!"Stale {path}. Run lake exe mw-gen-blood --write from lean/."
      status := 1
    else IO.FS.writeFile path generated
  return status
