import Lake
open Lake DSL

package «mallow-cert» where
  version := v!"0.1.0"
  moreLeanArgs := #["-j", "2", "-M", "12288"]

@[default_target]
lean_lib MallowCert where
  -- The audit depends on the elaborator. Keep it out of the embedded archive.
  globs := #[.one `MallowCert]

@[default_target]
lean_lib Audit where
  roots := #[`MallowCert.Audit]

lean_exe «mallow-cert» where
  root := `Main

lean_exe «mw-gen-blood» where
  root := `ExportMain
