import Lake
open Lake DSL

package «mallow-cert» where
  version := v!"0.1.0"
  moreLeanArgs := #["-j", "2", "-M", "12288"]

@[default_target]
lean_lib MallowCert where
  -- The audit depends on the elaborator. Keep it out of the embedded archive.
  globs := #[.one `MallowCert, .one `MallowCert.Spirv.Mach, .one `MallowCert.Spirv.Machine,
    .one `MallowCert.Spirv.Certify, .one `MallowCert.Spirv.Object, .one `MallowCert.Spirv.Ffi]

@[default_target]
lean_lib Audit where
  roots := #[`MallowCert.Audit]

@[default_target]
lean_lib Arm64Audit where
  roots := #[`MallowCert.Arm64Audit]

@[default_target]
lean_lib WasmAudit where
  roots := #[`MallowCert.WasmAudit]

@[default_target]
lean_lib SpirvAudit where
  roots := #[`MallowCert.Spirv.Audit]

@[default_target]
lean_lib PtxAudit where
  roots := #[`MallowCert.PtxAudit]

@[default_target]
lean_lib LangAudit where
  roots := #[`MallowCert.LangAudit]

@[default_target]
lean_lib TvAudit where
  roots := #[`MallowCert.TvAudit]

@[default_target]
lean_lib ProtocolAudit where
  roots := #[`MallowCert.ProtocolAudit]

@[default_target]
lean_lib CoreAudit where
  roots := #[`MallowCert.Core.CoreAudit]

lean_exe «mw-gen-blood» where
  root := `ExportMain
