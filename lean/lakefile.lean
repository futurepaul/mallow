import Lake
open Lake DSL

package «mallow-cert» where
  version := v!"0.2.0"
  moreLeanArgs := #["-j", "2", "-M", "12288"]

@[default_target]
lean_lib MallowCert where
  -- The audit depends on the elaborator. Keep it out of the embedded archive.
  globs := #[.one `MallowCert, .one `MallowCert.Core.Simd, .one `MallowCert.Spec, .one `MallowCert.Spirv.Mach, .one `MallowCert.Spirv.Machine,
    .one `MallowCert.Spirv.Certify, .one `MallowCert.Spirv.Object, .one `MallowCert.Spirv.Ffi,
    .one `MallowCert.Metal.Mach, .one `MallowCert.Metal.Machine, .one `MallowCert.Metal.Certify,
    .one `MallowCert.Metal.Object, .one `MallowCert.Metal.Ffi,
    .one `MallowCert.Wgsl.Mach, .one `MallowCert.Wgsl.Machine, .one `MallowCert.Wgsl.Certify,
    .one `MallowCert.Wgsl.Object, .one `MallowCert.Wgsl.Ffi,
    .one `MallowCert.Ptx.CfgTvFfi, .one `MallowCert.Core.Ieee754, .one `MallowCert.Core.Guard, .one `MallowCert.X86.Guard,
    .one `MallowCert.Core.IoRingGuard, .one `MallowCert.X86.IoRingGuard,
    .one `MallowCert.Core.ArithFlags, .one `MallowCert.Core.BailPurity,
    .one `MallowCert.Core.WriteWindow, .one `MallowCert.Core.DstTrace,
    .one `MallowCert.X86.CpuFeatures]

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
lean_lib WasmCfgTvAudit where
  roots := #[`MallowCert.Wasm.CfgTvAudit]

@[default_target]
lean_lib SpirvAudit where
  roots := #[`MallowCert.Spirv.Audit]

@[default_target]
lean_lib PtxCfgTvAudit where
  roots := #[`MallowCert.Ptx.CfgTvAudit]

@[default_target]
lean_lib PtxAudit where
  roots := #[`MallowCert.PtxAudit]

@[default_target]
lean_lib LangAudit where
  roots := #[`MallowCert.LangAudit]

@[default_target]
lean_lib X86CfgTvAudit where
  roots := #[`MallowCert.X86.CfgTvAudit]

@[default_target]
lean_lib SimdAudit where
  roots := #[`MallowCert.Core.SimdAudit]

@[default_target]
lean_lib CoreAudit where
  roots := #[`MallowCert.Core.CoreAudit]

@[default_target]
lean_lib MetalAudit where
  roots := #[`MallowCert.Metal.Audit]

@[default_target]
lean_lib WgslAudit where
  roots := #[`MallowCert.Wgsl.Audit]

@[default_target]
lean_lib SeccompAudit where
  roots := #[`MallowCert.SeccompAudit]

@[default_target]
lean_lib GuardAudit where
  roots := #[`MallowCert.GuardAudit]

lean_exe «mw-gen-blood» where
  root := `ExportMain

-- Check the consumer using the same toolchain as the embedded verifier.
@[default_target]
lean_lib LeanSpecDemo where
  srcDir := "../examples/lean_spec_demo"
  roots := #[`Impl, `BumperCars, `Arm64Impl, `Arm64MachOImpl, `WasmImpl, `CrossTarget]

@[default_target]
lean_lib Ieee754Audit where
  roots := #[`MallowCert.Core.Ieee754Audit]

lean_exe «mw-ieee754-eval» where
  srcDir := "../tests/ieee754_golden"
  root := `Eval

@[default_target]
lean_lib WasmImportAudit where
  roots := #[`MallowCert.Wasm.ImportAudit]

@[default_target]
lean_lib WasmOracleDemo where
  srcDir := "../examples/wasm_oracle_demo"
  roots := #[`RefWasm, `OracleX86, `OracleArm64, `OracleMachO, `Equiv]

@[default_target]
lean_lib DeterministicSimDemo where
  srcDir := "../examples/deterministic_sim"
  roots := #[`X86Step, `Arm64Step, `WasmStep, `PtxStep, `DeterministicSim]

@[default_target]
lean_lib IoRingAudit where
  roots := #[`MallowCert.Core.IoRingAudit]

lean_exe «mw-gen-iouring» where
  root := `MallowCert.ExportIoRingBlood

@[default_target]
lean_lib StencilAudit where
  roots := #[`MallowCert.Core.StencilAudit]

lean_exe «mw-gen-stencil» where
  root := `MallowCert.ExportStencilBlood

@[default_target]
lean_lib ArithFlagsAudit where
  roots := #[`MallowCert.Core.ArithFlagsAudit]

@[default_target]
lean_lib BailPurityAudit where
  roots := #[`MallowCert.Core.BailPurityAudit]

@[default_target]
lean_lib WriteWindowAudit where
  roots := #[`MallowCert.Core.WriteWindowAudit]

@[default_target]
lean_lib DstTraceAudit where
  roots := #[`MallowCert.Core.DstTraceAudit]

@[default_target]
lean_lib CpuFeaturesAudit where
  roots := #[`MallowCert.X86.CpuFeaturesAudit]
