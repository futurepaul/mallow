#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

toolchain=$(<lean-toolchain)
version=$(lean --version)
if [[ $version != "Lean (version ${toolchain##*:v},"* ]]; then
    echo "Expected $toolchain, found $version" >&2
    exit 1
fi

# Lake's static.export facet uses the pinned llvm-ar and the library's
# native objects only. The generator and all fifteen audits belong to separate targets.
export LEAN_NUM_THREADS=2
lake build MallowCert MallowCert.Arm64.CfgTvFfi MallowCert.X86.CfgTvFfi X86CfgTvAudit MallowCert.Wasm.CfgTvFfi WasmCfgTvAudit Audit Arm64Audit WasmAudit PtxAudit LangAudit TvAudit ProtocolAudit CoreAudit SpirvAudit MetalAudit WgslAudit SeccompAudit GuardAudit mw-gen-blood
lake env lean --run MallowCert/LangAudit.lean
lake exe mw-gen-blood --check
echo "mw-gen-blood --check passed"
lake build MallowCert:static.export

prefix=$(lean --print-prefix)
vendor=../compiler/vendor
mkdir -p "$vendor/lib" "$vendor/include/lean"
cp .lake/build/lib/libmallow_x2dcert_MallowCert.a.export "$vendor/lib/libmwlean.a"
for lib in Std Init leanrt cadical; do
    cp "$prefix/lib/lean/lib$lib.a" "$vendor/lib/"
done
for lib in c++ c++abi gmp uv unwind; do
    cp "$prefix/lib/lib$lib.a" "$vendor/lib/"
done
cp "$prefix"/include/lean/*.h "$vendor/include/lean/"
printf '%s\n' "$toolchain" > "$vendor/lean_toolchain.stamp"
