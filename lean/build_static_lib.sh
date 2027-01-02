#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# Count source lines before starting Lake. Ignore strings, line comments and
# nested Lean block comments so audit messages do not count as tactics.
(
# macOS ships Bash 3.2, which lacks globstar.
shopt -s dotglob
sources=(*.lean ../examples/lean_spec_demo/*.lean ../examples/wasm_oracle_demo/*.lean ../examples/deterministic_sim/*.lean)
while IFS= read -r -d '' file; do
    sources+=("$file")
done < <(find MallowCert -type f -name '*.lean' -print0)
awk -F= '
    FILENAME == "ratchet.txt" {
        if (/^[[:space:]]*(#|$)/) next
        if (NF != 2 || $1 !~ /^(bv_decide_tactic_lines|max_heartbeats_lines)$/ ||
            $2 !~ /^[0-9]+$/ || $1 in cap) {
            print "Invalid ratchet.txt line " FNR ": " $0 > "/dev/stderr"
            exit 1
        }
        cap[$1] = $2
        next
    }
    FNR == 1 { depth = 0 }
    /maxHeartbeats/ { heartbeats++ }
    {
        line = $0
        code = ""
        while (depth ? match(line, /\/-|-\//) : match(line, /\/-|--|"(\\.|[^"\\])*"/)) {
            if (!depth) code = code substr(line, 1, RSTART - 1) " "
            token = substr(line, RSTART, RLENGTH)
            line = substr(line, RSTART + RLENGTH)
            if (token == "/-") depth++
            else if (token == "-/") depth--
            else if (token == "--") { line = ""; break }
        }
        if (!depth) code = code line
        if (code ~ /(^|[^[:alnum:]_])bv_decide([^[:alnum:]_]|$)/) {
            tactics++
            print FILENAME ":" FNR ": bv_decide forbidden" > "/dev/stderr"
        }
    }
    function check(key, actual) {
        if (!(key in cap)) {
            print "Missing ratchet.txt cap for " key > "/dev/stderr"
            failed = 1
        } else if (actual > cap[key]) {
            print "Ratchet failed: " key "=" actual " exceeds ratchet.txt cap " cap[key] > "/dev/stderr"
            failed = 1
        } else print "Ratchet: " key "=" actual " <= " cap[key]
    }
    END {
        check("bv_decide_tactic_lines", tactics + 0)
        check("max_heartbeats_lines", heartbeats + 0)
        if (failed || tactics) exit 1
        print "Ratchet: 0 bv_decide tactic lines across all Lean files"
    }
' ratchet.txt "${sources[@]}"
)
if [[ ${1:-} == --check-ratchet ]]; then exit 0; fi

toolchain=$(<lean-toolchain)
version=$(lean --version)
if [[ $version != "Lean (version ${toolchain##*:v},"* ]]; then
    echo "Expected $toolchain, found $version" >&2
    exit 1
fi

# Lake's static.export facet uses the pinned llvm-ar and the library's
# native objects only. The generator and all audits belong to separate targets.
export LEAN_NUM_THREADS=2
lake build MallowCert LeanSpecDemo WasmImportAudit WasmOracleDemo DeterministicSimDemo SimdAudit Ieee754Audit MallowCert.Arm64.CfgTvFfi MallowCert.X86.CfgTvFfi X86CfgTvAudit MallowCert.Wasm.CfgTvFfi WasmCfgTvAudit MallowCert.Ptx.CfgTvFfi PtxCfgTvAudit Audit Arm64Audit WasmAudit PtxAudit LangAudit CoreAudit SpirvAudit MetalAudit WgslAudit SeccompAudit GuardAudit mw-gen-blood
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
# Darwin supplies libc++, its ABI and the unwinder through the system SDK.
case $(uname -s) in
    Linux) runtime=(c++ c++abi gmp uv unwind) ;;
    Darwin) runtime=(gmp uv) ;;
    *) echo "Unsupported host: $(uname -s)" >&2; exit 1 ;;
esac
for lib in "${runtime[@]}"; do
    cp "$prefix/lib/lib$lib.a" "$vendor/lib/"
done
cp "$prefix"/include/lean/*.h "$vendor/include/lean/"
printf '%s\n' "$toolchain" > "$vendor/lean_toolchain.stamp"
