#!/usr/bin/env bash
# Rebuild the pkg/bytes kernels and dispatcher with `mallow pack` and check them.
#
#   ./build_pack.sh [OUT_DIR]           build the Lean-checked archive, compare vendor/ with it, run the guard test
#   ./build_pack.sh --update [OUT_DIR]  also replace the generated files in vendor/
#
# MALLOW names the compiler, by default target/mallow from scripts/build.sh.
# `blood build` and `blood test` do not need this script. They compile the
# generated sources in vendor/, which hold the same machine code as the archive.
set -euo pipefail
ulimit -c 0
cd "$(dirname "$0")"
mallow=${MALLOW:-../../target/mallow}
cc=${CC:-cc}
update=0
if [[ ${1:-} == --update ]]; then update=1; shift; fi
if [[ $# -gt 1 || ${1:-} == -* ]]; then echo "usage: $0 [--update] [OUT_DIR]" >&2; exit 2; fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
out=${1:-$work/pack}

args=()
while IFS= read -r tier; do args+=(--tier "$tier"); done < pack.tiers
"$mallow" pack --name bytes_pack --out-dir "$out" --scalar-ns fallback --vendor "${args[@]}"

generated=(bytes_pack.h bytes_pack_dispatch.c add_{base,avx2,avx512,arm64}.S)
for file in "${generated[@]}"; do
    if ((update)); then install -m 644 "$out/$file" "vendor/$file"; fi
    cmp "$out/$file" "vendor/$file" || { echo "vendor/$file is stale, run $0 --update" >&2; exit 1; }
done

# The assembler must reproduce the certified .text of each archive member.
mkdir "$work/x86" "$work/arm"
archive=$(realpath "$out/libbytes_pack.a")
archive_arm64=$(realpath "$out/libbytes_pack_arm64.a")
(cd "$work/x86" && ar x "$archive")
for tier in base avx2 avx512; do
    "$cc" -c "vendor/add_$tier.S" -o "$work/vendor.o"
    objcopy -O binary -j .text "$work/vendor.o" "$work/vendor.bin"
    objcopy -O binary -j .text "$work/x86/add_$tier.o" "$work/lean.bin"
    cmp "$work/vendor.bin" "$work/lean.bin"
done
if command -v clang >/dev/null && command -v llvm-objcopy >/dev/null && command -v llvm-ar >/dev/null; then
    (cd "$work/arm" && llvm-ar x "$archive_arm64")
    clang --target=aarch64-linux-gnu -c vendor/add_arm64.S -o "$work/vendor.o"
    llvm-objcopy -O binary -j .text "$work/vendor.o" "$work/vendor.bin"
    llvm-objcopy -O binary -j .text "$work/arm/add_arm64.o" "$work/lean.bin"
    cmp "$work/vendor.bin" "$work/lean.bin"
else
    echo "SKIP arm64 byte comparison (needs clang, llvm-ar and llvm-objcopy)"
fi
echo "ok: vendor/ holds the Lean-checked machine code"

# The same test against the archive and against the vendored sources.
flags=(-std=c11 -O2 -Wall -Wextra -Werror)
api=(guard_test.c vendor/api.c vendor/bytes_pack_dispatch.c)
"$cc" "${flags[@]}" "${api[@]}" "$archive" -o "$work/guard_archive"
"$cc" "${flags[@]}" "${api[@]}" vendor/add_{base,avx2,avx512,arm64}.S -o "$work/guard_vendor"
for guard in archive vendor; do
    for cap in scalar base avx2 avx512 auto; do
        MALLOW_CPU_TIER=$cap "$work/guard_$guard"
    done
done
echo "ok: bytes archive and vendored sources agree with the reference at every tier"
