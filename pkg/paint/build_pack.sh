#!/usr/bin/env bash
# Rebuild the pkg/paint CPU kernels and dispatcher with `mallow pack` and check them.
#
#   ./build_pack.sh [OUT_DIR]           build the Lean-checked archives, compare vendor/ with them, run the guard test
#   ./build_pack.sh --update [OUT_DIR]  also replace the generated files in vendor/
#
# MALLOW names the compiler, by default target/mallow from scripts/build.sh.
# `blood build` and `blood test` do not need this script. They compile the
# generated sources in vendor/, which hold the same machine code as the archives.
set -euo pipefail
ulimit -c 0
cd "$(dirname "$0")"
mallow=$(realpath "${MALLOW:-../../target/mallow}")
cc=${CC:-cc}
update=0
if [[ ${1:-} == --update ]]; then update=1; shift; fi
if [[ $# -gt 1 || ${1:-} == -* ]]; then echo "usage: $0 [--update] [OUT_DIR]" >&2; exit 2; fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
out=$(realpath -m "${1:-$work/pack}")

# kernels/paint_cpu.mlw is the source of both the x86-64 base tier and the ARM64
# tier. `mallow pack` names its outputs after the source file, so the ARM64
# build reads the same text under a second name.
mkdir "$work/kernels"
cp kernels/*.mlw "$work/kernels/"
cp kernels/paint_cpu.mlw "$work/kernels/paint_arm64.mlw"
args=()
while IFS= read -r tier; do args+=(--tier "$tier"); done < pack.tiers
(cd "$work" && "$mallow" pack --name paint_pack --out-dir "$out" --scalar-ns fallback --vendor "${args[@]}")

generated=(paint_pack.h paint_pack_dispatch.c paint_{cpu,avx2,arm64}.S)
for file in "${generated[@]}"; do
    if ((update)); then install -D -m 644 "$out/$file" "vendor/$file"; fi
    cmp "$out/$file" "vendor/$file" || { echo "vendor/$file is stale, run $0 --update" >&2; exit 1; }
done

# The assembler must reproduce the certified .text of each archive member.
mkdir "$work/x86" "$work/arm"
(cd "$work/x86" && ar x "$out/libpaint_pack.a")
for tier in cpu avx2; do
    "$cc" -c "vendor/paint_$tier.S" -o "$work/vendor.o"
    objcopy -O binary -j .text "$work/vendor.o" "$work/vendor.bin"
    objcopy -O binary -j .text "$work/x86/paint_$tier.o" "$work/lean.bin"
    cmp "$work/vendor.bin" "$work/lean.bin"
done
if command -v clang >/dev/null && command -v llvm-objcopy >/dev/null && command -v llvm-ar >/dev/null; then
    (cd "$work/arm" && llvm-ar x "$out/libpaint_pack_arm64.a")
    clang --target=aarch64-linux-gnu -c vendor/paint_arm64.S -o "$work/vendor.o"
    llvm-objcopy -O binary -j .text "$work/vendor.o" "$work/vendor.bin"
    llvm-objcopy -O binary -j .text "$work/arm/paint_arm64.o" "$work/lean.bin"
    cmp "$work/vendor.bin" "$work/lean.bin"
else
    echo "SKIP arm64 byte comparison (needs clang, llvm-ar and llvm-objcopy)"
fi
echo "ok: vendor/ holds the Lean-checked machine code"

# The same test against the archive and against the vendored sources.
flags=(-std=c11 -O2 -Wall -Wextra -Werror)
"$cc" "${flags[@]}" guard_test.c vendor/paint_pack_dispatch.c "$out/libpaint_pack.a" -o "$work/guard_archive"
"$cc" "${flags[@]}" guard_test.c vendor/paint_pack_dispatch.c vendor/paint_{cpu,avx2,arm64}.S -o "$work/guard_vendor"
for guard in archive vendor; do "$work/guard_$guard"; done
echo "ok: paint archive and vendored sources agree with the reference at every tier"
