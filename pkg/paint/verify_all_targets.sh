#!/usr/bin/env bash
# Build every pkg/paint kernel offline, draw the same scenes on every target, and
# require each frame to match Paint.Scalar byte for byte.
#
#   ./verify_all_targets.sh [MALLOW]
#
# Needs blood, cc, node, spirv-val, an NVIDIA GPU with CUDA and Vulkan 1.4, and
# `ssh mac` to an Apple silicon Mac with Xcode. A missing target is a failure,
# not a skip. MAC names another ssh host. NAGA names a naga binary; without one
# on PATH, naga-cli is built from the local cargo cache.
#
# Scenes, from src/scene.blood:
#   ui      256x256 app window, the finished frame
#   narrow  1500 random commands on 61x47, the frame after every command
#   wide    500 random commands on 523x9, the frame after every command
set -euo pipefail
ulimit -c 0
here=$(cd "$(dirname "$0")" && pwd)
mallow=$(realpath "${1:-${MALLOW:-$here/../../target/mallow}}")
mac=${MAC:-mac}
cc=${CC:-cc}
scenes=(ui narrow wide)
ops=(fill_rect blend_over linear_grad rounded_rect glyph_blit)
export BLOOD_JOBS=${BLOOD_JOBS:-2}

work=$(mktemp -d /tmp/mw_paint_XXXXXXXX)
trap 'rm -rf "$work"' EXIT
art=$work/art out=$work/out
mkdir "$art" "$out" "$art/naga"

step() { printf '\n== %s\n' "$*"; }
die() { echo "FAIL $*" >&2; exit 1; }

step "Lean-checked builds, with no PATH and no external checker"
build() { # SOURCE TARGET EMIT OUTPUT
    local log
    log=$(env PATH= MALLOW_CERT_BIN=/bin/false "$mallow" build --deny-unsafe --target "$2" --emit "$3" \
        -o "$art/$4" "$here/$1" 2>&1) || { echo "$log" >&2; die "$1 for $2 $3"; }
    [[ -s $art/$4 ]] || die "$1 for $2 $3 wrote nothing"
    printf '  %-32s %-7s %-6s %6d bytes\n' "$1" "$2" "$3" "$(stat -c %s "$art/$4")"
}
build kernels/paint_cpu.mlw x86_64 elf paint_cpu.o
build kernels/paint_avx2.mlw x86_64 elf paint_avx2.o
build kernels/paint_cpu.mlw arm64 macho paint_arm64.o
build kernels/paint_cpu.mlw wasm32 wasm paint_cpu.wasm
for op in "${ops[@]}"; do
    for emit in ptx spv metal wgsl; do build "shaders/${op}_gpu.mlw" ptx "$emit" "${op}_gpu.$emit"; done
done

step "Validators"
for op in "${ops[@]}"; do spirv-val --target-env vulkan1.4 "$art/${op}_gpu.spv"; done
echo "  spirv-val: ${#ops[@]} modules valid for Vulkan 1.4"
naga=${NAGA:-$(command -v naga || true)}
if [[ -z $naga ]]; then
    CARGO_TARGET_DIR=$work/naga-target cargo install --offline --locked --quiet --root "$work/naga" naga-cli@31.0.1
    naga=$work/naga/bin/naga
fi
# Naga validates each module, then translates it so that Vulkan can run it.
for op in "${ops[@]}"; do "$naga" "$art/${op}_gpu.wgsl" "$art/naga/${op}_gpu.spv" >/dev/null; done
echo "  naga $("$naga" --version | awk '{ print $NF }'): ${#ops[@]} WGSL modules valid"

step "Reference frames from Blood"
# paint_verify depends on this package by path, which needs a common workspace.
mkdir "$work/ws" "$work/ws/paint"
cp -r "$here"/{package.blood,src,vendor,verify} "$work/ws/paint/"
echo 'Workspace { members: ["paint", "paint/verify/blood"] }' > "$work/ws/workspace.blood"
(cd "$work/ws" && blood build paint_verify.main -o "$work/paint_verify") >"$work/blood.log" 2>&1 ||
    { cat "$work/blood.log" >&2; die "building paint_verify"; }
declare -A blood_ns
while read -r scene tier ns; do
    [[ $scene != ui ]] || blood_ns[$tier]=$ns
    echo "  $scene drawn by Paint.$([[ $tier == scalar ]] && echo Scalar || echo "Auto ($tier)")"
done < <("$work/paint_verify" "$out")
for scene in "${scenes[@]}"; do [[ -s $out/$scene.scalar.rgba && -s $out/$scene.bin ]] || die "no $scene scene"; done

rows=()
# Compare one target's three outputs with the reference and add a table row.
check() { # LABEL SUFFIX NS DEVICE
    local scene
    for scene in "${scenes[@]}"; do
        cmp "$out/$scene.scalar.rgba" "$out/$scene.$2.rgba" || die "$1: $scene is not bit-exact"
    done
    local sha frames
    sha=$(sha256sum < "$out/ui.$2.rgba")
    frames=$(cat "$out/narrow.$2.rgba" "$out/wide.$2.rgba" | sha256sum)
    rows+=("| $1 | $4 | \`${sha:0:16}\` | \`${frames:0:16}\` | $(awk -v ns="$3" 'BEGIN { printf "%.1f", ns / 1000 }') |")
    echo "  $1: 0 bytes differ on $4"
}
# Draw every scene with a local host, then check it.
run() { # LABEL SUFFIX COMMAND... with SCENE and OUT appended by `host`
    local label=$1 suffix=$2 scene ns device ui_ns=
    shift 2
    for scene in "${scenes[@]}"; do
        read -r ns device < <("$1" "${@:2}" "$out/$scene.bin" "$out/$scene.$suffix.rgba" 1001 "$artifacts")
        [[ -n ${ns:-} ]] || die "$label did not finish $scene"
        [[ $scene != ui ]] || ui_ns=$ns
    done
    check "$label" "$suffix" "$ui_ns" "${cpu:-$device}"
}

step "This machine"
flags=(-std=gnu11 -O2 -Wall -Wextra -Werror "-I$here/verify")
"$cc" "${flags[@]}" "$here/verify/cpu.c" "$art/paint_cpu.o" -o "$work/host_base"
"$cc" "${flags[@]}" -DPAINT_AVX2 "$here/verify/cpu.c" "$art/paint_cpu.o" "$art/paint_avx2.o" -o "$work/host_avx2"
"$cc" "${flags[@]}" "$here/verify/cuda.c" -ldl -o "$work/host_cuda"
include=()
if [[ ! -f /usr/include/vulkan/vulkan.h ]]; then
    for archive in /var/cache/pacman/pkg/vulkan-headers-*.pkg.tar.zst; do
        mkdir -p "$work/vulkan-headers"
        bsdtar -xf "$archive" -C "$work/vulkan-headers" usr/include
        include=("-I$work/vulkan-headers/usr/include")
        break
    done
fi
"$cc" "${flags[@]}" ${include[@]+"${include[@]}"} "$here/verify/vulkan.c" -ldl -o "$work/host_vulkan"

cpu=$(awk -F': ' '/^model name/ { print $2; exit }' /proc/cpuinfo)
check "Blood \`Paint.Scalar\` (reference)" scalar "${blood_ns[scalar]}" "$cpu"
for tier in "${!blood_ns[@]}"; do
    [[ $tier == scalar ]] || check "Blood \`Paint.Auto\` ($tier)" auto "${blood_ns[$tier]}" "$cpu"
done
artifacts=$art
run "x86-64 base ELF" base "$work/host_base"
run "x86-64 AVX2 ELF" avx2 "$work/host_avx2"
cpu=
run "Wasm32" wasm node "$here/verify/wasm.mjs"
run "PTX" cuda "$work/host_cuda"
run "SPIR-V" vulkan "$work/host_vulkan"
artifacts=$art/naga
run "WGSL, through naga to SPIR-V" wgsl "$work/host_vulkan"

step "$mac"
# One ssh session owns the remote directory from creation to cleanup.
mkdir "$work/mac"
cp "$here"/verify/{host.h,cpu.c,metal.m} "$art"/{paint_arm64.o,*.metal} "$out"/*.bin "$work/mac/"
tar -C "$work/mac" -cf - . | ssh -o BatchMode=yes -o ConnectTimeout=5 "$mac" '
    set -eu
    ulimit -c 0
    work=$(mktemp -d /tmp/mw_paint_XXXXXXXX)
    trap "rm -rf \"$work\"" EXIT
    cd "$work"
    tar -xf -
    {
        if ! xcrun -sdk macosx metal --version >/dev/null 2>&1; then
            TOOLCHAINS=$(xcodebuild -showComponent MetalToolchain | awk "/Toolchain Identifier:/ { print \$NF }")
            export TOOLCHAINS
        fi
        for src in *.metal; do xcrun -sdk macosx metal -c "$src" -o "${src%.metal}.air"; done
        xcrun -sdk macosx metallib *.air -o paint.metallib
        clang -std=gnu11 -O2 -Wall -Wextra -Werror cpu.c paint_arm64.o -o host_arm64
        clang -std=gnu11 -O2 -Wall -Wextra -Werror -fobjc-arc -framework Metal -framework Foundation metal.m -o host_metal
        for host in arm64 metal; do
            for scene in ui narrow wide; do
                ./host_$host $scene.bin $scene.$host.rgba 1001 . > $scene.$host.txt
            done
        done
        sysctl -n machdep.cpu.brand_string > cpu.txt
    } >&2
    tar -cf - *.rgba *.txt
' | tar -C "$out" -xf -
read -r arm_ns _ < "$out/ui.arm64.txt"
read -r metal_ns metal_gpu < "$out/ui.metal.txt"
check "ARM64 Mach-O" arm64 "$arm_ns" "$(cat "$out/cpu.txt")"
check "Metal" metal "$metal_ns" "$metal_gpu GPU"

ui_pixels=$(($(stat -c %s "$out/ui.scalar.rgba") / 4))
fuzz_pixels=$((($(stat -c %s "$out/narrow.scalar.rgba") + $(stat -c %s "$out/wide.scalar.rgba")) / 4))
[[ $ui_pixels == 65536 ]] || die "the ui scene is $ui_pixels pixels, not 65536"
step "PASS: ${#rows[@]} runs, each 0 of $((4 * (ui_pixels + fuzz_pixels))) bytes different"
echo "ui: $ui_pixels pixels, SHA-256 $(sha256sum < "$out/ui.scalar.rgba" | cut -d' ' -f1)"
echo "fuzz (narrow then wide): $fuzz_pixels pixels in 2000 frames, SHA-256 $(cat "$out"/{narrow,wide}.scalar.rgba | sha256sum | cut -d' ' -f1)"
echo
echo "| Target | Ran on | UI frame | Fuzz frames | UI scene, median µs |"
echo "| --- | --- | --- | --- | ---: |"
printf '%s\n' "${rows[@]}"
