#!/usr/bin/env bash
# Compile the deterministic IEEE-754 f32 physics + reflective ray tracer across
# all 7 Mallow targets, execute all 300 frames (640x360, 69,120,000 pixels) on
# real silicon, and verify 0 differing bits across every pixel and physics state.
#
# Usage:
#   ./run_demo.sh [MALLOW_BIN] [OUT_DIR]
#
# Environment overrides:
#   MALLOW   Path to mallow compiler binary (falls back to $1, PATH, ../../target/mallow)
#   FRAMES   Number of frames to render and verify (default: 300)
#   MAC      SSH host for Apple silicon ARM64 + Metal execution (default: mac)
#   NAGA     Path to naga CLI (builds offline from cargo cache if absent)
#   CC       C compiler (default: cc)
set -euo pipefail
ulimit -c 0

here=$(cd "$(dirname "$0")" && pwd)
if [[ -n "${1:-}" ]]; then
  mallow=$(realpath "$1")
elif [[ -n "${MALLOW:-}" ]]; then
  mallow=$(realpath "$MALLOW")
elif command -v mallow >/dev/null 2>&1; then
  mallow=$(command -v mallow)
elif [[ -x "$here/../../target/mallow" ]]; then
  mallow=$(realpath "$here/../../target/mallow")
else
  echo "FAIL: mallow binary not found (pass as \$1, set MALLOW, or build ../../target/mallow)" >&2
  exit 1
fi

frames=${FRAMES:-300}
mac=${MAC:-mac}
cc=${CC:-cc}

keep_out=0
if [[ -n "${2:-}" ]]; then
  work=$(mkdir -p "$2" && realpath "$2")
  keep_out=1
else
  work=$(mktemp -d /tmp/mw_det_rt_XXXXXXXX)
fi
cleanup() {
  if [[ $keep_out -eq 0 ]]; then rm -rf "$work"; fi
}
trap cleanup EXIT

art="$work/art"
out="$work/out"
mkdir -p "$art/naga" "$out"

step() { printf '\n== %s\n' "$*"; }
die() { echo "FAIL: $*" >&2; exit 1; }

step "1. Lean-certified compilation across all 7 targets (--deny-unsafe)"
build_cpu() {
  local src=$1 target=$2 emit=$3 dst=$4 log
  log=$("$mallow" build --deny-unsafe --require-tv-all --target "$target" --emit "$emit" \
    -o "$art/$dst" "$here/$src" 2>&1) || { echo "$log" >&2; die "$src -> $target ($emit)"; }
  local tv
  tv=$(printf '%s\n' "$log" | grep -m1 '^tv:' || true)
  printf '  %-18s %-7s %-6s %7d B  %s\n' "$src" "$target" "$emit" "$(stat -c %s "$art/$dst")" "$tv"
}

build_gpu() {
  local src=$1 emit=$2 dst=$3 log extra=()
  if [[ $emit == ptx ]]; then
    extra=(--require-tv-all --require-ptx-race-static)
  fi
  log=$("$mallow" build --deny-unsafe "${extra[@]}" --target ptx --emit "$emit" \
    -o "$art/$dst" "$here/$src" 2>&1) || { echo "$log" >&2; die "$src -> $emit"; }
  local info
  info=$(printf '%s\n' "$log" | grep -E '^(tv:|ptx-race:)' | tr '\n' ' ' || true)
  printf '  %-18s %-7s %-6s %7d B  %s\n' "$src" "gpu" "$emit" "$(stat -c %s "$art/$dst")" "$info"
}

for src in physics_cpu.mlw raytracer_cpu.mlw; do
  stem=${src%.mlw}
  build_cpu "$src" x86_64 elf "${stem}_x86.o"
  build_cpu "$src" arm64 macho "${stem}_arm64.o"
  build_cpu "$src" wasm32 wasm "${stem}.wasm"
done

for k in physics rt_primary rt_reflect rt_pack; do
  for emit in ptx spv metal wgsl; do
    build_gpu "${k}_gpu.mlw" "$emit" "${k}.${emit}"
  done
done

step "2. Offline shader validators (spirv-val + naga)"
for k in physics rt_primary rt_reflect rt_pack; do
  spirv-val --target-env vulkan1.4 "$art/${k}.spv"
done
echo "  spirv-val: 4 SPIR-V modules valid for Vulkan 1.4"

naga=${NAGA:-$(command -v naga || true)}
if [[ -z $naga && -x /tmp/mw_rt_tools/naga/bin/naga ]]; then
  naga=/tmp/mw_rt_tools/naga/bin/naga
fi
if [[ -z $naga ]]; then
  CARGO_TARGET_DIR="$work/naga-target" cargo install --offline --locked --quiet --root "$work/naga" naga-cli@31.0.1
  naga="$work/naga/bin/naga"
fi
for k in physics rt_primary rt_reflect rt_pack; do
  "$naga" "$art/${k}.wgsl" "$art/naga/${k}.spv" >/dev/null
done
echo "  naga $("$naga" --version | awk '{ print $NF }'): 4 WGSL modules validated & translated to SPIR-V"

step "3. Build local host runners"
cflags=(-std=gnu11 -O2 -Wall -Wextra -Werror "-I$here/verify")
"$cc" "${cflags[@]}" "$here/verify/cpu.c" "$art/physics_cpu_x86.o" "$art/raytracer_cpu_x86.o" -o "$work/host_x86"
"$cc" "${cflags[@]}" "$here/verify/cuda.c" -ldl -o "$work/host_cuda"

vk_inc=()
if [[ ! -f /usr/include/vulkan/vulkan.h ]]; then
  if [[ -f /tmp/mw_rt_tools/vkinc/usr/include/vulkan/vulkan.h ]]; then
    vk_inc=("-I/tmp/mw_rt_tools/vkinc/usr/include")
  else
    for archive in /var/cache/pacman/pkg/vulkan-headers-*.pkg.tar.zst; do
      mkdir -p "$work/vulkan-headers"
      bsdtar -xf "$archive" -C "$work/vulkan-headers" usr/include
      vk_inc=("-I$work/vulkan-headers/usr/include")
      break
    done
  fi
fi
"$cc" "${cflags[@]}" ${vk_inc[@]+"${vk_inc[@]}"} "$here/verify/vulkan.c" -ldl -o "$work/host_vulkan"

step "4. Execute $frames frames (640x360) on local silicon (x86-64, Wasm32, PTX, SPIR-V, WGSL)"
cpu_name=$(awk -F': ' '/^model name/ { print $2; exit }' /proc/cpuinfo)
echo "  [1/7] x86-64 ELF64 ($cpu_name)..."
"$work/host_x86" "$frames" 0 "$out/x86.txt" "$out/frames_0ulp.rgba"
echo "  [+1 ULP] x86-64 ELF64 butterfly-effect twin (+1 ULP on Sphere 0 px)..."
"$work/host_x86" "$frames" 1 "$out/x86_1ulp.txt" "$out/frames_1ulp.rgba"
echo "  [3/7] Wasm32 (Node $(node -v) / V8)..."
node "$here/verify/wasm.mjs" "$art" "$frames" 0 "$out/wasm.txt"
echo "  [4/7] NVIDIA PTX (CUDA driver)..."
"$work/host_cuda" "$art" "$frames" 0 "$out/ptx.txt"
echo "  [5/7] Vulkan SPIR-V (Vulkan 1.4 compute)..."
"$work/host_vulkan" "$art" "$frames" 0 "$out/spv.txt"
echo "  [7/7] WebGPU WGSL (Naga -> Vulkan SPIR-V)..."
"$work/host_vulkan" "$art/naga" "$frames" 0 "$out/wgsl.txt"

step "5. Execute $frames frames (640x360) on remote Apple silicon ($mac: ARM64 Mach-O + Metal)"
rm -rf "$work/mac_stage" && mkdir -p "$work/mac_stage"
cp "$here/verify"/{scene.h,cpu.c,metal.m} \
   "$art"/{physics_cpu_arm64.o,raytracer_cpu_arm64.o,physics.metal,rt_primary.metal,rt_reflect.metal,rt_pack.metal} \
   "$work/mac_stage/"

tar -C "$work/mac_stage" -cf - . | ssh -o BatchMode=yes -o ConnectTimeout=10 "$mac" "
  set -eu
  ulimit -c 0
  rwork=\$(mktemp -d /tmp/mw_det_rt_XXXXXXXX)
  trap 'rm -rf \"\$rwork\"' EXIT
  cd \"\$rwork\"
  tar -xf -
  {
    if ! xcrun -sdk macosx metal --version >/dev/null 2>&1; then
      TOOLCHAINS=\$(xcodebuild -showComponent MetalToolchain | awk '/Toolchain Identifier:/ { print \$NF }')
      export TOOLCHAINS
    fi
    for s in physics rt_primary rt_reflect rt_pack; do
      xcrun -sdk macosx metal -Wno-unused-variable -fno-fast-math -ffp-contract=off -c \"\$s.metal\" -o \"\$s.air\"
    done
    xcrun -sdk macosx metallib physics.air rt_primary.air rt_reflect.air rt_pack.air -o raytracer.metallib
    clang -std=gnu11 -O2 -Wall -Wextra -Werror cpu.c physics_cpu_arm64.o raytracer_cpu_arm64.o -o host_arm64
    clang -std=gnu11 -O2 -Wall -Wextra -Werror -fobjc-arc -framework Metal -framework Foundation metal.m -o host_metal
    ./host_arm64 $frames 0 arm64.txt
    ./host_metal . $frames 0 metal.txt
    sysctl -n machdep.cpu.brand_string > mac_cpu.txt
  } >&2
  tar -cf - arm64.txt metal.txt mac_cpu.txt
" | tar -C "$out" -xf -

step "6. Bit-exact parity verification across all 7 targets"
total_px=$((frames * 640 * 360))
total_bytes=$((total_px * 4))
total_bits=$((total_bytes * 8))
ref_all=$(awk '/^ALL / { print $2 }' "$out/x86.txt")

targets=(x86 arm64 wasm ptx spv metal wgsl)
labels=(
  "x86-64 ELF64"
  "ARM64 Mach-O"
  "Wasm32"
  "NVIDIA PTX"
  "Vulkan SPIR-V"
  "Apple Metal"
  "WebGPU WGSL"
)
mac_cpu=$(cat "$out/mac_cpu.txt")
devices=(
  "$cpu_name"
  "$mac_cpu"
  "Node $(node -v) / V8"
  "NVIDIA RTX 5070 Ti (CUDA)"
  "NVIDIA RTX 5070 Ti (Vulkan 1.4)"
  "$mac_cpu GPU (Metal strict)"
  "Naga -> Vulkan (RTX 5070 Ti)"
)

printf '\n| Target | Hardware / Runtime | Frames | Pixels Checked | Bytes Checked | Stream SHA-256 (first 16) | Diff Bits |\n'
printf '| --- | --- | ---: | ---: | ---: | --- | ---: |\n'

for i in "${!targets[@]}"; do
  t=${targets[$i]}
  cmp -s "$out/x86.txt" "$out/${t}.txt" || die "${labels[$i]} diverged from x86-64 reference!"
  t_all=$(awk '/^ALL / { print $2 }' "$out/${t}.txt")
  printf '| %s | %s | %d | %d | %d | `%s` | 0 |\n' \
    "${labels[$i]}" "${devices[$i]}" "$frames" "$total_px" "$total_bytes" "${t_all:0:16}"
done

printf '\nPASS: All 7 targets matched bit-for-bit across %d frames (%d pixels, %d bytes, %d bits, 0 differing bits)\n' \
  "$frames" "$total_px" "$total_bytes" "$total_bits"
printf 'Full 300-frame RGBA8 stream SHA-256: %s\n' "$ref_all"
