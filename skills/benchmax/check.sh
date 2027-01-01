#!/usr/bin/env bash
# Run the skill's commands offline: MALLOW=/path/to/mallow skills/benchmax/check.sh
set -euo pipefail
skill=$(cd "$(dirname "$0")" && pwd)
compiler=${1:-${MALLOW:-$(command -v mallow || echo "$skill/../../target/mallow")}}
mallow=$(realpath "$(command -v "$compiler" || echo "$compiler")")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail() { echo "FAIL $*" >&2; exit 1; }
offline() { PATH="" MALLOW_CERT_BIN=/bin/false "$mallow" "$@"; }

cd "$tmp"
cp "$skill/../../examples/interop/kernel/add_bytes.mlw" kernel.mlw
cp "$skill/../mallow/examples/gpu_add.mlw" gpu.mlw
# PTL1 for gpu_add: four groups of 64, three disjoint buffers, no scalars.
python3 - <<'PY'
import struct
with open("grid.ptl1", "wb") as grid:
    grid.write(struct.pack("<4sII6QI", b"PTL1", 4, 3, 4096, 256, 8192, 256, 12288, 256, 0))
PY

# Execute the literal examples, including verify --launch. Never eval Markdown.
commands=0
while read -r -a cmd; do
    commands=$((commands + 1))
    offline "${cmd[@]}" >>log 2>&1 || { cat log >&2; fail "mallow ${cmd[*]}"; }
done < <(sed -n '/^```sh$/,/^```$/s/^mallow //p' "$skill/SKILL.md")
for file in kernel.o kernel.h kernel_abi.s bindings.blood bindings.rs gpu.ptx; do
    [[ -s $file ]] || fail "missing $file"
done
grep -F 'tv: compared 2/2 procs' log
grep -F 'assumptions: none (0 trust boundaries)' log
grep -F 'LEAN VERIFIED: kernel.o' log
grep -F 'assumptions: no unsafe or external code (0 trust boundaries)' log
grep -F 'LEAN VERIFIED: gpu.ptx' log

# Drop the mask on real AVX-512 tail loads. No AVX-512 hardware needed.
cp "$skill/../../examples/hello_add_bytes.mlw" masked.mlw
sed 's/ {km} {z}//' masked.mlw > broken.mlw
if offline build --deny-unsafe --emit elf -o broken.o broken.mlw >reject 2>&1; then
    fail 'accepted an unmasked tail'
else
    status=$?
fi
grep -Fq 'error[E0341]' reject || { cat reject >&2; fail 'wrong rejection'; }
[[ ! -e broken.o ]] || fail 'rejected build wrote an object'
echo "broken tail: E0341, exit $status, no object"
offline build --deny-unsafe --emit elf -o masked.o masked.mlw
offline verify masked.o --against masked.mlw

# Run the existing C oracle against the exact verified object and a safe wrong answer.
oracle() {
    local object=$1 format=$2 first_bad_length=$3
    shift 3
    local host=(cc -std=c11 -O2 -I. "$@" "$skill/../../examples/interop/c/main.c" kernel_abi.s -o demo)
    "${host[@]}" "$object"
    ./demo
    offline build --deny-unsafe --emit "$format" -o wrong.o wrong.mlw
    "${host[@]}" wrong.o
    if ./demo >result 2>&1; then fail 'accepted subtraction for addition'; fi
    grep -Fq "FAIL add_bytes n=$first_bad_length " result || { cat result >&2; fail 'wrong parity failure'; }
    echo 'parity: caught certified wrong answer'
}

case $(uname -sm) in
    'Linux x86_64')
        cp kernel.h add_bytes.h
        sed 's/a\[i\] + b\[i\]/a[i] - b[i]/g' kernel.mlw > wrong.mlw
        oracle kernel.o elf 1
        ;;
    'Darwin arm64')
        cat > neon.mlw <<'MLW'
target arm64;

export proc add_bytes(dst: mut slice<u8>, a: slice<u8>, b: slice<u8>) {
  if dst.len != a.len { return; }
  if dst.len != b.len { return; }
  lease i: u64 = 0;
  if dst.len >= 16 {
    lease last: u64 = dst.len - 16;
    lease x: v128;
    lease y: v128;
    while i <= last {
      ldr x, [a.ptr + i];
      ldr y, [b.ptr + i];
      add x.16b, x.16b, y.16b;
      str x, [dst.ptr + i];
      i += 16;
    }
  }
  while i < dst.len {
    dst[i] = a[i] + b[i];
    i += 1;
  }
}
MLW
        sed -n '/^export proc find_byte(/,$p' kernel.mlw >> neon.mlw
        offline build --deny-unsafe --require-tv-all --emit macho --assumptions \
            --c-header add_bytes.h --c-abi-asm neon_abi.s -o neon.o neon.mlw
        offline verify neon.o --against neon.mlw

        # The fingerprint sidecar uses ELF directives even for Mach-O.
        # Keep the generated constants and give C symbols Darwin's leading _.
        sed -e 's/^\.section \.rodata$/.const/' -e '/^\.section /d' \
            -e '/^\.type /d' -e '/^\.size /d' -e 's/__mw_abi_/___mw_abi_/g' \
            neon_abi.s > kernel_abi.s
        # Mutate only the vector loop. The first wrong answer must be at 16 bytes.
        sed 's/add x\.16b/sub x.16b/' neon.mlw > wrong.mlw
        oracle neon.o macho 16 -D_DARWIN_C_SOURCE
        ;;
    *) echo 'SKIP C oracle (needs Linux x86-64 or Apple Silicon macOS)' ;;
esac
echo "benchmax: $commands documented commands, ELF and PTX verified, broken tail rejected"
