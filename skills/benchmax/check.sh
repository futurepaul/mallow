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
if [[ $(uname -sm) == 'Linux x86_64' ]]; then
    cp kernel.h add_bytes.h
    host() {
        cc -std=c11 -O2 -I. "$skill/../../examples/interop/c/main.c" "$1" kernel_abi.s -o demo
    }
    host kernel.o
    ./demo
    sed 's/a\[i\] + b\[i\]/a[i] - b[i]/g' kernel.mlw > wrong.mlw
    offline build --deny-unsafe --emit elf -o wrong.o wrong.mlw
    host wrong.o
    if ./demo >result 2>&1; then fail 'accepted subtraction for addition'; fi
    grep -Fq 'FAIL add_bytes n=' result || { cat result >&2; fail 'wrong parity failure'; }
    echo 'parity: caught certified wrong answer'
else
    echo 'SKIP C oracle (needs Linux x86-64)'
fi
echo "benchmax: $commands documented commands, ELF and PTX verified, broken tail rejected"
