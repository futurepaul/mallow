#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
export LEAN_NUM_THREADS=2

dir=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$dir/../.." && pwd)
bin=${1:-$root/target/mallow}
[[ $bin == /* ]] || bin="$PWD/$bin"
[[ -x $bin ]] || { echo "missing mallow binary: $bin" >&2; exit 2; }

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

"$bin" fmt --check "$dir/vbmi_kernels.mlw"
PATH="" MALLOW_CERT_BIN=/bin/false "$bin" build --target x86_64 --deny-unsafe --emit elf \
    -o "$tmp/vbmi_kernels.o" "$dir/vbmi_kernels.mlw"

# Verify GNU objdump disassembles every intended instruction mnemonic from our emitted ELF bytes.
objdump -d -M intel "$tmp/vbmi_kernels.o" > "$tmp/disasm.txt"
for mnem in \
    vpermb vpermi2b vpshufb vpcompressb vpexpandb \
    vpmovb2m vpcmpeqb vpcmpgtb vpalignr \
    kmovw kmovd kmovq \
    kandw kandd kandq korw kord korq kxorw kxord kxorq knotw knotd knotq; do
    if ! grep -qw "$mnem" "$tmp/disasm.txt"; then
        echo "FAIL: expected mnemonic '$mnem' not found in objdump disassembly" >&2
        exit 1
    fi
done
echo "objdump: all 24 expected VBMI/VBMI2/opmask/slide mnemonics verified"

cc -O2 -Wall -Wextra -Werror "$dir/driver.c" "$tmp/vbmi_kernels.o" -o "$tmp/runner"
"$tmp/runner" > "$tmp/hw_cases.txt"
count=$(wc -l < "$tmp/hw_cases.txt")

(cd "$root/lean" && lake env lean --run "$dir/Eval.lean" < "$tmp/hw_cases.txt")
echo "golden: $count real-silicon cases matched MallowCert.Core.Simd with 0 differing bits"
