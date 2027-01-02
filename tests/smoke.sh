#!/usr/bin/env bash
# Usage: tests/smoke.sh [MALLOW_BINARY]   (default: target/mallow, from scripts/build.sh)
set -euo pipefail
shopt -s nullglob
ulimit -c 0
root=$(cd "$(dirname "$0")/.." && pwd)
bin=${1:-$root/target/mallow}
[[ $bin == /* ]] || bin="$PWD/$bin"
cd "$root"
[[ -x $bin ]] || { echo "smoke: no mallow binary at $bin (run scripts/build.sh or pass a path)" >&2; exit 2; }

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
failures=0
fail() { echo "FAIL: $*" >&2; failures=$((failures + 1)); }

# In-process Lean only: no PATH and no external certifier to fall back on.
offline() { PATH="" MALLOW_CERT_BIN=/bin/false "$bin" "$@"; }
build() { # target format output source
    offline build --target "$1" --deny-unsafe --emit "$2" -o "$3" "$4" >"$tmp/log" 2>&1 && return
    fail "$4 ($1 $2) was rejected"
    cat "$tmp/log" >&2
    return 1
}
same() { # fresh vendored
    cmp "$1" "$2" || fail "$2 differs from fresh compiler output"
}

"$bin" probe-mach
"$bin" doc-test README.md
for file in examples/*.mlw; do
    name=$(basename "$file" .mlw)
    "$bin" fmt --check "$file"
    offline build --deny-unsafe --emit elf -o "$tmp/$name.o" "$file"
done
"$bin" check --deny-unsafe --certify-inproc examples
cc -O2 -Wall -Wextra -Werror tests/csrc/masked_guard_test.c \
    "$tmp/hello_add_bytes.o" "$tmp/vector_clipf.o" -o "$tmp/guard"
"$tmp/guard"

# The ledger covers CPU and Wasm. Both PTX regressions require full CFG-TV.
for file in tests/corpus/{arm64_inline_neon_alias,arm64_jump_widen,arm64_mul_const_bound,arm64_rodata_slice_len}.mlw \
            tests/corpus/{cold_shared_epilogue,inline_short_circuit,raw_byte_rodata,x86_fp_conv_store}.mlw; do
    "$bin" fmt --check "$file"
done
python3 scripts/corpus_ledger.py --check --mallow "$bin"
for file in tests/corpus/{ptx_dp4a_signed_cast,ptx_tile_signed_cast}.mlw; do
    "$bin" fmt --check "$file"
    offline build --deny-unsafe --require-tv-all --emit ptx -o "$tmp/cast.ptx" "$file"
    grep -Fq 'cvt.s32.u64' "$tmp/cast.ptx" || { echo "smoke: $file lost cvt.s32.u64" >&2; exit 1; }
done

# Every package kernel must build as a Lean-checked artifact, and the text that
# packages ship must be exactly what the compiler emits for the same source.
kernels=0 objects=0 vendored=0
for file in pkg/*/*.mlw; do
    vendor=$(dirname "$file")/vendor
    name=$(basename "$file" .mlw)
    target=$(sed -n 's/^target \([a-z0-9_]*\).*/\1/p' "$file")
    kernels=$((kernels + 1))
    "$bin" fmt --check "$file" >"$tmp/log" 2>&1 || fail "$file is not formatted"
    case $target in
        x86_64) formats=elf text=gas ext=s ;;
        arm64)  formats="elf macho" text=gas ext=s ;;
        ptx)    formats=ptx text=ptx ext=ptx ;;
        *) fail "$file: no package rule for target '$target'"; continue ;;
    esac
    for format in $formats; do
        if build "$target" "$format" "$tmp/$name.$format" "$file"; then objects=$((objects + 1)); fi
    done
    # `mallow pack` packages ship object bytes, which build_pack.sh compares below.
    if [[ $ext == s && -e $(dirname "$file")/pack.tiers ]]; then continue; fi
    fresh=$tmp/$vendor/$name.$ext
    mkdir -p "$tmp/$vendor"
    # Object builds do not cover the text printer, so emit the shipped format too.
    if build "$target" "$text" "$fresh" "$file"; then same "$fresh" "$vendor/$name.$ext"; fi
    abi=$vendor/abi_${name##*_}.s
    if [[ $target == x86_64 ]]; then
        "$bin" bindgen --c "$file" -o "$tmp/abi.h" --c-abi-asm "$tmp/$abi" >/dev/null
        same "$tmp/$abi" "$abi"
    fi
done

for script in pkg/*/build_pack.sh; do
    if ! MALLOW=$bin "$script" >"$tmp/log" 2>&1; then
        fail "$script failed"
        cat "$tmp/log" >&2
    fi
done

# No vendored text may lack a source kernel.
for file in pkg/*/vendor/*.s pkg/*/vendor/*.ptx; do
    vendored=$((vendored + 1))
    [[ -e $tmp/$file ]] || fail "$file was not produced by any package kernel"
done

# Decode each string array in the embedded PTX headers. Together they must be
# exactly the package's fresh kernels, each embedded once.
embeds=0
for dir in pkg/*/vendor; do
    ptx=("$tmp/$dir"/*.ptx) header=("$dir"/*_ptx_embed.h)
    if ((${#ptx[@]} == 0 && ${#header[@]} == 0)); then continue; fi
    if ((${#ptx[@]} == 0 || ${#header[@]} != 1)); then
        fail "$dir needs exactly one PTX embed header for its PTX kernels"
        continue
    fi
    out=$tmp/embed/$dir
    mkdir -p "$out"
    awk -v out="$out" '
        /^static const char / { file = out "/" ++n ".ptx"; next }
        file == "" { next }
        $0 == ";" { file = ""; next }
        !/^    ".*\\n"$/ { print FILENAME ":" FNR ": not a kernel string line" > "/dev/stderr"; exit 1 }
        {
            line = substr($0, 6, length($0) - 8)
            gsub(/\\t/, "\t", line); gsub(/\\"/, "\"", line); gsub(/\\\\/, "\\", line)
            print line > file
        }' "${header[0]}" || fail "${header[0]} is malformed"
    want=$(sha256sum "${ptx[@]}" | cut -d' ' -f1 | sort)
    got=$(sha256sum /dev/null "$out"/*.ptx | tail -n +2 | cut -d' ' -f1 | sort)
    [[ $want == "$got" ]] || fail "${header[0]} differs from fresh PTX output"
    embeds=$((embeds + 1))
done

((failures == 0)) || { echo "smoke: $failures package check(s) failed" >&2; exit 1; }
echo "smoke: $kernels package kernels, $objects Lean-checked artifacts, $vendored vendored texts and $embeds PTX headers match"

# The shipped text itself, against PROT_NONE pages on both sides of every buffer.
guards=0
for file in pkg/*/guard_test.c; do
    dir=$(dirname "$file")
    cc -std=c11 -O2 -march=x86-64 -Wall -Wextra -Werror "$file" "$dir"/vendor/*.c "$dir"/vendor/*.S \
        -ldl -lpthread -lm -o "$tmp/pkg_guard"
    "$tmp/pkg_guard"
    guards=$((guards + 1))
done

# Cached verdicts could predate the vendored text included by the .S wrappers.
BLOOD_JOBS=${BLOOD_JOBS:-2} BLOOD_NO_VERDICT_CACHE=1 blood test

echo "smoke: PASS ($kernels kernels, $guards guard suites, workspace tests)"
