#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

if [[ "${1:-}" == "--clean" ]]; then
    rm -rf build vendor .blood
    exit 0
fi

find_mallow() {
    if [[ -n "${MALLOW:-}" && -x "${MALLOW}" ]]; then
        echo "${MALLOW}"
        return 0
    fi
    if command -v mallow >/dev/null 2>&1; then
        command -v mallow
        return 0
    fi
    if [[ -x "../../target/mallow" ]]; then
        echo "../../target/mallow"
        return 0
    fi
    if [[ -x "$HOME/.local/bin/mallow" ]]; then
        echo "$HOME/.local/bin/mallow"
        return 0
    fi
    if [[ -x "$HOME/.cache/mallow/mallow" ]]; then
        echo "$HOME/.cache/mallow/mallow"
        return 0
    fi
    echo "error: could not find 'mallow' binary; add it to PATH or set MALLOW=/path/to/mallow" >&2
    exit 1
}

cpu_has_avx512() {
    if [[ ! -r /proc/cpuinfo ]]; then
        return 1
    fi
    local flags
    flags="$(awk -F: '/^flags[[:space:]]*:/ { print $2; exit }' /proc/cpuinfo)"
    for feat in avx512f avx512bw avx2 bmi2 pclmulqdq; do
        if [[ " $flags " != *" $feat "* ]]; then
            return 1
        fi
    done
    return 0
}

MALLOW_BIN="$(find_mallow)"
BLOOD_BIN="${BLOOD:-blood}"
AR="${AR:-ar}"

OS="$(uname -s)"
ARCH="$(uname -m)"

case "$OS:$ARCH" in
    Darwin:arm64|Darwin:aarch64)
        TARGET="arm64"
        EMIT="macho"
        KERNEL="kernels/csv_scan_arm64.mlw"
        TIER="arm64-neon"
        ;;
    Linux:aarch64|Linux:arm64)
        TARGET="arm64"
        EMIT="elf"
        KERNEL="kernels/csv_scan_arm64.mlw"
        TIER="arm64-neon"
        ;;
    Linux:x86_64)
        TARGET="x86_64"
        EMIT="elf"
        case "${MALLOW_KERNEL:-auto}" in
            avx512)
                KERNEL="kernels/csv_scan_avx512.mlw"
                TIER="avx512"
                ;;
            avx2)
                KERNEL="kernels/csv_scan_avx2.mlw"
                TIER="avx2"
                ;;
            auto)
                if cpu_has_avx512; then
                    KERNEL="kernels/csv_scan_avx512.mlw"
                    TIER="avx512"
                else
                    KERNEL="kernels/csv_scan_avx2.mlw"
                    TIER="avx2"
                fi
                ;;
            *)
                echo "error: unknown MALLOW_KERNEL='${MALLOW_KERNEL}' (expected 'avx512' or 'avx2')" >&2
                exit 1
                ;;
        esac
        ;;
    *)
        echo "error: unsupported host $OS/$ARCH (supported: Linux x86_64/aarch64, macOS arm64)" >&2
        exit 1
        ;;
esac

mkdir -p build vendor/lib

echo "==> [1/5] Certifying $KERNEL ($TARGET/$EMIT, tier=$TIER) with Lean 4 + CFG-TV"
"$MALLOW_BIN" build \
    --target "$TARGET" \
    --deny-unsafe \
    --require-tv-all \
    --tv-report \
    --assumptions \
    --emit "$EMIT" \
    -o build/csv_scan.o \
    "$KERNEL"

echo "==> [2/5] Re-verifying emitted object bytes on disk (mallow verify)"
"$MALLOW_BIN" verify build/csv_scan.o --against "$KERNEL"

rm -f vendor/lib/libcsv_scan.a
"$AR" rcs vendor/lib/libcsv_scan.a build/csv_scan.o

echo "==> [3/5] Generating Blood extern service bindings (src/csv_scan_ffi.blood)"
"$MALLOW_BIN" bindgen --blood \
    --namespace benchmax_blood.ffi \
    --service CsvScanKernels \
    --lib csv_scan \
    -o src/csv_scan_ffi.blood \
    "$KERNEL"

echo "==> [4/5] Negative safety check: broken_overread.mlw must fail closed with E0341"
BROKEN_OBJ="build/broken_overread.o"
rm -f "$BROKEN_OBJ"
set +e
BROKEN_OUT="$("$MALLOW_BIN" build --target x86_64 --deny-unsafe --emit elf -o "$BROKEN_OBJ" kernels/broken_overread.mlw 2>&1)"
BROKEN_STATUS=$?
set -e

if [[ "$BROKEN_STATUS" -eq 0 ]]; then
    echo "error: expected kernels/broken_overread.mlw to fail certification, but it succeeded" >&2
    exit 1
fi
if [[ "$BROKEN_OUT" != *"E0341"* ]]; then
    echo "error: expected E0341 bounds diagnostic for broken_overread.mlw, got:" >&2
    echo "$BROKEN_OUT" >&2
    exit 1
fi
if [[ -e "$BROKEN_OBJ" ]]; then
    echo "error: fail-closed violated: $BROKEN_OBJ was emitted on E0341" >&2
    exit 1
fi
echo "ok: broken_overread.mlw refused with E0341 (0 object bytes emitted)"

if [[ "${1:-}" == "--gen-only" ]]; then
    exit 0
fi

echo "==> [5/5] Typechecking and linting Blood package (0 warnings required)"
export BLOOD_JOBS="${BLOOD_JOBS:-2}"
"$BLOOD_BIN" check
"$BLOOD_BIN" lint --format compact
echo "ok: benchmax_blood built, Lean-certified, checked, and lint-clean"
