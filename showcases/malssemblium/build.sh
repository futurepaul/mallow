#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

MALLOW_BIN="${MALLOW_BIN:-/home/futurepaul/.cache/mallow/mallow}"
WGPU_PREFIX="${WGPU_PREFIX:-$HOME/.local/wgpu-native}"
WGPU_INC="${WGPU_PREFIX}/include"
WGPU_LIB="${WGPU_PREFIX}/lib/libwgpu_native.a"

BUILD_DIR="${SCRIPT_DIR}/.build"
MLW_BUILD_DIR="${BUILD_DIR}/mlw"
C_BUILD_DIR="${BUILD_DIR}/c"
VENDOR_LIB="${SCRIPT_DIR}/vendor/lib"
SRC_DIR="${SCRIPT_DIR}/src"
KERNELS_DIR="${SCRIPT_DIR}/kernels"
ASSETS_DIR="${SCRIPT_DIR}/assets"
BROWSER_BIN="${BUILD_DIR}/malssemblium"

VERIFY_PNG="/tmp/malssemblium_file_verify_$$.png"
VERIFY_HTTP_PNG="/tmp/malssemblium_http_verify_$$.png"
HTTP_PID=""

cleanup() {
    if [[ -n "${HTTP_PID}" ]]; then
        kill "${HTTP_PID}" 2>/dev/null || true
        wait "${HTTP_PID}" 2>/dev/null || true
    fi
    rm -f "${VERIFY_PNG}" "${VERIFY_HTTP_PNG}"
}
trap cleanup EXIT

if [[ ! -x "${MALLOW_BIN}" ]]; then
    echo "ERROR: mallow compiler not found or not executable at ${MALLOW_BIN}" >&2
    exit 1
fi
if [[ ! -f "${WGPU_LIB}" ]]; then
    echo "ERROR: libwgpu_native.a not found at ${WGPU_LIB}" >&2
    exit 1
fi

mkdir -p "${MLW_BUILD_DIR}" "${C_BUILD_DIR}" "${VENDOR_LIB}" "${SRC_DIR}"

echo "=== [1/4] Verifying & compiling Mallow kernels (in-proc Lean 4 + direct ELF64) + Blood bindgen ==="
MLW_MODS=(
    "dom_html:malssemblium.mw_html:MwDomHtml"
    "dom_css:malssemblium.mw_css:MwDomCss"
    "render_layout:malssemblium.mw_layout:MwRenderLayout"
    "render_fb:malssemblium.mw_fb:MwRenderFb"
    "net_http:malssemblium.mw_http:MwNetHttp"
)

MLW_OBJS=()
for entry in "${MLW_MODS[@]}"; do
    IFS=: read -r mod ns svc <<< "${entry}"
    mlw_src="${KERNELS_DIR}/${mod}.mlw"
    mlw_obj="${MLW_BUILD_DIR}/${mod}.o"
    "${MALLOW_BIN}" fmt --check "${mlw_src}"
    "${MALLOW_BIN}" check --deny-unsafe --certify-inproc --assumptions "${mlw_src}"
    PATH="" MALLOW_CERT_BIN=/bin/false "${MALLOW_BIN}" build \
        --deny-unsafe \
        --emit elf \
        -o "${mlw_obj}" \
        "${mlw_src}"
    MLW_OBJS+=("${mlw_obj}")
    "${MALLOW_BIN}" bindgen --blood \
        --namespace "${ns}" \
        --service "${svc}" \
        --lib malssemblium_kernels \
        -o "${SRC_DIR}/mw_${mod}.blood" \
        "${mlw_src}"
done

rm -f "${VENDOR_LIB}/libmalssemblium_kernels.a"
ar rcs "${VENDOR_LIB}/libmalssemblium_kernels.a" "${MLW_OBJS[@]}"
echo "  archived ${VENDOR_LIB}/libmalssemblium_kernels.a ($(stat -c %s "${VENDOR_LIB}/libmalssemblium_kernels.a") bytes)"

echo "=== [2/4] Generating xdg-shell protocol & compiling Wayland + wgpu-native C host ==="
XDG_XML="$(pkg-config --variable=pkgdatadir wayland-protocols)/stable/xdg-shell/xdg-shell.xml"
wayland-scanner client-header "${XDG_XML}" "${C_BUILD_DIR}/xdg-shell-client-protocol.h"
wayland-scanner private-code  "${XDG_XML}" "${C_BUILD_DIR}/xdg-shell-client-protocol.c"

# shellcheck disable=SC2046
C_FLAGS=(
    -O2 -std=c11 -Wall -Wextra -Werror
    -I"${WGPU_INC}"
    -I"${SCRIPT_DIR}/csrc"
    -I"${C_BUILD_DIR}"
    $(pkg-config --cflags wayland-client xkbcommon libpng16)
)

cc "${C_FLAGS[@]}" -c "${C_BUILD_DIR}/xdg-shell-client-protocol.c" -o "${C_BUILD_DIR}/xdg-shell-client-protocol.o"
cc "${C_FLAGS[@]}" -c "${SCRIPT_DIR}/csrc/mw_webgpu_host.c"        -o "${C_BUILD_DIR}/mw_webgpu_host.o"
cc "${C_FLAGS[@]}" -c "${SCRIPT_DIR}/csrc/mw_wayland_wgpu_window.c" -o "${C_BUILD_DIR}/mw_wayland_wgpu_window.o"

rm -f "${VENDOR_LIB}/libmw_browser_host.a"
ar rcs "${VENDOR_LIB}/libmw_browser_host.a" \
    "${C_BUILD_DIR}/xdg-shell-client-protocol.o" \
    "${C_BUILD_DIR}/mw_webgpu_host.o" \
    "${C_BUILD_DIR}/mw_wayland_wgpu_window.o"

# Blood packages require regular files inside vendor/lib (never symlinks)
if [[ ! -f "${VENDOR_LIB}/libwgpu_native.a" ]] || [[ "${WGPU_LIB}" -nt "${VENDOR_LIB}/libwgpu_native.a" ]]; then
    cp -f "${WGPU_LIB}" "${VENDOR_LIB}/libwgpu_native.a"
fi
echo "  archived ${VENDOR_LIB}/libmw_browser_host.a ($(stat -c %s "${VENDOR_LIB}/libmw_browser_host.a") bytes)"

echo "=== [3/4] Checking, linting, and building Blood v0.0.26 malssemblium (--release) ==="
(
    cd "${SCRIPT_DIR}"
    BLOOD_JOBS=2 blood check
    BLOOD_JOBS=2 blood lint
    BLOOD_JOBS=2 blood build --release malssemblium.main -o "${BROWSER_BIN}"
)
BIN_SIZE="$(stat -c %s "${BROWSER_BIN}")"
echo "  binary: ${BROWSER_BIN} (${BIN_SIZE} bytes)"

echo "=== [4/4] Running End-to-End Verification (file:// + Live HTTP/1.1 + WebGPU Compute Raytracer) ==="
FILE_OUT="$(cd "${SCRIPT_DIR}" && "${BROWSER_BIN}" \
    --headless \
    --file assets/raytracer_webgpu.html \
    --screenshot "${VERIFY_PNG}" \
    --width 1024 --height 720 --frames 15)"
echo "${FILE_OUT}"

HTTP_PORT="$(python3 -c 'import socket; s=socket.socket(); s.bind(("127.0.0.1",0)); print(s.getsockname()[1]); s.close()')"
python3 -m http.server "${HTTP_PORT}" --bind 127.0.0.1 --directory "${ASSETS_DIR}" >/dev/null 2>&1 &
HTTP_PID=$!
sleep 0.4

HTTP_OUT="$(cd "${SCRIPT_DIR}" && "${BROWSER_BIN}" \
    --headless \
    --url "http://127.0.0.1:${HTTP_PORT}/raytracer_webgpu.html" \
    --screenshot "${VERIFY_HTTP_PNG}" \
    --width 1024 --height 720 --frames 15)"
echo "${HTTP_OUT}"

python3 - "${VERIFY_PNG}" "${VERIFY_HTTP_PNG}" "${FILE_OUT}" "${HTTP_OUT}" <<'PY'
import re, struct, sys, zlib

file_png, http_png, file_out, http_out = sys.argv[1:5]

def decode_png_rgb_diversity(path):
    with open(path, "rb") as f:
        data = f.read()
    assert data[:8] == b"\x89PNG\r\n\x1a\n", f"{path}: invalid PNG signature"
    assert len(data) >= 32768, f"{path}: PNG too small ({len(data)} bytes)"
    pos = 8
    w = h = 0
    idat = bytearray()
    while pos < len(data):
        ln, ctype = struct.unpack(">I4s", data[pos:pos+8])
        chunk = data[pos+8:pos+8+ln]
        pos += 12 + ln
        if ctype == b"IHDR":
            w, h, bd, ct = struct.unpack(">IIBB", chunk[:10])
            assert (w, h, bd, ct) == (1024, 720, 8, 6), f"unexpected IHDR: {(w, h, bd, ct)}"
        elif ctype == b"IDAT":
            idat.extend(chunk)
        elif ctype == b"IEND":
            break
    raw = zlib.decompress(bytes(idat))
    stride = w * 4
    prev = bytearray(stride)
    buckets = set()
    non_zero_alpha = 0
    for y in range(h):
        off = y * (stride + 1)
        flt = raw[off]
        row = bytearray(raw[off+1:off+1+stride])
        if flt == 1:
            for i in range(4, stride):
                row[i] = (row[i] + row[i-4]) & 0xFF
        elif flt == 2:
            for i in range(stride):
                row[i] = (row[i] + prev[i]) & 0xFF
        elif flt == 3:
            for i in range(stride):
                a = row[i-4] if i >= 4 else 0
                row[i] = (row[i] + ((a + prev[i]) >> 1)) & 0xFF
        elif flt == 4:
            for i in range(stride):
                a = row[i-4] if i >= 4 else 0
                b = prev[i]
                c = prev[i-4] if i >= 4 else 0
                p = a + b - c
                pa, pb, pc = abs(p - a), abs(p - b), abs(p - c)
                pr = a if (pa <= pb and pa <= pc) else (b if pb <= pc else c)
                row[i] = (row[i] + pr) & 0xFF
        prev = row
        if y % 4 == 0:
            for x in range(0, w, 4):
                r, g, b, a = row[x*4:x*4+4]
                if a == 255:
                    non_zero_alpha += 1
                buckets.add(((r >> 4) << 8) | ((g >> 4) << 4) | (b >> 4))
    assert len(buckets) >= 120, f"{path}: low color diversity ({len(buckets)} RGB12 buckets)"
    print(f"  PNG audit OK: {path} ({w}x{h}, {len(data)} bytes, unique_rgb12={len(buckets)}, opaque_samples={non_zero_alpha})")

for label, txt in [("file://", file_out), ("HTTP/1.1", http_out)]:
    m_dom = re.search(r"HTML DOM:\s+(\d+) nodes", txt)
    m_css = re.search(r"CSS Engine:\s+(\d+) rules parsed,\s+(\d+) computed styles", txt)
    m_lay = re.search(r"Layout Engine:\s+doc_height=(\d+)px", txt)
    m_fps = re.search(r"avg=[0-9.]+ ms \(([0-9.]+) FPS\)", txt)
    m_http = re.search(r"status=(\d+), headers=(\d+)", txt)
    assert m_dom and int(m_dom.group(1)) >= 100, f"{label}: DOM parse failed"
    assert m_css and int(m_css.group(1)) >= 30 and int(m_css.group(2)) >= 100, f"{label}: CSS engine failed"
    assert m_lay and int(m_lay.group(1)) >= 1000, f"{label}: Layout engine failed"
    assert m_fps and float(m_fps.group(1)) >= 1000.0, f"{label}: WebGPU FPS below 1000 ({m_fps})"
    assert m_http and int(m_http.group(1)) == 200 and int(m_http.group(2)) >= 3, f"{label}: HTTP parse failed"
    print(f"  Telemetry OK [{label}]: DOM={m_dom.group(1)} nodes, CSS={m_css.group(1)} rules/{m_css.group(2)} styles, Layout={m_lay.group(1)}px, HTTP=200 ({m_http.group(2)} hdrs), WebGPU={m_fps.group(1)} FPS")

assert "Transport:      HTTP/1.1 TCP" in http_out, "expected live HTTP/1.1 TCP transport"
assert "HTTP/1.1 /raytracer_webgpu.wgsl" in http_out, "expected live HTTP/1.1 WGSL shader fetch"

decode_png_rgb_diversity(file_png)
decode_png_rgb_diversity(http_png)
print("ALL MALSSEMBLIUM END-TO-END CHECKS PASSED!")
PY
