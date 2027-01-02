#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")" && pwd)"
MALLOW_BIN="${MALLOW_BIN:-$ROOT_DIR/../../target/mallow}"
TMP_DIR="$(mktemp -d /tmp/mw_httpd_test.XXXXXX)"
SRV_PID=""

cleanup() {
  if [[ -n "$SRV_PID" ]]; then
    kill "$SRV_PID" 2>/dev/null || true
    wait "$SRV_PID" 2>/dev/null || true
  fi
  rm -rf "$TMP_DIR"
}
trap cleanup EXIT

echo "=== [1/5] Checking canonical formatting (mallow fmt --check) ==="
"$MALLOW_BIN" fmt --check "$ROOT_DIR/kv_store.mlw"
"$MALLOW_BIN" fmt --check "$ROOT_DIR/server_core.mlw"
"$MALLOW_BIN" fmt --check "$ROOT_DIR/raytracer.mlw"

echo "=== [2/5] In-process Lean 4 certification & assumption check ==="
"$MALLOW_BIN" check --deny-unsafe --certify-inproc --assumptions "$ROOT_DIR/kv_store.mlw"
"$MALLOW_BIN" check --deny-unsafe --certify-inproc --assumptions "$ROOT_DIR/server_core.mlw"
"$MALLOW_BIN" check --deny-unsafe --target wasm32 --certify-inproc --assumptions "$ROOT_DIR/raytracer.mlw"

echo "=== [3/5] Building stripped mallow-httpd + Wasm32 raytracer (build.sh) ==="
"$ROOT_DIR/build.sh"

python3 - "$ROOT_DIR/kv_store.o" "$ROOT_DIR/server_core.o" <<'PY'
import subprocess, sys
total = 0
for p in sys.argv[1:]:
    out = subprocess.check_output(["size", "-A", p], text=True)
    text_sz = ro_sz = 0
    for line in out.splitlines():
        parts = line.split()
        if len(parts) >= 2 and parts[0] == ".text":
            text_sz = int(parts[1])
        elif len(parts) >= 2 and parts[0] == ".rodata":
            ro_sz = int(parts[1])
    sub = text_sz + ro_sz
    total += sub
    print(f"  {p.split('/')[-1]}: .text={text_sz}B + .rodata={ro_sz}B = {sub}B")
print(f"  TOTAL certified .text+.rodata = {total}B ({total/1024:.2f} KiB)")
PY

echo "=== [4/5] Running unit + 5,000 adversarial fuzz tests (--test) ==="
"$ROOT_DIR/mallow-httpd" --test

echo "=== [5/5] Live loopback TCP smoke test (--serve on ephemeral port) ==="
PORT="$(python3 -c 'import socket; s=socket.socket(); s.bind(("127.0.0.1",0)); print(s.getsockname()[1]); s.close()')"
"$ROOT_DIR/mallow-httpd" --serve "$PORT" "$ROOT_DIR/www" >"$TMP_DIR/srv.log" 2>&1 &
SRV_PID=$!

python3 - "$PORT" "$ROOT_DIR/www" <<'PY'
import os, socket, sys, time

port = int(sys.argv[1])
www_dir = sys.argv[2]

ready = False
for _ in range(50):
    try:
        s = socket.create_connection(("127.0.0.1", port), timeout=1)
        s.close()
        ready = True
        break
    except OSError:
        time.sleep(0.05)
assert ready, f"mallow-httpd failed to bind on 127.0.0.1:{port}"

def req(raw: bytes) -> bytes:
    with socket.create_connection(("127.0.0.1", port), timeout=2) as s:
        s.sendall(raw)
        s.shutdown(socket.SHUT_WR)
        chunks = []
        while True:
            d = s.recv(65536)
            if not d:
                break
            chunks.append(d)
        return b"".join(chunks)

# 1. GET /
r_root = req(b"GET / HTTP/1.1\r\nHost: localhost\r\n\r\n")
expected_index = open(os.path.join(www_dir, "index.html"), "rb").read()
assert b"HTTP/1.1 200 OK\r\n" in r_root and b"text/html" in r_root and r_root.endswith(expected_index), r_root[:256]

# 2. GET /raytracer.html
r_html = req(b"GET /raytracer.html HTTP/1.1\r\nHost: localhost\r\n\r\n")
expected_html = open(os.path.join(www_dir, "raytracer.html"), "rb").read()
assert b"HTTP/1.1 200 OK\r\n" in r_html and b"text/html" in r_html and r_html.endswith(expected_html), r_html[:256]

# 3. GET /raytracer.wasm
r_wasm = req(b"GET /raytracer.wasm HTTP/1.1\r\nHost: localhost\r\n\r\n")
expected_wasm = open(os.path.join(www_dir, "raytracer.wasm"), "rb").read()
assert expected_wasm.startswith(b"\x00asm\x01\x00\x00\x00"), "invalid wasm header"
assert b"HTTP/1.1 200 OK\r\n" in r_wasm and b"application/wasm" in r_wasm and r_wasm.endswith(expected_wasm), r_wasm[:256]

# 4. GET /raytracer_webgpu.html
r_wgpu_html = req(b"GET /raytracer_webgpu.html HTTP/1.1\r\nHost: localhost\r\n\r\n")
expected_wgpu_html = open(os.path.join(www_dir, "raytracer_webgpu.html"), "rb").read()
assert b"HTTP/1.1 200 OK\r\n" in r_wgpu_html and b"text/html" in r_wgpu_html and r_wgpu_html.endswith(expected_wgpu_html), r_wgpu_html[:256]

# 5. GET /raytracer_webgpu.wgsl
r_wgpu_wgsl = req(b"GET /raytracer_webgpu.wgsl HTTP/1.1\r\nHost: localhost\r\n\r\n")
expected_wgpu_wgsl = open(os.path.join(www_dir, "raytracer_webgpu.wgsl"), "rb").read()
assert b"HTTP/1.1 200 OK\r\n" in r_wgpu_wgsl and b"text/plain" in r_wgpu_wgsl and r_wgpu_wgsl.endswith(expected_wgpu_wgsl), r_wgpu_wgsl[:256]

# 6. /kv/<key> PUT -> GET -> update -> DELETE -> 404
r_put = req(b"PUT /kv/livekey HTTP/1.1\r\nHost: localhost\r\nContent-Length: 7\r\n\r\nmallow!")
assert b"HTTP/1.1 201 Created\r\n" in r_put, r_put

r_get = req(b"GET /kv/livekey HTTP/1.1\r\nHost: localhost\r\n\r\n")
assert b"HTTP/1.1 200 OK\r\n" in r_get and r_get.endswith(b"\r\n\r\nmallow!"), r_get

r_upd = req(b"PUT /kv/livekey HTTP/1.1\r\nContent-Type: application/json\r\nContent-Length: 13\r\n\r\n{\"ok\":true}\n\n")
assert b"HTTP/1.1 201 Created\r\n" in r_upd, r_upd

r_get2 = req(b"GET /api/kv/livekey HTTP/1.1\r\nHost: localhost\r\n\r\n")
assert b"HTTP/1.1 200 OK\r\n" in r_get2 and b"application/json" in r_get2 and r_get2.endswith(b"{\"ok\":true}\n\n"), r_get2

r_del = req(b"DELETE /kv/livekey HTTP/1.1\r\nHost: localhost\r\n\r\n")
assert b"HTTP/1.1 200 OK\r\n" in r_del and b'{"status":"deleted"}' in r_del, r_del

r_gone = req(b"GET /kv/livekey HTTP/1.1\r\nHost: localhost\r\n\r\n")
assert b"HTTP/1.1 404 Not Found\r\n" in r_gone, r_gone

r_del2 = req(b"DELETE /kv/livekey HTTP/1.1\r\nHost: localhost\r\n\r\n")
assert b"HTTP/1.1 404 Not Found\r\n" in r_del2, r_del2

# 7. /api/kv/<key> PUT -> GET -> DELETE -> 404
r_aput = req(b"PUT /api/kv/apiproxy HTTP/1.1\r\nHost: localhost\r\nContent-Length: 6\r\n\r\nserved")
assert b"HTTP/1.1 201 Created\r\n" in r_aput, r_aput

r_aget = req(b"GET /api/kv/apiproxy HTTP/1.1\r\nHost: localhost\r\n\r\n")
assert b"HTTP/1.1 200 OK\r\n" in r_aget and r_aget.endswith(b"\r\n\r\nserved"), r_aget

r_adel = req(b"DELETE /api/kv/apiproxy HTTP/1.1\r\nHost: localhost\r\n\r\n")
assert b"HTTP/1.1 200 OK\r\n" in r_adel and b'{"status":"deleted"}' in r_adel, r_adel

r_agone = req(b"GET /api/kv/apiproxy HTTP/1.1\r\nHost: localhost\r\n\r\n")
assert b"HTTP/1.1 404 Not Found\r\n" in r_agone, r_agone

# 8. Security & 404 checks
r_trav = req(b"GET /../etc/passwd HTTP/1.1\r\nHost: localhost\r\n\r\n")
assert b"HTTP/1.1 400 Bad Request\r\n" in r_trav, r_trav

r_404 = req(b"GET /missing HTTP/1.1\r\nHost: localhost\r\n\r\n")
assert b"HTTP/1.1 404 Not Found\r\n" in r_404, r_404

print(f"PASS: live TCP smoke test on 127.0.0.1:{port} "
      f"(/, /raytracer.html, /raytracer.wasm [{len(expected_wasm)}B], "
      f"/raytracer_webgpu.html, /raytracer_webgpu.wgsl, "
      f"/kv & /api/kv PUT/GET/DELETE, 400 traversal, 404)")
PY

echo "=== ALL CHECKS PASSED ==="
