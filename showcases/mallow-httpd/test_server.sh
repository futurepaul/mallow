#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0

ROOT_DIR="$(cd "$(dirname "$0")" && pwd)"
MALLOW_BIN="${MALLOW_BIN:-$ROOT_DIR/../../target/mallow}"
BLOOD_BIN="${BLOOD_BIN:-blood}"
export BLOOD_JOBS="${BLOOD_JOBS:-2}"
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

echo "=== [1/7] Checking zero C/H files & canonical formatting (mallow fmt --check) ==="
OWN_C="$(find "$ROOT_DIR" -maxdepth 4 \( -name '*.c' -o -name '*.h' \) -not -path '*/target/*')"
if [[ -n "$OWN_C" ]]; then
  echo "error: showcases/mallow-httpd must contain zero C/H files: $OWN_C" >&2
  exit 1
fi
"$MALLOW_BIN" fmt --check "$ROOT_DIR/kv_store.mlw"
"$MALLOW_BIN" fmt --check "$ROOT_DIR/server_core.mlw"
"$MALLOW_BIN" fmt --check "$ROOT_DIR/httpd_ring_ops.mlw"
"$MALLOW_BIN" fmt --check "$ROOT_DIR/edge/linux_net_syscalls.mlw"
"$MALLOW_BIN" fmt --check "$ROOT_DIR/raytracer.mlw"

echo "=== [2/7] In-process Lean 4 certification & --assumptions check ==="
"$MALLOW_BIN" check --deny-unsafe --certify-inproc --require-tv-all --assumptions "$ROOT_DIR/kv_store.mlw"
"$MALLOW_BIN" check --deny-unsafe --certify-inproc --require-tv-all --assumptions "$ROOT_DIR/server_core.mlw"
"$MALLOW_BIN" check --deny-unsafe --certify-inproc --require-tv-all --assumptions "$ROOT_DIR/httpd_ring_ops.mlw"
"$MALLOW_BIN" check --deny-unsafe --certify-inproc --require-tv-all --assumptions "$ROOT_DIR/../../pkg/iouring/src/ring_ops.mlw"
"$MALLOW_BIN" check --deny-unsafe --target wasm32 --certify-inproc --assumptions "$ROOT_DIR/raytracer.mlw"
"$MALLOW_BIN" check --assumptions "$ROOT_DIR/edge/linux_net_syscalls.mlw"
"$MALLOW_BIN" check --assumptions "$ROOT_DIR/../../pkg/iouring/edge/linux_iouring_syscalls.mlw"

echo "=== [3/7] Building zero-C mallow-httpd + Wasm32 raytracer (build.sh) ==="
"$ROOT_DIR/build.sh"

echo "=== [4/7] Running Blood check, lint (0 findings), and uncached blood test ==="
(
  cd "$ROOT_DIR"
  "$BLOOD_BIN" check
  "$BLOOD_BIN" lint --format compact | tee "$TMP_DIR/lint.out"
  grep -qx 'ok: 0 lint findings' "$TMP_DIR/lint.out"
  BLOOD_NO_VERDICT_CACHE=1 "$BLOOD_BIN" test
)

echo "=== [5/7] Running unit + 5,000 adversarial fuzz + live io_uring proactor self-tests (--test) ==="
"$ROOT_DIR/mallow-httpd" --test

echo "=== [6/7] Live loopback TCP smoke test (--serve on ephemeral port) ==="
PORT="$(python3 -c 'import socket; s=socket.socket(); s.bind(("127.0.0.1",0)); print(s.getsockname()[1]); s.close()')"
"$ROOT_DIR/mallow-httpd" --serve "$PORT" "$ROOT_DIR/www" >"$TMP_DIR/srv.log" 2>&1 &
SRV_PID=$!

python3 - "$PORT" "$ROOT_DIR/www" <<'PY'
import json, os, socket, sys, time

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

# 8. /api/stats live proactor telemetry
r_stats = req(b"GET /api/stats HTTP/1.1\r\nHost: localhost\r\n\r\n")
assert b"HTTP/1.1 200 OK\r\n" in r_stats and b"application/json" in r_stats, r_stats
stats = json.loads(r_stats.split(b"\r\n\r\n", 1)[1])
assert stats["num_bufs"] == stats["num_conns"] == 64, stats
assert stats["buf_owned"] == stats["num_bufs"], stats

# 9. Security & 404 checks
r_trav = req(b"GET /../etc/passwd HTTP/1.1\r\nHost: localhost\r\n\r\n")
assert b"HTTP/1.1 400 Bad Request\r\n" in r_trav, r_trav

r_404 = req(b"GET /missing HTTP/1.1\r\nHost: localhost\r\n\r\n")
assert b"HTTP/1.1 404 Not Found\r\n" in r_404, r_404

print(f"PASS: live TCP smoke test on 127.0.0.1:{port} "
      f"(/, /raytracer.html, /raytracer.wasm [{len(expected_wasm)}B], "
      f"/raytracer_webgpu.html, /raytracer_webgpu.wgsl, "
      f"/kv & /api/kv PUT/GET/DELETE, /api/stats, 400 traversal, 404)")
PY

echo "=== [7/7] Multi-client concurrent TCP stress (64 parallel clients + 32 mid-flight RSTs + keep-alive) ==="
python3 - "$PORT" "$ROOT_DIR/www" <<'PY'
import concurrent.futures, json, os, socket, struct, sys, threading, time

port = int(sys.argv[1])
www_dir = sys.argv[2]
expected_index = open(os.path.join(www_dir, "index.html"), "rb").read()
expected_wasm = open(os.path.join(www_dir, "raytracer.wasm"), "rb").read()

def recv_one_http(sock: socket.socket) -> tuple[bytes, bytes]:
    buf = bytearray()
    while b"\r\n\r\n" not in buf:
        chunk = sock.recv(65536)
        if not chunk:
            raise RuntimeError(f"unexpected EOF before headers: {bytes(buf[:128])!r}")
        buf.extend(chunk)
    sep = buf.index(b"\r\n\r\n")
    hdr = bytes(buf[:sep])
    body = bytearray(buf[sep + 4:])
    cl = 0
    for line in hdr.split(b"\r\n")[1:]:
        if line.lower().startswith(b"content-length:"):
            cl = int(line.split(b":", 1)[1].strip())
    while len(body) < cl:
        chunk = sock.recv(min(65536, cl - len(body)))
        if not chunk:
            raise RuntimeError(f"unexpected EOF in body ({len(body)}/{cl})")
        body.extend(chunk)
    return hdr, bytes(body[:cl])

# Barrier forces all 64 worker clients + 32 reset clients to hit the server simultaneously!
N_WORKERS = 64
N_RESETS = 32
barrier = threading.Barrier(N_WORKERS + N_RESETS)

def stress_worker(wid: int) -> int:
    barrier.wait()
    completed = 0
    with socket.create_connection(("127.0.0.1", port), timeout=5) as s:
        s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        # 1. GET / over keep-alive
        s.sendall(b"GET / HTTP/1.1\r\nHost: localhost\r\nConnection: keep-alive\r\n\r\n")
        h, b = recv_one_http(s)
        assert h.startswith(b"HTTP/1.1 200 OK") and b"Connection: keep-alive" in h and b == expected_index
        completed += 1

        # 2. PUT /api/kv/w<wid> over same keep-alive socket
        val = f"worker-{wid}-payload".encode()
        s.sendall(
            f"PUT /api/kv/w{wid} HTTP/1.1\r\nHost: localhost\r\nConnection: keep-alive\r\n"
            f"Content-Length: {len(val)}\r\n\r\n".encode() + val
        )
        h, _ = recv_one_http(s)
        assert h.startswith(b"HTTP/1.1 201 Created") and b"Connection: keep-alive" in h
        completed += 1

        # 3. GET /api/kv/w<wid>
        s.sendall(f"GET /api/kv/w{wid} HTTP/1.1\r\nHost: localhost\r\nConnection: keep-alive\r\n\r\n".encode())
        h, b = recv_one_http(s)
        assert h.startswith(b"HTTP/1.1 200 OK") and b == val
        completed += 1

        # 4. GET /api/stats (live mid-storm telemetry!)
        s.sendall(b"GET /api/stats HTTP/1.1\r\nHost: localhost\r\nConnection: keep-alive\r\n\r\n")
        h, b = recv_one_http(s)
        assert h.startswith(b"HTTP/1.1 200 OK")
        st = json.loads(b)
        total_bufs = st["buf_owned"] + st["buf_sq_queued"] + st["buf_in_flight"] + st["buf_completed"] + st["buf_reclaimed"]
        assert total_bufs == st["num_bufs"] == 64, st
        completed += 1

        # 5. GET /raytracer.wasm (39 KiB binary) on every 4th worker
        if wid % 4 == 0:
            s.sendall(b"GET /raytracer.wasm HTTP/1.1\r\nHost: localhost\r\nConnection: keep-alive\r\n\r\n")
            h, b = recv_one_http(s)
            assert h.startswith(b"HTTP/1.1 200 OK") and b == expected_wasm
            completed += 1

        # 6. DELETE /api/kv/w<wid> and close cleanly
        s.sendall(f"DELETE /api/kv/w{wid} HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n".encode())
        h, b = recv_one_http(s)
        assert h.startswith(b"HTTP/1.1 200 OK") and b'{"status":"deleted"}' in b
        completed += 1
    return completed

def midflight_reset_worker(rid: int) -> None:
    barrier.wait()
    s = socket.create_connection(("127.0.0.1", port), timeout=5)
    # Force immediate TCP RST on close (no graceful FIN).
    s.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
    mode = rid % 3
    if mode == 0:
        # RST while server has RECV in flight waiting for end of headers
        s.sendall(b"GET /api/kv/partial")
        time.sleep(0.005)
    elif mode == 1:
        # RST while server has RECV in flight waiting for PUT body
        s.sendall(b"PUT /api/kv/rstbody HTTP/1.1\r\nContent-Length: 4096\r\n\r\nhalf")
        time.sleep(0.005)
    else:
        # RST right after requesting 39 KiB wasm while server SEND is in flight!
        s.sendall(b"GET /raytracer.wasm HTTP/1.1\r\nHost: localhost\r\n\r\n")
    s.close()

t0 = time.monotonic()
with concurrent.futures.ThreadPoolExecutor(max_workers=N_WORKERS + N_RESETS) as ex:
    f_work = [ex.submit(stress_worker, i) for i in range(N_WORKERS)]
    f_rst = [ex.submit(midflight_reset_worker, i) for i in range(N_RESETS)]
    total_ok = sum(f.result() for f in f_work)
    for f in f_rst:
        f.result()

# Slow-reader partial-write test on /raytracer.wasm
with socket.create_connection(("127.0.0.1", port), timeout=5) as s:
    s.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
    s.sendall(b"GET /raytracer.wasm HTTP/1.1\r\nHost: localhost\r\n\r\n")
    s.shutdown(socket.SHUT_WR)
    got = bytearray()
    while True:
        chunk = s.recv(1024)
        if not chunk:
            break
        got.extend(chunk)
    assert bytes(got).endswith(expected_wasm), f"slow-reader wasm mismatch ({len(got)}B)"

# Wait briefly for final CLOSE CQEs from peer sockets to settle, then verify exact conservation!
final_stats = None
for _ in range(40):
    with socket.create_connection(("127.0.0.1", port), timeout=2) as s:
        s.sendall(b"GET /api/stats HTTP/1.1\r\nHost: localhost\r\n\r\n")
        s.shutdown(socket.SHUT_WR)
        hdr, body = recv_one_http(s)
        assert hdr.startswith(b"HTTP/1.1 200 OK")
        final_stats = json.loads(body)
        if final_stats["active_conns"] == 1 and final_stats["buf_owned"] == final_stats["num_bufs"]:
            break
    time.sleep(0.02)

elapsed_ms = (time.monotonic() - t0) * 1000.0
assert final_stats is not None
assert final_stats["active_conns"] == 1, f"leaked connection slots: {final_stats}"
assert final_stats["accepted_total"] - final_stats["closed_total"] == 1, f"unclosed sockets: {final_stats}"
assert final_stats["buf_owned"] == final_stats["num_bufs"] == 64, f"buffer conservation violated: {final_stats}"
assert final_stats["buf_sq_queued"] == 0, final_stats
assert final_stats["buf_in_flight"] == 0, final_stats
assert final_stats["buf_completed"] == 0, final_stats
assert final_stats["buf_reclaimed"] == 0, final_stats
assert final_stats["resets_total"] >= 1, f"expected mid-flight resets >= 1: {final_stats}"
assert final_stats["keepalive_reuses"] >= N_WORKERS * 4, f"expected keep-alive reuses: {final_stats}"

print(
    f"PASS: concurrent stress ({N_WORKERS} simultaneous clients, {total_ok} ok reqs, "
    f"{N_RESETS} mid-flight RSTs, slow-reader partial writes) in {elapsed_ms:.1f} ms | "
    f"post-drain conservation: active_conns={final_stats['active_conns']} (solo probe), "
    f"buf_owned={final_stats['buf_owned']}/{final_stats['num_bufs']}, "
    f"resets={final_stats['resets_total']}, keepalive_reuses={final_stats['keepalive_reuses']}, "
    f"accepted={final_stats['accepted_total']}, closed={final_stats['closed_total']}"
)
PY

# Verify --port / --www CLI flag compatibility too
kill "$SRV_PID" 2>/dev/null || true
wait "$SRV_PID" 2>/dev/null || true
SRV_PID=""

PORT2="$(python3 -c 'import socket; s=socket.socket(); s.bind(("127.0.0.1",0)); print(s.getsockname()[1]); s.close()')"
"$ROOT_DIR/mallow-httpd" --port "$PORT2" --www "$ROOT_DIR/www" >"$TMP_DIR/srv2.log" 2>&1 &
SRV_PID=$!
python3 - "$PORT2" <<'PY'
import json, socket, sys, time
port = int(sys.argv[1])
for _ in range(50):
    try:
        with socket.create_connection(("127.0.0.1", port), timeout=1) as s:
            s.sendall(b"GET /api/stats HTTP/1.1\r\nHost: localhost\r\n\r\n")
            s.shutdown(socket.SHUT_WR)
            raw = bytearray()
            while True:
                chunk = s.recv(4096)
                if not chunk:
                    break
                raw.extend(chunk)
            assert b"HTTP/1.1 200 OK\r\n" in raw
            st = json.loads(bytes(raw).split(b"\r\n\r\n", 1)[1])
            assert st["buf_owned"] == st["num_bufs"] == 64
            print(f"PASS: --port {port} --www flag compatibility verified (buf_owned=64/64)")
            sys.exit(0)
    except OSError:
        time.sleep(0.05)
raise SystemExit("failed to connect to --port/--www server")
PY

echo "=== ALL CHECKS PASSED ==="
