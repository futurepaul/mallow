# mallow-httpd

Lean-4-certified, zero-`unsafe`, zero-assumption, zero-`malloc` x86-64 (`+avx2, +bmi2`) HTTP/1.1 & pool KV server serving Wasm32 and WebGPU 3D raytracers.

Compiled directly to Lean-verified ELF64 object files by the single-binary Mallow compiler (`target/mallow`) with **zero GAS** and **zero external certifier** (`PATH="" MALLOW_CERT_BIN=/bin/false`).

## Architecture & Files

- `kv_store.mlw` — Pure-data pool KV & static-asset store (`pool<KvEntry>` + `index<u32 in KvEntry>` + flat `mut slice<u8>` byte arena, zero pointers in memory):
  - `layout KvEntry align(32)` (32 B: `hash`, `key_off`, `key_len`, `val_off`, `val_len`, `ctype`, `occupied`)
  - `layout KvHit` (16 B: `val_off`, `val_len`, `ctype`)
  - Exports: `kv_init`, `kv_hash_fnv1a`, `kv_put` (bounded linear probing, in-place shrink updates, tombstone slot reuse), `kv_get`, `kv_delete` (tombstone-safe deletion preserving probe chains)
- `server_core.mlw` — Zero-allocation HTTP/1.1 request parser & response builder wired to `KvEntry`/`KvHit`:
  - `layout HttpReq align(64)` (64 B single cache line, pure `(off, len)` spans)
  - Routes:
    - `GET /` (`text/html`)
    - `GET /raytracer.html` (`text/html`)
    - `GET /raytracer.wasm` (`application/wasm`)
    - `GET /raytracer_webgpu.html` (`text/html`)
    - `GET /raytracer_webgpu.wgsl` (`text/plain`)
    - `PUT /kv/<key>` & `PUT /api/kv/<key>` (strict `Content-Length`, `201 Created`)
    - `GET /kv/<key>` & `GET /api/kv/<key>` (`200 OK` / `404 Not Found`)
    - `DELETE /kv/<key>` & `DELETE /api/kv/<key>` (`200 OK` / `404 Not Found`)
  - Security hardening: rejects path traversal (`..`, `\`, `%`, nested `/` in keys), unsupported verbs, bare `\r`/`\n`/NUL CRLF smuggling, obs-fold, duplicate `Content-Length`, `Transfer-Encoding`, nonzero `Content-Length` on `GET`/`DELETE`, and oversized payloads (`413 Payload Too Large`)
  - Exports: `http_parse_request`, `http_build_response`, `http_build_kv_hit_response`, `http_build_kv_entry_response`, `http_build_error`
- `raytracer.mlw` — Fixed-point Q16 3D BVH raytracer compiled with Mallow to Wasm32 (`www/raytracer.wasm`, 0 imports)
- `www/` — Served static assets (`index.html`, `raytracer.html`, `raytracer.wasm`, `raytracer_webgpu.html`, `raytracer_webgpu.wgsl`)
- `io_ring.tla` + `io_ring.cfg` — Formal TLA+ specification of the single-owner `io_uring` proactor lifecycle (`Owned -> SqQueued -> InFlight -> Completed -> Reclaimed -> Owned`)
- `server_runner.c` — Minimal static-memory C TCP & end-to-end test/fuzz harness (`--test` default, `--serve <port> <www_dir>`)
- `build.sh` — Reproducible direct-ELF64 + Wasm32 + stripped binary build script
- `test_server.sh` — End-to-end `fmt --check`, in-process Lean 4 certification, build, unit + 5,000-case adversarial fuzz suite with guard canaries, and ephemeral-port live TCP smoke test

## Verification & Footprint Summary

| Module | Target | Procs | Unsafe | Assumptions | Bounds Elided | Max Stack | Verification | Output Size | `.text` + `.rodata` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: |
| `kv_store.mlw` | `x86_64` | 8 | 0 | 0 | 43/43 (100%) | 16 B | **LEAN CERTIFIED** | 4,152 B (`kv_store.o`) | 3,136 B |
| `server_core.mlw` | `x86_64` | 25 | 0 | 0 | 102/102 (100%) | 16 B | **LEAN CERTIFIED** | 15,756 B (`server_core.o`) | 11,686 B |
| **Server Core Total** | `x86_64` | **33** | **0** | **0** | **145/145 (100%)** | **16 B** | **LEAN CERTIFIED** | **19,908 B** | **14,822 B (14.47 KiB)** |
| `raytracer.mlw` | `wasm32` | 24 | 0 | 0 | 171/171 (100%) | 128 B | Lean-certified (Wasm32, `tv: 22/24 procs`) | 39,399 B (`raytracer.wasm`) | — |

- Lean certified memory safety for all 24 Wasm procedures. CFG-TV skipped two with local storage or views. Both x86-64 modules had full coverage (33/33).
- Stripped `mallow-httpd` ELF binary (`server_runner.c` + `kv_store.o` + `server_core.o`): **35,256 bytes (34.43 KiB)**, zero runtime `malloc`.

## Build & Run

Build the Lean-verified ELF64 objects, the Wasm32 raytracer, and the stripped `mallow-httpd` binary:

```bash
./build.sh
```

Run the full verification, unit/fuzz, and live loopback TCP smoke test suite (uses an ephemeral localhost port and cleans up on exit):

```bash
./test_server.sh
```

Run the HTTP/1.1 + KV server on a chosen port (e.g. `18081`):

```bash
./mallow-httpd --serve 18081 ./www
```

Then open `http://127.0.0.1:18081/` in a browser or test the KV API with `curl`:

```bash
curl -i -X PUT --data 'hello mallow' http://127.0.0.1:18081/kv/greeting
curl -i http://127.0.0.1:18081/kv/greeting
curl -i -X DELETE http://127.0.0.1:18081/kv/greeting
```
