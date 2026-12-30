#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <signal.h>
#include <stdalign.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

typedef struct __attribute__((aligned(32))) {
  uint64_t hash;
  uint32_t key_off;
  uint32_t key_len;
  uint32_t val_off;
  uint32_t val_len;
  uint8_t ctype;
  uint8_t occupied;
  uint8_t _pad[6];
} KvEntry;

typedef struct {
  uint32_t val_off;
  uint32_t val_len;
  uint8_t ctype;
  uint8_t _pad[7];
} KvHit;

typedef struct __attribute__((aligned(64))) {
  uint32_t method;
  uint32_t route;
  uint32_t status;
  uint32_t header_end;
  uint32_t path_off;
  uint32_t path_len;
  uint32_t key_off;
  uint32_t key_len;
  uint32_t body_off;
  uint32_t body_len;
  uint64_t content_length;
  uint32_t has_content_length;
  uint32_t ctype;
  uint32_t _pad0;
  uint32_t _pad1;
} HttpReq;

_Static_assert(sizeof(KvEntry) == 32, "KvEntry ABI mismatch");
_Static_assert(sizeof(KvHit) == 16, "KvHit ABI mismatch");
_Static_assert(sizeof(HttpReq) == 64, "HttpReq ABI mismatch");

typedef struct { const uint8_t *ptr; uint64_t len; } MwSlice;
typedef struct { uint8_t *ptr; uint64_t len; } MwMutSlice;
typedef struct { const KvEntry *ptr; uint64_t len; } MwKvPool;
typedef struct { KvEntry *ptr; uint64_t len; } MwMutKvPool;

extern void kv_init(KvEntry *entries_ptr, uint64_t entries_len);
extern uint64_t kv_hash_fnv1a(const uint8_t *key_ptr, uint64_t key_len);
extern int64_t kv_put(KvEntry *entries_ptr, uint64_t entries_len,
                      uint8_t *arena_ptr, uint64_t arena_len,
                      uint64_t arena_used,
                      const uint8_t *key_ptr, uint64_t key_len,
                      const uint8_t *val_ptr, uint64_t val_len,
                      uint8_t ctype);
extern int64_t kv_get(const KvEntry *entries_ptr, uint64_t entries_len,
                      const uint8_t *arena_ptr, uint64_t arena_len,
                      const uint8_t *key_ptr, uint64_t key_len,
                      KvHit *out_meta);
extern int64_t kv_delete(KvEntry *entries_ptr, uint64_t entries_len,
                         const uint8_t *arena_ptr, uint64_t arena_len,
                         const uint8_t *key_ptr, uint64_t key_len);

extern int64_t http_parse_request(const uint8_t *rx_ptr, uint64_t rx_len, HttpReq *out_req);
extern int64_t http_build_response(uint32_t status, uint8_t ctype,
                                   const uint8_t *body_ptr, uint64_t body_len,
                                   uint8_t *dst_ptr, uint64_t dst_len);
extern int64_t http_build_kv_hit_response(const uint8_t *arena_ptr, uint64_t arena_len,
                                          const KvHit *hit,
                                          uint8_t *dst_ptr, uint64_t dst_len);
extern int64_t http_build_kv_entry_response(const KvEntry *entries_ptr, uint64_t entries_len,
                                            uint32_t slot_idx,
                                            const uint8_t *arena_ptr, uint64_t arena_len,
                                            uint8_t *dst_ptr, uint64_t dst_len);
extern int64_t http_build_error(uint32_t status, uint8_t *dst_ptr, uint64_t dst_len);

static inline void call_kv_init(MwMutKvPool e) { kv_init(e.ptr, e.len); }
static inline uint64_t call_kv_hash_fnv1a(MwSlice k) { return kv_hash_fnv1a(k.ptr, k.len); }
static inline int64_t call_kv_put(MwMutKvPool e, MwMutSlice a, uint64_t u, MwSlice k, MwSlice v, uint8_t ct) {
  return kv_put(e.ptr, e.len, a.ptr, a.len, u, k.ptr, k.len, v.ptr, v.len, ct);
}
static inline int64_t call_kv_get(MwKvPool e, MwSlice a, MwSlice k, KvHit *out) {
  return kv_get(e.ptr, e.len, a.ptr, a.len, k.ptr, k.len, out);
}
static inline int64_t call_kv_delete(MwMutKvPool e, MwSlice a, MwSlice k) {
  return kv_delete(e.ptr, e.len, a.ptr, a.len, k.ptr, k.len);
}
static inline int64_t call_http_parse_request(MwSlice rx, HttpReq *out) {
  return http_parse_request(rx.ptr, rx.len, out);
}
static inline int64_t call_http_build_response(uint32_t st, uint8_t ct, MwSlice body, MwMutSlice d) {
  return http_build_response(st, ct, body.ptr, body.len, d.ptr, d.len);
}
static inline int64_t call_http_build_kv_hit_response(MwSlice a, const KvHit *h, MwMutSlice d) {
  return http_build_kv_hit_response(a.ptr, a.len, h, d.ptr, d.len);
}
static inline int64_t call_http_build_kv_entry_response(MwKvPool e, uint32_t s, MwSlice a, MwMutSlice d) {
  return http_build_kv_entry_response(e.ptr, e.len, s, a.ptr, a.len, d.ptr, d.len);
}
static inline int64_t call_http_build_error(uint32_t st, MwMutSlice d) {
  return http_build_error(st, d.ptr, d.len);
}

enum {
  POOL_CAP = 256,
  ARENA_CAP = 262144,
  RX_CAP = 65536,
  TX_CAP = 131072,
  GUARD_SZ = 64,
  ROUTE_RAY_HTML = 1,
  ROUTE_RAY_WASM = 2,
  ROUTE_KV_GET = 3,
  ROUTE_KV_PUT = 4,
  ROUTE_RAY_WGPU_HTML = 5,
  ROUTE_RAY_WGPU_WGSL = 6,
  ROUTE_INDEX = 8,
  ROUTE_KV_DELETE = 9,
  CTYPE_HTML = 0,
  CTYPE_WASM = 1,
  CTYPE_TEXT = 2,
  CTYPE_JSON = 3
};

static struct {
  uint8_t guard0[GUARD_SZ];
  KvEntry entries[POOL_CAP];
  uint8_t guard1[GUARD_SZ];
  uint8_t arena[ARENA_CAP];
  uint8_t guard2[GUARD_SZ];
  uint8_t rx_buf[RX_CAP];
  uint8_t guard3[GUARD_SZ];
  uint8_t tx_buf[TX_CAP];
  uint8_t guard4[GUARD_SZ];
} g_mem;

static uint64_t g_arena_used = 0;

static void init_guards(void) {
  memset(g_mem.guard0, 0xA5, GUARD_SZ);
  memset(g_mem.guard1, 0x5A, GUARD_SZ);
  memset(g_mem.guard2, 0xA5, GUARD_SZ);
  memset(g_mem.guard3, 0x5A, GUARD_SZ);
  memset(g_mem.guard4, 0xA5, GUARD_SZ);
}

static int check_guards(void) {
  for (size_t i = 0; i < GUARD_SZ; i++) {
    if (g_mem.guard0[i] != 0xA5 || g_mem.guard1[i] != 0x5A ||
        g_mem.guard2[i] != 0xA5 || g_mem.guard3[i] != 0x5A ||
        g_mem.guard4[i] != 0xA5) {
      return 0;
    }
  }
  return 1;
}

static int64_t handle_http_request(const uint8_t *rx, uint64_t rx_len,
                                   uint8_t *tx, uint64_t tx_cap, int final_eof) {
  HttpReq req;
  MwSlice rx_s = { rx, rx_len };
  MwMutSlice tx_s = { tx, tx_cap };
  int64_t prc = call_http_parse_request(rx_s, &req);
  if (prc == 1 && !final_eof) return 0; /* wait for more bytes */
  if (prc != 0) {
    uint32_t st = (prc == 1) ? 400u : (uint32_t)prc;
    return call_http_build_error(st, tx_s);
  }
  MwKvPool pool_ro = { g_mem.entries, POOL_CAP };
  MwMutKvPool pool_rw = { g_mem.entries, POOL_CAP };
  MwSlice arena_ro = { g_mem.arena, ARENA_CAP };
  MwMutSlice arena_rw = { g_mem.arena, ARENA_CAP };
  MwSlice key_s = { rx + req.key_off, req.key_len };

  if (req.route == ROUTE_INDEX || req.route == ROUTE_RAY_HTML ||
      req.route == ROUTE_RAY_WASM || req.route == ROUTE_RAY_WGPU_HTML ||
      req.route == ROUTE_RAY_WGPU_WGSL || req.route == ROUTE_KV_GET) {
    KvHit hit;
    int64_t slot = call_kv_get(pool_ro, arena_ro, key_s, &hit);
    if (slot < 0) return call_http_build_error(404, tx_s);
    return call_http_build_kv_hit_response(arena_ro, &hit, tx_s);
  }
  if (req.route == ROUTE_KV_PUT) {
    MwSlice val_s = { rx + req.body_off, req.body_len };
    int64_t next_used = call_kv_put(pool_rw, arena_rw, g_arena_used, key_s, val_s, (uint8_t)req.ctype);
    if (next_used < 0) return call_http_build_error(413, tx_s);
    g_arena_used = (uint64_t)next_used;
    return call_http_build_error(201, tx_s);
  }
  if (req.route == ROUTE_KV_DELETE) {
    int64_t slot = call_kv_delete(pool_rw, arena_ro, key_s);
    if (slot < 0) return call_http_build_error(404, tx_s);
    static const char deleted_body[] = "{\"status\":\"deleted\"}\n";
    return call_http_build_response(200, CTYPE_JSON,
                                    (MwSlice){ (const uint8_t *)deleted_body, sizeof(deleted_body) - 1 },
                                    tx_s);
  }
  return call_http_build_error(404, tx_s);
}

static int seed_kv(const char *key, const uint8_t *val, size_t val_len, uint8_t ctype) {
  MwMutKvPool pool_rw = { g_mem.entries, POOL_CAP };
  MwMutSlice arena_rw = { g_mem.arena, ARENA_CAP };
  MwSlice ks = { (const uint8_t *)key, strlen(key) };
  MwSlice vs = { val, val_len };
  int64_t nu = call_kv_put(pool_rw, arena_rw, g_arena_used, ks, vs, ctype);
  if (nu < 0) return 0;
  g_arena_used = (uint64_t)nu;
  return 1;
}

static int expect_contains(const uint8_t *buf, int64_t len, const char *needle) {
  size_t nlen = strlen(needle);
  if (len < 0 || (size_t)len < nlen) return 0;
  for (size_t i = 0; i + nlen <= (size_t)len; i++) {
    if (memcmp(buf + i, needle, nlen) == 0) return 1;
  }
  return 0;
}

static uint64_t rng_next(uint64_t *st) {
  uint64_t x = *st;
  x ^= x >> 12;
  x ^= x << 25;
  x ^= x >> 27;
  *st = x;
  return x * 2685821657736338717ULL;
}

static int run_tests(void) {
  init_guards();
  MwMutKvPool pool_rw = { g_mem.entries, POOL_CAP };
  MwKvPool pool_ro = { g_mem.entries, POOL_CAP };
  MwSlice arena_ro = { g_mem.arena, ARENA_CAP };
  call_kv_init(pool_rw);
  g_arena_used = 0;

  /* 1. FNV-1a exact reference vectors */
  if (call_kv_hash_fnv1a((MwSlice){ (const uint8_t *)"", 0 }) != 0xcbf29ce484222325ULL ||
      call_kv_hash_fnv1a((MwSlice){ (const uint8_t *)"a", 1 }) != 0xaf63dc4c8601ec8cULL ||
      call_kv_hash_fnv1a((MwSlice){ (const uint8_t *)"foobar", 6 }) != 0x85944171f73967e8ULL) {
    fprintf(stderr, "FAIL: FNV-1a hash mismatch\n");
    return 1;
  }

  /* 2. Small-pool collision, linear probing, update, delete tombstone & reuse */
  KvEntry tiny_pool[4];
  uint8_t tiny_arena[128];
  call_kv_init((MwMutKvPool){ tiny_pool, 4 });
  int64_t tu = 0;
  for (int i = 0; i < 4; i++) {
    char kb[4] = { 'k', (char)('0' + i), 0, 0 };
    char vb[4] = { 'v', (char)('0' + i), 0, 0 };
    tu = call_kv_put((MwMutKvPool){ tiny_pool, 4 }, (MwMutSlice){ tiny_arena, sizeof(tiny_arena) }, (uint64_t)tu,
                     (MwSlice){ (const uint8_t *)kb, 2 }, (MwSlice){ (const uint8_t *)vb, 2 }, CTYPE_TEXT);
    if (tu < 0) { fprintf(stderr, "FAIL: tiny pool insert %d\n", i); return 1; }
  }
  if (call_kv_put((MwMutKvPool){ tiny_pool, 4 }, (MwMutSlice){ tiny_arena, sizeof(tiny_arena) }, (uint64_t)tu,
                  (MwSlice){ (const uint8_t *)"k4", 2 }, (MwSlice){ (const uint8_t *)"v4", 2 }, CTYPE_TEXT) != -1) {
    fprintf(stderr, "FAIL: full pool should return -1\n");
    return 1;
  }
  /* Update existing key in full pool in-place */
  int64_t tu2 = call_kv_put((MwMutKvPool){ tiny_pool, 4 }, (MwMutSlice){ tiny_arena, sizeof(tiny_arena) }, (uint64_t)tu,
                            (MwSlice){ (const uint8_t *)"k2", 2 }, (MwSlice){ (const uint8_t *)"Z!", 2 }, CTYPE_JSON);
  if (tu2 != tu) { fprintf(stderr, "FAIL: in-place update changed arena_used\n"); return 1; }
  KvHit thit;
  if (call_kv_get((MwKvPool){ tiny_pool, 4 }, (MwSlice){ tiny_arena, sizeof(tiny_arena) },
                  (MwSlice){ (const uint8_t *)"k2", 2 }, &thit) < 0 ||
      thit.val_len != 2 || memcmp(tiny_arena + thit.val_off, "Z!", 2) != 0 || thit.ctype != CTYPE_JSON) {
    fprintf(stderr, "FAIL: tiny pool updated get mismatch\n");
    return 1;
  }
  /* Delete k1, verify probe chain for k0/k2/k3 still intact, then reuse tombstone with k4 */
  if (call_kv_delete((MwMutKvPool){ tiny_pool, 4 }, (MwSlice){ tiny_arena, sizeof(tiny_arena) },
                     (MwSlice){ (const uint8_t *)"k1", 2 }) < 0) {
    fprintf(stderr, "FAIL: tiny pool delete k1\n");
    return 1;
  }
  if (call_kv_get((MwKvPool){ tiny_pool, 4 }, (MwSlice){ tiny_arena, sizeof(tiny_arena) },
                  (MwSlice){ (const uint8_t *)"k1", 2 }, &thit) >= 0) {
    fprintf(stderr, "FAIL: deleted k1 still found\n");
    return 1;
  }
  if (call_kv_get((MwKvPool){ tiny_pool, 4 }, (MwSlice){ tiny_arena, sizeof(tiny_arena) },
                  (MwSlice){ (const uint8_t *)"k3", 2 }, &thit) < 0 ||
      memcmp(tiny_arena + thit.val_off, "v3", 2) != 0) {
    fprintf(stderr, "FAIL: probe chain broken after delete\n");
    return 1;
  }
  int64_t tu3 = call_kv_put((MwMutKvPool){ tiny_pool, 4 }, (MwMutSlice){ tiny_arena, sizeof(tiny_arena) }, (uint64_t)tu2,
                            (MwSlice){ (const uint8_t *)"k4", 2 }, (MwSlice){ (const uint8_t *)"v4", 2 }, CTYPE_TEXT);
  if (tu3 < 0 ||
      call_kv_get((MwKvPool){ tiny_pool, 4 }, (MwSlice){ tiny_arena, sizeof(tiny_arena) },
                  (MwSlice){ (const uint8_t *)"k4", 2 }, &thit) < 0 ||
      memcmp(tiny_arena + thit.val_off, "v4", 2) != 0) {
    fprintf(stderr, "FAIL: tombstone reuse insert k4\n");
    return 1;
  }

  /* 3. Seed /, /raytracer.html, /raytracer.wasm, /raytracer_webgpu.html & /raytracer_webgpu.wgsl */
  const char *idx_html = "<!doctype html><html><body><h1>mallow-httpd</h1></body></html>\n";
  const char *html = "<!doctype html><html><body><h1>Mallow Raytracer</h1><canvas id=c></canvas></body></html>\n";
  const char *wgpu_html = "<!doctype html><html><body><h1>Mallow WebGPU Raytracer</h1><canvas id=gpu></canvas></body></html>\n";
  const char *wgpu_wgsl = "@compute @workgroup_size(8, 8) fn main(@builtin(global_invocation_id) gid: vec3<u32>) {}\n";
  uint8_t wasm_bin[256];
  const uint8_t wasm_hdr[8] = { 0x00, 'a', 's', 'm', 0x01, 0x00, 0x00, 0x00 };
  memcpy(wasm_bin, wasm_hdr, 8);
  for (size_t i = 8; i < sizeof(wasm_bin); i++) wasm_bin[i] = (uint8_t)((i * 37u + 13u) & 0xffu);
  if (!seed_kv("/", (const uint8_t *)idx_html, strlen(idx_html), CTYPE_HTML) ||
      !seed_kv("/raytracer.html", (const uint8_t *)html, strlen(html), CTYPE_HTML) ||
      !seed_kv("/raytracer.wasm", wasm_bin, sizeof(wasm_bin), CTYPE_WASM) ||
      !seed_kv("/raytracer_webgpu.html", (const uint8_t *)wgpu_html, strlen(wgpu_html), CTYPE_HTML) ||
      !seed_kv("/raytracer_webgpu.wgsl", (const uint8_t *)wgpu_wgsl, strlen(wgpu_wgsl), CTYPE_TEXT)) {
    fprintf(stderr, "FAIL: asset seeding failed\n");
    return 1;
  }

  /* 4. End-to-end HTTP tests */
  const char *req_root = "GET / HTTP/1.1\r\nHost: localhost\r\n\r\n";
  int64_t n = handle_http_request((const uint8_t *)req_root, strlen(req_root), g_mem.tx_buf, TX_CAP, 1);
  if (!expect_contains(g_mem.tx_buf, n, "HTTP/1.1 200 OK\r\n") ||
      !expect_contains(g_mem.tx_buf, n, "Content-Type: text/html; charset=utf-8\r\n") ||
      !expect_contains(g_mem.tx_buf, n, "mallow-httpd")) {
    fprintf(stderr, "FAIL: GET /\n");
    return 1;
  }

  const char *req_html = "GET /raytracer.html HTTP/1.1\r\nHost: localhost\r\n\r\n";
  n = handle_http_request((const uint8_t *)req_html, strlen(req_html), g_mem.tx_buf, TX_CAP, 1);
  if (!expect_contains(g_mem.tx_buf, n, "HTTP/1.1 200 OK\r\n") ||
      !expect_contains(g_mem.tx_buf, n, "Content-Type: text/html; charset=utf-8\r\n") ||
      !expect_contains(g_mem.tx_buf, n, "Mallow Raytracer")) {
    fprintf(stderr, "FAIL: GET /raytracer.html\n");
    return 1;
  }

  const char *req_wasm = "GET /raytracer.wasm HTTP/1.1\r\nHost: localhost\r\n\r\n";
  n = handle_http_request((const uint8_t *)req_wasm, strlen(req_wasm), g_mem.tx_buf, TX_CAP, 1);
  if (!expect_contains(g_mem.tx_buf, n, "HTTP/1.1 200 OK\r\n") ||
      !expect_contains(g_mem.tx_buf, n, "Content-Type: application/wasm\r\n") ||
      !expect_contains(g_mem.tx_buf, n, "Content-Length: 256\r\n\r\n") ||
      n < (int64_t)sizeof(wasm_bin) ||
      memcmp(g_mem.tx_buf + (size_t)n - sizeof(wasm_bin), wasm_bin, sizeof(wasm_bin)) != 0) {
    fprintf(stderr, "FAIL: GET /raytracer.wasm binary mismatch\n");
    return 1;
  }

  /* Direct pool KvEntry response parity check */
  KvHit wh;
  int64_t wslot = call_kv_get(pool_ro, arena_ro, (MwSlice){ (const uint8_t *)"/raytracer.wasm", 15 }, &wh);
  uint8_t alt_tx[1024];
  int64_t alt_n = call_http_build_kv_entry_response(pool_ro, (uint32_t)wslot, arena_ro, (MwMutSlice){ alt_tx, sizeof(alt_tx) });
  if (wslot < 0 || alt_n != n || memcmp(alt_tx, g_mem.tx_buf, (size_t)n) != 0) {
    fprintf(stderr, "FAIL: http_build_kv_entry_response parity\n");
    return 1;
  }

  const char *req_wgpu_html = "GET /raytracer_webgpu.html HTTP/1.1\r\nHost: localhost\r\n\r\n";
  n = handle_http_request((const uint8_t *)req_wgpu_html, strlen(req_wgpu_html), g_mem.tx_buf, TX_CAP, 1);
  if (!expect_contains(g_mem.tx_buf, n, "HTTP/1.1 200 OK\r\n") ||
      !expect_contains(g_mem.tx_buf, n, "Content-Type: text/html; charset=utf-8\r\n") ||
      !expect_contains(g_mem.tx_buf, n, "Mallow WebGPU Raytracer")) {
    fprintf(stderr, "FAIL: GET /raytracer_webgpu.html\n");
    return 1;
  }

  const char *req_wgpu_wgsl = "GET /raytracer_webgpu.wgsl HTTP/1.1\r\nHost: localhost\r\n\r\n";
  n = handle_http_request((const uint8_t *)req_wgpu_wgsl, strlen(req_wgpu_wgsl), g_mem.tx_buf, TX_CAP, 1);
  if (!expect_contains(g_mem.tx_buf, n, "HTTP/1.1 200 OK\r\n") ||
      !expect_contains(g_mem.tx_buf, n, "Content-Type: text/plain; charset=utf-8\r\n") ||
      !expect_contains(g_mem.tx_buf, n, "@compute @workgroup_size(8, 8)")) {
    fprintf(stderr, "FAIL: GET /raytracer_webgpu.wgsl\n");
    return 1;
  }

  /* PUT /kv/hello + GET /kv/hello + JSON update via /api/kv/hello + DELETE /kv/hello */
  const char *req_put = "PUT /kv/hello HTTP/1.1\r\nHost: localhost\r\nContent-Length: 11\r\n\r\nhello world";
  n = handle_http_request((const uint8_t *)req_put, strlen(req_put), g_mem.tx_buf, TX_CAP, 1);
  if (!expect_contains(g_mem.tx_buf, n, "HTTP/1.1 201 Created\r\n")) {
    fprintf(stderr, "FAIL: PUT /kv/hello\n");
    return 1;
  }
  const char *req_get = "GET /kv/hello HTTP/1.1\r\nHost: localhost\r\n\r\n";
  n = handle_http_request((const uint8_t *)req_get, strlen(req_get), g_mem.tx_buf, TX_CAP, 1);
  if (!expect_contains(g_mem.tx_buf, n, "HTTP/1.1 200 OK\r\n") ||
      !expect_contains(g_mem.tx_buf, n, "Content-Length: 11\r\n\r\nhello world")) {
    fprintf(stderr, "FAIL: GET /kv/hello\n");
    return 1;
  }
  const char *req_put2 = "PUT /api/kv/hello HTTP/1.1\r\nContent-Type: application/json\r\nContent-Length: 18\r\n\r\n{\"ok\":true,\"n\":42}";
  n = handle_http_request((const uint8_t *)req_put2, strlen(req_put2), g_mem.tx_buf, TX_CAP, 1);
  if (!expect_contains(g_mem.tx_buf, n, "HTTP/1.1 201 Created\r\n")) {
    fprintf(stderr, "FAIL: PUT update /api/kv/hello\n");
    return 1;
  }
  const char *req_get_api = "GET /api/kv/hello HTTP/1.1\r\nHost: localhost\r\n\r\n";
  n = handle_http_request((const uint8_t *)req_get_api, strlen(req_get_api), g_mem.tx_buf, TX_CAP, 1);
  if (!expect_contains(g_mem.tx_buf, n, "Content-Type: application/json\r\n") ||
      !expect_contains(g_mem.tx_buf, n, "{\"ok\":true,\"n\":42}")) {
    fprintf(stderr, "FAIL: GET updated /api/kv/hello\n");
    return 1;
  }
  const char *req_del = "DELETE /kv/hello HTTP/1.1\r\nHost: localhost\r\n\r\n";
  n = handle_http_request((const uint8_t *)req_del, strlen(req_del), g_mem.tx_buf, TX_CAP, 1);
  if (!expect_contains(g_mem.tx_buf, n, "HTTP/1.1 200 OK\r\n") ||
      !expect_contains(g_mem.tx_buf, n, "{\"status\":\"deleted\"}")) {
    fprintf(stderr, "FAIL: DELETE /kv/hello\n");
    return 1;
  }
  n = handle_http_request((const uint8_t *)req_get, strlen(req_get), g_mem.tx_buf, TX_CAP, 1);
  if (!expect_contains(g_mem.tx_buf, n, "HTTP/1.1 404 Not Found\r\n")) {
    fprintf(stderr, "FAIL: GET after DELETE /kv/hello should be 404\n");
    return 1;
  }
  n = handle_http_request((const uint8_t *)req_del, strlen(req_del), g_mem.tx_buf, TX_CAP, 1);
  if (!expect_contains(g_mem.tx_buf, n, "HTTP/1.1 404 Not Found\r\n")) {
    fprintf(stderr, "FAIL: second DELETE /kv/hello should be 404\n");
    return 1;
  }

  /* 404, 413, traversal, malformed verbs, CRLF/CL/TE smuggling */
  const char *bad_400[] = {
    "GET /../etc/passwd HTTP/1.1\r\nHost: localhost\r\n\r\n",
    "GET /kv/../../secret HTTP/1.1\r\nHost: localhost\r\n\r\n",
    "GET /api/kv/../../secret HTTP/1.1\r\nHost: localhost\r\n\r\n",
    "GET /api/kv/a\r\nX-Evil: 1 HTTP/1.1\r\n\r\n",
    "GET /api/kv/hello HTTP/1.1\r\nHost: ok\rX-Evil: 1\r\n\r\n",
    "GET /api/kv/hello HTTP/1.1\r\nHost: ok\nX-Evil: 1\r\n\r\n",
    "GET /api/kv/hello HTTP/1.1\r\n Obs-Fold: 1\r\n\r\n",
    "PUT /api/kv/hello HTTP/1.1\r\nContent-Length: 5\r\nContent-Length: 5\r\n\r\nhello",
    "PUT /api/kv/hello HTTP/1.1\r\nTransfer-Encoding: chunked\r\nContent-Length: 5\r\n\r\nhello",
    "POST /kv/hello HTTP/1.1\r\nHost: localhost\r\n\r\n",
    "DELETE /kv/hello HTTP/1.1\r\nContent-Length: 4\r\n\r\nbody",
    "GET /kv/ HTTP/1.1\r\nHost: localhost\r\n\r\n",
    "GET /api/kv/ HTTP/1.1\r\nHost: localhost\r\n\r\n",
  };
  for (size_t i = 0; i < sizeof(bad_400) / sizeof(bad_400[0]); i++) {
    n = handle_http_request((const uint8_t *)bad_400[i], strlen(bad_400[i]), g_mem.tx_buf, TX_CAP, 1);
    if (!expect_contains(g_mem.tx_buf, n, "HTTP/1.1 400 Bad Request\r\n")) {
      fprintf(stderr, "FAIL: adversarial case %zu not rejected with 400\n", i);
      return 1;
    }
  }
  const char *req_404 = "GET /kv/does_not_exist HTTP/1.1\r\nHost: localhost\r\n\r\n";
  n = handle_http_request((const uint8_t *)req_404, strlen(req_404), g_mem.tx_buf, TX_CAP, 1);
  if (!expect_contains(g_mem.tx_buf, n, "HTTP/1.1 404 Not Found\r\n")) {
    fprintf(stderr, "FAIL: expected 404\n");
    return 1;
  }
  const char *req_413 = "PUT /kv/huge HTTP/1.1\r\nContent-Length: 2000000\r\n\r\n";
  n = handle_http_request((const uint8_t *)req_413, strlen(req_413), g_mem.tx_buf, TX_CAP, 1);
  if (!expect_contains(g_mem.tx_buf, n, "HTTP/1.1 413 Payload Too Large\r\n")) {
    fprintf(stderr, "FAIL: expected 413\n");
    return 1;
  }

  /* 5. 5,000 adversarial random / truncated / mutated HTTP requests with guard canaries */
  const char *seeds[] = {
    req_root, req_html, req_wasm, req_wgpu_html, req_wgpu_wgsl,
    req_put, req_get, req_del, bad_400[0], bad_400[3], req_413
  };
  uint64_t rng = 0xC001F00DCAFE1234ULL;
  uint64_t fuzz_ok = 0, fuzz_err = 0, fuzz_trunc_tx = 0;
  for (uint32_t iter = 0; iter < 5000; iter++) {
    uint64_t mode = rng_next(&rng) % 4;
    size_t rlen = 0;
    if (mode == 0) {
      rlen = (size_t)(rng_next(&rng) % 300);
      for (size_t j = 0; j < rlen; j++) g_mem.rx_buf[j] = (uint8_t)(rng_next(&rng) & 0xffu);
    } else if (mode == 1) {
      const char *base = seeds[rng_next(&rng) % (sizeof(seeds) / sizeof(seeds[0]))];
      size_t blen = strlen(base);
      rlen = (size_t)(rng_next(&rng) % (blen + 1));
      memcpy(g_mem.rx_buf, base, rlen);
    } else {
      const char *base = seeds[rng_next(&rng) % (sizeof(seeds) / sizeof(seeds[0]))];
      rlen = strlen(base);
      memcpy(g_mem.rx_buf, base, rlen);
      uint32_t flips = 1u + (uint32_t)(rng_next(&rng) % 6u);
      for (uint32_t f = 0; f < flips && rlen > 0; f++) {
        size_t idx = (size_t)(rng_next(&rng) % rlen);
        const uint8_t spicy[] = { 0x00, '\r', '\n', '.', '/', '\\', '%', ':', ' ', 0x7f, 0xff };
        g_mem.rx_buf[idx] = (mode == 2) ? spicy[rng_next(&rng) % sizeof(spicy)]
                                        : (uint8_t)(rng_next(&rng) & 0xffu);
      }
    }
    uint64_t tx_lim = (iter % 17 == 0) ? (rng_next(&rng) % 96) : 4096;
    int64_t res = handle_http_request(g_mem.rx_buf, rlen, g_mem.tx_buf, tx_lim, 1);
    if (res < -1 || (res >= 0 && (uint64_t)res > tx_lim) || !check_guards()) {
      fprintf(stderr, "FAIL: fuzz iter %u violated bounds/canary (res=%lld, tx_lim=%llu)\n",
              iter, (long long)res, (unsigned long long)tx_lim);
      return 1;
    }
    if (res == -1) fuzz_trunc_tx++;
    else if (expect_contains(g_mem.tx_buf, res, "HTTP/1.1 20")) fuzz_ok++;
    else fuzz_err++;
  }

  printf("PASS: functional tests + 5000 adversarial fuzz mutations "
         "(2xx=%llu, 4xx=%llu, tight_tx_reject=%llu, 0 crashes, 0 canary overruns)\n",
         (unsigned long long)fuzz_ok, (unsigned long long)fuzz_err,
         (unsigned long long)fuzz_trunc_tx);
  return 0;
}

static void load_asset_or_default(const char *dir, const char *name, const char *key,
                                  uint8_t ctype, const uint8_t *fallback, size_t fb_len) {
  char path[512];
  snprintf(path, sizeof(path), "%s/%s", dir, name);
  FILE *fp = fopen(path, "rb");
  if (fp) {
    size_t nr = fread(g_mem.rx_buf, 1, RX_CAP, fp);
    fclose(fp);
    if (nr > 0 && seed_kv(key, g_mem.rx_buf, nr, ctype)) {
      fprintf(stderr, "seeded %s from %s (%zu bytes)\n", key, path, nr);
      return;
    }
  }
  seed_kv(key, fallback, fb_len, ctype);
  fprintf(stderr, "seeded %s with built-in placeholder (%zu bytes)\n", key, fb_len);
}

static int run_server(uint16_t port, const char *dir) {
  signal(SIGPIPE, SIG_IGN);
  init_guards();
  call_kv_init((MwMutKvPool){ g_mem.entries, POOL_CAP });
  g_arena_used = 0;

  const char *fb_index =
      "<!doctype html><html><body><h1>mallow-httpd</h1>"
      "<ul><li><a href=\"/raytracer.html\">Wasm32 Raytracer</a></li>"
      "<li><a href=\"/raytracer_webgpu.html\">WebGPU Raytracer</a></li></ul></body></html>\n";
  const char *fb_html = "<!doctype html><html><body><h1>Mallow Wasm32 Raytracer</h1></body></html>\n";
  const uint8_t fb_wasm[8] = { 0x00, 'a', 's', 'm', 0x01, 0x00, 0x00, 0x00 };
  const char *fb_wgpu_html = "<!doctype html><html><body><h1>Mallow WebGPU Raytracer</h1></body></html>\n";
  const char *fb_wgpu_wgsl = "@compute @workgroup_size(8, 8) fn main() {}\n";

  load_asset_or_default(dir, "index.html", "/", CTYPE_HTML,
                        (const uint8_t *)fb_index, strlen(fb_index));
  load_asset_or_default(dir, "raytracer.html", "/raytracer.html", CTYPE_HTML,
                        (const uint8_t *)fb_html, strlen(fb_html));
  load_asset_or_default(dir, "raytracer.wasm", "/raytracer.wasm", CTYPE_WASM,
                        fb_wasm, sizeof(fb_wasm));
  load_asset_or_default(dir, "raytracer_webgpu.html", "/raytracer_webgpu.html", CTYPE_HTML,
                        (const uint8_t *)fb_wgpu_html, strlen(fb_wgpu_html));
  load_asset_or_default(dir, "raytracer_webgpu.wgsl", "/raytracer_webgpu.wgsl", CTYPE_TEXT,
                        (const uint8_t *)fb_wgpu_wgsl, strlen(fb_wgpu_wgsl));

  int sfd = socket(AF_INET, SOCK_STREAM, 0);
  if (sfd < 0) { perror("socket"); return 1; }
  int one = 1;
  setsockopt(sfd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
  struct sockaddr_in addr;
  memset(&addr, 0, sizeof(addr));
  addr.sin_family = AF_INET;
  addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  addr.sin_port = htons(port);
  if (bind(sfd, (struct sockaddr *)&addr, sizeof(addr)) < 0) { perror("bind"); close(sfd); return 1; }
  if (listen(sfd, 64) < 0) { perror("listen"); close(sfd); return 1; }
  fprintf(stderr, "mallow-httpd listening on http://127.0.0.1:%u\n", (unsigned)port);

  for (;;) {
    int cfd = accept(sfd, NULL, NULL);
    if (cfd < 0) { if (errno == EINTR) continue; break; }
    size_t got = 0;
    int64_t resp_len = 0;
    while (got < RX_CAP) {
      ssize_t n = recv(cfd, g_mem.rx_buf + got, RX_CAP - got, 0);
      if (n <= 0) {
        resp_len = handle_http_request(g_mem.rx_buf, got, g_mem.tx_buf, TX_CAP, 1);
        break;
      }
      got += (size_t)n;
      resp_len = handle_http_request(g_mem.rx_buf, got, g_mem.tx_buf, TX_CAP, 0);
      if (resp_len != 0) break;
    }
    if (resp_len == 0) resp_len = handle_http_request(g_mem.rx_buf, got, g_mem.tx_buf, TX_CAP, 1);
    size_t sent = 0;
    while (resp_len > 0 && sent < (size_t)resp_len) {
      ssize_t w = send(cfd, g_mem.tx_buf + sent, (size_t)resp_len - sent, 0);
      if (w <= 0) break;
      sent += (size_t)w;
    }
    close(cfd);
  }
  close(sfd);
  return 0;
}

int main(int argc, char **argv) {
  if (argc >= 4 && strcmp(argv[1], "--serve") == 0) {
    return run_server((uint16_t)atoi(argv[2]), argv[3]);
  }
  return run_tests();
}
