// Shared deterministic IEEE-754 f32 scene initializer, +1 ULP perturbation,
// self-contained SHA-256, and frame-hash output utilities for all C/Obj-C hosts.
#pragma once
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define RT_WIDTH 640u
#define RT_HEIGHT 360u
#define RT_PIXELS (RT_WIDTH * RT_HEIGHT)
#define RT_NUM_SPHERES 5u
#define RT_SPHERE_FLOATS 12u
#define RT_HIT_FLOATS 12u
#define RT_U2F_LEN 640u
#define RT_SUBSTEPS 4u

#define MUST(cond) do { \
    if (!(cond)) { \
        fprintf(stderr, "FATAL %s:%d: %s\n", __FILE__, __LINE__, #cond); \
        exit(1); \
    } \
} while (0)

static inline float rt_neg_zero(void) {
    uint32_t bits = 0x80000000u;
    float f;
    memcpy(&f, &bits, 4);
    return f;
}

// Exact IEEE-754 bit patterns for 5 glossy reflective spheres (seed 164):
//   0: Chrome Silver  (r=0.58, refl=0.78, m=2.00)
//   1: Ruby Crimson   (r=0.50, refl=0.45, m=1.40)
//   2: Burnished Gold (r=0.48, refl=0.58, m=1.25)
//   3: Cobalt Blue    (r=0.46, refl=0.48, m=1.15)
//   4: Emerald Green  (r=0.44, refl=0.46, m=1.00)
// When ulp_nudge != 0, adds +1 ULP (0x00000001) to Sphere 0's initial px on frame 0
// (0xbfc2c0cc -> 0xbfc2c0cd, a 1.19e-7 m perturbation).
static inline void rt_init_spheres(float out[RT_NUM_SPHERES * RT_SPHERE_FLOATS], int ulp_nudge) {
    static const uint32_t bits[RT_NUM_SPHERES][RT_SPHERE_FLOATS] = {
        {0xbfc2c0ccu, 0x400dfef5u, 0xbeebf7a5u, 0x3f147ae1u, 0x404217c9u, 0x3f918c47u, 0x3f7edf52u, 0x3f47ae14u, 0x436c0000u, 0x43720000u, 0x437c0000u, 0x40000000u},
        {0x3fafe80au, 0x3ff7cb31u, 0x3e9b1604u, 0x3f000000u, 0xc02390c6u, 0xbed102efu, 0xbf4317dbu, 0x3ee66666u, 0x43740000u, 0x42400000u, 0x42880000u, 0x3fb33333u},
        {0xbb8df39du, 0x40388e74u, 0x3f5832e3u, 0x3ef5c28fu, 0x3e846832u, 0x3fa4acafu, 0xbfc3ec12u, 0x3f147ae1u, 0x437c0000u, 0x43440000u, 0x42300000u, 0x3fa00000u},
        {0x3f3a2b88u, 0x3fca1271u, 0xbf8d145au, 0x3eeb851fu, 0xbfeddb2bu, 0xbe243fdfu, 0x401bc1eeu, 0x3ef5c28fu, 0x42380000u, 0x43040000u, 0x437a0000u, 0x3f933333u},
        {0xbf8dc6e5u, 0x3fe45a96u, 0x3f42c0e3u, 0x3ee147aeu, 0x3f898ceau, 0xbe12e730u, 0xbf9e95e8u, 0x3eeb851fu, 0x42180000u, 0x435c0000u, 0x430e0000u, 0x3f800000u},
    };
    uint32_t tmp[RT_NUM_SPHERES * RT_SPHERE_FLOATS];
    memcpy(tmp, bits, sizeof(tmp));
    if (ulp_nudge) {
        tmp[0] += (uint32_t)ulp_nudge;
    }
    memcpy(out, tmp, sizeof(tmp));
}

static inline void rt_init_u2f(float out[RT_U2F_LEN]) {
    for (uint32_t i = 0; i < RT_U2F_LEN; ++i) out[i] = (float)i;
}

static inline uint8_t *rt_read_file(const char *path, size_t *out_size) {
    FILE *f = fopen(path, "rb");
    MUST(f != NULL);
    MUST(fseek(f, 0, SEEK_END) == 0);
    long n = ftell(f);
    MUST(n > 0);
    MUST(fseek(f, 0, SEEK_SET) == 0);
    uint8_t *buf = (uint8_t *)malloc((size_t)n + 1);
    MUST(buf != NULL);
    MUST(fread(buf, 1, (size_t)n, f) == (size_t)n);
    buf[n] = 0;
    fclose(f);
    *out_size = (size_t)n;
    return buf;
}

// Self-contained FIPS 180-4 SHA-256 (zero external dependencies).
typedef struct {
    uint32_t h[8];
    uint64_t len;
    uint8_t buf[64];
    size_t fill;
} Sha256;

static inline uint32_t sha_rotr(uint32_t x, uint32_t n) { return (x >> n) | (x << (32 - n)); }

static void sha256_block(Sha256 *s, const uint8_t b[64]) {
    static const uint32_t K[64] = {
        0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
        0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
        0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
        0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
        0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
        0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
        0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
        0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
    };
    uint32_t w[64];
    for (int i = 0; i < 16; ++i)
        w[i] = ((uint32_t)b[i*4] << 24) | ((uint32_t)b[i*4+1] << 16) | ((uint32_t)b[i*4+2] << 8) | b[i*4+3];
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = sha_rotr(w[i-15], 7) ^ sha_rotr(w[i-15], 18) ^ (w[i-15] >> 3);
        uint32_t s1 = sha_rotr(w[i-2], 17) ^ sha_rotr(w[i-2], 19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    uint32_t a=s->h[0],bb=s->h[1],c=s->h[2],d=s->h[3],e=s->h[4],f=s->h[5],g=s->h[6],hh=s->h[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t S1 = sha_rotr(e, 6) ^ sha_rotr(e, 11) ^ sha_rotr(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = hh + S1 + ch + K[i] + w[i];
        uint32_t S0 = sha_rotr(a, 2) ^ sha_rotr(a, 13) ^ sha_rotr(a, 22);
        uint32_t maj = (a & bb) ^ (a & c) ^ (bb & c);
        uint32_t t2 = S0 + maj;
        hh = g; g = f; f = e; e = d + t1; d = c; c = bb; bb = a; a = t1 + t2;
    }
    s->h[0]+=a; s->h[1]+=bb; s->h[2]+=c; s->h[3]+=d;
    s->h[4]+=e; s->h[5]+=f; s->h[6]+=g; s->h[7]+=hh;
}

static void sha256_init(Sha256 *s) {
    static const uint32_t iv[8] = {
        0x6a09e667u,0xbb67ae85u,0x3c6ef372u,0xa54ff53au,
        0x510e527fu,0x9b05688cu,0x1f83d9abu,0x5be0cd19u
    };
    memcpy(s->h, iv, sizeof(iv));
    s->len = 0; s->fill = 0;
}

static void sha256_update(Sha256 *s, const void *data, size_t n) {
    const uint8_t *p = (const uint8_t *)data;
    s->len += n;
    if (s->fill && s->fill + n >= 64) {
        size_t take = 64 - s->fill;
        memcpy(s->buf + s->fill, p, take);
        sha256_block(s, s->buf);
        p += take; n -= take; s->fill = 0;
    }
    while (n >= 64) { sha256_block(s, p); p += 64; n -= 64; }
    if (n) { memcpy(s->buf + s->fill, p, n); s->fill += n; }
}

static void sha256_hex(Sha256 *s, char out[65]) {
    uint64_t bits = s->len * 8;
    uint8_t pad = 0x80;
    sha256_update(s, &pad, 1);
    uint8_t z = 0;
    while (s->fill != 56) sha256_update(s, &z, 1);
    uint8_t len_be[8];
    for (int i = 0; i < 8; ++i) len_be[i] = (uint8_t)(bits >> (56 - i * 8));
    sha256_update(s, len_be, 8);
    static const char hex[] = "0123456789abcdef";
    for (int i = 0; i < 8; ++i) {
        for (int j = 0; j < 8; ++j)
            out[i*8 + j] = hex[(s->h[i] >> (28 - j * 4)) & 15];
    }
    out[64] = 0;
}

static void sha256_bytes_hex(const void *data, size_t n, char out[65]) {
    Sha256 s; sha256_init(&s); sha256_update(&s, data, n); sha256_hex(&s, out);
}
