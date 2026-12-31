// Guard-page test for the Lean-checked pkg/paint CPU kernels, at every tier.
//
// Every buffer sits flush against a PROT_NONE page, once at its end and once at
// its start. Random commands are drawn by each tier and compared, pixel by
// pixel, with the channel formula written out below. Some commands hang off the
// framebuffer, some are invalid and must draw nothing.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "vendor/paint_pack.h"

enum { PAGE = 4096, MAX_DIM = 32767, FILL = 1, OVER, GRAD, ROUND, GLYPH, ROUNDS = 40000 };

static uint32_t rng_state = 0x9E3779B9u;
static uint32_t rnd(uint32_t n) {
    rng_state ^= rng_state << 13;
    rng_state ^= rng_state >> 17;
    rng_state ^= rng_state << 5;
    return rng_state % n;
}

// Maps `bytes` next to an inaccessible page, before it or after it.
typedef struct { uint8_t *map, *data; size_t total, bytes; } guarded;
static guarded guard_alloc(size_t bytes, int leading) {
    guarded g = { .bytes = bytes };
    size_t body = (bytes + PAGE - 1) / PAGE * PAGE;
    g.total = body + 2 * PAGE;
    g.map = mmap(NULL, g.total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (g.map == MAP_FAILED) { perror("mmap"); exit(2); }
    if (body && mprotect(g.map + PAGE, body, PROT_READ | PROT_WRITE)) { perror("mprotect"); exit(2); }
    g.data = g.map + PAGE + (leading ? 0 : body - bytes);
    return g;
}

static uint32_t chan(uint32_t v, int c) { return (v >> (8 * c)) & 255; }
static uint32_t div255(uint32_t p) { uint32_t t = p + 128; return (t + (t >> 8)) >> 8; }
static uint32_t over(uint32_t d, uint32_t s) {
    uint32_t out = 0;
    for (int c = 0; c < 4; ++c) {
        uint32_t v = chan(s, c) + div255(chan(d, c) * (255 - (s >> 24)));
        out |= (v > 255 ? 255 : v) << (8 * c);
    }
    return out;
}

static int valid(const PaintCmd *c, size_t dst_len, size_t src_len, int has_src) {
    const uint32_t sizes[] = { c->width, c->height, c->clip_x0, c->clip_y0, c->clip_x1, c->clip_y1,
                               c->w, c->h, c->radius, c->src_pitch, c->src_off >> 15 };
    for (size_t i = 0; i < sizeof sizes / sizeof *sizes; ++i) if (sizes[i] > MAX_DIM) return 0;
    if (c->clip_x1 > c->width || c->clip_y1 > c->height) return 0;
    if ((uint64_t)c->width * c->height > dst_len) return 0;
    if (!has_src) return 1;
    if (!c->h || c->w > c->src_pitch) return 0;
    return (uint64_t)c->src_off + (uint64_t)(c->h - 1) * c->src_pitch + c->w <= src_len;
}

static void reference(uint32_t *dst, size_t dst_len, const uint32_t *layer, size_t layer_len,
                      const uint8_t *mask, size_t mask_len, const PaintCmd *c) {
    int has_src = c->op == OVER || c->op == GLYPH;
    if (!valid(c, dst_len, c->op == GLYPH ? mask_len : layer_len, has_src)) return;
    int64_t r = c->radius;
    if (r > c->w / 2) r = c->w / 2;
    if (r > c->h / 2) r = c->h / 2;
    for (int64_t y = c->clip_y0; y < c->clip_y1; ++y) for (int64_t x = c->clip_x0; x < c->clip_x1; ++x) {
        int64_t lx = x - (int32_t)c->x, ly = y - (int32_t)c->y;
        if (lx < 0 || ly < 0 || lx >= c->w || ly >= c->h) continue;
        uint32_t *p = &dst[y * c->width + x], s = c->color;
        size_t at = has_src ? (size_t)(c->src_off + ly * c->src_pitch + lx) : 0;
        if (c->op == OVER) s = layer[at];
        if (c->op == GLYPH) {
            s = 0;
            for (int k = 0; k < 4; ++k) s |= div255(chan(c->color, k) * mask[at]) << (8 * k);
        }
        if (c->op == GRAD) {
            uint32_t t = (uint32_t)(lx * 65536 / c->w);
            s = 0;
            for (int k = 0; k < 4; ++k)
                s |= (chan(c->color, k) * (65536 - t) + chan(c->color2, k) * t + 32768) >> 16 << (8 * k);
        }
        if (c->op == ROUND) {
            int64_t dx = lx < r ? 2 * r - 2 * lx - 1 : lx >= c->w - r ? 2 * lx + 1 - 2 * (c->w - r) : 0;
            int64_t dy = ly < r ? 2 * r - 2 * ly - 1 : ly >= c->h - r ? 2 * ly + 1 - 2 * (c->h - r) : 0;
            if (dx * dx + dy * dy > 4 * r * r) continue;
        }
        *p = over(*p, s);
    }
}

static void draw(mw_dispatch_tier tier, uint32_t *dst, size_t dst_len, const uint32_t *layer, size_t layer_len,
                 const uint8_t *mask, size_t mask_len, const PaintCmd *c) {
    switch (c->op) {
        case FILL:  mw_paint_pack_capped_fill_rect_rgba8(dst, dst_len, c, tier); break;
        case OVER:  mw_paint_pack_capped_blend_over_rgba8(dst, dst_len, layer, layer_len, c, tier); break;
        case GRAD:  mw_paint_pack_capped_linear_grad_rgba8(dst, dst_len, c, tier); break;
        case ROUND: mw_paint_pack_capped_rounded_rect_rgba8(dst, dst_len, c, tier); break;
        case GLYPH: mw_paint_pack_capped_glyph_blit_rgba8(dst, dst_len, mask, mask_len, c, tier); break;
    }
}

// A premultiplied colour three times in four, otherwise any word at all.
static uint32_t colour(void) {
    uint32_t a = rnd(3) ? rnd(256) : 255, v = a << 24;
    if (!rnd(4)) return rnd(65536) << 16 | rnd(65536);
    for (int c = 0; c < 3; ++c) v |= rnd(a + 1) << (8 * c);
    return v;
}

int main(void) {
    if (sysconf(_SC_PAGESIZE) != PAGE) { puts("SKIP guard_test (requires 4096-byte pages)"); return 0; }
    enum { LAYER = 41 * 23, MASK = 53 * 19 + 3 };
    unsigned drawn = 0;
    for (int leading = 0; leading < 2; ++leading) {
        guarded layer = guard_alloc(LAYER * 4, leading), mask = guard_alloc(MASK, leading);
        for (int i = 0; i < LAYER; ++i) ((uint32_t *)layer.data)[i] = colour();
        for (int i = 0; i < MASK; ++i) mask.data[i] = (uint8_t)(rnd(3) ? rnd(256) : rnd(2) * 255);
        for (int round = 0; round < ROUNDS / 2; ++round) {
            static uint32_t before[64 * 64], want[64 * 64];
            uint32_t width = rnd(16) ? 1 + rnd(63) : 0, height = rnd(16) ? 1 + rnd(23) : 0;
            size_t len = (size_t)width * height;
            PaintCmd c = { .op = 1 + rnd(5), .width = width, .height = height,
                .clip_x0 = rnd(3) ? 0 : rnd(width + 2), .clip_y0 = rnd(3) ? 0 : rnd(height + 2),
                .clip_x1 = rnd(3) ? width : rnd(width + 1), .clip_y1 = rnd(3) ? height : rnd(height + 1),
                .x = rnd(width + 20) - 20, .y = rnd(height + 10) - 10, .w = rnd(80), .h = rnd(40),
                .color = colour(), .color2 = colour(), .radius = rnd(24) };
            // One in eight is a huge shape that starts far off screen.
            if (!rnd(8)) c.w = rnd(MAX_DIM + 1), c.x = rnd(c.w + width + 1) - c.w, c.radius = rnd(MAX_DIM + 1);
            if (!rnd(8)) c.h = rnd(MAX_DIM + 1), c.y = rnd(c.h + height + 1) - c.h, c.radius = rnd(MAX_DIM + 1);
            if (c.op == OVER || c.op == GLYPH) {
                c.w = rnd(42), c.h = rnd(20), c.src_pitch = rnd(16) ? c.w + rnd(12) : rnd(c.w + 1);
                uint64_t total = c.op == OVER ? LAYER : MASK, used = (uint64_t)c.h * c.src_pitch;
                c.src_off = used <= total ? rnd((uint32_t)(total - used) + 2) : 0;
            }
            // One in eight gets one bad field, which nearly always makes it a no-op.
            if (!rnd(8)) {
                uint32_t *fields = (uint32_t *)&c;
                uint32_t junk[] = { 0xFFFFFFFFu, 0x80000000u, 32768, 0x7FFFFFFFu, 1u << 30, width + 1, height + 1 };
                fields[1 + rnd(15)] = junk[rnd(7)];
            }
            if (len && !rnd(16)) --len;
            for (size_t i = 0; i < len; ++i) before[i] = want[i] = colour();
            reference(want, len, (uint32_t *)layer.data, LAYER, mask.data, MASK, &c);
            drawn += memcmp(before, want, len * 4) != 0;
            guarded fb = guard_alloc(len * 4, leading);
            const mw_dispatch_tier tiers[] = { MW_TIER_BASE, MW_TIER_AVX2 };
            for (int t = 0; t < 2; ++t) {
                if (len) memcpy(fb.data, before, len * 4);
                draw(tiers[t], (uint32_t *)fb.data, len, (uint32_t *)layer.data, LAYER, mask.data, MASK, &c);
                if (len && memcmp(fb.data, want, len * 4)) {
                    size_t i = 0;
                    while (((uint32_t *)fb.data)[i] == want[i]) ++i;
                    fprintf(stderr, "FAIL round %d op %u tier %d pixel %zu: got %08x want %08x\n",
                            round, c.op, t, i, ((uint32_t *)fb.data)[i], want[i]);
                    return 1;
                }
            }
            munmap(fb.map, fb.total);
        }
        munmap(layer.map, layer.total);
        munmap(mask.map, mask.total);
    }
    printf("PASS pkg/paint: %d guarded commands at base and AVX2, %u changed pixels\n", ROUNDS, drawn);
    return 0;
}
