// Links straight to the objects that `mallow build` wrote: x86-64 ELF, or ARM64
// Mach-O on a Mac. -DPAINT_AVX2 calls the AVX2 kernels. They have no gradient,
// so that one stays on the base kernel, as it does in the packed dispatcher.
#include "host.h"

#define DECLARE(suffix)                                                                                          \
    void paint_fill_rect_rgba8##suffix(uint32_t *, size_t, const PaintCmd *);                                    \
    void paint_rounded_rect_rgba8##suffix(uint32_t *, size_t, const PaintCmd *);                                 \
    void paint_blend_over_rgba8##suffix(uint32_t *, size_t, const uint32_t *, size_t, const PaintCmd *);         \
    void paint_glyph_blit_rgba8##suffix(uint32_t *, size_t, const uint8_t *, size_t, const PaintCmd *);
void paint_linear_grad_rgba8(uint32_t *, size_t, const PaintCmd *);

#ifdef PAINT_AVX2
DECLARE(_avx2)
#define KERNEL(op) paint_##op##_rgba8_avx2
#else
DECLARE()
#define KERNEL(op) paint_##op##_rgba8
#endif

static uint32_t *framebuffer;

static const char *target_open(const Scene *s, size_t fb_words, const char *artifacts) {
    (void)s, (void)artifacts;
    framebuffer = malloc(fb_words * 4);
    MUST(framebuffer);
#ifdef PAINT_AVX2
    MUST(__builtin_cpu_supports("avx2"));
#endif
    return "CPU";
}

static void target_write(const uint32_t *fb, size_t words) { memcpy(framebuffer, fb, words * 4); }
static void target_read(uint32_t *fb, size_t words) { memcpy(fb, framebuffer, words * 4); }

static void target_draw(const Scene *s, uint32_t first, uint32_t count) {
    uint32_t *dst = framebuffer + CANARIES;
    size_t len = (size_t)s->width * s->height;
    for (const PaintCmd *c = s->cmds + first; count--; ++c) {
        switch (c->op - 1) {
            case FILL_RECT: KERNEL(fill_rect)(dst, len, c); break;
            case BLEND_OVER: KERNEL(blend_over)(dst, len, s->images, s->image_len, c); break;
            case LINEAR_GRAD: paint_linear_grad_rgba8(dst, len, c); break;
            case ROUNDED_RECT: KERNEL(rounded_rect)(dst, len, c); break;
            case GLYPH_BLIT: KERNEL(glyph_blit)(dst, len, s->masks, s->mask_len, c); break;
            default: MUST(!"known op");
        }
    }
}
