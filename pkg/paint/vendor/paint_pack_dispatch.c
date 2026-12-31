#include "paint_pack.h"
#if __STDC_HOSTED__ && !defined(__wasm32__)
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
static mw_dispatch_tier mw_env_tier(void) {
    static _Atomic int cached = -1;
    int tier = atomic_load_explicit(&cached, memory_order_relaxed);
    if (tier < 0) {
        const char *cap = getenv("MALLOW_CPU_TIER");
        tier = MW_TIER_NONE;
        if (cap && !strcmp(cap, "avx512")) tier = MW_TIER_AVX512;
        if (cap && !strcmp(cap, "avx2")) tier = MW_TIER_AVX2;
        if (cap && !strcmp(cap, "base")) tier = MW_TIER_BASE;
        if (cap && !strcmp(cap, "scalar")) tier = MW_TIER_SCALAR;
        atomic_store_explicit(&cached, tier, memory_order_relaxed);
    }
    return (mw_dispatch_tier)tier;
}
#else
static mw_dispatch_tier mw_env_tier(void) { return MW_TIER_NONE; }
#endif
#if defined(__x86_64__) || defined(_M_X64)
#include <stdatomic.h>
#if defined(_MSC_VER)
#include <intrin.h>
static unsigned mw_cpuid(unsigned leaf, unsigned *b, unsigned *c) {
    int regs[4];
    __cpuidex(regs, (int)leaf, 0);
    *b = (unsigned)regs[1]; *c = (unsigned)regs[2];
    return (unsigned)regs[0];
}
static unsigned mw_xcr0(void) { return (unsigned)_xgetbv(0); }
#else
#include <cpuid.h>
static unsigned mw_cpuid(unsigned leaf, unsigned *b, unsigned *c) {
    unsigned a, d;
    __cpuid_count(leaf, 0, a, *b, *c, d);
    return a;
}
static unsigned mw_xcr0(void) {
    unsigned lo, hi;
    __asm__ volatile ("xgetbv" : "=a"(lo), "=d"(hi) : "c"(0));
    return lo;
}
#endif
enum { MW_READY = 1, MW_AVX2 = 2, MW_AVX512 = 4, MW_FMA = 8, MW_VL = 16,
       MW_POPCNT = 32, MW_CRC32 = 64, MW_BMI1 = 128, MW_LZCNT = 256 };
static unsigned mw_detect(void) {
    unsigned b, c, caps = MW_READY;
    if (mw_cpuid(0, &b, &c) < 7) return caps;
    mw_cpuid(1, &b, &c);
    const unsigned avx_os = (1u << 27) | (1u << 28);
    if ((c & avx_os) != avx_os) return caps;
    unsigned state = mw_xcr0();
    if ((state & 0x06u) != 0x06u) return caps;
    if (c & (1u << 12)) caps |= MW_FMA;
    if (c & (1u << 23)) caps |= MW_POPCNT;
    if (c & (1u << 20)) caps |= MW_CRC32;
    if (mw_cpuid(0x80000000u, &b, &c) >= 0x80000001u) {
        mw_cpuid(0x80000001u, &b, &c);
        if (c & (1u << 5)) caps |= MW_LZCNT;
    }
    mw_cpuid(7, &b, &c);
    if (b & (1u << 3)) caps |= MW_BMI1;
    if (!(b & (1u << 8))) return caps;
    if (b & (1u << 5)) caps |= MW_AVX2;
    const unsigned zmm = (1u << 16) | (1u << 30);
    if ((state & 0xE6u) == 0xE6u && (b & zmm) == zmm) caps |= MW_AVX512;
    if (b & (1u << 31)) caps |= MW_VL;
    return caps;
}
static unsigned mw_caps(mw_dispatch_tier best) {
    static _Atomic unsigned cached;
    unsigned caps = atomic_load_explicit(&cached, memory_order_relaxed);
    if (!caps) {
        caps = mw_detect();
        atomic_store_explicit(&cached, caps, memory_order_relaxed);
    }
    if (best > MW_TIER_AVX2) return 0;
    if (best == MW_TIER_AVX2) caps &= ~MW_AVX512;
    return caps;
}
#endif
static _Thread_local mw_dispatch_tier mw_last;
mw_dispatch_tier mw_paint_pack_active_tier(void) { return mw_last; }
mw_dispatch_tier mw_paint_pack_tier_cap(void) { return mw_env_tier(); }
const char *mw_paint_pack_tier_name(void) {
    static const char *const names[] = {"none", "gpu", "avx512", "avx2", "base", "neon", "wasm32", "scalar"};
    return names[mw_last];
}

mw_dispatch_tier mw_paint_pack_select_blend_over_rgba8(mw_dispatch_tier best) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX2)) == (MW_AVX2)) {
    return MW_TIER_AVX2;
    }
    return MW_TIER_BASE;
#elif defined(__aarch64__) || defined(_M_ARM64)
    return MW_TIER_NEON;
#else
    return MW_TIER_SCALAR;
#endif
}
static void mw_run_blend_over_rgba8(mw_dispatch_tier best, uint32_t *ptr_dst, size_t len_dst, const uint32_t *ptr_src, size_t len_src, const PaintCmd * arg_cmd) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX2)) == (MW_AVX2)) {
    extern void paint_blend_over_rgba8_avx2(uint32_t *ptr_dst, size_t len_dst, const uint32_t *ptr_src, size_t len_src, const PaintCmd * arg_cmd);
    paint_blend_over_rgba8_avx2(ptr_dst, len_dst, ptr_src, len_src, arg_cmd);
    mw_last = MW_TIER_AVX2;
    return;
    }
    extern void paint_blend_over_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint32_t *ptr_src, size_t len_src, const PaintCmd * arg_cmd);
    paint_blend_over_rgba8(ptr_dst, len_dst, ptr_src, len_src, arg_cmd);
    mw_last = MW_TIER_BASE;
    return;
#elif defined(__aarch64__) || defined(_M_ARM64)
    extern void paint_blend_over_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint32_t *ptr_src, size_t len_src, const PaintCmd * arg_cmd);
    paint_blend_over_rgba8(ptr_dst, len_dst, ptr_src, len_src, arg_cmd);
    mw_last = MW_TIER_NEON;
    return;
#else
    extern void mw_paint_pack_scalar_blend_over_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint32_t *ptr_src, size_t len_src, const PaintCmd * arg_cmd);
    mw_paint_pack_scalar_blend_over_rgba8(ptr_dst, len_dst, ptr_src, len_src, arg_cmd);
    mw_last = MW_TIER_SCALAR;
    return;
#endif
}
void mw_paint_pack_capped_blend_over_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint32_t *ptr_src, size_t len_src, const PaintCmd * arg_cmd, mw_dispatch_tier best) {
    mw_run_blend_over_rgba8(best, ptr_dst, len_dst, ptr_src, len_src, arg_cmd);
}
void mw_paint_pack_cpu_blend_over_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint32_t *ptr_src, size_t len_src, const PaintCmd * arg_cmd) {
    mw_run_blend_over_rgba8(mw_env_tier(), ptr_dst, len_dst, ptr_src, len_src, arg_cmd);
}
void mw_paint_pack_auto_blend_over_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint32_t *ptr_src, size_t len_src, const PaintCmd * arg_cmd) {
    mw_paint_pack_cpu_blend_over_rgba8(ptr_dst, len_dst, ptr_src, len_src, arg_cmd);
}

mw_dispatch_tier mw_paint_pack_select_fill_rect_rgba8(mw_dispatch_tier best) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX2)) == (MW_AVX2)) {
    return MW_TIER_AVX2;
    }
    return MW_TIER_BASE;
#elif defined(__aarch64__) || defined(_M_ARM64)
    return MW_TIER_NEON;
#else
    return MW_TIER_SCALAR;
#endif
}
static void mw_run_fill_rect_rgba8(mw_dispatch_tier best, uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX2)) == (MW_AVX2)) {
    extern void paint_fill_rect_rgba8_avx2(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);
    paint_fill_rect_rgba8_avx2(ptr_dst, len_dst, arg_cmd);
    mw_last = MW_TIER_AVX2;
    return;
    }
    extern void paint_fill_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);
    paint_fill_rect_rgba8(ptr_dst, len_dst, arg_cmd);
    mw_last = MW_TIER_BASE;
    return;
#elif defined(__aarch64__) || defined(_M_ARM64)
    extern void paint_fill_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);
    paint_fill_rect_rgba8(ptr_dst, len_dst, arg_cmd);
    mw_last = MW_TIER_NEON;
    return;
#else
    extern void mw_paint_pack_scalar_fill_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);
    mw_paint_pack_scalar_fill_rect_rgba8(ptr_dst, len_dst, arg_cmd);
    mw_last = MW_TIER_SCALAR;
    return;
#endif
}
void mw_paint_pack_capped_fill_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd, mw_dispatch_tier best) {
    mw_run_fill_rect_rgba8(best, ptr_dst, len_dst, arg_cmd);
}
void mw_paint_pack_cpu_fill_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd) {
    mw_run_fill_rect_rgba8(mw_env_tier(), ptr_dst, len_dst, arg_cmd);
}
void mw_paint_pack_auto_fill_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd) {
    mw_paint_pack_cpu_fill_rect_rgba8(ptr_dst, len_dst, arg_cmd);
}

mw_dispatch_tier mw_paint_pack_select_glyph_blit_rgba8(mw_dispatch_tier best) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX2)) == (MW_AVX2)) {
    return MW_TIER_AVX2;
    }
    return MW_TIER_BASE;
#elif defined(__aarch64__) || defined(_M_ARM64)
    return MW_TIER_NEON;
#else
    return MW_TIER_SCALAR;
#endif
}
static void mw_run_glyph_blit_rgba8(mw_dispatch_tier best, uint32_t *ptr_dst, size_t len_dst, const uint8_t *ptr_mask, size_t len_mask, const PaintCmd * arg_cmd) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX2)) == (MW_AVX2)) {
    extern void paint_glyph_blit_rgba8_avx2(uint32_t *ptr_dst, size_t len_dst, const uint8_t *ptr_mask, size_t len_mask, const PaintCmd * arg_cmd);
    paint_glyph_blit_rgba8_avx2(ptr_dst, len_dst, ptr_mask, len_mask, arg_cmd);
    mw_last = MW_TIER_AVX2;
    return;
    }
    extern void paint_glyph_blit_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint8_t *ptr_mask, size_t len_mask, const PaintCmd * arg_cmd);
    paint_glyph_blit_rgba8(ptr_dst, len_dst, ptr_mask, len_mask, arg_cmd);
    mw_last = MW_TIER_BASE;
    return;
#elif defined(__aarch64__) || defined(_M_ARM64)
    extern void paint_glyph_blit_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint8_t *ptr_mask, size_t len_mask, const PaintCmd * arg_cmd);
    paint_glyph_blit_rgba8(ptr_dst, len_dst, ptr_mask, len_mask, arg_cmd);
    mw_last = MW_TIER_NEON;
    return;
#else
    extern void mw_paint_pack_scalar_glyph_blit_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint8_t *ptr_mask, size_t len_mask, const PaintCmd * arg_cmd);
    mw_paint_pack_scalar_glyph_blit_rgba8(ptr_dst, len_dst, ptr_mask, len_mask, arg_cmd);
    mw_last = MW_TIER_SCALAR;
    return;
#endif
}
void mw_paint_pack_capped_glyph_blit_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint8_t *ptr_mask, size_t len_mask, const PaintCmd * arg_cmd, mw_dispatch_tier best) {
    mw_run_glyph_blit_rgba8(best, ptr_dst, len_dst, ptr_mask, len_mask, arg_cmd);
}
void mw_paint_pack_cpu_glyph_blit_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint8_t *ptr_mask, size_t len_mask, const PaintCmd * arg_cmd) {
    mw_run_glyph_blit_rgba8(mw_env_tier(), ptr_dst, len_dst, ptr_mask, len_mask, arg_cmd);
}
void mw_paint_pack_auto_glyph_blit_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint8_t *ptr_mask, size_t len_mask, const PaintCmd * arg_cmd) {
    mw_paint_pack_cpu_glyph_blit_rgba8(ptr_dst, len_dst, ptr_mask, len_mask, arg_cmd);
}

mw_dispatch_tier mw_paint_pack_select_linear_grad_rgba8(mw_dispatch_tier best) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    return MW_TIER_BASE;
#elif defined(__aarch64__) || defined(_M_ARM64)
    return MW_TIER_NEON;
#else
    return MW_TIER_SCALAR;
#endif
}
static void mw_run_linear_grad_rgba8(mw_dispatch_tier best, uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    extern void paint_linear_grad_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);
    paint_linear_grad_rgba8(ptr_dst, len_dst, arg_cmd);
    mw_last = MW_TIER_BASE;
    return;
#elif defined(__aarch64__) || defined(_M_ARM64)
    extern void paint_linear_grad_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);
    paint_linear_grad_rgba8(ptr_dst, len_dst, arg_cmd);
    mw_last = MW_TIER_NEON;
    return;
#else
    extern void mw_paint_pack_scalar_linear_grad_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);
    mw_paint_pack_scalar_linear_grad_rgba8(ptr_dst, len_dst, arg_cmd);
    mw_last = MW_TIER_SCALAR;
    return;
#endif
}
void mw_paint_pack_capped_linear_grad_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd, mw_dispatch_tier best) {
    mw_run_linear_grad_rgba8(best, ptr_dst, len_dst, arg_cmd);
}
void mw_paint_pack_cpu_linear_grad_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd) {
    mw_run_linear_grad_rgba8(mw_env_tier(), ptr_dst, len_dst, arg_cmd);
}
void mw_paint_pack_auto_linear_grad_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd) {
    mw_paint_pack_cpu_linear_grad_rgba8(ptr_dst, len_dst, arg_cmd);
}

mw_dispatch_tier mw_paint_pack_select_rounded_rect_rgba8(mw_dispatch_tier best) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX2)) == (MW_AVX2)) {
    return MW_TIER_AVX2;
    }
    return MW_TIER_BASE;
#elif defined(__aarch64__) || defined(_M_ARM64)
    return MW_TIER_NEON;
#else
    return MW_TIER_SCALAR;
#endif
}
static void mw_run_rounded_rect_rgba8(mw_dispatch_tier best, uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX2)) == (MW_AVX2)) {
    extern void paint_rounded_rect_rgba8_avx2(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);
    paint_rounded_rect_rgba8_avx2(ptr_dst, len_dst, arg_cmd);
    mw_last = MW_TIER_AVX2;
    return;
    }
    extern void paint_rounded_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);
    paint_rounded_rect_rgba8(ptr_dst, len_dst, arg_cmd);
    mw_last = MW_TIER_BASE;
    return;
#elif defined(__aarch64__) || defined(_M_ARM64)
    extern void paint_rounded_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);
    paint_rounded_rect_rgba8(ptr_dst, len_dst, arg_cmd);
    mw_last = MW_TIER_NEON;
    return;
#else
    extern void mw_paint_pack_scalar_rounded_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);
    mw_paint_pack_scalar_rounded_rect_rgba8(ptr_dst, len_dst, arg_cmd);
    mw_last = MW_TIER_SCALAR;
    return;
#endif
}
void mw_paint_pack_capped_rounded_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd, mw_dispatch_tier best) {
    mw_run_rounded_rect_rgba8(best, ptr_dst, len_dst, arg_cmd);
}
void mw_paint_pack_cpu_rounded_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd) {
    mw_run_rounded_rect_rgba8(mw_env_tier(), ptr_dst, len_dst, arg_cmd);
}
void mw_paint_pack_auto_rounded_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd) {
    mw_paint_pack_cpu_rounded_rect_rgba8(ptr_dst, len_dst, arg_cmd);
}

#if (defined(__GNUC__) || defined(__clang__)) && (defined(__x86_64__) || defined(_M_X64))
extern const uint64_t __mw_abi_paint_blend_over_rgba8_avx2_6a03f4b9c6a76921;
extern const uint64_t __mw_abi_paint_blend_over_rgba8_19acb32f6b0c45ea;
extern const uint64_t __mw_abi_paint_fill_rect_rgba8_avx2_3ff2342a8571d650;
extern const uint64_t __mw_abi_paint_fill_rect_rgba8_0747a5c1c472161b;
extern const uint64_t __mw_abi_paint_glyph_blit_rgba8_avx2_350dbead117d6ccc;
extern const uint64_t __mw_abi_paint_glyph_blit_rgba8_914639b6cfae5368;
extern const uint64_t __mw_abi_paint_linear_grad_rgba8_5a6343aa486edaa2;
extern const uint64_t __mw_abi_paint_rounded_rect_rgba8_avx2_9746aa1692ffa495;
extern const uint64_t __mw_abi_paint_rounded_rect_rgba8_8f59fd7a176c53dc;
#if defined(__has_attribute)
#if __has_attribute(retain)
__attribute__((retain))
#endif
#endif
static const uint64_t *const mw_abi_refs_paint_pack[] __attribute__((used)) = {
    &__mw_abi_paint_blend_over_rgba8_avx2_6a03f4b9c6a76921,
    &__mw_abi_paint_blend_over_rgba8_19acb32f6b0c45ea,
    &__mw_abi_paint_fill_rect_rgba8_avx2_3ff2342a8571d650,
    &__mw_abi_paint_fill_rect_rgba8_0747a5c1c472161b,
    &__mw_abi_paint_glyph_blit_rgba8_avx2_350dbead117d6ccc,
    &__mw_abi_paint_glyph_blit_rgba8_914639b6cfae5368,
    &__mw_abi_paint_linear_grad_rgba8_5a6343aa486edaa2,
    &__mw_abi_paint_rounded_rect_rgba8_avx2_9746aa1692ffa495,
    &__mw_abi_paint_rounded_rect_rgba8_8f59fd7a176c53dc,
};
#endif

#if (defined(__GNUC__) || defined(__clang__)) && (defined(__aarch64__) || defined(_M_ARM64))
extern const uint64_t __mw_abi_paint_blend_over_rgba8_19acb32f6b0c45ea;
extern const uint64_t __mw_abi_paint_fill_rect_rgba8_0747a5c1c472161b;
extern const uint64_t __mw_abi_paint_glyph_blit_rgba8_914639b6cfae5368;
extern const uint64_t __mw_abi_paint_linear_grad_rgba8_5a6343aa486edaa2;
extern const uint64_t __mw_abi_paint_rounded_rect_rgba8_8f59fd7a176c53dc;
#if defined(__has_attribute)
#if __has_attribute(retain)
__attribute__((retain))
#endif
#endif
static const uint64_t *const mw_abi_refs_paint_pack[] __attribute__((used)) = {
    &__mw_abi_paint_blend_over_rgba8_19acb32f6b0c45ea,
    &__mw_abi_paint_fill_rect_rgba8_0747a5c1c472161b,
    &__mw_abi_paint_glyph_blit_rgba8_914639b6cfae5368,
    &__mw_abi_paint_linear_grad_rgba8_5a6343aa486edaa2,
    &__mw_abi_paint_rounded_rect_rgba8_8f59fd7a176c53dc,
};
#endif
