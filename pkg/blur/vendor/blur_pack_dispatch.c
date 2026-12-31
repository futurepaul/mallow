#include "blur_pack.h"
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
mw_dispatch_tier mw_blur_pack_active_tier(void) { return mw_last; }
mw_dispatch_tier mw_blur_pack_tier_cap(void) { return mw_env_tier(); }
const char *mw_blur_pack_tier_name(void) {
    static const char *const names[] = {"none", "gpu", "avx512", "avx2", "base", "neon", "wasm32", "scalar"};
    return names[mw_last];
}

mw_dispatch_tier mw_blur_pack_select_h_mid_rgba_f32(mw_dispatch_tier best) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_FMA)) == (MW_AVX512 | MW_AVX2 | MW_FMA)) {
    return MW_TIER_AVX512;
    }
    if ((caps & (MW_AVX2 | MW_FMA)) == (MW_AVX2 | MW_FMA)) {
    return MW_TIER_AVX2;
    }
    if (best == MW_TIER_SCALAR) {
    return MW_TIER_SCALAR;
    }
    return MW_TIER_BASE;
#else
    return MW_TIER_SCALAR;
#endif
}
static void mw_run_h_mid_rgba_f32(mw_dispatch_tier best, float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_FMA)) == (MW_AVX512 | MW_AVX2 | MW_FMA)) {
    extern void mw_blur_h_mid_rgba_f32_avx512(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius);
    mw_blur_h_mid_rgba_f32_avx512(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_mid_lo, arg_mid_hi, arg_radius);
    mw_last = MW_TIER_AVX512;
    return;
    }
    if ((caps & (MW_AVX2 | MW_FMA)) == (MW_AVX2 | MW_FMA)) {
    extern void mw_blur_h_mid_rgba_f32_avx2(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius);
    mw_blur_h_mid_rgba_f32_avx2(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_mid_lo, arg_mid_hi, arg_radius);
    mw_last = MW_TIER_AVX2;
    return;
    }
    if (best == MW_TIER_SCALAR) {
    extern void mw_blur_h_mid_rgba_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius);
    mw_blur_h_mid_rgba_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_mid_lo, arg_mid_hi, arg_radius);
    mw_last = MW_TIER_SCALAR;
    return;
    }
    extern void mw_blur_h_mid_rgba_f32_base(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius);
    mw_blur_h_mid_rgba_f32_base(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_mid_lo, arg_mid_hi, arg_radius);
    mw_last = MW_TIER_BASE;
    return;
#else
    extern void mw_blur_h_mid_rgba_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius);
    mw_blur_h_mid_rgba_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_mid_lo, arg_mid_hi, arg_radius);
    mw_last = MW_TIER_SCALAR;
    return;
#endif
}
void mw_blur_pack_capped_h_mid_rgba_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius, mw_dispatch_tier best) {
    mw_run_h_mid_rgba_f32(best, ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_mid_lo, arg_mid_hi, arg_radius);
}
void mw_blur_pack_cpu_h_mid_rgba_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius) {
    mw_run_h_mid_rgba_f32(mw_env_tier(), ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_mid_lo, arg_mid_hi, arg_radius);
}
void mw_blur_pack_auto_h_mid_rgba_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius) {
    mw_blur_pack_cpu_h_mid_rgba_f32(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_mid_lo, arg_mid_hi, arg_radius);
}

mw_dispatch_tier mw_blur_pack_select_h_mid_rgba_f32_fma(mw_dispatch_tier best) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_FMA)) == (MW_AVX512 | MW_AVX2 | MW_FMA)) {
    return MW_TIER_AVX512;
    }
    if ((caps & (MW_AVX2 | MW_FMA)) == (MW_AVX2 | MW_FMA)) {
    return MW_TIER_AVX2;
    }
    if (best == MW_TIER_SCALAR) {
    return MW_TIER_SCALAR;
    }
    return MW_TIER_BASE;
#else
    return MW_TIER_SCALAR;
#endif
}
static void mw_run_h_mid_rgba_f32_fma(mw_dispatch_tier best, float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_FMA)) == (MW_AVX512 | MW_AVX2 | MW_FMA)) {
    extern void mw_blur_h_mid_rgba_f32_fma_avx512(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius);
    mw_blur_h_mid_rgba_f32_fma_avx512(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_mid_lo, arg_mid_hi, arg_radius);
    mw_last = MW_TIER_AVX512;
    return;
    }
    if ((caps & (MW_AVX2 | MW_FMA)) == (MW_AVX2 | MW_FMA)) {
    extern void mw_blur_h_mid_rgba_f32_fma_avx2(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius);
    mw_blur_h_mid_rgba_f32_fma_avx2(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_mid_lo, arg_mid_hi, arg_radius);
    mw_last = MW_TIER_AVX2;
    return;
    }
    if (best == MW_TIER_SCALAR) {
    extern void mw_blur_h_mid_rgba_f32_fma_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius);
    mw_blur_h_mid_rgba_f32_fma_scalar(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_mid_lo, arg_mid_hi, arg_radius);
    mw_last = MW_TIER_SCALAR;
    return;
    }
    extern void mw_blur_h_mid_rgba_f32_fma_base(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius);
    mw_blur_h_mid_rgba_f32_fma_base(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_mid_lo, arg_mid_hi, arg_radius);
    mw_last = MW_TIER_BASE;
    return;
#else
    extern void mw_blur_h_mid_rgba_f32_fma_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius);
    mw_blur_h_mid_rgba_f32_fma_scalar(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_mid_lo, arg_mid_hi, arg_radius);
    mw_last = MW_TIER_SCALAR;
    return;
#endif
}
void mw_blur_pack_capped_h_mid_rgba_f32_fma(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius, mw_dispatch_tier best) {
    mw_run_h_mid_rgba_f32_fma(best, ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_mid_lo, arg_mid_hi, arg_radius);
}
void mw_blur_pack_cpu_h_mid_rgba_f32_fma(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius) {
    mw_run_h_mid_rgba_f32_fma(mw_env_tier(), ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_mid_lo, arg_mid_hi, arg_radius);
}
void mw_blur_pack_auto_h_mid_rgba_f32_fma(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius) {
    mw_blur_pack_cpu_h_mid_rgba_f32_fma(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_mid_lo, arg_mid_hi, arg_radius);
}

mw_dispatch_tier mw_blur_pack_select_v_mid_rgba_f32(mw_dispatch_tier best) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_FMA)) == (MW_AVX512 | MW_AVX2 | MW_FMA)) {
    return MW_TIER_AVX512;
    }
    if ((caps & (MW_AVX2 | MW_FMA)) == (MW_AVX2 | MW_FMA)) {
    return MW_TIER_AVX2;
    }
    if (best == MW_TIER_SCALAR) {
    return MW_TIER_SCALAR;
    }
    return MW_TIER_BASE;
#else
    return MW_TIER_SCALAR;
#endif
}
static void mw_run_v_mid_rgba_f32(mw_dispatch_tier best, float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_FMA)) == (MW_AVX512 | MW_AVX2 | MW_FMA)) {
    extern void mw_blur_v_mid_rgba_f32_avx512(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius);
    mw_blur_v_mid_rgba_f32_avx512(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_row_floats, arg_y, arg_x_lo, arg_x_hi, arg_radius);
    mw_last = MW_TIER_AVX512;
    return;
    }
    if ((caps & (MW_AVX2 | MW_FMA)) == (MW_AVX2 | MW_FMA)) {
    extern void mw_blur_v_mid_rgba_f32_avx2(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius);
    mw_blur_v_mid_rgba_f32_avx2(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_row_floats, arg_y, arg_x_lo, arg_x_hi, arg_radius);
    mw_last = MW_TIER_AVX2;
    return;
    }
    if (best == MW_TIER_SCALAR) {
    extern void mw_blur_v_mid_rgba_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius);
    mw_blur_v_mid_rgba_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_row_floats, arg_y, arg_x_lo, arg_x_hi, arg_radius);
    mw_last = MW_TIER_SCALAR;
    return;
    }
    extern void mw_blur_v_mid_rgba_f32_base(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius);
    mw_blur_v_mid_rgba_f32_base(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_row_floats, arg_y, arg_x_lo, arg_x_hi, arg_radius);
    mw_last = MW_TIER_BASE;
    return;
#else
    extern void mw_blur_v_mid_rgba_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius);
    mw_blur_v_mid_rgba_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_row_floats, arg_y, arg_x_lo, arg_x_hi, arg_radius);
    mw_last = MW_TIER_SCALAR;
    return;
#endif
}
void mw_blur_pack_capped_v_mid_rgba_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius, mw_dispatch_tier best) {
    mw_run_v_mid_rgba_f32(best, ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_row_floats, arg_y, arg_x_lo, arg_x_hi, arg_radius);
}
void mw_blur_pack_cpu_v_mid_rgba_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius) {
    mw_run_v_mid_rgba_f32(mw_env_tier(), ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_row_floats, arg_y, arg_x_lo, arg_x_hi, arg_radius);
}
void mw_blur_pack_auto_v_mid_rgba_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius) {
    mw_blur_pack_cpu_v_mid_rgba_f32(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_row_floats, arg_y, arg_x_lo, arg_x_hi, arg_radius);
}

mw_dispatch_tier mw_blur_pack_select_v_mid_rgba_f32_fma(mw_dispatch_tier best) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_FMA)) == (MW_AVX512 | MW_AVX2 | MW_FMA)) {
    return MW_TIER_AVX512;
    }
    if ((caps & (MW_AVX2 | MW_FMA)) == (MW_AVX2 | MW_FMA)) {
    return MW_TIER_AVX2;
    }
    if (best == MW_TIER_SCALAR) {
    return MW_TIER_SCALAR;
    }
    return MW_TIER_BASE;
#else
    return MW_TIER_SCALAR;
#endif
}
static void mw_run_v_mid_rgba_f32_fma(mw_dispatch_tier best, float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_FMA)) == (MW_AVX512 | MW_AVX2 | MW_FMA)) {
    extern void mw_blur_v_mid_rgba_f32_fma_avx512(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius);
    mw_blur_v_mid_rgba_f32_fma_avx512(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_row_floats, arg_y, arg_x_lo, arg_x_hi, arg_radius);
    mw_last = MW_TIER_AVX512;
    return;
    }
    if ((caps & (MW_AVX2 | MW_FMA)) == (MW_AVX2 | MW_FMA)) {
    extern void mw_blur_v_mid_rgba_f32_fma_avx2(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius);
    mw_blur_v_mid_rgba_f32_fma_avx2(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_row_floats, arg_y, arg_x_lo, arg_x_hi, arg_radius);
    mw_last = MW_TIER_AVX2;
    return;
    }
    if (best == MW_TIER_SCALAR) {
    extern void mw_blur_v_mid_rgba_f32_fma_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius);
    mw_blur_v_mid_rgba_f32_fma_scalar(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_row_floats, arg_y, arg_x_lo, arg_x_hi, arg_radius);
    mw_last = MW_TIER_SCALAR;
    return;
    }
    extern void mw_blur_v_mid_rgba_f32_fma_base(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius);
    mw_blur_v_mid_rgba_f32_fma_base(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_row_floats, arg_y, arg_x_lo, arg_x_hi, arg_radius);
    mw_last = MW_TIER_BASE;
    return;
#else
    extern void mw_blur_v_mid_rgba_f32_fma_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius);
    mw_blur_v_mid_rgba_f32_fma_scalar(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_row_floats, arg_y, arg_x_lo, arg_x_hi, arg_radius);
    mw_last = MW_TIER_SCALAR;
    return;
#endif
}
void mw_blur_pack_capped_v_mid_rgba_f32_fma(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius, mw_dispatch_tier best) {
    mw_run_v_mid_rgba_f32_fma(best, ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_row_floats, arg_y, arg_x_lo, arg_x_hi, arg_radius);
}
void mw_blur_pack_cpu_v_mid_rgba_f32_fma(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius) {
    mw_run_v_mid_rgba_f32_fma(mw_env_tier(), ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_row_floats, arg_y, arg_x_lo, arg_x_hi, arg_radius);
}
void mw_blur_pack_auto_v_mid_rgba_f32_fma(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius) {
    mw_blur_pack_cpu_v_mid_rgba_f32_fma(ptr_dst, len_dst, ptr_src, len_src, ptr_weights, len_weights, arg_row_floats, arg_y, arg_x_lo, arg_x_hi, arg_radius);
}

#if (defined(__GNUC__) || defined(__clang__)) && (defined(__x86_64__) || defined(_M_X64))
extern const uint64_t __mw_abi_mw_blur_h_mid_rgba_f32_avx512_e321750c50f2619d;
extern const uint64_t __mw_abi_mw_blur_h_mid_rgba_f32_avx2_d4998fd87347a7b5;
extern const uint64_t __mw_abi_mw_blur_h_mid_rgba_f32_base_ba366bac7c4990f8;
extern const uint64_t __mw_abi_mw_blur_h_mid_rgba_f32_fma_avx512_08d7608b093fecac;
extern const uint64_t __mw_abi_mw_blur_h_mid_rgba_f32_fma_avx2_93de031bfd55e44a;
extern const uint64_t __mw_abi_mw_blur_h_mid_rgba_f32_fma_base_e63a186e209cc56d;
extern const uint64_t __mw_abi_mw_blur_v_mid_rgba_f32_avx512_b436ba474aa14952;
extern const uint64_t __mw_abi_mw_blur_v_mid_rgba_f32_avx2_64cdd4e4bb85cbd5;
extern const uint64_t __mw_abi_mw_blur_v_mid_rgba_f32_base_166aa16fd67199b1;
extern const uint64_t __mw_abi_mw_blur_v_mid_rgba_f32_fma_avx512_786df491c293493f;
extern const uint64_t __mw_abi_mw_blur_v_mid_rgba_f32_fma_avx2_5956425e5cb8ff9b;
extern const uint64_t __mw_abi_mw_blur_v_mid_rgba_f32_fma_base_f1137eaefce75de2;
#if defined(__has_attribute)
#if __has_attribute(retain)
__attribute__((retain))
#endif
#endif
static const uint64_t *const mw_abi_refs_blur_pack[] __attribute__((used)) = {
    &__mw_abi_mw_blur_h_mid_rgba_f32_avx512_e321750c50f2619d,
    &__mw_abi_mw_blur_h_mid_rgba_f32_avx2_d4998fd87347a7b5,
    &__mw_abi_mw_blur_h_mid_rgba_f32_base_ba366bac7c4990f8,
    &__mw_abi_mw_blur_h_mid_rgba_f32_fma_avx512_08d7608b093fecac,
    &__mw_abi_mw_blur_h_mid_rgba_f32_fma_avx2_93de031bfd55e44a,
    &__mw_abi_mw_blur_h_mid_rgba_f32_fma_base_e63a186e209cc56d,
    &__mw_abi_mw_blur_v_mid_rgba_f32_avx512_b436ba474aa14952,
    &__mw_abi_mw_blur_v_mid_rgba_f32_avx2_64cdd4e4bb85cbd5,
    &__mw_abi_mw_blur_v_mid_rgba_f32_base_166aa16fd67199b1,
    &__mw_abi_mw_blur_v_mid_rgba_f32_fma_avx512_786df491c293493f,
    &__mw_abi_mw_blur_v_mid_rgba_f32_fma_avx2_5956425e5cb8ff9b,
    &__mw_abi_mw_blur_v_mid_rgba_f32_fma_base_f1137eaefce75de2,
};
#endif
