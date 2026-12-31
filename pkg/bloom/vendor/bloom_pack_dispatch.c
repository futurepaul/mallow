#include "bloom_pack.h"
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
#include <stdatomic.h>
#if defined(__wasm32__)
static bool mw_gpu_enabled(void) { return false; }
#else
#include <stdlib.h>
#include <string.h>
static bool mw_gpu_enabled(void) {
    const char *value = getenv("MALLOW_GPU");
    return !value || strcmp(value, "0") != 0;
}
#endif
static _Thread_local mw_dispatch_tier mw_last;
mw_dispatch_tier mw_bloom_pack_active_tier(void) { return mw_last; }
mw_dispatch_tier mw_bloom_pack_tier_cap(void) { return mw_env_tier(); }
const char *mw_bloom_pack_tier_name(void) {
    static const char *const names[] = {"none", "gpu", "avx512", "avx2", "base", "neon", "wasm32", "scalar"};
    return names[mw_last];
}

mw_dispatch_tier mw_bloom_pack_select_blend_lerp_rgba_f32(mw_dispatch_tier best) {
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
static void mw_run_blend_lerp_rgba_f32(mw_dispatch_tier best, float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_k_rgb, float arg_k_a) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_FMA)) == (MW_AVX512 | MW_AVX2 | MW_FMA)) {
    extern void mw_bloom_blend_lerp_rgba_f32_avx512(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_k_rgb, float arg_k_a);
    mw_bloom_blend_lerp_rgba_f32_avx512(ptr_dst, len_dst, ptr_src, len_src, arg_k_rgb, arg_k_a);
    mw_last = MW_TIER_AVX512;
    return;
    }
    if ((caps & (MW_AVX2 | MW_FMA)) == (MW_AVX2 | MW_FMA)) {
    extern void mw_bloom_blend_lerp_rgba_f32_avx2(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_k_rgb, float arg_k_a);
    mw_bloom_blend_lerp_rgba_f32_avx2(ptr_dst, len_dst, ptr_src, len_src, arg_k_rgb, arg_k_a);
    mw_last = MW_TIER_AVX2;
    return;
    }
    if (best == MW_TIER_SCALAR) {
    extern void mw_bloom_blend_lerp_rgba_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_k_rgb, float arg_k_a);
    mw_bloom_blend_lerp_rgba_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, arg_k_rgb, arg_k_a);
    mw_last = MW_TIER_SCALAR;
    return;
    }
    extern void mw_bloom_blend_lerp_rgba_f32_base(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_k_rgb, float arg_k_a);
    mw_bloom_blend_lerp_rgba_f32_base(ptr_dst, len_dst, ptr_src, len_src, arg_k_rgb, arg_k_a);
    mw_last = MW_TIER_BASE;
    return;
#else
    extern void mw_bloom_blend_lerp_rgba_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_k_rgb, float arg_k_a);
    mw_bloom_blend_lerp_rgba_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, arg_k_rgb, arg_k_a);
    mw_last = MW_TIER_SCALAR;
    return;
#endif
}
void mw_bloom_pack_capped_blend_lerp_rgba_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_k_rgb, float arg_k_a, mw_dispatch_tier best) {
    mw_run_blend_lerp_rgba_f32(best, ptr_dst, len_dst, ptr_src, len_src, arg_k_rgb, arg_k_a);
}
void mw_bloom_pack_cpu_blend_lerp_rgba_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_k_rgb, float arg_k_a) {
    mw_run_blend_lerp_rgba_f32(mw_env_tier(), ptr_dst, len_dst, ptr_src, len_src, arg_k_rgb, arg_k_a);
}

static _Atomic(mw_bloom_pack_gpu_blend_lerp_rgba_f32_fn) mw_bloom_pack_gpu_blend_lerp_rgba_f32;
void mw_bloom_pack_gpu_blend_lerp_rgba_f32_register(mw_bloom_pack_gpu_blend_lerp_rgba_f32_fn fn) { atomic_store(&mw_bloom_pack_gpu_blend_lerp_rgba_f32, fn); }
void mw_bloom_pack_auto_blend_lerp_rgba_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_k_rgb, float arg_k_a) {
    mw_bloom_pack_gpu_blend_lerp_rgba_f32_fn run = atomic_load(&mw_bloom_pack_gpu_blend_lerp_rgba_f32);
    if (((uintptr_t)ptr_dst & 15u) == 0 && ((uintptr_t)ptr_src & 15u) == 0 && run && mw_gpu_enabled()) {
        if (run(ptr_dst, len_dst, ptr_src, len_src, arg_k_rgb, arg_k_a)) { mw_last = MW_TIER_GPU; return; }
    }
    mw_bloom_pack_cpu_blend_lerp_rgba_f32(ptr_dst, len_dst, ptr_src, len_src, arg_k_rgb, arg_k_a);
}

mw_dispatch_tier mw_bloom_pack_select_expand_tap13_row_f32(mw_dispatch_tier best) {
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
static void mw_run_expand_tap13_row_f32(mw_dispatch_tier best, float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out, float arg_k_rgb, float arg_k_a) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_FMA)) == (MW_AVX512 | MW_AVX2 | MW_FMA)) {
    extern void mw_bloom_expand_tap13_row_f32_avx512(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out, float arg_k_rgb, float arg_k_a);
    mw_bloom_expand_tap13_row_f32_avx512(ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y_out, arg_k_rgb, arg_k_a);
    mw_last = MW_TIER_AVX512;
    return;
    }
    if ((caps & (MW_AVX2 | MW_FMA)) == (MW_AVX2 | MW_FMA)) {
    extern void mw_bloom_expand_tap13_row_f32_avx2(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out, float arg_k_rgb, float arg_k_a);
    mw_bloom_expand_tap13_row_f32_avx2(ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y_out, arg_k_rgb, arg_k_a);
    mw_last = MW_TIER_AVX2;
    return;
    }
    if (best == MW_TIER_SCALAR) {
    extern void mw_bloom_expand_tap13_row_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out, float arg_k_rgb, float arg_k_a);
    mw_bloom_expand_tap13_row_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y_out, arg_k_rgb, arg_k_a);
    mw_last = MW_TIER_SCALAR;
    return;
    }
    extern void mw_bloom_expand_tap13_row_f32_base(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out, float arg_k_rgb, float arg_k_a);
    mw_bloom_expand_tap13_row_f32_base(ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y_out, arg_k_rgb, arg_k_a);
    mw_last = MW_TIER_BASE;
    return;
#else
    extern void mw_bloom_expand_tap13_row_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out, float arg_k_rgb, float arg_k_a);
    mw_bloom_expand_tap13_row_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y_out, arg_k_rgb, arg_k_a);
    mw_last = MW_TIER_SCALAR;
    return;
#endif
}
void mw_bloom_pack_capped_expand_tap13_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out, float arg_k_rgb, float arg_k_a, mw_dispatch_tier best) {
    mw_run_expand_tap13_row_f32(best, ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y_out, arg_k_rgb, arg_k_a);
}
void mw_bloom_pack_cpu_expand_tap13_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out, float arg_k_rgb, float arg_k_a) {
    mw_run_expand_tap13_row_f32(mw_env_tier(), ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y_out, arg_k_rgb, arg_k_a);
}
void mw_bloom_pack_auto_expand_tap13_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out, float arg_k_rgb, float arg_k_a) {
    mw_bloom_pack_cpu_expand_tap13_row_f32(ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y_out, arg_k_rgb, arg_k_a);
}

mw_dispatch_tier mw_bloom_pack_select_psf_h_b8_row_f32(mw_dispatch_tier best) {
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
static void mw_run_psf_h_b8_row_f32(mw_dispatch_tier best, float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_px_lo, uint64_t arg_px_hi) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_FMA)) == (MW_AVX512 | MW_AVX2 | MW_FMA)) {
    extern void mw_bloom_psf_h_b8_row_f32_avx512(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_px_lo, uint64_t arg_px_hi);
    mw_bloom_psf_h_b8_row_f32_avx512(ptr_dst, len_dst, ptr_src, len_src, arg_px_lo, arg_px_hi);
    mw_last = MW_TIER_AVX512;
    return;
    }
    if ((caps & (MW_AVX2 | MW_FMA)) == (MW_AVX2 | MW_FMA)) {
    extern void mw_bloom_psf_h_b8_row_f32_avx2(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_px_lo, uint64_t arg_px_hi);
    mw_bloom_psf_h_b8_row_f32_avx2(ptr_dst, len_dst, ptr_src, len_src, arg_px_lo, arg_px_hi);
    mw_last = MW_TIER_AVX2;
    return;
    }
    if (best == MW_TIER_SCALAR) {
    extern void mw_bloom_psf_h_b8_row_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_px_lo, uint64_t arg_px_hi);
    mw_bloom_psf_h_b8_row_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, arg_px_lo, arg_px_hi);
    mw_last = MW_TIER_SCALAR;
    return;
    }
    extern void mw_bloom_psf_h_b8_row_f32_base(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_px_lo, uint64_t arg_px_hi);
    mw_bloom_psf_h_b8_row_f32_base(ptr_dst, len_dst, ptr_src, len_src, arg_px_lo, arg_px_hi);
    mw_last = MW_TIER_BASE;
    return;
#else
    extern void mw_bloom_psf_h_b8_row_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_px_lo, uint64_t arg_px_hi);
    mw_bloom_psf_h_b8_row_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, arg_px_lo, arg_px_hi);
    mw_last = MW_TIER_SCALAR;
    return;
#endif
}
void mw_bloom_pack_capped_psf_h_b8_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_px_lo, uint64_t arg_px_hi, mw_dispatch_tier best) {
    mw_run_psf_h_b8_row_f32(best, ptr_dst, len_dst, ptr_src, len_src, arg_px_lo, arg_px_hi);
}
void mw_bloom_pack_cpu_psf_h_b8_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_px_lo, uint64_t arg_px_hi) {
    mw_run_psf_h_b8_row_f32(mw_env_tier(), ptr_dst, len_dst, ptr_src, len_src, arg_px_lo, arg_px_hi);
}
void mw_bloom_pack_auto_psf_h_b8_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_px_lo, uint64_t arg_px_hi) {
    mw_bloom_pack_cpu_psf_h_b8_row_f32(ptr_dst, len_dst, ptr_src, len_src, arg_px_lo, arg_px_hi);
}

mw_dispatch_tier mw_bloom_pack_select_psf_reduce_v_b9_row_f32(mw_dispatch_tier best) {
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
static void mw_run_psf_reduce_v_b9_row_f32(mw_dispatch_tier best, float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_FMA)) == (MW_AVX512 | MW_AVX2 | MW_FMA)) {
    extern void mw_bloom_psf_reduce_v_b9_row_f32_avx512(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out);
    mw_bloom_psf_reduce_v_b9_row_f32_avx512(ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y_out);
    mw_last = MW_TIER_AVX512;
    return;
    }
    if ((caps & (MW_AVX2 | MW_FMA)) == (MW_AVX2 | MW_FMA)) {
    extern void mw_bloom_psf_reduce_v_b9_row_f32_avx2(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out);
    mw_bloom_psf_reduce_v_b9_row_f32_avx2(ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y_out);
    mw_last = MW_TIER_AVX2;
    return;
    }
    if (best == MW_TIER_SCALAR) {
    extern void mw_bloom_psf_reduce_v_b9_row_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out);
    mw_bloom_psf_reduce_v_b9_row_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y_out);
    mw_last = MW_TIER_SCALAR;
    return;
    }
    extern void mw_bloom_psf_reduce_v_b9_row_f32_base(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out);
    mw_bloom_psf_reduce_v_b9_row_f32_base(ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y_out);
    mw_last = MW_TIER_BASE;
    return;
#else
    extern void mw_bloom_psf_reduce_v_b9_row_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out);
    mw_bloom_psf_reduce_v_b9_row_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y_out);
    mw_last = MW_TIER_SCALAR;
    return;
#endif
}
void mw_bloom_pack_capped_psf_reduce_v_b9_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out, mw_dispatch_tier best) {
    mw_run_psf_reduce_v_b9_row_f32(best, ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y_out);
}
void mw_bloom_pack_cpu_psf_reduce_v_b9_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out) {
    mw_run_psf_reduce_v_b9_row_f32(mw_env_tier(), ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y_out);
}
void mw_bloom_pack_auto_psf_reduce_v_b9_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out) {
    mw_bloom_pack_cpu_psf_reduce_v_b9_row_f32(ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y_out);
}

mw_dispatch_tier mw_bloom_pack_select_psf_v_b8_row_f32(mw_dispatch_tier best) {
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
static void mw_run_psf_v_b8_row_f32(mw_dispatch_tier best, float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_FMA)) == (MW_AVX512 | MW_AVX2 | MW_FMA)) {
    extern void mw_bloom_psf_v_b8_row_f32_avx512(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y);
    mw_bloom_psf_v_b8_row_f32_avx512(ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y);
    mw_last = MW_TIER_AVX512;
    return;
    }
    if ((caps & (MW_AVX2 | MW_FMA)) == (MW_AVX2 | MW_FMA)) {
    extern void mw_bloom_psf_v_b8_row_f32_avx2(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y);
    mw_bloom_psf_v_b8_row_f32_avx2(ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y);
    mw_last = MW_TIER_AVX2;
    return;
    }
    if (best == MW_TIER_SCALAR) {
    extern void mw_bloom_psf_v_b8_row_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y);
    mw_bloom_psf_v_b8_row_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y);
    mw_last = MW_TIER_SCALAR;
    return;
    }
    extern void mw_bloom_psf_v_b8_row_f32_base(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y);
    mw_bloom_psf_v_b8_row_f32_base(ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y);
    mw_last = MW_TIER_BASE;
    return;
#else
    extern void mw_bloom_psf_v_b8_row_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y);
    mw_bloom_psf_v_b8_row_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y);
    mw_last = MW_TIER_SCALAR;
    return;
#endif
}
void mw_bloom_pack_capped_psf_v_b8_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y, mw_dispatch_tier best) {
    mw_run_psf_v_b8_row_f32(best, ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y);
}
void mw_bloom_pack_cpu_psf_v_b8_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y) {
    mw_run_psf_v_b8_row_f32(mw_env_tier(), ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y);
}
void mw_bloom_pack_auto_psf_v_b8_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y) {
    mw_bloom_pack_cpu_psf_v_b8_row_f32(ptr_dst, len_dst, ptr_src, len_src, arg_row_floats, arg_y);
}

#if (defined(__GNUC__) || defined(__clang__)) && (defined(__x86_64__) || defined(_M_X64))
extern const uint64_t __mw_abi_mw_bloom_blend_lerp_rgba_f32_avx512_0aba599850ec27db;
extern const uint64_t __mw_abi_mw_bloom_blend_lerp_rgba_f32_avx2_60b95424a2842442;
extern const uint64_t __mw_abi_mw_bloom_blend_lerp_rgba_f32_base_0041a7768f52dc5c;
extern const uint64_t __mw_abi_mw_bloom_expand_tap13_row_f32_avx512_ca3038154a5585d6;
extern const uint64_t __mw_abi_mw_bloom_expand_tap13_row_f32_avx2_240c52a7bd9e1a8b;
extern const uint64_t __mw_abi_mw_bloom_expand_tap13_row_f32_base_53eb6c48b953d7a9;
extern const uint64_t __mw_abi_mw_bloom_psf_h_b8_row_f32_avx512_21f4531ff1168ab9;
extern const uint64_t __mw_abi_mw_bloom_psf_h_b8_row_f32_avx2_e590f6f84999bbd6;
extern const uint64_t __mw_abi_mw_bloom_psf_h_b8_row_f32_base_1c41bf01cc8898a9;
extern const uint64_t __mw_abi_mw_bloom_psf_reduce_v_b9_row_f32_avx512_f302337250745448;
extern const uint64_t __mw_abi_mw_bloom_psf_reduce_v_b9_row_f32_avx2_a860dae905bf6150;
extern const uint64_t __mw_abi_mw_bloom_psf_reduce_v_b9_row_f32_base_02e07f15581edf8c;
extern const uint64_t __mw_abi_mw_bloom_psf_v_b8_row_f32_avx512_a1112556b6eb8be0;
extern const uint64_t __mw_abi_mw_bloom_psf_v_b8_row_f32_avx2_ca5e75c9e7d1cf0f;
extern const uint64_t __mw_abi_mw_bloom_psf_v_b8_row_f32_base_d2163ce7e913c180;
#if defined(__has_attribute)
#if __has_attribute(retain)
__attribute__((retain))
#endif
#endif
static const uint64_t *const mw_abi_refs_bloom_pack[] __attribute__((used)) = {
    &__mw_abi_mw_bloom_blend_lerp_rgba_f32_avx512_0aba599850ec27db,
    &__mw_abi_mw_bloom_blend_lerp_rgba_f32_avx2_60b95424a2842442,
    &__mw_abi_mw_bloom_blend_lerp_rgba_f32_base_0041a7768f52dc5c,
    &__mw_abi_mw_bloom_expand_tap13_row_f32_avx512_ca3038154a5585d6,
    &__mw_abi_mw_bloom_expand_tap13_row_f32_avx2_240c52a7bd9e1a8b,
    &__mw_abi_mw_bloom_expand_tap13_row_f32_base_53eb6c48b953d7a9,
    &__mw_abi_mw_bloom_psf_h_b8_row_f32_avx512_21f4531ff1168ab9,
    &__mw_abi_mw_bloom_psf_h_b8_row_f32_avx2_e590f6f84999bbd6,
    &__mw_abi_mw_bloom_psf_h_b8_row_f32_base_1c41bf01cc8898a9,
    &__mw_abi_mw_bloom_psf_reduce_v_b9_row_f32_avx512_f302337250745448,
    &__mw_abi_mw_bloom_psf_reduce_v_b9_row_f32_avx2_a860dae905bf6150,
    &__mw_abi_mw_bloom_psf_reduce_v_b9_row_f32_base_02e07f15581edf8c,
    &__mw_abi_mw_bloom_psf_v_b8_row_f32_avx512_a1112556b6eb8be0,
    &__mw_abi_mw_bloom_psf_v_b8_row_f32_avx2_ca5e75c9e7d1cf0f,
    &__mw_abi_mw_bloom_psf_v_b8_row_f32_base_d2163ce7e913c180,
};
#endif
