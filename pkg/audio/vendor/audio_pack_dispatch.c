#include "audio_pack.h"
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
mw_dispatch_tier mw_audio_pack_active_tier(void) { return mw_last; }
mw_dispatch_tier mw_audio_pack_tier_cap(void) { return mw_env_tier(); }
const char *mw_audio_pack_tier_name(void) {
    static const char *const names[] = {"none", "gpu", "avx512", "avx2", "base", "neon", "wasm32", "scalar"};
    return names[mw_last];
}

mw_dispatch_tier mw_audio_pack_select_clip_f32(mw_dispatch_tier best) {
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
static void mw_run_clip_f32(mw_dispatch_tier best, float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_lo, float arg_hi) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_FMA)) == (MW_AVX512 | MW_AVX2 | MW_FMA)) {
    extern void mw_audio_clip_f32_avx512(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_lo, float arg_hi);
    mw_audio_clip_f32_avx512(ptr_dst, len_dst, ptr_src, len_src, arg_lo, arg_hi);
    mw_last = MW_TIER_AVX512;
    return;
    }
    if ((caps & (MW_AVX2 | MW_FMA)) == (MW_AVX2 | MW_FMA)) {
    extern void mw_audio_clip_f32_avx2(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_lo, float arg_hi);
    mw_audio_clip_f32_avx2(ptr_dst, len_dst, ptr_src, len_src, arg_lo, arg_hi);
    mw_last = MW_TIER_AVX2;
    return;
    }
    if (best == MW_TIER_SCALAR) {
    extern void mw_audio_clip_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_lo, float arg_hi);
    mw_audio_clip_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, arg_lo, arg_hi);
    mw_last = MW_TIER_SCALAR;
    return;
    }
    extern void mw_audio_clip_f32_base(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_lo, float arg_hi);
    mw_audio_clip_f32_base(ptr_dst, len_dst, ptr_src, len_src, arg_lo, arg_hi);
    mw_last = MW_TIER_BASE;
    return;
#else
    extern void mw_audio_clip_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_lo, float arg_hi);
    mw_audio_clip_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, arg_lo, arg_hi);
    mw_last = MW_TIER_SCALAR;
    return;
#endif
}
void mw_audio_pack_capped_clip_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_lo, float arg_hi, mw_dispatch_tier best) {
    mw_run_clip_f32(best, ptr_dst, len_dst, ptr_src, len_src, arg_lo, arg_hi);
}
void mw_audio_pack_cpu_clip_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_lo, float arg_hi) {
    mw_run_clip_f32(mw_env_tier(), ptr_dst, len_dst, ptr_src, len_src, arg_lo, arg_hi);
}

static _Atomic(mw_audio_pack_gpu_clip_f32_fn) mw_audio_pack_gpu_clip_f32;
void mw_audio_pack_gpu_clip_f32_register(mw_audio_pack_gpu_clip_f32_fn fn) { atomic_store(&mw_audio_pack_gpu_clip_f32, fn); }
void mw_audio_pack_auto_clip_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_lo, float arg_hi) {
    mw_audio_pack_gpu_clip_f32_fn run = atomic_load(&mw_audio_pack_gpu_clip_f32);
    if (run && mw_gpu_enabled()) {
        if (run(ptr_dst, len_dst, ptr_src, len_src, arg_lo, arg_hi)) { mw_last = MW_TIER_GPU; return; }
    }
    mw_audio_pack_cpu_clip_f32(ptr_dst, len_dst, ptr_src, len_src, arg_lo, arg_hi);
}

mw_dispatch_tier mw_audio_pack_select_fir_convolve_f32(mw_dispatch_tier best) {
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
static void mw_run_fir_convolve_f32(mw_dispatch_tier best, float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_ir, size_t len_ir) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_FMA)) == (MW_AVX512 | MW_AVX2 | MW_FMA)) {
    extern void mw_audio_fir_convolve_f32_avx512(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_ir, size_t len_ir);
    mw_audio_fir_convolve_f32_avx512(ptr_dst, len_dst, ptr_src, len_src, ptr_ir, len_ir);
    mw_last = MW_TIER_AVX512;
    return;
    }
    if ((caps & (MW_AVX2 | MW_FMA)) == (MW_AVX2 | MW_FMA)) {
    extern void mw_audio_fir_convolve_f32_avx2(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_ir, size_t len_ir);
    mw_audio_fir_convolve_f32_avx2(ptr_dst, len_dst, ptr_src, len_src, ptr_ir, len_ir);
    mw_last = MW_TIER_AVX2;
    return;
    }
    if (best == MW_TIER_SCALAR) {
    extern void mw_audio_fir_convolve_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_ir, size_t len_ir);
    mw_audio_fir_convolve_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, ptr_ir, len_ir);
    mw_last = MW_TIER_SCALAR;
    return;
    }
    extern void mw_audio_fir_convolve_f32_base(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_ir, size_t len_ir);
    mw_audio_fir_convolve_f32_base(ptr_dst, len_dst, ptr_src, len_src, ptr_ir, len_ir);
    mw_last = MW_TIER_BASE;
    return;
#else
    extern void mw_audio_fir_convolve_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_ir, size_t len_ir);
    mw_audio_fir_convolve_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, ptr_ir, len_ir);
    mw_last = MW_TIER_SCALAR;
    return;
#endif
}
void mw_audio_pack_capped_fir_convolve_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_ir, size_t len_ir, mw_dispatch_tier best) {
    mw_run_fir_convolve_f32(best, ptr_dst, len_dst, ptr_src, len_src, ptr_ir, len_ir);
}
void mw_audio_pack_cpu_fir_convolve_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_ir, size_t len_ir) {
    mw_run_fir_convolve_f32(mw_env_tier(), ptr_dst, len_dst, ptr_src, len_src, ptr_ir, len_ir);
}

static _Atomic(mw_audio_pack_gpu_fir_convolve_f32_fn) mw_audio_pack_gpu_fir_convolve_f32;
void mw_audio_pack_gpu_fir_convolve_f32_register(mw_audio_pack_gpu_fir_convolve_f32_fn fn) { atomic_store(&mw_audio_pack_gpu_fir_convolve_f32, fn); }
void mw_audio_pack_auto_fir_convolve_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_ir, size_t len_ir) {
    mw_audio_pack_gpu_fir_convolve_f32_fn run = atomic_load(&mw_audio_pack_gpu_fir_convolve_f32);
    if (run && mw_gpu_enabled()) {
        if (run(ptr_dst, len_dst, ptr_src, len_src, ptr_ir, len_ir)) { mw_last = MW_TIER_GPU; return; }
    }
    mw_audio_pack_cpu_fir_convolve_f32(ptr_dst, len_dst, ptr_src, len_src, ptr_ir, len_ir);
}

mw_dispatch_tier mw_audio_pack_select_mix_ducked_f32(mw_dispatch_tier best) {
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
static void mw_run_mix_ducked_f32(mw_dispatch_tier best, float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_env, size_t len_env, float arg_gain) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_FMA)) == (MW_AVX512 | MW_AVX2 | MW_FMA)) {
    extern void mw_audio_mix_ducked_f32_avx512(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_env, size_t len_env, float arg_gain);
    mw_audio_mix_ducked_f32_avx512(ptr_dst, len_dst, ptr_src, len_src, ptr_env, len_env, arg_gain);
    mw_last = MW_TIER_AVX512;
    return;
    }
    if ((caps & (MW_AVX2 | MW_FMA)) == (MW_AVX2 | MW_FMA)) {
    extern void mw_audio_mix_ducked_f32_avx2(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_env, size_t len_env, float arg_gain);
    mw_audio_mix_ducked_f32_avx2(ptr_dst, len_dst, ptr_src, len_src, ptr_env, len_env, arg_gain);
    mw_last = MW_TIER_AVX2;
    return;
    }
    if (best == MW_TIER_SCALAR) {
    extern void mw_audio_mix_ducked_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_env, size_t len_env, float arg_gain);
    mw_audio_mix_ducked_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, ptr_env, len_env, arg_gain);
    mw_last = MW_TIER_SCALAR;
    return;
    }
    extern void mw_audio_mix_ducked_f32_base(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_env, size_t len_env, float arg_gain);
    mw_audio_mix_ducked_f32_base(ptr_dst, len_dst, ptr_src, len_src, ptr_env, len_env, arg_gain);
    mw_last = MW_TIER_BASE;
    return;
#else
    extern void mw_audio_mix_ducked_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_env, size_t len_env, float arg_gain);
    mw_audio_mix_ducked_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, ptr_env, len_env, arg_gain);
    mw_last = MW_TIER_SCALAR;
    return;
#endif
}
void mw_audio_pack_capped_mix_ducked_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_env, size_t len_env, float arg_gain, mw_dispatch_tier best) {
    mw_run_mix_ducked_f32(best, ptr_dst, len_dst, ptr_src, len_src, ptr_env, len_env, arg_gain);
}
void mw_audio_pack_cpu_mix_ducked_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_env, size_t len_env, float arg_gain) {
    mw_run_mix_ducked_f32(mw_env_tier(), ptr_dst, len_dst, ptr_src, len_src, ptr_env, len_env, arg_gain);
}

static _Atomic(mw_audio_pack_gpu_mix_ducked_f32_fn) mw_audio_pack_gpu_mix_ducked_f32;
void mw_audio_pack_gpu_mix_ducked_f32_register(mw_audio_pack_gpu_mix_ducked_f32_fn fn) { atomic_store(&mw_audio_pack_gpu_mix_ducked_f32, fn); }
void mw_audio_pack_auto_mix_ducked_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_env, size_t len_env, float arg_gain) {
    mw_audio_pack_gpu_mix_ducked_f32_fn run = atomic_load(&mw_audio_pack_gpu_mix_ducked_f32);
    if (((uintptr_t)ptr_dst & 15u) == 0 && ((uintptr_t)ptr_src & 15u) == 0 && ((uintptr_t)ptr_env & 15u) == 0 && run && mw_gpu_enabled()) {
        if (run(ptr_dst, len_dst, ptr_src, len_src, ptr_env, len_env, arg_gain)) { mw_last = MW_TIER_GPU; return; }
    }
    mw_audio_pack_cpu_mix_ducked_f32(ptr_dst, len_dst, ptr_src, len_src, ptr_env, len_env, arg_gain);
}

mw_dispatch_tier mw_audio_pack_select_mix_scaled_f32(mw_dispatch_tier best) {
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
static void mw_run_mix_scaled_f32(mw_dispatch_tier best, float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_gain) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_FMA)) == (MW_AVX512 | MW_AVX2 | MW_FMA)) {
    extern void mw_audio_mix_scaled_f32_avx512(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_gain);
    mw_audio_mix_scaled_f32_avx512(ptr_dst, len_dst, ptr_src, len_src, arg_gain);
    mw_last = MW_TIER_AVX512;
    return;
    }
    if ((caps & (MW_AVX2 | MW_FMA)) == (MW_AVX2 | MW_FMA)) {
    extern void mw_audio_mix_scaled_f32_avx2(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_gain);
    mw_audio_mix_scaled_f32_avx2(ptr_dst, len_dst, ptr_src, len_src, arg_gain);
    mw_last = MW_TIER_AVX2;
    return;
    }
    if (best == MW_TIER_SCALAR) {
    extern void mw_audio_mix_scaled_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_gain);
    mw_audio_mix_scaled_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, arg_gain);
    mw_last = MW_TIER_SCALAR;
    return;
    }
    extern void mw_audio_mix_scaled_f32_base(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_gain);
    mw_audio_mix_scaled_f32_base(ptr_dst, len_dst, ptr_src, len_src, arg_gain);
    mw_last = MW_TIER_BASE;
    return;
#else
    extern void mw_audio_mix_scaled_f32_scalar(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_gain);
    mw_audio_mix_scaled_f32_scalar(ptr_dst, len_dst, ptr_src, len_src, arg_gain);
    mw_last = MW_TIER_SCALAR;
    return;
#endif
}
void mw_audio_pack_capped_mix_scaled_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_gain, mw_dispatch_tier best) {
    mw_run_mix_scaled_f32(best, ptr_dst, len_dst, ptr_src, len_src, arg_gain);
}
void mw_audio_pack_cpu_mix_scaled_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_gain) {
    mw_run_mix_scaled_f32(mw_env_tier(), ptr_dst, len_dst, ptr_src, len_src, arg_gain);
}

static _Atomic(mw_audio_pack_gpu_mix_scaled_f32_fn) mw_audio_pack_gpu_mix_scaled_f32;
void mw_audio_pack_gpu_mix_scaled_f32_register(mw_audio_pack_gpu_mix_scaled_f32_fn fn) { atomic_store(&mw_audio_pack_gpu_mix_scaled_f32, fn); }
void mw_audio_pack_auto_mix_scaled_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_gain) {
    mw_audio_pack_gpu_mix_scaled_f32_fn run = atomic_load(&mw_audio_pack_gpu_mix_scaled_f32);
    if (((uintptr_t)ptr_dst & 15u) == 0 && ((uintptr_t)ptr_src & 15u) == 0 && run && mw_gpu_enabled()) {
        if (run(ptr_dst, len_dst, ptr_src, len_src, arg_gain)) { mw_last = MW_TIER_GPU; return; }
    }
    mw_audio_pack_cpu_mix_scaled_f32(ptr_dst, len_dst, ptr_src, len_src, arg_gain);
}

mw_dispatch_tier mw_audio_pack_select_rms_sum_sq_f32(mw_dispatch_tier best) {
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
static float mw_run_rms_sum_sq_f32(mw_dispatch_tier best, const float *ptr_src, size_t len_src) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_FMA)) == (MW_AVX512 | MW_AVX2 | MW_FMA)) {
    extern float mw_audio_rms_sum_sq_f32_avx512(const float *ptr_src, size_t len_src);
    float result = mw_audio_rms_sum_sq_f32_avx512(ptr_src, len_src);
    mw_last = MW_TIER_AVX512;
    return result;
    }
    if ((caps & (MW_AVX2 | MW_FMA)) == (MW_AVX2 | MW_FMA)) {
    extern float mw_audio_rms_sum_sq_f32_avx2(const float *ptr_src, size_t len_src);
    float result = mw_audio_rms_sum_sq_f32_avx2(ptr_src, len_src);
    mw_last = MW_TIER_AVX2;
    return result;
    }
    if (best == MW_TIER_SCALAR) {
    extern float mw_audio_rms_sum_sq_f32_scalar(const float *ptr_src, size_t len_src);
    float result = mw_audio_rms_sum_sq_f32_scalar(ptr_src, len_src);
    mw_last = MW_TIER_SCALAR;
    return result;
    }
    extern float mw_audio_rms_sum_sq_f32_base(const float *ptr_src, size_t len_src);
    float result = mw_audio_rms_sum_sq_f32_base(ptr_src, len_src);
    mw_last = MW_TIER_BASE;
    return result;
#else
    extern float mw_audio_rms_sum_sq_f32_scalar(const float *ptr_src, size_t len_src);
    float result = mw_audio_rms_sum_sq_f32_scalar(ptr_src, len_src);
    mw_last = MW_TIER_SCALAR;
    return result;
#endif
}
float mw_audio_pack_capped_rms_sum_sq_f32(const float *ptr_src, size_t len_src, mw_dispatch_tier best) {
    return mw_run_rms_sum_sq_f32(best, ptr_src, len_src);
}
float mw_audio_pack_cpu_rms_sum_sq_f32(const float *ptr_src, size_t len_src) {
    return mw_run_rms_sum_sq_f32(mw_env_tier(), ptr_src, len_src);
}

static _Atomic(mw_audio_pack_gpu_rms_sum_sq_f32_fn) mw_audio_pack_gpu_rms_sum_sq_f32;
void mw_audio_pack_gpu_rms_sum_sq_f32_register(mw_audio_pack_gpu_rms_sum_sq_f32_fn fn) { atomic_store(&mw_audio_pack_gpu_rms_sum_sq_f32, fn); }
float mw_audio_pack_auto_rms_sum_sq_f32(const float *ptr_src, size_t len_src) {
    mw_audio_pack_gpu_rms_sum_sq_f32_fn run = atomic_load(&mw_audio_pack_gpu_rms_sum_sq_f32);
    if (((uintptr_t)ptr_src & 15u) == 0 && run && mw_gpu_enabled()) {
        float result;
        if (run(ptr_src, len_src, &result)) { mw_last = MW_TIER_GPU; return result; }
    }
    return mw_audio_pack_cpu_rms_sum_sq_f32(ptr_src, len_src);
}

#if (defined(__GNUC__) || defined(__clang__)) && (defined(__x86_64__) || defined(_M_X64))
extern const uint64_t __mw_abi_mw_audio_clip_f32_avx512_efc280b8c3d97a89;
extern const uint64_t __mw_abi_mw_audio_clip_f32_avx2_d95e9f3092c09e3a;
extern const uint64_t __mw_abi_mw_audio_clip_f32_base_9746acd2e0e2334a;
extern const uint64_t __mw_abi_mw_audio_fir_convolve_f32_avx512_408e298cd91760ed;
extern const uint64_t __mw_abi_mw_audio_fir_convolve_f32_avx2_d448a568d6107748;
extern const uint64_t __mw_abi_mw_audio_fir_convolve_f32_base_2ba5b8ff07de4a38;
extern const uint64_t __mw_abi_mw_audio_mix_ducked_f32_avx512_ca4a4b5c64184a7a;
extern const uint64_t __mw_abi_mw_audio_mix_ducked_f32_avx2_0e844d0400d594ae;
extern const uint64_t __mw_abi_mw_audio_mix_ducked_f32_base_c7d79c380712907c;
extern const uint64_t __mw_abi_mw_audio_mix_scaled_f32_avx512_658fd7d1774eb048;
extern const uint64_t __mw_abi_mw_audio_mix_scaled_f32_avx2_873858d2f725dcdc;
extern const uint64_t __mw_abi_mw_audio_mix_scaled_f32_base_bd8a180e8171a81b;
extern const uint64_t __mw_abi_mw_audio_rms_sum_sq_f32_avx512_0e70e5c0b9e517ec;
extern const uint64_t __mw_abi_mw_audio_rms_sum_sq_f32_avx2_2b0700233e63a17a;
extern const uint64_t __mw_abi_mw_audio_rms_sum_sq_f32_base_144ae6a4d4f905fb;
#if defined(__has_attribute)
#if __has_attribute(retain)
__attribute__((retain))
#endif
#endif
static const uint64_t *const mw_abi_refs_audio_pack[] __attribute__((used)) = {
    &__mw_abi_mw_audio_clip_f32_avx512_efc280b8c3d97a89,
    &__mw_abi_mw_audio_clip_f32_avx2_d95e9f3092c09e3a,
    &__mw_abi_mw_audio_clip_f32_base_9746acd2e0e2334a,
    &__mw_abi_mw_audio_fir_convolve_f32_avx512_408e298cd91760ed,
    &__mw_abi_mw_audio_fir_convolve_f32_avx2_d448a568d6107748,
    &__mw_abi_mw_audio_fir_convolve_f32_base_2ba5b8ff07de4a38,
    &__mw_abi_mw_audio_mix_ducked_f32_avx512_ca4a4b5c64184a7a,
    &__mw_abi_mw_audio_mix_ducked_f32_avx2_0e844d0400d594ae,
    &__mw_abi_mw_audio_mix_ducked_f32_base_c7d79c380712907c,
    &__mw_abi_mw_audio_mix_scaled_f32_avx512_658fd7d1774eb048,
    &__mw_abi_mw_audio_mix_scaled_f32_avx2_873858d2f725dcdc,
    &__mw_abi_mw_audio_mix_scaled_f32_base_bd8a180e8171a81b,
    &__mw_abi_mw_audio_rms_sum_sq_f32_avx512_0e70e5c0b9e517ec,
    &__mw_abi_mw_audio_rms_sum_sq_f32_avx2_2b0700233e63a17a,
    &__mw_abi_mw_audio_rms_sum_sq_f32_base_144ae6a4d4f905fb,
};
#endif
