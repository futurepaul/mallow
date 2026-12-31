#include "search_pack.h"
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
mw_dispatch_tier mw_search_pack_active_tier(void) { return mw_last; }
mw_dispatch_tier mw_search_pack_tier_cap(void) { return mw_env_tier(); }
const char *mw_search_pack_tier_name(void) {
    static const char *const names[] = {"none", "gpu", "avx512", "avx2", "base", "neon", "wasm32", "scalar"};
    return names[mw_last];
}

mw_dispatch_tier mw_search_pack_select_count_byte_u8(mw_dispatch_tier best) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_POPCNT)) == (MW_AVX512 | MW_AVX2 | MW_POPCNT)) {
    return MW_TIER_AVX512;
    }
    if ((caps & (MW_AVX2 | MW_POPCNT)) == (MW_AVX2 | MW_POPCNT)) {
    return MW_TIER_AVX2;
    }
    if (best == MW_TIER_SCALAR) {
    return MW_TIER_SCALAR;
    }
    return MW_TIER_BASE;
#elif defined(__aarch64__) || defined(_M_ARM64)
    if (best == MW_TIER_SCALAR) {
    return MW_TIER_SCALAR;
    }
    return MW_TIER_NEON;
#else
    return MW_TIER_SCALAR;
#endif
}
static uint64_t mw_run_count_byte_u8(mw_dispatch_tier best, const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_POPCNT)) == (MW_AVX512 | MW_AVX2 | MW_POPCNT)) {
    extern uint64_t mw_count_byte_u8_avx512(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle);
    uint64_t result = mw_count_byte_u8_avx512(ptr_hay, len_hay, arg_needle);
    mw_last = MW_TIER_AVX512;
    return result;
    }
    if ((caps & (MW_AVX2 | MW_POPCNT)) == (MW_AVX2 | MW_POPCNT)) {
    extern uint64_t mw_count_byte_u8_avx2(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle);
    uint64_t result = mw_count_byte_u8_avx2(ptr_hay, len_hay, arg_needle);
    mw_last = MW_TIER_AVX2;
    return result;
    }
    if (best == MW_TIER_SCALAR) {
    extern uint64_t mw_count_byte_u8_scalar(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle);
    uint64_t result = mw_count_byte_u8_scalar(ptr_hay, len_hay, arg_needle);
    mw_last = MW_TIER_SCALAR;
    return result;
    }
    extern uint64_t mw_count_byte_u8_base(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle);
    uint64_t result = mw_count_byte_u8_base(ptr_hay, len_hay, arg_needle);
    mw_last = MW_TIER_BASE;
    return result;
#elif defined(__aarch64__) || defined(_M_ARM64)
    if (best == MW_TIER_SCALAR) {
    extern uint64_t mw_count_byte_u8_scalar(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle);
    uint64_t result = mw_count_byte_u8_scalar(ptr_hay, len_hay, arg_needle);
    mw_last = MW_TIER_SCALAR;
    return result;
    }
    extern uint64_t mw_count_byte_u8_arm64(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle);
    uint64_t result = mw_count_byte_u8_arm64(ptr_hay, len_hay, arg_needle);
    mw_last = MW_TIER_NEON;
    return result;
#else
    extern uint64_t mw_count_byte_u8_scalar(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle);
    uint64_t result = mw_count_byte_u8_scalar(ptr_hay, len_hay, arg_needle);
    mw_last = MW_TIER_SCALAR;
    return result;
#endif
}
uint64_t mw_search_pack_capped_count_byte_u8(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle, mw_dispatch_tier best) {
    return mw_run_count_byte_u8(best, ptr_hay, len_hay, arg_needle);
}
uint64_t mw_search_pack_cpu_count_byte_u8(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle) {
    return mw_run_count_byte_u8(mw_env_tier(), ptr_hay, len_hay, arg_needle);
}

static _Atomic(mw_search_pack_gpu_count_byte_u8_fn) mw_search_pack_gpu_count_byte_u8;
void mw_search_pack_gpu_count_byte_u8_register(mw_search_pack_gpu_count_byte_u8_fn fn) { atomic_store(&mw_search_pack_gpu_count_byte_u8, fn); }
uint64_t mw_search_pack_auto_count_byte_u8(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle) {
    mw_search_pack_gpu_count_byte_u8_fn run = atomic_load(&mw_search_pack_gpu_count_byte_u8);
    if (((uintptr_t)ptr_hay & 15u) == 0 && run && mw_gpu_enabled()) {
        uint64_t result;
        if (run(ptr_hay, len_hay, arg_needle, &result)) { mw_last = MW_TIER_GPU; return result; }
    }
    return mw_search_pack_cpu_count_byte_u8(ptr_hay, len_hay, arg_needle);
}

mw_dispatch_tier mw_search_pack_select_count_matching_lines_u8(mw_dispatch_tier best) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_POPCNT | MW_BMI1)) == (MW_AVX512 | MW_AVX2 | MW_POPCNT | MW_BMI1)) {
    return MW_TIER_AVX512;
    }
    if ((caps & (MW_AVX2 | MW_POPCNT | MW_BMI1)) == (MW_AVX2 | MW_POPCNT | MW_BMI1)) {
    return MW_TIER_AVX2;
    }
    if (best == MW_TIER_SCALAR) {
    return MW_TIER_SCALAR;
    }
    return MW_TIER_BASE;
#elif defined(__aarch64__) || defined(_M_ARM64)
    if (best == MW_TIER_SCALAR) {
    return MW_TIER_SCALAR;
    }
    return MW_TIER_NEON;
#else
    return MW_TIER_SCALAR;
#endif
}
static uint64_t mw_run_count_matching_lines_u8(mw_dispatch_tier best, const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_POPCNT | MW_BMI1)) == (MW_AVX512 | MW_AVX2 | MW_POPCNT | MW_BMI1)) {
    extern uint64_t mw_count_matching_lines_u8_avx512(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
    uint64_t result = mw_count_matching_lines_u8_avx512(ptr_hay, len_hay, ptr_needle, len_needle);
    mw_last = MW_TIER_AVX512;
    return result;
    }
    if ((caps & (MW_AVX2 | MW_POPCNT | MW_BMI1)) == (MW_AVX2 | MW_POPCNT | MW_BMI1)) {
    extern uint64_t mw_count_matching_lines_u8_avx2(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
    uint64_t result = mw_count_matching_lines_u8_avx2(ptr_hay, len_hay, ptr_needle, len_needle);
    mw_last = MW_TIER_AVX2;
    return result;
    }
    if (best == MW_TIER_SCALAR) {
    extern uint64_t mw_count_matching_lines_u8_scalar(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
    uint64_t result = mw_count_matching_lines_u8_scalar(ptr_hay, len_hay, ptr_needle, len_needle);
    mw_last = MW_TIER_SCALAR;
    return result;
    }
    extern uint64_t mw_count_matching_lines_u8_base(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
    uint64_t result = mw_count_matching_lines_u8_base(ptr_hay, len_hay, ptr_needle, len_needle);
    mw_last = MW_TIER_BASE;
    return result;
#elif defined(__aarch64__) || defined(_M_ARM64)
    if (best == MW_TIER_SCALAR) {
    extern uint64_t mw_count_matching_lines_u8_scalar(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
    uint64_t result = mw_count_matching_lines_u8_scalar(ptr_hay, len_hay, ptr_needle, len_needle);
    mw_last = MW_TIER_SCALAR;
    return result;
    }
    extern uint64_t mw_count_matching_lines_u8_arm64(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
    uint64_t result = mw_count_matching_lines_u8_arm64(ptr_hay, len_hay, ptr_needle, len_needle);
    mw_last = MW_TIER_NEON;
    return result;
#else
    extern uint64_t mw_count_matching_lines_u8_scalar(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
    uint64_t result = mw_count_matching_lines_u8_scalar(ptr_hay, len_hay, ptr_needle, len_needle);
    mw_last = MW_TIER_SCALAR;
    return result;
#endif
}
uint64_t mw_search_pack_capped_count_matching_lines_u8(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle, mw_dispatch_tier best) {
    return mw_run_count_matching_lines_u8(best, ptr_hay, len_hay, ptr_needle, len_needle);
}
uint64_t mw_search_pack_cpu_count_matching_lines_u8(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle) {
    return mw_run_count_matching_lines_u8(mw_env_tier(), ptr_hay, len_hay, ptr_needle, len_needle);
}

static _Atomic(mw_search_pack_gpu_count_matching_lines_u8_fn) mw_search_pack_gpu_count_matching_lines_u8;
void mw_search_pack_gpu_count_matching_lines_u8_register(mw_search_pack_gpu_count_matching_lines_u8_fn fn) { atomic_store(&mw_search_pack_gpu_count_matching_lines_u8, fn); }
uint64_t mw_search_pack_auto_count_matching_lines_u8(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle) {
    mw_search_pack_gpu_count_matching_lines_u8_fn run = atomic_load(&mw_search_pack_gpu_count_matching_lines_u8);
    if (((uintptr_t)ptr_hay & 15u) == 0 && run && mw_gpu_enabled()) {
        uint64_t result;
        if (run(ptr_hay, len_hay, ptr_needle, len_needle, &result)) { mw_last = MW_TIER_GPU; return result; }
    }
    return mw_search_pack_cpu_count_matching_lines_u8(ptr_hay, len_hay, ptr_needle, len_needle);
}

mw_dispatch_tier mw_search_pack_select_find_literal_u8(mw_dispatch_tier best) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_BMI1)) == (MW_AVX512 | MW_AVX2 | MW_BMI1)) {
    return MW_TIER_AVX512;
    }
    if ((caps & (MW_AVX2 | MW_BMI1)) == (MW_AVX2 | MW_BMI1)) {
    return MW_TIER_AVX2;
    }
    if (best == MW_TIER_SCALAR) {
    return MW_TIER_SCALAR;
    }
    return MW_TIER_BASE;
#elif defined(__aarch64__) || defined(_M_ARM64)
    if (best == MW_TIER_SCALAR) {
    return MW_TIER_SCALAR;
    }
    return MW_TIER_NEON;
#else
    return MW_TIER_SCALAR;
#endif
}
static uint64_t mw_run_find_literal_u8(mw_dispatch_tier best, const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_BMI1)) == (MW_AVX512 | MW_AVX2 | MW_BMI1)) {
    extern uint64_t mw_find_literal_u8_avx512(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
    uint64_t result = mw_find_literal_u8_avx512(ptr_hay, len_hay, ptr_needle, len_needle);
    mw_last = MW_TIER_AVX512;
    return result;
    }
    if ((caps & (MW_AVX2 | MW_BMI1)) == (MW_AVX2 | MW_BMI1)) {
    extern uint64_t mw_find_literal_u8_avx2(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
    uint64_t result = mw_find_literal_u8_avx2(ptr_hay, len_hay, ptr_needle, len_needle);
    mw_last = MW_TIER_AVX2;
    return result;
    }
    if (best == MW_TIER_SCALAR) {
    extern uint64_t mw_find_literal_u8_scalar(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
    uint64_t result = mw_find_literal_u8_scalar(ptr_hay, len_hay, ptr_needle, len_needle);
    mw_last = MW_TIER_SCALAR;
    return result;
    }
    extern uint64_t mw_find_literal_u8_base(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
    uint64_t result = mw_find_literal_u8_base(ptr_hay, len_hay, ptr_needle, len_needle);
    mw_last = MW_TIER_BASE;
    return result;
#elif defined(__aarch64__) || defined(_M_ARM64)
    if (best == MW_TIER_SCALAR) {
    extern uint64_t mw_find_literal_u8_scalar(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
    uint64_t result = mw_find_literal_u8_scalar(ptr_hay, len_hay, ptr_needle, len_needle);
    mw_last = MW_TIER_SCALAR;
    return result;
    }
    extern uint64_t mw_find_literal_u8_arm64(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
    uint64_t result = mw_find_literal_u8_arm64(ptr_hay, len_hay, ptr_needle, len_needle);
    mw_last = MW_TIER_NEON;
    return result;
#else
    extern uint64_t mw_find_literal_u8_scalar(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
    uint64_t result = mw_find_literal_u8_scalar(ptr_hay, len_hay, ptr_needle, len_needle);
    mw_last = MW_TIER_SCALAR;
    return result;
#endif
}
uint64_t mw_search_pack_capped_find_literal_u8(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle, mw_dispatch_tier best) {
    return mw_run_find_literal_u8(best, ptr_hay, len_hay, ptr_needle, len_needle);
}
uint64_t mw_search_pack_cpu_find_literal_u8(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle) {
    return mw_run_find_literal_u8(mw_env_tier(), ptr_hay, len_hay, ptr_needle, len_needle);
}

static _Atomic(mw_search_pack_gpu_find_literal_u8_fn) mw_search_pack_gpu_find_literal_u8;
void mw_search_pack_gpu_find_literal_u8_register(mw_search_pack_gpu_find_literal_u8_fn fn) { atomic_store(&mw_search_pack_gpu_find_literal_u8, fn); }
uint64_t mw_search_pack_auto_find_literal_u8(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle) {
    mw_search_pack_gpu_find_literal_u8_fn run = atomic_load(&mw_search_pack_gpu_find_literal_u8);
    if (((uintptr_t)ptr_hay & 15u) == 0 && run && mw_gpu_enabled()) {
        uint64_t result;
        if (run(ptr_hay, len_hay, ptr_needle, len_needle, &result)) { mw_last = MW_TIER_GPU; return result; }
    }
    return mw_search_pack_cpu_find_literal_u8(ptr_hay, len_hay, ptr_needle, len_needle);
}

mw_dispatch_tier mw_search_pack_select_memchr_u8(mw_dispatch_tier best) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_BMI1)) == (MW_AVX512 | MW_AVX2 | MW_BMI1)) {
    return MW_TIER_AVX512;
    }
    if ((caps & (MW_AVX2 | MW_BMI1)) == (MW_AVX2 | MW_BMI1)) {
    return MW_TIER_AVX2;
    }
    if (best == MW_TIER_SCALAR) {
    return MW_TIER_SCALAR;
    }
    return MW_TIER_BASE;
#elif defined(__aarch64__) || defined(_M_ARM64)
    if (best == MW_TIER_SCALAR) {
    return MW_TIER_SCALAR;
    }
    return MW_TIER_NEON;
#else
    return MW_TIER_SCALAR;
#endif
}
static uint64_t mw_run_memchr_u8(mw_dispatch_tier best, const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle) {
    (void)best;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned caps = mw_caps(best);
    if ((caps & (MW_AVX512 | MW_AVX2 | MW_BMI1)) == (MW_AVX512 | MW_AVX2 | MW_BMI1)) {
    extern uint64_t mw_memchr_u8_avx512(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle);
    uint64_t result = mw_memchr_u8_avx512(ptr_hay, len_hay, arg_needle);
    mw_last = MW_TIER_AVX512;
    return result;
    }
    if ((caps & (MW_AVX2 | MW_BMI1)) == (MW_AVX2 | MW_BMI1)) {
    extern uint64_t mw_memchr_u8_avx2(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle);
    uint64_t result = mw_memchr_u8_avx2(ptr_hay, len_hay, arg_needle);
    mw_last = MW_TIER_AVX2;
    return result;
    }
    if (best == MW_TIER_SCALAR) {
    extern uint64_t mw_memchr_u8_scalar(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle);
    uint64_t result = mw_memchr_u8_scalar(ptr_hay, len_hay, arg_needle);
    mw_last = MW_TIER_SCALAR;
    return result;
    }
    extern uint64_t mw_memchr_u8_base(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle);
    uint64_t result = mw_memchr_u8_base(ptr_hay, len_hay, arg_needle);
    mw_last = MW_TIER_BASE;
    return result;
#elif defined(__aarch64__) || defined(_M_ARM64)
    if (best == MW_TIER_SCALAR) {
    extern uint64_t mw_memchr_u8_scalar(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle);
    uint64_t result = mw_memchr_u8_scalar(ptr_hay, len_hay, arg_needle);
    mw_last = MW_TIER_SCALAR;
    return result;
    }
    extern uint64_t mw_memchr_u8_arm64(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle);
    uint64_t result = mw_memchr_u8_arm64(ptr_hay, len_hay, arg_needle);
    mw_last = MW_TIER_NEON;
    return result;
#else
    extern uint64_t mw_memchr_u8_scalar(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle);
    uint64_t result = mw_memchr_u8_scalar(ptr_hay, len_hay, arg_needle);
    mw_last = MW_TIER_SCALAR;
    return result;
#endif
}
uint64_t mw_search_pack_capped_memchr_u8(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle, mw_dispatch_tier best) {
    return mw_run_memchr_u8(best, ptr_hay, len_hay, arg_needle);
}
uint64_t mw_search_pack_cpu_memchr_u8(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle) {
    return mw_run_memchr_u8(mw_env_tier(), ptr_hay, len_hay, arg_needle);
}

static _Atomic(mw_search_pack_gpu_memchr_u8_fn) mw_search_pack_gpu_memchr_u8;
void mw_search_pack_gpu_memchr_u8_register(mw_search_pack_gpu_memchr_u8_fn fn) { atomic_store(&mw_search_pack_gpu_memchr_u8, fn); }
uint64_t mw_search_pack_auto_memchr_u8(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle) {
    mw_search_pack_gpu_memchr_u8_fn run = atomic_load(&mw_search_pack_gpu_memchr_u8);
    if (((uintptr_t)ptr_hay & 15u) == 0 && run && mw_gpu_enabled()) {
        uint64_t result;
        if (run(ptr_hay, len_hay, arg_needle, &result)) { mw_last = MW_TIER_GPU; return result; }
    }
    return mw_search_pack_cpu_memchr_u8(ptr_hay, len_hay, arg_needle);
}

#if (defined(__GNUC__) || defined(__clang__)) && (defined(__x86_64__) || defined(_M_X64))
extern const uint64_t __mw_abi_mw_count_byte_u8_avx512_ef28e1a9ae7b927d;
extern const uint64_t __mw_abi_mw_count_byte_u8_avx2_1fdcf426a2a485b0;
extern const uint64_t __mw_abi_mw_count_byte_u8_base_e1fd8da54aae7272;
extern const uint64_t __mw_abi_mw_count_matching_lines_u8_avx512_4d6cf9c289b8d8af;
extern const uint64_t __mw_abi_mw_count_matching_lines_u8_avx2_6f9b5b3c10809cdf;
extern const uint64_t __mw_abi_mw_count_matching_lines_u8_base_9ae7fc1482cf52c0;
extern const uint64_t __mw_abi_mw_find_literal_u8_avx512_efed6d6338243ab4;
extern const uint64_t __mw_abi_mw_find_literal_u8_avx2_fa7e60cbcd621289;
extern const uint64_t __mw_abi_mw_find_literal_u8_base_cd4d7fc3b1385d69;
extern const uint64_t __mw_abi_mw_memchr_u8_avx512_0b938477a261cd31;
extern const uint64_t __mw_abi_mw_memchr_u8_avx2_3ab5873b0add483d;
extern const uint64_t __mw_abi_mw_memchr_u8_base_b22e97427d641c1f;
#if defined(__has_attribute)
#if __has_attribute(retain)
__attribute__((retain))
#endif
#endif
static const uint64_t *const mw_abi_refs_search_pack[] __attribute__((used)) = {
    &__mw_abi_mw_count_byte_u8_avx512_ef28e1a9ae7b927d,
    &__mw_abi_mw_count_byte_u8_avx2_1fdcf426a2a485b0,
    &__mw_abi_mw_count_byte_u8_base_e1fd8da54aae7272,
    &__mw_abi_mw_count_matching_lines_u8_avx512_4d6cf9c289b8d8af,
    &__mw_abi_mw_count_matching_lines_u8_avx2_6f9b5b3c10809cdf,
    &__mw_abi_mw_count_matching_lines_u8_base_9ae7fc1482cf52c0,
    &__mw_abi_mw_find_literal_u8_avx512_efed6d6338243ab4,
    &__mw_abi_mw_find_literal_u8_avx2_fa7e60cbcd621289,
    &__mw_abi_mw_find_literal_u8_base_cd4d7fc3b1385d69,
    &__mw_abi_mw_memchr_u8_avx512_0b938477a261cd31,
    &__mw_abi_mw_memchr_u8_avx2_3ab5873b0add483d,
    &__mw_abi_mw_memchr_u8_base_b22e97427d641c1f,
};
#endif

#if (defined(__GNUC__) || defined(__clang__)) && (defined(__aarch64__) || defined(_M_ARM64))
extern const uint64_t __mw_abi_mw_count_byte_u8_arm64_43f35966efd67ad0;
extern const uint64_t __mw_abi_mw_count_matching_lines_u8_arm64_24536d355a48bdec;
extern const uint64_t __mw_abi_mw_find_literal_u8_arm64_5de4a09ff3c8685a;
extern const uint64_t __mw_abi_mw_memchr_u8_arm64_d9afa0786c0227be;
#if defined(__has_attribute)
#if __has_attribute(retain)
__attribute__((retain))
#endif
#endif
static const uint64_t *const mw_abi_refs_search_pack[] __attribute__((used)) = {
    &__mw_abi_mw_count_byte_u8_arm64_43f35966efd67ad0,
    &__mw_abi_mw_count_matching_lines_u8_arm64_24536d355a48bdec,
    &__mw_abi_mw_find_literal_u8_arm64_5de4a09ff3c8685a,
    &__mw_abi_mw_memchr_u8_arm64_d9afa0786c0227be,
};
#endif
