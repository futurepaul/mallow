/* Generated Mallow C11 dispatch API. */
#pragma once
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#define MW_ABI_ASSERT static_assert
#define MW_ABI_ALIGNOF alignof
#else
#define MW_ABI_ASSERT _Static_assert
#define MW_ABI_ALIGNOF _Alignof
#endif
#ifndef MW_DISPATCH_TIER_DEFINED
#define MW_DISPATCH_TIER_DEFINED
typedef enum {
    MW_TIER_NONE, MW_TIER_GPU, MW_TIER_AVX512, MW_TIER_AVX2,
    MW_TIER_BASE, MW_TIER_NEON, MW_TIER_WASM32, MW_TIER_SCALAR
} mw_dispatch_tier;
#endif
#ifndef MW_DEFINED_slice_u8
#define MW_DEFINED_slice_u8
typedef struct { const uint8_t *ptr; size_t len; } mw_slice_u8_t;
typedef struct { uint8_t *ptr; size_t len; } mw_mut_slice_u8_t;
#endif
#ifndef MW_DEFINED_slice_i8
#define MW_DEFINED_slice_i8
typedef struct { const int8_t *ptr; size_t len; } mw_slice_i8_t;
typedef struct { int8_t *ptr; size_t len; } mw_mut_slice_i8_t;
#endif
#ifndef MW_DEFINED_slice_u16
#define MW_DEFINED_slice_u16
typedef struct { const uint16_t *ptr; size_t len; } mw_slice_u16_t;
typedef struct { uint16_t *ptr; size_t len; } mw_mut_slice_u16_t;
#endif
#ifndef MW_DEFINED_slice_i16
#define MW_DEFINED_slice_i16
typedef struct { const int16_t *ptr; size_t len; } mw_slice_i16_t;
typedef struct { int16_t *ptr; size_t len; } mw_mut_slice_i16_t;
#endif
#ifndef MW_DEFINED_slice_u32
#define MW_DEFINED_slice_u32
typedef struct { const uint32_t *ptr; size_t len; } mw_slice_u32_t;
typedef struct { uint32_t *ptr; size_t len; } mw_mut_slice_u32_t;
#endif
#ifndef MW_DEFINED_slice_i32
#define MW_DEFINED_slice_i32
typedef struct { const int32_t *ptr; size_t len; } mw_slice_i32_t;
typedef struct { int32_t *ptr; size_t len; } mw_mut_slice_i32_t;
#endif
#ifndef MW_DEFINED_slice_u64
#define MW_DEFINED_slice_u64
typedef struct { const uint64_t *ptr; size_t len; } mw_slice_u64_t;
typedef struct { uint64_t *ptr; size_t len; } mw_mut_slice_u64_t;
#endif
#ifndef MW_DEFINED_slice_i64
#define MW_DEFINED_slice_i64
typedef struct { const int64_t *ptr; size_t len; } mw_slice_i64_t;
typedef struct { int64_t *ptr; size_t len; } mw_mut_slice_i64_t;
#endif
#ifndef MW_DEFINED_slice_f32
#define MW_DEFINED_slice_f32
typedef struct { const float *ptr; size_t len; } mw_slice_f32_t;
typedef struct { float *ptr; size_t len; } mw_mut_slice_f32_t;
#endif
#ifndef MW_DEFINED_slice_f64
#define MW_DEFINED_slice_f64
typedef struct { const double *ptr; size_t len; } mw_slice_f64_t;
typedef struct { double *ptr; size_t len; } mw_mut_slice_f64_t;
#endif
#ifndef MW_DEFINED_slice_bool
#define MW_DEFINED_slice_bool
typedef struct { const bool *ptr; size_t len; } mw_slice_bool_t;
typedef struct { bool *ptr; size_t len; } mw_mut_slice_bool_t;
#endif

/* Last completed call on this thread, initially MW_TIER_NONE. */
mw_dispatch_tier mw_search_pack_active_tier(void);
const char *mw_search_pack_tier_name(void);
/* Tier named by MALLOW_CPU_TIER=avx512|avx2|base|scalar, else MW_TIER_NONE. Read once. */
mw_dispatch_tier mw_search_pack_tier_cap(void);
#ifndef mw_dispatch_active_tier
#define mw_dispatch_active_tier mw_search_pack_active_tier
#define mw_dispatch_tier_name mw_search_pack_tier_name
#endif

#define MW_ABI_search_pack_count_byte_u8 UINT64_C(0x03db4229a3e68aa3)
uint64_t mw_search_pack_auto_count_byte_u8(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle);
uint64_t mw_search_pack_cpu_count_byte_u8(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_search_pack_select_count_byte_u8(mw_dispatch_tier best);
uint64_t mw_search_pack_capped_count_byte_u8(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle, mw_dispatch_tier best);
/* mw_gpu_count_byte_u32x4: return false without modifying inputs/outputs to retry on CPU. */
/* requires_align16: only called when ptr_hay is 16-byte aligned. */
typedef bool (*mw_search_pack_gpu_count_byte_u8_fn)(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle, uint64_t *result);
void mw_search_pack_gpu_count_byte_u8_register(mw_search_pack_gpu_count_byte_u8_fn runner);

#define MW_ABI_search_pack_count_matching_lines_u8 UINT64_C(0xc3c7b912e5527c83)
uint64_t mw_search_pack_auto_count_matching_lines_u8(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
uint64_t mw_search_pack_cpu_count_matching_lines_u8(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_search_pack_select_count_matching_lines_u8(mw_dispatch_tier best);
uint64_t mw_search_pack_capped_count_matching_lines_u8(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle, mw_dispatch_tier best);
/* mw_gpu_filter_prefix_u32x4: return false without modifying inputs/outputs to retry on CPU. */
/* requires_align16: only called when ptr_hay is 16-byte aligned. */
typedef bool (*mw_search_pack_gpu_count_matching_lines_u8_fn)(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle, uint64_t *result);
void mw_search_pack_gpu_count_matching_lines_u8_register(mw_search_pack_gpu_count_matching_lines_u8_fn runner);

#define MW_ABI_search_pack_find_literal_u8 UINT64_C(0x3f3b7572b1afb171)
uint64_t mw_search_pack_auto_find_literal_u8(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
uint64_t mw_search_pack_cpu_find_literal_u8(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_search_pack_select_find_literal_u8(mw_dispatch_tier best);
uint64_t mw_search_pack_capped_find_literal_u8(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle, mw_dispatch_tier best);
/* mw_gpu_filter_prefix_u32x4: return false without modifying inputs/outputs to retry on CPU. */
/* requires_align16: only called when ptr_hay is 16-byte aligned. */
typedef bool (*mw_search_pack_gpu_find_literal_u8_fn)(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle, uint64_t *result);
void mw_search_pack_gpu_find_literal_u8_register(mw_search_pack_gpu_find_literal_u8_fn runner);

#define MW_ABI_search_pack_memchr_u8 UINT64_C(0xd11a98ab0f12e706)
uint64_t mw_search_pack_auto_memchr_u8(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle);
uint64_t mw_search_pack_cpu_memchr_u8(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_search_pack_select_memchr_u8(mw_dispatch_tier best);
uint64_t mw_search_pack_capped_memchr_u8(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle, mw_dispatch_tier best);
/* mw_gpu_find_first_byte_u32x4: return false without modifying inputs/outputs to retry on CPU. */
/* requires_align16: only called when ptr_hay is 16-byte aligned. */
typedef bool (*mw_search_pack_gpu_memchr_u8_fn)(const uint8_t *ptr_hay, size_t len_hay, uint8_t arg_needle, uint64_t *result);
void mw_search_pack_gpu_memchr_u8_register(mw_search_pack_gpu_memchr_u8_fn runner);
#undef MW_ABI_ASSERT
#undef MW_ABI_ALIGNOF
#ifdef __cplusplus
}
#endif
