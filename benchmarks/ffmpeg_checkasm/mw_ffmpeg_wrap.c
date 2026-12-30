/*
 * benchmarks/ffmpeg_checkasm/mw_ffmpeg_wrap.c
 *
 * Minimal GNU ld `--wrap=<sym>` C ABI adapter unpacking FFmpeg DSP C arguments
 * into Mallow `(ptr, len)` slice pairs. Contains zero DSP arithmetic/logic.
 */

#include <stddef.h>
#include <stdint.h>

/* Mallow Lean-4 MachCheck-certified exported kernels */
extern void mw_png_add_bytes_l2(
    uint8_t *ptr_dst, uint64_t len_dst,
    const uint8_t *ptr_src1, uint64_t len_src1,
    const uint8_t *ptr_src2, uint64_t len_src2);

extern void mw_png_add_paeth_prediction(
    uint8_t *ptr_dst_buf, uint64_t len_dst_buf,
    const uint8_t *ptr_src, uint64_t len_src,
    const uint8_t *ptr_top_buf, uint64_t len_top_buf,
    uint64_t arg_w, uint64_t arg_bpp);

extern int32_t mw_audio_scalarproduct_int16(
    const int16_t *ptr_v1, uint64_t len_v1,
    const int16_t *ptr_v2, uint64_t len_v2);

extern void mw_audio_vector_clip_int32(
    int32_t *ptr_dst, uint64_t len_dst,
    const int32_t *ptr_src, uint64_t len_src,
    int32_t arg_min_v, int32_t arg_max_v);

extern void mw_audio_vector_clipf(
    float *ptr_dst, uint64_t len_dst,
    const float *ptr_src, uint64_t len_src,
    float arg_min_v, float arg_max_v);

extern void mw_llvid_add_bytes(
    uint8_t *ptr_dst, uint64_t len_dst,
    const uint8_t *ptr_src, uint64_t len_src);

extern uint32_t mw_llvid_add_left_pred(
    uint8_t *ptr_dst, uint64_t len_dst,
    const uint8_t *ptr_src, uint64_t len_src,
    uint32_t arg_acc_in);

extern uint64_t mw_llvid_add_median_pred(
    uint8_t *ptr_dst, uint64_t len_dst,
    const uint8_t *ptr_top, uint64_t len_top,
    const uint8_t *ptr_diff, uint64_t len_diff,
    uint32_t arg_left_in, uint32_t arg_left_top_in);

/* 1. PNG DSP */
void __wrap_ff_add_bytes_l2_sse2(
    uint8_t *dst, const uint8_t *src1, const uint8_t *src2, int w)
{
    if (w <= 0)
        return;
    uint64_t n = (uint64_t)w;
    mw_png_add_bytes_l2(dst, n, src1, n, src2, n);
}

void __wrap_ff_png_add_paeth_prediction_ssse3(
    uint8_t *dst, const uint8_t *src, const uint8_t *top, int w, int bpp)
{
    if (w <= 0 || bpp <= 0)
        return;
    uint64_t uw = (uint64_t)w;
    uint64_t ubpp = (uint64_t)bpp;
    mw_png_add_paeth_prediction(
        dst - ubpp, uw + ubpp,
        src, uw,
        top - ubpp, uw + ubpp,
        uw, ubpp);
}

/* 2. Audio DSP */
int32_t __wrap_ff_scalarproduct_int16_avx2(
    const int16_t *v1, const int16_t *v2, int order)
{
    if (order <= 0)
        return 0;
    uint64_t n = (uint64_t)order;
    return mw_audio_scalarproduct_int16(v1, n, v2, n);
}

void __wrap_ff_vector_clip_int32_sse4(
    int32_t *dst, const int32_t *src,
    int32_t min, int32_t max, unsigned int len)
{
    uint64_t n = (uint64_t)len;
    mw_audio_vector_clip_int32(dst, n, src, n, min, max);
}

void __wrap_ff_vector_clipf_sse(
    float *dst, const float *src,
    int len, float min, float max)
{
    if (len <= 0)
        return;
    uint64_t n = (uint64_t)len;
    mw_audio_vector_clipf(dst, n, src, n, min, max);
}

/* 3. Lossless Video DSP */
void __wrap_ff_add_bytes_avx2(uint8_t *dst, uint8_t *src, ptrdiff_t w)
{
    if (w <= 0)
        return;
    uint64_t n = (uint64_t)w;
    mw_llvid_add_bytes(dst, n, src, n);
}

int __wrap_ff_add_left_pred_unaligned_avx2(
    uint8_t *dst, const uint8_t *src, ptrdiff_t w, int left)
{
    if (w <= 0)
        return left & 0xFF;
    uint64_t n = (uint64_t)w;
    return (int)mw_llvid_add_left_pred(dst, n, src, n, (uint32_t)left);
}

void __wrap_ff_add_median_pred_sse2(
    uint8_t *dst, const uint8_t *top, const uint8_t *diff,
    ptrdiff_t w, int *left, int *left_top)
{
    if (w <= 0)
        return;
    uint64_t n = (uint64_t)w;
    uint64_t packed = mw_llvid_add_median_pred(
        dst, n, top, n, diff, n,
        (uint32_t)(*left), (uint32_t)(*left_top));
    *left = (int)(packed & 0xFFu);
    *left_top = (int)((packed >> 32) & 0xFFu);
}
