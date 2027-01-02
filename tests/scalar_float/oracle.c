#include "kernel.h"
#include <assert.h>
#include <math.h>
#include <string.h>

_Static_assert(sizeof(Sample) == 24 && _Alignof(Sample) == 8, "Sample ABI");
_Static_assert(offsetof(Sample, value) == 8 && offsetof(Sample, small) == 16, "field ABI");

static uint32_t raw32(float x) { uint32_t v; memcpy(&v, &x, sizeof v); return v; }
static uint64_t raw64(double x) { uint64_t v; memcpy(&v, &x, sizeof v); return v; }

#define CHECK_PAIRS(N, T, words, sign, root, down, up, chop) do {             \
    for (size_t i = 0; i < sizeof(words) / sizeof(words[0]); ++i) {           \
        T x = from##N(words[i]);                                              \
        assert(raw##N(x) == words[i] && bits##N(x) == words[i]);              \
        assert(raw##N(neg##N(x)) == (words[i] ^ (sign)));                     \
        if (!isnan(x)) {                                                      \
            assert(raw##N(do_floor##N(x)) == raw##N(down(x)));                \
            assert(raw##N(do_ceil##N(x)) == raw##N(up(x)));                   \
            assert(raw##N(do_trunc##N(x)) == raw##N(chop(x)));                \
            if (x >= 0) assert(raw##N(do_sqrt##N(x)) == raw##N(root(x)));     \
            else assert(isnan(do_sqrt##N(x)));                                \
        } else assert(isnan(do_floor##N(x)) && isnan(do_trunc##N(x)));        \
        for (size_t j = 0; j < sizeof(words) / sizeof(words[0]); ++j) {       \
            T y = from##N(words[j]);                                          \
            assert(eq##N(x,y) == (x == y) && ne##N(x,y) == (x != y));         \
            assert(lt##N(x,y) == (x < y) && le##N(x,y) == (x <= y));          \
            assert(gt##N(x,y) == (x > y) && ge##N(x,y) == (x >= y));          \
            assert(raw##N(pick##N(x,y)) == raw##N(x < y ? x : y));            \
            assert(raw##N(min##N(x,y)) == raw##N(x < y ? x : y));             \
            assert(raw##N(max##N(x,y)) == raw##N(x > y ? x : y));             \
            CHECK_ARITH(N, add, +); CHECK_ARITH(N, sub, -);                   \
            CHECK_ARITH(N, mul, *); CHECK_ARITH(N, div, /);                   \
        }                                                                     \
    }                                                                         \
} while (0)
#define CHECK_ARITH(N, name, op) do {                                         \
    if (isnan(x op y)) assert(isnan(name##N(x, y)));                          \
    else assert(raw##N(name##N(x,y)) == raw##N(x op y));                      \
} while (0)

int main(void) {
    const uint32_t a[] = {0, 0x80000000, 1, 0x80000001, 0x3fa00000, 0xbfc00000,
        0x7f800000, 0xff800000, 0x7fc01234, 0x7f801234, 0x4affffff, 0x4b000000, 0x7f7fffff};
    const uint64_t b[] = {0, 0x8000000000000000, 1, 0x8000000000000001,
        0x3ff4000000000000, 0xbff8000000000000, 0x7ff0000000000000, 0xfff0000000000000,
        0x7ff8000000001234, 0x7ff0000000001234, 0x432fffffffffffff, 0x4330000000000000,
        0x7fefffffffffffff};
    CHECK_PAIRS(32, float, a, UINT32_C(1)<<31, sqrtf, floorf, ceilf, truncf);
    CHECK_PAIRS(64, double, b, UINT64_C(1)<<63, sqrt, floor, ceil, trunc);
    const uint64_t large[] = {0, 1, INT64_MAX, UINT64_MAX, 0x8000000000000000,
        0x8000000000000401, 0x8000008000000001, 0xfffffffffffff800, 0xfffffe0000000000};
    for (size_t i = 0; i < sizeof(large)/sizeof(large[0]); i++) {
        uint64_t x = large[i];
        assert(f32_u64(x) == (float)x && f64_u64(x) == (double)x);
        if ((float)x < 0x1p64f) assert(u64_f32((float)x) == (uint64_t)(float)x);
        if ((double)x < 0x1p64) assert(u64_f64((double)x) == (uint64_t)(double)x);
        assert(f32_i64((int64_t)x) == (float)(int64_t)x);
        assert(f64_i64((int64_t)x) == (double)(int64_t)x);
        assert(f32_u32((uint32_t)x) == (float)(uint32_t)x);
        assert(f64_u32((uint32_t)x) == (double)(uint32_t)x);
    }
    assert(f32_i32(-1234) == -1234 && f64_i32(-1234) == -1234);
    assert(i32_f32(-123.75f) == -123 && i32_f64(-123.75) == -123);
    assert(i64_f32(-123.75f) == -123 && i64_f64(-123.75) == -123);
    assert(u32_f32(0x1.fffffep31f) == 4294967040u && u32_f64(4294967295.25) == UINT32_MAX);
#ifdef __x86_64__
    // Raw SSE2 results outside the C unsigned cast domain, also on +avx2.
    const uint64_t high = UINT64_C(1) << 63;
    assert(u32_f32(from32(0x7fc01234)) == 0 && u32_f64(from64(0xfff0000000000001)) == 0);
    assert(u64_f32(from32(0x7f801234)) == high && u64_f64(from64(0xfff8000000001234)) == high);
    assert(u32_f32(-2.0f) == UINT32_MAX-1 && u64_f64(-2.0) == UINT64_MAX-1);
    assert(u32_f32(0x1p32f) == 0 && u32_f64(0x1p32 + 1) == 1);
    assert(u64_f32(0x1p64f) == 0 && u64_f64(0x1p64) == 0);
    assert(u64_f32(from32(0x7f800000)) == 0 && u64_f64(from64(0xfff0000000000000)) == high);
#endif
    assert(wide(0.1f) == (double)0.1f && narrow(0.1) == 0.1f);
    assert(ten64(1,2,3,4,5,6,7,8,9,10) == 35 && call64(2,3) == 20);
    double dx[] = {5, 2.5}, dy[] = {33, 0};
    float fx[] = {5, 2.5f}, fy[] = {33, 0};
    assert(mw_mem64((mw_mut_slice_f64_t){dy,2}, (mw_slice_f64_t){dx,2}, 1, 1.25) == 3.75);
    assert(mw_mem32((mw_mut_slice_f32_t){fy,2}, (mw_slice_f32_t){fx,2}, 1, 1.25f) == 3.75f);
    assert(dy[0] == 33 && dy[1] == 3.75 && fy[0] == 33 && fy[1] == 3.75f);
    assert(raw64(mem64(dy,2,dx,2,2,1)) == UINT64_C(1)<<63);
    Sample row = {.tag = 7, .small = 3.5f};
    assert(field64(&row, -3.25) == -3.25 && row.value == -3.25 && row.tag == 7 && row.small == 3.5f);
    assert(decimals64(0) == 0x1p-52 && decimals64(1) == 1.0);
    assert(ninth32(0,1,2,3,4,5,6,7,from32(0x7fc01234)) == 0x7fc01234);
    assert(storage64(-1) == 0x1p-52);
    return 0;
}
