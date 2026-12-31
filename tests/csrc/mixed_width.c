#include "kernel.h"
#include <assert.h>
#include <limits.h>
#include <stdint.h>

// Compare exact bit patterns. Unsigned arithmetic keeps overflow defined even
// for multiplication of negative inputs and subtraction across the sign bit.
#define CHECK(P, OP, T, EXPECT) do { \
    const uint64_t mask = UINT64_MAX >> (64 - sizeof(T) * CHAR_BIT); \
    const uint64_t got = (uint64_t)P##_##OP(a, b); \
    assert((got & mask) == ((uint64_t)(EXPECT) & mask)); \
} while (0)

#define PAIR(P, A, B, W) do { \
    const A a = (A)values[i]; \
    const B b = (B)values[j]; \
    const uint64_t x = (uint64_t)a, y = (uint64_t)b; \
    CHECK(P, add, W, x + y); CHECK(P, sub, W, x - y); CHECK(P, mul, W, x * y); \
    CHECK(P, and, W, x & y); CHECK(P, or, W, x | y); CHECK(P, xor, W, x ^ y); \
    CHECK(P, lt, uint8_t, a < b); CHECK(P, le, uint8_t, a <= b); \
    CHECK(P, gt, uint8_t, a > b); CHECK(P, ge, uint8_t, a >= b); \
    CHECK(P, eq, uint8_t, a == b); CHECK(P, ne, uint8_t, a != b); \
    CHECK(P, min, W, a < b ? a : b); CHECK(P, max, W, a > b ? a : b); \
    CHECK(P, add_eq, A, x + y); CHECK(P, sub_eq, A, x - y); \
    CHECK(P, and_eq, A, x & y); CHECK(P, or_eq, A, x | y); CHECK(P, xor_eq, A, x ^ y); \
} while (0)

#define BOTH(S, L, H, T, W) PAIR(S##L##_##S##H, T, W, W); PAIR(S##H##_##S##L, W, T, W)
#define WIDTHS(S, T) \
    BOTH(S, 8, 16, T##8_t, T##16_t); BOTH(S, 8, 32, T##8_t, T##32_t); \
    BOTH(S, 8, 64, T##8_t, T##64_t); BOTH(S, 16, 32, T##16_t, T##32_t); \
    BOTH(S, 16, 64, T##16_t, T##64_t); BOTH(S, 32, 64, T##32_t, T##64_t)

int main(void) {
    const uint64_t high = UINT64_C(0x700000005);
    assert(f_or(5, high) == high && f_xor(5, high) == high - 5);
    assert(f_and(5, high) == 5 && f_ok(5, high) == high);
    assert(mask32(-1) == 255 && shift32(0x80000001u, 1) == 2);
    assert(shift_right(0x80000001u, 1) == 0x40000000u);
    const uint64_t values[] = {
        0, 1, 5, 127, 128, 255, 256, 32767, 32768, 65535, 65536,
        INT32_MAX, UINT32_C(0x80000000), UINT32_MAX, UINT64_C(1) << 32,
        high, INT64_MAX, UINT64_C(1) << 63, UINT64_MAX,
        UINT64_C(0xaaaaaaaa55555555), UINT64_C(0xfedcba9876543210)
    };
    for (size_t i = 0; i < sizeof values / sizeof *values; ++i) {
        for (size_t j = 0; j < sizeof values / sizeof *values; ++j) {
            WIDTHS(u, uint);
            WIDTHS(i, int);
        }
    }
}
