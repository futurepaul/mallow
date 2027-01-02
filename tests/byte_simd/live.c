#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern bool tx_eq_bytes_u(uint64_t *, uint64_t, uint64_t, uint64_t, uint32_t, uint64_t);
extern uint64_t repro1(uint64_t *, uint64_t, uint32_t);
extern uint64_t repro2(uint64_t *, uint64_t, uint32_t, uint32_t);
extern uint64_t spill(uint64_t *, uint64_t, uint64_t);
extern double cold_roundtrip(double, double);

int main(void) {
    enum { words = 131072 };
    static uint64_t h[words];
    uint8_t *p = (uint8_t *)h;
    for (uint32_t d = 0; d < 8; ++d) {
        for (unsigned j = 0; j < 96; ++j) p[8+j] = (uint8_t)(j*41+d);
        memcpy(p+256+d, p+8, 96);
        h[62] = 13;
        h[63] = 17;
        assert(tx_eq_bytes_u(h, 64, 1, 32, d, 96));
        for (unsigned j = 0; j < 96; ++j) {
            p[256+d+j] ^= 1;
            assert(!tx_eq_bytes_u(h, 64, 1, 32, d, 96));
            p[256+d+j] ^= 1;
        }
        assert(h[62] == 13 && h[63] == 17);
        assert(!tx_eq_bytes_u(h, 5, 0, 0, d, 32));
        assert(!tx_eq_bytes_u(h, 64, 1, 59, d, 32));
    }
    for (uint32_t i = 0; i < words; ++i) h[i] = 5*i + 7;
    assert(!repro1(h, words-1, 0) && !repro2(h, words-1, 0, 31));
    const uint32_t inputs[] = {0, 11, words-99, words-66, words-65, UINT32_MAX};
    for (unsigned j = 0; j < sizeof(inputs)/sizeof(*inputs); ++j) {
        uint64_t i = (uint64_t)inputs[j]+1;
        assert(repro1(h, words, inputs[j]) == (i < words-64 ? h[i] : 0));
        for (uint32_t n = 0; n <= 63; ++n) {
            uint64_t sum = 0;
            if (i+(n&31) < words-64)
                for (unsigned k = 0; k < (n&31); ++k) sum += h[i+k];
            assert(repro2(h, words, inputs[j], n) == sum);
        }
    }
    for (int i = -8; i <= 8; ++i) {
        double x = i * 0.5, y = (i + 12) * 0.25;
        assert(cold_roundtrip(x, y) == x + 1.0 + y);
    }
    // Exercise both guards, the last legal vector, and overlapping copies.
#if defined(__x86_64__)
    enum { width = 32, pinned = 6 };
#else
    enum { width = 16, pinned = 10 };
#endif
    for (unsigned n = 0; n <= 64; ++n) {
        for (unsigned x = 0; x <= n + 1; ++x) {
            uint64_t ref[64];
            for (unsigned j = 0; j < 64; ++j) h[j] = ref[j] = j * 53 + n;
            uint64_t sum = 0;
            if (x + 5 <= n) {
                memmove(ref + x, ref + x + 5 - width / 8, width);
                sum = (x ^ 1) + 8;
                for (unsigned j = 1; j <= pinned; ++j) sum += x ^ j;
            }
            assert(spill(h, n, x) == sum);
            assert(!memcmp(h, ref, sizeof(ref)));
        }
    }
    puts("PASS spilled byte SIMD, bounds and copy parity");
    puts("PASS tx_eq_bytes_u offsets 0..7, 768 mismatches, bounds, repro1, repro2, nested cold FP");
}
