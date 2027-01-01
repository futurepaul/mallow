#include <assert.h>
#include <stddef.h>
#include <stdint.h>

extern void f(uint64_t, uint8_t *, size_t);
extern void split_bytes(uint64_t, uint8_t *, size_t);
extern void split_cells(uint64_t, const uint32_t *, size_t, uint32_t *, size_t);

int main(void) {
    for (size_t m = 0; m <= 18; ++m) {
        uint8_t b[19] = {0}, d[19] = {0};
        f(m, b + 1, 17);
        split_bytes(m, d + 1, 17);
        assert(!b[0] && !b[18] && !d[0] && !d[18]);
        for (size_t i = 0; i < 17; ++i) {
            assert(b[i+1] == (m > 17 ? 0 : i < m ? 1 : 2));
            assert(d[i+1] == (m > 17 ? 0 : i < m ? 7 : 11));
        }
    }
    const uint32_t cells[] = {3, 5, 9, 2, 1};
    uint32_t dst[5] = {0};
    split_cells(3, cells, 5, dst, 5);
    assert(dst[0] == 2 && dst[1] == 1 && !dst[2] && !dst[3]);
}
