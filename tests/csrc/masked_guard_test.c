// Build with both masked examples. Each slice gets its own two-page mapping.
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern void add_bytes_avx512_masked(uint8_t *, uint64_t, const uint8_t *, uint64_t);
extern void vector_clipf_avx512_masked(float *, uint64_t, const float *, uint64_t, float, float);

enum { PAGE = 4096 };

static int exercise(int leading, int floats) {
    uint8_t *maps[2], *page[2];
    for (int j = 0; j < 2; ++j) {
        maps[j] = mmap(NULL, 2 * PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (maps[j] == MAP_FAILED || mprotect(maps[j] + (leading ? 0 : PAGE), PAGE, PROT_NONE)) return 1;
        page[j] = maps[j] + (leading ? PAGE : 0);
    }
    for (int n = 0; n <= 129; ++n) {
        int bytes = n * (floats ? (int)sizeof(float) : 1);
        int off = leading ? 0 : PAGE - bytes;
        uint8_t *dst = page[0] + off, *src = page[1] + off;
        uint8_t expected[PAGE];
        memset(page[0], 0xa5, PAGE);
        memset(page[1], 0x37, PAGE);
        memset(expected, 0xa5, PAGE);
        for (int i = 0; i < n; ++i) {
            if (floats) {
                float f = ((i * 37 + n) % 101 - 50) * 0.25f;
                float clipped = f < -3.5f ? -3.5f : f > 6.75f ? 6.75f : f;
                memcpy(src + i * sizeof(float), &f, sizeof f);
                memcpy(expected + off + i * sizeof(float), &clipped, sizeof clipped);
            } else {
                dst[i] = 13*i + 5;
                src[i] = 17*i + n;
                expected[off + i] = dst[i] + src[i];
            }
        }
        if (mprotect(page[1], PAGE, PROT_READ)) return 2;
        if (floats) vector_clipf_avx512_masked((float *)dst, n, (const float *)src, n, -3.5f, 6.75f);
        else add_bytes_avx512_masked(dst, n, src, n);
        if (memcmp(expected, page[0], PAGE)) {
            fprintf(stderr, "guard mismatch n=%d leading=%d floats=%d\n", n, leading, floats);
            return 3;
        }
        if (mprotect(page[1], PAGE, PROT_READ | PROT_WRITE)) return 4;
    }
    for (int j = 0; j < 2; ++j) if (munmap(maps[j], 2 * PAGE)) return 5;
    return 0;
}

int main(void) {
    if (!__builtin_cpu_supports("avx512f") || !__builtin_cpu_supports("avx512bw") ||
        !__builtin_cpu_supports("bmi2") || sysconf(_SC_PAGESIZE) != PAGE) {
        puts("SKIP masked guard pages (requires AVX512F/BW, BMI2, 4096-byte pages)");
        return 0;
    }
    for (int leading = 0; leading <= 1; ++leading)
        for (int floats = 0; floats <= 1; ++floats) {
            int rc = exercise(leading, floats);
            if (rc) return rc;
        }
    puts("PASS 520 masked calls, n=0..129, leading and trailing PROT_NONE, whole-page comparison");
    return 0;
}
