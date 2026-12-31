/* C11 host integration for a Lean-4-certified Mallow kernel.
 *
 * Trust boundary:
 *   - C guarantees each (ptr, len) slice points to `len` readable (or writable)
 *     bytes and that `dst` does not overlap `a` or `b` (or handles aliasing as
 *     intended).
 *   - Lean 4 guarantees the emitted x86-64 machine code in `add_bytes.o` never
 *     reads or writes outside [ptr, ptr + len) and always terminates with
 *     `find_byte(data, needle) <= data.len`.
 *   - The generated `add_bytes.h` + `add_bytes_abi.s` enforce ABI agreement at
 *     link time via `__mw_abi_*` symbols.
 */
#define _DEFAULT_SOURCE

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "add_bytes.h"

static uint8_t pattern_a(size_t i) {
    return (uint8_t)((i * 17u + 200u) & 0xFFu);
}

static uint8_t pattern_b(size_t i) {
    return (uint8_t)((i * 37u + 13u) & 0xFFu);
}

static int test_basic_lengths(void) {
    static const size_t lengths[] = { 0, 1, 7, 15, 16, 31, 32, 63, 64, 65, 257 };
    const size_t n_lengths = sizeof(lengths) / sizeof(lengths[0]);

    uint8_t dst[257];
    uint8_t a[257];
    uint8_t b[257];

    for (size_t li = 0; li < n_lengths; ++li) {
        size_t n = lengths[li];
        memset(dst, 0xCC, sizeof(dst));
        for (size_t i = 0; i < n; ++i) {
            a[i] = pattern_a(i);
            b[i] = pattern_b(i);
        }

        mw_mut_slice_u8_t s_dst = { n == 0 ? NULL : dst, n };
        mw_slice_u8_t s_a = { n == 0 ? NULL : a, n };
        mw_slice_u8_t s_b = { n == 0 ? NULL : b, n };
        mw_add_bytes(s_dst, s_a, s_b);

        for (size_t i = 0; i < n; ++i) {
            uint8_t expected = (uint8_t)((pattern_a(i) + pattern_b(i)) & 0xFFu);
            if (dst[i] != expected) {
                fprintf(stderr, "FAIL add_bytes n=%zu idx=%zu got=%u exp=%u\n",
                        n, i, dst[i], expected);
                return 1;
            }
        }

        /* Verify find_byte on hit at start, middle, end, and miss. */
        if (n == 0) {
            uint64_t pos = mw_find_byte((mw_slice_u8_t){ NULL, 0 }, 0x42);
            if (pos != 0) {
                fprintf(stderr, "FAIL find_byte empty got=%llu exp=0\n",
                        (unsigned long long)pos);
                return 2;
            }
        } else {
            uint8_t probe[257];
            memset(probe, 0x11, n);
            if (mw_find_byte((mw_slice_u8_t){ probe, n }, 0x99) != n) {
                fprintf(stderr, "FAIL find_byte miss n=%zu\n", n);
                return 3;
            }
            probe[n - 1] = 0x99;
            if (mw_find_byte((mw_slice_u8_t){ probe, n }, 0x99) != n - 1) {
                fprintf(stderr, "FAIL find_byte tail hit n=%zu\n", n);
                return 4;
            }
            probe[n / 2] = 0x99;
            if (mw_find_byte((mw_slice_u8_t){ probe, n }, 0x99) != n / 2) {
                fprintf(stderr, "FAIL find_byte mid hit n=%zu\n", n);
                return 5;
            }
            probe[0] = 0x99;
            if (mw_find_byte((mw_slice_u8_t){ probe, n }, 0x99) != 0) {
                fprintf(stderr, "FAIL find_byte head hit n=%zu\n", n);
                return 6;
            }
        }
    }

    /* Mismatched lengths must leave dst untouched. */
    uint8_t guard_dst[8] = { 1, 2, 3, 4, 5, 6, 7, 8 };
    uint8_t short_a[5] = { 9, 9, 9, 9, 9 };
    uint8_t full_b[8] = { 7, 7, 7, 7, 7, 7, 7, 7 };
    mw_add_bytes((mw_mut_slice_u8_t){ guard_dst, 8 },
                 (mw_slice_u8_t){ short_a, 5 },
                 (mw_slice_u8_t){ full_b, 8 });
    for (size_t i = 0; i < 8; ++i) {
        if (guard_dst[i] != (uint8_t)(i + 1)) {
            fprintf(stderr, "FAIL mismatched-length mutated dst[%zu]\n", i);
            return 7;
        }
    }

    return 0;
}

/* Place every slice flush against an unmapped PROT_NONE guard page right past
 * its exact end (and also flush against a leading PROT_NONE guard page).
 * A single 1-byte over-read or over-write triggers immediate SIGSEGV. */
static int test_guard_pages(void) {
    long page_l = sysconf(_SC_PAGESIZE);
    if (page_l <= 0) {
        fprintf(stderr, "FAIL sysconf(_SC_PAGESIZE)\n");
        return 10;
    }
    const size_t page = (size_t)page_l;
    static const size_t lengths[] = { 0, 1, 7, 15, 16, 31, 32, 63, 64, 65, 257 };
    const size_t n_lengths = sizeof(lengths) / sizeof(lengths[0]);

    for (int leading = 0; leading <= 1; ++leading) {
        uint8_t *dmap = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE,
                             MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        uint8_t *amap = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE,
                             MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        uint8_t *bmap = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE,
                             MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (dmap == MAP_FAILED || amap == MAP_FAILED || bmap == MAP_FAILED) {
            fprintf(stderr, "FAIL mmap\n");
            return 11;
        }
        size_t guard_off = leading ? 0 : page;
        if (mprotect(dmap + guard_off, page, PROT_NONE) != 0 ||
            mprotect(amap + guard_off, page, PROT_NONE) != 0 ||
            mprotect(bmap + guard_off, page, PROT_NONE) != 0) {
            fprintf(stderr, "FAIL mprotect(PROT_NONE)\n");
            return 12;
        }

        uint8_t *dpage = dmap + (leading ? page : 0);
        uint8_t *apage = amap + (leading ? page : 0);
        uint8_t *bpage = bmap + (leading ? page : 0);

        for (size_t li = 0; li < n_lengths; ++li) {
            size_t n = lengths[li];
            uint8_t *dst = dpage + (leading ? 0 : page - n);
            uint8_t *a = apage + (leading ? 0 : page - n);
            uint8_t *b = bpage + (leading ? 0 : page - n);

            for (size_t i = 0; i < n; ++i) {
                dst[i] = 0x55;
                a[i] = pattern_a(i);
                b[i] = pattern_b(i);
            }

            mw_add_bytes((mw_mut_slice_u8_t){ dst, n },
                         (mw_slice_u8_t){ a, n },
                         (mw_slice_u8_t){ b, n });

            for (size_t i = 0; i < n; ++i) {
                uint8_t expected = (uint8_t)((pattern_a(i) + pattern_b(i)) & 0xFFu);
                if (dst[i] != expected) {
                    fprintf(stderr, "FAIL guard add_bytes leading=%d n=%zu idx=%zu\n",
                            leading, n, i);
                    return 13;
                }
            }

            /* Exercise find_byte flush against PROT_NONE with a full-slice miss
             * (forces scanning to the very last byte before the guard page). */
            memset(a, 0x2A, n);
            uint64_t miss = mw_find_byte((mw_slice_u8_t){ a, n }, 0xFE);
            if (miss != n) {
                fprintf(stderr, "FAIL guard find_byte miss leading=%d n=%zu got=%llu\n",
                        leading, n, (unsigned long long)miss);
                return 14;
            }
            if (n > 0) {
                a[n - 1] = 0xFE;
                uint64_t hit = mw_find_byte((mw_slice_u8_t){ a, n }, 0xFE);
                if (hit != n - 1) {
                    fprintf(stderr, "FAIL guard find_byte hit leading=%d n=%zu got=%llu\n",
                            leading, n, (unsigned long long)hit);
                    return 15;
                }
            }
        }

        if (munmap(dmap, 2 * page) != 0 ||
            munmap(amap, 2 * page) != 0 ||
            munmap(bmap, 2 * page) != 0) {
            fprintf(stderr, "FAIL munmap\n");
            return 16;
        }
    }

    return 0;
}

int main(void) {
    int rc = test_basic_lengths();
    if (rc != 0) return rc;
    rc = test_guard_pages();
    if (rc != 0) return rc;
    printf("PASS C11 interop: add_bytes + find_byte verified across 11 lengths + leading/trailing PROT_NONE guard pages\n");
    return 0;
}
