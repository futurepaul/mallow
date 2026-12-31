#define _POSIX_C_SOURCE 200809L
#include "kernel.h"
#include <assert.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern void f(uint64_t, uint8_t *, size_t);
extern void split_bytes(uint64_t, uint8_t *, size_t);
extern void split_cells(uint64_t, const uint32_t *, size_t, uint32_t *, size_t);

// Reference sequential executor. Never form start + width until it fits.
void mw_par_for_paint(uint64_t width, uint32_t *fb, size_t n, uint32_t *scratch, size_t cap) {
    for (size_t i = 0, start = 0; start < n; ++i) {
        const size_t len = width < n - start ? width : n - start;
        assert(i < cap);
        paint(i, fb + start, len, scratch + i, 1);
        start += len;
    }
}

struct task {
    size_t first, workers, width, n, nitems;
    uint32_t *fb, *scratch;
    const uint32_t *items;
};

static void *run(void *p) {
    const struct task *t = p;
    const size_t count = t->n / t->width + (t->n % t->width != 0);
    for (size_t i = t->first; i < count; i += t->workers) {
        size_t start = i * t->width, left = t->n - start;
        raster_band(i, t->items, t->nitems, t->fb + start, left < t->width ? left : t->width,
                    t->scratch + i, 1);
    }
    return NULL;
}

static unsigned workers;
void mw_par_for_raster_band(uint64_t width, const uint32_t *items, size_t nitems, uint32_t *fb, size_t n,
                            uint32_t *scratch, size_t cap) {
    assert(width && n / width + (n % width != 0) <= cap);
    pthread_t ids[8];
    struct task jobs[8];
    for (unsigned i = 0; i < workers; ++i) {
        jobs[i] = (struct task){i, workers, width, n, nitems, fb, scratch, items};
        if (workers == 1) { run(&jobs[i]); return; }
        if (pthread_create(&ids[i], NULL, run, &jobs[i])) abort();
    }
    for (unsigned i = 0; i < workers; ++i)
        if (pthread_join(ids[i], NULL)) abort();
}

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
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
    uint32_t frame[17] = {0}, scratch[17] = {0};
    draw(frame, 17, scratch, 4);
    assert(frame[4] == 0 && scratch[1] == 0);
    draw(frame, 17, scratch, 5);
    for (size_t i = 0; i < 17; ++i) assert(frame[i] == i / 4 && scratch[i] == (i < 5 ? i : 0));

    const size_t n = argc > 1 ? 3840 * 2160 : 32771, width = 8191;
    (void)argv;
    uint32_t *one = malloc(n * 4), *eight = malloc(n * 4);
    uint32_t shared[8191];
    const size_t count = n / width + (n % width != 0);
    uint32_t *s1 = calloc(count, 4), *s8 = calloc(count, 4);
    assert(one && eight && s1 && s8);
    for (size_t i = 0; i < width; ++i) shared[i] = i * 13;
    for (size_t i = 0; i < n; ++i) one[i] = eight[i] = (uint32_t)i;
    workers = 1;
    double start = now();
    raster(shared, width, one, n, width, s1, count);
    double middle = now();
    workers = 8;
    raster(shared, width, eight, n, width, s8, count);
    double end = now();
    assert(memcmp(one, eight, n * 4) == 0);
    assert(memcmp(s1, s8, count * 4) == 0);
    for (size_t i = 0; i < count; ++i) assert(s1[i] == i + 1);
    for (size_t i = 0; i < n; ++i) {
        uint32_t v = i;
        for (unsigned k = 0; k < 128; ++k) v = v * 1664525u + 1013904223u;
        assert(one[i] == (v ^ shared[i % width]) + i / width);
    }
    printf("%zu elements match C and both executors, 1 thread %.3f ms, 8 threads %.3f ms, %.2fx\n",
           n, 1000*(middle-start), 1000*(end-middle), (middle-start)/(end-middle));
    free(s1);
    free(s8);
    free(one);
    free(eight);
}
