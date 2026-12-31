// The part of a verification host that does not depend on the target: read a
// scene, draw it, check the canaries, write the pixels, print the time.
//
//   HOST SCENE.bin OUT.rgba ROUNDS [ARTIFACT_DIR]
//
// Each host includes this once and defines the four target_* functions.
// The program prints one line, "<median ns> <device>".
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MUST(c) do { if (!(c)) { fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #c); exit(1); } } while (0)

typedef struct {
    uint32_t op, width, height, clip_x0, clip_y0, clip_x1, clip_y1, x, y, w, h, color, color2, radius, src_off, src_pitch;
} PaintCmd;
_Static_assert(sizeof(PaintCmd) == 64, "PaintCmd is 16 words");

enum { FILL_RECT, BLEND_OVER, LINEAR_GRAD, ROUNDED_RECT, GLYPH_BLIT, OPS };
__attribute__((unused)) static const char *const op_names[OPS] = {
    "fill_rect", "blend_over", "linear_grad", "rounded_rect", "glyph_blit",
};

// verify/blood/src/main.blood writes this file. `trail` asks for the
// framebuffer after every command instead of only the last one.
typedef struct {
    uint32_t width, height, cmd_count, image_len, mask_len, trail;
    const PaintCmd *cmds;
    const uint32_t *images, *pixels;
    const uint8_t *masks; // padded with zeros to a whole word
} Scene;

// The pixels sit between two runs of canary words in one allocation. 256 words
// keep the first pixel aligned for any storage-buffer binding.
enum { CANARIES = 256, CANARY = 0xA5C3965A };

// Set up the device and copy the commands, images and masks to it. Returns its name.
static const char *target_open(const Scene *s, size_t fb_words, const char *artifacts);
// Copy the framebuffer, canaries included, to and from the device.
static void target_write(const uint32_t *fb, size_t words);
static void target_read(uint32_t *fb, size_t words);
// Draw `count` commands in order and return when they have finished.
static void target_draw(const Scene *s, uint32_t first, uint32_t count);

// Workgroups to dispatch for one command: one per clip row.
__attribute__((unused)) static uint32_t gpu_rows(const PaintCmd *c) {
    uint32_t rows = c->clip_y1 > c->clip_y0 ? c->clip_y1 - c->clip_y0 : 0;
    return rows < 32767 ? rows : 32767;
}

static uint8_t *read_file(const char *path, size_t *size) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(1); }
    MUST(!fseek(f, 0, SEEK_END));
    long n = ftell(f);
    MUST(n >= 0 && !fseek(f, 0, SEEK_SET));
    uint8_t *data = malloc((size_t)n + 1);
    MUST(data && fread(data, 1, (size_t)n, f) == (size_t)n);
    data[n] = 0;
    fclose(f);
    *size = (size_t)n;
    return data;
}

static uint64_t now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

static int by_time(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static void save(FILE *out, uint32_t *fb, size_t words, size_t pixels) {
    target_read(fb, words);
    for (size_t i = 0; i < CANARIES; ++i) MUST(fb[i] == CANARY && fb[CANARIES + pixels + i] == CANARY);
    MUST(fwrite(fb + CANARIES, 4, pixels, out) == pixels);
}

int main(int argc, char **argv) {
    MUST(argc == 4 || argc == 5);
    size_t size;
    const uint8_t *file = read_file(argv[1], &size);
    const uint32_t *head = (const uint32_t *)file;
    MUST(size >= 32 && head[0] == 0x4E43534D && head[1] == 1);
    Scene s = { head[2], head[3], head[4], head[5], head[6], head[7], (const PaintCmd *)(file + 32), 0, 0, 0 };
    size_t pixels = (size_t)s.width * s.height, words = pixels + 2 * CANARIES;
    s.images = (const uint32_t *)(s.cmds + s.cmd_count);
    s.masks = (const uint8_t *)(s.images + s.image_len);
    s.pixels = (const uint32_t *)(s.masks + (s.mask_len + 3) / 4 * 4);
    MUST((const uint8_t *)(s.pixels + pixels) == file + size);

    uint32_t *start = malloc(words * 4), *fb = malloc(words * 4);
    MUST(start && fb);
    for (size_t i = 0; i < words; ++i) start[i] = CANARY;
    memcpy(start + CANARIES, s.pixels, pixels * 4);

    const char *device = target_open(&s, words, argc == 5 ? argv[4] : ".");
    FILE *out = fopen(argv[2], "wb");
    if (!out) { perror(argv[2]); return 1; }
    uint32_t rounds = s.trail ? 1 : (uint32_t)strtoul(argv[3], NULL, 10);
    MUST(rounds > 0);
    uint64_t *times = malloc(rounds * sizeof *times);
    MUST(times);
    for (uint32_t r = 0; r < rounds; ++r) {
        target_write(start, words);
        uint64_t begin = now_ns();
        if (s.trail) {
            for (uint32_t i = 0; i < s.cmd_count; ++i) {
                target_draw(&s, i, 1);
                save(out, fb, words, pixels);
            }
        } else {
            target_draw(&s, 0, s.cmd_count);
        }
        times[r] = now_ns() - begin;
    }
    if (!s.trail) save(out, fb, words, pixels);
    MUST(!fclose(out));
    qsort(times, rounds, sizeof *times, by_time);
    printf("%llu %s\n", (unsigned long long)times[rounds / 2], device);
    return 0;
}
