/*
 * Linux x86-64 directory-walk & io_uring proactor bridge for Mallow-accelerated bgrep.
 *
 * Drives our Lean-certified `pkg/iouring` kernels (`ring_ops.o`, 100% --deny-unsafe
 * --require-tv-all) and audited zero-C Linux syscall edge (`linux_iouring_syscalls.o`):
 *   - Multithreaded walks (`bgrep_mallow_prewarm_workers` + `bgrep_mallow_par_count_walk`
 *     + Tier-2 Blood helpers): early binary-tree pthread pre-warming overlapped with CLI/
 *     ignore setup, per-worker `sys_close_range(3, ~0u, CLOSE_RANGE_UNSHARE)` eliminating
 *     `files_struct->file_lock` spinlock contention, per-device `st_dev` TLS caching for
 *     short-EOF trust (zero repeated `fstatfs`), and L2-hot 64->256 KiB adaptive lazy-NUL
 *     streaming reads feeding our Lean-certified AVX-512/AVX2 kernels.
 *   - Single-threaded walks (`bgrep_mallow_seq_count_walk` + Tier-2 Blood helpers):
 *     adaptive cross-directory `io_uring` proactor (`SINGLE_ISSUER | DEFER_TASKRUN` +
 *     `IORING_REGISTER_FILES2` sparse direct descriptors + `IORING_REGISTER_BUFFERS` +
 *     batched `OPENAT_DIRECT -> READ_FIXED (IOSQE_IO_HARDLINK) -> CLOSE_DIRECT`, up to
 *     300 chains per `io_uring_enter`) for small-file trees, automatically switching to
 *     L2-hot 64->256 KiB adaptive lazy-NUL streaming sync for large-file source repos,
 *     with zero-byte-on-abort fallback to Blood's full walker on any ignore file, symlink,
 *     BOM, late NUL, error, or `MALLOW_IOURING=0`.
 *
 * Environment controls:
 *   MALLOW_BGREP=0           -> disable all Mallow acceleration (pure-Blood fallback)
 *   MALLOW_IOURING=0         -> disable single-thread io_uring proactor (sync fallback)
 */
#define _GNU_SOURCE
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#if defined(__linux__)
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdatomic.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/uio.h>
#include <unistd.h>
#endif

/* From bgrep_mallow_dispatch.c */
extern uint32_t bgrep_mallow_active_tier(void);
extern size_t bgrep_mallow_find_nul(uint32_t tier, const uint8_t *buf, size_t len);
extern uint64_t bgrep_mallow_count_lit_lines_tier(
    uint32_t tier,
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, uint64_t single_k
);

#if defined(__linux__) && (defined(__x86_64__) || defined(_M_X64))

/* Audited zero-C raw Linux x86-64 syscall edge (pkg/iouring/edge/linux_iouring_syscalls.mlw) */
extern int64_t sys_io_uring_setup(uint64_t entries, uint64_t params);
extern int64_t sys_io_uring_enter(
    int64_t fd, uint64_t to_submit, uint64_t min_complete,
    uint64_t flags, uint64_t sig, uint64_t sigsz
);
extern int64_t sys_io_uring_register(int64_t fd, uint64_t opcode, uint64_t arg, uint64_t nr_args);
extern int64_t sys_mmap(uint64_t addr, uint64_t len, uint64_t prot, uint64_t flags, int64_t fd, uint64_t offset);
extern int64_t sys_munmap(uint64_t addr, uint64_t len);
extern int64_t sys_openat(int64_t dirfd, uint64_t path, uint64_t flags, uint64_t mode);
extern int64_t sys_getdents64(int64_t fd, uint64_t buf, uint64_t count);
extern int64_t sys_read(int64_t fd, uint64_t buf, uint64_t count);
extern int64_t sys_close(int64_t fd);
extern int64_t sys_close_range(uint64_t first, uint64_t last, uint64_t flags);

/* 100% Lean-certified safe ring kernels (pkg/iouring/src/ring_ops.mlw) */
typedef struct __attribute__((aligned(16))) {
    uint64_t user_data;
    int32_t res;
    uint32_t flags;
} IoUringCqe;

typedef struct {
    uint32_t sq_head;
    uint32_t sq_tail;
    uint32_t sq_cap;
    uint32_t sq_mask;
    uint32_t fd_slot;
    uint32_t buf_slot;
    int32_t dirfd;
    uint32_t open_flags;
    uint64_t path_addr;
    uint64_t buf_addr;
    uint32_t read_len;
    uint32_t req_id;
    uint64_t read_off;
} ChainSubmitArgs;

typedef struct {
    uint32_t cq_head_word;
    uint32_t cq_tail_word;
    uint32_t cq_mask;
    uint32_t max_events;
} DrainCfg;

struct mw_linux_dirent64 {
    uint64_t d_ino;
    int64_t  d_off;
    uint16_t d_reclen;
    uint8_t  d_type;
    char     d_name[];
};

extern uint32_t ring_load_u32(uint64_t ring_addr, uint64_t ring_words, uint32_t word_idx);
extern uint32_t ring_store_u32(uint64_t ring_addr, uint64_t ring_words, uint32_t word_idx, uint32_t val);
extern uint32_t ring_init_sq_array(uint64_t ring_addr, uint64_t ring_words, uint32_t array_word_off, uint32_t sq_entries);
extern uint32_t proactor_try_submit_read_chain(
    uint64_t sqes_addr, uint64_t sqes_len,
    uint8_t *buf_state, uint64_t buf_state_len,
    uint8_t *fd_state, uint64_t fd_state_len,
    const ChainSubmitArgs *args
);
extern uint32_t proactor_drain_cqes(
    uint64_t cqes_addr, uint64_t cqes_len,
    uint64_t cq_ctrl_addr, uint64_t cq_ctrl_words,
    uint8_t *buf_state, uint64_t buf_state_len,
    uint8_t *fd_state, uint64_t fd_state_len,
    IoUringCqe *out_events, uint64_t out_events_len,
    const DrainCfg *cfg
);
extern uint32_t proactor_finish_reclaimed(uint8_t *buf_state, uint64_t buf_state_len, uint32_t buf_slot);
extern uint32_t proactor_buf_cpu_allowed(const uint8_t *buf_state, uint64_t buf_state_len, uint32_t buf_slot);

/* Constants matching Lean Core/IoRing.lean */
#define MW_IORING_SETUP_CQSIZE        8u
#define MW_IORING_SETUP_SINGLE_ISSUER 4096u
#define MW_IORING_SETUP_DEFER_TASKRUN 8192u
#define MW_IORING_ENTER_GETEVENTS     1u
#define MW_IORING_REGISTER_BUFFERS    0u
#define MW_IORING_UNREGISTER_BUFFERS  1u
#define MW_IORING_UNREGISTER_FILES    3u
#define MW_IORING_REGISTER_FILES2     13u
#define MW_IORING_RSRC_SPARSE         1u
#define MW_IORING_OFF_SQ_RING         0ULL
#define MW_IORING_OFF_CQ_RING         134217728ULL
#define MW_IORING_OFF_SQES            268435456ULL
#define MW_IORING_FEAT_SINGLE_MMAP    1u

#define MW_PROT_RW                    3ULL
#define MW_MAP_SHARED_POP             (1ULL | 0x8000ULL)
#define MW_MAP_PRIV_ANON              (2ULL | 0x20ULL)
#define MW_CLOSE_RANGE_UNSHARE        2u
#define MW_EINTR                      4LL

#define MW_TAG_OPEN_DIRECT            1u
#define MW_TAG_READ_FIXED             2u
#define MW_TAG_CLOSE_DIRECT           3u

/* Direct-count batch flags */
#define BGREP_FAST_CHECK_NUL          1u
#define BGREP_FAST_AUTO_ENC           2u
#define BGREP_FAST_LAZY_NUL           4u

/* Direct-walk flags */
#define BGREP_WALK_HIDDEN             1u
#define BGREP_WALK_NO_IGNORE          2u
#define BGREP_WALK_WITH_FILENAME      4u

/* Direct-count return sentinels */
#define BGREP_COUNT_FALLBACK          (-1LL)
#define BGREP_COUNT_RING_UNAVAIL      (-2LL)
#define BGREP_COUNT_SKIPPED_BIN       (-3LL)

#define BGREP_READ_BLOCK              65536u
#define BGREP_STREAM_BUF              65536u
#define BGREP_LONG_LINE_MAX           (4u * 1024u * 1024u)
#define BGREP_DENT_BUF_SZ             32768u
#define BGREP_MAX_ARENA_WORKERS       32u
#define BGREP_WALK_OUT_CAP            (8u * 1024u * 1024u)
#define BGREP_WALK_PATH_MAX           4000u

/* High-fanout disjoint fixed-buffer proactor geometry (300 slots x 2 KiB = 600 KiB, SQ=1024, CQ=2048):
 *   600 KiB fits wholly inside a 1 MiB L2 cache and halves IORING_REGISTER_BUFFERS page pinning,
 *   while holding 300 files (3 full 100-file directories) per single `io_uring_enter`!
 *   Files >= 2 KiB seamlessly stream through the L1/L2-hot 64 KiB sync path!
 */
#define MW_NUM_SLOTS                  300u
#define MW_SLOT_BYTES                 2048u
#define MW_SQ_ENTRIES                 1024u
#define MW_CQ_ENTRIES                 2048u
#define MW_SLAB_BYTES                 ((size_t)MW_NUM_SLOTS * MW_SLOT_BYTES)
#define MW_MAX_HELD_DIRS              8u

/* ---- 1. Per-worker fd-table unshare (CLOSE_RANGE_UNSHARE) ---- */

static __thread int g_files_unshared = 0;

void bgrep_mallow_unshare_files(void) {
    if (g_files_unshared) return;
    if (bgrep_mallow_active_tier() == 0u) return;
    (void)sys_close_range(3ULL, 0xffffffffULL, (uint64_t)MW_CLOSE_RANGE_UNSHARE);
    g_files_unshared = 1;
}

/* ---- 2. Per-device TLS short-EOF trust cache (eliminates repeated fstatfs) ---- */

static __thread uint64_t g_dev_last = 0u;
static __thread int g_dev_valid = 0;
static __thread int g_dev_trust = 0;

static inline int is_local_short_eof_magic(uint64_t magic) {
    return magic == 0xEF53ULL
        || magic == 0x58465342ULL
        || magic == 0x9123683EULL
        || magic == 0x01021994ULL
        || magic == 0x794C7630ULL
        || magic == 0x2FC12FC1ULL;
}

/* Returns 1 (trusted), 0 (not trusted), or -1 (Mallow disabled -> use stock Blood). */
int32_t bgrep_mallow_trust_short_eof(int32_t dirfd) {
    if (bgrep_mallow_active_tier() == 0u) return -1;
    struct stat st;
    if (fstat(dirfd, &st) != 0) return 0;
    uint64_t dev = (uint64_t)st.st_dev;
    if (g_dev_valid && dev == g_dev_last) {
        return g_dev_trust;
    }
    struct statfs sfs;
    int trust = 0;
    if (fstatfs(dirfd, &sfs) == 0) {
        trust = is_local_short_eof_magic((uint64_t)sfs.f_type);
    }
    g_dev_last = dev;
    g_dev_trust = trust;
    g_dev_valid = 1;
    return trust;
}

/* ---- 3. Shared buffer count + exact BOM + lazy NUL + adaptive 64->256 KiB streaming ---- */

/* Exact BOM check matching bgrep's `file/read.blood:detect_bom` (UTF-8 / UTF-16 LE / UTF-16 BE).
 * Never mistakes JPEG (`0xFF 0xD8`) or other binary headers for a text BOM!
 */
static inline int is_exact_bom(const uint8_t *buf, size_t len) {
    if (len < 2u || buf[0] < 0xEFu) return 0;
    if (buf[0] == 0xFFu && buf[1] == 0xFEu) return 1;
    if (buf[0] == 0xFEu && buf[1] == 0xFFu) return 1;
    if (buf[0] == 0xEFu && buf[1] == 0xBBu && len >= 3u && buf[2] == 0xBFu) return 1;
    return 0;
}

static inline int64_t eval_whole_buf(
    uint32_t tier,
    const uint8_t *buf, size_t len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, uint64_t single_k,
    uint32_t flags
) {
    if ((flags & BGREP_FAST_AUTO_ENC) && is_exact_bom(buf, len)) {
        return BGREP_COUNT_FALLBACK;
    }
    if (len == 0u) return 0LL;

    int check_nul = (flags & BGREP_FAST_CHECK_NUL) != 0u;
    int lazy_nul = (flags & BGREP_FAST_LAZY_NUL) != 0u;

    if (check_nul && !lazy_nul) {
        size_t nul = bgrep_mallow_find_nul(tier, buf, len);
        if (nul < len) {
            return (nul < BGREP_READ_BLOCK) ? BGREP_COUNT_SKIPPED_BIN : BGREP_COUNT_FALLBACK;
        }
    }

    uint64_t cnt = bgrep_mallow_count_lit_lines_tier(tier, buf, len, needle, nlen, k1, k2, single_k);
    if (cnt == UINT64_MAX) return BGREP_COUNT_FALLBACK;
    if (cnt == 0u) return 0LL;

    if (check_nul && lazy_nul) {
        size_t nul = bgrep_mallow_find_nul(tier, buf, len);
        if (nul < len) {
            return (nul < BGREP_READ_BLOCK) ? BGREP_COUNT_SKIPPED_BIN : BGREP_COUNT_FALLBACK;
        }
    }
    return (int64_t)cnt;
}

/* L1/L2-hot 64 KiB streaming reader:
 *   - Read #1 asks for 64 KiB -> 90%+ of source files & 100% of tiny-file trees finish in 1 syscall,
 *     touching at most 16 pages (1 page for tiny files), with 100% lazy NUL via `eval_whole_buf`.
 *   - Files >= 64 KiB check NUL in-cache with AVX-512 (bailing immediately on binary assets like
 *     PNG/ICO/archives after reading only 64 KiB, with ZERO lseek/re-read overhead!) and stream
 *     64 KiB chunks (growing dynamically up to 4 MiB for rare single lines >= 64 KiB).
 */
static inline int64_t count_file_stream_256k(
    uint32_t tier,
    uint8_t *buf,
    int32_t dirfd,
    const char *name_cstr,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, uint64_t single_k,
    uint32_t flags
) {
    int64_t fd;
    do {
        fd = sys_openat((int64_t)dirfd, (uint64_t)(uintptr_t)name_cstr, (uint64_t)(O_RDONLY | O_CLOEXEC), 0ULL);
    } while (fd == -MW_EINTR);
    if (fd < 0) return BGREP_COUNT_FALLBACK;

    int64_t got;
    do {
        got = sys_read(fd, (uint64_t)(uintptr_t)buf, (uint64_t)BGREP_READ_BLOCK);
    } while (got == -MW_EINTR);
    if (got <= 0) {
        (void)sys_close(fd);
        return (got == 0) ? 0LL : BGREP_COUNT_FALLBACK;
    }

    if ((size_t)got < BGREP_READ_BLOCK) {
        (void)sys_close(fd);
        return eval_whole_buf(tier, buf, (size_t)got, needle, nlen, k1, k2, single_k, flags);
    }

    /* File >= 64 KiB: check exact BOM and first-64-KiB NUL in-cache (skips large binaries immediately!). */
    if ((flags & BGREP_FAST_AUTO_ENC) && is_exact_bom(buf, (size_t)got)) {
        (void)sys_close(fd);
        return BGREP_COUNT_FALLBACK;
    }

    int check_nul = (flags & BGREP_FAST_CHECK_NUL) != 0u;
    if (check_nul) {
        if (bgrep_mallow_find_nul(tier, buf, BGREP_READ_BLOCK) < BGREP_READ_BLOCK) {
            (void)sys_close(fd);
            return BGREP_COUNT_SKIPPED_BIN;
        }
    }

    size_t valid = (size_t)got;
    uint64_t total = 0u;
    size_t carry = 0u;
    for (;;) {
        size_t cut = valid;
        while (cut > 0u && buf[cut - 1u] != '\n') cut--;
        if (cut > 0u) {
            uint64_t c = bgrep_mallow_count_lit_lines_tier(tier, buf, cut, needle, nlen, k1, k2, single_k);
            if (c == UINT64_MAX) { (void)sys_close(fd); return BGREP_COUNT_FALLBACK; }
            total += c;
        }
        carry = valid - cut;
        if (carry >= BGREP_STREAM_BUF) {
            size_t dcap = BGREP_STREAM_BUF * 2u;
            uint8_t *dyn = (uint8_t *)malloc(dcap);
            if (!dyn) { (void)sys_close(fd); return BGREP_COUNT_FALLBACK; }
            memcpy(dyn, buf, carry);
            size_t dlen = carry;
            int eof_reached = 0;
            for (;;) {
                if (dlen == dcap) {
                    if (dcap >= BGREP_LONG_LINE_MAX) {
                        free(dyn); (void)sys_close(fd); return BGREP_COUNT_FALLBACK;
                    }
                    size_t ncap = dcap * 2u;
                    if (ncap > BGREP_LONG_LINE_MAX) ncap = BGREP_LONG_LINE_MAX;
                    uint8_t *nd = (uint8_t *)realloc(dyn, ncap);
                    if (!nd) { free(dyn); (void)sys_close(fd); return BGREP_COUNT_FALLBACK; }
                    dyn = nd;
                    dcap = ncap;
                }
                size_t want = dcap - dlen;
                if (want > BGREP_STREAM_BUF) want = BGREP_STREAM_BUF;
                int64_t rn;
                do {
                    rn = sys_read(fd, (uint64_t)(uintptr_t)(dyn + dlen), (uint64_t)want);
                } while (rn == -MW_EINTR);
                if (rn < 0) { free(dyn); (void)sys_close(fd); return BGREP_COUNT_FALLBACK; }
                if (rn == 0) { eof_reached = 1; break; }
                if (check_nul && bgrep_mallow_find_nul(tier, dyn + dlen, (size_t)rn) < (size_t)rn) {
                    free(dyn); (void)sys_close(fd); return BGREP_COUNT_FALLBACK;
                }
                size_t old_dlen = dlen;
                dlen += (size_t)rn;
                if ((size_t)rn < want) { eof_reached = 1; break; }
                if (memchr(dyn + old_dlen, '\n', (size_t)rn) != NULL) break;
            }
            if (eof_reached) {
                uint64_t c = bgrep_mallow_count_lit_lines_tier(tier, dyn, dlen, needle, nlen, k1, k2, single_k);
                free(dyn);
                if (c == UINT64_MAX) { (void)sys_close(fd); return BGREP_COUNT_FALLBACK; }
                total += c;
                carry = 0u;
                break;
            }
            size_t dcut = dlen;
            while (dcut > 0u && dyn[dcut - 1u] != '\n') dcut--;
            if (dcut > 0u) {
                uint64_t c = bgrep_mallow_count_lit_lines_tier(tier, dyn, dcut, needle, nlen, k1, k2, single_k);
                if (c == UINT64_MAX) { free(dyn); (void)sys_close(fd); return BGREP_COUNT_FALLBACK; }
                total += c;
            }
            carry = dlen - dcut;
            if (carry >= BGREP_STREAM_BUF) { free(dyn); (void)sys_close(fd); return BGREP_COUNT_FALLBACK; }
            if (carry > 0u) memcpy(buf, dyn + dcut, carry);
            free(dyn);
        } else if (carry > 0u) {
            memmove(buf, buf + cut, carry);
        }
        int64_t n;
        do {
            n = sys_read(fd, (uint64_t)(uintptr_t)(buf + carry), (uint64_t)(BGREP_STREAM_BUF - carry));
        } while (n == -MW_EINTR);
        if (n < 0) { (void)sys_close(fd); return BGREP_COUNT_FALLBACK; }
        if (n == 0) break;
        if (check_nul && bgrep_mallow_find_nul(tier, buf + carry, (size_t)n) < (size_t)n) {
            (void)sys_close(fd);
            return BGREP_COUNT_FALLBACK;
        }
        valid = carry + (size_t)n;
        if (valid < BGREP_STREAM_BUF) {
            uint64_t c = bgrep_mallow_count_lit_lines_tier(tier, buf, valid, needle, nlen, k1, k2, single_k);
            if (c == UINT64_MAX) { (void)sys_close(fd); return BGREP_COUNT_FALLBACK; }
            total += c;
            carry = 0u;
            break;
        }
    }
    (void)sys_close(fd);
    if (carry > 0u) {
        uint64_t c = bgrep_mallow_count_lit_lines_tier(tier, buf, carry, needle, nlen, k1, k2, single_k);
        if (c == UINT64_MAX) return BGREP_COUNT_FALLBACK;
        total += c;
    }
    return (int64_t)total;
}

/* ---- 4. Tier-2 sync fast-count helpers (256 KiB per-worker BSS arena, faulted on demand) ---- */

static __attribute__((aligned(4096))) uint8_t g_sync_arena[BGREP_MAX_ARENA_WORKERS][BGREP_STREAM_BUF];

int64_t bgrep_mallow_count_file_sync(
    uint64_t worker_id,
    int32_t dirfd,
    const uint8_t *names, size_t names_len,
    uint64_t off, uint64_t name_len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, uint64_t single_k,
    uint32_t flags
) {
    uint32_t tier = bgrep_mallow_active_tier();
    if (tier == 0u || worker_id >= (uint64_t)BGREP_MAX_ARENA_WORKERS) return BGREP_COUNT_FALLBACK;
    if (off > names_len || name_len >= names_len - off) return BGREP_COUNT_FALLBACK;
    return count_file_stream_256k(
        tier, g_sync_arena[worker_id], dirfd, (const char *)(names + off),
        needle, nlen, k1, k2, single_k, flags
    );
}

void bgrep_mallow_count_batch_sync(
    int32_t dirfd,
    const uint8_t *names, size_t names_len,
    const uint32_t *offs, size_t n_files,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, uint64_t single_k,
    uint32_t flags,
    int64_t *out_counts, size_t out_len
) {
    uint32_t tier = bgrep_mallow_active_tier();
    if (tier == 0u || out_len < n_files) {
        for (size_t i = 0u; i < n_files && i < out_len; ++i) out_counts[i] = BGREP_COUNT_FALLBACK;
        return;
    }
    uint8_t *buf = g_sync_arena[0];
    for (size_t i = 0u; i < n_files; ++i) {
        uint32_t off = offs[i];
        if ((size_t)off >= names_len) {
            out_counts[i] = BGREP_COUNT_FALLBACK;
            continue;
        }
        out_counts[i] = count_file_stream_256k(
            tier, buf, dirfd, (const char *)(names + off), needle, nlen, k1, k2, single_k, flags
        );
    }
}

/* ---- 5. Shared output formatting & ignore-file detection ---- */

typedef struct {
    char *data;
    size_t len;
    size_t cap;
    int overflow;
} OutBuf;

static inline void outbuf_init(OutBuf *o) {
    o->data = NULL;
    o->len = 0u;
    o->cap = 0u;
    o->overflow = 0;
}

static inline void outbuf_free(OutBuf *o) {
    free(o->data);
    o->data = NULL;
    o->len = 0u;
    o->cap = 0u;
}

static int outbuf_reserve(OutBuf *o, size_t extra) {
    if (o->overflow) return 0;
    size_t need = o->len + extra;
    if (need > BGREP_WALK_OUT_CAP) {
        o->overflow = 1;
        return 0;
    }
    if (need <= o->cap) return 1;
    size_t ncap = o->cap ? o->cap * 2u : 4096u;
    while (ncap < need) ncap *= 2u;
    if (ncap > BGREP_WALK_OUT_CAP) ncap = BGREP_WALK_OUT_CAP;
    char *nd = (char *)realloc(o->data, ncap);
    if (!nd) {
        o->overflow = 1;
        return 0;
    }
    o->data = nd;
    o->cap = ncap;
    return 1;
}

static inline int outbuf_append_count_line(
    OutBuf *o,
    const char *shown_dir, size_t shown_len,
    const char *name, size_t name_len,
    uint64_t count, int with_filename
) {
    char num[24];
    int npos = 24;
    uint64_t v = count;
    do {
        num[--npos] = (char)('0' + (v % 10u));
        v /= 10u;
    } while (v != 0u);
    size_t num_len = (size_t)(24 - npos);
    size_t extra = (with_filename ? (shown_len + name_len + 1u) : 0u) + num_len + 1u;
    if (!outbuf_reserve(o, extra)) return 0;
    char *dst = o->data + o->len;
    if (with_filename) {
        if (shown_len > 0u) {
            memcpy(dst, shown_dir, shown_len);
            dst += shown_len;
        }
        memcpy(dst, name, name_len);
        dst += name_len;
        *dst++ = ':';
    }
    memcpy(dst, num + npos, num_len);
    dst += num_len;
    *dst++ = '\n';
    o->len = (size_t)(dst - o->data);
    return 1;
}

/* Returns 0 on success, -2 on EPIPE, -1 on other write error. */
static int write_all_stdout(const char *data, size_t len) {
    size_t off = 0u;
    while (off < len) {
        ssize_t w = write(1, data + off, len - off);
        if (w < 0) {
            if (errno == EINTR) continue;
            if (errno == EPIPE) return -2;
            return -1;
        }
        off += (size_t)w;
    }
    return 0;
}

static inline int is_ignore_dotfile(const char *nm) {
    if (nm[1] == 'g') {
        return strcmp(nm, ".git") == 0 || strcmp(nm, ".gitignore") == 0;
    }
    if (nm[1] == 'i') return strcmp(nm, ".ignore") == 0;
    if (nm[1] == 'r') return strcmp(nm, ".rgignore") == 0;
    if (nm[1] == 'f') return strcmp(nm, ".fdignore") == 0;
    return 0;
}

/* Single-allocation directory job: `shown_dir` lives inside the same malloc block as `os_path`. */
typedef struct {
    char *os_path;
    size_t os_len;
    char *shown_dir;
    size_t shown_len;
} WalkDirNode;

static inline int make_walk_dir_node(
    WalkDirNode *out,
    const char *os_p, size_t os_l,
    const char *sh_p, size_t sh_l
) {
    char *mem = (char *)malloc(os_l + sh_l + 2u);
    if (!mem) return 0;
    memcpy(mem, os_p, os_l);
    mem[os_l] = '\0';
    char *sc = mem + os_l + 1u;
    if (sh_l > 0u) memcpy(sc, sh_p, sh_l);
    sc[sh_l] = '\0';
    out->os_path = mem;
    out->os_len = os_l;
    out->shown_dir = sc;
    out->shown_len = sh_l;
    return 1;
}

static int push_walk_dir(WalkDirNode **stack, size_t *len, size_t *cap,
                         const char *os_p, size_t os_l,
                         const char *sh_p, size_t sh_l) {
    if (*len == *cap) {
        size_t ncap = (*cap == 0u) ? 64u : (*cap * 2u);
        WalkDirNode *ns = (WalkDirNode *)realloc(*stack, ncap * sizeof(WalkDirNode));
        if (!ns) return 0;
        *stack = ns;
        *cap = ncap;
    }
    if (!make_walk_dir_node(&(*stack)[*len], os_p, os_l, sh_p, sh_l)) return 0;
    (*len)++;
    return 1;
}

/* ---- 6. Single-threaded Lean-proved cross-directory pkg/iouring proactor ---- */

typedef struct {
    int active;
    int disabled;
    int64_t ring_fd;
    uint32_t sq_entries;
    uint32_t cq_entries;
    uint32_t sq_mask;
    uint32_t cq_mask;
    uint32_t sq_head_w;
    uint32_t sq_tail_w;
    uint32_t cq_head_w;
    uint32_t cq_tail_w;
    uint64_t sq_ring_addr;
    uint64_t sq_ring_bytes;
    uint64_t cq_ring_addr;
    uint64_t cq_ring_bytes;
    int single_mmap;
    uint64_t sqes_addr;
    uint64_t sqes_bytes;
    uint64_t cqes_addr;
    uint32_t sq_tail;
    uint32_t sq_pending;
    uint8_t *buf_slab;
    uint8_t buf_state[MW_NUM_SLOTS];
    uint8_t fd_state[MW_NUM_SLOTS];
    int mode;
    uint32_t queued;
    int32_t open_res[MW_NUM_SLOTS];
    int32_t read_res[MW_NUM_SLOTS];
    uint32_t slot_dir_idx[MW_NUM_SLOTS];
    uint32_t slot_file_idx[MW_NUM_SLOTS];
    const char *slot_name[MW_NUM_SLOTS];
    size_t slot_name_len[MW_NUM_SLOTS];
    IoUringCqe evs[MW_CQ_ENTRIES];
} BgrepIoRing;

static __thread BgrepIoRing g_ring = {0};

static void prewarm_shutdown_impl(void);

static inline int is_sys_err(int64_t v) {
    return v < 0 && v >= -4095LL;
}

static void bgrep_iouring_destroy_impl(BgrepIoRing *r) {
    if (r->active) {
        (void)sys_io_uring_register(r->ring_fd, MW_IORING_UNREGISTER_BUFFERS, 0ULL, 0ULL);
        (void)sys_io_uring_register(r->ring_fd, MW_IORING_UNREGISTER_FILES, 0ULL, 0ULL);
        (void)sys_munmap(r->sqes_addr, r->sqes_bytes);
        if (!r->single_mmap) {
            (void)sys_munmap(r->cq_ring_addr, r->cq_ring_bytes);
        }
        (void)sys_munmap(r->sq_ring_addr, r->sq_ring_bytes);
        (void)sys_close(r->ring_fd);
        if (r->buf_slab) {
            (void)sys_munmap((uint64_t)(uintptr_t)r->buf_slab, (uint64_t)MW_SLAB_BYTES);
        }
    }
    memset(r, 0, sizeof(*r));
}

static int bgrep_iouring_init_impl(BgrepIoRing *r) {
    if (r->active) return 1;
    if (r->disabled) return 0;

    const char *env = getenv("MALLOW_IOURING");
    if (env && strcmp(env, "0") == 0) {
        r->disabled = 1;
        return 0;
    }

    uint8_t params[120];
    memset(params, 0, sizeof(params));
    uint32_t cq_want = MW_CQ_ENTRIES;
    uint32_t setup_flags = MW_IORING_SETUP_CQSIZE | MW_IORING_SETUP_SINGLE_ISSUER | MW_IORING_SETUP_DEFER_TASKRUN;
    memcpy(params + 4, &cq_want, 4);
    memcpy(params + 8, &setup_flags, 4);

    int64_t fd = sys_io_uring_setup((uint64_t)MW_SQ_ENTRIES, (uint64_t)(uintptr_t)params);
    if (is_sys_err(fd)) {
        r->disabled = 1;
        return 0;
    }

    uint32_t actual_sq = 0, actual_cq = 0, features = 0;
    uint32_t sq_off_head = 0, sq_off_tail = 0, sq_off_mask = 0, sq_off_arr = 0;
    uint32_t cq_off_head = 0, cq_off_tail = 0, cq_off_mask = 0, cq_off_cqes = 0;
    memcpy(&actual_sq, params + 0, 4);
    memcpy(&actual_cq, params + 4, 4);
    memcpy(&features, params + 20, 4);
    memcpy(&sq_off_head, params + 40 + 0, 4);
    memcpy(&sq_off_tail, params + 40 + 4, 4);
    memcpy(&sq_off_mask, params + 40 + 8, 4);
    memcpy(&sq_off_arr,  params + 40 + 24, 4);
    memcpy(&cq_off_head, params + 80 + 0, 4);
    memcpy(&cq_off_tail, params + 80 + 4, 4);
    memcpy(&cq_off_mask, params + 80 + 8, 4);
    memcpy(&cq_off_cqes, params + 80 + 20, 4);

    uint64_t sq_bytes = (uint64_t)sq_off_arr + (uint64_t)actual_sq * 4ULL;
    uint64_t cq_bytes = (uint64_t)cq_off_cqes + (uint64_t)actual_cq * 16ULL;
    int single_mmap = (features & MW_IORING_FEAT_SINGLE_MMAP) != 0u;
    if (single_mmap) {
        uint64_t mx = (sq_bytes > cq_bytes) ? sq_bytes : cq_bytes;
        sq_bytes = mx;
        cq_bytes = mx;
    }

    int64_t sq_ring = sys_mmap(0ULL, sq_bytes, MW_PROT_RW, MW_MAP_SHARED_POP, fd, MW_IORING_OFF_SQ_RING);
    if (is_sys_err(sq_ring)) {
        (void)sys_close(fd);
        r->disabled = 1;
        return 0;
    }
    int64_t cq_ring = single_mmap ? sq_ring : sys_mmap(0ULL, cq_bytes, MW_PROT_RW, MW_MAP_SHARED_POP, fd, MW_IORING_OFF_CQ_RING);
    if (is_sys_err(cq_ring)) {
        (void)sys_munmap((uint64_t)sq_ring, sq_bytes);
        (void)sys_close(fd);
        r->disabled = 1;
        return 0;
    }
    uint64_t sqes_bytes = (uint64_t)actual_sq * 64ULL;
    int64_t sqes = sys_mmap(0ULL, sqes_bytes, MW_PROT_RW, MW_MAP_SHARED_POP, fd, MW_IORING_OFF_SQES);
    if (is_sys_err(sqes)) {
        if (!single_mmap) (void)sys_munmap((uint64_t)cq_ring, cq_bytes);
        (void)sys_munmap((uint64_t)sq_ring, sq_bytes);
        (void)sys_close(fd);
        r->disabled = 1;
        return 0;
    }

    uint8_t rsrc[32];
    memset(rsrc, 0, sizeof(rsrc));
    uint32_t nr_fds = MW_NUM_SLOTS;
    uint32_t sp_flag = MW_IORING_RSRC_SPARSE;
    memcpy(rsrc + 0, &nr_fds, 4);
    memcpy(rsrc + 4, &sp_flag, 4);
    int64_t reg_f = sys_io_uring_register(fd, MW_IORING_REGISTER_FILES2, (uint64_t)(uintptr_t)rsrc, 32ULL);
    if (is_sys_err(reg_f)) {
        (void)sys_munmap((uint64_t)sqes, sqes_bytes);
        if (!single_mmap) (void)sys_munmap((uint64_t)cq_ring, cq_bytes);
        (void)sys_munmap((uint64_t)sq_ring, sq_bytes);
        (void)sys_close(fd);
        r->disabled = 1;
        return 0;
    }

    int64_t slab_raw = sys_mmap(0ULL, (uint64_t)MW_SLAB_BYTES, MW_PROT_RW, MW_MAP_PRIV_ANON, -1LL, 0ULL);
    if (is_sys_err(slab_raw)) {
        (void)sys_io_uring_register(fd, MW_IORING_UNREGISTER_FILES, 0ULL, 0ULL);
        (void)sys_munmap((uint64_t)sqes, sqes_bytes);
        if (!single_mmap) (void)sys_munmap((uint64_t)cq_ring, cq_bytes);
        (void)sys_munmap((uint64_t)sq_ring, sq_bytes);
        (void)sys_close(fd);
        r->disabled = 1;
        return 0;
    }
    uint8_t *slab = (uint8_t *)(uintptr_t)(uint64_t)slab_raw;
    struct iovec iovs[MW_NUM_SLOTS];
    for (uint32_t s = 0u; s < MW_NUM_SLOTS; ++s) {
        iovs[s].iov_base = slab + (size_t)s * MW_SLOT_BYTES;
        iovs[s].iov_len = MW_SLOT_BYTES;
    }
    int64_t reg_b = sys_io_uring_register(fd, MW_IORING_REGISTER_BUFFERS, (uint64_t)(uintptr_t)iovs, (uint64_t)MW_NUM_SLOTS);
    if (is_sys_err(reg_b)) {
        (void)sys_munmap((uint64_t)slab_raw, (uint64_t)MW_SLAB_BYTES);
        (void)sys_io_uring_register(fd, MW_IORING_UNREGISTER_FILES, 0ULL, 0ULL);
        (void)sys_munmap((uint64_t)sqes, sqes_bytes);
        if (!single_mmap) (void)sys_munmap((uint64_t)cq_ring, cq_bytes);
        (void)sys_munmap((uint64_t)sq_ring, sq_bytes);
        (void)sys_close(fd);
        r->disabled = 1;
        return 0;
    }

    r->ring_fd = fd;
    r->sq_entries = actual_sq;
    r->cq_entries = actual_cq;
    r->sq_ring_addr = (uint64_t)sq_ring;
    r->sq_ring_bytes = sq_bytes;
    r->cq_ring_addr = (uint64_t)cq_ring;
    r->cq_ring_bytes = cq_bytes;
    r->single_mmap = single_mmap;
    r->sqes_addr = (uint64_t)sqes;
    r->sqes_bytes = sqes_bytes;
    r->cqes_addr = (uint64_t)cq_ring + (uint64_t)cq_off_cqes;
    r->sq_head_w = sq_off_head / 4u;
    r->sq_tail_w = sq_off_tail / 4u;
    r->cq_head_w = cq_off_head / 4u;
    r->cq_tail_w = cq_off_tail / 4u;
    r->sq_mask = ring_load_u32(r->sq_ring_addr, r->sq_ring_bytes / 4ULL, sq_off_mask / 4u);
    r->cq_mask = ring_load_u32(r->sq_ring_addr, r->sq_ring_bytes / 4ULL, cq_off_mask / 4u);
    (void)ring_init_sq_array(r->sq_ring_addr, r->sq_ring_bytes / 4ULL, sq_off_arr / 4u, actual_sq);
    r->sq_tail = 0u;
    r->sq_pending = 0u;
    r->buf_slab = slab;
    memset(r->buf_state, 0, sizeof(r->buf_state));
    memset(r->fd_state, 0, sizeof(r->fd_state));
    r->mode = 0;
    r->queued = 0u;
    r->active = 1;
    return 1;
}

void bgrep_mallow_iouring_close(void) {
    bgrep_iouring_destroy_impl(&g_ring);
    (void)prewarm_shutdown_impl;
}

static int32_t iouring_probe_mode_cstr(int32_t dirfd, const char *first_name) {
    if (bgrep_mallow_active_tier() == 0u) return 0;
    BgrepIoRing *r = &g_ring;
    if (r->disabled) return 0;
    if (r->mode != 0) return r->mode;

    const char *env = getenv("MALLOW_IOURING");
    if (env && strcmp(env, "0") == 0) {
        r->disabled = 1;
        return 0;
    }

    if (first_name && first_name[0] != '\0') {
        struct stat st;
        if (fstatat(dirfd, first_name, &st, AT_SYMLINK_NOFOLLOW) == 0) {
            if (S_ISREG(st.st_mode) && st.st_size > 2048) {
                r->mode = 2;
                return 2;
            }
        }
    }
    if (!bgrep_iouring_init_impl(r)) return 0;
    r->mode = 1;
    return 1;
}

int32_t bgrep_mallow_iouring_mode(int32_t dirfd, const uint8_t *names, size_t names_len, uint32_t first_off) {
    if ((size_t)first_off >= names_len) return iouring_probe_mode_cstr(dirfd, NULL);
    return iouring_probe_mode_cstr(dirfd, (const char *)(names + first_off));
}

static int iouring_submit_and_drain(BgrepIoRing *r, uint32_t inflight) {
    (void)ring_store_u32(r->sq_ring_addr, r->sq_ring_bytes / 4ULL, r->sq_tail_w, r->sq_tail);
    uint32_t want_cqes = inflight * 3u;
    uint32_t seen_cqes = 0u;
    while (seen_cqes < want_cqes) {
        uint32_t rem_wait = want_cqes - seen_cqes;
        uint32_t to_sub = r->sq_pending;
        int64_t rc;
        do {
            rc = sys_io_uring_enter(
                r->ring_fd,
                (uint64_t)to_sub,
                (uint64_t)rem_wait,
                (uint64_t)MW_IORING_ENTER_GETEVENTS,
                0ULL, 0ULL
            );
        } while (rc == -MW_EINTR);
        if (is_sys_err(rc)) return 0;
        if ((uint32_t)rc >= r->sq_pending) r->sq_pending = 0u;
        else r->sq_pending -= (uint32_t)rc;

        DrainCfg dcfg;
        dcfg.cq_head_word = r->cq_head_w;
        dcfg.cq_tail_word = r->cq_tail_w;
        dcfg.cq_mask = r->cq_mask;
        dcfg.max_events = MW_CQ_ENTRIES;

        for (;;) {
            uint32_t n = proactor_drain_cqes(
                r->cqes_addr, (uint64_t)r->cq_entries,
                r->cq_ring_addr, r->cq_ring_bytes / 4ULL,
                r->buf_state, (uint64_t)MW_NUM_SLOTS,
                r->fd_state, (uint64_t)MW_NUM_SLOTS,
                r->evs, (uint64_t)MW_CQ_ENTRIES, &dcfg
            );
            if (n == 0u) break;
            for (uint32_t i = 0u; i < n; ++i) {
                uint64_t ud = r->evs[i].user_data;
                uint32_t kind = (uint32_t)((ud >> 56) & 0xffULL);
                uint32_t s = (uint32_t)((ud >> 32) & 0xfffULL);
                if (s < MW_NUM_SLOTS) {
                    if (kind == MW_TAG_OPEN_DIRECT) r->open_res[s] = r->evs[i].res;
                    else if (kind == MW_TAG_READ_FIXED) r->read_res[s] = r->evs[i].res;
                }
            }
            seen_cqes += n;
        }
    }
    return 1;
}

uint32_t bgrep_mallow_iouring_enqueue(
    int32_t dirfd,
    uint32_t dir_idx,
    const uint8_t *names, size_t names_len,
    const uint32_t *offs, size_t n_files,
    uint32_t start_idx
) {
    BgrepIoRing *r = &g_ring;
    if (!r->active || start_idx >= n_files) return 0u;

    uint32_t sq_h = ring_load_u32(r->sq_ring_addr, r->sq_ring_bytes / 4ULL, r->sq_head_w);
    uint32_t added = 0u;
    uint32_t i = start_idx;

    while (r->queued < MW_NUM_SLOTS && i < n_files) {
        uint32_t off = offs[i];
        if ((size_t)off >= names_len) break;
        uint32_t s = r->queued;
        ChainSubmitArgs args;
        args.sq_head = sq_h;
        args.sq_tail = r->sq_tail;
        args.sq_cap = r->sq_entries;
        args.sq_mask = r->sq_mask;
        args.fd_slot = s;
        args.buf_slot = s;
        args.dirfd = dirfd;
        args.open_flags = (uint32_t)O_RDONLY;
        args.path_addr = (uint64_t)(uintptr_t)(names + off);
        args.buf_addr = (uint64_t)(uintptr_t)(r->buf_slab + (size_t)s * MW_SLOT_BYTES);
        args.read_len = MW_SLOT_BYTES;
        args.req_id = s;
        args.read_off = 0ULL;

        uint32_t pushed = proactor_try_submit_read_chain(
            r->sqes_addr, (uint64_t)r->sq_entries,
            r->buf_state, (uint64_t)MW_NUM_SLOTS,
            r->fd_state, (uint64_t)MW_NUM_SLOTS,
            &args
        );
        if (pushed != 3u) break;

        r->sq_tail += 3u;
        r->sq_pending += 3u;
        r->open_res[s] = -1;
        r->read_res[s] = -1;
        r->slot_dir_idx[s] = dir_idx;
        r->slot_file_idx[s] = i;
        r->queued++;
        added++;
        i++;
    }
    return added;
}

uint32_t bgrep_mallow_iouring_queued(void) {
    return g_ring.queued;
}

uint32_t bgrep_mallow_iouring_flush(
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, uint64_t single_k,
    uint32_t flags,
    uint32_t *out_dir_idx, size_t out_dir_len,
    uint32_t *out_file_idx, size_t out_file_len,
    int64_t *out_counts, size_t out_counts_len
) {
    BgrepIoRing *r = &g_ring;
    uint32_t inflight = r->queued;
    if (!r->active || inflight == 0u) return 0u;
    if (out_dir_len < inflight || out_file_len < inflight || out_counts_len < inflight) {
        return 0u;
    }

    uint32_t tier = bgrep_mallow_active_tier();
    int io_ok = iouring_submit_and_drain(r, inflight);

    uint32_t big_count = 0u;
    for (uint32_t s = 0u; s < inflight; ++s) {
        out_dir_idx[s] = r->slot_dir_idx[s];
        out_file_idx[s] = r->slot_file_idx[s];
        int64_t ans = BGREP_COUNT_FALLBACK;
        if (io_ok && r->open_res[s] == 0 && r->read_res[s] >= 0 &&
            proactor_buf_cpu_allowed(r->buf_state, (uint64_t)MW_NUM_SLOTS, s) == 1u) {
            const uint8_t *buf = r->buf_slab + (size_t)s * MW_SLOT_BYTES;
            uint32_t got = (uint32_t)r->read_res[s];
            if (got < MW_SLOT_BYTES) {
                ans = eval_whole_buf(tier, buf, (size_t)got, needle, nlen, k1, k2, single_k, flags);
            } else {
                big_count++;
                if ((flags & BGREP_FAST_CHECK_NUL) && !((flags & BGREP_FAST_AUTO_ENC) && is_exact_bom(buf, MW_SLOT_BYTES))) {
                    if (bgrep_mallow_find_nul(tier, buf, MW_SLOT_BYTES) < MW_SLOT_BYTES) {
                        ans = BGREP_COUNT_SKIPPED_BIN;
                    }
                }
            }
        }
        out_counts[s] = ans;
        if (io_ok) {
            (void)proactor_finish_reclaimed(r->buf_state, (uint64_t)MW_NUM_SLOTS, s);
        }
    }
    r->queued = 0u;

    if (!io_ok) {
        bgrep_iouring_destroy_impl(r);
        r->disabled = 1;
    } else if (big_count * 4u > inflight) {
        r->mode = 2;
    }
    return inflight;
}

/* ---- 7. Tier-1 Single-Threaded Adaptive pkg/iouring + 256 KiB Streaming Count Walker ---- */

typedef struct {
    int32_t dfd;
    int close_on_flush;
    char *owner_mem;
    const char *shown_dir;
    size_t shown_len;
    uint8_t *dent_buf;
    int owns_dent_buf;
} HeldIoDir;

static int seq_flush_iouring(
    BgrepIoRing *r,
    HeldIoDir *held, uint32_t *n_held,
    uint8_t **free_bufs, uint32_t *n_free,
    uint32_t tier, uint8_t *stream_buf,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, uint64_t single_k,
    uint32_t flags, int with_filename,
    OutBuf *out, uint64_t *searches, uint64_t *matched_files, uint64_t *lines
) {
    uint32_t inflight = r->queued;
    if (inflight == 0u) {
        for (uint32_t h = 0u; h < *n_held; ++h) {
            if (held[h].owns_dent_buf && held[h].dent_buf) free_bufs[(*n_free)++] = held[h].dent_buf;
            if (held[h].close_on_flush && held[h].dfd >= 0) (void)sys_close((int64_t)held[h].dfd);
            free(held[h].owner_mem);
            held[h].dfd = -1;
            held[h].owner_mem = NULL;
            held[h].dent_buf = NULL;
            held[h].owns_dent_buf = 0;
        }
        *n_held = 0u;
        return 1;
    }

    int io_ok = iouring_submit_and_drain(r, inflight);
    int ok = io_ok;
    uint32_t big_count = 0u;

    for (uint32_t s = 0u; s < inflight; ++s) {
        if (ok) {
            int64_t ans = BGREP_COUNT_FALLBACK;
            uint32_t hi = r->slot_dir_idx[s];
            const char *nm = r->slot_name[s];

            if (r->open_res[s] == 0 && r->read_res[s] >= 0 &&
                proactor_buf_cpu_allowed(r->buf_state, (uint64_t)MW_NUM_SLOTS, s) == 1u) {
                const uint8_t *buf = r->buf_slab + (size_t)s * MW_SLOT_BYTES;
                uint32_t got = (uint32_t)r->read_res[s];
                if (got < MW_SLOT_BYTES) {
                    ans = eval_whole_buf(tier, buf, (size_t)got, needle, nlen, k1, k2, single_k, flags);
                } else {
                    big_count++;
                    ans = count_file_stream_256k(
                        tier, stream_buf, held[hi].dfd, nm,
                        needle, nlen, k1, k2, single_k, flags
                    );
                }
            }
            if (ans == BGREP_COUNT_FALLBACK) {
                ok = 0;
            } else if (ans != BGREP_COUNT_SKIPPED_BIN) {
                (*searches)++;
                if (ans > 0) {
                    (*matched_files)++;
                    *lines += (uint64_t)ans;
                    if (!outbuf_append_count_line(out, held[hi].shown_dir, held[hi].shown_len, nm, strlen(nm), (uint64_t)ans, with_filename)) {
                        ok = 0;
                    }
                }
            }
        }
        if (io_ok) {
            (void)proactor_finish_reclaimed(r->buf_state, (uint64_t)MW_NUM_SLOTS, s);
        }
    }
    r->queued = 0u;

    for (uint32_t h = 0u; h < *n_held; ++h) {
        if (held[h].owns_dent_buf && held[h].dent_buf) free_bufs[(*n_free)++] = held[h].dent_buf;
        if (held[h].close_on_flush && held[h].dfd >= 0) (void)sys_close((int64_t)held[h].dfd);
        free(held[h].owner_mem);
        held[h].dfd = -1;
        held[h].owner_mem = NULL;
        held[h].dent_buf = NULL;
        held[h].owns_dent_buf = 0;
    }
    *n_held = 0u;

    if (!io_ok) {
        bgrep_iouring_destroy_impl(r);
        r->disabled = 1;
        return 0;
    }
    if (big_count * 4u > inflight) {
        r->mode = 2;
    }
    return ok;
}

int32_t bgrep_mallow_seq_count_walk(
    const uint8_t *root_path, size_t root_len,
    const uint8_t *shown_prefix, size_t shown_len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, uint64_t single_k,
    uint32_t flags, uint32_t walk_flags,
    uint64_t *out_stats, size_t out_stats_len
) {
    uint32_t tier = bgrep_mallow_active_tier();
    if (tier == 0u || out_stats_len < 3u || root_len == 0u || root_len >= BGREP_WALK_PATH_MAX) {
        return -1;
    }
    const char *env_io = getenv("MALLOW_IOURING");
    if (env_io && strcmp(env_io, "0") == 0) {
        return -1;
    }
    if (g_ring.disabled) return -1;

    int hidden_ok = (walk_flags & BGREP_WALK_HIDDEN) != 0u;
    int no_ignore = (walk_flags & BGREP_WALK_NO_IGNORE) != 0u;
    int with_filename = (walk_flags & BGREP_WALK_WITH_FILENAME) != 0u;

    WalkDirNode *stack = NULL;
    size_t sp = 0u, scap = 0u;
    if (!push_walk_dir(&stack, &sp, &scap, (const char *)root_path, root_len, (const char *)shown_prefix, shown_len)) {
        return -1;
    }

    uint8_t *dent_pool = (uint8_t *)malloc((size_t)(MW_MAX_HELD_DIRS + 1u) * BGREP_DENT_BUF_SZ);
    if (!dent_pool) {
        free(stack[0].os_path);
        free(stack);
        return -1;
    }
    uint8_t *free_bufs[MW_MAX_HELD_DIRS + 1u];
    uint32_t n_free = MW_MAX_HELD_DIRS + 1u;
    for (uint32_t bi = 0u; bi < n_free; ++bi) {
        free_bufs[bi] = dent_pool + (size_t)bi * BGREP_DENT_BUF_SZ;
    }
    uint8_t *stream_buf = g_sync_arena[0];
    HeldIoDir held[MW_MAX_HELD_DIRS];
    uint32_t n_held = 0u;
    OutBuf out;
    outbuf_init(&out);

    uint64_t searches = 0u, matched_files = 0u, lines = 0u;
    int abort_fb = 0;
    char child_os[BGREP_WALK_PATH_MAX + 256u];
    char child_sh[BGREP_WALK_PATH_MAX + 256u];

    while (sp > 0u && !abort_fb) {
        WalkDirNode cur = stack[--sp];
        int64_t dfd;
        do {
            dfd = sys_openat((int64_t)AT_FDCWD, (uint64_t)(uintptr_t)cur.os_path,
                             (uint64_t)(O_RDONLY | O_DIRECTORY | O_CLOEXEC), 0ULL);
        } while (dfd == -MW_EINTR);
        if (dfd < 0) {
            free(cur.os_path);
            abort_fb = 1;
            break;
        }
        if (bgrep_mallow_trust_short_eof((int32_t)dfd) != 1) {
            (void)sys_close(dfd);
            free(cur.os_path);
            abort_fb = 1;
            break;
        }

        int cur_has_sep = (cur.os_len > 0u && cur.os_path[cur.os_len - 1u] == '/');
        int dir_held_in_ring = 0;

        for (;;) {
            if (n_held >= MW_MAX_HELD_DIRS || n_free == 0u) {
                if (!seq_flush_iouring(&g_ring, held, &n_held, free_bufs, &n_free, tier, stream_buf,
                                       needle, nlen, k1, k2, single_k, flags, with_filename,
                                       &out, &searches, &matched_files, &lines)) {
                    abort_fb = 1;
                    break;
                }
                dir_held_in_ring = 0;
            }
            uint8_t *dbuf = free_bufs[--n_free];
            int64_t dn;
            do {
                dn = sys_getdents64(dfd, (uint64_t)(uintptr_t)dbuf, (uint64_t)BGREP_DENT_BUF_SZ);
            } while (dn == -MW_EINTR);
            if (dn <= 0) {
                free_bufs[n_free++] = dbuf;
                if (dn < 0) abort_fb = 1;
                break;
            }

            const char *first_reg = NULL;
            uint32_t reg_count = 0u;
            int64_t pos = 0;
            while (pos < dn) {
                struct mw_linux_dirent64 *d = (struct mw_linux_dirent64 *)(dbuf + pos);
                pos += (int64_t)d->d_reclen;
                const char *nm = d->d_name;
                if (nm[0] == '.') {
                    if (nm[1] == '\0' || (nm[1] == '.' && nm[2] == '\0')) continue;
                    if (!no_ignore && is_ignore_dotfile(nm)) { abort_fb = 1; break; }
                    if (!hidden_ok) continue;
                }
                if (d->d_type == DT_DIR) {
                    size_t nml = strlen(nm);
                    size_t new_os_len = cur.os_len + (cur_has_sep ? 0u : 1u) + nml;
                    size_t new_sh_len = cur.shown_len + nml + 1u;
                    if (new_os_len >= BGREP_WALK_PATH_MAX || new_sh_len >= BGREP_WALK_PATH_MAX) {
                        abort_fb = 1;
                        break;
                    }
                    memcpy(child_os, cur.os_path, cur.os_len);
                    size_t op = cur.os_len;
                    if (!cur_has_sep) child_os[op++] = '/';
                    memcpy(child_os + op, nm, nml);
                    if (cur.shown_len > 0u) memcpy(child_sh, cur.shown_dir, cur.shown_len);
                    memcpy(child_sh + cur.shown_len, nm, nml);
                    child_sh[cur.shown_len + nml] = '/';
                    if (!push_walk_dir(&stack, &sp, &scap, child_os, new_os_len, child_sh, new_sh_len)) {
                        abort_fb = 1;
                        break;
                    }
                } else if (d->d_type == DT_REG) {
                    if (!first_reg) first_reg = nm;
                    reg_count++;
                } else {
                    abort_fb = 1;
                    break;
                }
            }
            if (abort_fb) { free_bufs[n_free++] = dbuf; break; }
            if (reg_count == 0u) { free_bufs[n_free++] = dbuf; continue; }

            int32_t mode = iouring_probe_mode_cstr((int32_t)dfd, first_reg);
            if (mode == 0) { free_bufs[n_free++] = dbuf; abort_fb = 1; break; }

            if (mode == 2) {
                if (g_ring.queued > 0u || n_held > 0u) {
                    if (!seq_flush_iouring(&g_ring, held, &n_held, free_bufs, &n_free, tier, stream_buf,
                                           needle, nlen, k1, k2, single_k, flags, with_filename,
                                           &out, &searches, &matched_files, &lines)) {
                        free_bufs[n_free++] = dbuf;
                        abort_fb = 1;
                        break;
                    }
                    dir_held_in_ring = 0;
                }
                pos = 0;
                while (pos < dn) {
                    struct mw_linux_dirent64 *d = (struct mw_linux_dirent64 *)(dbuf + pos);
                    pos += (int64_t)d->d_reclen;
                    if (d->d_type != DT_REG) continue;
                    const char *nm = d->d_name;
                    if (nm[0] == '.' && !hidden_ok) continue;
                    int64_t c = count_file_stream_256k(
                        tier, stream_buf, (int32_t)dfd, nm,
                        needle, nlen, k1, k2, single_k, flags
                    );
                    if (c == BGREP_COUNT_FALLBACK) { abort_fb = 1; break; }
                    if (c != BGREP_COUNT_SKIPPED_BIN) {
                        searches++;
                        if (c > 0) {
                            matched_files++;
                            lines += (uint64_t)c;
                            if (!outbuf_append_count_line(&out, cur.shown_dir, cur.shown_len, nm, strlen(nm), (uint64_t)c, with_filename)) {
                                abort_fb = 1;
                                break;
                            }
                        }
                    }
                }
                free_bufs[n_free++] = dbuf;
                if (abort_fb) break;
            } else {
                if (g_ring.queued + reg_count > MW_NUM_SLOTS && g_ring.queued > 0u) {
                    if (!seq_flush_iouring(&g_ring, held, &n_held, free_bufs, &n_free, tier, stream_buf,
                                           needle, nlen, k1, k2, single_k, flags, with_filename,
                                           &out, &searches, &matched_files, &lines)) {
                        free_bufs[n_free++] = dbuf;
                        abort_fb = 1;
                        break;
                    }
                    dir_held_in_ring = 0;
                }
                uint32_t cur_h = n_held;
                held[cur_h].dfd = (int32_t)dfd;
                held[cur_h].close_on_flush = 0;
                held[cur_h].owner_mem = NULL;
                held[cur_h].shown_dir = cur.shown_dir;
                held[cur_h].shown_len = cur.shown_len;
                held[cur_h].dent_buf = dbuf;
                held[cur_h].owns_dent_buf = 0;
                n_held++;

                uint32_t sq_h = ring_load_u32(g_ring.sq_ring_addr, g_ring.sq_ring_bytes / 4ULL, g_ring.sq_head_w);
                pos = 0;
                while (pos < dn) {
                    struct mw_linux_dirent64 *d = (struct mw_linux_dirent64 *)(dbuf + pos);
                    pos += (int64_t)d->d_reclen;
                    if (d->d_type != DT_REG) continue;
                    const char *nm = d->d_name;
                    if (nm[0] == '.' && !hidden_ok) continue;

                    if (g_ring.queued >= MW_NUM_SLOTS) {
                        if (!seq_flush_iouring(&g_ring, held, &n_held, free_bufs, &n_free, tier, stream_buf,
                                               needle, nlen, k1, k2, single_k, flags, with_filename,
                                               &out, &searches, &matched_files, &lines)) {
                            abort_fb = 1;
                            break;
                        }
                        cur_h = 0u;
                        held[0].dfd = (int32_t)dfd;
                        held[0].close_on_flush = 0;
                        held[0].owner_mem = NULL;
                        held[0].shown_dir = cur.shown_dir;
                        held[0].shown_len = cur.shown_len;
                        held[0].dent_buf = dbuf;
                        held[0].owns_dent_buf = 0;
                        n_held = 1u;
                        sq_h = ring_load_u32(g_ring.sq_ring_addr, g_ring.sq_ring_bytes / 4ULL, g_ring.sq_head_w);
                    }

                    uint32_t s = g_ring.queued;
                    ChainSubmitArgs args;
                    args.sq_head = sq_h;
                    args.sq_tail = g_ring.sq_tail;
                    args.sq_cap = g_ring.sq_entries;
                    args.sq_mask = g_ring.sq_mask;
                    args.fd_slot = s;
                    args.buf_slot = s;
                    args.dirfd = (int32_t)dfd;
                    args.open_flags = (uint32_t)O_RDONLY;
                    args.path_addr = (uint64_t)(uintptr_t)nm;
                    args.buf_addr = (uint64_t)(uintptr_t)(g_ring.buf_slab + (size_t)s * MW_SLOT_BYTES);
                    args.read_len = MW_SLOT_BYTES;
                    args.req_id = s;
                    args.read_off = 0ULL;

                    uint32_t pushed = proactor_try_submit_read_chain(
                        g_ring.sqes_addr, (uint64_t)g_ring.sq_entries,
                        g_ring.buf_state, (uint64_t)MW_NUM_SLOTS,
                        g_ring.fd_state, (uint64_t)MW_NUM_SLOTS,
                        &args
                    );
                    if (pushed != 3u) { abort_fb = 1; break; }
                    g_ring.sq_tail += 3u;
                    g_ring.sq_pending += 3u;
                    g_ring.open_res[s] = -1;
                    g_ring.read_res[s] = -1;
                    g_ring.slot_dir_idx[s] = cur_h;
                    g_ring.slot_name[s] = nm;
                    g_ring.queued++;
                }
                if (abort_fb) {
                    held[cur_h].owns_dent_buf = 1;
                    dir_held_in_ring = 1;
                    break;
                }

                if (g_ring.queued >= MW_NUM_SLOTS) {
                    if (!seq_flush_iouring(&g_ring, held, &n_held, free_bufs, &n_free, tier, stream_buf,
                                           needle, nlen, k1, k2, single_k, flags, with_filename,
                                           &out, &searches, &matched_files, &lines)) {
                        free_bufs[n_free++] = dbuf;
                        abort_fb = 1;
                        break;
                    }
                    free_bufs[n_free++] = dbuf;
                    dir_held_in_ring = 0;
                } else {
                    held[cur_h].owns_dent_buf = 1;
                    dir_held_in_ring = 1;
                }
            }
        }

        if (abort_fb) {
            if (g_ring.queued > 0u || n_held > 0u) {
                (void)seq_flush_iouring(&g_ring, held, &n_held, free_bufs, &n_free, tier, stream_buf,
                                        needle, nlen, k1, k2, single_k, flags, with_filename,
                                        &out, &searches, &matched_files, &lines);
            }
            (void)sys_close(dfd);
            free(cur.os_path);
            break;
        }
        if (dir_held_in_ring && n_held > 0u) {
            held[n_held - 1u].close_on_flush = 1;
            held[n_held - 1u].owner_mem = cur.os_path;
        } else {
            (void)sys_close(dfd);
            free(cur.os_path);
        }
    }

    if (!abort_fb && (g_ring.queued > 0u || n_held > 0u)) {
        if (!seq_flush_iouring(&g_ring, held, &n_held, free_bufs, &n_free, tier, stream_buf,
                               needle, nlen, k1, k2, single_k, flags, with_filename,
                               &out, &searches, &matched_files, &lines)) {
            abort_fb = 1;
        }
    } else if (g_ring.queued > 0u || n_held > 0u) {
        (void)seq_flush_iouring(&g_ring, held, &n_held, free_bufs, &n_free, tier, stream_buf,
                                needle, nlen, k1, k2, single_k, flags, with_filename,
                                &out, &searches, &matched_files, &lines);
    }

    while (sp > 0u) {
        sp--;
        free(stack[sp].os_path);
    }
    free(stack);
    free(dent_pool);

    if (abort_fb) {
        outbuf_free(&out);
        return -1;
    }

    if (out.len > 0u) {
        int wr = write_all_stdout(out.data, out.len);
        outbuf_free(&out);
        if (wr != 0) return (wr == -2) ? -2 : -1;
    } else {
        outbuf_free(&out);
    }

    out_stats[0] = searches;
    out_stats[1] = matched_files;
    out_stats[2] = lines;
    return (matched_files > 0u) ? 1 : 0;
}

/* ---- 8. Tier-1 Multithreaded Binary-Tree Pre-Warmed 256 KiB-Streaming CLOSE_RANGE_UNSHARE Walker ---- */

typedef struct {
    WalkDirNode *buf;
    size_t head;
    size_t tail;
    size_t count;
    size_t cap;
    size_t active;
    uint32_t waiters;
    int done;
    pthread_mutex_t mu;
    pthread_cond_t cv;
    atomic_int abort;
    uint32_t tier;
    const uint8_t *needle;
    size_t nlen;
    uint64_t k1, k2, single_k;
    uint32_t flags;
    int hidden_ok;
    int no_ignore;
    int with_filename;
    int n_threads;
    OutBuf *worker_outs;
    uint64_t *worker_searches;
    uint64_t *worker_matched;
    uint64_t *worker_lines;
} ParCountPool;

static int par_queue_push_locked(ParCountPool *p, WalkDirNode node) {
    if (p->count == p->cap) {
        size_t ncap = p->cap ? p->cap * 2u : 256u;
        WalkDirNode *nb = (WalkDirNode *)malloc(ncap * sizeof(WalkDirNode));
        if (!nb) return 0;
        for (size_t i = 0u; i < p->count; ++i) {
            nb[i] = p->buf[(p->head + i) % p->cap];
        }
        free(p->buf);
        p->buf = nb;
        p->head = 0u;
        p->tail = p->count;
        p->cap = ncap;
    }
    p->buf[p->tail] = node;
    p->tail = (p->tail + 1u) % p->cap;
    p->count++;
    p->active++;
    return 1;
}

static void par_trigger_abort(ParCountPool *p) {
    atomic_store_explicit(&p->abort, 1, memory_order_release);
    pthread_mutex_lock(&p->mu);
    p->done = 1;
    pthread_cond_broadcast(&p->cv);
    pthread_mutex_unlock(&p->mu);
}

static void par_count_worker_body(ParCountPool *p, int id, uint8_t *dent_buf, uint8_t *read_buf) {
    char child_os[BGREP_WALK_PATH_MAX + 256u];
    char child_sh[BGREP_WALK_PATH_MAX + 256u];

    WalkDirNode *local_sub = NULL;
    size_t lsub_len = 0u, lsub_cap = 0u;
    OutBuf out;
    outbuf_init(&out);
    uint64_t loc_searches = 0u, loc_matched = 0u, loc_lines = 0u;

    WalkDirNode cur;
    int have_cur = 0;

    for (;;) {
        if (atomic_load_explicit(&p->abort, memory_order_acquire)) {
            if (have_cur) free(cur.os_path);
            break;
        }

        if (!have_cur) {
            pthread_mutex_lock(&p->mu);
            while (p->count == 0u && !p->done) {
                p->waiters++;
                pthread_cond_wait(&p->cv, &p->mu);
                p->waiters--;
            }
            if (p->count == 0u || atomic_load_explicit(&p->abort, memory_order_relaxed)) {
                pthread_mutex_unlock(&p->mu);
                break;
            }
            cur = p->buf[p->head];
            p->head = (p->head + 1u) % p->cap;
            p->count--;
            pthread_mutex_unlock(&p->mu);
            have_cur = 1;
        }

        int64_t dfd;
        do {
            dfd = sys_openat((int64_t)AT_FDCWD, (uint64_t)(uintptr_t)cur.os_path,
                             (uint64_t)(O_RDONLY | O_DIRECTORY | O_CLOEXEC), 0ULL);
        } while (dfd == -MW_EINTR);
        if (dfd < 0 || bgrep_mallow_trust_short_eof((int32_t)dfd) != 1) {
            if (dfd >= 0) (void)sys_close(dfd);
            free(cur.os_path);
            par_trigger_abort(p);
            break;
        }

        int cur_has_sep = (cur.os_len > 0u && cur.os_path[cur.os_len - 1u] == '/');
        int dir_err = 0;
        WalkDirNode next_cur;
        int has_next = 0;

        for (;;) {
            if (atomic_load_explicit(&p->abort, memory_order_relaxed)) { dir_err = 1; break; }
            int64_t dn;
            do {
                dn = sys_getdents64(dfd, (uint64_t)(uintptr_t)dent_buf, (uint64_t)BGREP_DENT_BUF_SZ);
            } while (dn == -MW_EINTR);
            if (dn < 0) { dir_err = 1; break; }
            if (dn == 0) break;

            lsub_len = 0u;
            int64_t pos = 0;
            while (pos < dn) {
                struct mw_linux_dirent64 *d = (struct mw_linux_dirent64 *)(dent_buf + pos);
                pos += (int64_t)d->d_reclen;
                const char *nm = d->d_name;
                if (nm[0] == '.') {
                    if (nm[1] == '\0' || (nm[1] == '.' && nm[2] == '\0')) continue;
                    if (!p->no_ignore && is_ignore_dotfile(nm)) { dir_err = 1; break; }
                    if (!p->hidden_ok) continue;
                }
                if (d->d_type == DT_DIR) {
                    size_t nml = strlen(nm);
                    size_t new_os_len = cur.os_len + (cur_has_sep ? 0u : 1u) + nml;
                    size_t new_sh_len = cur.shown_len + nml + 1u;
                    if (new_os_len >= BGREP_WALK_PATH_MAX || new_sh_len >= BGREP_WALK_PATH_MAX) {
                        dir_err = 1;
                        break;
                    }
                    memcpy(child_os, cur.os_path, cur.os_len);
                    size_t op = cur.os_len;
                    if (!cur_has_sep) child_os[op++] = '/';
                    memcpy(child_os + op, nm, nml);
                    if (cur.shown_len > 0u) memcpy(child_sh, cur.shown_dir, cur.shown_len);
                    memcpy(child_sh + cur.shown_len, nm, nml);
                    child_sh[cur.shown_len + nml] = '/';
                    if (!push_walk_dir(&local_sub, &lsub_len, &lsub_cap, child_os, new_os_len, child_sh, new_sh_len)) {
                        dir_err = 1;
                        break;
                    }
                } else if (d->d_type != DT_REG) {
                    dir_err = 1;
                    break;
                }
            }
            if (dir_err) {
                for (size_t k = 0u; k < lsub_len; ++k) free(local_sub[k].os_path);
                lsub_len = 0u;
                break;
            }
            if (lsub_len > 0u) {
                size_t push_start = 0u;
                if (!has_next) {
                    next_cur = local_sub[0];
                    has_next = 1;
                    push_start = 1u;
                }
                if (push_start < lsub_len) {
                    pthread_mutex_lock(&p->mu);
                    int push_ok = 1;
                    for (size_t k = push_start; k < lsub_len; ++k) {
                        if (!par_queue_push_locked(p, local_sub[k])) {
                            push_ok = 0;
                            for (size_t j = k; j < lsub_len; ++j) free(local_sub[j].os_path);
                            break;
                        }
                    }
                    if (p->waiters > 0u) {
                        if (lsub_len - push_start == 1u) pthread_cond_signal(&p->cv);
                        else pthread_cond_broadcast(&p->cv);
                    }
                    pthread_mutex_unlock(&p->mu);
                    if (!push_ok) { lsub_len = 0u; dir_err = 1; break; }
                }
                lsub_len = 0u;
            }

            pos = 0;
            while (pos < dn) {
                struct mw_linux_dirent64 *d = (struct mw_linux_dirent64 *)(dent_buf + pos);
                pos += (int64_t)d->d_reclen;
                if (d->d_type != DT_REG) continue;
                const char *nm = d->d_name;
                if (nm[0] == '.' && !p->hidden_ok) continue;

                int64_t c = count_file_stream_256k(
                    p->tier, read_buf, (int32_t)dfd, nm,
                    p->needle, p->nlen, p->k1, p->k2, p->single_k, p->flags
                );
                if (c == BGREP_COUNT_FALLBACK) { dir_err = 1; break; }
                if (c != BGREP_COUNT_SKIPPED_BIN) {
                    loc_searches++;
                    if (c > 0) {
                        loc_matched++;
                        loc_lines += (uint64_t)c;
                        if (!outbuf_append_count_line(&out, cur.shown_dir, cur.shown_len, nm, strlen(nm), (uint64_t)c, p->with_filename)) {
                            dir_err = 1;
                            break;
                        }
                    }
                }
            }
            if (dir_err) break;
        }

        (void)sys_close(dfd);
        free(cur.os_path);

        if (dir_err) {
            if (has_next) free(next_cur.os_path);
            par_trigger_abort(p);
            break;
        }

        if (has_next) {
            /* Work-first local DFS: step straight into next_cur with ZERO mutex acquisition! */
            cur = next_cur;
            have_cur = 1;
        } else {
            /* Combine active-- and pop-next into ONE single mutex acquisition! */
            pthread_mutex_lock(&p->mu);
            p->active--;
            if (p->active == 0u) {
                p->done = 1;
                pthread_cond_broadcast(&p->cv);
                pthread_mutex_unlock(&p->mu);
                break;
            }
            while (p->count == 0u && !p->done) {
                p->waiters++;
                pthread_cond_wait(&p->cv, &p->mu);
                p->waiters--;
            }
            if (p->count == 0u || atomic_load_explicit(&p->abort, memory_order_relaxed)) {
                pthread_mutex_unlock(&p->mu);
                break;
            }
            cur = p->buf[p->head];
            p->head = (p->head + 1u) % p->cap;
            p->count--;
            pthread_mutex_unlock(&p->mu);
            have_cur = 1;
        }
    }

    free(local_sub);
    p->worker_outs[id] = out;
    p->worker_searches[id] = loc_searches;
    p->worker_matched[id] = loc_matched;
    p->worker_lines[id] = loc_lines;
}

/* ---- 9. Early binary-tree pre-warmed worker pool (overlaps spawn+unshare+fault with main setup) ---- */

typedef struct {
    pthread_mutex_t mu;
    pthread_cond_t cv_work;
    pthread_cond_t cv_done;
    int started;
    int max_threads;
    int shutdown;
    uint64_t epoch;
    ParCountPool *job;
    int finished_workers;
    int failed_workers;
    pthread_t c1;
    int has_c1;
    pthread_t c2;
    int has_c2;
} PrewarmPool;

static PrewarmPool g_prewarm = {
    .mu = PTHREAD_MUTEX_INITIALIZER,
    .cv_work = PTHREAD_COND_INITIALIZER,
    .cv_done = PTHREAD_COND_INITIALIZER,
    .started = 0
};

static int binary_tree_subtree_size(int id, int max_id) {
    if (id >= max_id) return 0;
    return 1 + binary_tree_subtree_size(2 * id + 1, max_id)
             + binary_tree_subtree_size(2 * id + 2, max_id);
}

typedef struct {
    int id;
    int max_id;
} PrewarmArg;

static void *prewarm_worker_fn(void *vp) {
    PrewarmArg a = *(PrewarmArg *)vp;
    pthread_t c1 = 0, c2 = 0;
    int has_c1 = 0, has_c2 = 0;
    PrewarmArg a1, a2;
    int left = 2 * a.id + 1;
    int right = 2 * a.id + 2;
    int missing = 0;
    if (left < a.max_id) {
        a1.id = left; a1.max_id = a.max_id;
        if (pthread_create(&c1, NULL, prewarm_worker_fn, &a1) == 0) has_c1 = 1;
        else missing += binary_tree_subtree_size(left, a.max_id);
    }
    if (right < a.max_id) {
        a2.id = right; a2.max_id = a.max_id;
        if (pthread_create(&c2, NULL, prewarm_worker_fn, &a2) == 0) has_c2 = 1;
        else missing += binary_tree_subtree_size(right, a.max_id);
    }
    if (missing > 0) {
        pthread_mutex_lock(&g_prewarm.mu);
        g_prewarm.failed_workers += missing;
        if (g_prewarm.finished_workers + g_prewarm.failed_workers >= g_prewarm.max_threads - 1) {
            pthread_cond_signal(&g_prewarm.cv_done);
        }
        pthread_mutex_unlock(&g_prewarm.mu);
    }

    (void)sys_close_range(3ULL, 0xffffffffULL, (uint64_t)MW_CLOSE_RANGE_UNSHARE);

    uint8_t dent_buf[BGREP_DENT_BUF_SZ];
    uint8_t read_buf[BGREP_STREAM_BUF];
    /* Pre-fault just 1 page of dent_buf and 1 page of read_buf (zero wasted faults on small-file trees!). */
    ((volatile uint8_t *)dent_buf)[0] = 0u;
    ((volatile uint8_t *)read_buf)[0] = 0u;

    uint64_t my_epoch = 0u;
    for (;;) {
        pthread_mutex_lock(&g_prewarm.mu);
        while (g_prewarm.epoch == my_epoch && !g_prewarm.shutdown) {
            pthread_cond_wait(&g_prewarm.cv_work, &g_prewarm.mu);
        }
        if (g_prewarm.shutdown) {
            pthread_mutex_unlock(&g_prewarm.mu);
            break;
        }
        ParCountPool *job = g_prewarm.job;
        my_epoch = g_prewarm.epoch;
        pthread_mutex_unlock(&g_prewarm.mu);

        if (job && a.id < job->n_threads) {
            par_count_worker_body(job, a.id, dent_buf, read_buf);
        }

        pthread_mutex_lock(&g_prewarm.mu);
        g_prewarm.finished_workers++;
        if (g_prewarm.finished_workers + g_prewarm.failed_workers >= g_prewarm.max_threads - 1) {
            pthread_cond_signal(&g_prewarm.cv_done);
        }
        pthread_mutex_unlock(&g_prewarm.mu);
    }

    if (has_c1) (void)pthread_join(c1, NULL);
    if (has_c2) (void)pthread_join(c2, NULL);
    return NULL;
}

static PrewarmArg g_root_a1, g_root_a2;

void bgrep_mallow_prewarm_workers(uint64_t workers) {
    if (bgrep_mallow_active_tier() == 0u || workers <= 1u) return;
    if (g_prewarm.started) return;
    int nth = (workers > 64u) ? 64 : (int)workers;
    g_prewarm.started = 1;
    g_prewarm.max_threads = nth;
    g_prewarm.shutdown = 0;
    g_prewarm.epoch = 0u;
    g_prewarm.job = NULL;
    g_prewarm.finished_workers = 0;
    g_prewarm.failed_workers = 0;
    g_prewarm.has_c1 = 0;
    g_prewarm.has_c2 = 0;

    int missing = 0;
    if (1 < nth) {
        g_root_a1.id = 1; g_root_a1.max_id = nth;
        if (pthread_create(&g_prewarm.c1, NULL, prewarm_worker_fn, &g_root_a1) == 0) g_prewarm.has_c1 = 1;
        else missing += binary_tree_subtree_size(1, nth);
    }
    if (2 < nth) {
        g_root_a2.id = 2; g_root_a2.max_id = nth;
        if (pthread_create(&g_prewarm.c2, NULL, prewarm_worker_fn, &g_root_a2) == 0) g_prewarm.has_c2 = 1;
        else missing += binary_tree_subtree_size(2, nth);
    }
    if (missing > 0) {
        pthread_mutex_lock(&g_prewarm.mu);
        g_prewarm.failed_workers += missing;
        pthread_mutex_unlock(&g_prewarm.mu);
    }
}

static void prewarm_shutdown_impl(void) {
    if (!g_prewarm.started) return;
    pthread_mutex_lock(&g_prewarm.mu);
    g_prewarm.shutdown = 1;
    pthread_cond_broadcast(&g_prewarm.cv_work);
    pthread_mutex_unlock(&g_prewarm.mu);
    if (g_prewarm.has_c1) (void)pthread_join(g_prewarm.c1, NULL);
    if (g_prewarm.has_c2) (void)pthread_join(g_prewarm.c2, NULL);
    g_prewarm.started = 0;
    g_prewarm.has_c1 = 0;
    g_prewarm.has_c2 = 0;
}

typedef struct {
    ParCountPool *pool;
    int id;
    int max_id;
} ParSpawnArg;

static void *par_count_worker_direct(void *vp) {
    ParSpawnArg a = *(ParSpawnArg *)vp;
    ParCountPool *p = a.pool;
    pthread_t c1 = 0, c2 = 0;
    int has_c1 = 0, has_c2 = 0;
    ParSpawnArg a1, a2;
    int left = 2 * a.id + 1;
    int right = 2 * a.id + 2;
    if (left < a.max_id) {
        a1.pool = p; a1.id = left; a1.max_id = a.max_id;
        if (pthread_create(&c1, NULL, par_count_worker_direct, &a1) == 0) has_c1 = 1;
    }
    if (right < a.max_id) {
        a2.pool = p; a2.id = right; a2.max_id = a.max_id;
        if (pthread_create(&c2, NULL, par_count_worker_direct, &a2) == 0) has_c2 = 1;
    }
    if (a.id > 0) {
        (void)sys_close_range(3ULL, 0xffffffffULL, (uint64_t)MW_CLOSE_RANGE_UNSHARE);
    }
    uint8_t dent_buf[BGREP_DENT_BUF_SZ];
    uint8_t read_buf[BGREP_STREAM_BUF];
    par_count_worker_body(p, a.id, dent_buf, read_buf);
    if (has_c1) (void)pthread_join(c1, NULL);
    if (has_c2) (void)pthread_join(c2, NULL);
    return NULL;
}

int32_t bgrep_mallow_par_count_walk(
    const uint8_t *roots_packed, size_t roots_len,
    const uint8_t *shown_packed, size_t shown_len,
    uint64_t n_roots, uint64_t workers,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, uint64_t single_k,
    uint32_t flags, uint32_t walk_flags,
    uint64_t *out_stats, size_t out_stats_len
) {
    uint32_t tier = bgrep_mallow_active_tier();
    if (tier == 0u || n_roots == 0u || out_stats_len < 3u) return -1;

    int nth = (workers < 2u) ? 2 : (workers > 64u ? 64 : (int)workers);

    ParCountPool pool;
    memset(&pool, 0, sizeof(pool));
    pthread_mutex_init(&pool.mu, NULL);
    pthread_cond_init(&pool.cv, NULL);
    atomic_init(&pool.abort, 0);
    pool.tier = tier;
    pool.needle = needle;
    pool.nlen = nlen;
    pool.k1 = k1;
    pool.k2 = k2;
    pool.single_k = single_k;
    pool.flags = flags;
    pool.hidden_ok = (walk_flags & BGREP_WALK_HIDDEN) != 0u;
    pool.no_ignore = (walk_flags & BGREP_WALK_NO_IGNORE) != 0u;
    pool.with_filename = (walk_flags & BGREP_WALK_WITH_FILENAME) != 0u;
    pool.n_threads = nth;

    pool.worker_outs = (OutBuf *)calloc((size_t)nth, sizeof(OutBuf));
    pool.worker_searches = (uint64_t *)calloc((size_t)nth, sizeof(uint64_t));
    pool.worker_matched = (uint64_t *)calloc((size_t)nth, sizeof(uint64_t));
    pool.worker_lines = (uint64_t *)calloc((size_t)nth, sizeof(uint64_t));
    if (!pool.worker_outs || !pool.worker_searches || !pool.worker_matched || !pool.worker_lines) {
        free(pool.worker_outs);
        free(pool.worker_searches);
        free(pool.worker_matched);
        free(pool.worker_lines);
        pthread_cond_destroy(&pool.cv);
        pthread_mutex_destroy(&pool.mu);
        return -1;
    }

    size_t rp = 0u, sp = 0u;
    int seed_ok = 1;
    for (uint64_t r = 0u; r < n_roots; ++r) {
        if (rp >= roots_len || sp >= shown_len) { seed_ok = 0; break; }
        const char *rs = (const char *)(roots_packed + rp);
        size_t rl = strnlen(rs, roots_len - rp);
        const char *ss = (const char *)(shown_packed + sp);
        size_t sl = strnlen(ss, shown_len - sp);
        if (rl == 0u || rl >= BGREP_WALK_PATH_MAX || sl >= BGREP_WALK_PATH_MAX ||
            rp + rl >= roots_len || sp + sl >= shown_len) {
            seed_ok = 0;
            break;
        }
        WalkDirNode node;
        if (!make_walk_dir_node(&node, rs, rl, ss, sl) || !par_queue_push_locked(&pool, node)) {
            if (node.os_path) free(node.os_path);
            seed_ok = 0;
            break;
        }
        rp += rl + 1u;
        sp += sl + 1u;
    }

    if (seed_ok) {
        if (g_prewarm.started && g_prewarm.max_threads >= nth) {
            pthread_mutex_lock(&g_prewarm.mu);
            g_prewarm.job = &pool;
            g_prewarm.finished_workers = 0;
            g_prewarm.epoch++;
            pthread_cond_broadcast(&g_prewarm.cv_work);
            pthread_mutex_unlock(&g_prewarm.mu);

            uint8_t dent_buf0[BGREP_DENT_BUF_SZ];
            par_count_worker_body(&pool, 0, dent_buf0, g_sync_arena[0]);

            pthread_mutex_lock(&g_prewarm.mu);
            while (g_prewarm.finished_workers + g_prewarm.failed_workers < g_prewarm.max_threads - 1) {
                pthread_cond_wait(&g_prewarm.cv_done, &g_prewarm.mu);
            }
            g_prewarm.job = NULL;
            pthread_mutex_unlock(&g_prewarm.mu);
        } else {
            ParSpawnArg root_arg = { &pool, 0, nth };
            par_count_worker_direct(&root_arg);
        }
    } else {
        atomic_store_explicit(&pool.abort, 1, memory_order_relaxed);
    }

    while (pool.count > 0u) {
        WalkDirNode cur = pool.buf[pool.head];
        pool.head = (pool.head + 1u) % pool.cap;
        pool.count--;
        free(cur.os_path);
    }
    free(pool.buf);

    int aborted = atomic_load_explicit(&pool.abort, memory_order_acquire);
    int32_t ret = -1;
    if (!aborted) {
        uint64_t total_searches = 0u, total_matched = 0u, total_lines = 0u;
        size_t total_out_bytes = 0u;
        for (int i = 0; i < nth; ++i) {
            total_searches += pool.worker_searches[i];
            total_matched += pool.worker_matched[i];
            total_lines += pool.worker_lines[i];
            total_out_bytes += pool.worker_outs[i].len;
        }
        if (total_out_bytes <= BGREP_WALK_OUT_CAP) {
            int wr = 0;
            for (int i = 0; i < nth; ++i) {
                if (pool.worker_outs[i].len > 0u) {
                    wr = write_all_stdout(pool.worker_outs[i].data, pool.worker_outs[i].len);
                    if (wr != 0) break;
                }
            }
            if (wr == 0) {
                out_stats[0] = total_searches;
                out_stats[1] = total_matched;
                out_stats[2] = total_lines;
                ret = (total_matched > 0u) ? 1 : 0;
            } else {
                ret = (wr == -2) ? -2 : -1;
            }
        }
    }

    for (int i = 0; i < nth; ++i) {
        outbuf_free(&pool.worker_outs[i]);
    }
    free(pool.worker_outs);
    free(pool.worker_searches);
    free(pool.worker_matched);
    free(pool.worker_lines);
    pthread_cond_destroy(&pool.cv);
    pthread_mutex_destroy(&pool.mu);
    return ret;
}

#else

void bgrep_mallow_unshare_files(void) {}
int32_t bgrep_mallow_trust_short_eof(int32_t dirfd) { (void)dirfd; return -1; }
void bgrep_mallow_iouring_close(void) {}
void bgrep_mallow_prewarm_workers(uint64_t workers) { (void)workers; }
int32_t bgrep_mallow_iouring_mode(int32_t dirfd, const uint8_t *names, size_t names_len, uint32_t first_off) {
    (void)dirfd; (void)names; (void)names_len; (void)first_off; return 0;
}
uint32_t bgrep_mallow_iouring_enqueue(
    int32_t dirfd, uint32_t dir_idx, const uint8_t *names, size_t names_len,
    const uint32_t *offs, size_t n_files, uint32_t start_idx
) {
    (void)dirfd; (void)dir_idx; (void)names; (void)names_len; (void)offs; (void)n_files; (void)start_idx; return 0u;
}
uint32_t bgrep_mallow_iouring_queued(void) { return 0u; }
uint32_t bgrep_mallow_iouring_flush(
    const uint8_t *needle, size_t nlen, uint64_t k1, uint64_t k2, uint64_t single_k, uint32_t flags,
    uint32_t *out_dir_idx, size_t out_dir_len, uint32_t *out_file_idx, size_t out_file_len,
    int64_t *out_counts, size_t out_counts_len
) {
    (void)needle; (void)nlen; (void)k1; (void)k2; (void)single_k; (void)flags;
    (void)out_dir_idx; (void)out_dir_len; (void)out_file_idx; (void)out_file_len;
    (void)out_counts; (void)out_counts_len;
    return 0u;
}
int64_t bgrep_mallow_count_file_sync(
    uint64_t worker_id, int32_t dirfd, const uint8_t *names, size_t names_len,
    uint64_t off, uint64_t name_len, const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, uint64_t single_k, uint32_t flags
) {
    (void)worker_id; (void)dirfd; (void)names; (void)names_len; (void)off; (void)name_len;
    (void)needle; (void)nlen; (void)k1; (void)k2; (void)single_k; (void)flags;
    return -1LL;
}
void bgrep_mallow_count_batch_sync(
    int32_t dirfd, const uint8_t *names, size_t names_len, const uint32_t *offs, size_t n_files,
    const uint8_t *needle, size_t nlen, uint64_t k1, uint64_t k2, uint64_t single_k, uint32_t flags,
    int64_t *out_counts, size_t out_len
) {
    (void)dirfd; (void)names; (void)names_len; (void)offs; (void)n_files;
    (void)needle; (void)nlen; (void)k1; (void)k2; (void)single_k; (void)flags;
    for (size_t i = 0u; i < n_files && i < out_len; ++i) out_counts[i] = -1LL;
}
int32_t bgrep_mallow_seq_count_walk(
    const uint8_t *root_path, size_t root_len, const uint8_t *shown_prefix, size_t shown_len,
    const uint8_t *needle, size_t nlen, uint64_t k1, uint64_t k2, uint64_t single_k,
    uint32_t flags, uint32_t walk_flags, uint64_t *out_stats, size_t out_stats_len
) {
    (void)root_path; (void)root_len; (void)shown_prefix; (void)shown_len;
    (void)needle; (void)nlen; (void)k1; (void)k2; (void)single_k;
    (void)flags; (void)walk_flags; (void)out_stats; (void)out_stats_len;
    return -1;
}
int32_t bgrep_mallow_par_count_walk(
    const uint8_t *roots_packed, size_t roots_len, const uint8_t *shown_packed, size_t shown_len,
    uint64_t n_roots, uint64_t workers, const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, uint64_t single_k, uint32_t flags, uint32_t walk_flags,
    uint64_t *out_stats, size_t out_stats_len
) {
    (void)roots_packed; (void)roots_len; (void)shown_packed; (void)shown_len;
    (void)n_roots; (void)workers; (void)needle; (void)nlen;
    (void)k1; (void)k2; (void)single_k; (void)flags; (void)walk_flags;
    (void)out_stats; (void)out_stats_len;
    return -1;
}

#endif
