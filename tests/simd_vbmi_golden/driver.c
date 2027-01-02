#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern void vbmi_permb_128(const uint8_t *idx, uint64_t il, const uint8_t *tbl, uint64_t tl, uint8_t *out, uint64_t ol);
extern void vbmi_permb_256(const uint8_t *idx, uint64_t il, const uint8_t *tbl, uint64_t tl, uint8_t *out, uint64_t ol);
extern void vbmi_permb_512(const uint8_t *idx, uint64_t il, const uint8_t *tbl, uint64_t tl, uint8_t *out, uint64_t ol);
extern void vbmi_pshufb_512(const uint8_t *tbl, uint64_t tl, const uint8_t *idx, uint64_t il, uint8_t *out, uint64_t ol);
extern void vbmi_permi2b_128(const uint8_t *s1, uint64_t l1, const uint8_t *idx, uint64_t li, const uint8_t *s2, uint64_t l2, uint8_t *out, uint64_t lo);
extern void vbmi_permi2b_256(const uint8_t *s1, uint64_t l1, const uint8_t *idx, uint64_t li, const uint8_t *s2, uint64_t l2, uint8_t *out, uint64_t lo);
extern void vbmi_permi2b_512(const uint8_t *s1, uint64_t l1, const uint8_t *idx, uint64_t li, const uint8_t *s2, uint64_t l2, uint8_t *out, uint64_t lo);
extern void vbmi2_compress_512_z(const uint8_t *src, uint64_t sl, uint64_t m, uint8_t *out, uint64_t ol);
extern void vbmi2_compress_512_m(const uint8_t *di, uint64_t dl, const uint8_t *src, uint64_t sl, uint64_t m, uint8_t *out, uint64_t ol);
extern void vbmi2_compress_256_z(const uint8_t *src, uint64_t sl, uint32_t m, uint8_t *out, uint64_t ol);
extern void vbmi2_compress_128_m(const uint8_t *di, uint64_t dl, const uint8_t *src, uint64_t sl, uint16_t m, uint8_t *out, uint64_t ol);
extern void vbmi2_expand_512_z(const uint8_t *src, uint64_t sl, uint64_t m, uint8_t *out, uint64_t ol);
extern void vbmi2_expand_512_m(const uint8_t *di, uint64_t dl, const uint8_t *src, uint64_t sl, uint64_t m, uint8_t *out, uint64_t ol);
extern void vbmi2_expand_256_z(const uint8_t *src, uint64_t sl, uint32_t m, uint8_t *out, uint64_t ol);
extern void vbmi2_expand_128_m(const uint8_t *di, uint64_t dl, const uint8_t *src, uint64_t sl, uint16_t m, uint8_t *out, uint64_t ol);
extern void vbmi2_roundtrip_512(const uint8_t *src, uint64_t sl, uint64_t m, uint8_t *out, uint64_t ol);
extern uint64_t opmask_movb2m_512(const uint8_t *src, uint64_t sl);
extern uint32_t opmask_movb2m_256(const uint8_t *src, uint64_t sl);
extern uint16_t opmask_movb2m_128(const uint8_t *src, uint64_t sl);
extern uint64_t opmask_cmpeqb_512(const uint8_t *a, uint64_t al, const uint8_t *b, uint64_t bl);
extern uint64_t opmask_cmpgtb_512(const uint8_t *a, uint64_t al, const uint8_t *b, uint64_t bl);
extern uint32_t opmask_cmpeqb_256(const uint8_t *a, uint64_t al, const uint8_t *b, uint64_t bl);
extern uint16_t opmask_cmpgtb_128(const uint8_t *a, uint64_t al, const uint8_t *b, uint64_t bl);
extern void opmask_alu_64(uint64_t a, uint64_t b, uint64_t *out, uint64_t ol);
extern void opmask_alu_32(uint32_t a, uint32_t b, uint32_t *out, uint64_t ol);
extern void opmask_alu_16(uint16_t a, uint16_t b, uint16_t *out, uint64_t ol);
extern void palignr_128(const uint8_t *hi, uint64_t hl, const uint8_t *lo, uint64_t ll, uint8_t *out, uint64_t ol);

static uint64_t rng_state = UINT64_C(0x9e3779b97f4a7c15);
static uint64_t next_u64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}

static void fill_rand(uint8_t *buf, size_t n) {
    for (size_t i = 0; i < n; i++) buf[i] = (uint8_t)(next_u64() & 0xffu);
}

static void print_hex(const uint8_t *buf, size_t n) {
    for (size_t i = 0; i < n; i++) printf("%02x", buf[i]);
}

static int case_id = 0;

static void emit_vec2(const char *op, int w, const uint8_t *out, const uint8_t *a, const uint8_t *b, size_t n) {
    printf("%d ", case_id++);
    print_hex(out, n);
    printf(" %s %d ", op, w);
    print_hex(a, n);
    printf(" ");
    print_hex(b, n);
    printf("\n");
}

static void emit_vec3(const char *op, int w, const uint8_t *out, const uint8_t *a, const uint8_t *b, const uint8_t *c, size_t n) {
    printf("%d ", case_id++);
    print_hex(out, n);
    printf(" %s %d ", op, w);
    print_hex(a, n);
    printf(" ");
    print_hex(b, n);
    printf(" ");
    print_hex(c, n);
    printf("\n");
}

static void emit_mask_vec(const char *op, int w, int z, uint64_t m, const uint8_t *out, const uint8_t *dst, const uint8_t *src, size_t n) {
    printf("%d ", case_id++);
    print_hex(out, n);
    printf(" %s %d %d %016llx ", op, w, z, (unsigned long long)m);
    print_hex(dst, n);
    printf(" ");
    print_hex(src, n);
    printf("\n");
}

int main(void) {
    uint8_t a[64], b[64], c[64], d[64], out[64], zeros[64];
    memset(zeros, 0, sizeof(zeros));

    /* Curated edge-case masks */
    const uint64_t edge_masks[] = {
        UINT64_C(0),
        UINT64_C(1),
        UINT64_C(0x8000000000000000),
        UINT64_C(0x000000000000ffff),
        UINT64_C(0x00000000ffffffff),
        UINT64_C(0xffffffffffffffff),
        UINT64_C(0x5555555555555555),
        UINT64_C(0xaaaaaaaaaaaaaaaa),
        UINT64_C(0x0102040810204080),
        UINT64_C(0x8001000000008001),
        UINT64_C(0x00ff00ff00ff00ff),
        UINT64_C(0xff00ff00ff00ff00),
    };
    const size_t n_edge_masks = sizeof(edge_masks) / sizeof(edge_masks[0]);

    /* 1. vpermb / vpshufb / vpermi2b edge cases + 128 randomized vectors */
    for (int t = 0; t < 136; t++) {
        if (t == 0) {
            for (int i = 0; i < 64; i++) { a[i] = (uint8_t)i; b[i] = (uint8_t)(i + 1); c[i] = (uint8_t)(0xc0 + i); }
        } else if (t == 1) {
            for (int i = 0; i < 64; i++) { a[i] = (uint8_t)(63 - i); b[i] = (uint8_t)(i * 3 + 7); c[i] = (uint8_t)(255 - i); }
        } else if (t == 2) {
            for (int i = 0; i < 64; i++) { a[i] = (uint8_t)(0x80 | i); b[i] = (uint8_t)(i ^ 0x5a); c[i] = (uint8_t)(0x7f - i); }
        } else if (t == 3) {
            for (int i = 0; i < 64; i++) { a[i] = (uint8_t)(64 + (63 - i)); b[i] = (uint8_t)(i); c[i] = (uint8_t)(0xa0 + i); }
        } else if (t == 4) {
            for (int i = 0; i < 64; i++) { a[i] = (uint8_t)(0xc0 + (i * 5)); b[i] = (uint8_t)(0x10 + i); c[i] = (uint8_t)(0x80 + i); }
        } else {
            fill_rand(a, 64);
            fill_rand(b, 64);
            fill_rand(c, 64);
        }
        vbmi_permb_128(a, 16, b, 16, out, 16);
        emit_vec2("permb", 128, out, a, b, 16);
        vbmi_permb_256(a, 32, b, 32, out, 32);
        emit_vec2("permb", 256, out, a, b, 32);
        vbmi_permb_512(a, 64, b, 64, out, 64);
        emit_vec2("permb", 512, out, a, b, 64);
        vbmi_pshufb_512(b, 64, a, 64, out, 64);
        emit_vec2("pshufb", 512, out, b, a, 64);
        vbmi_permi2b_128(b, 16, a, 16, c, 16, out, 16);
        emit_vec3("permi2b", 128, out, b, a, c, 16);
        vbmi_permi2b_256(b, 32, a, 32, c, 32, out, 32);
        emit_vec3("permi2b", 256, out, b, a, c, 32);
        vbmi_permi2b_512(b, 64, a, 64, c, 64, out, 64);
        emit_vec3("permi2b", 512, out, b, a, c, 64);
    }

    /* 2. vpcompressb / vpexpandb ({z} + merging) + roundtrip across edge + random masks */
    for (int t = 0; t < 140; t++) {
        uint64_t m = (t < (int)n_edge_masks) ? edge_masks[t] : next_u64();
        fill_rand(a, 64);
        fill_rand(d, 64);

        vbmi2_compress_512_z(a, 64, m, out, 64);
        emit_mask_vec("compressb", 512, 1, m, out, zeros, a, 64);

        vbmi2_compress_512_m(d, 64, a, 64, m, out, 64);
        emit_mask_vec("compressb", 512, 0, m, out, d, a, 64);

        vbmi2_compress_256_z(a, 32, (uint32_t)m, out, 32);
        emit_mask_vec("compressb", 256, 1, (uint64_t)(uint32_t)m, out, zeros, a, 32);

        vbmi2_compress_128_m(d, 16, a, 16, (uint16_t)m, out, 16);
        emit_mask_vec("compressb", 128, 0, (uint64_t)(uint16_t)m, out, d, a, 16);

        vbmi2_expand_512_z(a, 64, m, out, 64);
        emit_mask_vec("expandb", 512, 1, m, out, zeros, a, 64);

        vbmi2_expand_512_m(d, 64, a, 64, m, out, 64);
        emit_mask_vec("expandb", 512, 0, m, out, d, a, 64);

        vbmi2_expand_256_z(a, 32, (uint32_t)m, out, 32);
        emit_mask_vec("expandb", 256, 1, (uint64_t)(uint32_t)m, out, zeros, a, 32);

        vbmi2_expand_128_m(d, 16, a, 16, (uint16_t)m, out, 16);
        emit_mask_vec("expandb", 128, 0, (uint64_t)(uint16_t)m, out, d, a, 16);

        vbmi2_roundtrip_512(a, 64, m, out, 64);
        printf("%d ", case_id++);
        print_hex(out, 64);
        printf(" roundtrip 512 %016llx ", (unsigned long long)m);
        print_hex(a, 64);
        printf("\n");
    }

    /* 3. vpmovb2m + vpcmpeqb/vpcmpgtb -> k across signed/boundary bytes */
    for (int t = 0; t < 128; t++) {
        if (t == 0) {
            for (int i = 0; i < 64; i++) { a[i] = (uint8_t)((i & 1) ? 0x80 : 0x7f); b[i] = (uint8_t)((i & 2) ? 0x80 : 0x7f); }
        } else if (t == 1) {
            for (int i = 0; i < 64; i++) { a[i] = (uint8_t)(i * 4); b[i] = (uint8_t)(i * 4); }
        } else if (t == 2) {
            for (int i = 0; i < 64; i++) { a[i] = 0xff; b[i] = 0x00; }
        } else {
            fill_rand(a, 64);
            fill_rand(b, 64);
            for (int i = 0; i < 64; i += 7) b[i] = a[i]; /* ensure some equalities */
        }
        uint64_t m64 = opmask_movb2m_512(a, 64);
        printf("%d %016llx movb2m 512 ", case_id++, (unsigned long long)m64);
        print_hex(a, 64);
        printf("\n");

        uint32_t m32 = opmask_movb2m_256(a, 32);
        printf("%d %016llx movb2m 256 ", case_id++, (unsigned long long)m32);
        print_hex(a, 32);
        printf("\n");

        uint16_t m16 = opmask_movb2m_128(a, 16);
        printf("%d %016llx movb2m 128 ", case_id++, (unsigned long long)m16);
        print_hex(a, 16);
        printf("\n");

        uint64_t eq64 = opmask_cmpeqb_512(a, 64, b, 64);
        printf("%d %016llx cmpeqb 512 ", case_id++, (unsigned long long)eq64);
        print_hex(a, 64); printf(" "); print_hex(b, 64); printf("\n");

        uint64_t gt64 = opmask_cmpgtb_512(a, 64, b, 64);
        printf("%d %016llx cmpgtb 512 ", case_id++, (unsigned long long)gt64);
        print_hex(a, 64); printf(" "); print_hex(b, 64); printf("\n");

        uint32_t eq32 = opmask_cmpeqb_256(a, 32, b, 32);
        printf("%d %016llx cmpeqb 256 ", case_id++, (unsigned long long)eq32);
        print_hex(a, 32); printf(" "); print_hex(b, 32); printf("\n");

        uint16_t gt16 = opmask_cmpgtb_128(a, 16, b, 16);
        printf("%d %016llx cmpgtb 128 ", case_id++, (unsigned long long)gt16);
        print_hex(a, 16); printf(" "); print_hex(b, 16); printf("\n");
    }

    /* 4. Opmask ALU (kand/kor/kxor/knot w/d/q) */
    for (int t = 0; t < 128; t++) {
        uint64_t x = (t < (int)n_edge_masks) ? edge_masks[t] : next_u64();
        uint64_t y = (t < (int)n_edge_masks) ? edge_masks[(t + 3) % n_edge_masks] : next_u64();
        uint64_t r64[4];
        uint32_t r32[4];
        uint16_t r16[4];
        opmask_alu_64(x, y, r64, 4);
        printf("%d %016llx,%016llx,%016llx,%016llx maskalu 64 %016llx %016llx\n",
               case_id++,
               (unsigned long long)r64[0], (unsigned long long)r64[1],
               (unsigned long long)r64[2], (unsigned long long)r64[3],
               (unsigned long long)x, (unsigned long long)y);
        opmask_alu_32((uint32_t)x, (uint32_t)y, r32, 4);
        printf("%d %016llx,%016llx,%016llx,%016llx maskalu 32 %016llx %016llx\n",
               case_id++,
               (unsigned long long)r32[0], (unsigned long long)r32[1],
               (unsigned long long)r32[2], (unsigned long long)r32[3],
               (unsigned long long)(uint32_t)x, (unsigned long long)(uint32_t)y);
        opmask_alu_16((uint16_t)x, (uint16_t)y, r16, 4);
        printf("%d %016llx,%016llx,%016llx,%016llx maskalu 16 %016llx %016llx\n",
               case_id++,
               (unsigned long long)r16[0], (unsigned long long)r16[1],
               (unsigned long long)r16[2], (unsigned long long)r16[3],
               (unsigned long long)(uint16_t)x, (unsigned long long)(uint16_t)y);
    }

    /* 5. vpalignr 128-bit slide */
    for (int t = 0; t < 64; t++) {
        fill_rand(a, 16);
        fill_rand(b, 16);
        palignr_128(a, 16, b, 16, out, 16);
        printf("%d ", case_id++);
        print_hex(out, 16);
        printf(" palignr128 5 ");
        print_hex(a, 16);
        printf(" ");
        print_hex(b, 16);
        printf("\n");
    }

    return 0;
}
