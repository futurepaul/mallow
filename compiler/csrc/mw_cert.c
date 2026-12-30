#include <lean/lean.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <string.h>

// Lean 4.37 emits a package-qualified initializer with the world token erased.
extern void lean_initialize_runtime_module(void);
// Lean.Shell.Internal.setThreadStackSize in the pinned 4.37 runtime.
extern lean_obj_res lean_internal_set_thread_stack_size(size_t bytes);
extern lean_obj_res initialize_mallow_x2dcert_MallowCert(uint8_t builtin);
extern uint32_t mw_lean_certify_wire(lean_obj_arg bytes);
extern uint32_t mw_lean_certify_wire_with_policy(lean_obj_arg policy, lean_obj_arg cert);
extern uint32_t mw_lean_certify_object_with_policy(lean_obj_arg policy, lean_obj_arg wire,
                                                   lean_obj_arg elf);
extern uint32_t mw_lean_certify_text(lean_obj_arg text);
extern uint64_t mw_lean_schema_fingerprint(uint8_t unused);
extern uint64_t mw_lean_decode_mach_stream(lean_obj_arg bytes);

enum { OK = 0, REJECTED = 1, PARSE_ERROR = 2, INIT_ERROR = 3, LIMIT_EXCEEDED = 4 };
static pthread_once_t once = PTHREAD_ONCE_INIT;
static _Atomic uint32_t init_status = INIT_ERROR;

static void init_checker(void) {
    // Lean starts a libuv thread during runtime initialization. Match the
    // 64 MiB stack used by the shadow CLI instead of reserving 1 GiB.
    // An explicit LEAN_STACK_SIZE_KB still takes precedence at startup.
    lean_dec(lean_internal_set_thread_stack_size(64u * 1024u * 1024u));
    lean_initialize_runtime_module();
    lean_object *result = initialize_mallow_x2dcert_MallowCert(1);
    int ok = lean_io_result_is_ok(result);
    lean_dec_ref(result);
    if (ok) {
        lean_io_mark_end_initialization();
        atomic_store(&init_status, OK);
    }
}

static int checker_ready(void) {
    return pthread_once(&once, init_checker) == 0 && atomic_load(&init_status) == OK;
}

uint32_t mw_cert_abi_version(void) {
    return 1;
}

uint32_t mw_cert_check_text(const uint8_t *data, size_t len) {
    if (!data || len > 32u * 1024u * 1024u) return LIMIT_EXCEEDED;
    if (memchr(data, 0, len)) return PARSE_ERROR;
    if (!checker_ready()) return INIT_ERROR;

    // The exported Lean function takes ownership of this fresh reference.
    return mw_lean_certify_text(lean_mk_string_from_bytes((const char *)data, len));
}

uint64_t mw_cert_schema_fingerprint(void) {
    return checker_ready() ? mw_lean_schema_fingerprint(0) : 0;
}

static lean_obj_res copy_bytes(const uint8_t *data, size_t len) {
    // Raw bytes, including NUL. Lean consumes this fresh ByteArray.
    lean_object *bytes = lean_alloc_sarray(1, len, len);
    memcpy(lean_sarray_cptr(bytes), data, len);
    return bytes;
}

uint32_t mw_cert_check_wire(const uint8_t *data, size_t len) {
    if (len > 32u * 1024u * 1024u) return LIMIT_EXCEEDED;
    if (!data || !len) return PARSE_ERROR;
    if (!checker_ready()) return INIT_ERROR;
    return mw_lean_certify_wire(copy_bytes(data, len));
}

uint32_t mw_cert_check_wire_with_policy(const uint8_t *policy, size_t policy_len,
                                        const uint8_t *cert, size_t cert_len) {
    if (policy_len > 32u * 1024u * 1024u || cert_len > 32u * 1024u * 1024u)
        return LIMIT_EXCEEDED;
    if (!policy || !policy_len || !cert || !cert_len) return PARSE_ERROR;
    if (!checker_ready()) return INIT_ERROR;
    return mw_lean_certify_wire_with_policy(copy_bytes(policy, policy_len),
                                            copy_bytes(cert, cert_len));
}

uint32_t mw_cert_check_object_with_policy(const uint8_t *pol, size_t pol_len,
                                          const uint8_t *wire, size_t wire_len,
                                          const uint8_t *elf, size_t elf_len) {
    const size_t limit = 32u * 1024u * 1024u;
    if (pol_len > limit || wire_len > limit || elf_len > limit) return LIMIT_EXCEEDED;
    if (!pol || !pol_len || !wire || !wire_len || !elf || !elf_len) return PARSE_ERROR;
    if (!checker_ready()) return INIT_ERROR;
    return mw_lean_certify_object_with_policy(copy_bytes(pol, pol_len), copy_bytes(wire, wire_len),
                                              copy_bytes(elf, elf_len));
}

uint64_t mw_cert_decode_mach_stream(const uint8_t *data, size_t len) {
    if (len > 32u * 1024u * 1024u) return LIMIT_EXCEEDED;
    if (!data || len < 18) return PARSE_ERROR;
    if (!checker_ready()) return INIT_ERROR;
    return mw_lean_decode_mach_stream(copy_bytes(data, len));
}
