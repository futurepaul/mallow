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
extern lean_obj_res initialize_mallow_x2dcert_MallowCert_Ptx_CfgTvFfi(uint8_t builtin);
extern lean_obj_res initialize_mallow_x2dcert_MallowCert_Spirv_Ffi(uint8_t builtin);
extern lean_obj_res initialize_mallow_x2dcert_MallowCert_Metal_Ffi(uint8_t builtin);
extern lean_obj_res initialize_mallow_x2dcert_MallowCert_Wgsl_Ffi(uint8_t builtin);
typedef lean_obj_res object_encode(lean_obj_arg, lean_obj_arg);
extern object_encode mw_lean_encode_spirv, mw_lean_encode_metal, mw_lean_encode_wgsl;
extern uint32_t mw_lean_certify_wire(lean_obj_arg bytes);
extern uint32_t mw_lean_certify_wire_with_policy(lean_obj_arg policy, lean_obj_arg cert);
extern uint32_t mw_lean_certify_object_with_policy(lean_obj_arg policy, lean_obj_arg wire,
                                                   lean_obj_arg elf);
extern uint64_t mw_lean_schema_fingerprint(uint8_t unused);
extern uint64_t mw_lean_ptx_race_scope(lean_obj_arg, lean_obj_arg, lean_obj_arg);
extern uint64_t mw_lean_decode_mach_stream(lean_obj_arg bytes);

typedef uint32_t object_check(lean_obj_arg, lean_obj_arg, lean_obj_arg);
typedef lean_obj_res object_explain(lean_obj_arg, lean_obj_arg, lean_obj_arg);
extern object_check mw_lean_check_arm64_object, mw_lean_check_wasm_object, mw_lean_check_ptx,
                    mw_cert_check_ptx_launch;
extern lean_obj_res mw_lean_x86_cpu_features(lean_obj_arg, lean_obj_arg, lean_obj_arg);
extern object_explain mw_lean_explain_object_with_policy, mw_lean_explain_arm64_object,
                      mw_lean_explain_wasm_object, mw_lean_explain_ptx,
                      mw_lean_explain_ptx_launch;
extern object_check mw_lean_check_spirv_object, mw_lean_check_metal_object, mw_lean_check_wgsl_object;
extern object_explain mw_lean_explain_spirv_object, mw_lean_explain_metal_object,
                      mw_lean_explain_wgsl_object;
extern lean_obj_res mw_lean_explain_wire_with_policy(lean_obj_arg, lean_obj_arg);

// Only retain a bounded copy. No Lean references survive a call.
static _Thread_local char last_error[2048];
static _Thread_local size_t error_len;

static void copy_error(const char *data, size_t len) {
    error_len = len < sizeof last_error ? len : sizeof last_error;
    memcpy(last_error, data, error_len);
}

static void save_error(lean_obj_arg message) {
    copy_error(lean_string_cstr(message), lean_string_size(message) - 1);
    lean_dec(message);
}

uint32_t mw_cert_copy_last_error(uint8_t *dest, size_t capacity) {
    if (!dest) return 0;
    size_t n = capacity < error_len ? capacity : error_len;
    memcpy(dest, last_error, n);
    return (uint32_t)n;
}

enum { OK = 0, REJECTED = 1, PARSE_ERROR = 2, INIT_ERROR = 3, LIMIT_EXCEEDED = 4 };
static uint32_t missing_input(const char *reason) {
    copy_error(reason, strlen(reason));
    return PARSE_ERROR;
}

static pthread_once_t once = PTHREAD_ONCE_INIT;
static _Atomic uint32_t init_status = INIT_ERROR;

static void init_checker(void) {
    // Lean starts a libuv thread during runtime initialization. A 64 MiB
    // stack is enough for the checker, instead of reserving 1 GiB.
    // An explicit LEAN_STACK_SIZE_KB still takes precedence at startup.
    lean_dec(lean_internal_set_thread_stack_size(64u * 1024u * 1024u));
    lean_initialize_runtime_module();
    lean_obj_res (*modules[])(uint8_t) = {
        initialize_mallow_x2dcert_MallowCert,
        initialize_mallow_x2dcert_MallowCert_Ptx_CfgTvFfi,
        initialize_mallow_x2dcert_MallowCert_Spirv_Ffi,
        initialize_mallow_x2dcert_MallowCert_Metal_Ffi,
        initialize_mallow_x2dcert_MallowCert_Wgsl_Ffi
    };
    int ok = 1;
    for (size_t i = 0; ok && i < sizeof modules / sizeof modules[0]; ++i) {
        lean_object *result = modules[i](1);
        ok = lean_io_result_is_ok(result);
        lean_dec_ref(result);
    }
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

uint64_t mw_cert_schema_fingerprint(void) {
    return checker_ready() ? mw_lean_schema_fingerprint(0) : 0;
}

static lean_obj_res copy_bytes(const uint8_t *data, size_t len) {
    // Raw bytes, including NUL. Lean consumes this fresh ByteArray.
    lean_object *bytes = lean_alloc_sarray(1, len, len);
    memcpy(lean_sarray_cptr(bytes), data, len);
    return bytes;
}

extern lean_obj_res mw_lean_wasm_exports(lean_obj_arg bytes);

uint32_t mw_cert_wasm_exports(const uint8_t *data, size_t len, uint8_t *dest, size_t capacity) {
    error_len = 0;
    if (!data || !len || !dest || len > 128u * 1024u * 1024u || !checker_ready()) return 0;
    lean_object *result = mw_lean_wasm_exports(copy_bytes(data, len));
    const uint8_t *p = lean_sarray_cptr(result);
    size_t n = lean_sarray_size(result);
    uint32_t written = 0;
    if (n && !p[0]) {
        copy_error((const char *)(p + 1), n - 1);
    } else if (n && n <= capacity) {
        memcpy(dest, p, n);
        written = (uint32_t)n;
    }
    lean_dec(result);
    return written;
}

uint32_t mw_cert_check_wire(const uint8_t *data, size_t len) {
    error_len = 0;
    if (len > 128u * 1024u * 1024u) return LIMIT_EXCEEDED;
    if (!data || !len) return PARSE_ERROR;
    if (!checker_ready()) return INIT_ERROR;
    return mw_lean_certify_wire(copy_bytes(data, len));
}

uint32_t mw_cert_check_wire_with_policy(const uint8_t *policy, size_t policy_len,
                                        const uint8_t *cert, size_t cert_len) {
    error_len = 0;
    if (policy_len > 128u * 1024u * 1024u || cert_len > 128u * 1024u * 1024u)
        return LIMIT_EXCEEDED;
    if (!policy || !policy_len) return missing_input("missing policy");
    if (!cert || !cert_len) return missing_input("missing certificate");
    if (!checker_ready()) return INIT_ERROR;
    uint32_t status = mw_lean_certify_wire_with_policy(copy_bytes(policy, policy_len),
                                                        copy_bytes(cert, cert_len));
    if (status != OK)
        save_error(mw_lean_explain_wire_with_policy(copy_bytes(policy, policy_len),
                                                    copy_bytes(cert, cert_len)));
    return status;
}

static uint32_t check_object(object_check *check, object_explain *explain,
                             const uint8_t *pol, size_t pol_len, const uint8_t *cert, size_t cert_len,
                             const uint8_t *obj, size_t obj_len) {
    error_len = 0;
    const size_t limit = 128u * 1024u * 1024u;
    if (pol_len > limit || cert_len > limit || obj_len > limit) return LIMIT_EXCEEDED;
    if (!pol || !pol_len) return missing_input("missing policy");
    if (!cert || !cert_len) return missing_input("missing certificate");
    if (!obj || !obj_len) return missing_input("missing object bytes");
    if (!checker_ready()) return INIT_ERROR;
    uint32_t status = check(copy_bytes(pol, pol_len), copy_bytes(cert, cert_len), copy_bytes(obj, obj_len));
    if (status != OK)
        save_error(explain(copy_bytes(pol, pol_len), copy_bytes(cert, cert_len), copy_bytes(obj, obj_len)));
    return status;
}

uint32_t mw_cert_check_object_with_policy(const uint8_t *pol, size_t pol_len,
                                          const uint8_t *cert, size_t cert_len,
                                          const uint8_t *obj, size_t obj_len) {
    return check_object(mw_lean_certify_object_with_policy, mw_lean_explain_object_with_policy,
                        pol, pol_len, cert, cert_len, obj, obj_len);
}

uint32_t mw_cert_x86_cpu_features(const uint8_t *pol, size_t pol_len,
                                  const uint8_t *cert, size_t cert_len,
                                  const uint8_t *elf, size_t elf_len,
                                  uint8_t *dest, size_t capacity) {
    error_len = 0;
    const size_t limit = 128u * 1024u * 1024u;
    if (!pol || !pol_len || !cert || !cert_len || !elf || !elf_len || !dest ||
        pol_len > limit || cert_len > limit || elf_len > limit || !checker_ready()) return 0;
    lean_object *result = mw_lean_x86_cpu_features(copy_bytes(pol, pol_len),
                                                   copy_bytes(cert, cert_len), copy_bytes(elf, elf_len));
    size_t n = lean_sarray_size(result);
    if (!n)
        save_error(mw_lean_explain_object_with_policy(copy_bytes(pol, pol_len),
                                                      copy_bytes(cert, cert_len), copy_bytes(elf, elf_len)));
    if (n > capacity || n > UINT32_MAX) n = 0;
    if (n) memcpy(dest, lean_sarray_cptr(result), n);
    lean_dec(result);
    return (uint32_t)n;
}

uint32_t mw_cert_check_arm64_object(const uint8_t *pol, size_t pol_len,
                                    const uint8_t *cert, size_t cert_len,
                                    const uint8_t *obj, size_t obj_len) {
    return check_object(mw_lean_check_arm64_object, mw_lean_explain_arm64_object,
                        pol, pol_len, cert, cert_len, obj, obj_len);
}

uint32_t mw_cert_check_wasm_object(const uint8_t *pol, size_t pol_len,
                                   const uint8_t *cert, size_t cert_len,
                                   const uint8_t *obj, size_t obj_len) {
    return check_object(mw_lean_check_wasm_object, mw_lean_explain_wasm_object,
                        pol, pol_len, cert, cert_len, obj, obj_len);
}

uint32_t mw_cert_check_spirv_object(const uint8_t *pol, size_t pol_len,
                                    const uint8_t *cert, size_t cert_len,
                                    const uint8_t *obj, size_t obj_len) {
    return check_object(mw_lean_check_spirv_object, mw_lean_explain_spirv_object,
                        pol, pol_len, cert, cert_len, obj, obj_len);
}

uint32_t mw_cert_check_metal_object(const uint8_t *pol, size_t pol_len,
                                    const uint8_t *cert, size_t cert_len,
                                    const uint8_t *obj, size_t obj_len) {
    return check_object(mw_lean_check_metal_object, mw_lean_explain_metal_object,
                        pol, pol_len, cert, cert_len, obj, obj_len);
}

uint32_t mw_cert_check_wgsl_object(const uint8_t *pol, size_t pol_len,
                                    const uint8_t *cert, size_t cert_len,
                                    const uint8_t *obj, size_t obj_len) {
    return check_object(mw_lean_check_wgsl_object, mw_lean_explain_wgsl_object,
                        pol, pol_len, cert, cert_len, obj, obj_len);
}

uint32_t mw_cert_check_ptx_launch_bytes(const uint8_t *pol, size_t pol_len,
                                        const uint8_t *text, size_t text_len,
                                        const uint8_t *launch, size_t launch_len) {
    return check_object(mw_cert_check_ptx_launch, mw_lean_explain_ptx_launch,
                        pol, pol_len, text, text_len, launch, launch_len);
}

// Assemble only. The caller must separately certify the returned bytes.
static uint32_t encode_shader(object_encode *encode, object_explain *explain,
                              const uint8_t *pol, size_t pol_len,
                              const uint8_t *cert, size_t cert_len,
                              uint8_t *dest, size_t capacity) {
    error_len = 0;
    if (!pol || !cert || !dest || pol_len > 32768 || cert_len > 32768 || !checker_ready()) return 0;
    lean_object *bytes = encode(copy_bytes(pol, pol_len), copy_bytes(cert, cert_len));
    size_t n = lean_sarray_size(bytes);
    if (n > capacity || n > 131072) n = 0;
    if (n) memcpy(dest, lean_sarray_cptr(bytes), n);
    lean_dec(bytes);
    if (!n)
        save_error(explain(copy_bytes(pol, pol_len), copy_bytes(cert, cert_len),
                           lean_alloc_sarray(1, 0, 0)));
    return (uint32_t)n;
}

uint32_t mw_cert_encode_spirv(const uint8_t *pol, size_t pol_len,
                              const uint8_t *cert, size_t cert_len,
                              uint8_t *dest, size_t capacity) {
    return encode_shader(mw_lean_encode_spirv, mw_lean_explain_spirv_object,
                         pol, pol_len, cert, cert_len, dest, capacity);
}

uint32_t mw_cert_encode_metal(const uint8_t *pol, size_t pol_len,
                              const uint8_t *cert, size_t cert_len,
                              uint8_t *dest, size_t capacity) {
    return encode_shader(mw_lean_encode_metal, mw_lean_explain_metal_object,
                         pol, pol_len, cert, cert_len, dest, capacity);
}

uint32_t mw_cert_encode_wgsl(const uint8_t *pol, size_t pol_len,
                              const uint8_t *cert, size_t cert_len,
                              uint8_t *dest, size_t capacity) {
    return encode_shader(mw_lean_encode_wgsl, mw_lean_explain_wgsl_object,
                         pol, pol_len, cert, cert_len, dest, capacity);
}

uint32_t mw_cert_check_ptx(const uint8_t *pol, size_t pol_len,
                           const uint8_t *cert, size_t cert_len,
                           const uint8_t *obj, size_t obj_len) {
    return check_object(mw_lean_check_ptx, mw_lean_explain_ptx,
                        pol, pol_len, cert, cert_len, obj, obj_len);
}

// Zero means no certified scope. Keep the status and diagnostic ABI separate.
uint64_t mw_cert_ptx_race_scope(const uint8_t *pol, size_t pol_len,
                                const uint8_t *cert, size_t cert_len,
                                const uint8_t *ptx, size_t ptx_len) {
    const size_t limit = 128u * 1024u * 1024u;
    if (!pol || !pol_len || pol_len > limit || !cert || !cert_len || cert_len > limit ||
        !ptx || !ptx_len || ptx_len > limit || !checker_ready()) return 0;
    return mw_lean_ptx_race_scope(copy_bytes(pol, pol_len), copy_bytes(cert, cert_len),
                                  copy_bytes(ptx, ptx_len));
}

uint64_t mw_cert_decode_mach_stream(const uint8_t *data, size_t len) {
    error_len = 0;
    if (len > 128u * 1024u * 1024u) return LIMIT_EXCEEDED;
    if (!data || len < 18) return PARSE_ERROR;
    if (!checker_ready()) return INIT_ERROR;
    return mw_lean_decode_mach_stream(copy_bytes(data, len));
}

typedef uint32_t tv_check(lean_obj_arg, lean_obj_arg, lean_obj_arg, lean_obj_arg);
typedef lean_obj_res tv_explain(lean_obj_arg, lean_obj_arg, lean_obj_arg, lean_obj_arg);
extern tv_check mw_lean_check_x86_cfg_tv, mw_lean_check_arm64_cfg_tv,
    mw_lean_check_wasm_cfg_tv, mw_lean_check_ptx_cfg_tv;
extern tv_explain mw_lean_explain_x86_cfg_tv, mw_lean_explain_arm64_cfg_tv,
    mw_lean_explain_wasm_cfg_tv, mw_lean_explain_ptx_cfg_tv;

static uint32_t check_tv(tv_check *check, tv_explain *explain, const char *missing,
                         const uint8_t *tv, size_t tv_len, const uint8_t *policy, size_t policy_len,
                         const uint8_t *wire, size_t wire_len, const uint8_t *object, size_t object_len) {
    error_len = 0;
    const size_t limit = 128u * 1024u * 1024u;
    if (tv_len > limit || policy_len > limit || wire_len > limit || object_len > limit)
        return LIMIT_EXCEEDED;
    if (!tv || !tv_len) return missing_input(missing);
    if (!policy || !policy_len) return missing_input("missing policy");
    if (!wire || !wire_len) return missing_input("missing certificate");
    if (!object || !object_len) return missing_input("missing object bytes");
    if (!checker_ready()) return INIT_ERROR;
    uint32_t status = check(copy_bytes(tv, tv_len), copy_bytes(policy, policy_len),
                            copy_bytes(wire, wire_len), copy_bytes(object, object_len));
    if (status != OK)
        save_error(explain(copy_bytes(tv, tv_len), copy_bytes(policy, policy_len),
                           copy_bytes(wire, wire_len), copy_bytes(object, object_len)));
    return status;
}

uint32_t mw_cert_check_arm64_cfg_tv(const uint8_t *tv, size_t tv_len,
                                    const uint8_t *policy, size_t policy_len,
                                    const uint8_t *wire, size_t wire_len,
                                    const uint8_t *object, size_t object_len) {
    return check_tv(mw_lean_check_arm64_cfg_tv, mw_lean_explain_arm64_cfg_tv, "missing A6T1",
                    tv, tv_len, policy, policy_len, wire, wire_len, object, object_len);
}

uint32_t mw_cert_check_wasm_cfg_tv(const uint8_t *tv, size_t tv_len,
                                    const uint8_t *policy, size_t policy_len,
                                    const uint8_t *wire, size_t wire_len,
                                    const uint8_t *object, size_t object_len) {
    return check_tv(mw_lean_check_wasm_cfg_tv, mw_lean_explain_wasm_cfg_tv, "missing W3T1",
                    tv, tv_len, policy, policy_len, wire, wire_len, object, object_len);
}

uint32_t mw_cert_check_ptx_cfg_tv(const uint8_t *tv, size_t tv_len,
                                    const uint8_t *policy, size_t policy_len,
                                    const uint8_t *wire, size_t wire_len,
                                    const uint8_t *object, size_t object_len) {
    return check_tv(mw_lean_check_ptx_cfg_tv, mw_lean_explain_ptx_cfg_tv, "missing PXT1",
                    tv, tv_len, policy, policy_len, wire, wire_len, object, object_len);
}

uint32_t mw_cert_check_x86_cfg_tv(const uint8_t *tv, size_t tv_len,
                              const uint8_t *policy, size_t policy_len,
                              const uint8_t *wire, size_t wire_len,
                              const uint8_t *elf, size_t elf_len) {
    return check_tv(mw_lean_check_x86_cfg_tv, mw_lean_explain_x86_cfg_tv, "missing X6T1",
                    tv, tv_len, policy, policy_len, wire, wire_len, elf, elf_len);
}
