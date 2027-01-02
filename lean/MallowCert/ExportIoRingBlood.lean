import Lean
import MallowCert.Core.IoRing

/-! Generate `pkg/iouring/src/iouring_gen.blood` directly from `MallowCert.Core.IoRing`.
    Supports `--write` (default) and `--check` (fails nonzero if file is stale). -/
namespace MallowCert.ExportIoRing
open MallowCert.Core.IoRing

private def hexU8 (v : UInt8) : String :=
  let n := v.toNat
  let hi := n / 16
  let lo := n % 16
  let dig := fun d => if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)
  s!"0x{dig hi}{dig lo}"

private def renderFieldTable (fnName : String) (fs : List FieldSpec) : String :=
  let rows := fs.map fun f =>
    s!"        FieldLayout \{ name: \"{f.name}\", offset: {f.offset}, width: {f.width} }"
  "pub fn " ++ fnName ++ "() -> Vec<FieldLayout> {\n    [\n" ++
    ",\n".intercalate rows ++ "\n    ]\n}"

private def header : String :=
  "// GENERATED FROM lean/MallowCert/Core/IoRing.lean — DO NOT EDIT BY HAND\nnamespace mallow_iouring"

private def syscalls : String :=
  s!"// Linux x86-64 syscall numbers (verified against asm/unistd_64.h).
pub const SYS_READ: u32 = {SYS_READ}
pub const SYS_CLOSE: u32 = {SYS_CLOSE}
pub const SYS_MMAP: u32 = {SYS_MMAP}
pub const SYS_MUNMAP: u32 = {SYS_MUNMAP}
pub const SYS_GETDENTS64: u32 = {SYS_GETDENTS64}
pub const SYS_OPENAT: u32 = {SYS_OPENAT}
pub const SYS_IO_URING_SETUP: u32 = {SYS_IO_URING_SETUP}
pub const SYS_IO_URING_ENTER: u32 = {SYS_IO_URING_ENTER}
pub const SYS_IO_URING_REGISTER: u32 = {SYS_IO_URING_REGISTER}
pub const SYS_CLOSE_RANGE: u32 = {SYS_CLOSE_RANGE}"

private def sizesAndOffsets : String :=
  s!"// Linux x86-64 io_uring ABI struct sizes and field offsets.
pub const SQE_SIZE: u64 = {SQE_SIZE}
pub const SQE_ALIGN: u64 = {SQE_ALIGN}
pub const SQE_OFF_OPCODE: u64 = {SQE_OFF_OPCODE}
pub const SQE_OFF_FLAGS: u64 = {SQE_OFF_FLAGS}
pub const SQE_OFF_IOPRIO: u64 = {SQE_OFF_IOPRIO}
pub const SQE_OFF_FD: u64 = {SQE_OFF_FD}
pub const SQE_OFF_OFF: u64 = {SQE_OFF_OFF}
pub const SQE_OFF_ADDR: u64 = {SQE_OFF_ADDR}
pub const SQE_OFF_LEN: u64 = {SQE_OFF_LEN}
pub const SQE_OFF_OP_FLAGS: u64 = {SQE_OFF_OP_FLAGS}
pub const SQE_OFF_USER_DATA: u64 = {SQE_OFF_USER_DATA}
pub const SQE_OFF_BUF_INDEX: u64 = {SQE_OFF_BUF_INDEX}
pub const SQE_OFF_PERSONALITY: u64 = {SQE_OFF_PERSONALITY}
pub const SQE_OFF_FILE_INDEX: u64 = {SQE_OFF_FILE_INDEX}
pub const SQE_OFF_ADDR3: u64 = {SQE_OFF_ADDR3}

pub const CQE_SIZE: u64 = {CQE_SIZE}
pub const CQE_ALIGN: u64 = {CQE_ALIGN}
pub const CQE_OFF_USER_DATA: u64 = {CQE_OFF_USER_DATA}
pub const CQE_OFF_RES: u64 = {CQE_OFF_RES}
pub const CQE_OFF_FLAGS: u64 = {CQE_OFF_FLAGS}

pub const PARAMS_SIZE: u64 = {PARAMS_SIZE}
pub const PARAMS_OFF_SQ_ENTRIES: u64 = {PARAMS_OFF_SQ_ENTRIES}
pub const PARAMS_OFF_CQ_ENTRIES: u64 = {PARAMS_OFF_CQ_ENTRIES}
pub const PARAMS_OFF_FLAGS: u64 = {PARAMS_OFF_FLAGS}
pub const PARAMS_OFF_SQ_THREAD_CPU: u64 = {PARAMS_OFF_SQ_THREAD_CPU}
pub const PARAMS_OFF_SQ_THREAD_IDLE: u64 = {PARAMS_OFF_SQ_THREAD_IDLE}
pub const PARAMS_OFF_FEATURES: u64 = {PARAMS_OFF_FEATURES}
pub const PARAMS_OFF_WQ_FD: u64 = {PARAMS_OFF_WQ_FD}
pub const PARAMS_OFF_SQ_OFF: u64 = {PARAMS_OFF_SQ_OFF}
pub const PARAMS_OFF_CQ_OFF: u64 = {PARAMS_OFF_CQ_OFF}

pub const SQRING_OFF_HEAD: u64 = {SQRING_OFF_HEAD}
pub const SQRING_OFF_TAIL: u64 = {SQRING_OFF_TAIL}
pub const SQRING_OFF_RING_MASK: u64 = {SQRING_OFF_RING_MASK}
pub const SQRING_OFF_RING_ENTRIES: u64 = {SQRING_OFF_RING_ENTRIES}
pub const SQRING_OFF_FLAGS: u64 = {SQRING_OFF_FLAGS}
pub const SQRING_OFF_DROPPED: u64 = {SQRING_OFF_DROPPED}
pub const SQRING_OFF_ARRAY: u64 = {SQRING_OFF_ARRAY}

pub const CQRING_OFF_HEAD: u64 = {CQRING_OFF_HEAD}
pub const CQRING_OFF_TAIL: u64 = {CQRING_OFF_TAIL}
pub const CQRING_OFF_RING_MASK: u64 = {CQRING_OFF_RING_MASK}
pub const CQRING_OFF_RING_ENTRIES: u64 = {CQRING_OFF_RING_ENTRIES}
pub const CQRING_OFF_OVERFLOW: u64 = {CQRING_OFF_OVERFLOW}
pub const CQRING_OFF_CQES: u64 = {CQRING_OFF_CQES}
pub const CQRING_OFF_FLAGS: u64 = {CQRING_OFF_FLAGS}

pub const RSRC_REGISTER_SIZE: u64 = {RSRC_REGISTER_SIZE}
pub const RSRC_REGISTER_OFF_NR: u64 = {RSRC_REGISTER_OFF_NR}
pub const RSRC_REGISTER_OFF_FLAGS: u64 = {RSRC_REGISTER_OFF_FLAGS}
pub const RSRC_REGISTER_OFF_DATA: u64 = {RSRC_REGISTER_OFF_DATA}
pub const RSRC_REGISTER_OFF_TAGS: u64 = {RSRC_REGISTER_OFF_TAGS}

pub const RSRC_UPDATE2_SIZE: u64 = {RSRC_UPDATE2_SIZE}
pub const RSRC_UPDATE2_OFF_OFFSET: u64 = {RSRC_UPDATE2_OFF_OFFSET}
pub const RSRC_UPDATE2_OFF_DATA: u64 = {RSRC_UPDATE2_OFF_DATA}
pub const RSRC_UPDATE2_OFF_TAGS: u64 = {RSRC_UPDATE2_OFF_TAGS}
pub const RSRC_UPDATE2_OFF_NR: u64 = {RSRC_UPDATE2_OFF_NR}

pub const IOVEC_SIZE: u64 = {IOVEC_SIZE}
pub const IOVEC_OFF_BASE: u64 = {IOVEC_OFF_BASE}
pub const IOVEC_OFF_LEN: u64 = {IOVEC_OFF_LEN}"

private def opcodesAndFlags : String :=
  s!"// io_uring opcodes, flags, register ops, mmap offsets, features, and errnos.
pub const IORING_OP_NOP: u8 = {IORING_OP_NOP}
pub const IORING_OP_READV: u8 = {IORING_OP_READV}
pub const IORING_OP_READ_FIXED: u8 = {IORING_OP_READ_FIXED}
pub const IORING_OP_ACCEPT: u8 = {IORING_OP_ACCEPT}
pub const IORING_OP_OPENAT: u8 = {IORING_OP_OPENAT}
pub const IORING_OP_CLOSE: u8 = {IORING_OP_CLOSE}
pub const IORING_OP_READ: u8 = {IORING_OP_READ}
pub const IORING_OP_SEND: u8 = {IORING_OP_SEND}
pub const IORING_OP_RECV: u8 = {IORING_OP_RECV}

pub const IOSQE_FIXED_FILE: u8 = {hexU8 IOSQE_FIXED_FILE}
pub const IOSQE_IO_DRAIN: u8 = {hexU8 IOSQE_IO_DRAIN}
pub const IOSQE_IO_LINK: u8 = {hexU8 IOSQE_IO_LINK}
pub const IOSQE_IO_HARDLINK: u8 = {hexU8 IOSQE_IO_HARDLINK}
pub const IOSQE_ASYNC: u8 = {hexU8 IOSQE_ASYNC}
pub const IOSQE_BUFFER_SELECT: u8 = {hexU8 IOSQE_BUFFER_SELECT}
pub const IOSQE_CQE_SKIP_SUCCESS: u8 = {hexU8 IOSQE_CQE_SKIP_SUCCESS}

pub const IORING_SETUP_CQSIZE: u32 = {IORING_SETUP_CQSIZE}
pub const IORING_SETUP_COOP_TASKRUN: u32 = {IORING_SETUP_COOP_TASKRUN}
pub const IORING_SETUP_SINGLE_ISSUER: u32 = {IORING_SETUP_SINGLE_ISSUER}
pub const IORING_SETUP_DEFER_TASKRUN: u32 = {IORING_SETUP_DEFER_TASKRUN}

pub const IORING_ENTER_GETEVENTS: u32 = {IORING_ENTER_GETEVENTS}

pub const IORING_REGISTER_BUFFERS: u32 = {IORING_REGISTER_BUFFERS}
pub const IORING_UNREGISTER_BUFFERS: u32 = {IORING_UNREGISTER_BUFFERS}
pub const IORING_REGISTER_FILES: u32 = {IORING_REGISTER_FILES}
pub const IORING_UNREGISTER_FILES: u32 = {IORING_UNREGISTER_FILES}
pub const IORING_REGISTER_FILES2: u32 = {IORING_REGISTER_FILES2}
pub const IORING_REGISTER_FILES_UPDATE2: u32 = {IORING_REGISTER_FILES_UPDATE2}
pub const IORING_RSRC_REGISTER_SPARSE: u32 = {IORING_RSRC_REGISTER_SPARSE}

pub const IORING_OFF_SQ_RING: u64 = {IORING_OFF_SQ_RING}
pub const IORING_OFF_CQ_RING: u64 = {IORING_OFF_CQ_RING}
pub const IORING_OFF_SQES: u64 = {IORING_OFF_SQES}

pub const IORING_FEAT_SINGLE_MMAP: u32 = {IORING_FEAT_SINGLE_MMAP}
pub const IORING_FEAT_NODROP: u32 = {IORING_FEAT_NODROP}
pub const IORING_FEAT_SUBMIT_STABLE: u32 = {IORING_FEAT_SUBMIT_STABLE}

pub const IORING_FILE_INDEX_ALLOC: u32 = {IORING_FILE_INDEX_ALLOC}

pub const ERRNO_ENOENT: i32 = {ERRNO_ENOENT}
pub const ERRNO_EBADF: i32 = {ERRNO_EBADF}
pub const ERRNO_EBUSY: i32 = {ERRNO_EBUSY}
pub const ERRNO_EINVAL: i32 = {ERRNO_EINVAL}
pub const ERRNO_ECONNRESET: i32 = {ERRNO_ECONNRESET}
pub const ERRNO_ECANCELED: i32 = {ERRNO_ECANCELED}"

private def stateCodes : String :=
  s!"// Proactor ownership state codes (matching Lean Core/IoRing.lean and ring_ops.mlw).
pub const BUF_STATE_OWNED: u8 = {BUF_STATE_OWNED}
pub const BUF_STATE_SQ_QUEUED: u8 = {BUF_STATE_SQ_QUEUED}
pub const BUF_STATE_IN_FLIGHT: u8 = {BUF_STATE_IN_FLIGHT}
pub const BUF_STATE_COMPLETED: u8 = {BUF_STATE_COMPLETED}
pub const BUF_STATE_RECLAIMED: u8 = {BUF_STATE_RECLAIMED}

pub const FD_STATE_CLOSED: u8 = {FD_STATE_CLOSED}
pub const FD_STATE_OPENING: u8 = {FD_STATE_OPENING}
pub const FD_STATE_OPEN: u8 = {FD_STATE_OPEN}
pub const FD_STATE_CLOSING: u8 = {FD_STATE_CLOSING}"

private def fieldTables : String :=
  "@derive(Eq, Show)\npub struct FieldLayout {\n    pub name: str\n    pub offset: u64\n    pub width: u64\n}\n\n" ++
  renderFieldTable "sqe_field_layout" sqeFields ++ "\n\n" ++
  renderFieldTable "cqe_field_layout" cqeFields

private def generatedTest : String :=
  "test \"Lean-generated SQE and CQE field offset tables pack cleanly\" {
    let sqe = sqe_field_layout()
    let cursor: u64 = 0
    for f in sqe {
        assert f.offset == cursor
        assert f.width > 0
        assert cursor % f.width == 0
        cursor += f.width
    }
    assert cursor == SQE_SIZE

    let cqe = cqe_field_layout()
    let cqe_cursor: u64 = 0
    for f in cqe {
        assert f.offset == cqe_cursor
        assert f.width > 0
        assert cqe_cursor % f.width == 0
        cqe_cursor += f.width
    }
    assert cqe_cursor == CQE_SIZE
    assert IOSQE_CQE_SKIP_SUCCESS == 0x40
}"

def generate : String :=
  "\n\n".intercalate [header, syscalls, sizesAndOffsets, opcodesAndFlags, stateCodes, fieldTables, generatedTest] ++ "\n"

end MallowCert.ExportIoRing

def MallowCert.exportIoRingBlood : String := MallowCert.ExportIoRing.generate

def main (args : List String) : IO UInt32 := do
  unless args == [] || args == ["--write"] || args == ["--check"] do
    IO.eprintln "usage: mw-gen-iouring [--write|--check]"
    return 2
  let path : System.FilePath := "../pkg/iouring/src/iouring_gen.blood"
  let generated := MallowCert.exportIoRingBlood
  if ← path.pathExists then
    if (← IO.FS.readBinFile path) == generated.toUTF8 then
      return 0
  if args == ["--check"] then
    IO.eprintln s!"Stale {path}. Run lake exe mw-gen-iouring --write from lean/."
    return 1
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile path generated
  return 0
