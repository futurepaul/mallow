# `pkg/iouring`: Zero-C Lean-Proved Linux `io_uring` Proactor

Pure Mallow + Blood Linux x86-64 `io_uring` proactor with **zero C files** and **zero libc dependency**.

- **L0 Lean Truth Table ([`lean/MallowCert/Core/IoRing.lean`](../../lean/MallowCert/Core/IoRing.lean)):**
  Single source of truth for Linux x86-64 syscall numbers, `io_uring_sqe` (64 B, `align(64)`), `io_uring_cqe` (16 B, `align(16)`), opcodes, flags (`IOSQE_IO_HARDLINK`, `IOSQE_CQE_SKIP_SUCCESS = 0x40`, etc.), 32-bit wrapping ring-index bounds, unbounded-N buffer/fd ownership state machine, conservation laws, deadlock-free CQ draining, and the formal proof contrasting `IOSQE_IO_HARDLINK` vs `IOSQE_IO_LINK` on short reads.
- **Generated Blood ABI ([`src/iouring_gen.blood`](src/iouring_gen.blood)):**
  Generated directly from `Core/IoRing.lean` via `lake exe mw-gen-iouring --write` and verified byte-for-byte with `--check`.
- **Lean-Certified Safe Kernels ([`src/ring_ops.mlw`](src/ring_ops.mlw)):**
  100% `--deny-unsafe --certify-inproc --require-tv-all`, 100% bounds elided, operating on `volatile` ring slices/pools and explicit `buf_state` / `fd_state` ownership arrays. Enforces `IOSQE_IO_HARDLINK` on `READ_FIXED -> CLOSE_DIRECT` chains so short reads never leak direct file descriptors.
- **Audited Syscall Edge ([`edge/linux_iouring_syscalls.mlw`](edge/linux_iouring_syscalls.mlw)):**
  11 tiny `unsafe proc` wrappers emitting raw x86-64 `syscall` (`0F 05`) plus one 1-instruction borrowed-buffer address helper (`mw_iouring_address`).

## Assumptions (`mallow check --assumptions edge/linux_iouring_syscalls.mlw`)

| Procedure | Kernel call | Assumption |
| --- | --- | --- |
| `sys_io_uring_setup` | `io_uring_setup` (425) | `params` points to a 120-byte writable `io_uring_params` buffer |
| `sys_io_uring_enter` | `io_uring_enter` (426) | `fd` is a valid `io_uring` fd |
| `sys_io_uring_register` | `io_uring_register` (427) | `arg` points to a valid registration struct or `iovec` array of length `nr_args` |
| `sys_mmap` | `mmap` (9) | Mapping arguments match the kernel ring offsets (`IORING_OFF_*`) |
| `sys_munmap` | `munmap` (11) | Range was returned by `sys_mmap` and is no longer accessed |
| `sys_openat` | `openat` (257) | `path` is NUL-terminated |
| `sys_getdents64` | `getdents64` (217) | `dirp` has room for `count` bytes |
| `sys_read` | `read` (0) | `buf` has room for `count` bytes |
| `sys_close` | `close` (3) | |
| `sys_close_range` | `close_range` (436) | |
| `mw_iouring_address` | none | Returns the raw address of a borrowed Blood slice |

## Build and Test

```sh
cd lean && lake exe mw-gen-iouring --check
cd ../pkg/iouring && bash build.sh
```
