# `pkg/jit`: run Lean-verified code in a sandboxed tab

A browser tab runs in its own process. Its seccomp filter refuses the two usual ways to make new code runnable: `mprotect` with `PROT_EXEC`, and an anonymous executable `mmap`. This package loads native Mallow code into such a tab in two steps, and neither step needs an exception to that rule.

1. **The broker** has Lean check the object file, copies its code into a memfd and seals the memfd so nobody can change it.
2. **The tab** receives the descriptor over a Unix socket, confirms the seals and maps the code read-only and executable.

x86-64 Linux only. The package is Blood and Mallow. It adds no C.

```blood
// Broker
let guest = mallow_jit.Guest.build(mallow_path, "guest/mix.mlw", "mix", .U64U64, out_dir)?
let code = mallow_jit.load_guest(guest, "mix", .U64U64)? // Lean, then memfd and seals
defer mallow_jit.SealedCode.close(move code)
code.send(socket)?

// Tab, after fork
mallow_jit.enter_sandbox(filter)? // from mallow_jit.build_filter(mallow_jit.TAB_SYSCALLS)
let mix = mallow_jit.SealedCode.recv(socket)?.map()?
defer mix.unmap()
let answer = mix.call_u64_u64(3, 4)
```

The broker provides `mallow_jit.LeanCert` and `mallow_jit.Linux`. The tab provides only `mallow_jit.Linux`. See the first test in [`jit_tests.blood`](src/jit_tests.blood) for both sides.

## What each step checks

| Step | Check | On failure |
| --- | --- | --- |
| Broker | The policy is byte for byte the contract of the call the tab will make | `WrongContract` |
| Broker | Lean, in this process, accepts the policy, certificate and ELF bytes together | `Rejected` with Lean's reason |
| Broker | The object has one code section, the export, and no relocations | `BadObject` |
| Broker | All four seals are applied: write, shrink, grow, seal | `Syscall` |
| Tab | `F_GET_SEALS` reports all four, before `mmap` | `NotSealed` |
| Tab | The guest has the shape of the call | trap |

`verify_guest` needs only `LeanCert`. It cannot reach a system call, so a refused guest never gets a memfd.

**The policy matters as much as the proof.** Lean proves code safe for callers that meet its policy. `sum_bytes(slice<u8>)` is safe when called with a slice, but called with two plain numbers it would read whatever address the first one holds. The broker therefore builds the only policy it accepts from the call's shape. `CallShape` has two: `(u64, u64) -> u64` and `(slice<u8>) -> u64`. A new shape needs a policy in [`contract.blood`](src/contract.blood), a trampoline in the edge module and a method on `MappedCode`.

## The filter

`build_filter` returns an array of `struct sock_filter`. Refused calls fail with `EPERM` and do not kill the tab.

| Call | Result |
| --- | --- |
| `mmap` with `PROT_READ \| PROT_EXEC` and exactly `MAP_PRIVATE` | allowed |
| Any other `mmap` with `PROT_EXEC`: writable, anonymous, shared or `MAP_FIXED` | `EPERM` |
| `mprotect` with `PROT_EXEC` | `EPERM` |
| `mmap` and `mprotect` without `PROT_EXEC` | allowed |
| Calls in the list you pass, such as `TAB_SYSCALLS` | allowed |
| Everything else, and every i386 or x32 call | `EPERM` |

**Critical limit — writable file descriptors defeat this filter.** Seccomp sees syscall flags, not file descriptors or seals. If a compromised tab holds **any** writable descriptor (for example, a `memfd` for shared framebuffer pixels), it can write arbitrary bytes into that descriptor and call `mmap(PROT_READ | PROT_EXEC, MAP_PRIVATE)` on it — bypassing the broker, Lean, and `F_GET_SEALS` completely (verified on Linux 7.3; `MFD_NOEXEC_SEAL` does not prevent it). This package's filter is therefore safe **only** when the tab holds zero writable file descriptors:

- Close every inherited descriptor before `enter_sandbox`, and never hold writable file or `memfd` descriptors in the tab.
- Call `enter_sandbox` before starting threads. It does not cover threads that already run.
- Do not add calls that open files or make memory executable another way. `TAB_SYSCALLS` lists the ones to avoid.

**Stronger pattern for tabs that hold writable `memfd`s:** pre-map $N$ empty code-slot `memfd`s as `PROT_READ | PROT_EXEC` through read-only descriptors *before* handling untrusted input, drop the tab's writable descriptors, and then install a seccomp filter that forbids **every** `PROT_EXEC` `mmap`/`mprotect` unconditionally. The broker holds the writable descriptors, writes Lean-verified `.text` into a slot, and seals it while mapped (tested on Linux 7.3: sealing works while mapped, and the tab can never make the slot writable).

## What you still trust

Lean proves that the code stays in bounds, keeps its stack bounded and restores saved registers. It does **not** prove that the code returns the right answer or that it ever returns. A guest whose `requires` clause fails executes `ud2`, which kills the tab. [`docs/verification.md`](../../docs/verification.md) covers the proof itself.

Outside the proof:

- **The edge module.** [`linux_jit_syscalls.mlw`](edge/linux_jit_syscalls.mlw) is all `unsafe`. Lean checks none of it.
- **The Blood code here**, the compiler's [C bridge](../../compiler/csrc/mw_cert.c) to Lean, the Blood compiler and the assembler that copies the edge module's bytes.
- **The kernel**, for seals, seccomp and `SCM_RIGHTS`.

### Assumptions

`mallow check --assumptions edge/linux_jit_syscalls.mlw` lists these 17 procedures and nothing else.

| Procedure | Kernel call | What we assume |
| --- | --- | --- |
| `mw_jit_write` | `write` (1) | The buffer has the given length |
| `mw_jit_close` | `close` (3) | |
| `mw_jit_fcntl` | `fcntl` (72) | Used only with `F_ADD_SEALS` and `F_GET_SEALS`, which take a number |
| `mw_jit_memfd_create` | `memfd_create` (319) | The name ends in NUL |
| `mw_jit_mmap` | `mmap` (9) | The address is always `NULL`, so it never replaces a mapping |
| `mw_jit_mprotect` | `mprotect` (10) | Only the tests call it, on a page they own |
| `mw_jit_munmap` | `munmap` (11) | The range came from `mw_jit_mmap` and nothing still runs in it |
| `mw_jit_socketpair` | `socketpair` (53) | `fds` has room for two `i32` |
| `mw_jit_sendmsg` | `sendmsg` (46) | The block is the 160 bytes laid out in [`channel.blood`](src/channel.blood) |
| `mw_jit_recvmsg` | `recvmsg` (47) | Same |
| `mw_jit_fork` | `fork` (57) | The child does not allocate, since another thread may have held a lock |
| `mw_jit_waitpid` | `wait4` (61) | `status` has room for one `i32` |
| `mw_jit_exit` | `exit_group` (231) | |
| `mw_jit_no_new_privs` | `prctl` (157) | |
| `mw_jit_seccomp` | `prctl` (157) | The filter has at most 65,535 instructions |
| `mw_jit_call_u64_u64` | none | The address is the entry of code verified for `(u64, u64) -> u64` |
| `mw_jit_call_slice_u8_u64` | none | The address is the entry of code verified for `(slice<u8>) -> u64`, and the slice is valid |

## Limits

- **One export per object, with no calls, globals or tables.** Those need relocations, which the broker refuses instead of applying. [`call_private.mlw`](guest/call_private.mlw) is an example that Lean accepts and the broker does not.
- **Lean runs in the broker**, on the calling thread. The tab never needs it, but both live in one package, so both binaries link the Lean archives.
- **The raw encoder has no names for parameters.** Edge procedures use registers directly. It also adds a `ret` after the last instruction, so most procedures end in two.

## Build and test

```sh
./scripts/build.sh      # once, from the repository root: the compiler and Lean
bash pkg/jit/build.sh   # this package
```

The script:

1. Builds the edge module and compares [`vendor/linux_jit_syscalls.S`](vendor/linux_jit_syscalls.S) with it, down to the assembled bytes. `--update` replaces the file.
2. Stages the compiler's Lean archives in `vendor/lib/`, because Blood only links files inside the package. Git ignores them.
3. Runs `blood check`, `blood lint` and `blood test`.

After that, `blood test` works on its own. The tests fork real tabs, install the real filter and compare what the kernel says with and without it.
