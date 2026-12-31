# `pkg/jit`: run Lean-verified code in a sandboxed tab

A browser tab runs in its own process. This package lets such a tab run native Mallow code that arrives after the tab is locked down, although the kernel no longer lets the tab make any memory executable.

1. **The tab**, before it sees untrusted input, maps a few empty code slots as readable and executable. Then it installs a seccomp filter that refuses every `PROT_EXEC` from there on.
2. **The broker**, a separate process, has Lean check an object file, writes its code into an empty slot and seals the slot so nobody can change it. The tab sees the code through the mapping it already has.

x86-64 Linux only. The package is Blood and Mallow. It adds no C.

```blood
// Broker
let filter = mallow_jit.build_zero_exec_filter(mallow_jit.TAB_SYSCALLS)
let pool = mallow_jit.SlotPool.create(8, 65536)? // 8 slots of 64 KiB
defer mallow_jit.SlotPool.close(move pool)
// ... fork the tab ...
pool.send(socket)?

// Tab, before any untrusted input
pool.drop_inherited()? // only after `fork`: the broker's writable descriptors
let slots = mallow_jit.CodeSlots.recv(socket)?
defer slots.unmap()
mallow_jit.enter_sandbox(filter)?

// Broker, whenever there is code to run. `elf` and `cert` are untrusted bytes.
let code = mallow_jit.verify_elf_bytes(elf, cert, .U64U64, "mix")? // Lean
let ready = pool.publish(0, code)? // write and seal
ready.send(socket)?

// Tab
let mix = slots.take(mallow_jit.ReadySlot.recv(socket)?)?
defer mix.unmap()
let answer = mix.call_u64_u64(3, 4)
```

The broker provides `mallow_jit.LeanCert` and `mallow_jit.Linux`. The tab provides only `mallow_jit.Linux`. [`jit_tests.blood`](src/jit_tests.blood) has both sides in full, in the test "a locked-down tab with a writable framebuffer".

## Two modes

| | Slots | Sealed descriptors |
| --- | --- | --- |
| Use it for | Browser tabs, and by default | A tab that holds no writable descriptor |
| Filter | `build_zero_exec_filter` | `build_filter` |
| `PROT_EXEC` after lockdown | Never | One kind of `mmap` |
| Tab may hold writable memfds, such as shared pixels | **Yes** | **No** |
| Code arrives as | Three numbers | A descriptor over `SCM_RIGHTS` |
| Room for code | Fixed before lockdown, each slot used once | Any amount |
| Broker | `SlotPool.publish` | `load_guest`, `SealedCode.send` |
| Tab | `CodeSlots.recv`, `CodeSlots.take` | `SealedCode.recv`, `SealedCode.map` |

**Why the second mode is weaker.** Seccomp sees the flags of a call, not what a descriptor refers to. `build_filter` has to allow `mmap(PROT_READ | PROT_EXEC, MAP_PRIVATE)` for the sealed memfd, so it allows that for every file the tab holds. A compromised tab with a writable memfd writes its own code there, maps it and runs it, past the broker, Lean and the seals. The test "forged code in a writable memfd" does exactly this on the running kernel. The code runs under `build_filter` and does not under `build_zero_exec_filter`.

## What each step checks

| Step | Check | On failure |
| --- | --- | --- |
| Broker, verify | Lean, in this process, accepts the certificate and the ELF bytes under the contract of the call the tab will make | `Rejected` with Lean's reason |
| Broker, verify | The object has one code section, the export, and no relocations | `BadObject` |
| Broker, publish | The slot exists, is unused and is large enough | `NoSuchSlot`, `SlotUsed`, `TooLarge` |
| Broker, publish | All four seals are applied: write, shrink, grow, seal | `Syscall`, and the slot stays used |
| Tab, `CodeSlots.recv` | Every slot came through a read-only descriptor | `WritableSlot` |
| Tab, `CodeSlots.take` | The slot exists and was not taken before | `NoSuchSlot`, `SlotUsed` |
| Tab, call | The guest has the shape of the call | trap |

With sealed descriptors the tab also checks that `F_GET_SEALS` reports all four seals before it maps the code (`NotSealed`), and `verify_guest` checks a policy that came with the guest (`WrongContract`).

**From bytes to code.** `verify_elf_bytes(elf, cert, shape, symbol)` takes bytes in memory and returns a `VerifiedText` or an error. It needs only `LeanCert`, so it cannot reach a system call. A `VerifiedText` only comes from here or from `verify_guest`, which makes the same check. `publish` accepts nothing else, so a rejected object never touches a slot.

**The policy matters as much as the proof.** Lean proves code safe for callers that meet its policy. `sum_bytes(slice<u8>)` is safe when called with a slice, but called with two plain numbers it would read whatever address the first one holds. `verify_elf_bytes` therefore takes no policy. It builds one from the call's shape. `CallShape` has two: `(u64, u64) -> u64` and `(slice<u8>) -> u64`. A new shape needs a policy in [`contract.blood`](src/contract.blood), a trampoline in the edge module and a method on `MappedCode`.

## Why nobody can change a slot

| Who tries | Attempt | Result |
| --- | --- | --- |
| Tab | `mprotect` the slot writable, before or after it has code | `EACCES`: it was mapped through a read-only descriptor |
| Tab | `mprotect` with `PROT_EXEC`, or any `mmap` with it | `EPERM` from the filter |
| Tab | Write through a descriptor | It has none. `recv` closed them |
| Broker | `pwrite`, `ftruncate` or a writable `mmap` after `publish` | `EPERM` from the seals |

The slots are mapped `MAP_SHARED`. With `MAP_PRIVATE` the kernel would let the tab make its own copy writable. `publish` fills the rest of the slot with `int3`, so every byte in it is either verified or a trap.

## The filters

Both return an array of `struct sock_filter`. Refused calls fail with `EPERM` and do not kill the tab.

| Call | `build_zero_exec_filter` | `build_filter` |
| --- | --- | --- |
| `mmap` with `PROT_READ \| PROT_EXEC` and exactly `MAP_PRIVATE` | `EPERM` | allowed |
| Any other `mmap` with `PROT_EXEC` | `EPERM` | `EPERM` |
| `mprotect` with `PROT_EXEC` | `EPERM` | `EPERM` |
| `mmap` and `mprotect` without `PROT_EXEC` | allowed | allowed |
| Calls in the list you pass, such as `TAB_SYSCALLS` | allowed | allowed |
| Everything else, and every i386 or x32 call | `EPERM` | `EPERM` |

Some calls would undo either filter: `open*`, `execve*`, `pkey_mprotect`, `ptrace`, `io_uring_*` and the others in `CODE_SYSCALLS`. `build_zero_exec_filter` traps if your list has one. `build_filter` does not check.

What the filter cannot do for you:

- **Close what the tab should not hold** before `enter_sandbox`. Writable memfds are fine in slot mode. A descriptor that can write to memory that is already executable is not: `/proc/self/mem`, a slot, the tab's own binary or a library. After `fork`, that includes the slot pools of other tabs.
- **Call `enter_sandbox` before starting threads.** It does not cover threads that already run.
- **Map the slots first.** Afterwards `CodeSlots.recv` fails with `EPERM`.

## What you still trust

Lean proves that the code stays in bounds, keeps its stack bounded and restores saved registers. It does **not** prove that the code returns the right answer or that it ever returns. A guest whose `requires` clause fails executes `ud2`, which kills the tab. [`docs/verification.md`](../../docs/verification.md) covers the proof itself.

Outside the proof:

- **The edge module.** [`linux_jit_syscalls.mlw`](edge/linux_jit_syscalls.mlw) is all `unsafe`. Lean checks none of it.
- **The Blood code here**, the compiler's [C bridge](../../compiler/csrc/mw_cert.c) to Lean, the Blood compiler and the assembler that copies the edge module's bytes.
- **The kernel**, for seals, seccomp, `SCM_RIGHTS` and the access mode of a descriptor.
- **The broker**, in slot mode. The tab has no descriptor left to check the seals with, so it relies on the broker to send a `ReadySlot` only after `publish` returned it.

### Assumptions

`mallow check --assumptions edge/linux_jit_syscalls.mlw` lists these 20 procedures and nothing else.

| Procedure | Kernel call | What we assume |
| --- | --- | --- |
| `mw_jit_write` | `write` (1) | The buffer has the given length. Only the tests call it |
| `mw_jit_pwrite` | `pwrite64` (18) | The buffer has the given length |
| `mw_jit_openat` | `openat` (257) | The path ends in NUL. The flags are always `O_RDONLY \| O_CLOEXEC` |
| `mw_jit_close` | `close` (3) | |
| `mw_jit_fcntl` | `fcntl` (72) | Used only with `F_ADD_SEALS`, `F_GET_SEALS` and `F_GETFL`, which take a number or nothing |
| `mw_jit_memfd_create` | `memfd_create` (319) | The name ends in NUL |
| `mw_jit_ftruncate` | `ftruncate` (77) | |
| `mw_jit_mmap` | `mmap` (9) | The address is always `NULL`, so it never replaces a mapping |
| `mw_jit_mprotect` | `mprotect` (10) | Only the tests call it, on memory they mapped |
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

- **A pool cannot grow.** It has at most 256 slots, chosen before lockdown, and each takes code once. When `free_slot` returns `.None`, start another tab. An unused slot costs address space. A published one uses all of `slot_bytes` in memory until the broker closes the pool and every tab has unmapped it.
- **The broker needs `/proc`**, to open the read-only descriptors of its slots.
- **One export per object, with no globals, constant tables, or external calls.** Those need relocations, which the broker refuses instead of applying ([`uses_rodata.mlw`](guest/uses_rodata.mlw) is an example that Lean accepts and the broker refuses). Calls between procedures inside the same object resolve inside `.text` with zero relocations and run live ([`call_private.mlw`](guest/call_private.mlw)).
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

After that, `blood test` works on its own. The tests fork real tabs, install the real filters and compare what the kernel says with and without them. For `blood test --asan`, set `ASAN_OPTIONS=detect_leaks=0`: Lean never frees the big numbers it allocates once at startup.
