# Errors

Each rejected snippet below is compiled by [`check.sh`](../check.sh) and must fail with the code shown.

- [Bounds](#e0341-cannot-prove-the-access) · [Requires](#e0341-a-call-breaks-requires) · [Division](#e0341-division) · [`vzeroupper`](#e0324-missing-vzeroupper)
- [GPU bounds](#gpu-bounds) · [GPU barriers](#e0365-barrier-under-a-divergent-branch) · [GPU write races](#e0701-write-race)
- [Unsafe code](#e0701-unsafe-code) · [Lean rejections](#e0701-rejected-by-lean) · [All codes](#all-codes)

## E0341: cannot prove the access

`cannot prove slice index is within bounds 0 <= idx < len`

<!-- rejected: E0341 -->
```text
target x86_64;
export proc get(s: slice<u8>, i: u64) -> u8 {
  return s[i];
}
```

Guard it. Pick what should happen when the index is bad:

```mlw
target x86_64;

export proc get_or_zero(s: slice<u8>, i: u64) -> u8 {
  if i < s.len {
    return s[i];
  }
  return 0;
}

export proc get_or_trap(s: slice<u8>, i: u64) -> u8 {
  check i < s.len;
  return s[i];
}

export proc first(s: slice<u8>) -> u8 requires s.len > 0 {
  return s[0];
}
```

**Vector loops.** `i + 32` can wrap, so this guard proves nothing:

<!-- rejected: E0341 -->
```text
target x86_64(+avx2);
export proc zero(dst: mut slice<u8>) {
  lease z: v256;
  vpxor z, z, z;
  lease i: u64 = 0;
  while i + 32 <= dst.len {
    vmovdqu [dst.ptr + i], z;
    i += 32;
  }
  vzeroupper;
}
```

Subtract from the length, after checking that it is large enough:

```mlw
target x86_64(+avx2);

export proc zero_blocks(dst: mut slice<u8>) {
  lease z: v256;
  vpxor z, z, z;
  lease i: u64 = 0;
  if dst.len >= 32 {
    lease last: u64 = dst.len - 32;
    while i <= last {
      vmovdqu [dst.ptr + i], z;
      i += 32;
    }
  }
  vzeroupper;
}
```

**Two slices.** A loop over `dst.len` says nothing about `src`. Add `requires src.len >= dst.len`, or return early when it is shorter.

**`u32` indexes.** `i + 1` wraps at 32 bits. Widen, then guard the same value: `lease j: u64 = u64(i) + 1; if j < s.len { … s[j] … }`.

## E0341: a call breaks `requires`

`call to 'g' does not satisfy callee requires contract`

<!-- rejected: E0341 -->
```text
target x86_64;
proc head(s: slice<u8>) -> u8 requires s.len > 0 {
  return s[0];
}
export proc f(s: slice<u8>) -> u8 {
  return head(s);
}
```

Guard the call with `if s.len > 0`, or give `f` the same `requires`.

**At run time**, an export whose `requires` is broken by the host traps: `SIGILL` from `ud2` on x86-64, `SIGTRAP` from `brk` on ARM64, `unreachable` in Wasm. That is a bug in the caller. The C wrappers `mw_<name>` from `bindgen` assert first and name the clause. GPU kernels don't trap.

`unsupported requires contract expression` (`E0302`) means the clause does arithmetic. Compare plain parameters, or `check` inside the body.

## E0341: division

`requires b != 0` is not enough. The prover wants an ordering:

<!-- rejected: E0341 -->
```text
target x86_64;
export proc ratio(a: u32, b: u32) -> u32 requires b != 0 {
  return a / b;
}
```

```mlw
target x86_64;

export proc ratio(a: u32, b: u32) -> u32 requires b > 0 {
  return a / b;
}

export proc ratio_or_zero(a: u32, b: u32) -> u32 {
  if b != 0 {
    return a / b;
  }
  return 0;
}
```

Signed division also has to rule out the lowest value divided by -1. `requires b > 0` covers both.

## E0324: missing `vzeroupper`

`live wide vector state spans call to 'g' without vzeroupper`

<!-- rejected: E0324 -->
```text
target x86_64(+avx2);
proc g(x: u32) -> u32 {
  return x;
}
export proc f(s: mut slice<u8>, x: u32) -> u32 requires s.len >= 32 {
  lease v: v256;
  vpxor v, v, v;
  vmovdqu [s.ptr], v;
  return g(x);
}
```

Put `vzeroupper;` before the call. Also put one before each `return` of a proc that used `v256` or `v512`. **Nothing reports that one.** The code stays safe, but SSE code that runs next can be much slower.

`vector value live across call … in a caller-saved vector register` (`E0302`) is different: the callee may destroy your vector. Store it first, or make the callee an `inline proc`.

## GPU bounds

The rule is the same, and an unguarded lane ID is the usual cause:

<!-- rejected: E0341 -->
```text
target ptx;
gpu proc ones(out: mut buffer<u32>) workgroup(64) {
  out[global_id.x] = 1;
}
```

```mlw
target ptx;

gpu proc ones(out: mut buffer<u32>) workgroup(64) {
  lease i: u32 = global_id.x;
  if i < out.len {
    out[i] = 1;
  }
}
```

- `E0344` on `ld_v4_*` or `st_v4_*`: the index is not known to be a multiple of four. Compute it with `<< 2`.
- `cannot prove slot array index` or `shared array index out of bounds`: guard the index into a `shared` array, or mask it with `& (SIZE - 1)`.

## E0365: barrier under a divergent branch

<!-- rejected: E0365 -->
```text
target ptx;
gpu proc stuck(out: mut buffer<u32>) workgroup(64) {
  if local_id.x == 0 {
    barrier();
  }
}
```

Lanes that skip the barrier would leave the others waiting for ever. Move `barrier()` out of the `if`. Branching on `group_id` is fine, because a whole group agrees on it.

## E0701: write race

`distinct invocations may store to the same bytes of buffer 'out' (write race)`

<!-- rejected: E0701 -->
```text
target ptx;
gpu proc last_wins(out: mut buffer<u32>) workgroup(64) {
  if out.len > 0 {
    out[0] = local_id.x;
  }
}
```

Index by `global_id.x`, let one lane write (`if global_id.x == 0`), or use an atomic. All four GPU formats (`ptx`, `spv`, `metal`, `wgsl`) share `Core/RaceFree.lean` and reject global WW, global RW, and unsynchronized shared-memory races.

## E0701: unsafe code

`--deny-unsafe: 'edge.mlw' contains an unsafe procedure …`

<!-- rejected: E0701 -->
```text
target x86_64;
export unsafe proc cycles() -> u64 {
  rdtsc;
  ret;
}
```

| You run | Safe procs | Unsafe procs |
| --- | --- | --- |
| `build` | Lean must accept them | Refused in objects |
| `build --deny-unsafe` | Lean must accept them | Refused in every format |
| `build --allow-unsafe` | Lean must accept them | Written, listed as assumptions, not checked |
| `verify` | Checked again | The file is refused |

Move the unsafe proc into its own file, build that file with `--allow-unsafe`, and keep `--deny-unsafe` on everything else. The two flags can't be combined.

## E0701: rejected by Lean

`Rejected by Lean: … proc 'f', PC 12 (…): …` means the front end was satisfied and the proof was not. No file was written. The message names the instruction. Run `mallow build --emit asm` to read the listing around it.

| Reason | Usual fix |
| --- | --- |
| `memory bounds, alignment or permissions not proven` | Guard the exact expression used as the index. |
| `call target … missing or callee contract mismatch` | Link the callee, or import its file instead of declaring it `extern`. `io proc` calls to an `extern io proc` hit this today. |
| `loop stride, guard or no-wrap bound not proven` (PTX) | Use `while k < n { … k += 1; }`, not `for`. |
| `unsupported selection phi`, `unsupported block arguments`, `unsupported call 'min'` | Outside the [portable GPU subset](targets.md#portable-gpu-subset). Build PTX, or rewrite. |

If the code is clearly safe and still rejected, it is a prover gap. Reduce it to a few lines and report it. Never switch to `unsafe` to silence it.

## All codes

| Code | Meaning | Fix |
| --- | --- | --- |
| `E0101`, `E0102` | Syntax | Compare with the [language page](language.md). `lease mut`, `as`, `?:` and integer `match` don't exist. |
| `E0103`, `E0202` | A JSX tag that was removed or is unknown | Use plain statements and `inline proc`. |
| `E0201`, `E0203`, `E0204` | Compile-time constant, inline argument, or expansion limit | Pass constants to `const` parameters. Shorten unrolls. |
| `E0205` | A `law` is false or has no proof | Simplify it to integer `select` and arithmetic. `--allow-sampled` is not a proof. |
| `E0301` | Unknown name or type | Check the import. `own<T>` and channels land here. |
| `E0302` | Type or instruction error | Cast explicitly. For variable shifts add `+bmi2`. |
| `E0324` | Wide vector state across a call | `vzeroupper;` |
| `E0341` | Bounds, `requires`, or division | See above. |
| `E0342` | Write through a read-only `slice` | Take `mut slice<T>`. |
| `E0344` | vec4 index not a multiple of four | `<< 2` |
| `E0346` | Buffer still in flight when an `io proc` returns | Complete the I/O on every path. |
| `E0348` | Two mutable arguments may overlap, or `par for` shape | `split` the slice, or pass separate ones. |
| `E0349` | A `return` breaks `ensures` | Clamp the value, or weaken the clause. |
| `E0357`, `E0358` | Bare `ptr`, or a pointer stored in memory | Use `slice`, `ptr<L>`, or an index. |
| `E0365`, `E0366` | Divergent barrier, or something a `gpu proc` can't use | See above. |
| `E0370` to `E0376` | Ownership rules. `E0370` also covers `bounded(fuel)` misuse. | Read the note under the error. |
| `E0501` | File not found or unreadable | |
| `E0701` | Lean or the object writer refused | See above. |
| `W0602` (lint) | A SIMD kernel has no `equiv` law | Add one if the kernel is small, or test against a reference. |
| `W0609` (lint) | A `lease` shadows a parameter name | Rename the `lease` to avoid silent shadowing. |
