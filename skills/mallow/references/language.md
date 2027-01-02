# Language

Every `mlw` block on this page is certified by [`check.sh`](../check.sh).

- [File layout](#file-layout) · [Types](#types) · [Statements](#statements) · [Arithmetic](#arithmetic)
- [Proving bounds](#proving-bounds) · [Contracts](#contracts) · [Layouts and pools](#layouts-and-pools) · [Views](#views)
- [SIMD and raw instructions](#simd-and-raw-instructions) · [Inline procs](#inline-procs) · [Many targets](#many-targets)
- [GPU kernels](#gpu-kernels) · [Bounded loops](#bounded-loops) · [Laws](#laws) · [Unsafe edges](#unsafe-edges)

## File layout

```rust mlw
target x86_64(+avx2, +bmi2);

const BLOCK: u64 = 16;
rodata HEX: [u8; 16] = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102];
rodata SQUARES {
  comptime for i in 0..256 {
    emit u8((i * i) & 255);
  }
}

export proc hex_digit(x: u8) -> u8 {
  return HEX[x & 15];
}

export proc low_square(x: u8) -> u8 {
  return SQUARES[x];
}
```

- `target` comes first: `x86_64`, `arm64`, `wasm32`, `ptx`, or several. x86-64 takes features: `+avx2`, `+bmi2`, `+avx512f`, `+avx512bw` and so on. The caller must run on a CPU that has them.
- `import "other.mlw";` brings in its `export proc`s, `inline proc`s, types and constants. Private procs stay private.
- `extern proc host_sum(b: slice<u8>) -> u64;` declares host code. It is trusted, and `check --assumptions` lists it.
- `global table: [u64; 4];` is writable static memory. `--hermetic` refuses it.

## Types

| Type | Notes |
| --- | --- |
| `u8` to `u64`, `i8` to `i64`, `bool`, `f32`, `f64` | |
| `slice<T>`, `mut slice<T>` | Pointer and length. Use `s[i]`, `s.len`, and `s.ptr` in vector operands. |
| `ptr<L>`, `mut ptr<L>` | One value of layout `L`: `p.field` |
| `pool<L>`, `mut pool<L>` | Array of layouts, indexed by `index<L>(i)` |
| `buffer<T>`, `mut buffer<T>` | GPU storage |
| `v128`, `v256`, `v512`, `mask` | CPU vector and AVX-512 mask registers |
| `f32x4`, `u32x4` | GPU vectors, PTX only |
| `type Id = distinct u32;` | Make with `Id(x)`, open with `id.raw()`. Never mixes with `u32`. |
| `enum Mode: u8 { Fast, Slow = 4 }` | `Mode.Fast`. `match` must cover every case or have `_`. |

## Statements

```rust mlw
target x86_64;

enum Op: u8 { Add, Sub }

export proc fold(xs: slice<u32>, op: Op) -> u32 {
  lease total: u32 = 0;
  for i in 0..xs.len {
    match op {
      Op.Add => { total += xs[i]; }
      Op.Sub => { total -= xs[i]; }
    }
  }
  lease n: u32 = 0;
  while true {
    if total < 10 || n == 32 {
      break;
    }
    total = total >> 1;
    n += 1;
  }
  return total;
}
```

- `lease` names a register. It is always mutable. `lease x: u32;` without a value is not zeroed.
- `slot tmp: [u64; 4];` is stack memory, indexed like an array.
- `for i in a..b` and `a..=b`, `while`, `loop`, `break`, `continue`, `return`.
- `check i < s.len;` traps if false, and the compiler knows it is true afterwards. `check static N == 8;` is decided at compile time.
- `comptime for i in 0..4 { … }` unrolls. `comptime if` picks a branch.

### Dispatch through a procedure table

```rust mlw
target x86_64, arm64, wasm32;

table ops = [inc_word, double_word];

export proc dispatch(i: u64, x: u64) -> u64 {
  return tailcall ops[i else keep_word](x);
}

proc inc_word(x: u64) -> u64 { return x + 1; }
proc double_word(x: u64) -> u64 { return x + x; }
proc keep_word(x: u64) -> u64 { return x; }
```

The index is unsigned. An index at least `len(ops)` selects the mandatory default. Tables hold 1 to 4096 same-module procedures. Every entry and the default must have the same signature and calling convention. Native arguments must fit in registers. Use a Wasm engine with tail-call support.

A table tail call releases the current frame. Cycles can use these transfers exclusively. With `bounded(fuel)`, pass the unchanged fuel parameter in the same position to every bounded target. Each transfer consumes one unit and exhaustion returns zero.

## Arithmetic

- Integers wrap. The result has the operands' width: `u32 + u32` is a `u32`, even in a `u64` lease.
- Convert with `u64(x)`. Narrowing keeps the low bits.
- Shift counts are masked to the width on CPUs, so `1 << 32` on a `u32` is 1. A variable shift on x86-64 needs `+bmi2`.
- Division must be proved safe: `d > 0`, or an `if d != 0` guard for unsigned types. Signed division must also rule out the lowest value divided by -1.
- Precedence differs from C: `x & 1 == 0` compares last. Use parentheses anyway.
- Builtins on scalars: `min max select sqrt floor ceil trunc bswap lzcnt tzcnt popcnt`, `load_u16_le`, `load_u32_le`, `load_u64_le`, `f32_to_bits`, `f32_from_bits`. `mulhi` exists on x86-64 and ARM64.

## Proving bounds

The compiler proves each access from the guards on the path to it. A proved access costs nothing on x86-64 and ARM64. These all work:

```rust mlw
target x86_64;

export proc guards(s: slice<u8>, table: slice<u32>, i: u64, j: u64) -> u32
requires table.len >= 256
{
  if i >= s.len {
    return 0;                          // early return
  }
  lease a: u32 = table[s[i]];          // a u8 index fits in 256 entries
  lease b: u32 = table[j & 255];       // mask (ARM64 needs an `if` here)
  lease c: u32 = table[j % table.len]; // table.len is known to be non-zero
  lease d: u32 = table[min(j, table.len - 1)];
  if j < s.len - i {
    d += u32(s[i + j]);                // relational guard, with no overflow
  }
  if s.len >= 4 {
    lease last: u64 = s.len - 4;
    if i <= last {
      d += load_u32_le(s, i);          // four bytes
    }
  }
  return a + b + c + d;
}
```

Two habits fix most failures. Guard the same expression you index with. Subtract from a length you have already bounded instead of adding to an index, which can wrap.

## Contracts

- `requires` and `ensures` take comparisons joined by `&&`, over parameters, `param.len`, constants, and `ret` for the result. No arithmetic.
- `mallow fmt` puts them unindented on their own lines when they don't fit after the signature.
- Inside a file, the compiler proves `requires` at each call. At an `export`, the machine code checks it and traps.
- `ensures` is proved at each `return`, then callers may use it.

```rust mlw
target x86_64;

export proc find(s: slice<u8>, b: u8) -> u64 ensures ret <= s.len {
  for i in 0..s.len {
    if s[i] == b {
      return i;
    }
  }
  return s.len;
}
```

## Layouts and pools

```rust mlw
target x86_64, arm64, wasm32;

layout Node {
  next: u32,
  value: u32,
}

law node_is_8_bytes { sizeof(Node) == 8 && offsetof(Node, value) == 4 }

// Follows at most 64 links. A bad link ends the walk.
export proc sum_list(nodes: pool<Node>, start: u32) -> u32 {
  lease at: u32 = start;
  lease sum: u32 = 0;
  for _step in 0..64 {
    if at >= nodes.len {
      return sum;
    }
    lease node: index<u32 in Node> = index<Node>(at);
    sum += nodes[node].value;
    at = nodes[node].next;
  }
  return sum;
}
```

`layout Rgba align(16) { … }` sets alignment. `packed layout` removes padding. Nothing about an index loaded from memory is known, so guard it as above.

## Views

```rust mlw
target x86_64;

proc fill(dst: mut slice<u8>, v: u8) {
  for i in 0..dst.len {
    dst[i] = v;
  }
}

export proc two_tone(buf: mut slice<u8>, mid: u64) requires mid <= buf.len {
  lease (left, right) = split(buf, mid);
  fill(left, 1);
  fill(right, 2);
}
```

- `buf[a..b]` and `split` make views. Two mutable arguments must not overlap (`E0348`).
- The host can run separate calls concurrently with disjoint mutable slices. See [concurrent access](../../../tests/CONCURRENCY.md#concurrent-access).

## SIMD and raw instructions

Write the instruction, then its operands, destination first. An operand can be a lease, a constant, or memory such as `[src.ptr + i]`, which the compiler must prove in bounds for the full vector width.

```rust mlw
target x86_64(+avx512f, +avx512bw, +bmi2);

export proc zero(dst: mut slice<u8>) {
  lease z: v512;
  vpxord z, z, z;
  lease i: u64 = 0;
  while i < dst.len {
    lease left: u64 = dst.len - i;
    if left < 64 {
      lease tail: mask;
      prefix_mask tail, left;              // one bit for each byte left
      vmovdqu8 [dst.ptr + i] {tail}, z;    // masked store: no scalar tail
      break;
    }
    vmovdqu8 [dst.ptr + i], z;
    i += 64;
  }
  vzeroupper;
}
```

- Masks are written `{tail}` to merge and `{tail} {z}` to zero.
- Safe code may use an allowlist of instructions. Anything else is `E0302`, or `E0701` from Lean.
- **ARM64:** safe procs support bounds-checked NEON `ldr`/`str` Q memory operands, 27 NEON vector ops, `+dotprod` (`udot`/`usdot`), `+i8mm`, and `+aes`/`+sha2` crypto instructions.
- End with `vzeroupper;` when you used `v256` or `v512`.

## Inline procs

`inline proc` replaces macros. It expands at the call, so its accesses are proved against the caller's guards.

```rust mlw
target x86_64(+avx2);

inline proc add_block(mut acc: v256, src: slice<u8>, i: u64) {
  lease t: v256;
  vmovdqu t, [src.ptr + i];
  vpaddb acc, acc, t;
}

export proc sum_two(dst: mut slice<u8>, src: slice<u8>)
requires src.len >= 64
requires dst.len >= 32
{
  lease acc: v256;
  vpxor acc, acc, acc;
  add_block(acc, src, 0);
  add_block(acc, src, 32);
  vmovdqu [dst.ptr], acc;
  vzeroupper;
}
```

`mut` parameters write back to the caller's lease (including `mut u32x4`, `mut f32x4`, and `mut tab: [T; N]`). `const n: u32` must be known at compile time. An `inline proc` that returns void may also take a trailing block parameter `body: block(...)` invoked with `each_tile(cols) |tile| { … }`.

## Many targets

List the targets once and build once for each. `match target { x86_64 => { … } arm64 => { … } _ => { … } }` keeps one branch per build and works in any proc. See [`cross_cpu.mlw`](../examples/cross_cpu.mlw). What each output needs is in [targets.md](targets.md).

## GPU kernels

```rust mlw
target ptx;

// One total per workgroup of 64.
gpu proc block_sums(out: mut buffer<u32>, src: buffer<u32>) workgroup(64) {
  shared cell: [u32; 64];
  lease lane: u32 = local_id.x;
  lease i: u32 = global_id.x;
  if i < src.len {
    cell[lane] = src[i];
  } else {
    cell[lane] = 0;
  }
  barrier();
  if lane == 0 {
    lease total: u32 = 0;
    comptime for k in 0..64 {
      total += cell[k];
    }
    lease group: u32 = group_id.x;
    if group < out.len {
      out[group] = total;
    }
  }
}
```

- **Loops differ by format.** PTX needs `while k < n { … k += 1; }`; Lean rejects a `for` there. SPIR-V, Metal and WGSL need `for k in 0..n` and reject the `while`. `comptime for` unrolls and works on all four.
- IDs: `global_id`, `local_id`, `group_id`, `workgroup_size`, each with `.x`, `.y` and `.z`.
- Every lane must reach the same `barrier()`. Never put one under a lane-dependent `if` (`E0365`).
- Atomics on `buffer<u32>`: `atomic_add`, `atomic_min`, `atomic_max`, `atomic_or`, `atomic_cas`.
- **Scalar parameters** follow the buffers. PTX accepts individual arguments. SPIR-V, Metal and WGSL accept up to 32 `u32` or `f32` fields in one [immutable block](targets.md#what-the-host-must-do).
- **PTX only:** non-inline helper calls, early `return`, `ld_v4_f32`, `st_v4_f32`, math such as `exp2_f32` and `fma_f32`, and INT8 Tensor Cores (`mma_m16n8k32_s8`).
- For SPIR-V, Metal and WGSL, stay inside the [portable subset](targets.md#portable-gpu-subset).

A vec4 access needs an index that is a multiple of four. `<< 2` shows that:

```rust mlw
target ptx;

gpu proc add4(y: mut buffer<f32>, x: buffer<f32>) workgroup(64)
requires x.len >= y.len
{
  lease at: u32 = global_id.x << 2;
  if u64(at) + 4 <= y.len {
    st_v4_f32(y, at, ld_v4_f32(x, at) + ld_v4_f32(y, at));
  }
}
```

## Bounded loops

`export bounded(fuel) proc` halts on every input. Lean proves it from the machine code.

- `fuel` is a `u64` parameter passed in a register. Each loop iteration costs one unit, and the proc returns 0 when it has none left.
- Return something that is never 0 when it finishes, so the caller can tell the two apart. See [`hermetic_fuel.mlw`](../examples/hermetic_fuel.mlw).
- The termination proof covers non-recursive calls to other `bounded` helpers on x86-64, ARM64 and Wasm32. No unsafe code, no I/O, no `requires` or `ensures`, and cannot write to `fuel`.

## Laws

A `law` names a compile-time assertion. Use it to check constants, layout sizes and field offsets.

```rust mlw
target x86_64;

const LANES: u64 = 8;

law lanes_is_pow2 { is_pow2(LANES) }
```

The expression must evaluate to true at compile time. A false result or a runtime dependency fails with `E0205`. Inside a procedure, use `check static <expr>;` for a local assertion.

## Unsafe edges

System calls and unsupported instructions go in `unsafe proc`. Give each one a tiny proc, in a file of its own, and keep every loop and bounds check in safe code.

- Raw instructions, SysV registers, and your own `ret`. Any `name: rdi` binding in the signature is ignored, so arguments arrive where the C ABI puts them.
- Safe procs can't call unsafe ones. The host calls both.
- Build with `--allow-unsafe`. Lean certifies the safe procs and the build lists the others. `mallow verify` refuses the file.

See [`syscall_edge.mlw`](../examples/syscall_edge.mlw).
