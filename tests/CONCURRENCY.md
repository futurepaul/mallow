# Borrowing and fork-join on x86-64

## I/O

An `io proc` must return every caller borrow live, including on early returns.
An explicit retained-global policy can cover globals. An outstanding borrowed
argument fails with E0346. A bare `<IoWait buf={b} />` marks a completion
supplied by the host. It emits no wait instruction. Run `check --assumptions`
to see each completion and host executor, and a separate section for GPU
launch preconditions. See [the I/O example](corpus/c_ok.mlw).

## Views

```
if m <= b.len {
  lease (left, right) = split(b, m);
  two(left, right);
  fill(2, b[m..]);
}
```

A view `b[lo..hi]` contains elements starting at `lo` and ending just before
`hi`. The defaults are zero and `b.len`. The compiler must prove
`lo <= hi <= b.len` (E0341). A split evaluates the midpoint once. It produces
`b[..m]` and `b[m..]`. Read-only arguments may overlap. When either formal
is mutable, the compiler must prove that one view ends before or at the
start of the other (E0348). A later call may reuse the same elements.

Views work with scalar slices and layout pools. They are local, nonescaping
borrows. A call using a view specializes the local safe procedure body at
the call site, keeps the parent capability, and addresses element `i` as
`(lo + i) * stride` bytes from the parent. This requires no heap storage,
dynamic bounds check or library call. Nested views, merging handles across
control flow, opaque callees and procedures with requires clauses are
unsupported. See [the slice and pool tests](corpus/split_views.mlw).

## Parallel calls

```
if width > 0 {
  if chunk_count(fb, width) <= scratch.len {
    par for band in chunks(fb, width) with s in scratch {
      raster_band(band.index, items, band.slice, s);
    }
  }
}
```

Without scratch, omit the inner guard, `with s in scratch`, and the worker's
last argument. The loop body is one call to a local safe void procedure
whose first parameter is a `u64` chunk index. Its other arguments can be
scalars, read-only inputs, one mutable chunk and optionally one mutable
scratch element following that chunk. Workers and their callees cannot use
globals, I/O, unsafe code, or external routines. The compiler requires
positive width and enough scratch for the rounded-up chunk count. The
stronger bound `fb.len <= scratch.len` also works.

### Host contract

Use `bindgen --c` to generate the exported worker and its matching
`mw_par_for_<worker>` declaration. The executor receives the chunk width
in the first word and the original buffers in the remaining positions.
Only the host supplies this symbol. It must do all of the following.

1. Compute `count = n / width + (n % width != 0)` for output length `n`.
   Run zero tasks for an empty output.
2. Invoke the worker exactly once per index `i` from zero to `count - 1`.
   Replace the first word with `i`. Pass the output starting at
   `i * width` with length `min(width, n - i * width)`. Use element units
   and pass scratch starting at `i` with length one when present.
3. Preserve scalar arguments and shared read-only data. Give workers
   independent stacks and a consistent floating-point environment.
4. Join all workers before returning and retain no pointers.

[The C test](csrc/parallel.c) supplies a sequential executor and a pthread
executor for [the worker example](corpus/par_bands.mlw). Passing an extra
argument to the test executable runs the 3840 × 2160 benchmark. It checks
all output elements against a scalar C calculation and compares every
scratch element across runs.

[The Lean model](../lean/MallowCert/Spatial.lean) proves physical separation,
exact byte write-back, preservation of memory layout and commutation of
deterministic chunk-local steps, including steps that use scratch. It omits
empty views from the physical map. The object checker validates the caller,
the typed import and the worker. The executor contract is a trust boundary
reported as `[ParExecutor]`. The interleaving theorem assumes deterministic
local transitions and an executor that obeys the contract. It does not
model pthreads or establish functional determinism of arbitrary native code.
