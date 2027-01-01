# Borrowing and concurrency

## I/O

An `io proc` must return every caller borrow live, including on early returns.
An explicit retained-global policy can cover globals. An outstanding borrowed
argument fails with E0346. A bare `io_reclaim(b);` marks a completion
supplied by the host. It emits no wait instruction. Run `check --assumptions`
to see each completion, and a separate section for GPU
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

## Concurrent access

The host schedules calls and gives each one a disjoint mutable slice. Keep
all buffers alive until those calls finish. The host must synchronize access
before it reuses a buffer.

On x86-64, ARM64 and Wasm32, a parameter such as `src: volatile slice<u8>`
allows the verifier to account for another writer changing bytes between
loads. Each read may see a different value. This memory-safety guarantee
does not provide synchronization or atomicity.
