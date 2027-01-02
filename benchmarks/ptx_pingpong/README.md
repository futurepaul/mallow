# PTX ping-pong with one barrier per round

On an RTX 5070 Ti, the alternating-half solver completed 256 rounds in
**3.4996 ms** versus **4.8032 ms** for the two-barrier baseline. It won
**62 of 62 pairs** across two sessions. Both kernels pass
`--require-ptx-race-static` and match the scalar CPU reference across the
entire **64 MiB** output.

## Workload and synchronization

Each block solves a 64-cell periodic tile of the 1D upwind
advection-relaxation equation with CFL 0.5. Every thread starts with
$u_i^0 = f_i$ and computes

$$u_i^{r+1} = 0.5 \, u_{(i - 1) \bmod 64}^{r} + 0.375 \, u_i^{r} + 0.125 \, f_i$$

Threads 0 and 32 read across the boundary between the block's two warps.
The baseline uses one shared tile. It synchronizes after the stores so
each thread can read its neighbor, then again after the reads so the next
round can reuse the tile. Removing just that second barrier gives the
rejected control.

Ping-pong spells out two rounds per loop iteration. The first writes and
reads `even`, the second `odd`. A fast warp can write the next half while
a slow warp finishes reading the previous half. Each barrier publishes the
current writes and ensures all reads from the other half have finished.
The two allocations make that separation explicit to Lean. The previous
masked round-parity index into a single allocation needed per-goal witnesses.

## Static race checks

The [runner](run_bench.sh) builds all three kernels with
`--deny-unsafe --require-ptx-race-static --emit ptx`. It checks the barrier
counts and runs `mallow verify` against both emitted files.

| Kernel | Rounds per loop iteration | PTX `bar.sync` sites | Barriers per block | Verdict |
| --- | ---: | ---: | ---: | --- |
| [Two barriers](tile_2barrier.mlw) | 1 | 2 | 512 | Lean verified, 3,935 PTX bytes |
| [Unsafe same-half control](tile_1barrier_unsafe.mlw) | 1 | No PTX emitted | — | `E0701` write race, exit 1 |
| [Alternating halves](tile_1barrier_pingpong.mlw) | 2 | 2 | 256 | Lean verified, 5,247 PTX bytes |

Both safe kernels use a 32-bit global thread index. At 64 threads per
block, the non-wrapping limit is $2^{32}/64$ blocks. The harness checks
that limit before launch. To reproduce the proof without a GPU, run

```bash
for kernel in tile_2barrier tile_1barrier_pingpong; do
  mallow check --deny-unsafe --certify-inproc --require-ptx-race-static \
    "benchmarks/ptx_pingpong/$kernel.mlw"
done
```

```text
LEAN CERTIFIED (ptx): benchmarks/ptx_pingpong/tile_2barrier.mlw
ptx-race: non-wrapping grids (grid <= 67108864)
tv: compared 1/1 procs
ok: workspace (1 module(s), procs=1, bounds elided=4/4, max stack=0B)
LEAN CERTIFIED (ptx): benchmarks/ptx_pingpong/tile_1barrier_pingpong.mlw
ptx-race: non-wrapping grids (grid <= 67108864)
tv: compared 1/1 procs
ok: workspace (1 module(s), procs=1, bounds elided=6/6, max stack=0B)
```

The runner also requires this diagnostic and checks that the rejected build
left no PTX file.

```text
error[E0701]: benchmarks/ptx_pingpong/tile_1barrier_unsafe.mlw: Rejected by Lean: PTX kernel 'upwind_tile_1barrier_unsafe', PC 53 (st.shared.f32 [%_a0], %r28;): distinct invocations may store to the same bytes of buffer 'tile' (write race)
```

## Reproduce the hardware runs

The [C11 harness](bench_pingpong.c) loads `libcuda.so.1` via `dlopen`.
It needs an NVIDIA driver and a C compiler. The CUDA SDK is optional.

```bash
MALLOW=mallow SEED=0x50707120270101 benchmarks/ptx_pingpong/run_bench.sh
MALLOW=mallow SEED=0xCAFEBABE20270102 benchmarks/ptx_pingpong/run_bench.sh
```

The runner accepts `MALLOW`, `CC` (default `gcc`), `PAIRS` (default 31,
minimum 21), `WARMUP` (6), `BLOCKS` (262,144) and `SEED` (first seed above).
The CPU always checks every block. The default grid covers 16,777,216
floats and 4,294,967,296 cell updates per launch.

### Full-buffer parity

Both sessions used the same deterministic forcing field in $[1,2)$.
The scalar reference uses two C11 `fmaf` calls in the same order as the
PTX `fma.rn.f32` instructions. Before timing, the harness compares all
three output pairs byte by byte.

```text
GPU tile_2barrier vs GPU tile_1barrier_pingpong (67108864 bytes, 262144 blocks): 0 BYTES DIFFERENT
GPU tile_2barrier vs CPU scalar ref             (67108864 bytes, 262144 blocks): 0 BYTES DIFFERENT
GPU tile_1barrier_pingpong vs CPU scalar ref    (67108864 bytes, 262144 blocks): 0 BYTES DIFFERENT
FNV1a-64 full grid: cpu=0x5ecb20917ee16acc  2b=0x5ecb20917ee16acc  1p=0x5ecb20917ee16acc
```

### RTX 5070 Ti timings

The RTX 5070 Ti was idle before the runs. Driver 620.85.02 JIT-compiled
`sm_80` PTX to `sm_120` on 70 SMs. Each session used 6 warmup pairs,
then 31 pairs in randomized order, timed with CUDA events. The 95%
confidence intervals use 10,000 paired bootstrap resamples within each
session.

| Seed | First in pair (ping-pong / baseline) | Baseline median [IQR], ms | Ping-pong median [IQR], ms | Wins | Ratio of medians [95% CI] | Geometric mean of paired ratios [95% CI] |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `0x50707120270101` | 18 / 13 | 4.8032 [4.8023, 4.8035] | 3.4996 [3.4990, 3.4998] | 31/31 | **1.3725×** [1.3723, 1.3726] | 1.3724× [1.3721, 1.3727] |
| `0xCAFEBABE20270102` | 14 / 17 | 4.8026 [4.8023, 4.8031] | 3.4996 [3.4988, 3.5000] | 31/31 | **1.3723×** [1.3722, 1.3726] | 1.3721× [1.3718, 1.3724] |

### Shared memory and occupancy

| Kernel | Registers/thread | Static shared bytes/block | Local bytes/thread | Active blocks/SM | Theoretical occupancy |
| --- | ---: | ---: | ---: | ---: | ---: |
| Two barriers | 11 | 256 | 0 | 24 | 100.0% |
| Alternating halves | 16 | 8,192 | 0 | 11 | 45.8% |

The headline measures the complete kernels. Ping-pong halves the barrier
count from 134,217,728 to 67,108,864 per launch, unrolls two rounds and
rotates through 16 slots per half. Pair `p` uses slot `p & 15` in both
halves. Only one 64-cell tile is active per round. This layout trades
occupancy for lower measured latency on this GPU.

With one slot per half (512 B total, 100% occupancy), the strict prototype
took 3.6205 and 3.6199 ms, a 1.3221× speedup in both sessions. In a
separate 31-pair comparison against the original ping-pong kernel at
`c9305b0`, the tuned version won 31/31 with medians of 3.5437 versus
3.6096 ms (1.0186×, 95% CI [1.0183, 1.0244]). The two-barrier baseline
emits byte-identical PTX to that revision.
