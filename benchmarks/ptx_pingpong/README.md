# PTX 1-Barrier Alternating-Half Ping-Pong Benchmark (`2 Barriers -> 1 Barrier`)

> *"Every time we prove another construct safe, you get to do something a little more unreasonable.*
> *The GPU barrier demonstration. Two clicks become one. Mallow puts the spare barrier in his pocket."*

This benchmark measures the real NVIDIA Blackwell (RTX 5070 Ti, `sm_120`) hardware payoff unlocked by Mallow's Lean PTX alternating-half parity proof (`compiler/src/emit/ptx_cert_tests.blood` / `lean/MallowCert/Ptx/Check.lean`).

## Workload: 1D Upwind Advection-Relaxation PDE Tiled Solver

Each threadblock (`workgroup(64)` = 2 warps/CTA) solves `R = 256` temporal steps of the first-order explicit upwind advection-relaxation scheme (CFL = `0.5`) on a 64-cell periodic tile in shared memory:

$$u_i^{r+1} = 0.5 \, u_{(i - 1) \bmod 64}^{r} + 0.375 \, u_i^{r} + 0.125 \, f_i$$

- **Why a CTA barrier is genuinely required:** `workgroup(64)` spans **2 warps** (warp 0: threads `0..31`, warp 1: threads `32..63`). Every round, thread `32` reads thread `31` (warp 1 ← warp 0) and thread `0` reads thread `63` (warp 0 ← warp 1). Intra-warp shuffles cannot cross the warp boundary; shared memory + `bar.sync 0` is mandatory.
- **Exact binary weights (`0.5`, `0.375`, `0.125`):** Contractive (`0.5 + 0.375 + 0.125 = 1.0`), zero denormals for `f_i ∈ [1.0, 2.0)`, and explicit `fma.rn.f32` matches C11 `fmaf` with `-fno-fast-math` **bit-for-bit (`0 BYTES DIFFERENT`)**.
- **Grid configuration:** `262,144` threadblocks × `64` threads = `16,777,216` floats (`64.00 MiB`), `256` rounds/block (`4.29B` cell-updates/launch).

## The Three Kernels & Exact Lean Verdicts

All three kernels are compiled with `--deny-unsafe --emit ptx`:

| Kernel | Shared Buffer | Barriers / Round | Lean PTX Verifier Verdict | Emitted `.ptx` |
| :--- | :--- | :---: | :--- | :---: |
| [`tile_2barrier.mlw`](tile_2barrier.mlw) | `[f32; 64]` (single-half, 256 B) | `2` | **PASS** (`ok: emitted ptx (ptx)`) | Yes (`2` `bar.sync 0`) |
| [`tile_1barrier_unsafe.mlw`](tile_1barrier_unsafe.mlw) | `[f32; 64]` (same-half control) | `1` | **REJECTED (`error[E0701]`)** — write race | **No `.ptx` emitted** |
| [`tile_1barrier_pingpong.mlw`](tile_1barrier_pingpong.mlw) | `[f32; 128]` (alternating-half, 512 B) | `1` | **PASS** (`ok: emitted ptx (ptx)`) via parity proof | Yes (`1` `bar.sync 0`) |

Exact rejection diagnostic for `tile_1barrier_unsafe.mlw` (exit code `1`):

```text
error[E0701]: benchmarks/ptx_pingpong/tile_1barrier_unsafe.mlw: Rejected by Lean: PTX kernel 'upwind_tile_1barrier_unsafe', PC 53 (st.shared.f32 [%_a0], %r28;): distinct invocations may store to the same bytes of buffer 'tile' (write race)
```

## Exact Reproduction Commands

Zero CUDA SDK / `-lcuda` required (`bench_pingpong.c` dynamically loads `libcuda.so.1` via `dlopen`):

```bash
# Default 31-pair randomized interleaved run (uses `mallow` on PATH, or set MALLOW=/path/to/mallow)
MALLOW=mallow benchmarks/ptx_pingpong/run_bench.sh

# Two independent sessions with distinct randomization seeds
MALLOW=mallow SEED=0x50707120270101 PAIRS=31 benchmarks/ptx_pingpong/run_bench.sh
MALLOW=mallow SEED=0xCAFEBABE20270102 PAIRS=31 benchmarks/ptx_pingpong/run_bench.sh
```

Environment overrides supported by `run_bench.sh`: `MALLOW`, `CC`, `PAIRS` (min `21`, default `31`), `WARMUP` (default `6`), `BLOCKS` (default `262144`), `CPU_BLOCKS` (default `16384`; `0` checks all blocks), `SEED`.

## Hardware, JIT Compilation Stats & Occupancy Disclosure

- **GPU:** NVIDIA GeForce RTX 5070 Ti (`sm_120`, 70 SMs, 1536 max threads/SM, 102,400 B SMEM/SM, 49,152 B SMEM/CTA, 24 max CTAs/SM)
- **Driver:** NVIDIA `620.85.02` (`libcuda.so.1` built-in PTXAS JIT compiling PTX `sm_80` → native `sm_120` SASS; standalone `ptxas` CLI is not installed on this host, so exact hardware attributes are queried via `cuFuncGetAttribute` and `cuOccupancyMaxActiveBlocksPerMultiprocessor`; `run_bench.sh` also runs `ptxas -v -arch=sm_120` automatically when `ptxas` is on `PATH`).

| Kernel | Regs / Thread | Static Shared Mem / CTA | Local / Spill Bytes | Const Mem | PTX → SASS | Active CTAs / SM | Occupancy |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `tile_2barrier` | `11` | `256 B` | `0 B` | `0 B` | `sm_80 → sm_120` | `24` | `1536 / 1536` (`100.0%`) |
| `tile_1barrier_pingpong` | `14` | `512 B` | `0 B` | `0 B` | `sm_80 → sm_120` | `24` | `1536 / 1536` (`100.0%`) |

**Fairness note:** `tile_2barrier` is given every natural advantage—it hoists `up_idx = (t + 63) & 63` outside the loop, uses 3 fewer registers (`11` vs `14`), and uses half the shared memory (`256 B` vs `512 B`). Both kernels execute at identical **100.0% occupancy (24 active CTAs/SM)**.

## Bit-Exact Parity Receipt

Verified before timing in every session:

```text
GPU tile_2barrier vs GPU tile_1barrier_pingpong (67108864 bytes, 262144 blocks): 0 BYTES DIFFERENT
GPU tile_2barrier vs CPU scalar ref             (4194304 bytes, 16384 blocks): 0 BYTES DIFFERENT
GPU tile_1barrier_pingpong vs CPU scalar ref    (4194304 bytes, 16384 blocks): 0 BYTES DIFFERENT
FNV1a-64 full grid  : 2barrier=0x5ecb20917ee16acc  1barrier_pingpong=0x5ecb20917ee16acc
FNV1a-64 CPU-checked: cpu=0x724c83886f6067ad  2b=0x724c83886f6067ad  1p=0x724c83886f6067ad
Sample outputs [0..3]: 1.4557385, 1.4169314, 1.4361739, 1.3665121
```

## RTX 5070 Ti Timing Table & 95% Paired Bootstrap CIs

Each session runs `6` interleaved warmup pairs followed by `31` paired interleaved runs with per-pair randomized execution order (`1p-first` vs `2b-first`), timed with CUDA events (`cuEventElapsedTime`). Confidence intervals use `10,000` paired bootstrap resamples.

| Session | Seed | Order Split (`1p`/`2b` first) | `tile_2barrier` Median (IQR) | `tile_1barrier_pingpong` Median (IQR) | Paired Wins | Speedup (Ratio of Medians) & 95% CI | Speedup (Geomean of Pairs) & 95% CI |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Session 1** | `0x50707120270101` | `18 / 13` | `5.1034 ms` (`[5.0591, 5.2973]`) | `3.7516 ms` (`[3.5832, 3.8616]`) | **`31 / 31`** | **`1.3603×`** (`[1.3256×, 1.4324×]`) | **`1.3786×`** (`[1.3478×, 1.4107×]`) |
| **Session 2** | `0xCAFEBABE20270102` | `14 / 17` | `4.8564 ms` (`[4.8395, 5.1268]`) | `3.6194 ms` (`[3.6134, 3.8981]`) | **`31 / 31`** | **`1.3418×`** (`[1.2620×, 1.3997×]`) | **`1.3318×`** (`[1.3048×, 1.3601×]`) |

- **CTA barriers per launch:** `134,217,728` (`tile_2barrier`) → `67,108,864` (`tile_1barrier_pingpong`, **−50.0%**).
- **Combined paired wins across both independent sessions:** **`62 / 62`**.
- **95% bootstrap CI lower bound:** strictly `> 1.26×` in both independent sessions (ratio-of-medians CI lower bounds `1.3256×` and `1.2620×`; geometric-mean CI lower bounds `1.3478×` and `1.3048×`).

### Why the Speedup Scales with CTA Barrier Rate

On RTX 5070 Ti (`sm_120`, 1536 max threads/SM), keeping total problem size fixed at `16.78M` elements (`64 MiB`) and `R = 256` rounds while sweeping workgroup size reveals the underlying barrier-unit scaling (all at 100% occupancy):

- `workgroup(64)` (`24 CTAs/SM`, `134.2M → 67.1M` CTA barriers): **`~1.34×–1.38×`**
- `workgroup(128)` (`12 CTAs/SM`, `67.1M → 33.6M` CTA barriers): **`~1.27×`**
- `workgroup(256)` (`6 CTAs/SM`, `33.6M → 16.8M` CTA barriers): **`~1.01×`** (at 6 CTAs/SM, half as many barriers occur per SM while the `+3` extra index-calculation instructions in the ping-pong loop offset the remaining barrier savings).

When multi-warp CTAs run at high barrier frequency, eliminating the second barrier per round via Lean's alternating-half parity proof yields a clean, bit-exact **~1.34×–1.38×** end-to-end GPU speedup.
