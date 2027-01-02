# GPU benchmarks on Google Colab

Two scripts that rent a GPU on Colab, run one benchmark on it, download the results and stop the session.

| Script | What it measures | Results |
| --- | --- | --- |
| [`run_bloodshot_colab.sh`](run_bloodshot_colab.sh) | The Mallow kernels behind Bloodshot's film post-processing, on the GPU and on every CPU tier, after the guard-page and GPU parity tests | `results.json`, `results.md` |
| [`run_llm_colab.sh`](run_llm_colab.sh) | `llama.mallow` against llama.cpp CUDA for prefill and decode on the same models, machine and session | `results.json`, `results.md` |

A Colab GPU has no desktop, browser or other build running on it, so timings are steadier than on a workstation in use. Its CPU is a virtual machine, so treat the CPU columns as a rough guide.

## Pick a GPU

Mallow writes PTX 8.5 for `sm_80`. A GPU can load it if its compute capability is 8.0 or higher.

| GPU | Architecture | Runs Mallow's PTX? |
| --- | --- | --- |
| T4 | `sm_75` | **No.** The driver refuses it with error 218, `CUDA_ERROR_INVALID_PTX`. |
| A100 | `sm_80` | Yes, the exact target |
| L4 | `sm_89` | Yes. The default here. |
| H100 | `sm_90` | Yes |
| RTX 5070 Ti, our local card | `sm_120` | Yes |

Only the T4 and RTX 5070 Ti rows were tested. The others follow from NVIDIA's rule that PTX for one architecture runs on every later one. The driver compiles the same PTX for each GPU, so no card gets kernels tuned for it.

The packages fall back to the CPU without a message when a GPU cannot load the PTX. The scripts refuse a T4, and [`film_bench.c`](film_bench.c) stops with an error if any package is not on the GPU, so a CPU time cannot end up in the GPU column.

## Set up once

```sh
uv tool install google-colab-cli
colab sessions          # asks you to sign in the first time
```

GPUs need a Colab plan or compute units. `colab usage` shows your balance. L4, A100 and H100 are not always free. If none is, the script says so and stops.

## Run

From the repository root:

```sh
benchmarks/colab/run_bloodshot_colab.sh                                        # L4
GPU=A100 benchmarks/colab/run_bloodshot_colab.sh
GPU=H100 MALLOW_LLM=../llama.mallow benchmarks/colab/run_llm_colab.sh
```

Results go to `target/colab/`, or to a directory you name as the first argument.

| Setting | Default | Meaning |
| --- | --- | --- |
| `GPU` | `L4` | `L4`, `A100` or `H100` |
| `LIMIT_MIN` | `60` | Stops the session if the job takes longer, in minutes |
| `FRAMES` | `150` | Film frames to grade (Bloodshot script) |
| `ROUNDS`, `REPS`, `PROMPT`, `GEN` | `3`, `5`, `512`, `128` | Shape of the LLM benchmark |
| `LLAMA_COMMIT` | `d2b107c…` | The llama.cpp commit to compare with |
| `MALLOW_LLM`, `LLM_REF` | `../mallow-llm`, `HEAD` | Set `MALLOW_LLM` to your `llama.mallow` checkout if it differs from the script default. `LLM_REF` selects the commit. |
| `MALLOW` | `mallow` on your `PATH` | The compiler that certifies its kernels. If Lean rejects one, nothing is uploaded. |

**What leaves your machine.** The Bloodshot script uploads committed files from five packages and `benchmarks/`. The LLM script uploads the `llama.mallow` C host, its certified kernel objects and its PTX, but not its `.mlw` sources. Don't run it if that code should not go to Google.

**What it costs.** A session uses compute units until it stops. The scripts stop it on success, on failure and on Ctrl-C, then ask Colab whether any session is left. `kill -9` or a lost network connection can still leave one running, so check with `colab sessions` afterwards.

## Read the results

- **Bloodshot:** this times the package kernels at film size. It does not render the whole film, which needs the Bloodshot repository. For that, see the [end-to-end results](../bloodshot/README.md). GPU times include both copies over PCIe, except the byte count, whose data stays in VRAM. CPU tiers use one thread.
- **LLM:** both engines start from an empty context, warm up once and put every layer on the GPU. Rounds alternate which engine goes first. llama.cpp is built on the session with its own defaults for that GPU. The tables print whatever comes out, including where `llama.mallow` is slower.

## Rehearse without Colab

The remote halves run on any x86-64 Linux machine with an NVIDIA driver:

```sh
benchmarks/colab/bloodshot_remote.sh local 20 /tmp/film
```

## Status

- **31 December 2026:** the CLI signed in without a browser, opened a T4 session and stopped it. The session had driver 580.82.07 (CUDA 13.0), Ubuntu 24.04, GCC 13.3, `nvcc` 13.0 and 2 virtual CPUs with AVX-512. It rejected PTX 8.5 for `sm_80`, as the table says. An L4 request got `Service Unavailable`.
- **No benchmark has run on Colab yet.** Both scripts were rehearsed on an RTX 5070 Ti with a stand-in for the `colab` command, including a failed job, Ctrl-C and the time limit. That LLM rehearsal used a llama.cpp that was already built. Building it with CUDA on a Colab machine is untested. We will add tables here when there are real ones.

**For agents:** `colab exec` exits with 0 even when the remote code fails. [`lib.sh`](lib.sh) has the job print its own exit code and checks that. Always name your session with `-s`, redirect stdin from `/dev/null`, and never run `colab auth`, `repl` or `drivemount`, which wait for a person.
