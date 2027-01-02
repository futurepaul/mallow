# Mallow

Mallow is structured assembly that Lean checks after compilation. The compiler is written in Blood, the checker in Lean 4. **Goal:** one hot loop, as fast as hand-written assembly, that can't touch memory it wasn't given.

## Route

- **Write or fix `.mlw`:** [skills/mallow/SKILL.md](skills/mallow/SKILL.md)
- **Rules that settle arguments:** [docs/principles.md](docs/principles.md). Read it before any compiler or proof change.
- **What is proved, tested and assumed:** [docs/verification.md](docs/verification.md). If another page claims more, that page is wrong.
- **Add an OS, instruction set or architecture:** [docs/porting.md](docs/porting.md)
- **What is done and what is next:** [docs/status.md](docs/status.md), [WISHLIST.md](WISHLIST.md).

## Map

| Path | Holds |
| --- | --- |
| `compiler/src/syntax/`, `ir/` | Parser, expansion, lowering, scalar and layout rules |
| `compiler/src/isa/`, `emit/` | Instruction tables, register allocation, one emitter for each target |
| `compiler/src/verify/` | Range proofs, policies, certificates, `mallow verify` |
| `compiler/src/main.blood` | The command line |
| `compiler/vendor/` | The built Lean library. Generated, never committed. |
| `lean/MallowCert/` | Machine models, checkers, soundness proofs and the 17 `*Audit.lean` files |
| `pkg/` | Shipped kernel packages, and `pkg/jit`, the sandboxed loader |
| `examples/`, `showcases/` | Small kernels and C, Rust and Blood interop; whole programs |
| `benchmarks/` | FFmpeg `checkasm`, Bloodshot and [Colab GPU runs](benchmarks/colab/README.md) |
| `skills/mallow/` | The Mallow language skill, its examples and `check.sh` |
| `skills/benchmax/` | Benchmarking and optimization guidance and `check.sh` |
| `tests/` | `smoke.sh`, C oracles and the `.mlw` corpus |
| `docs/` | Principles, porting, trust ledger, status |

## Build and test

```sh
./scripts/build.sh                      # Lean library and audits, then target/mallow
export BLOOD_JOBS=2 LEAN_NUM_THREADS=2  # memory limits. Set both before running blood or lake yourself.

(cd compiler && blood test -k 'name')   # inner loop
(cd compiler && blood check && blood lint && BLOOD_NO_VERDICT_CACHE=1 blood test)
(cd lean && lake build)                 # proofs and audits only
(cd lean && lake exe mw-gen-blood --check)   # generated Blood matches Lean. Use --write to update it.

tests/smoke.sh target/mallow            # README, examples, 42 package kernels, guard pages
skills/mallow/check.sh target/mallow    # every example and snippet in the skill
skills/benchmax/check.sh target/mallow  # benchmark commands, rejection cases and C oracle
```

Use Blood 0.0.26–0.0.30, Lean 4.37.0 through elan and a Linux C compiler. The full suite also uses Clang, Node, QEMU, `spirv-val`, Naga and an NVIDIA GPU, and an Apple Silicon Mac for Mach-O and Metal. A missing tool can skip a test, so read the output before you say it passed.

**Finish gate:** the build, `blood check`, `blood lint`, the full uncached tests, `tests/smoke.sh`, `skills/mallow/check.sh` and `skills/benchmax/check.sh` when you change syntax, a flag or a diagnostic.

## Invariants

- **It's safe or it's gone.** Fail closed. Never ship something that looks like a safety check and isn't one. A rejected build writes no file.
- **Check the lowest artifact.** Lean reads the final bytes. The back end, register allocator and certificate writer stay untrusted: a bug there must cause a rejection.
- **Lean is the source of truth.** Instruction, layout and calling-convention tables are defined in Lean. Never edit `*_gen.blood` by hand. Change the Lean, then run `mw-gen-blood --write`.
- **One right way.** No second checker, back end or syntax beside the first. Delete the old path in the same change.
- **What you write is what you get.** No hidden vectorizing, unrolling or reordering. Keep the instruction-shape tests.
- **No `sorry`, no new axioms.** The audits fail on either. Keep proof files small instead of growing one.
- **Be exact about trust.** Say proved, tested or assumed. Memory safety is not correctness. Anything new that is trusted must appear in `check --assumptions` or in `docs/verification.md`.
- **No C in the middle.** Hosts in Blood, kernels in `--deny-unsafe` Mallow, system calls in tiny `unsafe proc` files.
- **Test against something else.** Compare encoders with GNU `as` or Clang, shaders with their validators, and results with a scalar reference on real hardware.

## Rules

- **Never commit** `compiler/vendor/`, `.o`, `.a` or any other binary or build output. `pkg/*/vendor/*.S` and `*.ptx` are text and are committed: regenerate them with that package's `build_pack.sh --update`.
- Never commit tokens, keys or paths from your home directory.
- When behavior changes, update the ledger, the skill and `--help` in the same commit. Recount theorems with the commands in [Reproduce it](docs/verification.md#reproduce-it). Never copy a count from another page.
- Benchmarks: name the machine, the load, the method and the baseline. Report the runs you lose.
- Run at most two heavy builds at once.
