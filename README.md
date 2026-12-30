# Mallow

*Mallow in your bones.*

Mallow is a typed language for writing small, fast kernels. Pick the instructions,
name the values you want to keep live, and let the compiler allocate registers
and prove memory accesses safe. On x86-64 Linux, one executable writes a
relocatable ELF64 object and checks its exact bytes with an embedded Lean 4 verifier.

## Try it

With the `mallow` binary on your path, run these commands from the repository root.

```sh
mallow check --deny-unsafe examples/find_byte.mlw
mallow build --deny-unsafe --emit elf examples/hello_add_bytes.mlw -o /tmp/add.o
mallow check examples/paeth_select.mlw
```

Building an object needs no Lean installation, assembler, or TLA+ tools.
Link it into your application with the host linker. The vector examples require
AVX-512F and BMI2 to execute, and byte addition also needs AVX-512BW.

| Example | What to look for |
| --- | --- |
| [Add bytes](examples/hello_add_bytes.mlw) | A 64-byte loop and a masked final load and store, with no scalar tail |
| [Clip floats](examples/vector_clipf.mlw) | SysV `f32` arguments broadcast to 16 lanes and a masked tail |
| [Find a byte](examples/find_byte.mlw) | A distinct needle type, an exhaustive enum match and an elided bounds check |
| [Paeth predictor](examples/paeth_select.mlw) | Branchless `select` with an LRAT equivalence proof against a branching reference |

## What gets checked

A slice length counts elements. A writable argument requires disjoint storage.
Callers must provide valid memory and honor declared contracts. The compiler
uses loop bounds and guards to justify each access.

```mlw
target x86_64(+avx2), arm64, wasm32;

export proc sum_window(xs: slice<u64>) -> u64 {
  slot tmp: [u64; 4];
  lease acc: u64 = 0;
  for i in 0..xs.len {
    acc += xs[i];
  }
  tmp[0] = acc;
  return tmp[0];
}
```

Check the starting offset before subtracting it from an unsigned length.

```mlw
target x86_64, arm64, wasm32;

export proc read_word(buf: slice<u8>, i: u64) -> u32 {
  if i > buf.len { return 0; }
  if buf.len - i < 4 { return 0; }
  return load_u32_le(buf, i);
}
```

For safe x86-64 modules the verifier checks the machine certificate (`MWC1`)
against the public policy (`MWP1`) derived from the source IR.
[Object.lean](lean/MallowCert/Object.lean) checks the emitted sections, symbols,
data, relocations and instruction bytes. The compiler writes only the accepted
buffer. This establishes machine safety under the model. Functional equivalence
requires separate laws. Linking, loading and hardware execution remain trusted.
Unsafe code, including imports, blocks direct ELF output. Use `--deny-unsafe`
to reject it outright.

ARM64 assembly, Wasm and PTX are separate targets outside that byte guarantee.
A GPU workgroup can synchronize through a barrier before copying four floats
per thread.

```mlw
target x86_64, ptx;

gpu proc copy_v4(src: buffer<f32>, dst: mut buffer<f32>) workgroup(128) {
  shared scratch: [f32; 128];
  lease tid: index<u32> = local_id.x;
  lease base: u32 = global_id.x << 2;
  scratch[tid] = 1.0;
  barrier();
  if base + 4 <= src.len {
    if base + 4 <= dst.len {
      lease v: f32x4 = ld_v4_f32(src, base);
      st_v4_f32(dst, base, v);
    }
  }
}
```

## FFmpeg on Zen 5

The port's reference benchmark used FFmpeg `checkasm` on a Ryzen 9 9950X3D.
Across eight optimized kernels, all 22 correctness checks passed on seeds
12345, 42 and 99999. These historical figures are medians of five runs at
seed 12345, in cycles. The shorter teaching examples above differ from the
unrolled benchmark kernels.

| Kernel | FFmpeg NASM | Verified kernel | Speedup |
| --- | ---: | ---: | ---: |
| PNG add_bytes_l2, 4096 bytes | 250.3 | 97.6 | 2.56× |
| Audio scalarproduct_int16, 4096 samples | 306.8 | 100.8 | 3.04× |
| Audio vector_clip_int32, 4096 samples | 642.2 | 214.9 | 2.99× |
| Audio vector_clipf, 4096 samples | 781.6 | 223.8 | 3.49× |

## Packages and compiler development

[The package guide](pkg/README.md) describes the standard library layout,
Blood Git dependencies, service injection and generated C11 headers.

For compiler development, install Blood 0.0.26, Lean 4.37.0 via elan and
a Linux C toolchain. The full suite also uses Clang, GNU binutils and Node.
Blood warns about loop vectorization with Clang 23.1.5. Use `BLOOD_CC` to
select a different supported Clang, such as 22.1.4.

```sh
./scripts/build.sh                  # writes target/mallow
./scripts/build.sh -o /tmp/mallow   # custom path
./tests/smoke.sh target/mallow
(cd compiler && export BLOOD_JOBS=2 && blood check && blood lint && BLOOD_NO_VERDICT_CACHE=1 blood test)
```

The smoke test builds all four examples with an empty `PATH`, compares the
package files against fresh output and runs a guard-page test on compatible
hardware. Blood discovers the compiler regression tests beside the modules
under `compiler/src/`. They load [the corpus](tests/corpus/) and
[the native harness](tests/csrc/masked_guard_test.c).

The build audits the Lean proofs, checks generated Blood and stages static
libraries and headers in the ignored `compiler/vendor/` directory.
After changing the machine schema, run `(cd lean && lake exe mw-gen-blood)`
and commit the regenerated [encoder](compiler/src/isa/x86_mach_gen.blood).

Use `check --certify-inproc` for embedded certification alone. For independent
text-parser parity and a binutils audit, use `check --certify` and optionally
set `MALLOW_CERT_BIN` to the built `mallow-cert` executable.
Use `protocol --export-tla DIR` to export a protocol for external analysis.
