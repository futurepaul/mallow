# Mallow Standard Library (`pkg/`)

Each directory under `pkg/` is a self-contained **Blood** package and **C11** library backed by **0-`unsafe`, 100% bounds-elided, Lean-4-verified Mallow kernels** with **zero-`SIGILL` runtime hardware dispatch**:

```
GPU (NVIDIA PTX, Lean PTP1) -> AVX-512 -> AVX2 -> Baseline x86-64 -> ARM64 -> Pure Blood Scalar
```

Every native dispatcher (`vendor/dispatch.c`) is compiled with baseline `-march=x86-64` and verifies exact `CPUID` + `XGETBV(0)` OS state (`XCR0[2:1] == 0x06` for YMM/AVX2, `XCR0[7:5,2:1] == 0xE6` for ZMM/AVX-512) before calling any SIMD tier. Requested overrides (`MALLOW_CPU_TIER=base|avx2|avx512|scalar|auto`) are safely clamped to hardware capabilities so no binary ever triggers `SIGILL`.

## Packages

### 1. `pkg/bytes` (`mallow_bytes` v0.2.0)

Modulo-256 bytewise slice addition (`dst[i] = (dst[i] + src[i]) mod 256`; disjoint buffers; shorter `src` leaves `dst` unchanged).

| Tier | Source | Target | Verification |
| --- | --- | --- | --- |
| **AVX-512** | `add_avx512.mlw` | `x86_64(+avx512f, +avx512bw, +bmi2)` | 0 unsafe, 6/6 bounds elided, 0B stack, Lean ELF64 `MachCheck OK` |
| **AVX2** | `add_avx2.mlw` | `x86_64(+avx2)` | 0 unsafe, 21/21 bounds elided, 0B stack, Lean ELF64 `MachCheck OK` |
| **Baseline x86-64** | `add_base.mlw` | `x86_64` (zero AVX/BMI2) | 0 unsafe, 15/15 bounds elided, 0B stack, Lean ELF64 `MachCheck OK` |
| **ARM64** | `add_arm64.mlw` | `arm64` | 0 unsafe, 3/3 bounds elided, 0B stack, live `qemu-aarch64-static` PASS |
| **Pure Blood Scalar** | `src/scalar.blood` | Any OS / arch / Wasm | Pure Blood, zero FFI |

#### Blood Usage (`mallow_bytes.Bytes`)

```blood
namespace app

fn add(mut dst: [u8], src: [u8]) needs { mallow_bytes.Bytes } {
    mallow_bytes.Bytes.add_bytes(mut dst, src)
}

pub fn main() -> u8 {
    // Swap `Bytes.Auto` <-> `Bytes.Scalar` (or `Bytes.Base` / `Bytes.Avx2` / `Bytes.Avx512`) in one line:
    provide { mallow_bytes.Bytes.Auto } {
        let dst: Vec<u8> = [1, 255]
        let src: Vec<u8> = [2, 2]
        add(mut dst, src)
        if dst[0] == 3 && dst[1] == 1 { return 0 }
        return 1
    }
}
```

#### C11 Usage (`pkg/bytes/include/mallow_bytes.h`)

```c
#include "mallow_bytes.h"

int main(void) {
    uint8_t dst[] = {1, 255};
    const uint8_t src[] = {2, 2};
    mw_add_bytes(dst, 2, src, 2); // CPUID + XGETBV(0) dispatched; never SIGILLs
    return dst[0] != 3 || dst[1] != 1;
}
```

Compile and verify guard pages across all tiers (`base`, `avx2`, `avx512`, `scalar`):

```sh
cd pkg/bytes
cc -std=c11 -O2 -march=x86-64 -Wall -Wextra -Werror guard_test.c \
  vendor/dispatch.c vendor/add_avx512.S vendor/add_avx2.S vendor/add_base.S \
  vendor/add_arm64.S vendor/abi.S -o /tmp/bytes_guard
MALLOW_CPU_TIER=base   /tmp/bytes_guard
MALLOW_CPU_TIER=avx2   /tmp/bytes_guard
MALLOW_CPU_TIER=avx512 /tmp/bytes_guard
```

### 2. `pkg/search` (`mallow_search` v0.2.0)

Multi-tier CPU SIMD + NVIDIA PTX GPU byte and literal search (`mw_memchr_u8`, `mw_count_byte_u8`, `mw_find_literal_u8`, `mw_count_matching_lines_u8`, plus resident-VRAM `mw_gpu_haystack_*`). See [pkg/search/README.md](search/README.md) for full architecture, verification summary, and Ryzen 9 9950X3D + RTX 5070 Ti benchmarks.

## Workspace Testing

```sh
BLOOD_JOBS=2 blood check
BLOOD_JOBS=2 blood lint
BLOOD_JOBS=2 blood test
```
