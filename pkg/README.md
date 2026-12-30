# Mallow standard library

Each directory under `pkg/` is a self-contained Blood package with a C11
header. [bytes](bytes/) adds two byte slices modulo 256 on x86-64 Linux.
It requires AVX-512F, AVX-512BW and BMI2. Use disjoint buffers. If the source
is shorter than the destination, the destination stays unchanged.

## Blood

Once the repository is published, replace `OWNER` with the GitHub owner.
Select a package with `blood pkg add github:OWNER/mallow --path pkg/<name> --allow-ffi`.
For example, track the main branch and commit the resulting lockfile.

```sh
blood pkg add github:OWNER/mallow --branch main --path pkg/bytes --allow-ffi
```

Declare the service in the caller's `needs` list. Use `provide` at the
application boundary to supply the native implementation.

```blood
namespace app

fn add(mut dst: [u8], src: [u8]) needs { mallow_bytes.Bytes } {
    mallow_bytes.Bytes.add_bytes_avx512_masked(mut dst, src)
}

pub fn main() -> u8 {
    provide { mallow_bytes.Bytes } {
        let dst: Vec<u8> = [1, 255]
        let src: Vec<u8> = [2, 2]
        add(mut dst, src)
        if dst[0] == 3 && dst[1] == 1 { return 0 }
        return 1
    }
}
```

Blood assembles the included kernel with its native toolchain. No Mallow
installation is needed by this consumer. To reproduce the exact byte check
locally, use direct ELF output as in the C example below.

## C11

Include `mallow_bytes.h` and call the slice wrapper. The ABI symbols in
`abi.s` make a stale header fail to link when the signature changes.

```c
#include "mallow_bytes.h"

int main(void) {
    uint8_t dst[] = {1, 255};
    const uint8_t src[] = {2, 2};
    mw_add_bytes_avx512_masked((mw_mut_slice_u8_t){dst, 2}, (mw_slice_u8_t){src, 2});
    return dst[0] != 3 || dst[1] != 1;
}
```

Save as `caller.c` and run from the repository root.

```sh
mallow build --deny-unsafe --emit elf examples/hello_add_bytes.mlw -o /tmp/add.o
cc -std=c11 -Ipkg/bytes/include caller.c /tmp/add.o pkg/bytes/vendor/abi.s -o /tmp/caller
/tmp/caller
```

The package uses [hello_add_bytes.mlw](../examples/hello_add_bytes.mlw)
as its source. [The smoke test](../tests/smoke.sh) regenerates and compares
the assembly, ABI symbols, header and service bindings.
