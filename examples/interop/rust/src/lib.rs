//! Safe Rust wrapper around the Lean-4-certified Mallow kernel (`examples/interop/kernel/add_bytes.mlw`).
//!
//! # Trust Boundary
//! - **Rust** guarantees that every `&[u8]` / `&mut [u8]` slice has a valid,
//!   in-bounds `(ptr, len)` range and that `dst` does not alias `a` or `b`
//!   (enforced by the borrow checker).
//! - **Lean 4** guarantees that the emitted x86-64 machine code in `add_bytes.o`
//!   never reads or writes outside `[ptr, ptr + len)` and returns a `find_byte`
//!   index `<= data.len()`.

mod ffi {
    // Flattened SysV64 ABI emitted by Mallow: each `slice<u8>` is passed as `(ptr, len)`.
    unsafe extern "C" {
        pub(super) fn add_bytes(
            dst_ptr: *mut u8,
            dst_len: usize,
            a_ptr: *const u8,
            a_len: usize,
            b_ptr: *const u8,
            b_len: usize,
        );

        pub(super) fn find_byte(data_ptr: *const u8, data_len: usize, needle: u8) -> u64;
    }
}

/// Computes `dst[i] = a[i].wrapping_add(b[i])` using the Lean-4-certified Mallow kernel.
///
/// # Panics
/// Panics if `dst.len() != a.len()` or `a.len() != b.len()`.
pub fn add_bytes(dst: &mut [u8], a: &[u8], b: &[u8]) {
    assert!(
        dst.len() == a.len() && a.len() == b.len(),
        "slice length mismatch: dst={}, a={}, b={}",
        dst.len(),
        a.len(),
        b.len()
    );

    // SAFETY:
    // - `dst`, `a`, and `b` are valid Rust slices with identical lengths.
    // - Rust's borrow checker guarantees `dst` does not alias `a` or `b`.
    // - For empty slices, Rust passes a non-null dangling pointer with len=0,
    //   and the Lean-verified kernel performs zero memory accesses when len == 0.
    unsafe {
        ffi::add_bytes(
            dst.as_mut_ptr(),
            dst.len(),
            a.as_ptr(),
            a.len(),
            b.as_ptr(),
            b.len(),
        );
    }
}

/// Returns the index of the first occurrence of `needle` in `data`, or `None` if absent.
pub fn find_byte(data: &[u8], needle: u8) -> Option<usize> {
    // SAFETY:
    // - `data` is a valid Rust slice of `data.len()` readable bytes.
    // - The Lean-verified kernel never reads outside `[data_ptr, data_ptr + data_len)`
    //   and guarantees `ret <= data.len()`.
    let idx = unsafe { ffi::find_byte(data.as_ptr(), data.len(), needle) } as usize;
    if idx < data.len() {
        Some(idx)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::{add_bytes, find_byte};

    fn pattern_a(i: usize) -> u8 {
        ((i * 17 + 200) & 0xFF) as u8
    }

    fn pattern_b(i: usize) -> u8 {
        ((i * 37 + 13) & 0xFF) as u8
    }

    #[test]
    fn add_bytes_matches_scalar_across_lengths() {
        for n in [0usize, 1, 7, 15, 16, 31, 32, 63, 64, 65, 257] {
            let a: Vec<u8> = (0..n).map(pattern_a).collect();
            let b: Vec<u8> = (0..n).map(pattern_b).collect();
            let mut dst = vec![0xCCu8; n];

            add_bytes(&mut dst, &a, &b);

            let expected: Vec<u8> = a
                .iter()
                .zip(b.iter())
                .map(|(&x, &y)| x.wrapping_add(y))
                .collect();
            assert_eq!(dst, expected, "mismatch at length {n}");
        }
    }

    #[test]
    fn find_byte_handles_empty_hits_and_misses() {
        assert_eq!(find_byte(&[], 0x42), None);

        for n in [1usize, 7, 15, 16, 31, 32, 63, 64, 65, 257] {
            let mut buf = vec![0x11u8; n];
            assert_eq!(find_byte(&buf, 0x99), None);

            buf[n - 1] = 0x99;
            assert_eq!(find_byte(&buf, 0x99), Some(n - 1));

            buf[n / 2] = 0x99;
            assert_eq!(find_byte(&buf, 0x99), Some(n / 2));

            buf[0] = 0x99;
            assert_eq!(find_byte(&buf, 0x99), Some(0));
        }
    }

    #[test]
    #[should_panic(expected = "slice length mismatch")]
    fn add_bytes_rejects_mismatched_lengths() {
        let mut dst = [0u8; 4];
        let a = [1u8; 3];
        let b = [2u8; 4];
        add_bytes(&mut dst, &a, &b);
    }
}
