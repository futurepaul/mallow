//! Drop-in Rust Benchmax example: RFC 4180 CSV quote-aware structural scanner.
//!
//! # Architecture & Trust Boundary
//! - **Keep your Rust app & pure-Rust fallback** ([`scan_csv_rust`]).
//! - **Hand ONE hot loop to Mallow** (`kernels/csv_scan_{avx512,avx2,arm64}.mlw`),
//!   compiled and Lean-4-certified by `build.rs` with `--deny-unsafe --require-tv-all`
//!   and re-checked on disk by `mallow verify`.
//! - **Confine `unsafe` to ONE `extern "C"` call** in [`scan_csv`]:
//!   - **Rust** guarantees that `input: &[u8]` and `out_bits: &mut [u64]` are live,
//!     properly aligned, non-aliasing slices, and [`scan_csv`] asserts
//!     `out_bits.len() >= words_for_len(input.len())` and checks runtime CPU features.
//!   - **Lean 4** proves about the linked `.o` machine code that every load stays inside
//!     `[src_ptr, src_ptr + src_len)`, every store stays inside
//!     `[out_ptr, out_ptr + out_len * 8)`, 100% of bounds checks are elided,
//!     there are `0` trust boundaries, and `1/1` procedures match IR via CFG-TV.
//!   - **Differential tests** confirm `0` bits different against [`scan_csv_rust`]
//!     (memory safety proves no out-of-bounds access; tests prove SIMD lane results).

use std::sync::OnceLock;

mod ffi {
    // Flattened SysV64 / AAPCS64 ABI emitted by Mallow: each slice is `(ptr, len_in_elements)`.
    unsafe extern "C" {
        pub(super) fn csv_scan_structural(
            src_ptr: *const u8,
            src_len: usize,
            out_ptr: *mut u64,
            out_len: usize,
        ) -> u64;
    }
}

/// Number of `u64` bitmask words required for an input slice of `len` bytes (`ceil(len / 64)`).
#[inline]
pub const fn words_for_len(len: usize) -> usize {
    len.div_ceil(64)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Backend {
    Mallow(&'static str),
    RustFallback,
}

fn detect_backend() -> Backend {
    static BACKEND: OnceLock<Backend> = OnceLock::new();
    *BACKEND.get_or_init(|| {
        if std::env::var_os("MALLOW_BENCHMAX").as_deref() == Some("0".as_ref()) {
            return Backend::RustFallback;
        }

        #[cfg(mallow_kernel = "avx512")]
        {
            if std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512bw")
                && std::arch::is_x86_feature_detected!("avx2")
                && std::arch::is_x86_feature_detected!("bmi2")
                && std::arch::is_x86_feature_detected!("pclmulqdq")
            {
                return Backend::Mallow("mallow-avx512");
            }
            Backend::RustFallback
        }

        #[cfg(mallow_kernel = "avx2")]
        {
            if std::arch::is_x86_feature_detected!("avx2")
                && std::arch::is_x86_feature_detected!("bmi2")
                && std::arch::is_x86_feature_detected!("pclmulqdq")
            {
                return Backend::Mallow("mallow-avx2");
            }
            Backend::RustFallback
        }

        #[cfg(mallow_kernel = "arm64")]
        {
            // Advanced SIMD (NEON) is mandatory on all AArch64 CPUs.
            Backend::Mallow("mallow-arm64-neon")
        }
    })
}

/// Returns the active backend name (`"mallow-avx512"`, `"mallow-avx2"`,
/// `"mallow-arm64-neon"`, or `"rust-fallback"`).
pub fn active_backend() -> &'static str {
    match detect_backend() {
        Backend::Mallow(name) => name,
        Backend::RustFallback => "rust-fallback",
    }
}

/// Pure-Rust safe reference for RFC 4180 CSV quote-aware structural scanning.
///
/// Sets bit `i % 64` of `out_bits[i / 64]` iff `input[i]` is an unquoted `','` or `'\n'`.
/// Doubled quotes `""` inside quoted fields toggle quote parity twice, preserving state.
/// Returns the total number of unquoted structural bytes found.
///
/// # Panics
/// Panics if `out_bits.len() < words_for_len(input.len())`.
pub fn scan_csv_rust(input: &[u8], out_bits: &mut [u64]) -> u64 {
    let needed = words_for_len(input.len());
    assert!(
        out_bits.len() >= needed,
        "output bitmask too small: got {}, need at least {}",
        out_bits.len(),
        needed
    );

    let mut in_quote = false;
    let mut total = 0u64;
    for (word, chunk) in out_bits[..needed].iter_mut().zip(input.chunks(64)) {
        let mut bits = 0u64;
        for (bit_idx, &b) in chunk.iter().enumerate() {
            if b == b'"' {
                in_quote = !in_quote;
            } else if !in_quote && (b == b',' || b == b'\n') {
                bits |= 1u64 << bit_idx;
                total += 1;
            }
        }
        *word = bits;
    }
    total
}

/// Scans `input` using the Lean-4-certified Mallow SIMD kernel when supported and enabled,
/// falling back automatically to [`scan_csv_rust`] if `MALLOW_BENCHMAX=0` or the host CPU
/// lacks the compiled SIMD feature set.
///
/// # Panics
/// Panics if `out_bits.len() < words_for_len(input.len())`.
pub fn scan_csv(input: &[u8], out_bits: &mut [u64]) -> u64 {
    let needed = words_for_len(input.len());
    assert!(
        out_bits.len() >= needed,
        "output bitmask too small: got {}, need at least {}",
        out_bits.len(),
        needed
    );

    match detect_backend() {
        Backend::RustFallback => scan_csv_rust(input, out_bits),
        Backend::Mallow(_) => {
            // SAFETY:
            // - `input` and `out_bits` are valid, aligned, non-aliasing Rust slices.
            // - `out_bits.len() >= words_for_len(input.len())` was checked above.
            // - `detect_backend()` verified all required CPU ISA extensions at runtime.
            // - Lean 4 proved the linked object never reads outside `[src_ptr, src_ptr + src_len)`
            //   and never writes outside `[out_ptr, out_ptr + out_len * 8)` (0 trust boundaries).
            unsafe {
                ffi::csv_scan_structural(
                    input.as_ptr(),
                    input.len(),
                    out_bits.as_mut_ptr(),
                    out_bits.len(),
                )
            }
        }
    }
}

/// Generates a deterministic, realistic RFC 4180 CSV corpus of exactly `len` bytes
/// with quoted fields, embedded commas, escaped `""` quotes, and multiline quoted values.
pub fn generate_csv_corpus(len: usize) -> Vec<u8> {
    const ROWS: &[&[u8]] = &[
        b"2026-12-10T14:22:01Z,ord_98412,\"Acme, Inc. (\"\"North\"\")\",42.50,USD,\"ship, priority\"\n",
        b"2026-12-10T14:22:02Z,ord_98413,PlainCorp,199.00,EUR,standard\n",
        b"2026-12-10T14:22:03Z,ord_98414,\"Multi\nline, quoted note\",7.25,GBP,\"ok\"\n",
        b"2026-12-10T14:22:04Z,ord_98415,Beta LLC,12040.99,USD,wire\n",
        b"2026-12-10T14:22:05Z,ord_98416,\"\"\"QuotedStart\"\", middle, end\",0.01,JPY,\"\"\n",
    ];
    let mut out = Vec::with_capacity(len);
    let mut idx = 0usize;
    while out.len() < len {
        let row = ROWS[idx % ROWS.len()];
        let take = row.len().min(len - out.len());
        out.extend_from_slice(&row[..take]);
        idx += 1;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::{Path, PathBuf};
    use std::process::Command;

    const SENTINEL: u64 = 0xDEAD_BEEF_CAFE_BABE;

    fn find_mallow_for_test() -> PathBuf {
        if let Some(p) = std::env::var_os("MALLOW") {
            let pb = PathBuf::from(p);
            if pb.is_file() {
                return pb;
            }
        }
        if let Some(paths) = std::env::var_os("PATH") {
            for dir in std::env::split_paths(&paths) {
                let candidate = dir.join("mallow");
                if candidate.is_file() {
                    return candidate;
                }
            }
        }
        if let Some(home) = std::env::var_os("HOME") {
            let home = PathBuf::from(home);
            for rel in [".local/bin/mallow", ".cache/mallow/mallow"] {
                let candidate = home.join(rel);
                if candidate.is_file() {
                    return candidate;
                }
            }
        }
        let repo_local = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/mallow");
        if repo_local.is_file() {
            return repo_local;
        }
        panic!("could not locate `mallow` binary for certification tests");
    }

    fn assert_parity(label: &str, input: &[u8]) {
        let words = words_for_len(input.len());
        let mut out_rust = vec![SENTINEL; words + 2];
        let mut out_mallow = vec![SENTINEL; words + 2];

        let count_rust = scan_csv_rust(input, &mut out_rust[..words]);
        let count_mallow = scan_csv(input, &mut out_mallow[..words]);

        assert_eq!(
            count_mallow, count_rust,
            "{label}: count mismatch (len={})",
            input.len()
        );
        assert_eq!(
            out_mallow, out_rust,
            "{label}: bitmask mismatch or sentinel overwrite (len={})",
            input.len()
        );
        assert_eq!(out_mallow[words], SENTINEL, "{label}: sentinel[0] clobbered");
        assert_eq!(
            out_mallow[words + 1],
            SENTINEL,
            "{label}: sentinel[1] clobbered"
        );
    }

    #[test]
    fn mallow_backend_is_active_by_default() {
        if std::env::var_os("MALLOW_BENCHMAX").as_deref() != Some("0".as_ref()) {
            assert_ne!(
                active_backend(),
                "rust-fallback",
                "expected a Lean-certified Mallow SIMD backend on this host"
            );
        }
    }

    #[test]
    fn parity_across_all_edge_lengths_and_alignments() {
        const LENGTHS: &[usize] = &[
            0, 1, 7, 15, 16, 31, 32, 62, 63, 64, 65, 66, 127, 128, 129, 255, 256, 257, 4096,
            1_000_000,
        ];

        for &n in LENGTHS {
            let buf = generate_csv_corpus(n);
            assert_parity("aligned-csv", &buf);
        }

        // Unaligned subslice offsets crossing 16-, 32-, and 64-byte boundaries.
        let big = generate_csv_corpus(4096 + 64);
        for offset in [1usize, 3, 7, 15, 17, 31, 33, 63] {
            for &n in &[0usize, 1, 7, 15, 16, 31, 32, 63, 64, 65, 127, 128, 129, 4096] {
                assert_parity("misaligned-csv", &big[offset..offset + n]);
            }
        }
    }

    #[test]
    fn parity_quoted_and_boundary_edge_cases() {
        let cases: &[(&str, &[u8])] = &[
            ("empty", b""),
            ("single-comma", b","),
            ("single-newline", b"\n"),
            ("single-quote", b"\""),
            ("empty-quotes-then-comma", b"\"\","),
            ("doubled-quotes-inside", b"\"a\"\"b,c\",d\n"),
            ("quad-quotes-then-comma", b"\"\"\"\",x\n"),
            ("unterminated-quote", b"a,\"b,c\nd,e"),
            ("crlf-inside-and-outside", b"a,\"b\r\nc\",d\r\n"),
        ];
        for &(name, data) in cases {
            assert_parity(name, data);
        }

        // Quotes placed right at 64-byte and 128-byte chunk boundaries.
        for quote_pos in [0usize, 1, 31, 32, 62, 63, 64, 65, 126, 127, 128, 129] {
            let mut buf = vec![b','; 195];
            buf[quote_pos] = b'"';
            buf[quote_pos + 3] = b'\n';
            assert_parity("quote-boundary-open", &buf);

            buf[quote_pos + 5] = b'"';
            assert_parity("quote-boundary-close", &buf);
        }

        // All-quotes, all-commas, all-newlines, and every byte 0x00..=0xFF.
        assert_parity("all-quotes-193", &[b'"'; 193]);
        assert_parity("all-commas-193", &[b','; 193]);
        assert_parity("all-newlines-193", &[b'\n'; 193]);
        let all_bytes: Vec<u8> = (0u8..=255).collect();
        assert_parity("all-256-bytes", &all_bytes);
    }

    #[test]
    fn parity_deterministic_fuzz() {
        let mut rng: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut next_u64 = || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };

        for trial in 0..500usize {
            let len = (next_u64() as usize) % 2049;
            let dist = trial % 3;
            let mut buf = Vec::with_capacity(len);
            for _ in 0..len {
                let r = (next_u64() & 0xFF) as u8;
                let byte = match dist {
                    0 => match r {
                        0..=15 => b'"',
                        16..=45 => b',',
                        46..=60 => b'\n',
                        61..=70 => b'\r',
                        _ => b'a' + (r % 26),
                    },
                    1 => match r % 4 {
                        0 => b'"',
                        1 => b',',
                        2 => b'\n',
                        _ => b'x',
                    },
                    _ => r,
                };
                buf.push(byte);
            }
            assert_parity("fuzz", &buf);
        }
    }

    #[test]
    #[should_panic(expected = "output bitmask too small")]
    fn panics_when_output_slice_too_small() {
        let input = [b','; 65];
        let mut out = [0u64; 1];
        let _ = scan_csv(&input, &mut out);
    }

    #[test]
    fn broken_overread_refused_with_e0341() {
        let mallow = find_mallow_for_test();
        let broken = Path::new(env!("CARGO_MANIFEST_DIR")).join("kernels/broken_overread.mlw");
        let tmp_dir = std::env::temp_dir().join(format!(
            "mallow_benchmax_e0341_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp_dir);
        std::fs::create_dir_all(&tmp_dir).expect("create temp dir");
        let out_obj = tmp_dir.join("broken_overread.o");

        let output = Command::new(&mallow)
            .args(["build", "--deny-unsafe", "--emit", "elf", "-o"])
            .arg(&out_obj)
            .arg(&broken)
            .output()
            .expect("run mallow on broken_overread.mlw");

        let combined = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let obj_exists = out_obj.exists();
        let _ = std::fs::remove_dir_all(&tmp_dir);

        assert!(
            !output.status.success(),
            "expected broken_overread.mlw to fail certification, got success:\n{combined}"
        );
        assert!(
            combined.contains("E0341"),
            "expected E0341 bounds diagnostic, got:\n{combined}"
        );
        assert!(
            !obj_exists,
            "fail-closed violated: broken_overread.o must not be emitted on E0341"
        );
    }

    #[test]
    fn all_shipping_kernels_certify_and_verify() {
        let mallow = find_mallow_for_test();
        let kernels_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("kernels");
        let tmp_dir = std::env::temp_dir().join(format!(
            "mallow_benchmax_cert_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp_dir);
        std::fs::create_dir_all(&tmp_dir).expect("create temp dir");

        let matrix = [
            ("csv_scan_avx512.mlw", "x86_64", "elf", "avx512.o"),
            ("csv_scan_avx2.mlw", "x86_64", "elf", "avx2.o"),
            ("csv_scan_arm64.mlw", "arm64", "macho", "arm64_macho.o"),
            ("csv_scan_arm64.mlw", "arm64", "elf", "arm64_elf.o"),
        ];

        for (file, target, emit, out_name) in matrix {
            let src = kernels_dir.join(file);
            let obj = tmp_dir.join(out_name);

            let build = Command::new(&mallow)
                .args([
                    "build",
                    "--target",
                    target,
                    "--deny-unsafe",
                    "--require-tv-all",
                    "--tv-report",
                    "--assumptions",
                    "--emit",
                    emit,
                    "-o",
                ])
                .arg(&obj)
                .arg(&src)
                .output()
                .expect("run mallow build");
            let build_log = format!(
                "{}{}",
                String::from_utf8_lossy(&build.stdout),
                String::from_utf8_lossy(&build.stderr)
            );
            assert!(
                build.status.success(),
                "mallow build failed for {file} ({target}/{emit}):\n{build_log}"
            );
            assert!(
                build_log.contains("0 trust boundaries"),
                "expected 0 trust boundaries for {file}:\n{build_log}"
            );
            assert!(
                build_log.contains("tv: compared 1/1 procs"),
                "expected 1/1 CFG-TV for {file}:\n{build_log}"
            );

            let verify = Command::new(&mallow)
                .args(["verify"])
                .arg(&obj)
                .args(["--against"])
                .arg(&src)
                .output()
                .expect("run mallow verify");
            let verify_log = format!(
                "{}{}",
                String::from_utf8_lossy(&verify.stdout),
                String::from_utf8_lossy(&verify.stderr)
            );
            assert!(
                verify.status.success() && verify_log.contains("LEAN VERIFIED"),
                "mallow verify failed for {file} ({target}/{emit}):\n{verify_log}"
            );
        }

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }
}
