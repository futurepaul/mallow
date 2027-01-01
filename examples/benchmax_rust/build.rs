use std::env;
use std::path::{Path, PathBuf};
use std::process::Command;

fn find_mallow(manifest_dir: &Path) -> PathBuf {
    if let Some(p) = env::var_os("MALLOW") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return pb;
        }
    }

    if let Some(paths) = env::var_os("PATH") {
        for dir in env::split_paths(&paths) {
            let candidate = dir.join("mallow");
            if candidate.is_file() {
                return candidate;
            }
        }
    }

    if let Some(home) = env::var_os("HOME") {
        let home = PathBuf::from(home);
        for rel in [".local/bin/mallow", ".cache/mallow/mallow"] {
            let candidate = home.join(rel);
            if candidate.is_file() {
                return candidate;
            }
        }
    }

    let repo_local = manifest_dir.join("../../target/mallow");
    if repo_local.is_file() {
        return repo_local;
    }

    panic!(
        "could not find `mallow` binary; install it (https://github.com/futurepaul/mallow), \
         add it to PATH, or set MALLOW=/path/to/mallow"
    );
}

fn has_feature(features: &str, name: &str) -> bool {
    features.split(',').any(|f| f.trim() == name)
}

fn select_kernel() -> (&'static str, &'static str, &'static str, &'static str) {
    let arch = env::var("CARGO_CFG_TARGET_ARCH").expect("CARGO_CFG_TARGET_ARCH");
    let os = env::var("CARGO_CFG_TARGET_OS").expect("CARGO_CFG_TARGET_OS");
    let features = env::var("CARGO_CFG_TARGET_FEATURE").unwrap_or_default();
    let forced = env::var("MALLOW_KERNEL").ok();

    match arch.as_str() {
        "aarch64" => {
            let emit = match os.as_str() {
                "macos" => "macho",
                "linux" => "elf",
                other => panic!("unsupported aarch64 OS for Mallow object emission: {other}"),
            };
            ("csv_scan_arm64.mlw", "arm64", emit, "arm64")
        }
        "x86_64" => {
            assert_eq!(
                os, "linux",
                "x86_64 Mallow ELF64 objects require Linux (got CARGO_CFG_TARGET_OS={os})"
            );
            let use_avx512 = match forced.as_deref() {
                Some("avx512") => true,
                Some("avx2") => false,
                Some(other) => panic!("unknown MALLOW_KERNEL={other:?} (expected `avx512` or `avx2`)"),
                None => {
                    has_feature(&features, "avx512f")
                        && has_feature(&features, "avx512bw")
                        && has_feature(&features, "avx2")
                        && has_feature(&features, "bmi2")
                        && has_feature(&features, "pclmulqdq")
                }
            };
            if use_avx512 {
                ("csv_scan_avx512.mlw", "x86_64", "elf", "avx512")
            } else {
                ("csv_scan_avx2.mlw", "x86_64", "elf", "avx2")
            }
        }
        other => panic!("unsupported target arch for examples/benchmax_rust: {other}"),
    }
}

fn main() {
    println!("cargo:rustc-check-cfg=cfg(mallow_kernel, values(\"avx512\", \"avx2\", \"arm64\"))");
    println!("cargo:rerun-if-env-changed=MALLOW");
    println!("cargo:rerun-if-env-changed=MALLOW_KERNEL");

    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let kernels_dir = manifest_dir.join("kernels");
    for name in [
        "csv_scan_avx512.mlw",
        "csv_scan_avx2.mlw",
        "csv_scan_arm64.mlw",
        "broken_overread.mlw",
    ] {
        println!("cargo:rerun-if-changed={}", kernels_dir.join(name).display());
    }

    let (kernel_file, target, emit, cfg_val) = select_kernel();
    let kernel_path = kernels_dir.join(kernel_file);
    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR"));
    let obj_path = out_dir.join("csv_scan.o");
    let archive_path = out_dir.join("libcsv_scan.a");

    let mallow = find_mallow(&manifest_dir);

    // 1. Compile and Lean-4-certify the Mallow kernel (`--deny-unsafe`, 100% CFG-TV).
    let build_status = Command::new(&mallow)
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
        .arg(&obj_path)
        .arg(&kernel_path)
        .status()
        .unwrap_or_else(|e| panic!("failed to run {}: {e}", mallow.display()));
    assert!(
        build_status.success(),
        "mallow build failed for {} (status {build_status})",
        kernel_path.display()
    );

    // 2. Independently re-verify the emitted object bytes on disk against the `.mlw` source.
    let verify_status = Command::new(&mallow)
        .args(["verify"])
        .arg(&obj_path)
        .args(["--against"])
        .arg(&kernel_path)
        .status()
        .unwrap_or_else(|e| panic!("failed to run {} verify: {e}", mallow.display()));
    assert!(
        verify_status.success(),
        "mallow verify failed for {} (status {verify_status})",
        obj_path.display()
    );

    // 3. Archive the verified object into a static library for rustc.
    let ar = env::var("AR").unwrap_or_else(|_| "ar".to_string());
    let ar_status = Command::new(&ar)
        .args(["rcs"])
        .arg(&archive_path)
        .arg(&obj_path)
        .status()
        .unwrap_or_else(|e| panic!("failed to run {ar}: {e}"));
    assert!(ar_status.success(), "{ar} rcs failed (status {ar_status})");
    assert!(
        archive_path.is_file(),
        "expected static archive at {}",
        archive_path.display()
    );

    println!("cargo:rustc-cfg=mallow_kernel=\"{cfg_val}\"");
    println!("cargo:rustc-link-search=native={}", out_dir.display());
    println!("cargo:rustc-link-lib=static=csv_scan");
}
