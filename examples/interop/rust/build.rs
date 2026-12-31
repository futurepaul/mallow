use std::env;
use std::path::{Path, PathBuf};
use std::process::Command;

fn find_mallow() -> PathBuf {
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
        let cached = PathBuf::from(home).join(".cache/mallow/mallow");
        if cached.is_file() {
            return cached;
        }
    }

    panic!("could not find `mallow` binary; set MALLOW=/path/to/mallow or add it to PATH");
}

fn main() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let kernel = manifest_dir.join("../kernel/add_bytes.mlw");
    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR"));

    println!("cargo:rerun-if-changed={}", kernel.display());
    println!("cargo:rerun-if-env-changed=MALLOW");

    let mallow = find_mallow();
    let obj_path = out_dir.join("add_bytes.o");
    let archive_path = out_dir.join("libadd_bytes.a");

    // 1. Compile and Lean-certify the Mallow kernel directly to an ELF64 object.
    let status = Command::new(&mallow)
        .args(["build", "--deny-unsafe", "--emit", "elf", "-o"])
        .arg(&obj_path)
        .arg(&kernel)
        .status()
        .unwrap_or_else(|e| panic!("failed to run {}: {e}", mallow.display()));
    assert!(
        status.success(),
        "mallow build failed with status {status}"
    );

    // 2. Pack the verified object into a static archive for rustc/ld.
    let ar = env::var("AR").unwrap_or_else(|_| "ar".to_string());
    let ar_status = Command::new(&ar)
        .args(["rcs"])
        .arg(&archive_path)
        .arg(&obj_path)
        .status()
        .unwrap_or_else(|e| panic!("failed to run {ar}: {e}"));
    assert!(
        ar_status.success(),
        "{ar} rcs failed with status {ar_status}"
    );

    assert!(
        Path::new(&archive_path).is_file(),
        "expected static archive at {}",
        archive_path.display()
    );

    println!("cargo:rustc-link-search=native={}", out_dir.display());
    println!("cargo:rustc-link-lib=static=add_bytes");
}
