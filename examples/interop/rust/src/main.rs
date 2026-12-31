use mallow_interop_rust::{add_bytes, find_byte};

fn main() {
    let a = [200u8, 10, 250, 42, 0, 128, 7];
    let b = [100u8, 20, 10, 10, 99, 128, 1];
    let mut dst = [0u8; 7];

    add_bytes(&mut dst, &a, &b);
    assert_eq!(dst, [44, 30, 4, 52, 99, 0, 8]);

    let found = find_byte(&dst, 99);
    let missing = find_byte(&dst, 0xFF);
    assert_eq!(found, Some(4));
    assert_eq!(missing, None);

    println!(
        "PASS Rust interop: add_bytes={dst:?}, find_byte(99)={found:?}, find_byte(255)={missing:?}"
    );
}
