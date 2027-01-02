#![no_std]

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    core::arch::wasm32::unreachable()
}

#[no_mangle]
pub extern "C" fn blend_ref(src: u8, dst: u8, sa: u8) -> u64 {
    let product = u64::from(dst) * (255 - u64::from(sa));
    (u64::from(src) + (product + 127) / 255).min(255)
}

#[no_mangle]
pub extern "C" fn html_classify_ref(c: u8) -> u8 {
    matches!(
        c,
        b' ' | b'\t' | b'\n' | b'\x0c' | b'\r' | b'"' | b'&' | b'\'' | b'/' | b'<' | b'=' | b'>'
    ) as u8
}
