#![no_std]

#[cfg(ripple)]
#[no_mangle]
pub extern "C" fn st_ripple(x: u32, y: u32, cin: u32) -> u32 {
    (x & 15) + (y & 15) + (cin & 1)
}

#[cfg(linked)]
#[no_mangle]
pub extern "C" fn st_main(x: u32, y: u32, flag: u32) -> u32 {
    (x.wrapping_add(y).wrapping_add(1 + u32::from(flag != 0))) & 15
}

#[cfg(curve)]
#[no_mangle]
pub extern "C" fn st_curve(x: u32, a: u32, b: u32, c: u32) -> u32 {
    x.wrapping_mul(a).wrapping_add(b).wrapping_mul(x).wrapping_add(c)
}

#[cfg(luma)]
#[no_mangle]
pub extern "C" fn st_luma(r: u32, g: u32, b: u32) -> u32 {
    (77 * (r & 255) + 150 * (g & 255) + 29 * (b & 255) + 128) >> 8
}

#[cfg(morton)]
fn spread(x: u32) -> u32 {
    let a = x & 0xffff;
    let b = (a | (a << 8)) & 0x00ff00ff;
    let c = (b | (b << 4)) & 0x0f0f0f0f;
    let d = (c | (c << 2)) & 0x33333333;
    (d | (d << 1)) & 0x55555555
}

#[cfg(morton)]
#[no_mangle]
pub extern "C" fn st_morton(x: u32, y: u32) -> u32 {
    spread(x) | (spread(y) << 1)
}

#[cfg(saturate)]
#[no_mangle]
pub extern "C" fn st_saturate(x: u32, y: u32) -> u32 {
    x.saturating_add(y)
}

#[cfg(address)]
#[no_mangle]
pub extern "C" fn st_address(x: u32, y: u32, width: u32) -> u32 {
    x.wrapping_add(y.wrapping_mul(width)).wrapping_mul(4).wrapping_add(2048)
}

#[cfg(distance)]
#[no_mangle]
pub extern "C" fn st_distance(x: u32, y: u32, u: u32, v: u32) -> u32 {
    let dx = x.wrapping_sub(u);
    let dy = y.wrapping_sub(v);
    dx.wrapping_mul(dx).wrapping_add(dy.wrapping_mul(dy))
}
