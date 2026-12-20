//! Independent LLVM input for the same wrapping scalar functions.
//! The caller supplies the full word even for narrower parameters.
#![no_std]

#[no_mangle]
pub extern "C" fn st_ripple(x: u32, y: u32, cin: u32) -> u32 {
    let mut carry = cin & 1;
    let mut word = 0;
    for i in 0..4 {
        let a = (x >> i) & 1;
        let b = (y >> i) & 1;
        let p = a ^ b;
        word |= (p ^ carry) << i;
        carry = (a & b) | (p & carry);
    }
    word | (carry << 4)
}

#[no_mangle]
pub extern "C" fn st_main(x: u32, y: u32, flag: u32) -> u32 {
    fn inc(v: u32) -> u32 {
        (v + 1) & 15
    }
    let a = inc(x);
    let b = inc(x);
    let c = (a + inc(y)) & 15;
    if flag != 0 { c } else { (b + y) & 15 }
}

#[no_mangle]
pub extern "C" fn st_curve(sample: u32) -> u32 {
    let x = sample & 255;
    let lo = (x * x + 64) >> 7;
    let inv = 255 - x;
    let hi = 255 - ((inv * inv + 64) >> 7);
    if x < 128 { lo } else { hi }
}

#[no_mangle]
pub extern "C" fn st_luma(pixel: u32) -> u32 {
    let v = pixel & 255;
    let (r, g, b) = (v >> 5, (v >> 2) & 7, v & 3);
    let red = (r << 5) | (r << 2) | (r >> 1);
    let green = (g << 5) | (g << 2) | (g >> 1);
    (red * 77 + green * 150 + b * 85 * 29 + 128) >> 8
}

#[no_mangle]
pub extern "C" fn st_morton(x: u32, y: u32) -> u32 {
    fn spread(q: u32) -> u32 {
        let v = q & 0xffff;
        let a = (v | (v << 8)) & 0x00ff00ff;
        let b = (a | (a << 4)) & 0x0f0f0f0f;
        let c = (b | (b << 2)) & 0x33333333;
        (c | (c << 1)) & 0x55555555
    }
    spread(x) | (spread(y) << 1)
}

#[no_mangle]
pub extern "C" fn st_saturate(a: u32, b: u32) -> u32 {
    let sum = a + b;
    if sum < a { u32::MAX } else { sum }
}

#[no_mangle]
pub extern "C" fn st_address(row: u32, column: u32, base: u32) -> u32 {
    base + row * 320 + column * 4
}

#[no_mangle]
pub extern "C" fn st_distance(x: u32, y: u32, bound: u32) -> u32 {
    let a = (x & 4095) - 2026;
    let b = (y & 4095) - 337;
    let d = a * a + b * b;
    if d < bound { d } else { bound }
}
