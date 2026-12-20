//! Wasm wire primitives shared with the OPERA build script.
pub(crate) fn unsigned(buf: &mut Vec<u8>, mut v: usize) {
    loop {
        let b = (v & 127) as u8;
        v >>= 7;
        if v == 0 {
            buf.push(b);
            break;
        }
        buf.push(b | 128);
    }
}

pub(crate) fn signed(buf: &mut Vec<u8>, mut v: i32) {
    loop {
        let b = (v as u8) & 127;
        if (-64..64).contains(&v) {
            buf.push(b);
            break;
        }
        buf.push(b | 128);
        v >>= 7;
    }
}
pub(crate) fn section(buf: &mut Vec<u8>, id: u8, data: &[u8]) {
    buf.push(id);
    unsigned(buf, data.len());
    buf.extend_from_slice(data);
}
pub(crate) fn get(buf: &mut Vec<u8>, id: usize) {
    buf.push(0x20);
    unsigned(buf, id);
}
