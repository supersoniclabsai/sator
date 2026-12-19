//! Small position-independent images. Fields are written explicitly so host
//! alignment and integer endianness cannot change the on-disk layout.
//! See proof/ImageBytes.lean for the independent executable layout.

pub(super) fn u16at(b: &mut [u8], at: usize, x: u16) {
    b[at..at + 2].copy_from_slice(&x.to_le_bytes());
}
pub(super) fn u32at(b: &mut [u8], at: usize, x: usize) {
    b[at..at + 4].copy_from_slice(&(x as u32).to_le_bytes());
}
pub(super) fn u64at(b: &mut [u8], at: usize, x: u64) {
    b[at..at + 8].copy_from_slice(&x.to_le_bytes());
}

pub(super) fn elf(code: Vec<u8>) -> Vec<u8> {
    const ENTRY: usize = 64 + 2 * 56;
    let mut b = vec![0; ENTRY];
    b[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    u16at(&mut b, 16, 3); // ET_DYN
    u16at(&mut b, 18, 62);
    u32at(&mut b, 20, 1);
    u64at(&mut b, 24, ENTRY as u64);
    u64at(&mut b, 32, 64);
    u16at(&mut b, 52, 64);
    u16at(&mut b, 54, 56);
    u16at(&mut b, 56, 2);
    u32at(&mut b, 64, 1); // PT_LOAD
    u32at(&mut b, 68, 5); // R-X
    u64at(&mut b, 96, (ENTRY + code.len()) as u64);
    u64at(&mut b, 104, (ENTRY + code.len()) as u64);
    u64at(&mut b, 112, 4096);
    u32at(&mut b, 120, 0x6474e551); // PT_GNU_STACK
    u32at(&mut b, 124, 6); // RW-
    u64at(&mut b, 168, 16);
    b.extend(code);
    b
}

pub(super) const IAT: usize = 80;
const TEXT: usize = 4096;
const FILE_ALIGN: usize = 512;

fn imports(rva: usize) -> Vec<u8> {
    let mut b = vec![0; FILE_ALIGN];
    u32at(&mut b, 0, rva + 40);
    u32at(&mut b, 12, rva + 120);
    u32at(&mut b, 16, rva + IAT);
    b[120..133].copy_from_slice(b"kernel32.dll\0");
    let mut at = 136;
    for (i, s) in [
        "GetCommandLineW",
        "GetStdHandle",
        "WriteFile",
        "ExitProcess",
    ]
    .iter()
    .enumerate()
    {
        u64at(&mut b, 40 + 8 * i, (rva + at) as u64);
        u64at(&mut b, IAT + 8 * i, (rva + at) as u64);
        b[at + 2..at + 2 + s.len()].copy_from_slice(s.as_bytes());
        at = (at + 3 + s.len()).next_multiple_of(2);
    }
    // All addressing is RIP-relative. Two IMAGE_REL_BASED_ABSOLUTE padding
    // entries make a valid empty fixup block for rebasing.
    u32at(&mut b, 256, TEXT);
    u32at(&mut b, 260, 12);
    b
}

pub(super) fn pe(code: Vec<u8>) -> Vec<u8> {
    let raw = code.len().next_multiple_of(FILE_ALIGN);
    let data = TEXT + code.len().next_multiple_of(4096);
    let mut b = vec![0; FILE_ALIGN];
    b[0..2].copy_from_slice(b"MZ");
    u32at(&mut b, 60, 128);
    b[128..132].copy_from_slice(b"PE\0\0");
    u16at(&mut b, 132, 0x8664);
    u16at(&mut b, 134, 2);
    u16at(&mut b, 148, 240);
    u16at(&mut b, 150, 0x22);
    let opt = &mut b[152..392];
    u16at(opt, 0, 0x20b);
    opt[2] = 1;
    u32at(opt, 4, raw);
    u32at(opt, 8, FILE_ALIGN);
    u32at(opt, 16, TEXT);
    u32at(opt, 20, TEXT);
    u64at(opt, 24, 0x140000000);
    u32at(opt, 32, 4096);
    u32at(opt, 36, FILE_ALIGN);
    u16at(opt, 40, 6);
    u16at(opt, 48, 6);
    u32at(opt, 56, data + 4096);
    u32at(opt, 60, FILE_ALIGN);
    u16at(opt, 68, 3); // console
    u16at(opt, 70, 0x160); // high-entropy ASLR, dynamic base, NX
    u64at(opt, 72, 8 << 20);
    u64at(opt, 80, 4096);
    u64at(opt, 88, 1 << 20);
    u64at(opt, 96, 4096);
    u32at(opt, 108, 16);
    for (index, start, len) in [(1, data, 40), (5, data + 256, 12), (12, data + IAT, 40)] {
        u32at(opt, 112 + 8 * index, start);
        u32at(opt, 116 + 8 * index, len);
    }
    for (s, name, rva, size, padding, offset, flags) in [
        (
            392,
            &b".text\0\0\0"[..],
            TEXT,
            code.len(),
            raw,
            FILE_ALIGN,
            0x60000020,
        ),
        (
            432,
            &b".idata\0\0"[..],
            data,
            FILE_ALIGN,
            FILE_ALIGN,
            FILE_ALIGN + raw,
            0xc0000040,
        ),
    ] {
        b[s..s + 8].copy_from_slice(name);
        u32at(&mut b, s + 8, size);
        u32at(&mut b, s + 12, rva);
        u32at(&mut b, s + 16, padding);
        u32at(&mut b, s + 20, offset);
        u32at(&mut b, s + 36, flags);
    }
    b.extend(code);
    b.resize(FILE_ALIGN + raw, 0);
    b.extend(imports(data));
    b
}
