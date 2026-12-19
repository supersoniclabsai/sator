//! One position-independent x64 leaf. See proof/Object.lean, Leaf.lean
//! Containers.lean and ObjectBytes.lean. Only the COFF unwind table needs
//! relocations.
use super::image::{u16at, u32at, u64at};
use super::{Code, Function, Ty};

fn symbols(f: &Function) -> [String; 2] {
    [
        format!("st_{}", f.name),
        crate::ffi::typed_symbol(&f.name, f.ret, f.params.iter().map(|p| p.1)),
    ]
}

fn leaf(f: &Function, registers: bool, windows: bool) -> Result<(Vec<u8>, usize), String> {
    let args: &[u8] = if windows {
        &[1, 2, 8, 9]
    } else {
        &[7, 6, 2, 1, 8, 9]
    };
    crate::emit::validate(f)?;
    let slots = (f.params.len() + f.body.len()).max(1);
    if slots > 1008 {
        return Err("native leaf needs a larger frame than one page".into());
    }
    let reservation = (4 * slots).next_multiple_of(16) + 8;
    let mut a = Code::default();
    a.frame(reservation);
    for (i, (_, ty)) in f.params.iter().enumerate() {
        if let Some(&reg) = args.get(i) {
            if reg >= 8 {
                a.add(&[0x41]); // REX.B
            }
            a.add(&[0x8b, 0xc0 | (reg & 7)]);
        } else {
            let skip = if windows { 40 } else { 8 };
            let offset = reservation + skip + 8 * (i - args.len());
            a.slot(&[0x8b], offset / 4);
        }
        if *ty == Ty::Bool {
            a.add(&[0x85, 0xc0, 0x0f, 0x95, 0xc0, 0x0f, 0xb6, 0xc0]);
        }
        a.slot(&[0x89], i);
    }
    if registers {
        a.body(f)?;
    } else {
        a.stack_body(f)?;
    }
    a.add(&[0x48, 0x81, 0xc4]);
    a.word(reservation as u32);
    a.add(&[0xc3]);
    Ok((a.resolve()?, reservation))
}

/// Build an ELF64 little-endian ET_REL module for x86-64 with symbol st_NAME.
pub fn elf_object(f: &Function, registers: bool) -> Result<Vec<u8>, String> {
    let (code, _) = leaf(f, registers, false)?;
    let mut b = vec![0; 64];
    b[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    u16at(&mut b, 16, 1);
    u16at(&mut b, 18, 62);
    u32at(&mut b, 20, 1);
    u16at(&mut b, 52, 64);
    u16at(&mut b, 58, 64);
    u16at(&mut b, 60, 6);
    u16at(&mut b, 62, 4);
    b.extend_from_slice(&code);
    b.resize(b.len().next_multiple_of(8), 0);
    let sym = b.len();
    b.resize(sym + 72, 0);
    let strings = b.len();
    b.push(0);
    for (i, name) in symbols(f).iter().enumerate() {
        let p = sym + (i + 1) * 24;
        let offset = b.len() - strings;
        u32at(&mut b, p, offset);
        b[p + 4] = 0x12;
        u16at(&mut b, p + 6, 1);
        u64at(&mut b, p + 16, code.len() as u64);
        b.extend_from_slice(name.as_bytes());
        b.push(0);
    }
    let names = b.len();
    let shstr = b"\0.text\0.symtab\0.strtab\0.shstrtab\0.note.GNU-stack\0";
    b.extend_from_slice(shstr);
    let sh = b.len().next_multiple_of(8);
    b.resize(sh + 6 * 64, 0);
    u64at(&mut b, 40, sh as u64);
    // sh_name, sh_type, sh_flags, sh_offset, sh_size, sh_addralign
    for (i, (name, ty, flags, off, size, align)) in [
        (1, 1, 6, 64, code.len(), 16),
        (7, 2, 0, sym, 72, 8),
        (15, 3, 0, strings, names - strings, 1),
        (23, 3, 0, names, shstr.len(), 1),
        (33, 1, 0, sh, 0, 1),
    ]
    .into_iter()
    .enumerate()
    {
        let p = sh + (i + 1) * 64;
        u32at(&mut b, p, name);
        u32at(&mut b, p + 4, ty);
        u64at(&mut b, p + 8, flags);
        u64at(&mut b, p + 24, off as u64);
        u64at(&mut b, p + 32, size as u64);
        u64at(&mut b, p + 48, align);
    }
    u32at(&mut b, sh + 128 + 40, 3); // .symtab links to .strtab
    u32at(&mut b, sh + 128 + 44, 1); // first nonlocal symbol
    u64at(&mut b, sh + 128 + 56, 24);
    Ok(b)
}

/// A Microsoft AMD64 relocatable object. Unwind metadata describes the
/// entire stack reservation made by the seven-byte sub rsp, imm32.
pub fn coff_object(f: &Function, registers: bool) -> Result<Vec<u8>, String> {
    let (code, size) = leaf(f, registers, true)?;
    const TEXT: usize = 20 + 3 * 40;
    let xdata = TEXT + code.len();
    let pdata = xdata + 8;
    let rel = pdata + 12;
    let table = rel + 3 * 10;
    let names = table + 3 * 18;
    let mut b = vec![0; names + 4];
    u16at(&mut b, 0, 0x8664);
    u16at(&mut b, 2, 3);
    u32at(&mut b, 8, table);
    u32at(&mut b, 12, 3);
    for (i, (label, offset, len, flags)) in [
        (".text", TEXT, code.len(), 0x60500020),
        (".xdata", xdata, 8, 0x40300040),
        (".pdata", pdata, 12, 0x40300040),
    ]
    .into_iter()
    .enumerate()
    {
        let p = 20 + 40 * i;
        b[p..p + label.len()].copy_from_slice(label.as_bytes());
        u32at(&mut b, p + 16, len);
        u32at(&mut b, p + 20, offset);
        u32at(&mut b, p + 36, flags);
    }
    u32at(&mut b, 100 + 24, rel);
    u16at(&mut b, 100 + 32, 3);
    b[TEXT..xdata].copy_from_slice(&code);
    let slots = size / 8;
    let unwind = if size <= 128 {
        [1, 7, 1, 0, 7, ((slots - 1) * 16 + 2) as u8, 0, 0]
    } else {
        [1, 7, 2, 0, 7, 1, slots as u8, (slots >> 8) as u8]
    };
    b[xdata..pdata].copy_from_slice(&unwind);
    u32at(&mut b, pdata + 4, code.len());
    for (i, symbol) in [0, 0, 1].into_iter().enumerate() {
        let p = rel + 10 * i;
        u32at(&mut b, p, 4 * i);
        u32at(&mut b, p + 4, symbol);
        u16at(&mut b, p + 8, 3); // IMAGE_REL_AMD64_ADDR32NB
    }
    for (i, public) in symbols(f).iter().enumerate() {
        let p = table + i * 36;
        if public.len() > 8 {
            let offset = b.len() - names;
            u32at(&mut b, p + 4, offset);
            b.extend_from_slice(public.as_bytes());
            b.push(0);
        } else {
            b[p..p + public.len()].copy_from_slice(public.as_bytes());
        }
        u16at(&mut b, p + 12, 1);
        u16at(&mut b, p + 14, 0x20); // function
        b[p + 16] = 2; // external
    }
    let strings = b.len() - names;
    u32at(&mut b, names, strings);
    let local = table + 18;
    b[local..local + 6].copy_from_slice(b".xdata");
    u16at(&mut b, local + 12, 2);
    b[local + 16] = 3; // static
    Ok(b)
}
