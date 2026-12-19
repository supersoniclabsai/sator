use super::{validate, Function, Inst, Op, Ty};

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

fn opcode(op: Op) -> u8 {
    match op {
        Op::Eq => 0x46,
        Op::Ne => 0x47,
        Op::Lt => 0x49,
        Op::Gt => 0x4b,
        Op::Le => 0x4d,
        Op::Ge => 0x4f,
        Op::Add => 0x6a,
        Op::Sub => 0x6b,
        Op::Mul => 0x6c,
        Op::And => 0x71,
        Op::Or => 0x72,
        Op::Xor => 0x73,
    }
}

/// A single exported function with no imports, memory, start function or JS glue.
pub fn wasm(f: &Function) -> Result<Vec<u8>, String> {
    validate(f)?;
    if f.params.len() > 1000 || f.body.len() + f.params.len() > 50000 {
        return Err("function exceeds portable Wasm parameter or local limit".into());
    }
    let mut module = b"\0asm\x01\0\0\0".to_vec();
    let mut ty = vec![1, 0x60];
    unsigned(&mut ty, f.params.len());
    ty.resize(ty.len() + f.params.len(), 0x7f);
    ty.extend([1, 0x7f]);
    section(&mut module, 1, &ty);
    section(&mut module, 3, &[1, 0]);
    let mut export = vec![1];
    unsigned(&mut export, f.name.len());
    export.extend(f.name.as_bytes());
    export.extend([0, 0]);
    section(&mut module, 7, &export);

    let mut body = vec![1];
    unsigned(&mut body, f.body.len());
    body.push(0x7f);
    for (i, (_, t)) in f.params.iter().enumerate() {
        if *t == Ty::Bool {
            get(&mut body, i);
            // Unsigned value > 1 traps before crossing the typed boundary.
            body.extend([0x41, 1, 0x4b, 0x04, 0x40, 0, 0x0b]);
        }
    }
    for (k, inst) in f.body.iter().enumerate() {
        match *inst {
            Inst::Word(v) => {
                body.push(0x41);
                signed(&mut body, v as i32);
            }
            Inst::Bit(b) => body.extend([0x41, b as u8]),
            Inst::Binary(op, a, b) => {
                get(&mut body, a);
                get(&mut body, b);
                body.push(opcode(op));
            }
            Inst::Select(c, y, n) => {
                get(&mut body, y);
                get(&mut body, n);
                get(&mut body, c);
                body.push(0x1b);
            }
            Inst::Call(..) => return Err("unresolved call in Wasm".into()),
        }
        body.push(0x21);
        unsigned(&mut body, f.params.len() + k);
    }
    get(&mut body, f.result);
    body.push(0x0b);
    let mut code = vec![1];
    unsigned(&mut code, body.len());
    code.extend(body);
    section(&mut module, 10, &code);
    Ok(module)
}

#[test]
fn signed_leb_boundaries() {
    for value in [
        0i32,
        1,
        -1,
        63,
        64,
        -64,
        -65,
        127,
        128,
        255,
        1 << 30,
        i32::MIN,
        i32::MAX,
    ] {
        let mut buf = Vec::new();
        signed(&mut buf, value);
        assert!(buf.len() <= 5);
        let mut decoded = 0i64;
        for (i, &b) in buf.iter().enumerate() {
            decoded |= i64::from(b & 127) << (7 * i);
            if b & 128 == 0 {
                assert_eq!(i + 1, buf.len());
                if b & 64 != 0 {
                    decoded -= 1i64 << (7 * i + 7);
                }
            }
        }
        assert_eq!(decoded, i64::from(value));
    }
}
