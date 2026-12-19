//! Machine words share an i32 or i64 stack type. Signedness belongs to
//! the operator and the source of an extension. See SignedWasm.lean.
use super::{get, Body, Result, Ty};

pub(super) fn wide(ty: &Ty) -> bool {
    matches!(ty, Ty::I64 | Ty::U64)
}

pub(super) fn constant(ty: &Ty) -> u8 {
    if wide(ty) {
        0x42
    } else {
        0x41
    }
}

pub(super) fn literal64(buf: &mut Vec<u8>, bits: u64) {
    buf.push(0x42);
    let mut n = bits as i64;
    loop {
        let digit = (n as u8) & 127;
        if (-64..64).contains(&n) {
            buf.push(digit);
            break;
        }
        buf.push(digit | 128);
        n >>= 7;
    }
}

pub(super) fn opcode(op: &str, ty: &Ty) -> Result<u8> {
    let (small, large) = match op {
        "==" => (0x46, 0x51),
        "!=" => (0x47, 0x52),
        "<" if ty.signed() => (0x48, 0x53),
        "<" => (0x49, 0x54),
        ">" if ty.signed() => (0x4a, 0x55),
        ">" => (0x4b, 0x56),
        "<=" if ty.signed() => (0x4c, 0x57),
        "<=" => (0x4d, 0x58),
        ">=" if ty.signed() => (0x4e, 0x59),
        ">=" => (0x4f, 0x5a),
        "+" => (0x6a, 0x7c),
        "-" => (0x6b, 0x7d),
        "*" => (0x6c, 0x7e),
        "/" if ty.signed() => (0x6d, 0x7f),
        "/" => (0x6e, 0x80),
        "%" if ty.signed() => (0x6f, 0x81),
        "%" => (0x70, 0x82),
        "&" => (0x71, 0x83),
        "|" => (0x72, 0x84),
        "^" => (0x73, 0x85),
        "<<" => (0x74, 0x86),
        ">>" if ty.signed() => (0x75, 0x87),
        ">>" => (0x76, 0x88),
        _ => return Err(format!("unsupported integer Wasm operator {op}")),
    };
    Ok(if wide(ty) { large } else { small })
}

pub(super) fn cast(code: &mut Vec<u8>, from: &Ty, to: &Ty) -> Result<()> {
    match (from, to) {
        (Ty::I32, Ty::I64 | Ty::U64) => code.push(0xac), // i64.extend_i32_s
        (Ty::U32, Ty::I64 | Ty::U64) => code.push(0xad), // i64.extend_i32_u
        (Ty::I64 | Ty::U64, Ty::I32 | Ty::U32) => code.push(0xa7),
        (Ty::I32 | Ty::U32, Ty::I32 | Ty::U32) | (Ty::I64 | Ty::U64, Ty::I64 | Ty::U64) => (),
        _ => return Err("Wasm word casts require machine integers".into()),
    }
    Ok(())
}

impl Body<'_> {
    // Both operands are on the stack. Delay using either scratch local
    // until nested expressions and calls have produced their results.
    pub(super) fn quotient(&mut self, ty: &Ty) -> Result<()> {
        let i = self.save_pair(ty);
        let c = &mut self.code;
        get(c, i + 1);
        c.extend([constant(ty), 0x7f, opcode("==", ty)?]); // divisor == -1
        c.extend([4, super::tag(ty, true)?, constant(ty), 0]); // if, then zero
        get(c, i);
        c.extend([opcode("-", ty)?, 5]); // wrapping negation, else
        get(c, i);
        get(c, i + 1);
        c.extend([opcode("/", ty)?, 11]); // div_s still traps on zero
        Ok(())
    }

    pub(super) fn absolute(&mut self, ty: &Ty) -> Result<()> {
        let i = self.scratch_index(ty);
        self.save(i);
        let c = &mut self.code;
        c.extend([constant(ty), 0]);
        get(c, i);
        c.push(opcode("-", ty)?);
        get(c, i);
        get(c, i);
        c.extend([constant(ty), 0, opcode("<", ty)?, 0x1b]); // select(-x, x, x < 0)
        Ok(())
    }
}
