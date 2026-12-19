//! Linear scan with private spill slots. See proof/Register.lean and
//! the independent decoder and machine in proof/Register{Bytes,Machine}.lean.
use super::{Code, Function, Inst, Op};

// Shared volatile registers on SysV and Microsoft x64. R11D is scratch.
const POOL: [u8; 6] = [0, 1, 2, 8, 9, 10];
const TEMP: u8 = 11;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    Reg(u8),
    Imm(u32),
}
use Place::*;

fn condition(op: Op) -> Option<u8> {
    Some(match op {
        Op::Lt => 2,
        Op::Ge => 3,
        Op::Eq => 4,
        Op::Ne => 5,
        Op::Le => 6,
        Op::Gt => 7,
        _ => return None,
    })
}

impl Code {
    fn rex(&mut self, r: u8, m: u8) {
        let prefix = 0x40 | ((r >> 3) << 2) | (m >> 3);
        if prefix != 0x40 {
            self.bytes.push(prefix);
        }
    }

    fn rr(&mut self, opcode: &[u8], dst: u8, src: u8) {
        self.rex(dst, src);
        self.add(opcode);
        self.bytes.push(0xc0 | ((dst & 7) << 3) | (src & 7));
    }

    // Validation limits the entire frame to positive signed offsets. The
    // SIB byte fixes the base at RSP, with no index or address adjustment.
    fn frame_mov(&mut self, opcode: u8, reg: u8, slot: usize) {
        let offset = 4 * slot as u32;
        let mode = match offset {
            0 => 0,
            1..=127 => 0x40,
            _ => 0x80,
        };
        self.rex(reg, 0);
        self.add(&[opcode, mode | ((reg & 7) << 3) | 4, 0x24]);
        match mode {
            0x40 => self.bytes.push(offset as u8),
            0x80 => self.word(offset),
            _ => {}
        }
    }

    fn mv(&mut self, dst: u8, value: Place) {
        match value {
            Reg(src) if src == dst => {}
            Reg(src) => self.rr(&[0x8b], dst, src),
            Imm(k) => {
                // MOV preserves flags even when materializing zero.
                self.rex(0, dst);
                self.bytes.push(0xb8 + (dst & 7));
                self.word(k);
            }
        }
    }

    fn register(&mut self, v: Place) -> u8 {
        if let Reg(r) = v {
            r
        } else {
            self.mv(TEMP, v);
            TEMP
        }
    }

    fn alu_imm(&mut self, group: u8, reg: u8, v: u32) {
        let short = i8::try_from(v as i32).is_ok();
        self.rex(0, reg);
        self.add(&[
            if short { 0x83 } else { 0x81 },
            0xc0 | (group << 3) | (reg & 7),
        ]);
        if short {
            self.bytes.push(v as u8)
        } else {
            self.word(v)
        }
    }

    fn cmp(&mut self, a: Place, b: Place) {
        let lhs = self.register(a);
        match b {
            Reg(rhs) => self.rr(&[0x3b], lhs, rhs),
            Imm(k) => self.alu_imm(7, lhs, k),
        }
    }

    fn arithmetic(&mut self, dst: u8, op: Op, a: Place, b: Place) -> Option<()> {
        if let Some(cc) = condition(op) {
            self.cmp(a, b);
            self.rr(&[0x0f, 0x90 + cc], 0, dst);
            self.rr(&[0x0f, 0xb6], dst, dst);
            return Some(());
        }
        if let (Op::Mul, Reg(r), Imm(k)) = (op, a, b) {
            if i8::try_from(k as i32).is_ok() {
                self.rr(&[0x6b], dst, r);
                self.bytes.push(k as u8);
            } else {
                self.rr(&[0x69], dst, r);
                self.word(k);
            }
            return Some(());
        }
        self.mv(dst, a);
        if op == Op::Mul {
            let src = self.register(b);
            self.rr(&[0x0f, 0xaf], dst, src);
            return Some(());
        }
        let (opcode, group) = match op {
            Op::Add => (0x03, 0),
            Op::Or => (0x0b, 1),
            Op::And => (0x23, 4),
            Op::Sub => (0x2b, 5),
            Op::Xor => (0x33, 6),
            _ => return None,
        };
        match b {
            Reg(r) => self.rr(&[opcode], dst, r),
            Imm(v) => self.alu_imm(group, dst, v),
        }
        Some(())
    }
}

// Operations are evaluated once, in order. A guard used exactly once by
// a switch may instead be evaluated at the switch, extending its inputs'
// lives. No flag value escapes the group that computes it.
struct Uses {
    last: Vec<usize>,
    deferred: Vec<bool>,
}

impl Uses {
    fn analyze(f: &Function) -> Self {
        let n = f.params.len();
        let count = n + f.body.len();
        let mut refs = vec![0usize; count];
        let mut last = vec![0usize; count];
        let mut record = |v: usize, pc: usize| {
            refs[v] += 1;
            last[v] = pc;
        };
        for (k, inst) in f.body.iter().enumerate() {
            let pc = n + k;
            match *inst {
                Inst::Binary(_, a, b) => {
                    record(a, pc);
                    record(b, pc);
                }
                Inst::Select(c, y, n) => {
                    record(c, pc);
                    record(y, pc);
                    record(n, pc);
                }
                _ => {}
            }
        }
        record(f.result, count);
        let mut deferred = vec![false; count];
        for (k, inst) in f.body.iter().enumerate() {
            if let Inst::Select(c, _, _) = *inst {
                if c >= n && refs[c] == 1 {
                    if let Inst::Binary(op, a, b) = f.body[c - n] {
                        if condition(op).is_some() {
                            deferred[c] = true;
                            last[a] = last[a].max(n + k);
                            last[b] = last[b].max(n + k);
                        }
                    }
                }
            }
        }
        Self { last, deferred }
    }
}

/// Proof hints choose equivalent expression orderings. They cannot supply
/// operands, instructions or values to the Lean machine.
pub(crate) struct Hint {
    pub flip: bool,
    pub raw: bool,
}

pub(crate) struct Payload {
    pub bytes: Vec<u8>,
    pub hints: Option<Vec<Hint>>,
}

pub(crate) fn certificate_body(f: &Function, registers: bool) -> Result<Payload, String> {
    if registers {
        super::validate(f)?;
        let mut hints = Vec::new();
        if let Some(bytes) = generate(f, |hint| hints.push(hint)) {
            return Ok(Payload {
                bytes,
                hints: Some(hints),
            });
        }
    }
    Ok(Payload {
        bytes: super::stack_body(f)?,
        hints: None,
    })
}

pub(super) fn compile(f: &Function) -> Option<Vec<u8>> {
    generate(f, |_| {})
}

struct Allocation<'a> {
    last: &'a [usize],
    params: usize,
    owners: [Option<usize>; 16],
    loc: Vec<Option<Place>>,
    saved: Vec<bool>,
}

impl<'a> Allocation<'a> {
    fn new(params: usize, last: &'a [usize]) -> Self {
        Self {
            last,
            params,
            owners: [None; 16],
            loc: vec![None; last.len()],
            // Allocate the bitmap only on the first computed spill.
            saved: Vec::new(),
        }
    }

    fn assign(&mut self, r: u8, v: usize) {
        if let Some(old) = self.owners[r as usize].replace(v) {
            self.loc[old] = None;
        }
        self.loc[v] = Some(Reg(r));
    }

    fn stored(&self, v: usize) -> bool {
        v < self.params || self.saved.get(v) == Some(&true)
    }

    fn dying(&self, v: usize, pc: usize) -> Option<u8> {
        match self.loc[v] {
            Some(Reg(r)) if self.last[v] == pc => Some(r),
            _ => None,
        }
    }

    // At most four distinct inputs are pinned at once, including both
    // operands of a delayed comparison. R11D is reserved throughout.
    fn obtain(&mut self, code: &mut Code, pc: usize, pins: &[usize]) -> Option<u8> {
        let mut victim = None;
        let mut farthest = 0;
        for r in POOL {
            let Some(v) = self.owners[r as usize] else {
                return Some(r);
            };
            if self.last[v] < pc {
                return Some(r);
            }
            if self.last[v] > farthest && !pins.contains(&v) {
                victim = Some((r, v));
                farthest = self.last[v];
            }
        }
        let (r, v) = victim?;
        // A wire is immutable. Once written, its slot stays current even
        // after any number of reloads and evictions.
        if !self.stored(v) {
            code.frame_mov(0x89, r, v);
            if self.saved.is_empty() {
                self.saved.resize(self.last.len(), false);
            }
            self.saved[v] = true;
        }
        Some(r)
    }

    fn inputs(&mut self, code: &mut Code, pc: usize, pins: &[usize]) -> Option<()> {
        for &v in pins {
            if self.loc[v].is_none() {
                if !self.stored(v) {
                    return None;
                }
                let r = self.obtain(code, pc, pins)?;
                code.frame_mov(0x8b, r, v);
                self.assign(r, v);
            }
        }
        Some(())
    }
}

fn generate(f: &Function, mut record: impl FnMut(Hint)) -> Option<Vec<u8>> {
    let n = f.params.len();
    let uses = Uses::analyze(f);
    let mut alloc = Allocation::new(n, &uses.last);
    let mut code = Code::default();
    // Issuing independent loads up front hides latency for a small arity.
    // For a wide method, fetch arguments only as the schedule needs them.
    let inputs = (0..n).filter(|&i| uses.last[i] != 0);
    if inputs.clone().nth(POOL.len()).is_none() {
        for (r, i) in POOL.into_iter().zip(inputs) {
            code.frame_mov(0x8b, r, i);
            alloc.assign(r, i);
        }
    }
    for (k, inst) in f.body.iter().enumerate() {
        let pc = n + k;
        if uses.deferred[pc] {
            continue;
        }
        let dst = match *inst {
            Inst::Word(v) => {
                alloc.loc[pc] = Some(Imm(v));
                continue;
            }
            Inst::Bit(b) => {
                alloc.loc[pc] = Some(Imm(b as u32));
                continue;
            }
            Inst::Call(..) => return None,
            Inst::Binary(op, mut a, mut b) => {
                let pins = [a, b];
                alloc.inputs(&mut code, pc, &pins)?;
                let flip = alloc.dying(a, pc).is_none()
                    && alloc.dying(b, pc).is_some()
                    && matches!(
                        op,
                        Op::Add | Op::Mul | Op::And | Op::Or | Op::Xor | Op::Eq | Op::Ne
                    );
                if flip {
                    std::mem::swap(&mut a, &mut b);
                }
                let r = alloc
                    .dying(a, pc)
                    .or_else(|| alloc.obtain(&mut code, pc, &pins))?;
                code.arithmetic(r, op, alloc.loc[a]?, alloc.loc[b]?)?;
                record(Hint { flip, raw: false });
                r
            }
            Inst::Select(c, y, no) => {
                let (pins, cc) = if uses.deferred[c] {
                    let Inst::Binary(op, a, b) = f.body[c - n] else {
                        return None;
                    };
                    let pins = [a, b, y, no];
                    alloc.inputs(&mut code, pc, &pins)?;
                    code.cmp(alloc.loc[a]?, alloc.loc[b]?);
                    (pins, condition(op)?)
                } else {
                    let pins = [c, c, y, no];
                    alloc.inputs(&mut code, pc, &pins[1..])?;
                    code.cmp(alloc.loc[c]?, Imm(1));
                    (pins, 4) // E
                };
                let (r, cond, source) = if let Some(r) = alloc.dying(y, pc) {
                    (r, cc ^ 1, alloc.loc[no]?)
                } else {
                    let r = alloc
                        .dying(no, pc)
                        .or_else(|| alloc.obtain(&mut code, pc, &pins))?;
                    code.mv(r, alloc.loc[no]?);
                    (r, cc, alloc.loc[y]?)
                };
                let other = code.register(source);
                code.rr(&[0x0f, 0x40 + cond], r, other);
                record(Hint {
                    flip: cond != cc,
                    raw: !uses.deferred[c],
                });
                r
            }
        };
        alloc.assign(dst, pc);
    }
    match alloc.loc[f.result] {
        Some(place) => code.mv(0, place),
        None if alloc.stored(f.result) => code.frame_mov(0x8b, 0, f.result),
        None => return None,
    }
    Some(code.bytes)
}
