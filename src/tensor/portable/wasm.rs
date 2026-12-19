//! Direct Wasm32 emission. The independent encoder in proof/TensorWasm.lean
//! covers all sections, including loops, memory limits and export names.
use super::{Action, Binary, Block, Frame, Result, Step};
use crate::emit::wasm::{get, section, signed, unsigned};
use crate::tensor::{Element, CANONICAL_NAN64_BITS, CANONICAL_NAN_BITS};

const ROW: usize = 1;
const COL: usize = 2;
const INNER: usize = 3;
const TEMP: usize = 4;
const LEFT: usize = 5;
const ACC: usize = 6;
const LANES: usize = 4;

fn constant(code: &mut Vec<u8>, n: usize) {
    code.push(0x41);
    signed(code, n as i32);
}

fn export(buf: &mut Vec<u8>, name: &str, kind: u8, index: usize) {
    unsigned(buf, name.len());
    buf.extend_from_slice(name.as_bytes());
    buf.push(kind);
    unsigned(buf, index);
}

impl Frame<'_> {
    pub(super) fn wasm(&self) -> Result<Vec<u8>> {
        let label = format!("st_tensor_{}", self.name);
        if label.len() > 100_000 {
            return Err("tensor export exceeds the portable Wasm name limit".into());
        }
        let mut module = b"\0asm\x01\0\0\0".to_vec();
        section(&mut module, 1, &[1, 0x60, 1, 0x7f, 1, 0x7f]);
        section(&mut module, 3, &[1, 0]);
        let mut memory = vec![1, 1];
        unsigned(&mut memory, self.pages);
        unsigned(&mut memory, self.pages);
        section(&mut module, 5, &memory);

        let fields = 7 + 3 * self.inputs.len();
        let (mut globals, mut exports) = (vec![], vec![]);
        unsigned(&mut globals, fields);
        unsigned(&mut exports, fields + 3);
        export(&mut exports, "memory", 2, 0);
        export(&mut exports, "run", 0, 0);
        export(&mut exports, &label, 0, 0);
        let mut index = 0;
        let mut field = |name: &str, value| {
            globals.extend([0x7f, 0]);
            constant(&mut globals, value);
            globals.push(0x0b);
            export(&mut exports, name, 3, index);
            index += 1;
        };
        let shape = self.output.shape;
        let width = shape.element.bytes();
        field("input_count", self.inputs.len());
        field("input_bytes", self.input_bytes());
        field("output_offset", self.output.offset());
        field("output_bytes", shape.len() * width);
        field("element_bytes", width);
        field("output_rows", shape.rows);
        field("output_cols", shape.cols);
        for (i, b) in self.inputs.iter().enumerate() {
            field(&format!("input{i}_offset"), b.offset());
            field(&format!("input{i}_rows"), b.shape.rows);
            field(&format!("input{i}_cols"), b.shape.cols);
        }
        section(&mut module, 6, &globals);
        section(&mut module, 7, &exports);

        let wide = shape.element == Element::F64;
        let mut body = Body {
            code: vec![2, 3, 0x7f, 6, if wide { 0x7c } else { 0x7d }],
            wide,
        };
        get(&mut body.code, 0);
        constant(&mut body.code, self.input_bytes());
        // i32.ne, if (empty), unreachable, end. Fail before any store.
        body.code.extend([0x47, 0x04, 0x40, 0, 0x0b]);
        for step in &self.steps {
            body.stage(step, step.dst.base == self.output.base);
        }
        constant(&mut body.code, self.output.offset());
        body.code.push(0x0b);
        if body.code.len() > 7_654_321 {
            return Err("tensor body exceeds the portable Wasm function size limit".into());
        }
        let mut payload = vec![1];
        unsigned(&mut payload, body.code.len());
        payload.extend(body.code);
        section(&mut module, 10, &payload);
        Ok(module)
    }
}

struct Body {
    code: Vec<u8>,
    wide: bool,
}

impl Body {
    fn set(&mut self, local: usize) {
        self.code.extend([0x21, local as u8]);
    }

    fn counted(
        &mut self,
        id: usize,
        first: usize,
        last: usize,
        step: usize,
        inner: impl FnOnce(&mut Self),
    ) {
        if first >= last {
            return;
        }
        constant(&mut self.code, first);
        self.set(id);
        self.code.extend([0x03, 0x40]);
        inner(self);
        get(&mut self.code, id);
        constant(&mut self.code, step);
        self.code.extend([0x6a, 0x22, id as u8]);
        constant(&mut self.code, last);
        self.code.extend([0x49, 0x0d, 0, 0x0b]);
    }

    fn align(&self) -> u8 {
        if self.wide {
            3
        } else {
            2
        }
    }

    fn address(&mut self, b: Block, row: usize, col: usize) {
        let shift = self.align();
        let code = &mut self.code;
        match (b.shape.rows, b.shape.cols) {
            (1, 1) => constant(code, 0),
            (1, _) => get(code, col),
            (_, 1) => get(code, row),
            (_, cols) => {
                get(code, row);
                constant(code, cols);
                code.push(0x6c);
                get(code, col);
                code.push(0x6a);
            }
        }
        constant(code, shift as usize);
        code.push(0x74);
    }

    // Fold the frame base and lane displacement into the instruction.
    // A broadcast column addresses the same word in every lane.
    fn access(&mut self, store: bool, b: Block, lane: usize) {
        let op = if store { 0x38 } else { 0x2a };
        self.code.extend([op + u8::from(self.wide), self.align()]);
        let lane = if b.shape.cols == 1 { 0 } else { lane };
        unsigned(&mut self.code, b.offset() + lane * b.shape.element.bytes());
    }

    fn load(&mut self, b: Block, row: usize, col: usize, lane: usize) {
        self.address(b, row, col);
        self.access(false, b, lane);
    }

    fn literal(&mut self, nan: bool) {
        if self.wide {
            self.code.push(0x44);
            self.code
                .extend(if nan { CANONICAL_NAN64_BITS } else { 0 }.to_le_bytes());
        } else {
            self.code.push(0x43);
            self.code
                .extend(if nan { CANONICAL_NAN_BITS } else { 0 }.to_le_bytes());
        }
    }

    fn binary(&mut self, op: Binary) {
        let add = if self.wide { 0xa0 } else { 0x92 };
        self.code.push(
            add + match op {
                Binary::Add => 0,
                Binary::Sub => 1,
                Binary::Mul => 2,
            },
        );
    }

    fn relu(&mut self) {
        self.set(TEMP);
        self.literal(false);
        get(&mut self.code, TEMP);
        get(&mut self.code, TEMP);
        self.literal(false);
        self.code
            .extend([if self.wide { 0x65 } else { 0x5f }, 0x1b]); // le, select
    }

    fn store(&mut self, dst: Block, publish: bool, lane: usize) {
        if publish {
            // x == x selects the original bits. The unordered case alone
            // selects the canonical NaN. In particular, preserve -0.
            self.set(TEMP);
            get(&mut self.code, TEMP);
            self.literal(true);
            get(&mut self.code, TEMP);
            get(&mut self.code, TEMP);
            self.code
                .extend([if self.wide { 0x61 } else { 0x5b }, 0x1b]);
        }
        self.access(true, dst, lane);
    }

    fn reduce(&mut self, src: Block, rows: bool) {
        let (length, row, col) = if rows {
            (src.shape.rows, INNER, COL)
        } else {
            (src.shape.cols, ROW, INNER)
        };
        self.literal(false);
        self.set(ACC);
        self.counted(INNER, 0, length, 1, |body| {
            get(&mut body.code, ACC);
            body.load(src, row, col, 0);
            body.binary(Binary::Add);
            body.set(ACC);
        });
    }

    fn stripe(&mut self, step: &Step, publish: bool, n: usize) {
        let Action::Matmul(a, b, bias, activate) = step.action else {
            unreachable!("only matrix products use stripes")
        };
        for lane in 0..n {
            self.literal(false);
            self.set(ACC + lane);
        }
        // Share the left operand across columns, never a partial sum.
        self.counted(INNER, 0, a.shape.cols, 1, |body| {
            body.load(a, ROW, INNER, 0);
            body.set(LEFT);
            for lane in 0..n {
                get(&mut body.code, ACC + lane);
                get(&mut body.code, LEFT);
                body.load(b, INNER, COL, lane);
                body.binary(Binary::Mul);
                body.binary(Binary::Add);
                body.set(ACC + lane);
            }
        });
        for lane in 0..n {
            self.address(step.dst, ROW, COL);
            get(&mut self.code, ACC + lane);
            if let Some(extra) = bias {
                self.load(extra, ROW, COL, lane);
                self.binary(Binary::Add);
            }
            if activate {
                self.relu();
            }
            self.store(step.dst, publish, lane);
        }
    }

    fn stage(&mut self, step: &Step, publish: bool) {
        let shape = step.dst.shape;
        self.counted(ROW, 0, shape.rows, 1, |row| {
            if let Action::Matmul(..) = step.action {
                let stop = shape.cols / LANES * LANES;
                row.counted(COL, 0, stop, LANES, |b| b.stripe(step, publish, LANES));
                row.counted(COL, stop, shape.cols, 1, |b| b.stripe(step, publish, 1));
                return;
            }
            row.counted(COL, 0, shape.cols, 1, |body| {
                match step.action {
                    Action::SumRows(a) => body.reduce(a, true),
                    Action::SumCols(a) => body.reduce(a, false),
                    _ => {}
                }
                body.address(step.dst, ROW, COL);
                match step.action {
                    Action::Copy(a) => body.load(a, ROW, COL, 0),
                    Action::Transpose(a) => body.load(a, COL, ROW, 0),
                    Action::Relu(a) => {
                        body.load(a, ROW, COL, 0);
                        body.relu();
                    }
                    Action::Binary(op, a, b) => {
                        body.load(a, ROW, COL, 0);
                        body.load(b, ROW, COL, 0);
                        body.binary(op);
                    }
                    Action::SumRows(_) | Action::SumCols(_) => get(&mut body.code, ACC),
                    Action::Matmul(..) => unreachable!("handled by the stripe loop"),
                }
                body.store(step.dst, publish, 0);
            });
        });
    }
}
