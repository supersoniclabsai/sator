//! An instance contains the packed arguments, then the exact workspace
//! selected by the tensor scheduler, then a disjoint result. Bases count
//! elements, including on 32-bit hosts. See proof/TensorMemory.lean.
use super::{Binary, Function, Op, Result, Shape};

mod review;
mod wasm;

pub(crate) use review::{tensor_model, Review};

#[derive(Clone, Copy)]
struct Block {
    base: usize,
    shape: Shape,
}

impl Block {
    fn offset(self) -> usize {
        self.base * self.shape.element.bytes()
    }
}

#[derive(Clone, Copy)]
enum Action {
    Copy(Block),
    Relu(Block),
    Transpose(Block),
    SumRows(Block),
    SumCols(Block),
    Binary(Binary, Block, Block),
    Matmul(Block, Block, Option<Block>, bool),
}

struct Step {
    dst: Block,
    action: Action,
}

struct Frame<'a> {
    name: &'a str,
    inputs: Vec<Block>,
    steps: Vec<Step>,
    output: Block,
    pages: usize,
}

impl Function {
    fn frame(&self) -> Result<Frame<'_>> {
        if self.inputs.len() > 4096 || self.kernels.len() > 4096 {
            return Err("portable tensors support up to 4096 inputs and 4096 stages".into());
        }
        let shape = self.output();
        // Widen before adding or multiplying. The *end* may be 2^32,
        // although every actual pointer has to fit in a Wasm i32.
        let cells: u64 = self.inputs.iter().map(|(_, s)| s.len() as u64).sum();
        let bytes =
            (cells + self.workspace as u64 + shape.len() as u64) * shape.element.bytes() as u64;
        if bytes > 1 << 32 {
            return Err("tensor inputs, scratch and output exceed the Wasm32 address space".into());
        }
        let mut storage = vec![None; self.shapes.len()];
        let mut inputs = Vec::with_capacity(self.inputs.len());
        let mut pos = 0;
        for (i, &(_, shape)) in self.inputs.iter().enumerate() {
            let block = Block { base: pos, shape };
            storage[i] = Some(block);
            inputs.push(block);
            pos += shape.len();
        }
        let output = Block {
            base: pos + self.workspace,
            shape,
        };
        let mut steps = Vec::with_capacity(self.kernels.len().max(1));
        if self.result < self.inputs.len() {
            steps.push(Step {
                dst: output,
                action: Action::Copy(inputs[self.result]),
            });
        }
        for k in &self.kernels {
            let dst = Block {
                base: pos + k.offset.unwrap_or(self.workspace),
                shape: self.shapes[k.output],
            };
            let read = |i: usize| storage[i].ok_or("operand missing from the tensor schedule");
            let action = match k.op {
                Op::Relu(a) => Action::Relu(read(a)?),
                Op::Transpose(a) => Action::Transpose(read(a)?),
                Op::SumRows(a) => Action::SumRows(read(a)?),
                Op::SumCols(a) => Action::SumCols(read(a)?),
                Op::Binary(op, a, b) => Action::Binary(op, read(a)?, read(b)?),
                Op::Matmul(a, b) => Action::Matmul(
                    read(a)?,
                    read(b)?,
                    k.bias.map(read).transpose()?,
                    k.activation,
                ),
            };
            steps.push(Step { dst, action });
            storage[k.output] = Some(dst);
        }
        Ok(Frame {
            name: self.name(),
            inputs,
            steps,
            output,
            pages: bytes.div_ceil(65536) as usize,
        })
    }

    /// Emit one self-contained WebAssembly module with no imports.
    /// Copy the packed little-endian inputs to offset zero and call
    /// `run(input_bytes)`. Its unsigned result is the output byte offset.
    pub fn emit_wasm(&self) -> Result<Vec<u8>> {
        self.frame()?.wasm()
    }
}

impl Frame<'_> {
    fn input_bytes(&self) -> usize {
        self.steps[0].dst.offset()
    }
}
