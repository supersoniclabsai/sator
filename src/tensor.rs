//! Statically shaped, row-major binary32 and binary64 tensor methods.
//!
//! One checked schedule drives native Rust, C, CUDA, PTX and WebAssembly. It keeps immutable
//! input views separate from the final output and the intermediate workspace.
//! See proof/Tensor.lean for the indexing and ordered reduction theorems.
//! On success every output NaN is a positive canonical quiet NaN, including when returning
//! an input directly. Other output words preserve their bits. The arithmetic
//! assumptions for comparisons across devices are in proof/TensorBytes.lean.

use std::fmt;

mod cpu;
mod driver;
mod emit;
mod parse;
mod portable;
mod program;
mod ptx;
mod standalone;

pub use parse::parse;
pub(crate) use portable::{tensor_model, Review};
pub use ptx::PtxLaunch;

type Result<T> = std::result::Result<T, String>;
type Id = usize;

const MAX_ELEMENTS: usize = 1 << 24;
const MAX_WORKSPACE: usize = 1 << 26;

/// Canonical output NaN for binary32 tensors.
pub const CANONICAL_NAN_BITS: u32 = 0x7fc0_0000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Element {
    F32,
    F64,
}

impl Element {
    pub fn bytes(self) -> usize {
        match self {
            Self::F32 => 4,
            Self::F64 => 8,
        }
    }
}

pub const CANONICAL_NAN64_BITS: u64 = 0x7ff8_0000_0000_0000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    pub element: Element,
    pub rows: usize,
    pub cols: usize,
}

impl Shape {
    pub fn new(rows: usize, cols: usize) -> Result<Self> {
        Self::typed(Element::F32, rows, cols)
    }

    pub fn typed(element: Element, rows: usize, cols: usize) -> Result<Self> {
        if rows == 0 || cols == 0 {
            return Err("tensor dimensions must be positive".into());
        }
        if rows.checked_mul(cols).is_none_or(|n| n > MAX_ELEMENTS) {
            return Err("tensor exceeds 2^24 elements".into());
        }
        Ok(Self {
            element,
            rows,
            cols,
        })
    }

    pub fn len(self) -> usize {
        self.rows.saturating_mul(self.cols)
    }

    pub fn is_empty(self) -> bool {
        self.rows == 0 || self.cols == 0
    }

    fn matmul(self, b: Self) -> Result<Self> {
        if self.element != b.element || self.cols != b.rows {
            return Err(format!(
                "matmul inner dimensions differ between {self} and {b}"
            ));
        }
        Self::typed(self.element, self.rows, b.cols)
    }

    fn broadcast(self, b: Self) -> Result<Self> {
        let compatible = |x, y| x == y || x == 1 || y == 1;
        if self.element != b.element
            || !compatible(self.rows, b.rows)
            || !compatible(self.cols, b.cols)
        {
            return Err(format!("cannot broadcast {self} with {b}"));
        }
        Self::typed(self.element, self.rows.max(b.rows), self.cols.max(b.cols))
    }

    fn read(self, row: usize, col: usize) -> usize {
        let i = if self.rows == 1 { 0 } else { row };
        let j = if self.cols == 1 { 0 } else { col };
        i * self.cols + j
    }
}

impl fmt::Display for Shape {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Tensor({:?}, {}, {})",
            self.element, self.rows, self.cols
        )
    }
}

#[derive(Debug)]
pub struct Module {
    functions: Vec<Function>,
}

impl Module {
    pub fn functions(&self) -> &[Function] {
        &self.functions
    }

    pub fn function(&self, name: &str) -> Result<&Function> {
        self.functions
            .iter()
            .find(|f| f.name == name)
            .ok_or_else(|| format!("unknown tensor method {name}"))
    }
}

#[derive(Debug)]
pub struct Function {
    name: String,
    inputs: Vec<(String, Shape)>,
    shapes: Vec<Shape>,
    kernels: Vec<Kernel>,
    result: Id,
    workspace: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Binary {
    Add,
    Sub,
    Mul,
}

#[derive(Clone, Copy, Debug)]
enum Op {
    Matmul(Id, Id),
    Binary(Binary, Id, Id),
    Relu(Id),
    Transpose(Id),
    SumRows(Id),
    SumCols(Id),
}

impl Op {
    fn operands(self) -> (Id, Option<Id>) {
        match self {
            Self::Matmul(a, b) | Self::Binary(_, a, b) => (a, Some(b)),
            Self::Relu(x) | Self::Transpose(x) | Self::SumRows(x) | Self::SumCols(x) => (x, None),
        }
    }

    fn shape(self, shapes: &[Shape]) -> Result<Shape> {
        match self {
            Self::Matmul(a, b) => shapes[a].matmul(shapes[b]),
            Self::Binary(_, a, b) => shapes[a].broadcast(shapes[b]),
            Self::Relu(x) => Ok(shapes[x]),
            Self::Transpose(x) => Shape::typed(shapes[x].element, shapes[x].cols, shapes[x].rows),
            Self::SumRows(x) => Shape::typed(shapes[x].element, 1, shapes[x].cols),
            Self::SumCols(x) => Shape::typed(shapes[x].element, shapes[x].rows, 1),
        }
    }
}

#[derive(Debug)]
struct Kernel {
    op: Op,
    output: Id,
    // Only matrix products have a fused epilogue.
    bias: Option<Id>,
    activation: bool,
    // A final output is written directly to the caller's output buffer.
    offset: Option<usize>,
}

impl Function {
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn inputs(&self) -> &[(String, Shape)] {
        &self.inputs
    }
    pub fn output(&self) -> Shape {
        self.shapes[self.result]
    }
    pub fn kernel_count(&self) -> usize {
        self.kernels.len()
    }
    /// Intermediate storage in float elements, excluding inputs and result.
    pub fn workspace_len(&self) -> usize {
        self.workspace
    }

    fn plan(
        name: String,
        inputs: Vec<(String, Shape)>,
        shapes: Vec<Shape>,
        nodes: Vec<Op>,
        result: Id,
    ) -> Result<Self> {
        let first = inputs.len();
        let mut uses = vec![0usize; shapes.len()];
        uses[result] = 1;
        for (offset, &op) in nodes.iter().enumerate().rev() {
            if uses[first + offset] != 0 {
                let (a, b) = op.operands();
                uses[a] += 1;
                if let Some(b) = b {
                    uses[b] += 1;
                }
            }
        }

        // Contract only private intermediates. Emit the fused operation at
        // the consumer, so a later-defined bias has already been produced.
        let mut kernels = Vec::new();
        for (index, &op) in nodes.iter().enumerate().rev() {
            let output = first + index;
            if uses[output] == 0 {
                continue;
            }
            let mut kernel = Kernel {
                op,
                output,
                bias: None,
                activation: false,
                offset: None,
            };
            let mut product = output;
            if let Op::Relu(x) = op {
                if x >= first && uses[x] == 1 {
                    product = x;
                }
            }
            let mut bias = None;
            if let Op::Binary(Binary::Add, a, b) = nodes[product - first] {
                if a >= first && uses[a] == 1 && shapes[a] == shapes[product] {
                    bias = Some(b);
                    product = a;
                }
            }
            if let Op::Matmul(a, b) = nodes[product - first] {
                kernel.op = Op::Matmul(a, b);
                kernel.bias = bias;
                kernel.activation = matches!(op, Op::Relu(_));
                if let Op::Relu(x) = op {
                    uses[x] = 0;
                }
                uses[product] = 0;
            }
            kernels.push(kernel);
        }
        kernels.reverse();
        let mut workspace = 0usize;
        for kernel in &mut kernels {
            if kernel.output != result {
                kernel.offset = Some(workspace);
                workspace = workspace
                    .checked_add(shapes[kernel.output].len())
                    .filter(|&n| n <= MAX_WORKSPACE)
                    .ok_or("tensor workspace exceeds 2^26 elements")?;
            }
        }
        Ok(Self {
            name,
            inputs,
            shapes,
            kernels,
            result,
            workspace,
        })
    }
}

#[cfg(test)]
mod tests;
