//! The interpreter and generated CPU program consume the same ordered
//! sequence of checked steps. Specialize the plan without copying inputs.
use super::standalone::runtime::{buffer, execute, Action, Scalar, Step, View};
use super::{Binary, Function, Kernel, Op, Result};

impl Function {
    fn check_inputs<T: Scalar>(&self, inputs: &[&[T]]) -> Result<()> {
        if self.output().element.bytes() != std::mem::size_of::<T>() {
            return Err(format!(
                "{} requires {:?} elements",
                self.name,
                self.output().element
            ));
        }
        if inputs.len() != self.inputs.len() {
            return Err(format!(
                "{} expects {} tensors",
                self.name,
                self.inputs.len()
            ));
        }
        for ((name, expected), data) in self.inputs.iter().zip(inputs) {
            if expected.len() != data.len() {
                return Err(format!(
                    "input {name} expects {expected}, got {} elements",
                    data.len()
                ));
            }
        }
        Ok(())
    }

    /// Run with contiguous row-major inputs in declaration order.
    pub fn run(&self, inputs: &[&[f32]]) -> Result<Vec<f32>> {
        self.run_typed(inputs)
    }

    pub fn run64(&self, inputs: &[&[f64]]) -> Result<Vec<f64>> {
        self.run_typed(inputs)
    }

    fn run_typed<T: Scalar>(&self, inputs: &[&[T]]) -> Result<Vec<T>> {
        self.check_inputs(inputs)?;
        let mut output = buffer(self.output().len())?;
        let mut workspace = buffer(self.workspace)?;
        self.execute(inputs, &mut output, &mut workspace)?;
        Ok(output)
    }

    /// Reuse caller-managed output and workspace storage across invocations.
    pub fn run_into(
        &self,
        inputs: &[&[f32]],
        output: &mut [f32],
        workspace: &mut [f32],
    ) -> Result<()> {
        self.run_into_typed(inputs, output, workspace)
    }

    pub fn run_into64(
        &self,
        inputs: &[&[f64]],
        output: &mut [f64],
        workspace: &mut [f64],
    ) -> Result<()> {
        self.run_into_typed(inputs, output, workspace)
    }

    fn run_into_typed<T: Scalar>(
        &self,
        inputs: &[&[T]],
        output: &mut [T],
        workspace: &mut [T],
    ) -> Result<()> {
        self.check_inputs(inputs)?;
        if output.len() != self.output().len() || workspace.len() < self.workspace {
            return Err(format!(
                "expected {} output and at least {} workspace elements",
                self.output().len(),
                self.workspace
            ));
        }
        self.execute(inputs, output, workspace)
    }

    pub(super) fn step(&self, kernel: &Kernel) -> Step {
        let view = |id: usize| {
            let s = self.shapes[id];
            View {
                id,
                cols: s.cols,
                row_stride: s.read(1, 0),
                col_stride: s.read(0, 1),
            }
        };
        let shape = self.shapes[kernel.output];
        Step {
            output: kernel.output,
            len: shape.len(),
            cols: shape.cols,
            action: match kernel.op {
                Op::Matmul(a, b) => {
                    Action::Matmul(view(a), view(b), kernel.bias.map(view), kernel.activation)
                }
                Op::Binary(Binary::Add, a, b) => Action::Add(view(a), view(b)),
                Op::Binary(Binary::Sub, a, b) => Action::Sub(view(a), view(b)),
                Op::Binary(Binary::Mul, a, b) => Action::Mul(view(a), view(b)),
                Op::Relu(x) => Action::Relu(view(x)),
                Op::Transpose(x) => Action::Transpose(view(x)),
                Op::SumRows(x) => Action::SumRows(view(x)),
                Op::SumCols(x) => Action::SumCols(view(x)),
            },
        }
    }

    fn execute<T: Scalar>(
        &self,
        inputs: &[&[T]],
        output: &mut [T],
        workspace: &mut [T],
    ) -> Result<()> {
        let steps = self.kernels.iter().map(|kernel| self.step(kernel));
        execute(inputs, output, workspace, self.result, steps, 16)
    }
}
