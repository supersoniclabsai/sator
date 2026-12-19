//! The CPU schedule vectorizes across independent output columns and splits
//! rows between workers. Each dot product keeps increasing inner-index order.

use super::{Binary, Function, Kernel, Op, Result, Shape, CANONICAL_NAN_BITS};
use std::thread;

fn buffer(n: usize) -> Result<Vec<f32>> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(n)
        .map_err(|_| "tensor allocation failed")?;
    values.resize(n, 0.0);
    Ok(values)
}

fn relu(x: f32) -> f32 {
    if x <= 0.0 {
        0.0
    } else {
        x
    }
}

// An integer test preserves subnormals and both signs of zero. A private
// intermediate can retain any NaN payload until its final consumer.
fn publish<const OUTPUT: bool>(x: f32) -> f32 {
    if OUTPUT && x.to_bits() & 0x7fff_ffff > 0x7f80_0000 {
        f32::from_bits(CANONICAL_NAN_BITS)
    } else {
        x
    }
}

impl Function {
    fn check_inputs(&self, inputs: &[&[f32]]) -> Result<()> {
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

    fn execute(
        &self,
        inputs: &[&[f32]],
        output: &mut [f32],
        mut workspace: &mut [f32],
    ) -> Result<()> {
        if self.result < inputs.len() {
            for (v, &input) in output.iter_mut().zip(inputs[self.result]) {
                *v = publish::<true>(input);
            }
            return Ok(());
        }
        let mut values = vec![&[][..]; self.shapes.len()];
        values[..inputs.len()].copy_from_slice(inputs);
        for kernel in &self.kernels {
            if kernel.output == self.result {
                return kernel.cpu::<true>(&self.shapes, &values, output);
            }
            let (dst, tail) = workspace.split_at_mut(self.shapes[kernel.output].len());
            kernel.cpu::<false>(&self.shapes, &values, dst)?;
            values[kernel.output] = dst;
            workspace = tail;
        }
        Err("tensor plan has no result".into())
    }
}

impl Kernel {
    fn cpu<const OUTPUT: bool>(
        &self,
        shapes: &[Shape],
        values: &[&[f32]],
        out: &mut [f32],
    ) -> Result<()> {
        let shape = shapes[self.output];
        match self.op {
            Op::Matmul(a, b) => Gemm {
                x: values[a],
                weights: values[b],
                bias: self.bias.map(|i| (shapes[i], values[i])),
                activation: self.activation,
                depth: shapes[a].cols,
                cols: shape.cols,
            }
            .run::<OUTPUT>(out)?,
            Op::Binary(op, a, b) => {
                for (i, row) in out.chunks_exact_mut(shape.cols).enumerate() {
                    for (j, v) in row.iter_mut().enumerate() {
                        let x = values[a][shapes[a].read(i, j)];
                        let y = values[b][shapes[b].read(i, j)];
                        *v = publish::<OUTPUT>(match op {
                            Binary::Add => x + y,
                            Binary::Sub => x - y,
                            Binary::Mul => x * y,
                        });
                    }
                }
            }
            Op::Relu(x) => {
                for (v, &a) in out.iter_mut().zip(values[x]) {
                    *v = publish::<OUTPUT>(relu(a));
                }
            }
            Op::Transpose(x) => {
                for (i, row) in out.chunks_exact_mut(shape.cols).enumerate() {
                    for (j, v) in row.iter_mut().enumerate() {
                        *v = publish::<OUTPUT>(values[x][j * shapes[x].cols + i]);
                    }
                }
            }
            Op::SumRows(x) => {
                out.fill(0.0);
                for row in values[x].chunks_exact(shapes[x].cols) {
                    for (v, &a) in out.iter_mut().zip(row) {
                        *v += a;
                    }
                }
                if OUTPUT {
                    for v in out {
                        *v = publish::<true>(*v);
                    }
                }
            }
            Op::SumCols(x) => {
                for (v, row) in out.iter_mut().zip(values[x].chunks_exact(shapes[x].cols)) {
                    *v = publish::<OUTPUT>(row.iter().fold(0.0, |acc, x| acc + x));
                }
            }
        }
        Ok(())
    }
}

const ROWS: usize = 4;
const COLS: usize = 32;

struct Gemm<'a> {
    x: &'a [f32],
    weights: &'a [f32],
    bias: Option<(Shape, &'a [f32])>,
    activation: bool,
    depth: usize,
    cols: usize,
}

impl Gemm<'_> {
    fn run<const OUTPUT: bool>(&self, output: &mut [f32]) -> Result<()> {
        let rows = output.len() / self.cols;
        // Avoid creating workers for small products and environments that do
        // not support native threads. Bound the number of threads per call.
        let capacity = output.len().saturating_mul(self.depth) / (1 << 20);
        let workers = if capacity >= 2 && rows > ROWS && !cfg!(target_family = "wasm") {
            thread::available_parallelism().map_or(1, |n| n.get().min(16).min(capacity))
        } else {
            1
        };
        if workers == 1 {
            self.rows::<OUTPUT>(output, 0);
            return Ok(());
        }
        let block = rows.div_ceil(workers).div_ceil(ROWS) * ROWS;
        thread::scope(|scope| {
            let mut threads = Vec::new();
            for (chunk, dst) in output.chunks_mut(block * self.cols).enumerate() {
                let handle = thread::Builder::new()
                    .spawn_scoped(scope, move || self.rows::<OUTPUT>(dst, chunk * block))
                    .map_err(|err| format!("could not create tensor worker ({err})"))?;
                threads.push(handle);
            }
            for handle in threads {
                handle.join().map_err(|_| "tensor worker failed")?;
            }
            Ok(())
        })
    }

    fn rows<const OUTPUT: bool>(&self, output: &mut [f32], first: usize) {
        for (block, dst) in output.chunks_mut(ROWS * self.cols).enumerate() {
            let r0 = first + block * ROWS;
            let height = dst.len() / self.cols;
            for c0 in (0..self.cols).step_by(COLS) {
                let width = COLS.min(self.cols - c0);
                let mut accum = [[0.0f32; COLS]; ROWS];
                for k in 0..self.depth {
                    let start = k * self.cols + c0;
                    let w = &self.weights[start..start + width];
                    for (r, row) in accum[..height].iter_mut().enumerate() {
                        let a = self.x[(r0 + r) * self.depth + k];
                        for (v, &b) in row.iter_mut().zip(w) {
                            *v += a * b;
                        }
                    }
                }
                for (r, row) in accum[..height].iter().enumerate() {
                    let start = r * self.cols + c0;
                    for (j, v) in dst[start..start + width].iter_mut().enumerate() {
                        let mut total = row[j];
                        if let Some((shape, values)) = self.bias {
                            total += values[shape.read(r0 + r, c0 + j)];
                        }
                        *v = publish::<OUTPUT>(if self.activation { relu(total) } else { total });
                    }
                }
            }
        }
    }
}
