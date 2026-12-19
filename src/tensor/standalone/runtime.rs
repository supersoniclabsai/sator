//! Shared CPU tensor executor. Embedded verbatim in standalone programs.
//! The compiler supplies checked indices and strides. The only writable
//! views are the next workspace prefix or the final output.
use super::{CANONICAL_NAN64_BITS, CANONICAL_NAN_BITS};
use std::ops::{Add, AddAssign, Mul, Sub};
use std::thread;

pub(crate) type Result<T> = std::result::Result<T, String>;

pub(crate) trait Scalar:
    Copy
    + Default
    + PartialOrd
    + Send
    + Sync
    + AddAssign
    + Add<Output = Self>
    + Sub<Output = Self>
    + Mul<Output = Self>
{
    const NAN: Self;
    fn is_nan(self) -> bool;
}

impl Scalar for f32 {
    const NAN: Self = Self::from_bits(CANONICAL_NAN_BITS);
    fn is_nan(self) -> bool {
        self.is_nan()
    }
}

impl Scalar for f64 {
    const NAN: Self = Self::from_bits(CANONICAL_NAN64_BITS);
    fn is_nan(self) -> bool {
        self.is_nan()
    }
}

pub(crate) fn reserve<T>(n: usize) -> Result<Vec<T>> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(n)
        .map_err(|_| "tensor allocation failed")?;
    Ok(values)
}

pub(crate) fn buffer<T: Default + Clone>(n: usize) -> Result<Vec<T>> {
    let mut values = reserve(n)?;
    values.resize(n, T::default());
    Ok(values)
}

fn relu<T: Scalar>(x: T) -> T {
    if x <= T::default() {
        T::default()
    } else {
        x
    }
}

// Intermediates may retain any NaN payload until the final consumer.
fn publish<const OUTPUT: bool, T: Scalar>(x: T) -> T {
    if OUTPUT && x.is_nan() {
        T::NAN
    } else {
        x
    }
}

#[derive(Clone, Copy)]
pub(crate) struct View {
    pub id: usize,
    pub cols: usize,
    pub row_stride: usize,
    pub col_stride: usize,
}

impl View {
    fn read(self, row: usize, col: usize) -> usize {
        row * self.row_stride + col * self.col_stride
    }
}

// A single compiled method can use any subset of these operations.
#[allow(dead_code)]
#[derive(Clone, Copy)]
pub(crate) enum Action {
    Matmul(View, View, Option<View>, bool),
    Add(View, View),
    Sub(View, View),
    Mul(View, View),
    Relu(View),
    Transpose(View),
    SumRows(View),
    SumCols(View),
}

#[derive(Clone, Copy)]
pub(crate) struct Step {
    pub output: usize,
    pub len: usize,
    pub cols: usize,
    pub action: Action,
}

pub(crate) fn execute<T: Scalar>(
    inputs: &[&[T]],
    output: &mut [T],
    mut workspace: &mut [T],
    result: usize,
    steps: impl Iterator<Item = Step>,
    threads: usize,
) -> Result<()> {
    if result < inputs.len() {
        for (v, &input) in output.iter_mut().zip(inputs[result]) {
            *v = publish::<true, _>(input);
        }
        return Ok(());
    }
    // All live inputs and intermediates precede the final result id.
    let mut values = buffer::<&[T]>(result)?;
    values[..inputs.len()].copy_from_slice(inputs);
    for step in steps {
        if step.output == result {
            return step.cpu::<true, _>(&values, output, threads);
        }
        let (dst, tail) = workspace.split_at_mut(step.len);
        step.cpu::<false, _>(&values, dst, threads)?;
        values[step.output] = dst;
        workspace = tail;
    }
    Err("tensor plan has no result".into())
}

impl Step {
    fn cpu<const OUTPUT: bool, T: Scalar>(
        &self,
        values: &[&[T]],
        out: &mut [T],
        threads: usize,
    ) -> Result<()> {
        match self.action {
            Action::Matmul(a, b, bias, activation) => Gemm {
                x: values[a.id],
                weights: values[b.id],
                bias: bias.map(|v| (v, values[v.id])),
                activation,
                depth: a.cols,
                cols: self.cols,
            }
            .run::<OUTPUT>(out, threads)?,
            Action::Add(a, b) => self.binary::<OUTPUT, _>(a, b, values, out, T::add),
            Action::Sub(a, b) => self.binary::<OUTPUT, _>(a, b, values, out, T::sub),
            Action::Mul(a, b) => self.binary::<OUTPUT, _>(a, b, values, out, T::mul),
            Action::Relu(x) => {
                for (v, &a) in out.iter_mut().zip(values[x.id]) {
                    *v = publish::<OUTPUT, _>(relu(a));
                }
            }
            Action::Transpose(x) => {
                for (i, row) in out.chunks_exact_mut(self.cols).enumerate() {
                    for (j, v) in row.iter_mut().enumerate() {
                        *v = publish::<OUTPUT, _>(values[x.id][j * x.cols + i]);
                    }
                }
            }
            Action::SumRows(x) => {
                out.fill(T::default());
                for row in values[x.id].chunks_exact(x.cols) {
                    for (v, &a) in out.iter_mut().zip(row) {
                        *v += a;
                    }
                }
                if OUTPUT {
                    for v in out {
                        *v = publish::<true, _>(*v);
                    }
                }
            }
            Action::SumCols(x) => {
                for (v, row) in out.iter_mut().zip(values[x.id].chunks_exact(x.cols)) {
                    *v = publish::<OUTPUT, _>(row.iter().fold(T::default(), |acc, &x| acc + x));
                }
            }
        }
        Ok(())
    }

    fn binary<const OUTPUT: bool, T: Scalar>(
        &self,
        a: View,
        b: View,
        values: &[&[T]],
        out: &mut [T],
        op: impl Fn(T, T) -> T,
    ) {
        let (x, y) = (values[a.id], values[b.id]);
        for (i, row) in out.chunks_exact_mut(self.cols).enumerate() {
            for (j, v) in row.iter_mut().enumerate() {
                *v = publish::<OUTPUT, _>(op(x[a.read(i, j)], y[b.read(i, j)]));
            }
        }
    }
}

const ROWS: usize = 4;
const COLS: usize = 64;
const TERMS: usize = 4;

struct Gemm<'a, T> {
    x: &'a [T],
    weights: &'a [T],
    bias: Option<(View, &'a [T])>,
    activation: bool,
    depth: usize,
    cols: usize,
}

impl<T: Scalar> Gemm<'_, T> {
    fn run<const OUTPUT: bool>(&self, output: &mut [T], threads: usize) -> Result<()> {
        let rows = output.len() / self.cols;
        let capacity = output.len().saturating_mul(self.depth) / (1 << 20);
        let workers =
            if capacity >= 2 && threads > 1 && rows > ROWS && !cfg!(target_family = "wasm") {
                thread::available_parallelism()
                    .map_or(1, |n| n.get().min(16).min(capacity).min(threads))
            } else {
                1
            };
        if workers == 1 {
            self.rows::<OUTPUT>(output, 0);
            return Ok(());
        }
        let block = rows.div_ceil(workers).div_ceil(ROWS) * ROWS;
        let (local, rest) = output.split_at_mut(block.min(rows) * self.cols);
        thread::scope(|scope| {
            let mut handles = reserve(workers - 1)?;
            let mut status = Ok(());
            for (i, dst) in rest.chunks_mut(block * self.cols).enumerate() {
                match thread::Builder::new()
                    .spawn_scoped(scope, move || self.rows::<OUTPUT>(dst, (i + 1) * block))
                {
                    Ok(handle) => handles.push(handle),
                    Err(err) => {
                        status = Err(format!("could not create tensor worker ({err})"));
                        break;
                    }
                }
            }
            if status.is_ok() {
                self.rows::<OUTPUT>(local, 0);
            }
            for handle in handles {
                if handle.join().is_err() {
                    status = Err("tensor worker failed".into());
                }
            }
            status
        })
    }

    fn rows<const OUTPUT: bool>(&self, output: &mut [T], first: usize) {
        for (block, dst) in output.chunks_mut(ROWS * self.cols).enumerate() {
            let r0 = first + block * ROWS;
            let height = dst.len() / self.cols;
            let x = &self.x[r0 * self.depth..(r0 + height) * self.depth];
            for c0 in (0..self.cols).step_by(COLS) {
                let width = COLS.min(self.cols - c0);
                let mut accum = [[T::default(); COLS]; ROWS];
                if height == ROWS && width == COLS {
                    self.reduce::<true>(x, c0, height, width, &mut accum);
                } else {
                    self.reduce::<false>(x, c0, height, width, &mut accum);
                }
                for (r, row) in accum[..height].iter().enumerate() {
                    let start = r * self.cols + c0;
                    for (j, v) in dst[start..start + width].iter_mut().enumerate() {
                        let mut total = row[j];
                        if let Some((shape, values)) = self.bias {
                            total += values[shape.read(r0 + r, c0 + j)];
                        }
                        *v =
                            publish::<OUTPUT, _>(if self.activation { relu(total) } else { total });
                    }
                }
            }
        }
    }

    // Fixed bounds let the compiler vectorize across columns on full tiles.
    // Share the same ordered arithmetic with the clipped right and bottom edges.
    fn reduce<const FULL: bool>(
        &self,
        x: &[T],
        c0: usize,
        height: usize,
        width: usize,
        accum: &mut [[T; COLS]; ROWS],
    ) {
        let (height, width) = if FULL { (ROWS, COLS) } else { (height, width) };
        let groups = self.depth / TERMS;
        for group in 0..groups {
            let k = group * TERMS;
            let weights: [&[T]; TERMS] = std::array::from_fn(|t| {
                let start = (k + t) * self.cols + c0;
                &self.weights[start..start + width]
            });
            for (r, row) in accum[..height].iter_mut().enumerate() {
                let start = r * self.depth + k;
                let input = &x[start..start + TERMS];
                // Index all four weight rows and the accumulator with the
                // same column bound so the full tile has a constant trip count.
                for j in 0..width {
                    // Carry one running sum through consecutive terms. Separate
                    // partial sums or a fused multiply-add would change rounding.
                    for t in 0..TERMS {
                        row[j] += input[t] * weights[t][j];
                    }
                }
            }
        }
        for k in groups * TERMS..self.depth {
            let start = k * self.cols + c0;
            let w = &self.weights[start..start + width];
            for (r, row) in accum[..height].iter_mut().enumerate() {
                let a = x[r * self.depth + k];
                for (v, &b) in row.iter_mut().zip(w) {
                    *v += a * b;
                }
            }
        }
    }
}
