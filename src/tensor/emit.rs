//! Native tensor ABI. User text never becomes a C expression. The only
//! source-controlled identifier is the validated public method symbol.
use super::{Binary, Element, Function, Id, Kernel, Op, Result, Shape};
use std::fmt::Write;

const PRELUDE: &str = r#"#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include <float.h>

#if defined(__FAST_MATH__) || (defined(__FINITE_MATH_ONLY__) && __FINITE_MATH_ONLY__ > 0)
#error "Sator tensor kernels require strict floating point"
#endif
"#;

impl Element {
    pub(super) fn c_type(self) -> &'static str {
        match self {
            Self::F32 => {
                r#"#if FLT_RADIX != 2 || FLT_MANT_DIG != 24 || FLT_MAX_EXP != 128 || FLT_MIN_EXP != -125
#error "IEEE binary32 required"
#endif
typedef float st_real;
typedef char st_size_check[sizeof(st_real) == 4 ? 1 : -1];
"#
            }
            Self::F64 => {
                r#"#if FLT_RADIX != 2 || DBL_MANT_DIG != 53 || DBL_MAX_EXP != 1024 || DBL_MIN_EXP != -1021
#error "IEEE binary64 required"
#endif
typedef double st_real;
typedef char st_size_check[sizeof(st_real) == 8 ? 1 : -1];
"#
            }
        }
    }

    fn cuda_op(self, op: Binary) -> &'static str {
        match (self, op) {
            (Self::F32, Binary::Add) => "__fadd_rn",
            (Self::F32, Binary::Sub) => "__fsub_rn",
            (Self::F32, Binary::Mul) => "__fmul_rn",
            (Self::F64, Binary::Add) => "__dadd_rn",
            (Self::F64, Binary::Sub) => "__dsub_rn",
            (Self::F64, Binary::Mul) => "__dmul_rn",
        }
    }
}

const VALIDATE: &str = r#"static int st_valid(const st_real *p, size_t count) {
    uintptr_t a = (uintptr_t)p;
    return p != NULL && a % sizeof(st_real) == 0 && count <= (UINTPTR_MAX - a) / sizeof(st_real);
}

static int st_overlap(const st_real *p, size_t pn, const st_real *q, size_t qn) {
    uintptr_t a = (uintptr_t)p, b = (uintptr_t)q;
    return a <= b ? b - a < pn * sizeof(st_real) : a - b < qn * sizeof(st_real);
}

"#;

const CPU_PRELUDE: &str = r#"/* Compile C11 with -fno-fast-math -ffp-contract=off.
   Use round-to-nearest-even and gradual underflow. */
#if defined(__clang__)
#pragma clang fp contract(off)
#elif defined(__GNUC__)
#pragma GCC optimize ("fp-contract=off")
#elif defined(_MSC_VER)
#pragma fp_contract(off)
#endif
"#;

const CPU_NORMALIZE: &str = r#"static inline st_real st_publish(st_real x) {
    uint32_t bits;
    memcpy(&bits, &x, sizeof(bits));
    if ((bits & 0x7fffffffu) > 0x7f800000u) bits = 0x7fc00000u;
    memcpy(&x, &bits, sizeof(x));
    return x;
}

"#;

const CUDA_PRELUDE: &str = r#"/* Compile with nvcc --ftz=false --fmad=false. */
#include <cuda_runtime.h>
"#;

const CUDA_NORMALIZE: &str = r#"static __device__ __forceinline__ st_real st_publish(st_real x) {
    unsigned bits = __float_as_uint(x);
    return __uint_as_float((bits & 0x7fffffffu) > 0x7f800000u ? 0x7fc00000u : bits);
}

"#;

const CPU_NORMALIZE64: &str = r#"static inline st_real st_publish(st_real x) {
    uint64_t bits;
    memcpy(&bits, &x, sizeof(bits));
    if ((bits & UINT64_C(0x7fffffffffffffff)) > UINT64_C(0x7ff0000000000000))
        bits = UINT64_C(0x7ff8000000000000);
    memcpy(&x, &bits, sizeof(x));
    return x;
}

"#;

const CUDA_NORMALIZE64: &str = r#"static __device__ __forceinline__ st_real st_publish(st_real x) {
    unsigned long long bits = (unsigned long long)__double_as_longlong(x);
    return (bits & 0x7fffffffffffffffull) > 0x7ff0000000000000ull
        ? __longlong_as_double(0x7ff8000000000000ll) : x;
}

"#;

#[derive(PartialEq, Eq, Clone, Copy)]
enum Target {
    Cpu,
    Cuda,
}

impl Target {
    fn binary(self, element: Element, op: Binary, x: &str, y: &str) -> String {
        let operator = match op {
            Binary::Add => "+",
            Binary::Sub => "-",
            Binary::Mul => "*",
        };
        match self {
            Self::Cpu => format!("({x} {operator} {y})"),
            Self::Cuda => format!("{}({x}, {y})", element.cuda_op(op)),
        }
    }
}

fn index(shape: Shape, i: &str, j: &str) -> String {
    let i = if shape.rows == 1 { "0u" } else { i };
    let j = if shape.cols == 1 { "0u" } else { j };
    format!("({i}) * {}u + ({j})", shape.cols)
}

impl Function {
    /// A C11 translation unit with an exported checked tensor entry point.
    pub fn emit_c(&self) -> Result<String> {
        self.emit(Target::Cpu)
    }

    /// A CUDA translation unit. A successful launch is asynchronous. The
    /// caller must synchronize the stream before accessing or freeing buffers.
    /// Compile with `nvcc --ftz=false --fmad=false` and strict defaults.
    pub fn emit_cuda(&self) -> Result<String> {
        self.emit(Target::Cuda)
    }

    fn emit(&self, target: Target) -> Result<String> {
        // The parser already restricts names to ASCII identifiers. Keep the
        // public symbol within C11's minimum significant external name length.
        if self.name.starts_with('_')
            || self.name.contains("__")
            || self.name.len() + "st_tensor_".len() > 31
        {
            return Err(
                "tensor export requires a non-reserved name of at most 21 characters".into(),
            );
        }
        if self.kernels.len() > 4096 || self.inputs.len() > 4096 {
            return Err("native tensor export exceeds 4096 kernels or parameters".into());
        }
        let mut src = String::from(match target {
            Target::Cpu => CPU_PRELUDE,
            Target::Cuda => CUDA_PRELUDE,
        });
        src.push_str(PRELUDE);
        let element = self.output().element;
        src.push_str(element.c_type());
        src.push_str(VALIDATE);
        src.push_str(match (target, element) {
            (Target::Cpu, Element::F32) => CPU_NORMALIZE,
            (Target::Cuda, Element::F32) => CUDA_NORMALIZE,
            (Target::Cpu, Element::F64) => CPU_NORMALIZE64,
            (Target::Cuda, Element::F64) => CUDA_NORMALIZE64,
        });
        if self.result < self.inputs.len() && target == Target::Cuda {
            // A raw device-to-device copy could expose an arbitrary NaN payload.
            let n = self.output().len();
            let _ = writeln!(src,
                "static __global__ void st_copy(const st_real *a, st_real *out) {{\n    unsigned p = blockIdx.x * blockDim.x + threadIdx.x;\n    if (p < {n}u) out[p] = st_publish(a[p]);\n}}\n");
        }
        for (id, kernel) in self.kernels.iter().enumerate() {
            kernel.definition(&mut src, id, target, &self.shapes);
        }
        self.wrapper(&mut src, target);
        Ok(src)
    }

    fn wrapper(&self, src: &mut String, target: Target) {
        let count = self.inputs.len();
        let length = self.output().len();
        let workspace = self.workspace;
        let stream = if target == Target::Cuda {
            ", cudaStream_t stream"
        } else {
            ""
        };
        let _ = writeln!(
            src,
            r#"/* Output {length} elements. Scratch {workspace} elements.
   Return 0 on success, -1 for invalid buffers, -2 on overlap.
   Positive CUDA errors indicate launch failure. */
#ifdef __cplusplus
extern "C"
#endif
#if defined(_WIN32)
__declspec(dllexport)
#endif
int st_tensor_{}(const st_real *const *inputs, const size_t *lengths, size_t count,
    st_real *output, size_t output_count, st_real *scratch, size_t scratch_count{stream}) {{
    if (count != {count}u || !inputs || !lengths || output_count != {length}u ||
        !st_valid(output, output_count)) return -1;"#,
            self.name
        );
        if workspace == 0 {
            src.push_str("    (void)scratch;\n    (void)scratch_count;\n");
        } else {
            let _ = writeln!(src, "    if (scratch_count < {workspace}u || !st_valid(scratch, {workspace}u)) return -1;\n    if (st_overlap(output, output_count, scratch, {workspace}u)) return -2;");
        }
        for (i, (_, shape)) in self.inputs.iter().enumerate() {
            let n = shape.len();
            let _ = writeln!(src, "    if (lengths[{i}] != {n}u || !st_valid(inputs[{i}], {n}u)) return -1;\n    if (st_overlap(inputs[{i}], {n}u, output, output_count)) return -2;");
            if workspace > 0 {
                let _ = writeln!(
                    src,
                    "    if (st_overlap(inputs[{i}], {n}u, scratch, {workspace}u)) return -2;"
                );
            }
        }
        if self.result < count {
            let id = self.result;
            if target == Target::Cpu {
                // Snapshot the pointer before any write to caller-owned memory.
                let _ = writeln!(src, "    const st_real *source = inputs[{id}];\n    for (unsigned p = 0; p < {length}u; ++p) output[p] = st_publish(source[p]);\n    return 0;\n}}");
            } else {
                let blocks = length.div_ceil(256);
                let _ = writeln!(src, "    st_copy<<<{blocks}u, 256u, 0, stream>>>(inputs[{id}], output);\n    return (int)cudaGetLastError();\n}}");
            }
            return;
        }

        // Snapshot the pointer metadata before the first kernel can write.
        let _ = writeln!(
            src,
            "    const st_real *args[{count}];\n    memcpy(args, inputs, sizeof(args));"
        );
        let mut offsets = vec![0; self.shapes.len()];
        for (id, kernel) in self.kernels.iter().enumerate() {
            let addr = |id: Id| {
                if id < count {
                    format!("args[{id}]")
                } else {
                    format!("scratch + {}u", offsets[id])
                }
            };
            let (a, b) = kernel.op.operands();
            let mut args = vec![addr(a)];
            if let Some(b) = b {
                args.push(addr(b));
            }
            if let Some(bias) = kernel.bias {
                args.push(addr(bias));
            }
            if let Some(offset) = kernel.offset {
                offsets[kernel.output] = offset;
                args.push(format!("scratch + {offset}u"));
            } else {
                args.push("output".to_string());
            }

            let launch = if target == Target::Cuda {
                let s = self.shapes[kernel.output];
                if matches!(kernel.op, Op::Matmul(..)) {
                    let blocks = s.rows.div_ceil(16) * s.cols.div_ceil(16);
                    format!("<<<{blocks}u, dim3(16, 16), 0, stream>>>")
                } else {
                    format!("<<<{}u, 256u, 0, stream>>>", s.len().div_ceil(256))
                }
            } else {
                String::new()
            };
            let _ = writeln!(src, "    st_kernel_{id}{launch}({});", args.join(", "));
            if target == Target::Cuda {
                src.push_str("    { cudaError_t e = cudaGetLastError(); if (e != cudaSuccess) return (int)e; }\n");
            }
        }
        src.push_str("    return 0;\n}\n");
    }
}

impl Kernel {
    fn stored(&self, value: &str) -> String {
        if self.offset.is_none() {
            format!("st_publish({value})")
        } else {
            value.to_owned()
        }
    }

    fn definition(&self, src: &mut String, id: usize, target: Target, shapes: &[Shape]) {
        let device = if target == Target::Cuda {
            "__global__ "
        } else {
            ""
        };
        let _ = write!(src, "static {device}void st_kernel_{id}(const st_real *a, ");
        if self.op.operands().1.is_some() {
            src.push_str("const st_real *b, ");
        }
        if self.bias.is_some() {
            src.push_str("const st_real *bias, ");
        }
        src.push_str("st_real *out) {\n");
        if let Op::Matmul(a, _) = self.op {
            let k = shapes[a].cols;
            let out = shapes[self.output];
            let mut finish = String::new();
            if let Some(id) = self.bias {
                let y = format!("bias[{}]", index(shapes[id], "row", "col"));
                let _ = writeln!(
                    finish,
                    "        v = {};",
                    target.binary(out.element, Binary::Add, "v", &y)
                );
            }
            if self.activation {
                finish.push_str("        if (v <= 0.0f) v = 0.0f;\n");
            }
            let _ = writeln!(
                finish,
                "        out[row * {}u + col] = {};",
                out.cols,
                self.stored("v")
            );
            match target {
                Target::Cpu => emit_cpu_gemm(src, out, k, &finish),
                Target::Cuda => emit_cuda_gemm(src, out, k, &finish),
            }
        } else {
            self.pointwise(src, target, shapes);
        }
        src.push_str("}\n\n");
    }

    fn pointwise(&self, src: &mut String, target: Target, shapes: &[Shape]) {
        let s = shapes[self.output];
        let n = s.len();
        match target {
            Target::Cpu => {
                let _ = writeln!(src, "    for (unsigned p = 0; p < {n}u; ++p) {{");
            }
            Target::Cuda => {
                let _ = writeln!(
                    src,
                    "    unsigned p = blockIdx.x * blockDim.x + threadIdx.x;\n    if (p < {n}u) {{"
                );
            }
        }
        let row = format!("p / {}u", s.cols);
        let col = format!("p % {}u", s.cols);
        let value = match self.op {
            Op::Binary(op, a, b) => {
                let x = format!("a[{}]", index(shapes[a], &row, &col));
                let y = format!("b[{}]", index(shapes[b], &row, &col));
                target.binary(s.element, op, &x, &y)
            }
            Op::Relu(_) => "a[p] <= 0.0f ? 0.0f : a[p]".into(),
            Op::Transpose(x) => format!("a[({col}) * {}u + ({row})]", shapes[x].cols),
            Op::SumRows(x) | Op::SumCols(x) => {
                let shape = shapes[x];
                let (extent, addr) = if matches!(self.op, Op::SumRows(_)) {
                    (shape.rows, format!("a[k * {}u + p]", shape.cols))
                } else {
                    (shape.cols, format!("a[p * {}u + k]", shape.cols))
                };
                let expr = target.binary(s.element, Binary::Add, "v", &addr);
                let _ = writeln!(src, "        st_real v = 0.0f;\n        for (unsigned k = 0; k < {extent}u; ++k) v = {expr};");
                "v".into()
            }
            Op::Matmul(..) => unreachable!("matrix products have a tiled schedule"),
        };
        let _ = writeln!(src, "        out[p] = {};", self.stored(&value));
        src.push_str("    }\n");
    }
}

fn emit_cpu_gemm(src: &mut String, out: Shape, k: usize, finish: &str) {
    let (m, n) = (out.rows, out.cols);
    let _ = writeln!(
        src,
        r#"    for (unsigned row = 0; row < {m}u; ++row) {{
      for (unsigned base = 0; base < {n}u; base += 32) {{
        st_real acc[32] = {{0.0f}};
        unsigned width = {n}u - base < 32u ? {n}u - base : 32u;
        for (unsigned k = 0; k < {k}u; ++k) {{
            st_real lhs = a[row * {k}u + k];
            for (unsigned j = 0; j < width; ++j)
                acc[j] += lhs * b[k * {n}u + base + j];
        }}
        for (unsigned j = 0; j < width; ++j) {{
            unsigned col = base + j;
            st_real v = acc[j];
{finish}        }}
      }}
    }}"#
    );
}

fn emit_cuda_gemm(src: &mut String, out: Shape, k: usize, finish: &str) {
    let (m, n) = (out.rows, out.cols);
    let blocks = n.div_ceil(16);
    let add = out.element.cuda_op(Binary::Add);
    let mul = out.element.cuda_op(Binary::Mul);
    let _ = writeln!(
        src,
        r#"    __shared__ st_real lhs[16][16], rhs[16][16];
    unsigned y = threadIdx.y, x = threadIdx.x;
    unsigned row = (blockIdx.x / {blocks}u) * 16u + y;
    unsigned col = (blockIdx.x % {blocks}u) * 16u + x;
    st_real v = 0.0f;
    for (unsigned base = 0; base < {k}u; base += 16u) {{
        lhs[y][x] = row < {m}u && base + x < {k}u ? a[row * {k}u + base + x] : 0.0f;
        rhs[y][x] = col < {n}u && base + y < {k}u ? b[(base + y) * {n}u + col] : 0.0f;
        __syncthreads();
        #pragma unroll
        for (unsigned t = 0; t < 16u; ++t)
            if (base + t < {k}u) v = {add}(v, {mul}(lhs[y][t], rhs[t][x]));
        __syncthreads();
    }}
    if (row < {m}u && col < {n}u) {{
{finish}    }}"#
    );
}
