//! Direct PTX 7.0 for the ordered tensor schedule. See TensorPtx.lean.
//! No temporary source compiler, device runtime or device allocations.
use super::{
    Binary, Element, Function, Id, Kernel, Op, Result, Shape, CANONICAL_NAN64_BITS,
    CANONICAL_NAN_BITS, MAX_WORKSPACE,
};
use std::fmt::Write;

impl Element {
    fn ptx(self) -> &'static str {
        match self {
            Self::F32 => "f32",
            Self::F64 => "f64",
        }
    }
    fn zero(self) -> &'static str {
        match self {
            Self::F32 => "0f00000000",
            Self::F64 => "0d0000000000000000",
        }
    }
}

const MAX_SOURCE: usize = 16 * 1024 * 1024;

/// One CUDA Driver API launch. Launch the returned list in order on the
/// same stream, with zero dynamic shared bytes. The argument list is
/// identical for every entry. See [Function::emit_ptx].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PtxLaunch {
    pub name: String,
    pub grid: [u32; 3],
    pub block: [u32; 3],
    pub static_shared_bytes: u32,
}

#[derive(Clone, Copy)]
enum Place {
    Input(Id),
    Scratch(usize),
    Output,
}

impl Place {
    fn pointer(self, text: &mut String, reg: &str, width: usize) {
        match self {
            Self::Input(id) => line(text, format_args!("ld.param.u64 {reg}, [arg{id}];")),
            Self::Scratch(offset) => {
                line(text, format_args!("ld.param.u64 {reg}, [scratch];"));
                if offset != 0 {
                    line(
                        text,
                        format_args!("add.u64 {reg}, {reg}, {};", offset * width),
                    );
                }
            }
            Self::Output => line(text, format_args!("ld.param.u64 {reg}, [dst];")),
        }
    }
}

struct Stage<'a> {
    launch: PtxLaunch,
    kernel: Option<&'a Kernel>,
    out: Shape,
    a: Place,
    b: Option<Place>,
    bias: Option<Place>,
    dst: Place,
}

fn line(text: &mut String, args: std::fmt::Arguments<'_>) {
    let _ = writeln!(text, "  {args}");
}

impl Function {
    /// Exact launch dimensions and entry points for [Self::emit_ptx].
    /// Even an identity method has one launch to canonicalize output NaNs.
    pub fn ptx_launches(&self) -> Result<Vec<PtxLaunch>> {
        Ok(self.ptx_stages()?.into_iter().map(|s| s.launch).collect())
    }

    /// Standalone PTX module for a checked, static tensor method.
    ///
    /// Pass one device pointer per input in declaration order, a writable
    /// output pointer, and (only if workspace_len() > 0) a workspace pointer.
    /// All pointers are 64-bit and refer to contiguous, naturally aligned
    /// storage of the declared element type with the declared lengths. The caller must validate
    /// sizes, alignment and disjointness of writable buffers before launch.
    /// Keep storage live until the last entry completes successfully.
    pub fn emit_ptx(&self) -> Result<String> {
        let stages = self.ptx_stages()?;
        let mut src = String::from(".version 7.0\n.target sm_70\n.address_size 64\n");
        let _ = writeln!(
            src,
            "// Device pointers in order: {} inputs, output ({} elements){}",
            self.inputs.len(),
            self.output().len(),
            if self.workspace > 0 {
                format!(", scratch ({} elements)", self.workspace)
            } else {
                String::new()
            }
        );
        for (i, (_, shape)) in self.inputs.iter().enumerate() {
            let _ = writeln!(
                src,
                "// arg{i}: {} x {} binary{}",
                shape.rows,
                shape.cols,
                8 * shape.element.bytes()
            );
        }
        for stage in stages {
            stage.entry(&mut src, self);
            if src.len() > MAX_SOURCE {
                return Err("tensor PTX module exceeds 16 MiB".into());
            }
        }
        Ok(src)
    }

    fn ptx_stages(&self) -> Result<Vec<Stage<'_>>> {
        if self.name.is_empty()
            || self.name.len() > 128
            || !self
                .name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            return Err("invalid tensor PTX symbol".into());
        }
        let params = self.inputs.len() + 1 + usize::from(self.workspace != 0);
        if self.inputs.is_empty() || params > 512 {
            return Err("tensor PTX requires inputs and at most 4096 parameter bytes".into());
        }
        if self.kernels.len() > 4096 || self.workspace > MAX_WORKSPACE {
            return Err("tensor PTX schedule exceeds resource limit".into());
        }
        let symbol = format!("st_tensor_{}", self.name);
        let mut places = vec![None; self.shapes.len()];
        for (i, (_, shape)) in self.inputs.iter().enumerate() {
            if self.shapes.get(i) != Some(shape) {
                return Err("tensor PTX input shape mismatch".into());
            }
            Shape::new(shape.rows, shape.cols)?;
            places[i] = Some(Place::Input(i));
        }
        if self.kernels.is_empty() {
            if self.result >= self.inputs.len() || self.workspace != 0 {
                return Err("invalid tensor PTX identity schedule".into());
            }
            let out = self.output();
            return Ok(vec![Stage {
                launch: PtxLaunch::linear(symbol, out),
                kernel: None,
                out,
                a: Place::Input(self.result),
                b: None,
                bias: None,
                dst: Place::Output,
            }]);
        }
        let mut stages = Vec::with_capacity(self.kernels.len());
        let mut next = 0;
        for (index, k) in self.kernels.iter().enumerate() {
            let read = |i: Id| {
                places
                    .get(i)
                    .copied()
                    .flatten()
                    .ok_or("unknown tensor PTX operand")
            };
            let (left, right) = k.op.operands();
            let a = read(left)?;
            let b = right.map(read).transpose()?;
            let bias = k.bias.map(read).transpose()?;
            let out = k.op.shape(&self.shapes)?;
            if self.shapes.get(k.output) != Some(&out) || places[k.output].is_some() {
                return Err("tensor PTX result shape or ownership mismatch".into());
            }
            if (k.activation || bias.is_some()) && !matches!(k.op, Op::Matmul(..)) {
                return Err("tensor PTX epilogue requires a matrix product".into());
            }
            if let Some(id) = k.bias {
                if out.broadcast(self.shapes[id])? != out {
                    return Err("tensor PTX bias cannot expand the product shape".into());
                }
            }
            let final_stage = index + 1 == self.kernels.len();
            let (name, dst) = if final_stage {
                if k.output != self.result || k.offset.is_some() {
                    return Err("missing tensor PTX final output".into());
                }
                (symbol.clone(), Place::Output)
            } else {
                if k.offset != Some(next) {
                    return Err("invalid tensor PTX workspace offset".into());
                }
                let place = Place::Scratch(next);
                next = next
                    .checked_add(out.len())
                    .filter(|n| *n <= self.workspace)
                    .ok_or("insufficient tensor PTX workspace")?;
                (format!("{symbol}_{index}"), place)
            };
            places[k.output] = Some(dst);
            let width = out.element.bytes() as u32;
            let launch = match k.op {
                Op::Matmul(..) => PtxLaunch::tiled(name, out, 16, 16 * (16 + 32) * width),
                Op::Transpose(i) => PtxLaunch::tiled(name, self.shapes[i], 32, 32 * 33 * width),
                _ => PtxLaunch::linear(name, out),
            };
            stages.push(Stage {
                launch,
                kernel: Some(k),
                out,
                a,
                b,
                bias,
                dst,
            });
        }
        if next != self.workspace {
            return Err("tensor PTX workspace size mismatch".into());
        }
        Ok(stages)
    }
}

impl PtxLaunch {
    fn linear(name: String, shape: Shape) -> Self {
        Self {
            name,
            grid: [shape.len().div_ceil(256) as u32, 1, 1],
            block: [256, 1, 1],
            static_shared_bytes: 0,
        }
    }

    fn tiled(name: String, shape: Shape, height: usize, bytes: u32) -> Self {
        let blocks = shape.rows.div_ceil(height) * shape.cols.div_ceil(32);
        Self {
            name,
            grid: [blocks as u32, 1, 1],
            block: [32, 8, 1],
            static_shared_bytes: bytes,
        }
    }
}

impl Stage<'_> {
    fn entry(&self, text: &mut String, f: &Function) {
        let launch = &self.launch;
        let _ =
            writeln!(text,
            "\n// Launch {} grid ({},1,1) block ({},{},1) dynamic shared 0\n.visible .entry {}(",
            launch.name, launch.grid[0], launch.block[0], launch.block[1], launch.name);
        for i in 0..f.inputs.len() {
            line(text, format_args!(".param .u64 arg{i},"));
        }
        text.push_str("  .param .u64 dst");
        if f.workspace > 0 {
            text.push_str(",\n  .param .u64 scratch");
        }
        let _ = writeln!(
            text,
            "\n)\n.reqntid {}, {}, 1\n{{",
            launch.block[0], launch.block[1]
        );
        if launch.static_shared_bytes > 0 {
            line(
                text,
                format_args!(
                    ".shared .align 16 .b8 tile[{}];",
                    launch.static_shared_bytes
                ),
            );
        }
        let width = self.out.element.bytes();
        let bits = width * 8;
        let fp = self.out.element.ptx();
        let _ = write!(text, "  .reg .pred %p<8>;\n  .reg .b32 %block, %x, %y, %row, %col, %pos, %idx;\n  .reg .b{bits} %bits, %mag;\n  .reg .b64 %a, %b, %bias, %out, %addr;\n  .reg .{fp} %v, %u, %z;\n");
        self.a.pointer(text, "%a", width);
        if let Some(b) = self.b {
            b.pointer(text, "%b", width);
        }
        if let Some(bias) = self.bias {
            bias.pointer(text, "%bias", width);
        }
        self.dst.pointer(text, "%out", width);
        // Every lane in a block makes the same decision before any barrier.
        text.push_str("  mov.u32 %block, %ctaid.x;\n  mov.u32 %x, %tid.x;\n");
        line(
            text,
            format_args!("setp.ge.u32 %p0, %block, {};", launch.grid[0]),
        );
        text.push_str("  @%p0 ret;\n");
        match self.kernel.map(|k| k.op) {
            Some(Op::Matmul(left, _)) => self.product(text, f, f.shapes[left].cols),
            Some(Op::Transpose(input)) => self.transpose(text, f.shapes[input]),
            op => self.linear(text, f, op),
        }
        text.push_str("  ret;\n}\n");
    }

    fn store(&self, text: &mut String, value: &str) {
        let width = self.out.element.bytes();
        line(
            text,
            format_args!("mad.wide.u32 %addr, %pos, {width}, %out;"),
        );
        if matches!(self.dst, Place::Output) {
            let bits = width * 8;
            let (mag, inf, nan) = match self.out.element {
                Element::F32 => (0x7fff_ffff, 0x7f80_0000, CANONICAL_NAN_BITS as u64),
                Element::F64 => (
                    0x7fff_ffff_ffff_ffffu64,
                    0x7ff0_0000_0000_0000u64,
                    CANONICAL_NAN64_BITS,
                ),
            };
            line(text, format_args!("mov.b{bits} %bits, {value};"));
            line(text, format_args!("and.b{bits} %mag, %bits, 0x{mag:x};"));
            line(text, format_args!("setp.gt.u{bits} %p7, %mag, 0x{inf:x};"));
            line(
                text,
                format_args!("selp.b{bits} %bits, 0x{nan:x}, %bits, %p7;"),
            );
            line(text, format_args!("st.global.u{bits} [%addr], %bits;"));
        } else {
            line(
                text,
                format_args!("st.global.{} [%addr], {value};", self.out.element.ptx()),
            );
        }
    }

    fn linear(&self, text: &mut String, f: &Function, op: Option<Op>) {
        let fp = self.out.element.ptx();
        let width = self.out.element.bytes();

        text.push_str("  mad.lo.u32 %pos, %block, 256, %x;\n");
        if !self.out.len().is_multiple_of(256) {
            line(
                text,
                format_args!("setp.ge.u32 %p0, %pos, {};", self.out.len()),
            );
            text.push_str("  @%p0 ret;\n");
        }
        match op {
            None | Some(Op::Relu(_)) => {
                let _ = write!(
                    text,
                    "  mad.wide.u32 %addr, %pos, {width}, %a;\n  ld.global.{fp} %v, [%addr];\n"
                );
                if op.is_some() {
                    relu(text, "%v", self.out.element);
                }
            }
            Some(Op::Binary(bin, a, b)) => {
                let a = f.shapes[a];
                let b = f.shapes[b];
                if [a, b].iter().any(|s| *s != self.out && s.len() != 1) {
                    divmod(text, "%pos", "%row", "%col", self.out.cols);
                }
                load_broadcast(text, a, self.out, "%a", "%u");
                load_broadcast(text, b, self.out, "%b", "%z");
                let ins = match bin {
                    Binary::Add => "add",
                    Binary::Sub => "sub",
                    Binary::Mul => "mul",
                };
                line(text, format_args!("{ins}.rn.{fp} %v, %u, %z;"));
            }
            Some(Op::SumRows(a)) => sum(text, f.shapes[a], true),
            Some(Op::SumCols(a)) => sum(text, f.shapes[a], false),
            _ => unreachable!("tiled tensor stage"),
        }
        self.store(text, "%v");
    }
}

/// Strength-reduce division when the static pitch permits it.
fn divmod(text: &mut String, x: &str, q: &str, r: &str, pitch: usize) {
    if pitch.is_power_of_two() {
        line(
            text,
            format_args!("shr.u32 {q}, {x}, {};", pitch.trailing_zeros()),
        );
        line(text, format_args!("and.b32 {r}, {x}, {};", pitch - 1));
    } else {
        line(text, format_args!("div.u32 {q}, {x}, {pitch};"));
        line(text, format_args!("mul.lo.u32 {r}, {q}, {pitch};"));
        line(text, format_args!("sub.u32 {r}, {x}, {r};"));
    }
}

fn load_broadcast(text: &mut String, shape: Shape, out: Shape, base: &str, dst: &str) {
    let fp = shape.element.ptx();
    let width = shape.element.bytes();

    let index = if shape == out {
        "%pos"
    } else {
        match (shape.rows == 1, shape.cols == 1) {
            (true, true) => {
                line(text, format_args!("ld.global.{fp} {dst}, [{base}];"));
                return;
            }
            (true, false) => "%col",
            (false, true) => "%row",
            (false, false) => "%pos",
        }
    };
    line(
        text,
        format_args!("mad.wide.u32 %addr, {index}, {width}, {base};"),
    );
    line(text, format_args!("ld.global.{fp} {dst}, [%addr];"));
}

fn relu(text: &mut String, value: &str, element: Element) {
    let fp = element.ptx();
    let zero = element.zero();

    line(text, format_args!("setp.le.{fp} %p6, {value}, {zero};"));
    line(text, format_args!("@%p6 mov.{fp} {value}, {zero};"));
}

fn sum(text: &mut String, a: Shape, rows: bool) {
    let fp = a.element.ptx();
    let width = a.element.bytes();
    let zero = a.element.zero();

    let (depth, stride) = if rows {
        let _ = writeln!(text, "  mad.wide.u32 %addr, %pos, {width}, %a;");
        (a.rows, width * a.cols)
    } else {
        line(
            text,
            format_args!("mad.wide.u32 %addr, %pos, {}, %a;", width * a.cols),
        );
        (a.cols, width)
    };
    let _ = write!(text, "  mov.{fp} %v, {zero};\n  .reg .{fp} %term<4>;\n");
    let group = |text: &mut String, n: usize| {
        for i in 0..n {
            line(
                text,
                format_args!("ld.global.{fp} %term{i}, [%addr+{}];", i * stride),
            );
        }
        for i in 0..n {
            line(text, format_args!("add.rn.{fp} %v, %v, %term{i};"));
        }
    };
    if depth >= 4 {
        line(text, format_args!("mov.u32 %idx, {};", depth / 4));
        text.push_str("SUM:\n");
        group(text, 4);
        line(text, format_args!("add.u64 %addr, %addr, {};", stride * 4));
        text.push_str(
            "  sub.u32 %idx, %idx, 1;\n  setp.ne.u32 %p0, %idx, 0;\n  @%p0 bra.uni SUM;\n",
        );
    }
    group(text, depth % 4);
}

impl Stage<'_> {
    // All 256 threads participate even on the last partial tile. The row
    // padding maps strided reads to distinct banks within the warp.
    fn transpose(&self, text: &mut String, input: Shape) {
        let fp = input.element.ptx();
        let width = input.element.bytes();
        let pitch = 33 * width;
        let (m, n) = (input.rows, input.cols);
        text.push_str("  .reg .b64 %sh, %rowptr;\n  .reg .b32 %i, %j;\n");
        text.push_str("  mov.u32 %y, %tid.y;\n  mov.u64 %sh, tile;\n");
        divmod(text, "%block", "%row", "%col", n.div_ceil(32));
        text.push_str("  shl.b32 %row, %row, 5;\n  shl.b32 %col, %col, 5;\n");
        text.push_str("  add.u32 %i, %row, %y;\n  add.u32 %j, %col, %x;\n");
        let _ = write!(text, "  mad.wide.u32 %rowptr, %y, {pitch}, %sh;\n  mad.wide.u32 %rowptr, %x, {width}, %rowptr;\n");
        line(text, format_args!("setp.lt.u32 %p1, %j, {n};"));
        for d in 0..4 {
            if d > 0 {
                text.push_str("  add.u32 %i, %i, 8;\n");
            }
            line(text, format_args!("setp.lt.and.u32 %p2, %i, {m}, %p1;"));
            line(text, format_args!("mad.lo.u32 %idx, %i, {n}, %j;"));
            let _ = write!(
                text,
                "  mad.wide.u32 %addr, %idx, {width}, %a;\n  @%p2 ld.global.{fp} %u, [%addr];\n"
            );
            line(
                text,
                format_args!("@%p2 st.shared.{fp} [%rowptr+{}], %u;", d * 8 * pitch),
            );
        }
        text.push_str("  bar.sync 0;\n");
        text.push_str("  add.u32 %i, %col, %y;\n  add.u32 %j, %row, %x;\n");
        let _ = write!(text, "  mad.wide.u32 %rowptr, %x, {pitch}, %sh;\n  mad.wide.u32 %rowptr, %y, {width}, %rowptr;\n");
        line(text, format_args!("setp.ge.u32 %p1, %j, {m};"));
        text.push_str("  @%p1 ret;\n");
        for d in 0..4 {
            if d > 0 {
                text.push_str("  add.u32 %i, %i, 8;\n");
            }
            line(text, format_args!("setp.ge.u32 %p2, %i, {n};"));
            text.push_str("  @%p2 ret;\n");
            line(
                text,
                format_args!("ld.shared.{fp} %v, [%rowptr+{}];", d * 8 * width),
            );
            line(text, format_args!("mad.lo.u32 %pos, %i, {m}, %j;"));
            self.store(text, "%v");
        }
    }

    fn product(&self, text: &mut String, f: &Function, depth: usize) {
        let fp = self.out.element.ptx();
        let width = self.out.element.bytes();
        let zero = self.out.element.zero();
        let left_row = 16 * width;
        let right_row = 32 * width;
        let left_bytes = 256 * width;
        let (m, n) = (self.out.rows, self.out.cols);
        let k = self.kernel.expect("matrix stage");
        text.push_str("  .reg .b32 %arow, %t, %inner, %k;\n  .reg .b64 %sh, %wa, %wb, %ra, %rb;\n");
        let _ = writeln!(
            text,
            "  .reg .{fp} %l, %r0, %r1, %a0, %a1, %w, %acc0, %acc1;"
        );
        text.push_str("  mov.u32 %y, %tid.y;\n  mov.u64 %sh, tile;\n");
        divmod(text, "%block", "%row", "%col", n.div_ceil(32));
        text.push_str("  shl.b32 %row, %row, 4;\n  mad.lo.u32 %col, %col, 32, %x;\n");
        text.push_str("  shr.u32 %t, %x, 4;\n  mad.lo.u32 %arow, %y, 2, %t;\n");
        text.push_str(
            "  add.u32 %arow, %row, %arow;\n  add.u32 %row, %row, %y;\n  and.b32 %t, %x, 15;\n",
        );
        line(text, format_args!("setp.lt.u32 %p1, %col, {n};"));
        line(text, format_args!("setp.lt.u32 %p2, %arow, {m};"));
        // One unique left slot per lane, two right slots separated by 8 rows.
        let _ = write!(text, "  mad.wide.u32 %wa, %y, {right_row}, %sh;\n  mad.wide.u32 %wa, %x, {width}, %wa;\n  add.u64 %wb, %wa, {left_bytes};\n");
        let _ = write!(text, "  mad.wide.u32 %ra, %y, {left_row}, %sh;\n  mad.wide.u32 %rb, %x, {width}, %sh;\n  add.u64 %rb, %rb, {left_bytes};\n");
        let _ = write!(
            text,
            "  mov.{fp} %acc0, {zero};\n  mov.{fp} %acc1, {zero};\n  mov.u32 %k, 0;\n"
        );
        if depth >= 16 {
            text.push_str("PRODUCT:\n");
            product_tile(text, depth, n, 16, self.out.element);
            if depth >= 32 || !depth.is_multiple_of(16) {
                text.push_str("  add.u32 %k, %k, 16;\n");
            }
            if depth >= 32 {
                line(
                    text,
                    format_args!("setp.lt.u32 %p4, %k, {};", depth / 16 * 16),
                );
                text.push_str("  @%p4 bra.uni PRODUCT;\n");
            }
        }
        if !depth.is_multiple_of(16) {
            product_tile(text, depth, n, depth % 16, self.out.element);
        }
        text.push_str("  @!%p1 ret;\n");
        for d in 0..2 {
            if d > 0 {
                text.push_str("  add.u32 %row, %row, 8;\n");
            }
            line(text, format_args!("setp.ge.u32 %p5, %row, {m};"));
            text.push_str("  @%p5 ret;\n");
            line(text, format_args!("mad.lo.u32 %pos, %row, {n}, %col;"));
            let acc = if d == 0 { "%acc0" } else { "%acc1" };
            if let Some(bias) = k.bias {
                load_broadcast(text, f.shapes[bias], self.out, "%bias", "%u");
                line(text, format_args!("add.rn.{fp} {acc}, {acc}, %u;"));
            }
            if k.activation {
                relu(text, acc, self.out.element);
            }
            self.store(text, acc);
        }
    }
}

fn product_tile(text: &mut String, depth: usize, cols: usize, terms: usize, element: Element) {
    let fp = element.ptx();
    let width = element.bytes();
    let zero = element.zero();
    let half_right = 8 * 32 * width;
    let partial = terms != 16;
    let _ = write!(text, "  add.u32 %inner, %k, %t;\n  mov.{fp} %l, {zero};\n");
    if partial {
        line(
            text,
            format_args!("setp.lt.and.u32 %p3, %inner, {depth}, %p2;"),
        );
    }
    let left = if partial { "%p3" } else { "%p2" };
    line(
        text,
        format_args!("mad.lo.u32 %idx, %arow, {depth}, %inner;"),
    );
    let _ = writeln!(text, "  mad.wide.u32 %addr, %idx, {width}, %a;");
    line(text, format_args!("@{left} ld.global.{fp} %l, [%addr];"));
    text.push_str("  add.u32 %inner, %k, %y;\n");
    for d in 0..2 {
        if d > 0 {
            text.push_str("  add.u32 %inner, %inner, 8;\n");
        }
        if partial {
            line(
                text,
                format_args!("setp.lt.and.u32 %p3, %inner, {depth}, %p1;"),
            );
        }
        let right = if partial { "%p3" } else { "%p1" };
        line(text, format_args!("mov.{fp} %r{d}, {zero};"));
        line(text, format_args!("mad.lo.u32 %idx, %inner, {cols}, %col;"));
        let _ = writeln!(text, "  mad.wide.u32 %addr, %idx, {width}, %b;");
        line(
            text,
            format_args!("@{right} ld.global.{fp} %r{d}, [%addr];"),
        );
    }
    let _ = write!(text, "  st.shared.{fp} [%wa], %l;\n  st.shared.{fp} [%wb], %r0;\n  st.shared.{fp} [%wb+{half_right}], %r1;\n  bar.sync 0;\n");
    // Never pad the reduction with extra arithmetic on zero. Each multiply
    // rounds once and each subsequent add rounds independently.
    for i in 0..terms {
        line(
            text,
            format_args!("ld.shared.{fp} %a0, [%ra+{}];", i * width),
        );
        line(
            text,
            format_args!("ld.shared.{fp} %a1, [%ra+{}];", (8 * 16 + i) * width),
        );
        line(
            text,
            format_args!("ld.shared.{fp} %w, [%rb+{}];", i * 32 * width),
        );
        let _ = write!(
            text,
            "  mul.rn.{fp} %a0, %a0, %w;\n  mul.rn.{fp} %a1, %a1, %w;\n"
        );
        let _ = write!(
            text,
            "  add.rn.{fp} %acc0, %acc0, %a0;\n  add.rn.{fp} %acc1, %acc1, %a1;\n"
        );
    }
    text.push_str("  bar.sync 0;\n");
}

#[cfg(test)]
mod tests {
    use super::*;

    fn method(source: &str) -> Function {
        crate::tensor::parse(&[("ptx.sator", source)])
            .unwrap()
            .functions
            .remove(0)
    }

    fn dense(m: usize, k: usize, n: usize) -> Function {
        method(&format!(
            "def layer(x:Tensor(F32,{m},{k}), w:Tensor(F32,{k},{n}), b:Tensor(F32,1,{n})):Tensor(F32,{m},{n})\n\
               product = matmul(x,w)\n\
               relu(add(product,b))\nend"
        ))
    }

    #[test]
    fn fused_product_has_one_launch_and_strict_epilogue() {
        let f = dense(129, 131, 137);
        assert_eq!(f.workspace_len(), 0);
        assert_eq!(
            f.ptx_launches().unwrap(),
            [PtxLaunch {
                name: "st_tensor_layer".into(),
                grid: [45, 1, 1],
                block: [32, 8, 1],
                static_shared_bytes: 3072,
            }]
        );
        let text = f.emit_ptx().unwrap();
        assert!(text.contains(".visible .entry st_tensor_layer("));
        assert!(text.contains(".reqntid 32, 8, 1"));
        assert!(text.contains(".shared .align 16 .b8 tile[3072]"));
        assert_eq!(text.matches(".param .u64").count(), 4);
        assert_eq!(text.matches("bar.sync 0;").count(), 4);
        assert_eq!(text.matches("mul.rn.f32").count(), 2 * (16 + 3));
        assert!(text.contains("setp.lt.u32 %p4, %k, 128;"));
        assert!(text.contains("setp.lt.and.u32 %p3, %inner, 131, %p2;"));
        assert!(!text.contains("fma.") && !text.contains("mad.rn.f32") && !text.contains(".ftz"));
        let epilogue = text.rsplit_once("bar.sync 0;").unwrap().1;
        for i in 0..2 {
            assert!(epilogue.contains(&format!(
                "add.rn.f32 %acc{i}, %acc{i}, %u;\n  setp.le.f32 %p6, %acc{i}, 0f00000000;"
            )));
        }
        assert_eq!(epilogue.matches("0x7fc00000").count(), 2);
    }

    #[test]
    fn products_only_visit_live_inner_terms() {
        for depth in [1, 15, 16, 17, 31, 32, 33, 63, 64] {
            let f = dense(17, depth, 33);
            let text = f.emit_ptx().unwrap();
            let full = usize::from(depth >= 16);
            let tail = depth % 16;
            assert_eq!(text.matches("mul.rn.f32").count(), 2 * (full * 16 + tail));
            assert_eq!(
                text.matches("bar.sync 0;").count(),
                2 * (full + usize::from(tail != 0))
            );
            assert_eq!(text.contains("bra.uni PRODUCT;"), depth >= 32);
            assert_eq!(text.contains("add.u32 %k, %k, 16;"), depth > 16);
            assert_eq!(text.contains("setp.lt.and.u32 %p3, %inner,"), tail != 0);
        }
    }

    const MIXED: &str = "def mixed(a:Tensor(F32,2,1), b:Tensor(F32,1,3)):Tensor(F32,1,1)
      mass = mul(a,b)
      sum_cols(sum_rows(transpose(mass)))
    end";

    #[test]
    fn workspace_and_entry_abi_agree_across_stages() {
        let f = method(MIXED);
        assert_eq!(f.workspace_len(), 14);
        let launches = f.ptx_launches().unwrap();
        let text = f.emit_ptx().unwrap();
        let entries: Vec<_> = text.split(".visible .entry ").skip(1).collect();
        assert_eq!(launches.len(), 4);
        assert_eq!(entries.len(), 4);
        for (i, launch) in launches.iter().enumerate() {
            let transpose = i == 1;
            let suffix = if i < 3 {
                format!("_{i}")
            } else {
                String::new()
            };
            assert_eq!(launch.name, format!("st_tensor_mixed{suffix}"));
            assert_eq!(
                launch.block,
                if transpose { [32, 8, 1] } else { [256, 1, 1] }
            );
            assert_eq!(launch.grid, [1, 1, 1]);
            assert_eq!(launch.static_shared_bytes, if transpose { 4224 } else { 0 });
            assert!(entries[i].starts_with(&format!(
                "{}(\n  .param .u64 arg0,\n  .param .u64 arg1,\n  .param .u64 dst,\n  .param .u64 scratch\n)",
                launch.name
            )));
            assert_eq!(entries[i].contains("0x7fc00000"), i == 3);
        }
        assert!(entries[0].contains("mad.wide.u32 %addr, %row, 4, %a;"));
        assert!(entries[0].contains("mad.wide.u32 %addr, %col, 4, %b;"));
        assert!(entries[1].contains("tile[4224]"));
        assert!(entries[1].contains("add.u64 %out, %out, 24;"));
        assert!(entries[2].contains("add.u64 %a, %a, 24;"));
        assert!(entries[2].contains("add.u64 %out, %out, 48;"));
        assert!(entries[3].contains("add.u64 %a, %a, 48;"));
    }

    #[test]
    fn identity_uses_selected_input_and_normalizes() {
        let f = method("def id(a:Tensor(F32,1,1), x:Tensor(F32,1,257)):Tensor(F32,1,257)\n x\nend");
        assert_eq!(f.kernel_count(), 0);
        let launches = f.ptx_launches().unwrap();
        assert_eq!(launches.len(), 1);
        assert_eq!(launches[0].grid, [2, 1, 1]);
        let text = f.emit_ptx().unwrap();
        assert!(text.contains("ld.param.u64 %a, [arg1];"));
        assert!(text.contains("setp.ge.u32 %p0, %pos, 257;"));
        assert!(text.contains("selp.b32 %bits, 0x7fc00000"));
        assert!(!text.contains("scratch"));
    }

    #[test]
    fn equal_shapes_with_singleton_axis_still_use_linear_address() {
        for (m, n) in [(1, 17), (17, 1), (17, 17)] {
            let ty = format!("Tensor(F32,{m},{n})");
            let text = method(&format!(
                "def diff(x:{ty},b:Tensor(F32,1,1)):{ty}\n sub(x,b)\nend"
            ))
            .emit_ptx()
            .unwrap();
            assert!(text.contains("mad.wide.u32 %addr, %pos, 4, %a;"));
            assert!(text.contains("ld.global.f32 %z, [%b];"));
            assert!(text.contains("sub.rn.f32"));
        }
    }

    #[test]
    fn bounded_launch_dimensions_and_pointers() {
        const LIMIT: usize = 1 << 24;
        assert_eq!(
            dense(LIMIT, 1, 1).ptx_launches().unwrap()[0].grid,
            [1 << 20, 1, 1]
        );
        assert_eq!(
            dense(1, 1, LIMIT).ptx_launches().unwrap()[0].grid,
            [1 << 19, 1, 1]
        );
        let mut id = method("def id(x:Tensor(F32,1,1)):Tensor(F32,1,1)\nx\nend");
        id.inputs.resize(511, id.inputs[0].clone());
        id.shapes.resize(511, id.shapes[0]);
        assert_eq!(id.emit_ptx().unwrap().matches(".param .u64").count(), 512);
        id.inputs.push(id.inputs[0].clone());
        id.shapes.push(id.shapes[0]);
        assert!(id.emit_ptx().unwrap_err().contains("4096"));
    }

    #[test]
    fn invalid_internal_schedules_fail_before_emission() {
        let mut f = method(MIXED);
        f.kernels[1].offset = Some(0);
        assert!(f.emit_ptx().unwrap_err().contains("offset"));
        let mut f = method(MIXED);
        f.kernels[0].op = Op::SumRows(usize::MAX);
        assert!(f.ptx_launches().unwrap_err().contains("operand"));
        let mut f = dense(3, 2, 5);
        f.shapes[0].rows = 0;
        assert!(f.emit_ptx().unwrap_err().contains("shape"));
        let mut f = method(MIXED);
        f.name = "bad\n.entry x".into();
        assert!(f.emit_ptx().unwrap_err().contains("symbol"));
    }
}
