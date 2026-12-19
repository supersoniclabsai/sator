//! Direct lowering of checked parallel workers to PTX 7.0.
//! Bounds and publication model in proof/{WorkerPtx,KernelCuda,DeviceFlow}.lean.
use super::{
    array, bounded, dimensions, fields, plan, Expr, Module, Node, Result, Size, Stmt, Ty,
    PRIVATE_WORDS,
};
use std::collections::HashMap;
use std::fmt::{Display, Write};

mod arithmetic;
mod compact;
mod control;
mod double;
mod memory;
mod signed;
#[cfg(test)]
mod tests;
mod updates;
mod wide;

type Words = Vec<String>;

// Input buffers are read-only global memory. Workers with external storage
// use generic private addresses to support swaps between state spaces.
#[derive(Clone)]
struct View {
    ptr: String,
    len: String,
    step: String,
    field: String,
    columns: Option<String>,
    private: bool,
    packing: compact::Packing,
}

#[derive(Clone)]
enum Value {
    Data(Words),
    Slice(View),
}

impl Value {
    fn data(self) -> Result<Words> {
        match self {
            Self::Data(v) => Ok(v),
            _ => Err("expected a PTX register value".into()),
        }
    }

    fn slice(self) -> Result<View> {
        match self {
            Self::Slice(v) => Ok(v),
            _ => Err("expected a PTX buffer".into()),
        }
    }

    fn scalar(self) -> Result<String> {
        let mut v = self.data()?;
        if v.len() != 1 {
            return Err("expected one PTX register".into());
        }
        Ok(v.remove(0))
    }
}

#[derive(Default)]
struct Frame {
    locals: HashMap<String, (Value, usize)>,
    scope: Vec<String>,
    depth: usize,
    done: usize,
    result: Words,
    row: Option<usize>,
    loops: Option<(usize, usize)>,
}

#[derive(Default)]
struct Registers {
    r: usize,
    d: usize,
    p: usize,
    label: usize,
}

impl Registers {
    fn word(&mut self) -> String {
        self.r += 1;
        format!("%r{}", self.r)
    }
    fn wide(&mut self) -> String {
        self.d += 1;
        format!("%d{}", self.d)
    }
    fn pred(&mut self) -> String {
        self.p += 1;
        format!("%p{}", self.p)
    }
    fn label(&mut self) -> usize {
        self.label += 1;
        self.label
    }
}

struct Emitter<'m> {
    module: &'m Module,
    plan: &'m plan::Plan,
    id: usize,
    params: Words,
    body: String,
    registers: Registers,
    frame: Frame,
    top: usize,
    peak: usize,
    pool: usize,
    calls: usize,
    nesting: usize,
    depth: usize,
    compaction: compact::Analysis,
    checks_dimensions: bool,
}

impl Module {
    /// For each parallel worker emit one numeric entry, with the captures
    /// described in research/worker-ptx.md. Includes the modular reducer.
    /// No CUDA C++ source compiler is invoked.
    pub fn ptx(&self, entry: &str) -> Result<String> {
        let id = self.gpu_entry(entry)?;
        self.device_trees().ptx_lowered(id)
    }

    fn ptx_lowered(&self, id: usize) -> Result<String> {
        let plan = plan::build(self, id)?;
        let mut text = String::from(".version 7.0\n.target sm_70\n.address_size 64\n");
        // Only re-emit workers with provably compact private buffers. Keep
        // the checked ordinary module as a fallback for all resource limits.
        let mut optimized = String::new();
        let mut cursor = 0;
        for &id in &plan.workers {
            let start = text.len();
            let layout = Emitter::new(self, &plan, id).emit(&mut text)?;
            bounded(&text)?;
            if let Some(layout) = layout {
                let mut worker = Emitter::new(self, &plan, id);
                worker.compaction = compact::Analysis::using(layout);
                let mut replacement = String::new();
                if worker.emit(&mut replacement).is_ok()
                    && optimized.len() + (start - cursor) + replacement.len() <= super::SOURCE_LIMIT
                {
                    optimized.push_str(&text[cursor..start]);
                    optimized.push_str(&replacement);
                    cursor = text.len();
                }
            }
        }
        text.push_str(include_str!("ptx/reduce.ptx"));
        if self.has_u64 {
            text.push_str(include_str!("ptx/reduce64.ptx"));
        }
        bounded(&text)?;
        if cursor != 0 && optimized.len() + (text.len() - cursor) <= super::SOURCE_LIMIT {
            optimized.push_str(&text[cursor..]);
            return Ok(optimized);
        }
        Ok(text)
    }
}

impl<'m> Emitter<'m> {
    fn new(module: &'m Module, plan: &'m plan::Plan, id: usize) -> Self {
        Self {
            module,
            plan,
            id,
            params: vec![
                ".param .u32 count".into(),
                ".param .u64 output".into(),
                ".param .u64 status".into(),
            ],
            body: String::new(),
            registers: Registers::default(),
            frame: Frame::default(),
            top: 0,
            peak: 0,
            pool: 0,
            calls: 0,
            nesting: 0,
            depth: 0,
            compaction: compact::Analysis::default(),
            checks_dimensions: false,
        }
    }

    fn line(&mut self, line: impl Display) -> Result<()> {
        let _ = writeln!(self.body, "  {line}");
        bounded(&self.body)
    }

    fn word(&mut self, op: &str, args: impl Display) -> Result<String> {
        let dst = self.registers.word();
        self.line(format_args!("{op} {dst}, {args};"))?;
        Ok(dst)
    }

    fn wide(&mut self, op: &str, args: impl Display) -> Result<String> {
        let dst = self.registers.wide();
        self.line(format_args!("{op} {dst}, {args};"))?;
        Ok(dst)
    }

    fn pred(&mut self, op: &str, args: impl Display) -> Result<String> {
        let dst = self.registers.pred();
        self.line(format_args!("setp.{op} {dst}, {args};"))?;
        Ok(dst)
    }

    fn parameter(&mut self, wide: bool) -> Result<String> {
        let name = format!("arg{}", self.params.len() - 3);
        let ty = if wide { "u64" } else { "u32" };
        self.params.push(format!(".param .{ty} {name}"));
        if wide {
            self.wide("ld.param.u64", format_args!("[{name}]"))
        } else {
            self.word("ld.param.u32", format_args!("[{name}]"))
        }
    }

    fn emit(mut self, out: &mut String) -> Result<Option<compact::Layout>> {
        let id = self.id;
        let f = &self.module.functions[id];
        let storage = &self.plan.storage[id];
        self.body.push_str(PROLOGUE);
        let mut captures = vec![Value::Data(vec!["%lane".into()])];
        for (_, ty) in &f.params[1..] {
            captures.push(if let Some(t) = array(ty) {
                Value::Slice(self.capture(t)?)
            } else {
                let mut values = Vec::with_capacity(fields(ty)?);
                self.capture_value(ty, &mut values)?;
                Value::Data(values)
            });
        }
        let result = self.invoke(id, captures)?.data()?;
        if self.pool != storage.external.len() {
            return Err("invalid external workspace count".into());
        }
        if storage.row.is_none() {
            self.write_outputs(&result, &f.ret)?;
        }

        // The ptxas argument area is aligned by scalar width.
        let mut bytes = 0usize;
        for param in &self.params {
            let width = if param.starts_with(".param .u64") {
                8
            } else {
                4
            };
            bytes = bytes.next_multiple_of(width) + width;
        }
        if bytes > 4096 {
            return Err("GPU kernel arguments exceed 4096 bytes".into());
        }
        let r = &self.registers;
        if r.r + r.d + r.p > 65535 {
            return Err("GPU kernel exceeds the virtual register budget".into());
        }
        let _ = writeln!(
            out,
            "\n// Worker {id} for {}, grid ceil(count/128),1,1",
            f.name
        );
        let _ = writeln!(
            out,
            ".visible .entry st_worker_{id}(\n  {}\n)\n.reqntid 128, 1, 1\n{{",
            self.params.join(",\n  ")
        );
        let _ = writeln!(
            out,
            "  .reg .b32 %r<{}>;\n  .reg .b64 %d<{}>;\n  .reg .pred %p<{}>;",
            r.r + 1,
            r.d + 1,
            r.p + 1
        );
        if self.peak != 0 {
            let _ = writeln!(
                out,
                "  .local .align 16 .b8 private_memory[{}];",
                self.peak * 4
            );
        }
        let groups = self.compaction.shared_groups();
        if groups != 0 {
            let _ = writeln!(
                out,
                "  .shared .align 16 .b32 packed_bits[{}];",
                groups * 128
            );
        }
        out.push_str(&self.body);
        out.push_str(EPILOGUE);
        if self.checks_dimensions {
            out.push_str("DIMENSION_OVERFLOW:\n  red.global.max.u32 [%status], 3;\n  ret;\n");
        }
        out.push_str("}\n");
        self.compaction.finish()
    }
}

const PROLOGUE: &str = "\
  .reg .u32 %lane, %n, %block, %thread_id;
  .reg .u64 %pos, %count, %out, %status;
  .reg .pred %skip;
  ld.param.u32 %n, [count];
  mov.u32 %block, %ctaid.x;
  mov.u32 %thread_id, %tid.x;
  cvt.u64.u32 %pos, %thread_id;
  mad.wide.u32 %pos, %block, 128, %pos;
  cvt.u64.u32 %count, %n;
  setp.ge.u64 %skip, %pos, %count;
  @%skip ret;
  cvt.u32.u64 %lane, %pos;
  ld.param.u64 %status, [status];
  ld.param.u64 %out, [output];
";

const EPILOGUE: &str = "\
  ret;
INVALID_INDEX:
  red.global.max.u32 [%status], 1;
  ret;
ZERO_DIVISOR:
  red.global.max.u32 [%status], 2;
  ret;
";
