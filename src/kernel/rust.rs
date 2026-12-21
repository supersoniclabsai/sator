//! Native loop emission from the checked tree. Widths are explicit even if
//! the selected host compiler has debug overflow checks enabled.
use super::dependent::{Bound, Size};
use super::{Expr, Function, Module, Node, Result, Stmt, Ty};
use std::cell::OnceCell;
use std::fmt::Write;

mod bounds;
mod dispatch;
mod lanes;
mod tiles;

#[cfg(test)]
mod dispatch_tests;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod thread_tests;

fn ty(t: &Ty) -> String {
    match t {
        Ty::File => "&std::sync::Mutex<std::fs::File>".into(),
        Ty::U8 => "u8".into(),
        Ty::Bool => "bool".into(),
        Ty::U32 => "u32".into(),
        Ty::U64 => "u64".into(),
        Ty::I32 => "i32".into(),
        Ty::I64 => "i64".into(),
        Ty::Nat => "Nat".into(),
        Ty::F32 => "f32".into(),
        Ty::F64 => "f64".into(),
        Ty::Unit => "()".into(),
        Ty::Tuple(ts) => format!("({})", ts.iter().map(ty).collect::<Vec<_>>().join(",")),
        Ty::Array(elem) => format!("Vec<{}>", ty(elem)),
        Ty::Mut(elem) => format!("&mut [{}]", ty(elem)),
    }
}

fn parameter(t: &Ty) -> String {
    match t {
        Ty::Array(elem) => format!("&[{}]", ty(elem)),
        _ => ty(t),
    }
}

// Dimensions check every intermediate result, including both operands of
// a product by zero. Roots refer to already evaluated word arguments.
fn dimension(size: &Size, cli: Option<&Function>) -> Result<String> {
    match size {
        Size::Literal(n) => Ok(format!("{n}u32")),
        Size::Parameter(k) => match cli {
            None => Ok(format!("v_{k}")),
            Some(entry) => {
                let i = entry
                    .params
                    .iter()
                    .position(|(name, _)| name == k)
                    .ok_or("invalid size parameter")?;
                Ok(format!("a{i}"))
            }
        },
        Size::Length(k) => match cli {
            None => Ok(format!(
                "u32::try_from(v_{k}.len()).expect(\"dimension overflow\")"
            )),
            Some(entry) => {
                let i = entry
                    .params
                    .iter()
                    .position(|(name, _)| name == k)
                    .ok_or("invalid entry bound")?;
                Ok(format!(
                    "u32::try_from(a{i}.len()).map_err(|_| \"dimension overflow\")?"
                ))
            }
        },
        Size::Add(a, b) | Size::Mul(a, b) => {
            let op = if matches!(size, Size::Add(..)) {
                "checked_add"
            } else {
                "checked_mul"
            };
            let left = dimension(a, cli)?;
            let right = dimension(b, cli)?;
            let check = if cli.is_some() {
                "ok_or(\"dimension overflow\")?"
            } else {
                "expect(\"dimension overflow\")"
            };
            Ok(format!("({left}).{op}({right}).{check}"))
        }
    }
}

fn preflight(out: &mut String, f: &Function) -> Result<()> {
    for bound in f.signature.params.iter().chain([&f.signature.result]) {
        if let Some(Bound::Dimension(size @ (Size::Add(..) | Size::Mul(..)))) = bound {
            let _ = writeln!(out, "let _ = {};", dimension(size, None)?);
            if out.len() > 16 * 1024 * 1024 {
                return Err("kernel source exceeds 16 MiB".into());
            }
        }
    }
    Ok(())
}

fn binary(op: &str, a: &Expr, x: String, y: String) -> String {
    if a.ty == Ty::Nat && matches!(op, "/" | "%") {
        let method = if op == "/" {
            "checked_div"
        } else {
            "checked_rem"
        };
        return format!("({x}).{method}(&({y})).expect(\"zero divisor\")");
    }
    if matches!(a.ty, Ty::U32 | Ty::U64 | Ty::I32 | Ty::I64) {
        if a.ty != Ty::U32 && matches!(op, "<<" | ">>") {
            let method = if op == "<<" {
                "wrapping_shl"
            } else {
                "wrapping_shr"
            };
            return format!("({x}).{method}(({y}) as u32)");
        }
        let method = match op {
            "+" => Some("wrapping_add"),
            "-" => Some("wrapping_sub"),
            "*" => Some("wrapping_mul"),
            "<<" => Some("wrapping_shl"),
            ">>" => Some("wrapping_shr"),
            "/" if a.ty.signed() => Some("wrapping_div"),
            "%" if a.ty.signed() => Some("wrapping_rem"),
            "/" => return format!("({x}).checked_div({y}).expect(\"zero divisor\")"),
            "%" => return format!("({x}).checked_rem({y}).expect(\"zero divisor\")"),
            _ => None,
        };
        if let Some(m) = method {
            return format!("({x}).{m}({y})");
        }
    }
    format!("({x} {op} {y})")
}

fn builtin(name: &str, t: &Ty, args: &[String]) -> String {
    match (name, args) {
        ("File.read_at", [f, off, n]) => format!("read_window({f}, u64::from({off}), {n})"),
        ("U8" | "U32" | "F32" | "U64" | "F64" | "I32" | "I64", [v]) => {
            format!("(({v}) as {})", ty(t))
        }
        ("bits64", [v]) => format!("bits64({v})"),
        ("as_double", [v]) => format!("f64::from_bits({v})"),
        ("pack", _) => format!("({})", args.join(",")),
        ("len", [v]) => format!("(({v}).len() as u32)"),
        ("buffer", [count, init]) => format!("({{ let n = {count}; vec![{init}; n as usize] }})"),
        ("double", [v]) => format!("({v} as f64)"),
        ("as_double", [lo, hi]) => format!("f64::from_bits(({lo} as u64) | (({hi} as u64) << 32))"),
        ("bits_lo", [v]) => format!("(bits64({v}) as u32)"),
        ("bits_hi", [v]) => format!("((bits64({v}) >> 32) as u32)"),
        ("float", [v]) => format!("({v} as f32)"),
        ("word", [v]) => format!("({v} as u32)"),
        ("bits", [v]) => format!("bits({v})"),
        ("as_float", [v]) => format!("f32::from_bits({v})"),
        ("abs", [v]) if t.signed() => format!("({v}).wrapping_abs()"),
        ("abs" | "sqrt" | "exp" | "log2", [v]) => format!("({v}).{name}()"),
        ("min" | "max", [x, y]) if matches!(t, Ty::F32 | Ty::F64) => format!("{name}imum({x},{y})"),
        ("min" | "max", [x, y]) => format!("std::cmp::{name}({x},{y})"),
        ("select", [c, y, n]) => format!("(if {c} {{ {y} }} else {{ {n} }})"),
        _ => unreachable!("checked intrinsic"),
    }
}

// The checker already prevents an array argument from escaping a call.
// Keep one direct loop-local word map, excluding any path that could
// change its owner or bypass the final move into the slot. See KernelReuse.
fn reusable_map(body: &[Stmt]) -> Option<&str> {
    fn stable(stmts: &[Stmt], local: &str) -> bool {
        stmts.iter().all(|s| match s {
            Stmt::Return(_) | Stmt::Break | Stmt::Continue => false,
            Stmt::Swap(a, b) => a != local && b != local,
            Stmt::Assign(lhs, _) => !matches!(&lhs.kind, Node::Var(v) if v == local),
            Stmt::If(_, yes, no) => stable(yes, local) && stable(no, local),
            Stmt::While(_, inner) | Stmt::For(_, _, _, inner) => stable(inner, local),
            Stmt::Eval(_) | Stmt::Let(..) => true,
        })
    }
    let local = body.iter().find_map(|s| {
        let Stmt::Let(name, value) = s else {
            return None;
        };
        let Node::Parallel { sum: false, .. } = &value.kind else {
            return None;
        };
        matches!(&value.ty, Ty::Array(t) if **t == Ty::U32).then_some(name.as_str())
    })?;
    stable(body, local).then_some(local)
}

struct Emitter<'a> {
    owner: Option<usize>,
    module: &'a Module,
    modes: &'a [OnceCell<lanes::Mode>],
    readers: &'a [bool],
    lane: Option<u8>,
    packed: bool,
}

impl Emitter<'_> {
    fn binding(&self, name: &str) -> String {
        match self.lane {
            None => format!("v_{name}"),
            Some(k) => format!("w{k}_{name}"),
        }
    }

    fn argument(&self, a: &Expr, param: &Ty) -> String {
        let v = self.expr(a);
        match param {
            Ty::Mut(_) => format!("&mut ({v})[..]"),
            Ty::Array(_) => format!("&({v})[..]"),
            _ => v,
        }
    }
    fn expr(&self, e: &Expr) -> String {
        self.initializer(e, false)
    }

    fn initializer(&self, e: &Expr, reuse: bool) -> String {
        if let Some(id) = self.owner {
            if let Some((a, b)) = super::recursive::siblings(e, id, &self.module.functions[id]) {
                let left = self.expr(a);
                let right = self.expr(b);
                let op = match &e.kind {
                    Node::Binary(op, _, _) => binary(op, a, "st_l".into(), "st_r".into()),
                    Node::Builtin(op, _) => builtin(op, &e.ty, &["st_l".into(), "st_r".into()]),
                    _ => unreachable!(),
                };
                // Direct calls at the cutoff keep the serial stack small.
                return format!("({{ let (st_l,st_r) = if branch_budget() > 1 {{ fork_join(|| {left}, || {right}) }} else {{ ({left},{right}) }}; {op} }})");
            }
        }
        match &e.kind {
            Node::Word(w) if e.ty == Ty::I32 => format!("({w}u32 as i32)"),
            Node::WideWord(w) if e.ty == Ty::I64 => format!("({w}u64 as i64)"),
            Node::Word(w) if e.ty == Ty::Nat => format!("Nat::from({w}u32)"),
            Node::WideWord(w) if e.ty == Ty::Nat => format!("Nat::from({w}u64)"),
            Node::BigNat(digits) => {
                format!("\"{digits}\".parse::<Nat>().expect(\"natural literal\")")
            }
            Node::Word(w) => format!("{w}u32"),
            Node::WideWord(w) => format!("{w}u64"),
            Node::Double(f) => format!("f64::from_bits({}u64)", f.to_bits()),
            Node::Float(f) => format!("f32::from_bits({}u32)", f.to_bits()),
            Node::Bool(b) => b.to_string(),
            Node::Var(v) if e.ty.owned_value() => format!("{}.clone()", self.binding(v)),
            Node::Var(v) => self.binding(v),
            Node::Index(a, i) => {
                let mut v = format!("({})[({}) as usize]", self.expr(a), self.expr(i));
                if e.ty.owned_value() {
                    v.push_str(".clone()");
                }
                v
            }
            Node::Field(t, k) => format!("({}).{k}", self.expr(t)),
            Node::Unary(op, a) => {
                let x = self.expr(a);
                match op.as_str() {
                    "-" if matches!(a.ty, Ty::U32 | Ty::U64 | Ty::I32 | Ty::I64) => {
                        format!("({x}).wrapping_neg()")
                    }
                    "-" => format!("(-{x})"),
                    "!" | "~" => format!("(!{x})"),
                    _ => unreachable!("checked unary op"),
                }
            }
            Node::Binary(op, a, b) => binary(op, a, self.expr(a), self.expr(b)),
            Node::Builtin(name, args) if name == "Nat" => {
                let v = self.expr(&args[0]);
                match args[0].ty {
                    Ty::Nat => v,
                    Ty::I32 | Ty::I64 => {
                        format!("Nat::from(u64::try_from({v}).expect(\"negative Nat conversion\"))")
                    }
                    _ => format!("Nat::from({v})"),
                }
            }
            Node::Builtin(name, args) if args.len() == 1 && args[0].ty == Ty::Nat => {
                let value = self.expr(&args[0]);
                let width = match name.as_str() {
                    "I32" | "U32" => "u32",
                    "I64" | "U64" => "u64",
                    _ => unreachable!("checked natural conversion"),
                };
                let word =
                    format!("({value}).to_{width}().expect(\"Nat conversion out of range\")");
                if e.ty.signed() {
                    format!(
                        "{}::try_from({word}).expect(\"Nat conversion out of range\")",
                        ty(&e.ty)
                    )
                } else {
                    word
                }
            }
            Node::Builtin(name, args) => builtin(
                name,
                &e.ty,
                &args.iter().map(|v| self.expr(v)).collect::<Vec<_>>(),
            ),
            Node::Call(f, args) => {
                let params = &self.module.functions[*f].params;
                let values = args
                    .iter()
                    .zip(params)
                    .map(|(v, (_, t))| self.argument(v, t))
                    .collect::<Vec<_>>()
                    .join(",");
                if self.packed {
                    format!("st_helper{f}({values})")
                } else {
                    format!("f{f}({values})")
                }
            }
            Node::Parallel {
                sum,
                count,
                worker,
                args,
            } => {
                let mut text = format!("({{ let n = {}; ", self.expr(count));
                let mut inputs = String::from("i");
                for (j, arg) in args.iter().enumerate() {
                    let t = &self.module.functions[*worker].params[j + 1].1;
                    let _ = write!(text, "let p{j} = {}; ", self.argument(arg, t));
                    let _ = write!(inputs, ",p{j}");
                    if t.owned_value() {
                        inputs.push_str(".clone()");
                    }
                }
                let mode =
                    self.modes[*worker].get_or_init(|| lanes::classify(self.module, *worker));
                let call = format!("|i| f{worker}({inputs})");
                if !sum && !reuse && matches!(mode, lanes::Mode::Packed { .. }) {
                    let _ = write!(text, "map4(n,{call},|i| st_lanes{worker}({inputs})) }})");
                    return text;
                }
                let cheap = matches!(mode, lanes::Mode::Cheap);
                if *sum && e.ty.signed() {
                    let (name, unsigned) = if e.ty == Ty::I64 {
                        ("sum64", "u64")
                    } else {
                        ("sum", "u32")
                    };
                    let _ = write!(
                        text,
                        "{name}(n,{cheap},{call} as {unsigned}) as {} }})",
                        ty(&e.ty)
                    );
                    return text;
                }
                let dispatch = if *sum && e.ty == Ty::Nat {
                    "sum_nat"
                } else if *sum && e.ty == Ty::U64 {
                    "sum64"
                } else if *sum {
                    "sum"
                } else if reuse {
                    "st_slot.fill"
                } else {
                    "map"
                };
                let _ = write!(text, "{dispatch}(n,{cheap},{call}) }})");
                text
            }
        }
    }

    // Evaluate the RHS, then each index, before the exclusive borrow. A
    // shared probe checks each intermediate row before the next expression.
    // KernelHir.Index.delayed_write justifies replaying the saved path.
    fn assign(&self, out: &mut String, target: &Expr, value: &Expr) -> Result<()> {
        let mut root = target;
        let mut path = Vec::new();
        while let Node::Index(base, index) = &root.kind {
            path.push(index);
            root = base;
        }
        let Node::Var(name) = &root.kind else {
            return Err("invalid kernel assignment target".into());
        };
        if path.is_empty() {
            let _ = writeln!(out, "{} = {};", self.binding(name), self.expr(value));
            return Ok(());
        }
        let _ = write!(out, "{{ let st_value = {}; ", self.expr(value));
        let mut place = format!("v_{name}");
        for (depth, index) in path.iter().enumerate().rev() {
            let _ = write!(out, "let st_i{depth} = ({}) as usize; ", self.expr(index));
            let _ = write!(place, "[st_i{depth}]");
            if depth != 0 {
                let _ = write!(out, "let _ = &{place}; ");
            }
        }
        let _ = writeln!(out, "{place} = st_value; }}");
        Ok(())
    }

    fn emit_loop(&self, out: &mut String, header: &str, body: &[Stmt]) -> Result<()> {
        let slot = reusable_map(body);
        if slot.is_some() {
            out.push_str("{ let mut st_slot = MapSlot::default();\n");
        }
        let _ = writeln!(out, "{header} {{");
        self.block(out, body, slot)?;
        if let Some(local) = slot {
            let _ = writeln!(out, "st_slot.save(v_{local});\n}}");
        }
        out.push_str("}\n");
        Ok(())
    }

    fn block(&self, out: &mut String, stmts: &[Stmt], slot: Option<&str>) -> Result<()> {
        let uses = OnceCell::new();
        let mut at = 0;
        while let Some(s) = stmts.get(at) {
            if self.tile_pair(out, stmts, at, slot, &uses) {
                at += 2;
                if out.len() > 16 * 1024 * 1024 {
                    return Err("kernel source exceeds 16 MiB".into());
                }
                continue;
            }
            at += 1;
            match s {
                Stmt::Let(v, e) => {
                    let init = self.initializer(e, slot == Some(v.as_str()));
                    let _ = writeln!(out, "let mut {} = {init};", self.binding(v));
                }
                Stmt::Assign(a, b) => self.assign(out, a, b)?,
                Stmt::Eval(e) => {
                    let _ = writeln!(out, "{};", self.expr(e));
                }
                Stmt::Return(Some(e)) => {
                    let _ = writeln!(out, "return {};", self.expr(e));
                }
                Stmt::Return(None) => out.push_str("return;\n"),
                Stmt::If(c, y, n) => {
                    let _ = writeln!(out, "if {} {{", self.expr(c));
                    self.block(out, y, None)?;
                    if !n.is_empty() {
                        out.push_str("} else {\n");
                        self.block(out, n, None)?;
                    }
                    out.push_str("}\n");
                }
                Stmt::While(c, body) => {
                    let attr = if matches!(c.kind, Node::Bool(true)) {
                        "#[allow(while_true)]\n"
                    } else {
                        ""
                    };
                    self.emit_loop(out, &format!("{attr}while {}", self.expr(c)), body)?;
                }
                Stmt::For(v, a, b, body) => {
                    if !self.row_sweep(out, v, a, b, body)? {
                        let header = format!("for v_{v} in ({})..({})", self.expr(a), self.expr(b));
                        self.emit_loop(out, &header, body)?;
                    }
                }
                Stmt::Break => out.push_str("break;\n"),
                Stmt::Continue => out.push_str("continue;\n"),
                Stmt::Swap(x, y) => {
                    let _ = writeln!(out, "std::mem::swap(&mut v_{x},&mut v_{y});");
                }
            }
            if out.len() > 16 * 1024 * 1024 {
                return Err("kernel source exceeds 16 MiB".into());
            }
        }
        Ok(())
    }
}

impl Module {
    /// Emit a standalone Rust translation unit for the native host.
    pub fn rust(&self, entry: &str) -> Result<String> {
        self.translation(entry, true)
    }

    pub(crate) fn word_output(&self, entry: &str) -> Result<bool> {
        Ok(word_array(&self.functions[self.entry(entry)?].ret))
    }

    /// Build-time ABI of the bundled SATOR sources. These exports receive
    /// words directly. The translated program is private to its Rust module.
    #[allow(dead_code)] // used by the Cargo build script
    pub(crate) fn compiler_library(&self) -> Result<String> {
        let mut out = self.translation("compile", false)?;
        let array = Ty::Array(Box::new(Ty::U32));
        for name in ["kernel_wasm", "scalar_wasm", "compile"] {
            let id = self.entry(name)?;
            let f = &self.functions[id];
            if f.params.len() != 1
                || f.params[0].1 != array
                || f.ret != array
                || f.signature.active()
            {
                return Err(format!("expected {name}(Array(U32)): Array(U32)"));
            }
            writeln!(
                out,
                "pub(super) fn {name}(data: &[u32]) -> Vec<u32> {{ f{id}(data) }}"
            )
            .unwrap();
        }
        Ok(out)
    }

    fn translation(&self, entry: &str, executable: bool) -> Result<String> {
        let id = self.entry(entry)?;
        let modes: Vec<_> = (0..self.functions.len()).map(|_| OnceCell::new()).collect();
        let readers: Vec<_> = self.functions.iter().map(tiles::reader).collect();
        let emitter = Emitter {
            owner: None,
            module: self,
            modes: &modes,
            readers: &readers,
            lane: None,
            packed: false,
        };
        let mut out = String::new();
        if executable {
            out.push_str("#![forbid(unsafe_code)]\n#![allow(unused_mut, unused_variables, unused_assignments, dead_code, unused_parens, non_snake_case, unused_comparisons, unconditional_recursion)]\n");
        }
        out.push_str(include_str!("rotas.rs"));
        if self.has_u64 {
            out.push_str(include_str!("rotas64.rs"));
        }
        if self.has_nat {
            out.push_str("\nmod natural {\n");
            out.push_str(include_str!("nat.rs"));
            out.push_str("\n}\nuse natural::Nat;\n");
            out.push_str(include_str!("sum_nat.rs"));
        }
        let mut bodies = Vec::with_capacity(self.functions.len());
        for (i, f) in self.functions.iter().enumerate() {
            let params = f
                .params
                .iter()
                .map(|(v, t)| format!("mut v_{v}: {}", parameter(t)))
                .collect::<Vec<_>>()
                .join(",");
            let _ = writeln!(out, "\nfn f{i}({params}) -> {} {{", ty(&f.ret));
            // Keep guards outside the range replaced by ordered dispatch.
            preflight(&mut out, f)?;
            let start = out.len();
            Emitter {
                owner: Some(i),
                ..emitter
            }
            .block(&mut out, &f.body, None)?;
            bodies.push(start..out.len());
            out.push_str("}\n");
        }
        emitter.emit_packed(&mut out)?;
        if self.functions[id].params.iter().any(|(_, t)| byte_input(t))
            || self
                .functions
                .iter()
                .any(|f| f.params.iter().any(|(_, t)| *t == Ty::File))
        {
            out.push_str(include_str!("file_input.rs"));
        }
        driver(&mut out, &self.functions[id], id)?;
        Ok(emitter.order_workers(out, bodies))
    }
}

fn byte_input(ty: &Ty) -> bool {
    matches!(ty, Ty::Array(t) if matches!(t.as_ref(), Ty::U8 | Ty::U32))
}

fn word_array(ty: &Ty) -> bool {
    matches!(ty, Ty::Array(t) if matches!(t.as_ref(), Ty::U8 | Ty::U32 | Ty::U64 | Ty::I32 | Ty::I64))
}

fn driver(out: &mut String, entry: &Function, id: usize) -> Result<()> {
    let words = word_array(&entry.ret);
    let bytes = byte_input(&entry.ret) && entry.signature.result.is_none();
    if words {
        out.push_str(include_str!("words.rs"));
    }
    if bytes {
        out.push_str(include_str!("byte_output.rs"));
    }
    out.push_str(
        "fn run() -> Result<String,&'static str> {\nlet mut input = std::env::args_os().skip(1);\n",
    );
    if bytes {
        out.push_str(
            "let mut input = input.peekable();\nlet output = Output::parse(&mut input)?;\n",
        );
    } else if words {
        out.push_str("if arg(&mut input)? != \"--raw\" {return Err(\"word array result requires --raw\");}\n");
    }
    for (i, (_, t)) in entry.params.iter().enumerate() {
        let arg=match t{
            Ty::File => "std::sync::Mutex::new(open_input(input.next().ok_or(\"missing kernel input\")?)?)",
            Ty::U8 => "arg(&mut input)?.parse::<u8>().map_err(|_| \"invalid U8\")?",
            Ty::U32 => "arg(&mut input)?.parse::<u32>().map_err(|_| \"invalid U32\")?",
            Ty::U64 => "arg(&mut input)?.parse::<u64>().map_err(|_| \"invalid U64\")?",
            Ty::I32 => "arg(&mut input)?.parse::<i32>().map_err(|_| \"invalid I32\")?",
            Ty::I64 => "arg(&mut input)?.parse::<i64>().map_err(|_| \"invalid I64\")?",
            Ty::Nat => "arg(&mut input)?.parse::<Nat>()?",
            Ty::F64 => "arg(&mut input)?.parse::<f64>().map_err(|_| \"invalid F64\")?",
            Ty::F32 => "arg(&mut input)?.parse::<f32>().map_err(|_| \"invalid F32\")?",
            Ty::Bool => "match arg(&mut input)?.as_str() { \"0\" => false, \"1\" => true, _ => return Err(\"expected 0 or 1\") }",
            _ if byte_input(t) && entry.signature.params[i].is_none() =>
                "read_input(input.next().ok_or(\"missing kernel input\")?)?",
            _=>return Err("kernel entry expects scalar parameters, File, plain Array(U32) or Array(U8) inputs".into()),
        };
        let _ = writeln!(out, "let a{i} = {arg};");
    }
    // The outer command-line caller is untyped. Check its dependent
    // scalar preconditions before entering the statically checked call graph.
    for (i, bound) in entry.signature.params.iter().enumerate() {
        let Some(Bound::Dimension(size)) = bound else {
            continue;
        };
        let limit = dimension(size, Some(entry))?;
        let _ = writeln!(
            out,
            "if a{i} >= {limit} {{ return Err(\"input outside Fin bound\"); }}"
        );
    }
    out.push_str("if input.next().is_some() {return Err(\"extra kernel input\");}\nlet _=WORKERS.set(workers()?);\n");
    let args = entry
        .params
        .iter()
        .enumerate()
        .map(|(i, (_, t))| {
            if *t == Ty::File || byte_input(t) {
                format!("&a{i}")
            } else {
                format!("a{i}")
            }
        })
        .collect::<Vec<_>>()
        .join(",");
    let _ = writeln!(out, "let v = f{id}({args});");
    if bytes {
        out.push_str("output.publish(&v, |x| x.to_le_bytes())?;\nOk(String::new())\n}\n");
        return Ok(());
    }
    if words {
        out.push_str("write_words(&v, |x| x.to_le_bytes())?;\nOk(String::new())\n}\n");
        return Ok(());
    }
    let rhs = match entry.ret {
        Ty::U8 | Ty::U32 | Ty::U64 | Ty::I32 | Ty::I64 | Ty::Nat | Ty::F32 | Ty::F64 => {
            "v.to_string()"
        }
        Ty::Bool => "(v as u32).to_string()",
        _ => {
            return Err(
                "kernel entry must return a scalar or an array of fixed-width integers".into(),
            )
        }
    };
    let _ = writeln!(out, "Ok({rhs})\n}}");
    Ok(())
}

#[cfg(test)]
mod reuse_tests {
    use crate::kernel;

    fn emit(body: &str) -> String {
        let src = format!(
            "kernel def item(i : U32) : U32\nreturn i\nend\n\
             kernel def row(i : U32) : Array(U32)\nreturn buffer(4, i)\nend\n\
             kernel def main() : U32\nold = buffer(1, 0)\n{body}\nreturn old[0]\nend"
        );
        kernel::parse(&[("reuse.sator", &src)])
            .unwrap()
            .rust("main")
            .unwrap()
    }

    #[test]
    fn loop_reuse_requires_a_stable_word_map_owner() {
        let hit = emit(
            "for i in 0...2\nx = par_map(20000, item)\nx[0] = 0\n\
             while i < 1\ny = par_map(20001, item)\nold[0] = y[0]\nend\nend",
        );
        assert_eq!(hit.matches("st_slot.fill(").count(), 2);
        assert!(hit.contains("st_slot.save(v_x);"));
        assert!(hit.contains("st_slot.save(v_y);"));
        for exit in [
            "swap(x, old)",
            "x = buffer(4, 0)",
            "return x[0]",
            "continue",
            "break",
        ] {
            let body =
                format!("for i in 0...3\nx = par_map(20000, item)\nif i == 1\n{exit}\nend\nend");
            assert!(!emit(&body).contains("st_slot"), "{exit}");
        }
        let other = emit(
            "x = par_map(3, item)\nfor i in 0...3\ny = par_map(7, row)\nz = par_sum(3, item)\nend",
        );
        assert!(!other.contains("st_slot"));
    }

    #[allow(dead_code)]
    mod embedded {
        include!("rotas.rs");

        fn run() -> Result<String, &'static str> {
            unreachable!()
        }

        #[test]
        fn reuse_overwrites_every_word_and_balances_charges() {
            WORKERS.set(4).unwrap();
            const N: u32 = 16_387;
            let mut slot = MapSlot::default();
            for serial in [true, false] {
                LOCAL.set(serial);
                let stale = vec![u32::MAX; N as usize];
                let addr = stale.as_ptr();
                slot.save(stale);
                assert_eq!(IDLE_WORDS.load(Relaxed), N as usize);
                let fresh = slot.fill(N, false, |i| i);
                assert_eq!(fresh.as_ptr(), addr);
                assert_eq!(fresh, (0..N).collect::<Vec<_>>());
                assert_eq!(IDLE_WORDS.load(Relaxed), 0);
                slot.save(fresh);
                assert_eq!(slot.fill(3, false, |i| i + 2), [2, 3, 4]);
                slot.save(vec![0; 10]);
                assert!(slot.fill(0, false, |_| unreachable!()).is_empty());
                assert_eq!(IDLE_WORDS.load(Relaxed), 0);
            }
            let failure = std::panic::catch_unwind(|| {
                let mut active = MapSlot::default();
                active.save(vec![0; N as usize]);
                active.fill(N, false, |i| {
                    assert_ne!(i, N - 1);
                    i
                });
            });
            assert!(failure.is_err());
            assert_eq!(IDLE_WORDS.load(Relaxed), 0);
            let mut full = MapSlot::default();
            full.save(Vec::with_capacity(MAX_IDLE_WORDS));
            slot.save(vec![1; N as usize]);
            assert_eq!(IDLE_WORDS.load(Relaxed), MAX_IDLE_WORDS);
            assert_eq!(slot.take().capacity(), 0);
            drop(full);
            assert_eq!(IDLE_WORDS.load(Relaxed), 0);
        }
    }
}
