//! Sequence subexpressions before issuing C++ calls. Errors stop the lane
//! immediately. Lazy branches materialize only the chosen operand.

use super::{
    array, bounded, dimensions, plan::Storage, signature, storage_words, ty, value_type, Expr,
    Module, Node, Result, Size, Stmt, Ty, PRIVATE_WORDS,
};
use std::collections::HashMap;
use std::fmt::{Display, Write};

mod ranges;

struct Local {
    id: usize,
    buffer: bool,
    depth: usize,
    held: Option<&'static str>,
    last_use: bool,
}

struct Writer<'a> {
    out: &'a mut String,
    device: bool,
    direct: bool,
    ranges: bool,
    guarded: Option<usize>,
    unit: bool,
    locals: HashMap<String, Local>,
    scope: Vec<String>,
    depth: usize,
    next: usize,
    pool: usize,
    storage: &'a Storage,
}

pub(super) fn emit(
    out: &mut String,
    module: &Module,
    id: usize,
    device: bool,
    storage: &Storage,
) -> Result<()> {
    generate(out, module, id, device, None, storage)
}

pub(super) fn emit_direct(
    out: &mut String,
    module: &Module,
    id: usize,
    storage: &Storage,
    ranges: bool,
) -> Result<()> {
    generate(out, module, id, false, Some(ranges), storage)
}

fn generate(
    out: &mut String,
    module: &Module,
    id: usize,
    device: bool,
    direct: Option<bool>,
    storage: &Storage,
) -> Result<()> {
    let f = &module.functions[id];
    let _ = writeln!(out, "{} {{", signature(f, id, device, storage)?);
    let mut w = Writer {
        out,
        device,
        direct: direct.is_some(),
        ranges: direct.unwrap_or(false),
        guarded: None,
        unit: f.ret == Ty::Unit || device && storage.row.is_some(),
        locals: HashMap::new(),
        scope: Vec::new(),
        depth: 0,
        next: 0,
        pool: 0,
        storage,
    };
    for (key, t) in &f.params {
        let name = w.local(key, t);
        w.line(format_args!("(void){name};"))?;
    }
    if device {
        w.line("(void)failure;")?;
    }
    for size in dimensions(f) {
        w.dimension(size)?;
    }
    w.block(&f.body)?;
    if device && w.pool != storage.external.len() {
        return Err("CUDA workspace planning mismatch".into());
    }
    w.line("}")
}

impl Writer<'_> {
    fn line(&mut self, text: impl Display) -> Result<()> {
        let _ = writeln!(self.out, "{text}");
        bounded(self.out)
    }

    fn fresh(&mut self) -> usize {
        let id = self.next;
        self.next += 1;
        id
    }

    fn local(&mut self, key: &str, t: &Ty) -> String {
        let id = self.fresh();
        self.scope.push(key.to_owned());
        self.locals.insert(
            key.to_owned(),
            Local {
                id,
                buffer: array(t).is_some(),
                depth: self.depth,
                held: None,
                last_use: false,
            },
        );
        format!("v{id}")
    }

    fn read(&self, key: &str) -> String {
        format!("v{}", self.locals[key].id)
    }

    fn temporary(&mut self, t: &Ty, rhs: impl Display) -> Result<String> {
        let var = format!("t{}", self.fresh());
        if *t == Ty::Unit {
            self.line(format_args!("{rhs};"))?;
            return Ok(String::new());
        }
        let name = ty(t, self.device)?;
        self.line(format_args!("{name} {var} = {rhs};"))?;
        Ok(var)
    }

    fn fail(&mut self, condition: impl Display, code: usize) -> Result<()> {
        if self.device {
            let exit = if self.unit { "return;" } else { "return {};" };
            self.line(format_args!(
                "if ({condition}) {{ failure = {code}u; {exit} }}"
            ))
        } else {
            let message = match code {
                2 => "zero divisor",
                3 => "dimension overflow",
                _ => return Err("unknown CUDA host failure".into()),
            };
            self.line(format_args!(
                "if ({condition}) throw std::runtime_error(\"{message}\");"
            ))
        }
    }

    // Both children must fit before this operation, even under a product
    // by zero. Their sum and product fit in uint64_t (GpuDimensions.wide_bounds).
    fn dimension(&mut self, size: &Size) -> Result<String> {
        match size {
            Size::Literal(n) => Ok(format!("{n}u")),
            Size::Parameter(key) => Ok(self.read(key)),
            Size::Length(key) => {
                let arg = self.read(key);
                if self.device {
                    Ok(format!("{arg}.n"))
                } else {
                    self.fail(format_args!("{arg}.size() > UINT32_MAX"), 3)?;
                    Ok(format!("static_cast<StWord>({arg}.size())"))
                }
            }
            Size::Add(a, b) | Size::Mul(a, b) => {
                let x = self.dimension(a)?;
                let y = self.dimension(b)?;
                let op = if matches!(size, Size::Add(..)) {
                    "+"
                } else {
                    "*"
                };
                let wide =
                    self.temporary(&Ty::U64, format_args!("uint64_t({x}) {op} uint64_t({y})"))?;
                self.fail(format_args!("{wide} > UINT32_MAX"), 3)?;
                Ok(format!("static_cast<StWord>({wide})"))
            }
        }
    }

    fn index(&mut self, base: &Expr, index: &Expr) -> Result<String> {
        let a = self.expr(base)?;
        let i = self.expr(index)?;
        if self.device {
            self.fail(format_args!("{i} >= {a}.n"), 1)?;
            if array(&base.ty).is_some_and(|element| array(element).is_some()) {
                return Ok(format!("{a}.row({i})"));
            }
            Ok(format!("{a}.p[{a}.stride * {i}]"))
        } else if matches!(&base.kind, Node::Var(k) if self.guarded == Some(self.locals[k].id)) {
            Ok(format!("{a}[{i}]"))
        } else {
            Ok(format!("{a}.at({i})"))
        }
    }

    fn lazy(&mut self, c: &Expr, yes: Option<&Expr>, no: Option<&Expr>, t: &Ty) -> Result<String> {
        let test = self.expr(c)?;
        let tmp = format!("t{}", self.fresh());
        self.line(format_args!("{} {tmp}; if ({test}) {{", value_type(t)?))?;
        let a = if let Some(a) = yes {
            self.expr(a)?
        } else {
            String::from("1u")
        };
        self.line(format_args!("{tmp} = {a}; }} else {{"))?;
        let b = if let Some(b) = no {
            self.expr(b)?
        } else {
            String::from("0u")
        };
        self.line(format_args!("{tmp} = {b}; }}"))?;
        Ok(tmp)
    }

    fn binary(&mut self, op: &str, a: &Expr, b: &Expr, t: &Ty) -> Result<String> {
        if op == "&&" {
            return self.lazy(a, Some(b), None, t);
        }
        if op == "||" {
            return self.lazy(a, None, Some(b), t);
        }
        let x = self.expr(a)?;
        let y = self.expr(b)?;
        if matches!(a.ty, Ty::F32 | Ty::F64) {
            let call = match op {
                "+" => Some("st_add"),
                "-" => Some("st_sub"),
                "*" => Some("st_mul"),
                "/" => Some("st_div"),
                "%" => return Err(format!("{:?} remainder is outside the CUDA profile", a.ty)),
                _ => None,
            };
            if let Some(call) = call {
                return self.temporary(t, format_args!("{call}({x}, {y})"));
            }
        }
        match op {
            ">>" if a.ty.signed() => {
                self.temporary(t, format_args!("st_sshr({x}, static_cast<StWord>({y}))"))
            }
            "<<" | ">>" if matches!(a.ty, Ty::U64 | Ty::I64) => {
                self.temporary(t, format_args!("{x} {op} ({y} & 63u)"))
            }
            "<<" | ">>" => self.temporary(t, format_args!("{x} {op} ({y} & 31u)")),
            "/" | "%" => {
                self.fail(format_args!("{y} == 0u"), 2)?;
                if a.ty.signed() {
                    let call = if op == "/" { "st_sdiv" } else { "st_srem" };
                    return self.temporary(t, format_args!("{call}({x}, {y})"));
                }
                // The guard is semantic. Keep the divisor syntactically
                // nonzero even when both inputs were compile-time literals.
                self.temporary(t, format_args!("{x} {op} ({y} == 0u ? 1u : {y})"))
            }
            "<" | "<=" | ">" | ">=" if a.ty.signed() => {
                self.temporary(t, format_args!("st_key({x}) {op} st_key({y})"))
            }
            "+" | "-" | "*" | "|" | "&" | "^" | "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                self.temporary(t, format_args!("{x} {op} {y}"))
            }
            _ => Err("invalid CUDA operator".into()),
        }
    }

    fn buffer(&mut self, args: &[Expr]) -> Result<String> {
        let count = self.expr(&args[0])?;
        let init = self.expr(&args[1])?;
        let t = value_type(&args[1].ty)?;
        let id = self.fresh();
        if self.device {
            let Node::Word(n) = args[0].kind else {
                return Err("device buffers require a constant size".into());
            };
            if (n as usize).saturating_mul(storage_words(&args[1].ty)?) > PRIVATE_WORDS {
                let pool = self.pool;
                let Some((element, length)) = self.storage.external.get(pool) else {
                    return Err("CUDA external buffers must be top-level worker bindings".into());
                };
                if self.depth != 1 || element != &args[1].ty || *length != n as usize {
                    return Err("CUDA external buffer does not match its workspace".into());
                }
                self.pool += 1;
                self.line(format_args!("{t}* local{id}=pool{pool};"))?;
            } else {
                self.line(format_args!("{t} local{id}[{}];", n.max(1)))?;
            }
            if n == 0 {
                // Preserve any effects of the initializer even though
                // there is no logical element to receive the value.
                self.line(format_args!("(void){init};"))?;
            } else {
                self.line(format_args!(
                    "for (StWord j=0u; j < {count}; ++j) local{id}[j] = {init};"
                ))?;
            }
            self.line(format_args!("StWrite<{t}> t{id}{{local{id}, {count}}};"))?;
        } else {
            self.line(format_args!("std::vector<{t}> t{id}({count}, {init});"))?;
        }
        Ok(format!("t{id}"))
    }

    fn args(&mut self, values: &[Expr]) -> Result<Vec<String>> {
        values.iter().map(|item| self.expr(item)).collect()
    }

    fn intrinsic(&mut self, name: &str, args: &[Expr], t: &Ty) -> Result<String> {
        match name {
            "select" => return self.lazy(&args[0], Some(&args[1]), Some(&args[2]), t),
            "buffer" => return self.buffer(args),
            _ => {}
        }
        let params = self.args(args)?.join(", ");
        match name {
            "U32" | "U64" | "I32" | "I64" | "F32" | "F64" if args[0].ty == *t => {
                self.temporary(t, params)
            }
            "I32" | "I64" if matches!(args[0].ty, Ty::F32 | Ty::F64) => self.temporary(
                t,
                format_args!("st_from_float<{}>({params})", value_type(t)?),
            ),
            "I64" | "U64" if args[0].ty == Ty::I32 => {
                self.temporary(t, format_args!("st_extend({params})"))
            }
            "U32" if matches!(args[0].ty, Ty::F32 | Ty::F64) => {
                self.temporary(t, format_args!("st_word({params})"))
            }
            "U64" if matches!(args[0].ty, Ty::F32 | Ty::F64) => {
                self.temporary(t, format_args!("st_word64({params})"))
            }
            "U32" | "U64" | "I32" | "I64" => {
                self.temporary(t, format_args!("static_cast<{}>({params})", value_type(t)?))
            }
            "F32" if args[0].ty.signed() => self.temporary(t, format_args!("st_sfloat({params})")),
            "F64" if args[0].ty.signed() => self.temporary(t, format_args!("st_sdouble({params})")),
            "F32" => self.temporary(t, format_args!("st_float({params})")),
            "F64" => self.temporary(t, format_args!("st_double({params})")),
            "pack" => self.temporary(t, format_args!("{}{{{params}}}", value_type(t)?)),
            "len" if self.device => self.temporary(t, format_args!("{params}.n")),
            "len" => self.temporary(t, format_args!("static_cast<StWord>({params}.size())")),
            "abs" if t.signed() => self.temporary(t, format_args!("st_magnitude({params})")),
            "min" | "max" if t.signed() => self.temporary(t, format_args!("st_s{name}({params})")),
            "abs" if *t == Ty::F64 => self.temporary(t, format_args!("fabs({params})")),
            "abs" => self.temporary(t, format_args!("fabsf({params})")),
            "bits64" | "bits_lo" | "bits_hi" | "double" | "as_double" | "bits" | "as_float"
            | "word" | "float" | "sqrt" | "min" | "max" => {
                self.temporary(t, format_args!("st_{name}({params})"))
            }
            _ => Err("invalid CUDA intrinsic".into()),
        }
    }

    fn expr(&mut self, e: &Expr) -> Result<String> {
        let t = &e.ty;
        match &e.kind {
            Node::BigNat(_) => Err("Nat is outside the fixed-width GPU profile".into()),
            Node::Word(v) => Ok(format!("{v}u")),
            Node::WideWord(v) => Ok(format!("uint64_t{{{v}ull}}")),
            Node::Double(v) => Ok(format!(
                "st_as_double({}u, {}u)",
                v.to_bits() as u32,
                v.to_bits() >> 32
            )),
            Node::Float(v) => Ok(format!("st_as_float({}u)", v.to_bits())),
            Node::Bool(v) => Ok(if *v { "1u".into() } else { "0u".into() }),
            Node::Var(key) => Ok(self.read(key)),
            Node::Unary(op, a) => {
                let x = self.expr(a)?;
                if !matches!(op.as_str(), "!" | "~" | "-") {
                    return Err("invalid CUDA unary operator".into());
                }
                self.temporary(t, format_args!("{op}{x}"))
            }
            Node::Binary(op, a, b) => self.binary(op, a, b, t),
            Node::Index(base, index) => {
                let rhs = self.index(base, index)?;
                if !self.device && array(t).is_some() {
                    // The outer bounds check must precede the inner
                    // index. Keep the owner's row for reads and writes.
                    let name = format!("t{}", self.fresh());
                    self.line(format_args!("auto& {name} = {rhs};"))?;
                    return Ok(name);
                }
                self.temporary(t, rhs)
            }
            Node::Field(base, index) => {
                let x = self.expr(base)?;
                self.temporary(t, format_args!("{x}.f{index}"))
            }
            Node::Builtin(name, values) => self.intrinsic(name, values, t),
            Node::Call(id, values) => {
                let mut args = self.args(values)?;
                let side = if self.device { "d" } else { "h" };
                if self.device {
                    args.insert(0, "failure".into());
                }
                let result =
                    self.temporary(t, format_args!("st_{side}{id}({})", args.join(", ")))?;
                if self.device {
                    let exit = if self.unit { "return;" } else { "return {};" };
                    self.line(format_args!("if (failure != 0u) {exit}"))?;
                }
                Ok(result)
            }
            Node::Parallel { .. } => self.parallel(e, false),
        }
    }

    fn parallel(&mut self, e: &Expr, keep: bool) -> Result<String> {
        let Node::Parallel {
            sum,
            count,
            worker,
            args,
        } = &e.kind
        else {
            return Err("invalid CUDA dispatch".into());
        };
        if self.device {
            return Err("nested CUDA launch".into());
        }
        let mut params = vec![self.expr(count)?];
        let mut release = Vec::new();
        for arg in args {
            if let Node::Var(name) = &arg.kind {
                if let Some(view) = self.locals[name].held {
                    let owner = self.read(name);
                    params.push(format!("{owner}.{view}()"));
                    if self.locals[name].last_use {
                        release.push(owner);
                    }
                    continue;
                }
            }
            params.push(self.expr(arg)?);
        }
        let flag = if keep || *sum { "<true>" } else { "" };
        let launch = format!("st_launch{worker}{flag}({})", params.join(", "));
        let result = if keep {
            let name = format!("t{}", self.fresh());
            self.line(format_args!("auto {name} = {launch};"))?;
            name
        } else if *sum && matches!(e.ty, Ty::U64 | Ty::I64) {
            self.temporary(&e.ty, format_args!("st_sum64({launch})"))?
        } else if *sum {
            self.temporary(&e.ty, format_args!("st_sum({launch})"))?
        } else {
            self.temporary(&e.ty, launch)?
        };
        for owner in release {
            self.line(format_args!("{owner}.words.release();"))?;
        }
        Ok(result)
    }

    // A single direct immutable argument of the adjacent dispatch.
    // Counting all syntactic uses, even assignments and shadowed names,
    // can conservatively miss an opportunity. It never adds a borrower.
    fn resident(&self, key: &str, value: &Expr, next: Option<&Stmt>) -> Option<&'static str> {
        if self.device
            || self.storage.mentions.get(key) != Some(&1)
            || !matches!(value.kind, Node::Parallel { sum: false, .. })
        {
            return None;
        }
        let view = match array(&value.ty)? {
            Ty::U32 | Ty::I32 => "flat",
            Ty::Array(t) if **t == Ty::U32 => "rows",
            _ => return None,
        };
        let use_expr = match next? {
            Stmt::Let(_, x) | Stmt::Assign(_, x) | Stmt::Eval(x) | Stmt::Return(Some(x)) => x,
            _ => return None,
        };
        let Node::Parallel { args, .. } = &use_expr.kind else {
            return None;
        };
        args.iter()
            .any(|a| matches!(&a.kind,Node::Var(name) if name==key))
            .then_some(view)
    }

    fn owned(&mut self, value: &Expr) -> Result<String> {
        let x = self.expr(value)?;
        if !self.device && array(&value.ty).is_some() {
            Ok(format!("std::move({x})"))
        } else {
            Ok(x)
        }
    }

    // Reading simple scalars and total word arithmetic before the launch
    // cannot reorder effects or introduce a failing access. See HostDownload.lean.
    fn download_slice(&mut self, stmts: &[Stmt]) -> Result<bool> {
        fn var(e: &Expr, key: &str) -> bool {
            matches!(&e.kind, Node::Var(k) if k == key)
        }
        fn same_word(a: &Expr, b: &Expr) -> bool {
            match (&a.kind, &b.kind) {
                (Node::Word(x), Node::Word(y)) => x == y,
                (Node::Var(x), Node::Var(y)) => x == y,
                _ => false,
            }
        }
        fn total_size(e: &Expr) -> bool {
            match &e.kind {
                Node::Word(_) | Node::Var(_) => true,
                Node::Binary(op, a, b) if matches!(op.as_str(), "+" | "-" | "*") => {
                    total_size(a) && total_size(b)
                }
                _ => false,
            }
        }
        let [Stmt::Let(src, map), Stmt::Let(dst, buf), Stmt::For(i, lo, hi, body), ..] = stmts
        else {
            return Ok(false);
        };
        let Node::Parallel {
            sum: false,
            count,
            worker,
            args,
        } = &map.kind
        else {
            return Ok(false);
        };
        if !args.is_empty()
            || array(&map.ty) != Some(&Ty::U32)
            || self.storage.mentions.get(src) != Some(&1)
            || !matches!(lo.kind, Node::Word(0))
            || !same_word(count, hi)
        {
            return Ok(false);
        }
        let Node::Builtin(name, params) = &buf.kind else {
            return Ok(false);
        };
        let [size, fill] = params.as_slice() else {
            return Ok(false);
        };
        if name != "buffer" || !total_size(size) || !matches!(fill.kind, Node::Word(_)) {
            return Ok(false);
        }
        let [Stmt::Assign(lhs, rhs)] = body.as_slice() else {
            return Ok(false);
        };
        let (Node::Index(to, index), Node::Index(from, at)) = (&lhs.kind, &rhs.kind) else {
            return Ok(false);
        };
        if !var(to, dst) || !var(from, src) || !var(at, i) {
            return Ok(false);
        }
        let offset = match &index.kind {
            Node::Var(k) if k == i => "0u".to_owned(),
            Node::Binary(op, a, b) if op == "+" => {
                let base = if var(a, i) {
                    b
                } else if var(b, i) {
                    a
                } else {
                    return Ok(false);
                };
                if var(base, i) || !matches!(base.kind, Node::Var(_) | Node::Word(_)) {
                    return Ok(false);
                }
                self.expr(base)?
            }
            _ => return Ok(false),
        };
        let count = self.expr(count)?;
        let length = self.expr(size)?;
        let init = self.expr(fill)?;
        let var = self.local(dst, &buf.ty);
        self.line(format_args!(
            "auto {var} = st_launch{worker}({count}, StSlice{{{length}, {init}, {offset}, true}}); (void){var};"
        ))?;
        Ok(true)
    }

    fn block(&mut self, stmts: &[Stmt]) -> Result<()> {
        let mark = self.scope.len();
        self.depth += 1;
        let mut skip = 0;
        for (offset, s) in stmts.iter().enumerate() {
            if skip > 0 {
                skip -= 1;
                continue;
            }
            if self.direct && self.download_slice(&stmts[offset..])? {
                skip = 2;
                continue;
            }
            match s {
                Stmt::Let(key, e) => {
                    let short = self.resident(key, e, stmts.get(offset + 1));
                    let held = short.or_else(|| {
                        if self.device {
                            None
                        } else {
                            self.storage.resident.get(key).copied()
                        }
                    });
                    let init = if held.is_some() {
                        format!("std::move({})", self.parallel(e, true)?)
                    } else {
                        self.owned(e)?
                    };
                    let var = self.local(key, &e.ty);
                    if let Some(local) = self.locals.get_mut(key) {
                        local.held = held;
                        local.last_use = short.is_some();
                    }
                    self.line(format_args!("auto {var} = {init}; (void){var};"))?;
                }
                Stmt::Assign(lhs, rhs) => {
                    let value = self.owned(rhs)?;
                    let target = match &lhs.kind {
                        Node::Var(key) => self.read(key),
                        Node::Index(base, index) => self.index(base, index)?,
                        _ => return Err("invalid CUDA assignment".into()),
                    };
                    self.line(format_args!("{target} = {value};"))?;
                }
                Stmt::Eval(e) => {
                    let x = self.expr(e)?;
                    if !x.is_empty() {
                        self.line(format_args!("(void){x};"))?;
                    }
                }
                Stmt::Return(Some(e)) => {
                    let v = self.expr(e)?;
                    if let (true, Some(n)) = (self.device, self.storage.row) {
                        self.line("#pragma unroll 1")?;
                        self.line(format_args!(
                            "for (size_t j=0; j < {n}u; ++j) output[j*lanes+lane] = {v}.p[j];"
                        ))?;
                        self.line("return;")?;
                    } else {
                        self.line(format_args!("return {v};"))?;
                    }
                }
                Stmt::Return(None) => self.line("return;")?,
                Stmt::If(c, yes, no) => {
                    let test = self.expr(c)?;
                    self.line(format_args!("if ({test}) {{"))?;
                    self.block(yes)?;
                    if !no.is_empty() {
                        self.line("} else {")?;
                        self.block(no)?;
                    }
                    self.line("}")?;
                }
                Stmt::While(c, body) => {
                    self.line("while (true) {")?;
                    let test = self.expr(c)?;
                    self.line(format_args!("if (!({test})) break;"))?;
                    self.block(body)?;
                    self.line("}")?;
                }
                Stmt::For(key, start, end, body) => {
                    let lo = self.expr(start)?;
                    let hi = self.expr(end)?;
                    let var = self.local(key, &Ty::U32);
                    let header = format!("for (StWord {var} = {lo}, end_{var} = {hi}; {var} < end_{var}; ++{var}) {{");
                    let safe = self
                        .ranges
                        .then(|| ranges::analyze(key, start, end, body))
                        .flatten();
                    if let Some(r) = &safe {
                        let vector = self.read(r.vector);
                        self.line(format_args!(
                            "if (static_cast<size_t>({hi}) * {}u + {}u < {vector}.size()) {{",
                            r.stride, r.offset
                        ))?;
                        // Only this straight-line block, with scalar-only
                        // calls and immutable bindings, may use subscripts.
                        self.guarded = Some(self.locals[r.vector].id);
                        self.line(&header)?;
                        self.block(body)?;
                        self.line("}\n} else {")?;
                        self.guarded = None;
                    }
                    self.line(&header)?;
                    self.block(body)?;
                    self.line("}")?;
                    if safe.is_some() {
                        self.line("}")?;
                    }
                    self.locals.remove(key);
                    self.scope.pop();
                }
                Stmt::Break => self.line("break;")?,
                Stmt::Continue => self.line("continue;")?,
                Stmt::Swap(a, b) => {
                    let first = &self.locals[a];
                    if self.device && first.buffer && first.depth != self.locals[b].depth {
                        return Err("CUDA swap cannot move a buffer outside its lifetime".into());
                    }
                    let x = self.read(a);
                    let y = self.read(b);
                    if self.device {
                        self.line(format_args!("{{ auto old = {x}; {x} = {y}; {y} = old; }}"))?;
                    } else if first.held.is_some() {
                        if first.held != self.locals[b].held
                            || first.last_use
                            || self.locals[b].last_use
                        {
                            return Err("CUDA owner swap analysis mismatch".into());
                        }
                        self.line(format_args!("{x}.exchange({y});"))?;
                    } else {
                        self.line(format_args!("std::swap({x}, {y});"))?;
                    }
                }
            }
        }
        for key in self.scope.drain(mark..) {
            self.locals.remove(&key);
        }
        self.depth -= 1;
        Ok(())
    }
}
