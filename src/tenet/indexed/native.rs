use super::*;
use std::fmt::Write;

fn cell(c: Cell) -> String {
    let k = c.column;
    match c.index {
        Index::Ptr(id) => format!("mem[_p{id}][{k}]"),
        Index::Row => format!("r[{k}]"),
    }
}

fn expr(e: &Expr, w: u8) -> String {
    match e {
        Expr::Const(n) => format!("{n}u{w}"),
        Expr::Arg(a) => format!("_v{a}"),
        Expr::Local(i) => format!("_t{i}"),
        Expr::Cell(c, _) if w == 64 => cell(*c),
        Expr::Cell(c, _) => format!("{} as u{w}", cell(*c)),
        Expr::Binary(op, a, b) => {
            let method = match op {
                Op::Add => "wrapping_add",
                Op::Sub => "wrapping_sub",
                Op::Mul => "wrapping_mul",
                Op::And => "bitand",
                Op::Or => "bitor",
                Op::Xor => "bitxor",
            };
            format!("({}).{method}({})", expr(a, w), expr(b, w))
        }
    }
}

fn assign(out: &mut String, c: Cell, v: &Expr) {
    let _ = writeln!(out, "{} = {} as u64;", cell(c), expr(v, c.width));
}

fn widths(fields: &[Field]) -> String {
    let bits = fields.iter().map(|f| f.width).collect::<Vec<_>>();
    format!("&{bits:?}")
}

fn actions(out: &mut String, body: &[Action]) {
    // Locals in successive bodies may have the same name and different types.
    out.push_str("{\n");
    for act in body {
        match act {
            Action::Bind(id, w, v) => {
                let _ = writeln!(out, "let _t{id} = {};", expr(v, *w));
            }
            Action::Set(c, v) => assign(out, *c, v),
        }
    }
    out.push_str("}\n");
}

pub(super) fn emit(plan: &Plan<'_>) -> String {
    let p = plan.procedure;
    let threaded = plan.stages.iter().any(|s| matches!(s, Stage::Group { .. }));
    let mut out = String::from(
        r#"#![forbid(unsafe_code)]
use std::io::{self, Write};
#[allow(unused_imports)]
use std::ops::{BitAnd,BitOr,BitXor};
type Result<T> = std::result::Result<T,&'static str>;
"#,
    );
    out.push_str(include_str!("stream.rs"));
    if threaded {
        out.push_str(include_str!("workers.rs"));
    }
    let _ = writeln!(out, "const K: usize = {};", p.sig.columns);
    let mut params = String::from("mem: &mut [[u64; K]]");
    let mut call = String::from("apply(&mut mem");
    if threaded {
        params.push_str(", workers: &Workers");
        call.push_str(", &workers");
    }
    for (i, (_, arg)) in p.sig.args.iter().enumerate() {
        match arg {
            Kind::Word(w) => {
                let _ = write!(params, ", _v{i}: u{w}");
                let _ = write!(call, ", _v{i}");
            }
            Kind::Pointer(_) => {
                let _ = write!(params, ", _p{i}: usize");
                let _ = write!(call, ", _p{i}");
            }
            _ => {}
        }
    }
    let _ = writeln!(out, "fn apply({params}) -> Result<()> {{");
    for stage in &plan.stages {
        match stage {
            Stage::Point(c, expr) => assign(&mut out, *c, expr),
            Stage::Group { first, rest } => {
                let cost = plan::cost(first) + rest.iter().map(|b| plan::cost(b)).sum::<u64>();
                let _ = writeln!(out, "workers.sweep(mem, {}, {cost}, |r| {{", 1 + rest.len());
                actions(&mut out, first);
                for body in rest {
                    actions(&mut out, body);
                }
                out.push_str("})?;\n");
            }
        }
    }

    out.push_str(
        r#"Ok(())
}
fn run() -> Result<()> {
    let mut input = Input::open()?;
    let raw = input.raw();
    let n = usize::try_from(input.scalar(32)?).map_err(|_| "invalid length")?;
    if n.checked_mul(K).is_none_or(|size| size > 1_048_576) {
        return Err("too many cells");
    }
    let mut mem = Vec::new();
    mem.try_reserve_exact(n).map_err(|_| "cannot allocate regions")?;
    mem.resize(n, [0u64; K]);
"#,
    );
    for (i, (_, arg)) in p.sig.args.iter().enumerate() {
        match arg {
            Kind::Length => {}
            Kind::Word(w) => {
                let _ = writeln!(out, "let _v{i} = input.scalar({w})? as u{w};");
            }
            Kind::Pointer(_) => {
                let _ = writeln!(
                    out,
                    "let _p{i} = usize::try_from(input.scalar(32)?).map_err(|_| \"invalid pointer\")?;
if _p{i} >= n {{ return Err(\"index out of range\"); }}"
                );
            }
            Kind::Region { first, fields, .. } => {
                let _ = writeln!(out, "input.region(&mut mem, {first}, {})?;", widths(fields));
            }
        }
    }
    out.push_str("input.finish()?;\n");
    for &(a, op, b) in &p.contract.pre {
        let test = match op {
            Test::Eq => "==",
            Test::Ne => "!=",
            Test::Lt => "<",
            Test::Le => "<=",
            Test::Gt => ">",
            Test::Ge => ">=",
        };
        let _ = writeln!(
            out,
            "if !(_p{a} {test} _p{b}) {{ return Err(\"precondition failed\"); }}"
        );
    }
    if threaded {
        out.push_str("let workers = Workers::configured()?;\n");
    }
    let _ = writeln!(out, "{call})?;");
    out.push_str("let mut out = io::BufWriter::new(io::stdout().lock());\n");
    for (_, arg) in &p.sig.args {
        if let Kind::Region {
            mutable: true,
            first,
            fields,
            ..
        } = arg
        {
            let _ = writeln!(
                out,
                "output_region(&mut out, raw, &mem, {first}, {})?;",
                widths(fields)
            );
        }
    }
    out.push_str(
        r#"out.flush().map_err(|_| "cannot write")
}
fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1);
    }
}
"#,
    );
    out
}
