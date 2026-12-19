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

pub(super) fn emit(p: &Procedure) -> String {
    let k = p.sig.columns;
    let mut out = String::from(
        r#"#![forbid(unsafe_code)]
use std::io::{self, Write};
#[allow(unused_imports)]
use std::ops::{BitAnd,BitOr,BitXor};

type Result<T> = std::result::Result<T,&'static str>;
fn word(s:&str, width:u8)->Result<u64>{
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()){return Err("invalid unsigned word");}
    let v=s.parse::<u64>().map_err(|_|"word exceeding U64")?;
    if width==32 && v>u64::from(u32::MAX){return Err("word exceeding U32");}
    Ok(v)
}
fn argument(args:&mut std::env::ArgsOs)->Result<String>{
    args.next().ok_or("missing argument")?.into_string().map_err(|_|"invalid input encoding")
}
fn run()->Result<()>{
    let mut args=std::env::args_os();
    args.next();
    let n=usize::try_from(word(&argument(&mut args)?,32)?).map_err(|_|"invalid length")?;
    if n.checked_mul(K).is_none_or(|size|size>1_048_576){return Err("too many cells");}
    let mut mem=Vec::new();
    mem.try_reserve_exact(n).map_err(|_|"cannot allocate regions")?;
    mem.resize(n,[0u64;K]);
"#,
    );
    let _ = writeln!(out, "const K:usize={k};");
    for (i, (_, arg)) in p.sig.args.iter().enumerate() {
        match arg {
            Kind::Length => {}
            Kind::Word(w) => {
                let _ = writeln!(out, "let _v{i}=word(&argument(&mut args)?,{w})? as u{w};");
            }
            Kind::Pointer(_) => {
                let _=writeln!(out,"let _p{i}=usize::try_from(word(&argument(&mut args)?,32)?).map_err(|_|\"invalid pointer\")?; if _p{i} >= n {{return Err(\"index out of range\");}}");
            }
            Kind::Region { first, fields, .. } => {
                out.push_str(
                    r#"{
    let csv=argument(&mut args)?;
    if n!=0 {
        let mut data=csv.split(',');
        for r in &mut mem {
"#,
                );
                for (offset, f) in fields.iter().enumerate() {
                    let _ = writeln!(
                        out,
                        "r[{}]=word(data.next().ok_or(\"short vector\")?,{})?;",
                        first + offset,
                        f.width
                    );
                }
                out.push_str(
                    r#"}
        if data.next().is_some(){return Err("long vector");}
    } else if !csv.is_empty(){return Err("expected empty vector");}
}
"#,
                );
            }
        }
    }
    out.push_str("if args.next().is_some(){return Err(\"unexpected argument\");}\n");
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
            "if !(_p{a} {test} _p{b}) {{return Err(\"precondition failed\");}}"
        );
    }
    for cmd in &p.body {
        match cmd {
            Command::Point(c, v) => assign(&mut out, *c, v),
            Command::Each(body) => {
                out.push_str("for r in &mut mem {\n");
                for act in body {
                    match act {
                        Action::Bind(id, w, v) => {
                            let _ = writeln!(out, "let _t{id} = {};", expr(v, *w));
                        }
                        Action::Set(c, v) => assign(&mut out, *c, v),
                    }
                }
                out.push_str("}\n");
            }
        }
    }
    out.push_str("let mut out=io::BufWriter::new(io::stdout().lock());\n");
    for (_, arg) in &p.sig.args {
        if let Kind::Region {
            mutable: true,
            first,
            fields,
            ..
        } = arg
        {
            let end = first + fields.len();
            let _ = writeln!(
                out,
                r#"for (i,v) in mem.iter().flat_map(|r|&r[{first}..{end}]).enumerate(){{
    if i>0{{out.write_all(b",").map_err(|_|"cannot write")?;}}
    write!(out,"{{v}}").map_err(|_|"cannot write")?;
}}
writeln!(out).map_err(|_|"cannot write")?;"#
            );
        }
    }
    out.push_str(
        r#"out.flush().map_err(|_|"cannot write")
}
fn main(){
    if let Err(e)=run(){eprintln!("{e}"); std::process::exit(1);}
}
"#,
    );
    out
}
