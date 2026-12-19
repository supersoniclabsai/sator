//! Build the comparison optimizer using OPERA's scalar frontend and net
//! scheduler. Only the two checked-in functions can become Rust identifiers.
use sator::ir::{Inst, Op, Program, Ty};
use sator::{hir, mir};
use std::fmt::Write;

pub fn source() -> Result<Program, String> {
    hir::parse_contract(
        &[(
            "comparison.sator",
            include_str!("../../opera/comparison.sator"),
        )],
        &[(
            "comparison_contract.sator",
            include_str!("../../opera/comparison_contract.sator"),
        )],
    )
}

pub fn generate(p: &Program, optimize: bool) -> Result<String, String> {
    let mut out = String::from(
        "// Generated from opera/comparison.sator by cargo run --example bootstrap -- --write.\n",
    );
    for (name, ret, ty) in [
        ("decide_lt", Ty::U32, "u32"),
        ("disjoint", Ty::Bool, "bool"),
    ] {
        let f = mir::lower(p, p.function(name)?, optimize)?;
        if f.ret != ret || f.params.len() != 4 || f.params.iter().any(|(_, t)| *t != Ty::U32) {
            return Err(format!("unexpected bootstrap signature: {name}"));
        }
        writeln!(
            out,
            "\npub(super) fn {name}(v0: u32, v1: u32, v2: u32, v3: u32) -> {ty} {{"
        )
        .unwrap();
        if f.body.is_empty() || f.result != 3 + f.body.len() {
            return Err("bootstrap result must be the last instruction".into());
        }
        for (k, inst) in f.body.iter().enumerate() {
            let expr = match *inst {
                Inst::Word(w) => format!("{w}u32"),
                Inst::Bit(b) => b.to_string(),
                Inst::Select(c, y, n) if k + 4 == f.result => {
                    format!("if v{c} {{\n        v{y}\n    }} else {{\n        v{n}\n    }}")
                }
                Inst::Select(c, y, n) => format!("if v{c} {{ v{y} }} else {{ v{n} }}"),
                Inst::Binary(op, x, y) => {
                    let sign = match op {
                        Op::Lt => "<",
                        Op::Le => "<=",
                        Op::Gt => ">",
                        Op::Ge => ">=",
                        Op::Eq => "==",
                        Op::Ne => "!=",
                        Op::And => "&",
                        Op::Or => "|",
                        Op::Xor => "^",
                        _ => return Err(format!("unsupported bootstrap operation: {op:?}")),
                    };
                    format!("v{x} {sign} v{y}")
                }
                Inst::Call(..) => return Err("unresolved bootstrap call".into()),
            };
            if k + 4 == f.result {
                writeln!(out, "    {expr}").unwrap();
            } else {
                writeln!(out, "    let v{} = {expr};", k + 4).unwrap();
            }
        }
        out.push_str("}\n");
    }
    Ok(out)
}
