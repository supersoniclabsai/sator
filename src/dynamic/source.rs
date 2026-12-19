//! Lower single-assignment source values to ordered linear leaves. An
//! ordinary reference consumes the next leaf and cannot create aliases.
//! The assembly checker validates all types and target signatures.

use super::{parse, Id, Module, Op, Result, MAX_ARITY};
use crate::assembly::{charge, valid_name, MAX_BYTES, MAX_ITEMS, OPCODES};
use std::fmt::Write;

#[derive(Debug, Clone, Copy, Eq, PartialEq, Hash)]
pub enum Kind {
    Word,
    Bit,
    Fn,
}

impl Kind {
    fn name(self) -> &'static str {
        match self {
            Self::Word => "U32",
            Self::Bit => "Bool",
            Self::Fn => "Fn",
        }
    }
}

/// Arguments refer to parameter or previous expression ids. Call, bind
/// and branch targets are indices into the complete declaration array.
#[derive(Debug, Clone, Eq, PartialEq)]
pub enum Expr {
    Word(u32),
    Bit(bool),
    Binary(Op, Id, Id),
    Select(Id, Id, Id),
    Call(Id, Vec<Id>),
    Bind(Id, Vec<Id>),
    Apply(Id, Id),
    Branch {
        guard: Id,
        yes: Id,
        no: Id,
        args: Vec<Id>,
    },
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub struct Function {
    pub name: String,
    pub params: Vec<(String, Kind)>,
    pub ret: Kind,
    pub body: Vec<Expr>,
    pub result: Id,
}

impl Expr {
    fn inputs(&self) -> Result<Vec<Id>> {
        match self {
            Self::Word(_) | Self::Bit(_) => Ok(Vec::new()),
            Self::Binary(_, a, b) | Self::Apply(a, b) => Ok(vec![*a, *b]),
            Self::Select(c, a, b) => Ok(vec![*c, *a, *b]),
            Self::Call(_, args) | Self::Bind(_, args) if args.len() <= MAX_ARITY => {
                Ok(args.clone())
            }
            Self::Branch { guard, args, .. } if args.len() < MAX_ARITY => {
                let mut inputs = vec![*guard];
                inputs.extend(args);
                Ok(inputs)
            }
            _ => Err("net arity exceeds 16".into()),
        }
    }
}

fn count_uses(f: &Function, budget: &mut usize) -> Result<Vec<usize>> {
    charge(budget, f.params.len())?;
    charge(budget, f.body.len())?;
    let mut counts = vec![0; f.params.len()];
    for expr in &f.body {
        for id in expr.inputs()? {
            charge(budget, 1)?;
            *counts
                .get_mut(id)
                .ok_or("undefined or forward wire reference")? += 1;
        }
        counts.push(0);
    }
    *counts.get_mut(f.result).ok_or("invalid net result wire")? += 1;
    Ok(counts)
}

fn size(dst: &str) -> Result<()> {
    if dst.len() > MAX_BYTES {
        Err("assembly exceeds 16 MiB".into())
    } else {
        Ok(())
    }
}

fn identifier(s: &str) -> Result<&str> {
    size(s)?;
    if valid_name(s) {
        Ok(s)
    } else {
        Err("invalid net identifier".into())
    }
}

fn publish(dst: &mut String, next: &mut Id, mut current: Id, count: usize) -> Result<Vec<Id>> {
    let mut leaves = Vec::with_capacity(count);
    if count == 0 {
        let _ = writeln!(dst, "  erase %{current}");
    } else {
        for _ in 1..count {
            let _ = writeln!(dst, "  %{}, %{} = copy %{current}", *next, *next + 1);
            size(dst)?;
            leaves.push(*next);
            current = *next + 1;
            *next += 2;
        }
        leaves.push(current);
        leaves.reverse();
    }
    size(dst)?;
    Ok(leaves)
}

fn tuple(dst: &mut String, ids: &[Id]) {
    dst.push('(');
    for (i, value) in ids.iter().enumerate() {
        if i != 0 {
            dst.push_str(", ");
        }
        let _ = write!(dst, "%{value}");
    }
    dst.push(')');
}

fn instruction(dst: &mut String, expr: &Expr, args: &[Id], defs: &[Function]) -> Result<()> {
    let name = |id: Id| {
        let f = defs.get(id).ok_or("invalid net target")?;
        identifier(&f.name)
    };
    match expr {
        Expr::Word(v) => {
            let _ = write!(dst, "word {v}");
        }
        Expr::Bit(b) => {
            let _ = write!(dst, "bit {b}");
        }
        Expr::Binary(op, _, _) => {
            let (_, op) = OPCODES
                .iter()
                .find(|(key, _)| key == op)
                .ok_or("unknown binary opcode")?;
            let _ = write!(dst, "{op} %{} %{}", args[0], args[1]);
        }
        Expr::Select(..) => {
            let _ = write!(dst, "select %{} %{} %{}", args[0], args[1], args[2]);
        }
        Expr::Call(id, _) | Expr::Bind(id, _) => {
            let op = if matches!(expr, Expr::Call(..)) {
                "call"
            } else {
                "bind"
            };
            let _ = write!(dst, "{op} {}", name(*id)?);
            tuple(dst, args);
        }
        Expr::Apply(..) => {
            let _ = write!(dst, "apply %{} %{}", args[0], args[1]);
        }
        Expr::Branch { yes, no, .. } => {
            let _ = write!(dst, "branch %{} {} {}", args[0], name(*yes)?, name(*no)?);
            tuple(dst, &args[1..]);
        }
    }
    dst.push('\n');
    size(dst)
}

fn lower(defs: &[Function]) -> Result<String> {
    let mut budget = MAX_ITEMS;
    charge(&mut budget, defs.len())?;
    let mut dst = String::from("sator net 1\n");
    for f in defs {
        if f.params.len() > MAX_ARITY {
            return Err("net takes at most 16 arguments".into());
        }
        let counts = count_uses(f, &mut budget)?;
        let _ = write!(dst, "net {}(", identifier(&f.name)?);
        for (i, (key, ty)) in f.params.iter().enumerate() {
            if i != 0 {
                dst.push_str(", ");
            }
            let _ = write!(dst, "{}:{}", identifier(key)?, ty.name());
            size(&dst)?;
        }
        let _ = writeln!(dst, ") -> {}", f.ret.name());
        let mut next = f.params.len();
        let mut leaves = Vec::with_capacity(counts.len());
        for (param, &count) in counts.iter().enumerate().take(f.params.len()) {
            leaves.push(publish(&mut dst, &mut next, param, count)?);
        }
        for expr in &f.body {
            let mut args = expr.inputs()?;
            for id in &mut args {
                *id = leaves[*id].pop().ok_or("missing net input leaf")?;
            }
            let output = next;
            next += 1;
            let _ = write!(dst, "  %{output} = ");
            instruction(&mut dst, expr, &args, defs)?;
            leaves.push(publish(&mut dst, &mut next, output, counts[leaves.len()])?);
        }
        let ret = leaves[f.result].pop().ok_or("missing result leaf")?;
        let _ = writeln!(dst, "  return %{ret}\nend");
        size(&dst)?;
    }
    Ok(dst)
}

/// Emit a verified linear assembly group, including required copies and erasers.
pub fn emit(functions: &[Function]) -> Result<String> {
    let text = lower(functions)?;
    parse(&[("net assembly", &text)])?;
    Ok(text)
}

/// Linearize and validate a group of single-assignment definitions.
pub fn compile(functions: &[Function]) -> Result<Module> {
    let text = lower(functions)?;
    parse(&[("net assembly", &text)])
}
