//! Relocatable scalar net assembly, version 1.
//!
//! A file may refer only to methods declared in its own symbol table. The
//! linker resolves imports by exact signature, then rewrites call targets.
//! Private methods never enter the global table. Laws are obligations only.
//! See research/link.md and proof/Link.lean.

use crate::ir::{Function, Id, Inst, Op, Program, Ty};
use std::collections::HashMap;
use std::fmt::Write;

pub(crate) mod parse;

pub(crate) const MAX_BYTES: usize = 16 * 1024 * 1024;
pub(crate) const MAX_ITEMS: usize = 1 << 20;

type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Import,
    Export,
    Private,
    Law,
}

struct Module<'a> {
    file: &'a str,
    program: Program,
    // One entry for each local function slot, including imports.
    symbols: Vec<(Kind, usize)>,
}

pub(crate) fn charge(left: &mut usize, count: usize) -> Result<()> {
    *left = left
        .checked_sub(count)
        .ok_or("assembly item limit exceeded")?;
    Ok(())
}

fn compatible(a: &Function, b: &Function) -> bool {
    a.ret == b.ret
        && a.params
            .iter()
            .map(|p| p.1)
            .eq(b.params.iter().map(|p| p.1))
}

// Build one relocation array per object while all definition signatures are
// available. Laws reserve public spellings without becoming call targets.
fn resolve(modules: &[Module<'_>]) -> Result<Vec<Vec<Id>>> {
    let mut exports = HashMap::new();
    let mut next = 0;
    for m in modules {
        for (f, &(kind, line)) in m.program.functions.iter().zip(&m.symbols) {
            if kind == Kind::Import {
                continue;
            }
            if kind == Kind::Export && exports.insert(&f.name, Some((next, f))).is_some() {
                return Err(format!(
                    "{}:{line}: duplicate public symbol {}",
                    m.file, f.name
                ));
            }
            next += 1;
        }
        for law in &m.program.laws {
            if exports.insert(&law.name, None).is_some() {
                return Err(format!("{}: duplicate public symbol {}", m.file, law.name));
            }
        }
    }

    let mut maps = Vec::with_capacity(modules.len());
    let mut next = 0;
    for m in modules {
        let mut ids = Vec::with_capacity(m.symbols.len());
        for (f, &(kind, line)) in m.program.functions.iter().zip(&m.symbols) {
            if kind == Kind::Import {
                let Some(&Some((id, provider))) = exports.get(&f.name) else {
                    return Err(format!("{}:{line}: unresolved import {}", m.file, f.name));
                };
                if !compatible(f, provider) {
                    return Err(format!(
                        "{}:{line}: signature mismatch for {}",
                        m.file, f.name
                    ));
                }
                ids.push(id);
            } else {
                ids.push(next);
                next += 1;
            }
        }
        maps.push(ids);
    }
    Ok(maps)
}

fn relocate(f: &mut Function, ids: &[Id]) -> Result<()> {
    for inst in &mut f.body {
        if let Inst::Call(id, _) = inst {
            *id = *ids.get(*id).ok_or("invalid local relocation")?;
        }
    }
    Ok(())
}

/// Link named assembly sources as a closed program. Verify each file under
/// its own declarations, then recheck the combined call graph and all types.
pub fn link(sources: &[(&str, &str)]) -> Result<Program> {
    if sources.is_empty() {
        return Err("expected an assembly module".into());
    }
    let mut bytes = MAX_BYTES;
    let mut items = MAX_ITEMS;
    let mut modules = Vec::new();
    for &(file, text) in sources {
        bytes = bytes
            .checked_sub(text.len())
            .ok_or("assembly exceeds 16 MiB")?;
        charge(&mut items, 1)?;
        modules.push(parse::module(file, text, &mut items)?);
    }

    let maps = resolve(&modules)?;
    let mut p = Program::default();
    for (module, ids) in modules.into_iter().zip(maps) {
        for (mut f, (kind, _)) in module.program.functions.into_iter().zip(module.symbols) {
            if kind == Kind::Import {
                continue;
            }
            if kind == Kind::Private {
                f.name = format!("${}", p.functions.len());
            }
            relocate(&mut f, &ids)?;
            p.functions.push(f);
        }
        for mut law in module.program.laws {
            relocate(&mut law, &ids)?;
            p.laws.push(law);
        }
    }
    p.validate()?;
    Ok(p)
}

pub(crate) const OPCODES: &[(Op, &str)] = &[
    (Op::Add, "add"),
    (Op::Sub, "sub"),
    (Op::Mul, "mul"),
    (Op::And, "and"),
    (Op::Or, "or"),
    (Op::Xor, "xor"),
    (Op::Eq, "eq"),
    (Op::Ne, "ne"),
    (Op::Lt, "lt"),
    (Op::Le, "le"),
    (Op::Gt, "gt"),
    (Op::Ge, "ge"),
];

pub(crate) fn valid_name(name: &str) -> bool {
    matches!(
        name.as_bytes().first(),
        Some(b'a'..=b'z' | b'A'..=b'Z' | b'_')
    ) && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn emit_body(p: &Program, f: &Function, dst: &mut String, budget: &mut usize) -> Result<()> {
    charge(budget, f.params.len())?;
    charge(budget, f.body.len())?;
    for (i, (name, ty)) in f.params.iter().enumerate() {
        if !valid_name(name) {
            return Err("invalid assembly parameter name".into());
        }
        if i != 0 {
            dst.push_str(", ");
        }
        let _ = write!(dst, "{name}:{ty}");
        if dst.len() > MAX_BYTES {
            return Err("assembly exceeds 16 MiB".into());
        }
    }
    let _ = writeln!(dst, ") -> {}", f.ret);
    for (offset, inst) in f.body.iter().enumerate() {
        let _ = write!(dst, "  %{} = ", f.params.len() + offset);
        match inst {
            Inst::Word(x) => {
                let _ = writeln!(dst, "word {x}");
            }
            Inst::Bit(b) => {
                let _ = writeln!(dst, "bit {b}");
            }
            Inst::Binary(op, a, b) => {
                let (_, name) = OPCODES
                    .iter()
                    .find(|(key, _)| key == op)
                    .ok_or("invalid opcode")?;
                let _ = writeln!(dst, "{name} %{a} %{b}");
            }
            Inst::Select(c, a, b) => {
                let _ = writeln!(dst, "select %{c} %{a} %{b}");
            }
            Inst::Call(id, args) => {
                charge(budget, args.len())?;
                let _ = write!(dst, "call {}(", p.functions[*id].name);
                for (i, arg) in args.iter().enumerate() {
                    if i != 0 {
                        dst.push_str(", ");
                    }
                    let _ = write!(dst, "%{arg}");
                }
                dst.push_str(")\n");
            }
        }
        if dst.len() > MAX_BYTES {
            return Err("assembly exceeds 16 MiB".into());
        }
    }
    let _ = writeln!(dst, "  return %{}\nend", f.result);
    if dst.len() > MAX_BYTES {
        return Err("assembly exceeds 16 MiB".into());
    }
    Ok(())
}

/// Emit one flat, re-linkable module. Generated private names retain their
/// visibility, including after canonical re-emission of a linked program.
pub fn emit(p: &Program) -> Result<String> {
    p.validate()?;
    let mut text = String::from("sator 1\n");
    let mut budget = MAX_ITEMS - 1;
    for (index, f) in p.functions.iter().chain(&p.laws).enumerate() {
        charge(&mut budget, 1)?;
        let kind = if index < p.functions.len() && f.name.starts_with('$') {
            if f.name != format!("${index}") {
                return Err("malformed internal assembly name".into());
            }
            "private"
        } else {
            if !valid_name(&f.name) {
                return Err("invalid assembly symbol".into());
            }
            if index < p.functions.len() {
                "export"
            } else {
                "law"
            }
        };
        let _ = write!(text, "\n{kind} {}(", f.name);
        emit_body(p, f, &mut text, &mut budget)?;
    }
    Ok(text)
}

#[cfg(test)]
mod tests;
