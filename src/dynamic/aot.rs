//! Standalone recursive executable. Emit a typed installer per definition.
//! Direct calls share the ordinary graph operation and reducer. See
//! proof/DynamicAot.lean for the composition and dispatch argument.

use super::{Action, Definition, Limits, Module, PortKind, Result, Rule, Ty};
use crate::assembly::MAX_BYTES;
use std::fmt::Write;

pub(super) mod parallel;

const MAX_DEFINITIONS: usize = 2048;
const MAX_ACTIONS: usize = 16_384;
const CHUNK: usize = 64;

fn embed(dst: &mut String, name: &str, src: &str) {
    let _ = writeln!(dst, "pub mod {name} {{");
    // The shared runtime sources keep their optional test modules at EOF.
    for line in src.lines().take_while(|s| *s != "#[cfg(test)]") {
        dst.push_str(line);
        dst.push('\n');
    }
    dst.push_str("}\n");
}

fn kind(ty: PortKind) -> &'static str {
    match ty {
        PortKind::Scalar(Ty::U32) => "WORD",
        PortKind::Scalar(Ty::Bool) => "BIT",
        PortKind::Fn => "PortKind::Fn",
        PortKind::Tick => "PortKind::Tick",
    }
}

fn action(dst: &mut String, step: &Action) {
    dst.push_str("    g.action(w, Rule::");
    match step.rule {
        Rule::Literal(ty, x) => {
            let _ = write!(dst, "Literal(Ty::{ty:?}, {x})");
        }
        Rule::Binary(op) => {
            let _ = write!(dst, "Binary(ir::Op::{op:?})");
        }
        Rule::Select => dst.push_str("Select"),
        Rule::Copy => dst.push_str("Copy"),
        Rule::Erase => dst.push_str("Erase"),
        Rule::Call(id) => {
            let _ = write!(dst, "Call({id})");
        }
        Rule::Branch(yes, no) => {
            let _ = write!(dst, "Branch({yes}, {no})");
        }
        Rule::Bind(id) => {
            let _ = write!(dst, "Bind({id})");
        }
        Rule::Apply => dst.push_str("Apply"),
        Rule::Output => dst.push_str("Output"),
    }
    dst.push_str(", &[");
    for arg in &step.inputs {
        let _ = write!(
            dst,
            "Input {{ wire: {}, kind: {} }},",
            arg.wire,
            kind(arg.kind)
        );
    }
    match step.output {
        Some(ty) => {
            let _ = writeln!(dst, "], Some({}))?;", kind(ty));
        }
        None => dst.push_str("], None)?;\n"),
    }
}

fn expand(dst: &mut String, id: usize, def: &Definition) {
    for (chunk, body) in def.body.chunks(CHUNK).enumerate() {
        let _ = writeln!(dst,
            "fn part_{id}_{chunk}(g: &mut machine::Machine, w: &mut Vec<machine::End>) -> Result<()> {{");
        for step in body {
            action(dst, step);
        }
        dst.push_str("    Ok(())\n}\n");
    }
    let _ = writeln!(
        dst,
        "fn net_{id}(_g: &mut machine::Machine, _w: &mut Vec<machine::End>) -> Result<()> {{"
    );
    for index in 0..def.body.len().div_ceil(CHUNK) {
        let _ = writeln!(dst, "    part_{id}_{index}(_g, _w)?;");
    }
    dst.push_str("    Ok(())\n}\n");
}

impl Module {
    pub(super) fn check_native_size(&self) -> Result<()> {
        if self.len() > MAX_DEFINITIONS
            || self.definitions.iter().map(|f| f.body.len()).sum::<usize>() > MAX_ACTIONS
        {
            return Err("standalone net exceeds 2048 definitions or 16384 actions".into());
        }
        Ok(())
    }

    /// Generate standalone Rust 2021 source for a scalar-facing entry.
    /// Only checked numeric ids and compiler-authored spellings are emitted.
    pub fn rust(&self, entry: &str, limits: Limits) -> Result<String> {
        let slot = self.entry(entry, limits)?;
        let def = &self.definitions[slot];
        if !matches!(def.ret, PortKind::Scalar(_))
            || def.params.iter().any(|k| !matches!(k, PortKind::Scalar(_)))
        {
            return Err("standalone net entry requires scalar arguments and result".into());
        }
        self.check_native_size()?;
        let mut dst = String::from("#![forbid(unsafe_code)]\n");
        embed(&mut dst, "arena", include_str!("../arena.rs"));
        embed(&mut dst, "ir", include_str!("../ir.rs"));
        embed(&mut dst, "runtime", include_str!("runtime.rs"));
        embed(&mut dst, "storage", include_str!("storage.rs"));
        embed(&mut dst, "machine", include_str!("machine.rs"));
        dst.push_str(PRELUDE);
        for (id, f) in self.definitions.iter().enumerate() {
            expand(&mut dst, id, f);
            if dst.len() > MAX_BYTES {
                return Err("standalone source exceeds 16 MiB".into());
            }
        }
        dst.push_str("static PROGRAM: Module = Module { definitions: &[\n");
        for (id, f) in self.definitions.iter().enumerate() {
            dst.push_str("    Definition { params: &[");
            for &ty in &f.params {
                dst.push_str(kind(ty));
                dst.push(',');
            }
            let _ = writeln!(
                dst,
                "], ret: {}, nodes: {}, result: {}, code: net_{id} }},",
                kind(f.ret),
                f.nodes,
                f.result
            );
        }
        dst.push_str("] };\n");
        let _ = writeln!(dst, "const ENTRY: Id = {slot};");
        driver(
            dst,
            limits,
            "machine::run(&PROGRAM, ENTRY, &args, BUDGET).map(|(answer, _)| answer)",
        )
    }
}

fn driver(mut dst: String, limits: Limits, invoke: &str) -> Result<String> {
    let _ = writeln!(
        dst,
        "const BUDGET: Limits = Limits {{ nodes: {}, steps: {} }};",
        limits.nodes, limits.steps
    );
    dst.push_str(ARGUMENTS);
    let _ = writeln!(dst, "    {invoke}");
    dst.push_str(DRIVER);
    if dst.len() > MAX_BYTES {
        return Err("standalone source exceeds 16 MiB".into());
    }
    Ok(dst)
}

const PRELUDE: &str = r#"
use ir::{Id, Ty};
use runtime::*;

struct Module {
    definitions: &'static [Definition],
}

struct Definition {
    params: &'static [PortKind],
    ret: PortKind,
    nodes: usize,
    result: Id,
    code: fn(&mut machine::Machine, &mut Vec<machine::End>) -> Result<()>,
}

impl Definition {
    fn expand(&self, graph: &mut machine::Machine, wires: &mut Vec<machine::End>) -> Result<()> {
        (self.code)(graph,wires)
    }
}
"#;

const ARGUMENTS: &str = r#"
fn evaluate() -> Result<u32> {
    let mut args = Vec::new();
    for arg in std::env::args_os().skip(1) {
        if args.len() == MAX_ARITY {
            return Err("too many net arguments".into());
        }
        let v = arg.to_str().ok_or("invalid unsigned argument")?
            .parse::<u32>().map_err(|_| "invalid unsigned argument")?;
        args.push(v);
    }
"#;

const DRIVER: &str = r#"}

fn main() -> std::process::ExitCode {
    use std::io::Write;
    match evaluate() {
        Ok(answer) if writeln!(std::io::stdout().lock(),"{answer}").is_ok() => std::process::ExitCode::SUCCESS,
        Ok(_) => std::process::ExitCode::FAILURE,
        Err(message) => {
            let _ = writeln!(std::io::stderr().lock(),"{message}");
            std::process::ExitCode::FAILURE
        }
    }
}
"#;
