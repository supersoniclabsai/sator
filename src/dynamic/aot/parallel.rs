//! Emit a pure initializer and join for each admitted frame. Child sites
//! use the same wire indices and arguments as the interpreted CPU plan.
use super::{driver, embed, Limits, Result, Rule};
use crate::dynamic::{
    fork::{Plan, Step},
    parallel::Code,
};
use std::fmt::Write;

fn steps(out: &mut String, body: &[Step]) {
    for s in body {
        let dst = s.out;
        match (s.rule, s.inputs.as_slice()) {
            (Rule::Literal(_, n), []) => {
                let _ = writeln!(out, "w[{dst}] = {n};");
            }
            (Rule::Binary(op), [a, b]) => {
                let _ = writeln!(out, "w[{dst}] = ir::Op::{op:?}.eval(w[{a}],w[{b}]);");
            }
            (Rule::Copy, [a]) => {
                let _ = writeln!(out, "w[{dst}] = w[{a}]; w[{}] = w[{a}];", dst + 1);
            }
            (Rule::Select, [g, a, b]) => {
                let _ = writeln!(
                    out,
                    "w[{dst}] = if w[{g}] == 1 {{ w[{a}] }} else {{ w[{b}] }};"
                );
            }
            (Rule::Erase, [_]) => {}
            _ => unreachable!("checked scalar step"),
        }
    }
}

pub(in crate::dynamic) fn emit(plan: &Plan, limits: Limits) -> Result<String> {
    let mut out = String::from("#![forbid(unsafe_code)]\n");
    embed(&mut out, "ir", include_str!("../../ir.rs"));
    embed(&mut out, "runtime", include_str!("../runtime.rs"));
    embed(&mut out, "parallel", include_str!("../parallel.rs"));
    out.push_str("use runtime::*;\nuse parallel::{Shape,Query};\nstruct Program;\n");
    out.push_str("impl parallel::Code for Program {\n");
    out.push_str("const LOCAL_FRAMES: bool = true;\n");
    let _ = writeln!(
        out,
        "fn max_nodes(&self) -> usize {{ {} }}",
        plan.max_nodes()
    );
    let _ = writeln!(
        out,
        "fn bool_mask(&self) -> usize {{ {} }}",
        plan.bool_mask()
    );
    out.push_str("fn shape(&self, id:usize) -> Shape { const TABLE:&[Shape] = &[\n");
    for id in 0..plan.defs.len() {
        let s = plan.shape(id);
        let _ = writeln!(
            out,
            "Shape {{inputs:{},calls:{},tail:{},nodes:{},wires:{},cost:{}}},",
            s.inputs, s.calls, s.tail, s.nodes, s.wires, s.cost
        );
    }
    out.push_str("]; TABLE[id] }\n");
    out.push_str("fn init(&self, id:usize, w:&mut [u32]) { let _ = &w; match id {\n");
    for (id, frame) in plan.defs.iter().enumerate() {
        let _ = writeln!(out, "{id} => {{");
        steps(&mut out, &frame.init);
        out.push_str("}\n");
    }
    out.push_str("_ => unreachable!(), } }\n");
    out.push_str("fn child(&self, id:usize, site:usize, w:&[u32]) -> Query { let _ = w;\n");
    out.push_str("match (id,site) {\n");
    for (id, frame) in plan.defs.iter().enumerate() {
        for (site, call) in frame.calls.iter().enumerate() {
            let _ = write!(out, "({id},{site}) => Query {{ id: ");
            let yes = call.target;
            if let Some((guard, no)) = call.branch {
                let _ = write!(out, "if w[{guard}] == 1 {{ {yes} }} else {{ {no} }}");
            } else {
                let _ = write!(out, "{yes}");
            }
            let _ = write!(out, ", out:{}, args:[", call.out);
            for arg in &call.args {
                let _ = write!(out, "w[{arg}],");
            }
            for _ in call.args.len()..crate::dynamic::MAX_ARITY {
                out.push_str("0,");
            }
            out.push_str("] },\n");
        }
    }
    out.push_str("_ => unreachable!(), } }\n");
    out.push_str("fn finish(&self, id:usize, w:&mut [u32]) -> u32 { match id {\n");
    for (id, frame) in plan.defs.iter().enumerate() {
        let _ = writeln!(out, "{id} => {{");
        steps(&mut out, &frame.finish);
        let _ = writeln!(out, "w[{}] }}", frame.result);
    }
    out.push_str("_ => unreachable!(), } }\n}\n");
    driver(out, limits, "parallel::run(&Program, &args, BUDGET)")
}
