//! Render the resolved service into one Rust translation unit. The
//! request-facing modules are shared verbatim with the in-process server.

use super::{compile, http, Result, Service};
use crate::ir::{Function, Inst, Op, Program, Ty};
use std::fmt::Write;
use std::net::{Ipv4Addr, SocketAddr};

/// Compile a route preamble and pure definitions to standalone Rust.
/// To apply law checks or a reviewed contract, prepare a [Service], verify
/// its [Service::program], and then call [Service::standalone] on it.
pub fn standalone(sources: &[(&str, &str)], bind: &str, workers: usize) -> Result<String> {
    compile(sources)?.standalone(bind, workers)
}

fn endpoint(bind: &str) -> Result<SocketAddr> {
    if let Some((name, port)) = bind.split_once(':') {
        if name.eq_ignore_ascii_case("localhost") && port.bytes().all(|b| b.is_ascii_digit()) {
            if let Ok(port) = port.parse::<u16>() {
                return Ok(SocketAddr::from((Ipv4Addr::LOCALHOST, port)));
            }
        }
    }
    bind.parse().map_err(|_| {
        "standalone service needs an IPv4, bracketed IPv6 or localhost address with port".into()
    })
}

fn operand(op: Op, a: usize, b: usize) -> String {
    match op {
        Op::Add => format!("_v{a}.wrapping_add(_v{b})"),
        Op::Sub => format!("_v{a}.wrapping_sub(_v{b})"),
        Op::Mul => format!("_v{a}.wrapping_mul(_v{b})"),
        Op::And => format!("_v{a} & _v{b}"),
        Op::Or => format!("_v{a} | _v{b}"),
        Op::Xor => format!("_v{a} ^ _v{b}"),
        Op::Eq => format!("u32::from(_v{a} == _v{b})"),
        Op::Ne => format!("u32::from(_v{a} != _v{b})"),
        Op::Lt => format!("u32::from(_v{a} < _v{b})"),
        Op::Le => format!("u32::from(_v{a} <= _v{b})"),
        Op::Gt => format!("u32::from(_v{a} > _v{b})"),
        Op::Ge => format!("u32::from(_v{a} >= _v{b})"),
    }
}

fn handler(source: &mut String, i: usize, f: &Function) -> Result<()> {
    f.types(&Program::default())?;
    let _ = writeln!(source, "fn st_{i}(args:&[u32])->Option<u32> {{");
    source.push_str("    let &[");
    for j in 0..f.params.len() {
        let _ = write!(source, "_v{j},");
    }
    source.push_str("] = args else { return None };\n");
    for (j, inst) in f.body.iter().enumerate() {
        let expr = match *inst {
            Inst::Word(n) => format!("{n}u32"),
            Inst::Bit(x) => format!("{}u32", u32::from(x)),
            Inst::Binary(op, a, b) => operand(op, a, b),
            Inst::Select(c, y, n) => format!("if _v{c} == 1 {{ _v{y} }} else {{ _v{n} }}"),
            Inst::Call(..) => return Err("unresolved service handler call".into()),
        };
        let _ = writeln!(source, "    let _v{} = {expr};", j + f.params.len());
    }
    let _ = writeln!(source, "    Some(_v{})\n}}", f.result);
    Ok(())
}

// Only data crosses the naming boundary. The checked source identifiers
// and route paths never become Rust identifiers or Rust syntax.
fn bytes(s: &str) -> String {
    format!("name(vec!{:?})?", s.as_bytes())
}

fn ty(t: Ty) -> &'static str {
    match t {
        Ty::U32 => "Ty::U32",
        Ty::Bool => "Ty::Bool",
    }
}

impl Service {
    /// Emit the exact already-compiled route table and method bodies.
    /// The resulting executable accepts no command-line arguments.
    pub fn standalone(&self, bind: &str, workers: usize) -> Result<String> {
        let addr = endpoint(bind)?;
        http::validate_workers(workers).map_err(|e| e.to_string())?;
        let mut output = String::from("#![forbid(unsafe_code)]\n");
        for (name, code) in [
            ("scan", include_str!("scan.rs")),
            ("form", include_str!("form.rs")),
            ("http", include_str!("http.rs")),
            ("dispatch", include_str!("dispatch.rs")),
        ] {
            let _ = writeln!(output, "mod {name} {{\n{code}\n}}");
        }
        output.push_str(include_str!("runtime.rs"));
        output.push('\n');
        for (index, f) in self.handlers.iter().enumerate() {
            handler(&mut output, index, f)?;
        }
        output.push_str(
            "fn service() -> Result<Service,String> {\n    let mut routes=HashMap::new();\n",
        );
        let mut paths = self.routes.iter().collect::<Vec<_>>();
        paths.sort_unstable_by_key(|(path, _)| *path);
        for (path, methods) in paths {
            let _ = writeln!(
                output,
                "    routes.insert({}, Routes {{ get:{:?}, post:{:?} }});",
                bytes(path),
                methods.get,
                methods.post
            );
        }
        output.push_str("    let handlers=vec![\n");
        for (index, f) in self.handlers.iter().enumerate() {
            let _ = writeln!(
                output,
                "        Handler {{ arity:{}, lookup: |key| match key {{",
                f.params.len()
            );
            for (slot, (name, t)) in f.params.iter().enumerate() {
                let _ = writeln!(
                    output,
                    "            {:?} => Some(({slot},{})),",
                    name.as_bytes(),
                    ty(*t)
                );
            }
            let _ = writeln!(
                output,
                "            _ => None,\n        }}, ret:{}, run:st_{index} }},",
                ty(f.ret)
            );
        }
        output.push_str("    ];\n    Ok(Service { routes, handlers })\n}\n");
        let _ = writeln!(
            output,
            "fn main()->Result<(),String>{{ serve(service()?,{:?},{workers}) }}",
            addr.to_string()
        );
        Ok(output)
    }
}
