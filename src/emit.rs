//! Scalar targets share the call-free, specialized net.
use crate::ir::{Function, Inst, Op, Program, Ty};
use std::fmt::Write;

mod c;
mod encoding;
mod ptx;
pub(crate) mod wasm;

pub use c::{c, object_source};
pub use ptx::cuda;
pub use wasm::wasm;

pub(crate) fn validate(f: &Function) -> Result<Vec<Ty>, String> {
    // Never interpolate a display name from an untrusted object as target text.
    if f.name.is_empty()
        || f.name.len() > 255
        || !f
            .name
            .bytes()
            .all(|x| x.is_ascii_alphanumeric() || x == b'_')
    {
        return Err("invalid external name".into());
    }
    if f.params.len() + f.body.len() > 1 << 20 {
        return Err("target value limit exceeded".into());
    }
    f.types(&Program::default())
}

fn width(t: Ty) -> &'static str {
    match t {
        Ty::U32 => "[31:0] ",
        Ty::Bool => "",
    }
}
fn infix(op: Op) -> &'static str {
    match op {
        Op::Add => "+",
        Op::Sub => "-",
        Op::Mul => "*",
        Op::And => "&",
        Op::Or => "|",
        Op::Xor => "^",
        Op::Eq => "==",
        Op::Ne => "!=",
        Op::Lt => "<",
        Op::Le => "<=",
        Op::Gt => ">",
        Op::Ge => ">=",
    }
}

/// Combinational, unsigned, fixed-width Verilog-2005. Every intermediate
/// wire has its source width, including nested arithmetic in comparisons.
pub fn verilog(f: &Function) -> Result<String, String> {
    let types = validate(f)?;
    let mut s = format!("module st_{}(\n", f.name);
    for (i, (_, ty)) in f.params.iter().enumerate() {
        let _ = writeln!(s, "  input wire {}v{i},", width(*ty));
    }
    let _ = writeln!(s, "  output wire {}out\n);", width(f.ret));
    for (k, inst) in f.body.iter().enumerate() {
        let i = f.params.len() + k;
        let rhs = match *inst {
            Inst::Word(x) => format!("32'd{x}"),
            Inst::Bit(b) => format!("1'b{}", b as u8),
            Inst::Binary(op, a, b) => format!("v{a} {} v{b}", infix(op)),
            Inst::Select(c, y, n) => format!("v{c} ? v{y} : v{n}"),
            Inst::Call(..) => return Err("unresolved call in RTL".into()),
        };
        let _ = writeln!(s, "  wire {}v{i};\n  assign v{i} = {rhs};", width(types[i]));
    }
    let _ = writeln!(s, "  assign out = v{};\nendmodule", f.result);
    Ok(s)
}
