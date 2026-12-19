//! Data-only serialization of the checked kernel tree. The independent
//! checker parses the original files and reconstructs both this tree and
//! the complete output of Module::rust.
use super::{Expr, Module, Node, Result, Stmt, Ty};
use std::fmt::Write;

fn width(ty: &Ty) -> Result<u8> {
    match ty {
        Ty::Bool => Ok(0),
        Ty::U32 => Ok(32),
        Ty::F64 => Ok(64),
        _ => Err("binary64 observations support only Bool, U32 and F64".into()),
    }
}

fn list(out: &mut String, args: &[Expr]) -> Result<()> {
    out.push('(');
    for (i, x) in args.iter().enumerate() {
        if i != 0 {
            out.push(',');
        }
        expr(out, x)?;
    }
    out.push(')');
    Ok(())
}

fn expr(out: &mut String, e: &Expr) -> Result<()> {
    write!(out, "{}:", width(&e.ty)?).unwrap();
    match &e.kind {
        Node::Word(v) => write!(out, "{v}").unwrap(),
        Node::Double(v) => write!(out, "{}", v.to_bits()).unwrap(),
        Node::Bool(v) => write!(out, "{}", u8::from(*v)).unwrap(),
        Node::Var(v) => write!(out, "${v}").unwrap(),
        Node::Unary(op, a) if op != "~" => {
            out.push_str(op);
            list(out, std::slice::from_ref(a))?;
        }
        Node::Binary(op, a, b) if !matches!(op.as_str(), "<<" | ">>") => {
            write!(out, "{op}(").unwrap();
            expr(out, a)?;
            out.push(',');
            expr(out, b)?;
            out.push(')');
        }
        Node::Builtin(op, args) => {
            out.push_str(op);
            list(out, args)?;
        }
        Node::Call(id, args) => {
            write!(out, "@{id}").unwrap();
            list(out, args)?;
        }
        _ => return Err("unsupported expression in binary64 observation".into()),
    }
    Ok(())
}

fn block(out: &mut String, body: &[Stmt]) -> Result<()> {
    let Some((tail, body)) = body.split_last() else {
        return Err("expected a returning binary64 branch".into());
    };
    for stmt in body {
        let Stmt::Let(name, value) = stmt else {
            return Err("binary64 observations require immutable bindings".into());
        };
        write!(out, "{name}=").unwrap();
        expr(out, value)?;
        out.push('\n');
    }
    match tail {
        Stmt::Return(Some(x)) => {
            out.push_str("return ");
            expr(out, x)?;
            out.push('\n');
        }
        Stmt::If(c, yes, no) => {
            out.push_str("if ");
            expr(out, c)?;
            out.push('\n');
            block(out, yes)?;
            out.push_str("else\n");
            block(out, no)?;
            out.push_str("end\n");
        }
        _ => return Err("expected return or two returning branches".into()),
    }
    Ok(())
}

impl Module {
    pub(crate) fn float_tree(&self, entry: &str) -> Result<String> {
        self.entry(entry)?;
        if !self.laws.is_empty() || self.functions.iter().any(|f| f.signature.active()) {
            return Err("induction and dependent signatures require separate proofs".into());
        }
        let mut out = format!("SATOR binary64 1 {entry}\n");
        for f in &self.functions {
            write!(out, "{}(", f.name).unwrap();
            for (i, (v, t)) in f.params.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write!(out, "{v}:{}", width(t)?).unwrap();
            }
            writeln!(out, "):{}", width(&f.ret)?).unwrap();
            block(&mut out, &f.body)?;
            out.push_str("end\n");
        }
        Ok(out)
    }
}
