//! Route the total, immutable fragment of a checked kernel tree through
//! the scalar backends. This does not certify the general Rust/CUDA emitters.
use super::{Expr, Module, Node, Result, Stmt, Ty};
use std::fmt::Write;

fn scalar(t: &Ty) -> Result<&'static str> {
    match t {
        Ty::Bool => Ok("Bool"),
        Ty::U32 => Ok("U32"),
        _ => Err("unsupported kernel type in scalar evidence".into()),
    }
}

impl Module {
    // Fully parenthesize the tree. Kernel comparison precedence differs
    // from scalar precedence, so copying the original tokens is incorrect.
    fn expression(&self, e: &Expr) -> Result<String> {
        scalar(&e.ty)?;
        Ok(match &e.kind {
            Node::Word(n) => n.to_string(),
            Node::Bool(b) => b.to_string(),
            Node::Var(v) => v.clone(),
            Node::Binary(op, x, y) => {
                let op = match op.as_str() {
                    "&&" => "&",
                    "||" => "|",
                    op @ ("+" | "-" | "*" | "&" | "^" | "|" | "==" | "!=" | "<" | ">" | "<="
                    | ">=") => op,
                    _ => return Err("unsupported kernel operator in scalar evidence".into()),
                };
                format!("({} {op} {})", self.expression(x)?, self.expression(y)?)
            }
            Node::Call(id, args) => {
                let args = args
                    .iter()
                    .map(|x| self.expression(x))
                    .collect::<Result<Vec<_>>>()?;
                format!("{}({})", self.functions[*id].name, args.join(","))
            }
            _ => return Err("unsupported kernel expression in scalar evidence".into()),
        })
    }

    fn scalar_block(&self, body: &[Stmt], s: &mut String) -> Result<()> {
        let (tail, lets) = body.split_last().ok_or("expected a kernel return")?;
        for stmt in lets {
            let Stmt::Let(key, value) = stmt else {
                return Err("only immutable bindings before a kernel return are supported".into());
            };
            writeln!(s, "{key} = {}", self.expression(value)?).unwrap();
        }
        match tail {
            Stmt::Return(Some(x)) => writeln!(s, "{}", self.expression(x)?).unwrap(),
            Stmt::If(c, a, b) => {
                writeln!(s, "if {}", self.expression(c)?).unwrap();
                self.scalar_block(a, s)?;
                s.push_str("else\n");
                self.scalar_block(b, s)?;
                s.push_str("end\n");
            }
            _ => return Err("unsupported kernel exit in scalar evidence".into()),
        }
        Ok(())
    }

    pub(crate) fn scalar_source(&self) -> Result<String> {
        if !self.laws.is_empty() {
            return Err("kernel induction requires a separate proof".into());
        }
        let mut s = String::new();
        for f in &self.functions {
            if f.signature.active() {
                return Err("dependent types are unsupported in scalar evidence".into());
            }
            write!(s, "def {}(", f.name).unwrap();
            for (i, (name, t)) in f.params.iter().enumerate() {
                if i > 0 {
                    s.push(',');
                }
                write!(s, "{name}:{}", scalar(t)?).unwrap();
            }
            writeln!(s, "):{}", scalar(&f.ret)?).unwrap();
            self.scalar_block(&f.body, &mut s)?;
            s.push_str("end\n");
        }
        Ok(s)
    }
}
