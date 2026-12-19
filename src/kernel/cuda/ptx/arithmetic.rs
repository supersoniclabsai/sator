use super::{Emitter, Expr, Node, Result, Ty, Value};

impl Emitter<'_> {
    pub(super) fn canonical(&mut self, x: &str) -> Result<String> {
        let nan = self.pred("nan.f32", format_args!("{x}, {x}"))?;
        self.word("selp.b32", format_args!("0x7fc00000, {x}, {nan}"))
    }

    fn binary(&mut self, op: &str, a: &Expr, b: &Expr) -> Result<Value> {
        if op == "&&" || op == "||" {
            return self.select(
                a,
                (op == "&&").then_some(b),
                (op == "||").then_some(b),
                &Ty::Bool,
            );
        }
        if matches!(a.ty, Ty::U64 | Ty::I64) {
            return self.binary_u64(op, a, b);
        }
        if a.ty == Ty::F64 {
            return self.binary_double(op, a, b);
        }
        let x = self.expr(a)?.scalar()?;
        let mut y = if matches!(op, "<<" | ">>") && b.ty == Ty::U64 {
            self.expr(b)?
                .data()?
                .into_iter()
                .next()
                .ok_or("empty GPU shift count")?
        } else {
            self.expr(b)?.scalar()?
        };
        let fp = a.ty == Ty::F32;
        let op = match (op, fp) {
            ("+", true) => "add.rn.f32",
            ("-", true) => "sub.rn.f32",
            ("*", true) => "mul.rn.f32",
            ("/", true) => "div.rn.f32",
            ("%", true) => return Err("F32 remainder is outside the GPU profile".into()),
            ("+", false) => "add.u32",
            ("-", false) => "sub.u32",
            ("*", false) => "mul.lo.u32",
            ("&", false) => "and.b32",
            ("|", false) => "or.b32",
            ("^", false) => "xor.b32",
            ("<<" | ">>", false) => {
                y = self.word("and.b32", format_args!("{y}, 31"))?;
                if op == "<<" {
                    "shl.b32"
                } else if a.ty.signed() {
                    "shr.s32"
                } else {
                    "shr.u32"
                }
            }
            ("/" | "%", false) => {
                let bad = self.pred("eq.u32", format_args!("{y}, 0"))?;
                self.line(format_args!("@{bad} bra ZERO_DIVISOR;"))?;
                if a.ty.signed() {
                    return self.signed_div(32, op, &x, &y);
                }
                if op == "/" {
                    "div.u32"
                } else {
                    "rem.u32"
                }
            }
            _ => {
                let cmp = match op {
                    "==" => "eq",
                    "!=" if fp => "neu",
                    "!=" => "ne",
                    "<" => "lt",
                    "<=" => "le",
                    ">" => "gt",
                    ">=" => "ge",
                    _ => return Err("unknown PTX operation".into()),
                };
                let ty = if fp {
                    "f32"
                } else if a.ty.signed() {
                    "s32"
                } else {
                    "u32"
                };
                let test = self.pred(&format!("{cmp}.{ty}"), format_args!("{x}, {y}"))?;
                let v = self.word("selp.b32", format_args!("1, 0, {test}"))?;
                return Ok(Value::Data(vec![v]));
            }
        };
        Ok(Value::Data(vec![self.word(op, format_args!("{x}, {y}"))?]))
    }

    fn builtin(&mut self, name: &str, args: &[Expr], ty: &Ty) -> Result<Value> {
        match name {
            "select" => return self.select(&args[0], Some(&args[1]), Some(&args[2]), ty),
            "pack" => {
                let mut words = Vec::new();
                for arg in args {
                    words.extend(self.expr(arg)?.data()?);
                }
                return Ok(Value::Data(words));
            }
            "len" => return Ok(Value::Data(vec![self.expr(&args[0])?.slice()?.len])),
            "buffer" => return self.buffer(args),
            _ => {}
        }
        if ty.signed() || args[0].ty.signed() {
            return self.signed_builtin(name, args, ty);
        }
        if *ty == Ty::U64 || args[0].ty == Ty::U64 {
            return self.u64_builtin(name, args);
        }
        let name = match name {
            "U32" | "F32" | "F64" if *ty == args[0].ty => return self.expr(&args[0]),
            "U32" => "word",
            "F32" => "float",
            "F64" => "double",
            _ => name,
        };
        if *ty == Ty::F64 || args[0].ty == Ty::F64 {
            return self.double_builtin(name, args);
        }
        let x = self.expr(&args[0])?.scalar()?;
        let v = match name {
            "as_float" => x,
            "bits" => self.canonical(&x)?,
            "float" => self.word("cvt.rn.f32.u32", x)?,
            "word" => {
                let keep = self.pred("gt.f32", format_args!("{x}, 0f00000000"))?;
                let high = self.pred("ge.f32", format_args!("{x}, 0f4f800000"))?;
                let bits = self.word("cvt.rzi.u32.f32", &x)?;
                let clipped = self.word("selp.b32", format_args!("0xffffffff, {bits}, {high}"))?;
                self.word("selp.b32", format_args!("{clipped}, 0, {keep}"))?
            }
            "abs" => self.word("abs.f32", x)?,
            "sqrt" => self.word("sqrt.rn.f32", x)?,
            "min" | "max" => {
                let y = self.expr(&args[1])?.scalar()?;
                if ty == &Ty::F32 {
                    let cmp = if name == "min" { "le.f32" } else { "ge.f32" };
                    let prefer = self.pred(cmp, format_args!("{x}, {y}"))?;
                    let first_nan = self.pred("nan.f32", format_args!("{x}, {x}"))?;
                    let second_nan = self.pred("nan.f32", format_args!("{y}, {y}"))?;
                    let ordered = self.word("selp.b32", format_args!("{x}, {y}, {prefer}"))?;
                    let right =
                        self.word("selp.b32", format_args!("{x}, {ordered}, {second_nan}"))?;
                    self.word("selp.b32", format_args!("{y}, {right}, {first_nan}"))?
                } else {
                    self.word(&format!("{name}.u32"), format_args!("{x}, {y}"))?
                }
            }
            _ => return Err("unsupported PTX builtin".into()),
        };
        Ok(Value::Data(vec![v]))
    }

    pub(super) fn expr(&mut self, e: &Expr) -> Result<Value> {
        self.nesting += 1;
        if self.nesting > 128 {
            return Err("GPU expression nesting exceeds limit".into());
        }
        let result = self.expression(e);
        self.nesting -= 1;
        result
    }
    fn expression(&mut self, e: &Expr) -> Result<Value> {
        let x = match &e.kind {
            Node::BigNat(_) => return Err("Nat is outside the fixed-width GPU profile".into()),
            Node::Word(v) => self.word("mov.b32", v)?,
            Node::WideWord(v) => {
                return Ok(Value::Data(vec![
                    self.word("mov.b32", *v as u32)?,
                    self.word("mov.b32", *v >> 32)?,
                ]))
            }
            Node::Double(v) => {
                return Ok(Value::Data(vec![
                    self.word("mov.b32", v.to_bits() as u32)?,
                    self.word("mov.b32", v.to_bits() >> 32)?,
                ]))
            }
            Node::Float(v) => self.word("mov.b32", format_args!("0x{:08x}", v.to_bits()))?,
            Node::Bool(v) => self.word("mov.b32", u8::from(*v))?,
            Node::Var(name) => return self.lookup(name),
            Node::Unary(op, a) if matches!(a.ty, Ty::U64 | Ty::I64) => {
                return self.u64_builtin(op, std::slice::from_ref(a));
            }
            Node::Unary(_, a) if a.ty == Ty::F64 => {
                return self.double_builtin("neg", std::slice::from_ref(a))
            }
            Node::Unary(op, a) => {
                let x = self.expr(a)?.scalar()?;
                match op.as_str() {
                    "!" => self.word("xor.b32", format_args!("{x}, 1"))?,
                    "~" => self.word("not.b32", x)?,
                    "-" if a.ty == Ty::F32 => self.word("neg.f32", x)?,
                    "-" if a.ty.signed() => self.word("sub.u32", format_args!("0, {x}"))?,
                    "-" => self.word("neg.s32", x)?,
                    _ => return Err("unknown PTX unary operator".into()),
                }
            }
            Node::Binary(op, a, b) => return self.binary(op, a, b),
            Node::Field(base, i) => {
                let Ty::Tuple(ts) = &base.ty else {
                    return Err("invalid PTX field".into());
                };
                let at = ts[..*i].iter().map(super::fields).sum::<Result<usize>>()?;
                let words = self.expr(base)?.data()?;
                return Ok(Value::Data(words[at..at + super::fields(&e.ty)?].to_vec()));
            }
            Node::Index(a, i) => return self.read_index(a, i, &e.ty),
            Node::Builtin(name, args) => return self.builtin(name, args, &e.ty),
            Node::Call(id, args) => {
                let args = args
                    .iter()
                    .map(|arg| self.expr(arg))
                    .collect::<Result<_>>()?;
                return self.invoke(*id, args);
            }
            Node::Parallel { .. } => return Err("nested GPU dispatch".into()),
        };
        Ok(Value::Data(vec![x]))
    }
}
