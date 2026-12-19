//! Plain integer literals take their width from a U64 target. Decimal
//! fractions are F32 unless explicitly read at F64 precision.
use super::{Expr, Node, Parser, Result, Token, Ty};

impl<'a> Parser<'a, '_> {
    // Parse a single decimal literal inside F64(...) directly as binary64.
    // An expression or a binding retains its previously established type.
    pub(super) fn double_literal(&mut self) -> Result<Option<Expr>> {
        let tokens = self.input.tokens;
        let minus = usize::from(self.input.peek().text == "-");
        if let Some([a, dot, _, end]) = tokens.get(minus..minus + 4) {
            if a.text.starts_with(|c: char| c.is_ascii_digit())
                && dot.text == "."
                && dot.pos == a.pos + a.text.len()
                && end.text == ")"
            {
                if minus != 0 {
                    self.input.next();
                }
                let token = self.input.next();
                let arg = self.literal(token, true)?;
                self.input.require(")")?;
                if arg.ty != Ty::F64 {
                    return self.input.fail("expected a binary64 decimal literal");
                }
                if minus == 0 {
                    return Ok(Some(arg));
                }
                return self
                    .make(token.pos, Ty::F64, Node::Unary("-".into(), Box::new(arg)))
                    .map(Some);
            }
        }
        Ok(None)
    }

    pub(super) fn literal(&mut self, token: Token<'a>, direct_f64: bool) -> Result<Expr> {
        let source = self.input.source;
        let text = token.text;
        let raw = text
            .strip_suffix("_u64")
            .or_else(|| text.strip_suffix("u64"))
            .unwrap_or(text);
        let explicit = raw != text;
        let word = |value: u64| {
            if explicit {
                (Ty::U64, Node::WideWord(value))
            } else if let Ok(small) = u32::try_from(value) {
                (Ty::U32, Node::Word(small))
            } else {
                // Reject unresolved overflow when the full expression is typed.
                (Ty::U32, Node::WideWord(value))
            }
        };
        if let Some(hex) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) {
            let value = u64::from_str_radix(hex, 16).map_err(|_| {
                source.error(token.pos, "invalid or overflowing hexadecimal literal")
            })?;
            let (ty, node) = word(value);
            return self.make(token.pos, ty, node);
        }
        if !raw.bytes().all(|b| b.is_ascii_digit()) {
            return Err(source.error(token.pos, "expected a decimal or hexadecimal literal"));
        }
        let dot = self.input.peek();
        if !explicit && dot.text == "." && dot.pos == token.pos + text.len() {
            self.input.next();
            let frac = self.input.next();
            let digits = frac
                .text
                .strip_suffix("_f64")
                .or_else(|| frac.text.strip_suffix("f64"))
                .unwrap_or(frac.text);
            if frac.pos != dot.pos + 1
                || digits.is_empty()
                || !digits.bytes().all(|b| b.is_ascii_digit())
            {
                return Err(
                    source.error(token.pos, "F32 literal requires contiguous decimal digits")
                );
            }
            let raw = &source.text[token.pos..frac.pos + digits.len()];
            if direct_f64 || digits.len() != frac.text.len() {
                let value = raw
                    .parse::<f64>()
                    .map_err(|_| source.error(token.pos, "invalid F64 literal"))?;
                if !value.is_finite() {
                    return Err(source.error(token.pos, "F64 literal overflow"));
                }
                return self.make(token.pos, Ty::F64, Node::Double(value));
            }
            let value = raw
                .parse::<f32>()
                .map_err(|_| source.error(token.pos, "invalid F32 literal"))?;
            if !value.is_finite() {
                return Err(source.error(token.pos, "F32 literal overflow"));
            }
            self.make(token.pos, Ty::F32, Node::Float(value))
        } else {
            let value = raw
                .parse::<u64>()
                .map_err(|_| source.error(token.pos, "unsigned literal overflow"))?;
            let (ty, node) = word(value);
            self.make(token.pos, ty, node)
        }
    }
}

fn plain(e: &Expr) -> bool {
    match &e.kind {
        Node::Word(_) | Node::WideWord(_) => true,
        Node::Unary(_, arg) => plain(arg),
        Node::Binary(op, a, b) => plain(a) && (matches!(op.as_str(), "<<" | ">>") || plain(b)),
        Node::Builtin(op, args) if matches!(op.as_str(), "min" | "max") => args.iter().all(plain),
        Node::Builtin(op, args) if op == "select" => plain(&args[1]) && plain(&args[2]),
        _ => false,
    }
}

pub(super) fn at_type(e: &mut Expr, expected: &Ty) {
    if e.ty == *expected {
        return;
    }
    if let Node::Builtin(name, args) = &mut e.kind {
        match (name.as_str(), expected) {
            ("buffer", Ty::Array(t)) => {
                at_type(&mut args[1], t);
                e.ty = Ty::Array(Box::new(args[1].ty.clone()));
                return;
            }
            ("pack", Ty::Tuple(ts)) if ts.len() == args.len() => {
                for (arg, t) in args.iter_mut().zip(ts) {
                    at_type(arg, t);
                }
                e.ty = Ty::Tuple(args.iter().map(|arg| arg.ty.clone()).collect());
                return;
            }
            _ => {}
        }
    }
    if !matches!((&e.ty, expected), (Ty::U32, Ty::U64)) || !plain(e) {
        return;
    }
    match &mut e.kind {
        Node::Word(w) => e.kind = Node::WideWord(u64::from(*w)),
        Node::WideWord(_) => {}
        Node::Unary(_, arg) => at_type(arg, expected),
        Node::Binary(op, a, b) => {
            at_type(a, expected);
            if !matches!(op.as_str(), "<<" | ">>") {
                at_type(b, expected);
            }
        }
        Node::Builtin(name, args) => {
            let start = usize::from(name == "select");
            for arg in &mut args[start..] {
                at_type(arg, expected);
            }
        }
        _ => return,
    }
    e.ty = expected.clone();
}

pub(super) fn pair(a: &mut Expr, b: &mut Expr) {
    if a.ty != b.ty {
        at_type(a, &b.ty);
        at_type(b, &a.ty);
    }
}

pub(super) fn check(e: &Expr) -> Result<()> {
    match &e.kind {
        Node::WideWord(_) if e.ty == Ty::U32 => Err("U32 literal overflow, use u64".into()),
        Node::Unary(_, arg) | Node::Field(arg, _) => check(arg),
        Node::Binary(_, a, b) | Node::Index(a, b) => check(a).and_then(|_| check(b)),
        Node::Builtin(_, args) | Node::Call(_, args) => args.iter().try_for_each(check),
        Node::Parallel { count, args, .. } => {
            check(count).and_then(|_| args.iter().try_for_each(check))
        }
        _ => Ok(()),
    }
}
