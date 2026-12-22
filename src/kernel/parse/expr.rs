use super::types::{self, array, binary, builtin, copyable, name, numeric, precedence};
use super::{literals, root, Access, Expr, Node, Parser, Result, Token, Ty, MAX_ARITY, MAX_DEPTH};

// The parser depth alone does not bound the resulting tree for chains of
// left-associative binary operations and repeated index or field accesses.
fn height(expr: &Expr) -> usize {
    let children = |args: &[Expr]| args.iter().map(height).max().unwrap_or(0);
    1 + match &expr.kind {
        Node::Unary(_, x) | Node::Field(x, _) => height(x),
        Node::Index(x, y) | Node::Binary(_, x, y) => height(x).max(height(y)),
        Node::Call(_, args) | Node::Builtin(_, args) => children(args),
        Node::Parallel { count, args, .. } => height(count).max(children(args)),
        _ => 0,
    }
}

impl<'a> Parser<'a, '_> {
    pub(super) fn make(&mut self, pos: usize, ty: Ty, kind: Node) -> Result<Expr> {
        let contextual = literals::contextual(&kind);
        let value = Expr {
            kind,
            ty,
            contextual,
        };
        self.budget
            .charge(&value.ty)
            .map_err(|e| self.input.source.error(pos, e))?;
        if height(&value) > MAX_DEPTH {
            return Err(self
                .input
                .source
                .error(pos, "expression tree depth limit exceeded"));
        }
        Ok(value)
    }

    pub(super) fn expr(&mut self, min: u8, depth: usize) -> Result<Expr> {
        if depth >= MAX_DEPTH {
            return self.input.fail("expression nesting limit exceeded");
        }
        let mut lhs = self.atom(depth)?;
        let mut comparison = false;
        loop {
            let op = self.input.peek();
            if self.input.take("[") {
                let mark = self.loans.len();
                if let Some(owner) = root(&lhs) {
                    self.loan(owner, false, false, op.pos)?;
                }
                let index = self.expr(1, depth + 1)?;
                self.loans.truncate(mark);
                self.input.require("]")?;
                let Some(element) = array(&lhs.ty) else {
                    return Err(self.input.source.error(op.pos, "index requires an array"));
                };
                if !literals::extent(&index) {
                    return Err(self.input.source.error(op.pos, "index must be U32"));
                }
                lhs = self.make(
                    op.pos,
                    element.clone(),
                    Node::Index(Box::new(lhs), Box::new(index)),
                )?;
                continue;
            }
            if self.input.take(".") {
                let field = self.input.next();
                let Ty::Tuple(types) = &lhs.ty else {
                    return Err(self
                        .input
                        .source
                        .error(op.pos, "field access requires a tuple"));
                };
                let id = field.text.parse::<usize>().map_err(|_| {
                    self.input
                        .source
                        .error(field.pos, "expected a tuple field number")
                })?;
                let ty = types.get(id).ok_or_else(|| {
                    self.input
                        .source
                        .error(field.pos, "tuple field out of range")
                })?;
                lhs = self.make(op.pos, ty.clone(), Node::Field(Box::new(lhs), id))?;
                continue;
            }
            let Some(prec) = precedence(op.text, self.implicit) else {
                break;
            };
            if prec < min {
                break;
            }
            if self.implicit && prec == 3 {
                if comparison {
                    return self.input.fail("chained comparisons require parentheses");
                }
                comparison = true;
            }
            self.input.next();
            let mut rhs = self.expr(prec + 1, depth + 1)?;
            if matches!(op.text, "<<" | ">>") {
                if rhs.ty == Ty::U32 && !literals::extent(&rhs) {
                    return self.input.fail("negative shift distance");
                }
                if rhs.ty == Ty::U64 {
                    literals::at_type(&mut lhs, &Ty::U64);
                }
            } else {
                literals::pair(&mut lhs, &mut rhs);
            }
            let ty = binary(op.text, &lhs.ty, &rhs.ty).ok_or_else(|| {
                self.input.source.error(
                    op.pos,
                    format_args!(
                        "'{}' does not accept {:?} and {:?}",
                        op.text, lhs.ty, rhs.ty
                    ),
                )
            })?;
            lhs = self.make(
                op.pos,
                ty,
                Node::Binary(op.text.into(), Box::new(lhs), Box::new(rhs)),
            )?;
        }
        Ok(lhs)
    }

    fn atom(&mut self, depth: usize) -> Result<Expr> {
        let token = self.input.next();
        let source = self.input.source;
        let text = token.text;
        match text {
            "(" => {
                let expr = self.expr(1, depth + 1)?;
                self.input.require(")")?;
                Ok(expr)
            }
            "!" | "~" | "-" => {
                let mut child = self.expr(11, depth + 1)?;
                if self.implicit
                    && text == "-"
                    && child.contextual
                    && matches!(child.ty, Ty::U32 | Ty::U64)
                {
                    literals::at_type(&mut child, &Ty::I32);
                }
                if !matches!(
                    (text, &child.ty),
                    ("!", Ty::Bool)
                        | ("~", Ty::U32 | Ty::U64 | Ty::I32 | Ty::I64)
                        | (
                            "-",
                            Ty::F32 | Ty::F64 | Ty::U32 | Ty::U64 | Ty::I32 | Ty::I64
                        )
                ) {
                    return Err(source.error(token.pos, "invalid unary operand"));
                }
                self.make(
                    token.pos,
                    child.ty.clone(),
                    Node::Unary(text.into(), Box::new(child)),
                )
            }
            "true" | "false" => self.make(token.pos, Ty::Bool, Node::Bool(text == "true")),
            _ if text.starts_with('"') => {
                let word = text.as_bytes()[1..text.len() - 1]
                    .iter()
                    .fold(0u32, |v, &c| (v << 8) | u32::from(c));
                self.make(token.pos, Ty::U32, Node::Word(word))
            }
            _ if text.starts_with(|c: char| c.is_ascii_digit()) => self.literal(token, false),
            "File" => {
                self.input.require(".")?;
                self.input.require("read_at")?;
                self.input.require("(")?;
                self.builtin(
                    Token {
                        text: "File.read_at",
                        ..token
                    },
                    depth + 1,
                )
            }
            _ if (token.is_name() || builtin(text)) && self.input.take("(") => match text {
                "par_map" | "par_sum" => self.parallel(token, depth + 1),
                _ if builtin(text) => self.builtin(token, depth + 1),
                _ => {
                    let id = self
                        .module
                        .entry(text)
                        .map_err(|e| source.error(token.pos, e))?;
                    let args = self.arguments(id, false, depth + 1)?;
                    self.make(
                        token.pos,
                        self.module.functions[id].ret.clone(),
                        Node::Call(id, args),
                    )
                }
            },
            _ if token.is_name() => {
                let Some(binding) = self.locals.get(text) else {
                    return Err(source.error(token.pos, format_args!("unknown binding '{text}'")));
                };
                if self
                    .loans
                    .iter()
                    .any(|(owner, write)| owner == text && *write)
                {
                    return Err(source.error(token.pos, "array is exclusively borrowed"));
                }
                self.make(token.pos, binding.ty.clone(), Node::Var(text.into()))
            }
            _ => Err(source.error(token.pos, "expected a kernel expression")),
        }
    }

    fn loan(&mut self, owner: &str, write: bool, parallel: bool, pos: usize) -> Result<()> {
        let access = self.locals[owner].access;
        if parallel && (write || access == Access::Exclusive) {
            return Err(self
                .input
                .source
                .error(pos, "parallel workers cannot capture mutable slices"));
        }
        if write && access == Access::Shared {
            return Err(self
                .input
                .source
                .error(pos, "shared array cannot be borrowed mutably"));
        }
        if self
            .loans
            .iter()
            .any(|(key, exclusive)| key == owner && (write || *exclusive))
        {
            return Err(self.input.source.error(pos, "conflicting array borrows"));
        }
        self.loans.push((owner.into(), write));
        Ok(())
    }

    fn arguments(&mut self, id: usize, parallel: bool, depth: usize) -> Result<Vec<Expr>> {
        let function = &self.module.functions[id];
        let mut args = Vec::new();
        let mark = self.loans.len();
        let start = usize::from(parallel);
        let params = &function.params[start..];
        if !self.input.take(")") {
            loop {
                if parallel || !args.is_empty() {
                    self.input.require(",")?;
                }
                let Some((key, expected)) = params.get(args.len()) else {
                    return self.input.fail("too many kernel arguments");
                };
                let pos = self.input.peek().pos;
                let mut value = self.expr(1, depth)?;
                literals::at_type(&mut value, expected);
                if let Some(element) = array(expected) {
                    let write = matches!(expected, Ty::Mut(_));
                    if array(&value.ty) != Some(element) {
                        return Err(self.input.source.error(
                            pos,
                            format_args!("expected {expected:?} for '{key}', found {:?}", value.ty),
                        ));
                    }
                    let Some(owner) = root(&value) else {
                        return Err(self
                            .input
                            .source
                            .error(pos, "slice argument must refer to a named array"));
                    };
                    if write && !matches!(value.kind, Node::Var(_)) {
                        return Err(self
                            .input
                            .source
                            .error(pos, "mutable slice requires a whole array"));
                    }
                    self.loan(owner, write, parallel, pos)?;
                } else if &value.ty != expected {
                    return Err(self.input.source.error(
                        pos,
                        format_args!("expected {expected:?} for '{key}', found {:?}", value.ty),
                    ));
                }
                args.push(value);
                if self.input.take(")") {
                    break;
                }
            }
        }
        self.loans.truncate(mark);
        if args.len() != params.len() {
            return self.input.fail(format_args!(
                "'{}' expects {} arguments",
                function.name,
                params.len()
            ));
        }
        Ok(args)
    }

    fn parallel(&mut self, token: Token<'_>, depth: usize) -> Result<Expr> {
        let count = self.expr(1, depth)?;
        if !literals::extent(&count) {
            return Err(self
                .input
                .source
                .error(token.pos, "parallel count must be U32"));
        }
        self.input.require(",")?;
        let method = name(&mut self.input)?;
        let id = self
            .module
            .entry(method.text)
            .map_err(|e| self.input.source.error(method.pos, e))?;
        let worker = &self.module.functions[id];
        if !matches!(worker.params.first(), Some((_, Ty::U32))) {
            return Err(self
                .input
                .source
                .error(method.pos, "parallel worker requires a U32 index"));
        }
        if worker.params.iter().any(|(_, t)| matches!(t, Ty::Mut(_))) {
            return Err(self
                .input
                .source
                .error(method.pos, "parallel workers cannot capture mutable slices"));
        }
        let sum = token.text == "par_sum";
        if sum && !matches!(worker.ret, Ty::U32 | Ty::U64 | Ty::I32 | Ty::I64 | Ty::Nat) {
            return Err(self.input.source.error(
                method.pos,
                "par_sum worker must return U32, U64, I32, I64 or Nat",
            ));
        }
        if worker.ret == Ty::Unit {
            return Err(self
                .input
                .source
                .error(method.pos, "par_map worker cannot return Unit"));
        }
        let args = self.arguments(id, true, depth)?;
        let ty = if sum {
            worker.ret.clone()
        } else {
            Ty::Array(Box::new(worker.ret.clone()))
        };
        self.make(
            token.pos,
            ty,
            Node::Parallel {
                sum,
                count: Box::new(count),
                worker: id,
                args,
            },
        )
    }

    fn builtin(&mut self, token: Token<'_>, depth: usize) -> Result<Expr> {
        if token.text == "F64" {
            if let Some(value) = self.double_literal()? {
                return Ok(value);
            }
        }
        let mut args = Vec::new();
        if !self.input.take(")") {
            loop {
                if args.len() >= MAX_ARITY {
                    return self.input.fail("builtin argument limit exceeded");
                }
                args.push(self.expr(1, depth)?);
                if self.input.take(")") {
                    break;
                }
                self.input.require(",")?;
            }
        }
        match (token.text, args.as_mut_slice()) {
            ("min" | "max", [x, y]) | ("select", [_, x, y]) => literals::pair(x, y),
            ("I32", [v]) => literals::at_type(v, &Ty::I32),
            ("I64", [v]) => literals::at_type(v, &Ty::I64),
            ("abs", [v]) if v.contextual && matches!(v.ty, Ty::U32 | Ty::U64) => {
                literals::at_type(v, &Ty::I32)
            }
            ("Nat", [v]) if v.contextual && v.ty.signed() => {
                return self
                    .input
                    .fail("a signed literal cannot be inferred as Nat");
            }
            ("Nat", [v]) => literals::at_type(v, &Ty::Nat),
            ("U64" | "as_double", [v]) => {
                literals::at_type(v, &Ty::U64);
                self.budget.has_u64 |= v.ty == Ty::U64;
            }
            _ => {}
        }
        let ty = match (token.text, args.as_slice()) {
            ("File.read_at", [f, off, n])
                if f.ty == Ty::File && matches!(off.ty, Ty::U32 | Ty::U64) && n.ty == Ty::U32 =>
            {
                Ty::Array(Box::new(Ty::U8))
            }
            ("U8", [v]) if matches!(v.ty, Ty::U8 | Ty::U32) => Ty::U8,
            ("U32", [v]) if numeric(&v.ty) || v.ty == Ty::U8 => Ty::U32,
            ("U64", [v]) if numeric(&v.ty) => Ty::U64,
            ("I32", [v]) if numeric(&v.ty) => Ty::I32,
            ("I64", [v]) if numeric(&v.ty) => Ty::I64,
            ("Nat", [v]) if matches!(v.ty, Ty::U32 | Ty::U64 | Ty::I32 | Ty::I64 | Ty::Nat) => {
                Ty::Nat
            }
            ("F32", [v]) if numeric(&v.ty) && v.ty != Ty::Nat => Ty::F32,
            ("F64", [v]) if numeric(&v.ty) && v.ty != Ty::Nat => Ty::F64,
            ("bits64", [v]) if v.ty == Ty::F64 => Ty::U64,
            ("as_double", [v]) if v.ty == Ty::U64 => Ty::F64,
            ("buffer", [n, v]) if literals::extent(n) && copyable(&v.ty) => {
                Ty::Array(Box::new(v.ty.clone()))
            }
            ("len", [v]) if array(&v.ty).is_some() => Ty::U32,
            ("pack", vs)
                if (2..=types::MAX_FIELDS).contains(&vs.len())
                    && vs.iter().all(|v| copyable(&v.ty)) =>
            {
                Ty::Tuple(vs.iter().map(|v| v.ty.clone()).collect())
            }
            ("float" | "as_float", [v]) if v.ty == Ty::U32 => Ty::F32,
            ("double", [v]) if matches!(v.ty, Ty::U32 | Ty::F32) => Ty::F64,
            ("as_double", [lo, hi]) if lo.ty == Ty::U32 && hi.ty == Ty::U32 => Ty::F64,
            ("float", [v]) if v.ty == Ty::F64 => Ty::F32,
            ("bits_lo" | "bits_hi" | "word", [v]) if v.ty == Ty::F64 => Ty::U32,
            ("word" | "bits", [v]) if v.ty == Ty::F32 => Ty::U32,
            ("abs", [v]) if v.ty.signed() => v.ty.clone(),
            ("sqrt" | "abs" | "exp" | "log2", [v]) if matches!(v.ty, Ty::F32 | Ty::F64) => {
                v.ty.clone()
            }
            ("min" | "max", [x, y]) if numeric(&x.ty) && x.ty == y.ty => x.ty.clone(),
            ("select", [c, x, y]) if c.ty == Ty::Bool && copyable(&x.ty) && x.ty == y.ty => {
                x.ty.clone()
            }
            _ => {
                return Err(self.input.source.error(
                    token.pos,
                    format_args!("invalid arguments to builtin '{}'", token.text),
                ))
            }
        };
        self.make(token.pos, ty, Node::Builtin(token.text.into(), args))
    }
}
