//! Parse signatures before checking bodies. Each live name is either a
//! value binding, an owned array, or a method parameter borrowing storage.
//! See proof/KernelHir.lean for the loan and assignment rules.

mod expr;
mod literals;
#[cfg(test)]
mod tests;
mod types;

use super::induction::Law;
use super::{Expr, Function, Module, Node, Result, Stmt, Ty};
use crate::hir::lex::{kernel_tokens, Cursor, Source, Token};
use std::collections::{HashMap, HashSet};
use types::{annotation, array, copyable, name};

const MAX_DEPTH: usize = 48;
const MAX_ARITY: usize = 64;
const MAX_METHODS: usize = 8192;
const MAX_NODES: usize = 1 << 18;
const MAX_TYPES: usize = 1 << 20;

/// A number type in an annotation, a conversion, or a suffix selects
/// structured arithmetic. Scalar code can use these names as identifiers.
fn numeric_tokens<'a>(files: impl Iterator<Item = &'a [Token<'a>]>) -> bool {
    let mut conversions = HashSet::new();
    let mut names = HashSet::new();
    for tokens in files {
        let mut previous = "";
        let mut header = false;
        for (i, token) in tokens.iter().enumerate() {
            let t = token.text;
            if t == "def" {
                header = true;
            } else if t == "\n" {
                header = false;
            }
            if header && previous == ":" && matches!(t, "Fin" | "Vec" | "MutVec" | "Sigma") {
                return true;
            }
            if matches!(t, "I32" | "I64" | "Nat") {
                let next = tokens.get(i + 1).map(|t| t.text);
                if matches!(previous, "def" | "law") {
                    names.insert(t);
                } else if next == Some("(") {
                    conversions.insert(t);
                } else if header && next != Some(":") && matches!(previous, ":" | "(" | ",") {
                    return true;
                }
            } else if t.as_bytes().first().is_some_and(u8::is_ascii_digit)
                && ["i32", "i64", "nat"]
                    .iter()
                    .any(|suffix| t.ends_with(suffix))
            {
                return true;
            }
            previous = t;
        }
    }
    !conversions.is_subset(&names)
}

pub(crate) fn numeric_source(sources: &[(&str, &str)]) -> bool {
    if !sources.iter().any(|(_, s)| {
        [
            "I32", "I64", "Nat", "i32", "i64", "nat", "Fin", "Vec", "Sigma",
        ]
        .iter()
        .any(|t| s.contains(t))
    }) {
        return false;
    }
    let mut left = 1_000_000;
    let files = sources
        .iter()
        .map(|&(file, text)| kernel_tokens(Source { file, text }, &mut left))
        .collect::<Result<Vec<_>>>();
    files.is_ok_and(|files| numeric_tokens(files.iter().map(Vec::as_slice)))
}

/// Check a closed group of kernel methods. Recursive calls are legal.
pub fn parse(sources: &[(&str, &str)]) -> Result<Module> {
    let mut files = Vec::new();
    let mut bytes = 16 * 1024 * 1024usize;
    let mut tokens = 1_000_000;
    for &(file, text) in sources {
        let source = Source { file, text };
        bytes = bytes
            .checked_sub(text.len())
            .ok_or_else(|| source.error(0, "kernel group exceeds size limit"))?;
        let stream = kernel_tokens(source, &mut tokens)?;
        if !stream.is_empty() {
            files.push((source, stream));
        }
    }
    if !files
        .iter()
        .any(|(_, stream)| stream.iter().any(|t| t.text == "kernel"))
        && !numeric_tokens(files.iter().map(|(_, stream)| stream.as_slice()))
    {
        return Err("expected a kernel method or a numeric definition".into());
    }
    let mut module = Module::default();
    let mut bodies = Vec::new();
    let mut budget = Budget {
        nodes: MAX_NODES,
        types: MAX_TYPES,
        has_u64: false,
        has_signed: false,
        has_nat: false,
    };
    for (source, tokens) in &files {
        let mut input = Cursor {
            source: *source,
            tokens,
        };
        input.skip_lines();
        while !input.tokens.is_empty() {
            let implicit = input.peek().text == "def";
            let f = signature(&mut input, &mut module)?;
            for ty in f.params.iter().map(|p| &p.1).chain([&f.ret]) {
                budget
                    .charge(ty)
                    .map_err(|e| input.source.error(input.peek().pos, e))?;
            }
            bodies.push((input, implicit));
            module.functions.push(f);
            // Both tokens are reserved outside method headers.
            while !matches!(input.peek().text, "kernel" | "def" | "") {
                input.next();
            }
        }
    }
    if module.is_empty() {
        return Err("expected at least one kernel method".into());
    }
    let mut labels = HashSet::new();
    for (id, (input, implicit)) in bodies.iter().copied().enumerate() {
        let (body, law) = Parser::method(input, &module, id, &mut budget, implicit)?;
        if let Some(law) = law {
            if !labels.insert(law.label.clone()) {
                return input.fail("duplicate induction law");
            }
            module.laws.push(law);
        }
        module.functions[id].body = body;
    }
    if super::dependent::active(&module) {
        let mut derivations = super::dependent::Derivations::default();
        for (id, (input, _)) in bodies.iter().enumerate() {
            let f = &module.functions[id];
            super::dependent::check(&module, id, &mut derivations).map_err(|e| {
                input
                    .source
                    .error(input.peek().pos, format_args!("in {}: {e}", f.name))
            })?;
        }
        module.derivations = derivations;
    }
    module.has_u64 = budget.has_u64;
    module.has_nat = budget.has_nat;
    module.has_signed = budget.has_signed;
    super::recursive::lower(&mut module);
    Ok(module)
}

fn signature(input: &mut Cursor<'_>, module: &mut Module) -> Result<Function> {
    input.take("kernel");
    input.require("def")?;
    if module.len() >= MAX_METHODS {
        return input.fail("kernel method limit exceeded");
    }
    let id = name(input)?;
    if module.names.insert(id.text.into(), module.len()).is_some() {
        return Err(input
            .source
            .error(id.pos, format_args!("duplicate method '{}'", id.text)));
    }
    input.require("(")?;
    let mut params = Vec::new();
    let mut signature = super::dependent::Signature::default();
    let mut used = HashSet::new();
    if !input.take(")") {
        loop {
            if params.len() >= MAX_ARITY {
                return input.fail("kernel parameter limit exceeded");
            }
            let param = name(input)?;
            if !used.insert(param.text) {
                return Err(input.source.error(param.pos, "duplicate parameter"));
            }
            let (t, bound) = annotation(input, false)?;
            params.push((param.text.to_string(), t));
            signature.params.push(bound);
            if input.take(")") {
                break;
            }
            input.require(",")?;
        }
    }
    let (ret, bound) = annotation(input, true)?;
    signature.result = bound;
    signature
        .validate(&params)
        .map_err(|e| input.source.error(id.pos, e))?;
    input.newline()?;
    Ok(Function {
        signature,
        name: id.text.into(),
        params,
        ret,
        body: Vec::new(),
    })
}

struct Budget {
    nodes: usize,
    types: usize,
    has_u64: bool,
    has_signed: bool,
    has_nat: bool,
}

impl Budget {
    fn charge(&mut self, ty: &Ty) -> Result<()> {
        self.has_u64 |= types::uses_u64(ty);
        self.has_nat |= ty.contains(&Ty::Nat);
        self.has_signed |= ty.contains(&Ty::I32) || ty.contains(&Ty::I64);
        self.nodes = self
            .nodes
            .checked_sub(1)
            .ok_or("kernel node limit exceeded")?;
        self.types = self
            .types
            .checked_sub(types::weight(ty)?)
            .ok_or("kernel type budget exceeded")?;
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Access {
    Local,
    Shared,
    Exclusive,
    Counter,
}

struct Binding {
    ty: Ty,
    access: Access,
}

struct Parser<'a, 'm> {
    input: Cursor<'a>,
    module: &'m Module,
    ret: &'m Ty,
    implicit: bool,
    budget: &'m mut Budget,
    locals: HashMap<String, Binding>,
    scope: Vec<String>,
    loans: Vec<(String, bool)>,
}

fn root(x: &Expr) -> Option<&str> {
    match &x.kind {
        Node::Var(key) => Some(key),
        Node::Index(base, _) => root(base),
        _ => None,
    }
}

// Array results of these operations are fresh and owned. A slice or an
// indexed row cannot be silently copied out into a new binding.
fn fresh(x: &Expr) -> bool {
    matches!(
        x.kind,
        Node::Call(..) | Node::Parallel { .. } | Node::Builtin(..)
    )
}

fn exits(stmts: &[Stmt]) -> bool {
    matches!(
        stmts.last(),
        Some(Stmt::Return(_) | Stmt::Break | Stmt::Continue)
    ) || matches!(stmts.last(), Some(Stmt::If(_, yes, no)) if exits(yes) && exits(no))
}

impl<'a, 'm> Parser<'a, 'm> {
    fn method(
        input: Cursor<'a>,
        module: &'m Module,
        id: usize,
        budget: &'m mut Budget,
        implicit: bool,
    ) -> Result<(Vec<Stmt>, Option<Law>)> {
        let method = &module.functions[id];
        let mut parser = Self {
            input,
            module,
            budget,
            ret: &method.ret,
            implicit,
            locals: HashMap::new(),
            scope: Vec::new(),
            loans: Vec::new(),
        };
        for (key, ty) in &method.params {
            let access = match ty {
                Ty::Array(_) | Ty::File => Access::Shared,
                Ty::Mut(_) => Access::Exclusive,
                _ => Access::Local,
            };
            parser.declare(key, ty.clone(), access);
        }
        let claim = if parser.input.take("law") {
            let label = name(&mut parser.input)?;
            parser.input.require(":")?;
            let eq = parser.required(Ty::Bool)?;
            parser.input.require("by")?;
            parser.input.require("induction")?;
            let key = name(&mut parser.input)?;
            parser.input.newline()?;
            Some((label, eq, key))
        } else {
            None
        };
        let body = parser.block(0, false, implicit && method.ret != Ty::Unit)?;
        let law = claim
            .map(|(label, eq, key)| {
                Law::check(method, id, &body, label.text, eq, key.text)
                    .map_err(|e| input.source.error(label.pos, e))
            })
            .transpose()?;
        if method.ret != Ty::Unit && !exits(&body) {
            return parser
                .input
                .fail("kernel method may finish without a return value");
        }
        parser.input.require("end")?;
        if !parser.input.tokens.is_empty() {
            parser.input.newline()?;
            if !matches!(parser.input.peek().text, "" | "kernel" | "def") {
                return parser.input.fail("unexpected text after 'end'");
            }
        }
        Ok((body, law))
    }

    fn declare(&mut self, key: &str, ty: Ty, access: Access) {
        self.locals.insert(key.into(), Binding { ty, access });
        self.scope.push(key.into());
    }

    fn leave(&mut self, mark: usize) {
        for key in self.scope.drain(mark..) {
            self.locals.remove(&key);
        }
    }

    // Check the enclosing continuation before making branch results implicit.
    // Only terminal conditionals need this bounded lookahead.
    fn final_if(&self) -> bool {
        let mut cursor = self.input;
        let mut nested = 1usize;
        loop {
            match cursor.next().text {
                "if" | "while" | "for" => nested += 1,
                "end" => {
                    nested -= 1;
                    if nested == 0 {
                        cursor.skip_lines();
                        return matches!(cursor.peek().text, "end" | "else");
                    }
                }
                "kernel" | "def" | "" => return false,
                _ => {}
            }
        }
    }

    fn block(&mut self, depth: usize, in_loop: bool, terminal: bool) -> Result<Vec<Stmt>> {
        if depth >= MAX_DEPTH {
            return self.input.fail("kernel block nesting limit exceeded");
        }
        let mark = self.scope.len();
        let mut statements = Vec::new();
        while !matches!(self.input.peek().text, "" | "else" | "end") {
            if exits(&statements) {
                return self.input.fail("unreachable statement");
            }
            self.budget
                .charge(&Ty::Unit)
                .map_err(|e| self.input.source.error(self.input.peek().pos, e))?;
            statements.push(self.statement(depth, in_loop, terminal)?);
            self.input.newline()?;
        }
        self.leave(mark);
        Ok(statements)
    }

    fn returned(&self, pos: usize, mut value: Expr) -> Result<Stmt> {
        literals::at_type(&mut value, self.ret);
        literals::check(&value, self.implicit).map_err(|e| self.input.source.error(pos, e))?;
        if &value.ty != self.ret {
            return Err(self.input.source.error(
                pos,
                format_args!("expected return type {:?}, found {:?}", self.ret, value.ty),
            ));
        }
        if array(&value.ty).is_some()
            && !fresh(&value)
            && !matches!(&value.kind, Node::Var(key) if self.locals[key].access == Access::Local)
        {
            return Err(self
                .input
                .source
                .error(pos, "cannot return borrowed array storage"));
        }
        Ok(Stmt::Return(Some(value)))
    }

    fn statement(&mut self, depth: usize, in_loop: bool, terminal: bool) -> Result<Stmt> {
        let token = self.input.peek();
        match token.text {
            "return" => {
                self.input.next();
                if self.ret == &Ty::Unit && self.input.peek().text == "\n" {
                    return Ok(Stmt::Return(None));
                }
                let value = self.expr(1, 0)?;
                self.returned(token.pos, value)
            }
            "if" | "while" => {
                self.input.next();
                let cond = self.required(Ty::Bool)?;
                self.input.newline()?;
                let final_arms = terminal && token.text == "if" && self.final_if();
                let first = self.block(depth + 1, in_loop || token.text == "while", final_arms)?;
                if token.text == "while" {
                    self.input.require("end")?;
                    return Ok(Stmt::While(cond, first));
                }
                let second = if self.input.take("else") {
                    self.input.newline()?;
                    self.block(depth + 1, in_loop, final_arms)?
                } else {
                    Vec::new()
                };
                self.input.require("end")?;
                Ok(Stmt::If(cond, first, second))
            }
            "for" => {
                self.input.next();
                let counter = name(&mut self.input)?;
                if self.locals.contains_key(counter.text) {
                    return Err(self
                        .input
                        .source
                        .error(counter.pos, "loop counter shadows a live binding"));
                }
                self.input.require("in")?;
                let lo = self.required(Ty::U32)?;
                self.input.require("...")?;
                let hi = self.required(Ty::U32)?;
                if !literals::extent(&lo) || !literals::extent(&hi) {
                    return self.input.fail("negative loop bound");
                }
                self.input.newline()?;
                let mark = self.scope.len();
                self.declare(counter.text, Ty::U32, Access::Counter);
                let body = self.block(depth + 1, true, false)?;
                self.leave(mark);
                self.input.require("end")?;
                Ok(Stmt::For(counter.text.into(), lo, hi, body))
            }
            "break" | "continue" if in_loop => {
                self.input.next();
                Ok(if token.text == "break" {
                    Stmt::Break
                } else {
                    Stmt::Continue
                })
            }
            "break" | "continue" => self.input.fail("loop control outside a loop"),
            "swap" => {
                self.input.next();
                self.input.require("(")?;
                let a = name(&mut self.input)?;
                self.input.require(",")?;
                let b = name(&mut self.input)?;
                self.input.require(")")?;
                let writable = |s: &str| self.locals.get(s).filter(|v| v.access == Access::Local);
                let (Some(x), Some(y)) = (writable(a.text), writable(b.text)) else {
                    return Err(self
                        .input
                        .source
                        .error(token.pos, "swap requires two writable bindings"));
                };
                if x.ty != y.ty || a.text == b.text {
                    return Err(self.input.source.error(
                        token.pos,
                        "swap requires different bindings of the same type",
                    ));
                }
                Ok(Stmt::Swap(a.text.into(), b.text.into()))
            }
            _ if token.is_name()
                && self.input.tokens.get(1).is_some_and(|t| t.text == "=")
                && !self.locals.contains_key(token.text) =>
            {
                let local = name(&mut self.input)?;
                self.input.require("=")?;
                let init = self.expression()?;
                if !copyable(&init.ty) && !(array(&init.ty).is_some() && fresh(&init)) {
                    return Err(self
                        .input
                        .source
                        .error(local.pos, "binding requires a value or fresh owned array"));
                }
                self.declare(local.text, init.ty.clone(), Access::Local);
                Ok(Stmt::Let(local.text.into(), init))
            }
            _ => {
                let lhs = self.expr(1, 0)?;
                if terminal && self.input.peek().text == "\n" {
                    let mut rest = self.input;
                    rest.skip_lines();
                    if matches!(rest.peek().text, "end" | "else") {
                        return self.returned(token.pos, lhs);
                    }
                }
                literals::check(&lhs, self.implicit)
                    .map_err(|e| self.input.source.error(token.pos, e))?;
                if !self.input.take("=") {
                    if !matches!(lhs.kind, Node::Call(..)) {
                        return Err(self
                            .input
                            .source
                            .error(token.pos, "expected assignment or method call"));
                    }
                    return Ok(Stmt::Eval(lhs));
                }
                let key = root(&lhs).ok_or_else(|| {
                    self.input.source.error(
                        token.pos,
                        "assignment requires a writable binding or array element",
                    )
                })?;
                let access = self.locals[key].access;
                let whole = matches!(lhs.kind, Node::Var(_));
                if access != Access::Local && (whole || access != Access::Exclusive) {
                    return Err(self
                        .input
                        .source
                        .error(token.pos, "cannot write to this binding"));
                }
                let rhs = self.required(lhs.ty.clone())?;
                if !copyable(&rhs.ty) && !(whole && fresh(&rhs)) {
                    return Err(self
                        .input
                        .source
                        .error(token.pos, "assignment would alias array storage"));
                }
                Ok(Stmt::Assign(lhs, rhs))
            }
        }
    }

    fn expression(&mut self) -> Result<Expr> {
        self.typed_expression(None)
    }

    fn typed_expression(&mut self, target: Option<&Ty>) -> Result<Expr> {
        let pos = self.input.peek().pos;
        let mut e = self.expr(1, 0)?;
        if let Some(ty) = target {
            literals::at_type(&mut e, ty);
        }
        literals::check(&e, self.implicit).map_err(|err| self.input.source.error(pos, err))?;
        Ok(e)
    }

    fn required(&mut self, expected: Ty) -> Result<Expr> {
        let pos = self.input.peek().pos;
        let e = self.typed_expression(Some(&expected))?;
        if e.ty != expected {
            return Err(self
                .input
                .source
                .error(pos, format_args!("expected {expected:?}, found {:?}", e.ty)));
        }
        Ok(e)
    }
}
