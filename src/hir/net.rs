//! Explicit recursive methods with unary function values. Conditional arms
//! become separate net definitions. See proof/NetHir.lean.

mod lift;
#[cfg(test)]
mod tests;

use super::lex::{lex, Cursor, Source, Token};
use super::{binary, width, Result, MAX_BYTES, MAX_DEPTH, MAX_INSTRUCTIONS, MAX_TOKENS};
use crate::dynamic::{self, Expr, Function, Kind, Module};
use crate::ir::{Id, Ty};
use std::collections::{HashMap, HashSet};

/// Compile a closed group of net methods with bounded dynamic reduction.
pub fn parse(sources: &[(&str, &str)]) -> Result<Module> {
    dynamic::compile(&resolve(sources)?)
}

/// Check and print the closed group as explicit, linear net assembly.
pub fn assembly(sources: &[(&str, &str)]) -> Result<String> {
    dynamic::emit(&resolve(sources)?)
}

fn resolve(sources: &[(&str, &str)]) -> Result<Vec<Function>> {
    let mut files = Vec::new();
    let mut bytes = MAX_BYTES;
    let mut tokens = MAX_TOKENS;
    for &(file, text) in sources {
        let source = Source { file, text };
        bytes = bytes
            .checked_sub(text.len())
            .ok_or_else(|| source.error(0, "net group exceeds size limit"))?;
        let stream = lex(source, &mut tokens)?;
        if !stream.is_empty() {
            files.push((source, stream));
        }
    }
    let mut book = Book::default();
    for (source, tokens) in &files {
        book.collect(Cursor {
            source: *source,
            tokens,
        })?;
    }
    if book.methods.is_empty() {
        return Err("expected at least one 'net def' declaration".into());
    }
    let mut methods = Vec::with_capacity(book.methods.len());
    let mut arms = Vec::new();
    let mut remaining = MAX_INSTRUCTIONS;
    for method in &book.methods {
        methods.push(Body::elaborate(&book, method, &mut arms, &mut remaining)?);
    }
    methods.extend(arms);
    Ok(methods)
}

struct Signature<'a> {
    name: Token<'a>,
    params: Vec<(&'a str, Kind)>,
    ret: Kind,
    body: Cursor<'a>,
}

#[derive(Default)]
struct Book<'a> {
    methods: Vec<Signature<'a>>,
    names: HashMap<&'a str, Id>,
}

fn name<'a>(input: &mut Cursor<'a>) -> Result<Token<'a>> {
    let text = input.peek().text;
    if matches!(text, "Fn" | "net") || text.starts_with("__st_") {
        return input.fail("reserved net identifier");
    }
    width::identifier(input)
}

fn spelling(kind: Kind) -> &'static str {
    match kind {
        Kind::Word => "U32",
        Kind::Bit => "Bool",
        Kind::Fn => "Fn",
    }
}

fn annotation(input: &mut Cursor<'_>) -> Result<Kind> {
    input.require(":")?;
    let ty = match input.peek().text {
        "U32" => Kind::Word,
        "Bool" => Kind::Bit,
        "Fn" => Kind::Fn,
        _ => return input.fail("net type must be U32, Bool or Fn"),
    };
    input.next();
    Ok(ty)
}

impl<'a> Book<'a> {
    fn collect(&mut self, mut input: Cursor<'a>) -> Result<()> {
        input.skip_lines();
        while !input.tokens.is_empty() {
            if !input.take("net") {
                return input.fail("dynamic sources accept only 'net def' declarations");
            }
            input.require("def")?;
            let method = name(&mut input)?;
            if self.names.insert(method.text, self.methods.len()).is_some() {
                return Err(input.source.error(
                    method.pos,
                    format_args!("duplicate net method '{}'", method.text),
                ));
            }
            input.require("(")?;
            let mut params = Vec::new();
            let mut used = HashSet::new();
            if !input.take(")") {
                loop {
                    if params.len() >= 16 {
                        return input.fail("net methods accept up to 16 parameters");
                    }
                    let param = name(&mut input)?;
                    if !used.insert(param.text) {
                        return Err(input.source.error(
                            param.pos,
                            format_args!("duplicate parameter '{}'", param.text),
                        ));
                    }
                    params.push((param.text, annotation(&mut input)?));
                    if input.take(")") {
                        break;
                    }
                    input.require(",")?;
                }
            }
            let ret = annotation(&mut input)?;
            input.newline()?;
            self.methods.push(Signature {
                name: method,
                params,
                ret,
                body: input,
            });
            // The second pass consumes through the terminating end and
            // checks that the next token is exactly this boundary.
            while !matches!(input.peek().text, "net" | "def" | "law" | "extern" | "") {
                input.next();
            }
        }
        Ok(())
    }
}

struct Body<'a, 'b> {
    input: Cursor<'a>,
    book: &'b Book<'a>,
    arms: &'b mut Vec<Function>,
    remaining: &'b mut usize,
    locals: HashMap<&'a str, Id>,
    bindings: Vec<&'a str>,
    types: Vec<Kind>,
    code: Vec<Expr>,
}

impl<'a, 'b> Body<'a, 'b> {
    fn elaborate(
        book: &'b Book<'a>,
        method: &Signature<'a>,
        arms: &'b mut Vec<Function>,
        remaining: &'b mut usize,
    ) -> Result<Function> {
        let mut body = Body {
            input: method.body,
            book,
            arms,
            remaining,
            locals: HashMap::new(),
            bindings: Vec::new(),
            types: Vec::new(),
            code: Vec::new(),
        };
        for &(param, kind) in &method.params {
            body.locals.insert(param, body.types.len());
            body.types.push(kind);
        }
        let result = body.block(0)?;
        body.input.require("end")?;
        if !body.input.tokens.is_empty() {
            body.input.newline()?;
            if !matches!(body.input.peek().text, "net" | "") {
                return body.input.fail("unexpected text after 'end'");
            }
        }
        let actual = body.types[result];
        if actual != method.ret {
            return Err(body.input.source.error(
                method.name.pos,
                format_args!(
                    "'{}' must return {}, found {}",
                    method.name.text,
                    spelling(method.ret),
                    spelling(actual)
                ),
            ));
        }
        Ok(Function {
            name: method.name.text.into(),
            params: method
                .params
                .iter()
                .map(|&(name, k)| (name.into(), k))
                .collect(),
            ret: method.ret,
            body: body.code,
            result,
        })
    }

    fn charge(&mut self, count: usize) -> Result<()> {
        *self.remaining = self.remaining.checked_sub(count).ok_or_else(|| {
            self.input
                .source
                .error(self.input.peek().pos, "net expansion budget exceeded")
        })?;
        Ok(())
    }

    fn emit(&mut self, expr: Expr, t: Kind) -> Result<Id> {
        self.charge(1)?;
        let id = self.types.len();
        self.code.push(expr);
        self.types.push(t);
        Ok(id)
    }

    fn block(&mut self, depth: usize) -> Result<Id> {
        let start = self.bindings.len();
        while self.input.peek().is_name() && self.input.tokens.get(1).is_some_and(|t| t.text == "=")
        {
            let local = name(&mut self.input)?;
            if self.locals.contains_key(local.text) {
                return Err(self.input.source.error(
                    local.pos,
                    format_args!("duplicate binding '{}'", local.text),
                ));
            }
            self.input.require("=")?;
            let value = self.expr(1, depth)?;
            self.input.newline()?;
            self.locals.insert(local.text, value);
            self.bindings.push(local.text);
        }
        let result = self.expr(1, depth)?;
        self.input.newline()?;
        for key in self.bindings.drain(start..) {
            self.locals.remove(key);
        }
        Ok(result)
    }

    fn expr(&mut self, min: u8, depth: usize) -> Result<Id> {
        if depth >= MAX_DEPTH {
            return self.input.fail("expression nesting limit exceeded");
        }
        let mut left = self.atom(depth)?;
        while self.input.take(".") {
            if self.types[left] != Kind::Fn {
                return self.input.fail("only Fn values support '.call'");
            }
            self.input.require("call")?;
            self.input.require("(")?;
            let pos = self.input.peek().pos;
            let arg = self.expr(1, depth + 1)?;
            self.input.require(")")?;
            if self.types[arg] != Kind::Word {
                return Err(self.input.source.error(pos, "Fn argument must be U32"));
            }
            left = self.emit(Expr::Apply(left, arg), Kind::Word)?;
        }
        let mut comparison = false;
        while let Some((op, prec)) = binary(self.input.peek().text) {
            if prec < min {
                break;
            }
            if prec == 1 {
                if comparison {
                    return self.input.fail("chained comparisons require parentheses");
                }
                comparison = true;
            }
            let pos = self.input.next().pos;
            let right = self.expr(prec + 1, depth + 1)?;
            let scalar = |id: Id| match self.types[id] {
                Kind::Word => Ok(Ty::U32),
                Kind::Bit => Ok(Ty::Bool),
                Kind::Fn => Err(self
                    .input
                    .source
                    .error(pos, "binary operators require scalars")),
            };
            let ty = op
                .result(scalar(left)?, scalar(right)?)
                .map_err(|e| self.input.source.error(pos, e))?;
            let kind = match ty {
                Ty::U32 => Kind::Word,
                Ty::Bool => Kind::Bit,
            };
            left = self.emit(Expr::Binary(op, left, right), kind)?;
        }
        Ok(left)
    }

    fn atom(&mut self, depth: usize) -> Result<Id> {
        let token = self.input.next();
        match token.text {
            "(" => {
                let inner = self.expr(1, depth + 1)?;
                self.input.require(")")?;
                Ok(inner)
            }
            "if" => self.branch(depth + 1, token.pos),
            "true" | "false" => self.emit(Expr::Bit(token.text == "true"), Kind::Bit),
            "->" => {
                let target = name(&mut self.input)?;
                self.input.require("(")?;
                self.invoke(target, true, depth + 1)
            }
            _ if token.is_name() => {
                if self.input.take("(") {
                    self.invoke(token, false, depth + 1)
                } else {
                    self.locals.get(token.text).copied().ok_or_else(|| {
                        self.input
                            .source
                            .error(token.pos, format_args!("unknown binding '{}'", token.text))
                    })
                }
            }
            _ if token.text.starts_with(|c: char| c.is_ascii_digit()) => {
                let word = token.text.parse::<u32>().map_err(|_| {
                    self.input
                        .source
                        .error(token.pos, "expected a decimal literal in U32 range")
                })?;
                self.emit(Expr::Word(word), Kind::Word)
            }
            _ => Err(self
                .input
                .source
                .error(token.pos, "expected a net expression")),
        }
    }

    fn invoke(&mut self, method: Token<'a>, bind: bool, depth: usize) -> Result<Id> {
        let source = self.input.source;
        let Some(&id) = self.book.names.get(method.text) else {
            return Err(source.error(
                method.pos,
                format_args!("unknown net method '{}'", method.text),
            ));
        };
        let target = &self.book.methods[id];
        let expected = if bind {
            let Some(((_, Kind::Word), captures)) = target.params.split_last() else {
                return Err(source.error(
                    method.pos,
                    "binding a method requires a final U32 parameter",
                ));
            };
            if target.ret != Kind::Word
                || captures.len() > 8
                || captures.iter().any(|(_, t)| *t == Kind::Fn)
            {
                return Err(source.error(
                    method.pos,
                    "binding requires up to 8 captured scalars and a U32 result",
                ));
            }
            captures
        } else {
            &target.params
        };
        let mut args = Vec::new();
        if !self.input.take(")") {
            loop {
                let pos = self.input.peek().pos;
                let Some(&(param, ty)) = expected.get(args.len()) else {
                    return self.input.fail(format_args!(
                        "'{}' expects {} arguments",
                        method.text,
                        expected.len()
                    ));
                };
                let arg = self.expr(1, depth)?;
                if self.types[arg] != ty {
                    return Err(source.error(
                        pos,
                        format_args!(
                            "'{}' expects {} for '{param}', found {}",
                            method.text,
                            spelling(ty),
                            spelling(self.types[arg])
                        ),
                    ));
                }
                args.push(arg);
                if self.input.take(")") {
                    break;
                }
                self.input.require(",")?;
            }
        }
        if args.len() != expected.len() {
            return Err(source.error(
                method.pos,
                format_args!("'{}' expects {} arguments", method.text, expected.len()),
            ));
        }
        if bind {
            self.emit(Expr::Bind(id, args), Kind::Fn)
        } else {
            self.emit(Expr::Call(id, args), target.ret)
        }
    }
}
