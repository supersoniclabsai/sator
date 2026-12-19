//! Source elaboration for pure scalar functions and universal laws.
//!
//! Collect all signatures before resolving body calls. Emit values in
//! evaluation order, rolling back lexical names at a branch boundary.
//! The lowering model is in proof/Hir.lean.

pub(crate) mod foreign;
pub(crate) mod lex;
pub mod net;
mod width;

use crate::ir::{Function, Id, Inst, Op, Program, Ty};
use lex::{lex, Cursor, Source, Token};
use std::collections::{HashMap, HashSet};
use width::{annotation, identifier, Scalar, Value};

type Result<T> = std::result::Result<T, String>;

// Bounds apply to the entire compilation unit, including contracts.
const MAX_BYTES: usize = 16 * 1024 * 1024;
const MAX_TOKENS: usize = 1_000_000;
const MAX_INSTRUCTIONS: usize = 1 << 20;
const MAX_DEPTH: usize = 64;

/// Parse (file name, source text) pairs as one compilation unit.
/// A well-typed law still needs to be proved.
pub fn parse(sources: &[(&str, &str)]) -> Result<Program> {
    compile(sources, None)
}

/// Keep a reviewed set of laws independent from the code under test.
/// No declaration from the candidate can add or replace an obligation.
pub fn parse_contract(
    implementations: &[(&str, &str)],
    contracts: &[(&str, &str)],
) -> Result<Program> {
    compile(implementations, Some(contracts))
}

#[derive(Clone, Copy)]
enum Policy {
    Mixed,
    Methods,
    Laws,
    Library,
}

fn compile(sources: &[(&str, &str)], contracts: Option<&[(&str, &str)]>) -> Result<Program> {
    let mode = if contracts.is_some() {
        Policy::Methods
    } else {
        Policy::Mixed
    };
    collect(
        sources,
        mode,
        contracts.unwrap_or_default(),
        |declarations| {
            if contracts.is_some() && declarations.ordered.len() == declarations.method_count {
                return Err("the reviewed contract must declare at least one law".into());
            }
            declarations.elaborate()
        },
    )
}

fn collect<T>(
    sources: &[(&str, &str)],
    mode: Policy,
    contracts: &[(&str, &str)],
    finish: impl FnOnce(&Declarations<'_>) -> Result<T>,
) -> Result<T> {
    let mut files = Vec::new();
    let mut bytes = MAX_BYTES;
    let mut tokens = MAX_TOKENS;
    for (inputs, policy) in [(sources, mode), (contracts, Policy::Laws)] {
        for &(file, text) in inputs {
            let source = Source { file, text };
            bytes = bytes
                .checked_sub(text.len())
                .ok_or_else(|| source.error(0, "compilation unit exceeds size limit"))?;
            let stream = lex(source, &mut tokens)?;
            if !stream.is_empty() {
                files.push((source, stream, policy));
            }
        }
    }
    let mut declarations = Declarations {
        library: matches!(mode, Policy::Library),
        ..Declarations::default()
    };
    for (source, stream, mode) in &files {
        declarations.collect(
            Cursor {
                source: *source,
                tokens: stream,
            },
            *mode,
        )?;
    }
    finish(&declarations)
}

struct Decl<'a> {
    name: Token<'a>,
    params: Vec<(&'a str, Scalar)>,
    ret: Scalar,
    method: Option<Id>,
    import: Option<foreign::Origin>,
    body: Cursor<'a>,
}

#[derive(Default)]
struct Declarations<'a> {
    library: bool,
    ordered: Vec<Decl<'a>>,
    names: HashMap<&'a str, usize>,
    method_count: usize,
}

impl<'a> Declarations<'a> {
    fn elaborate(&self) -> Result<Program> {
        let mut program = Program::default();
        let mut remaining = MAX_INSTRUCTIONS;
        for decl in &self.ordered {
            let (f, _) = Body::elaborate(decl, self, remaining)?;
            remaining -= f.body.len();
            if decl.method.is_some() {
                program.functions.push(f);
            } else {
                program.laws.push(f);
            }
        }
        program.validate().map_err(|reason| {
            // Only look up the originating declaration on error.
            if let Some(id) = program.cycle_member() {
                if let Some(decl) = self.ordered.iter().find(|d| d.method == Some(id)) {
                    return decl.body.source.error(decl.name.pos, reason);
                }
            }
            reason
        })?;
        Ok(program)
    }

    fn collect(&mut self, mut input: Cursor<'a>, policy: Policy) -> Result<()> {
        input.skip_lines();
        while !input.tokens.is_empty() {
            let (is_law, import) = match (input.peek().text, policy) {
                ("def", Policy::Laws) => {
                    return input.fail("a reviewed contract may only contain laws")
                }
                ("law", Policy::Methods) => {
                    return input.fail("an implementation may not declare a law")
                }
                ("law", Policy::Library) => {
                    return input.fail("foreign library sources cannot declare laws")
                }
                ("extern", Policy::Library) => {
                    input.next();
                    let origin = match input.peek().text {
                        "c" => foreign::Origin::C,
                        "rust" => foreign::Origin::Rust,
                        "sator" => foreign::Origin::Sator,
                        _ => return input.fail("expected 'c', 'rust' or 'sator' after 'extern'"),
                    };
                    (false, Some(origin))
                }
                ("extern", _) => return input.fail("foreign declarations require a library build"),
                ("def", _) => (false, None),
                ("law", _) => (true, None),
                _ => return input.fail("expected 'def' or 'law'"),
            };
            input.next();
            let name = identifier(&mut input)?;
            if self.names.insert(name.text, self.ordered.len()).is_some() {
                return Err(input.source.error(
                    name.pos,
                    format_args!("duplicate declaration '{}'", name.text),
                ));
            }
            input.require("(")?;
            let mut params = Vec::new();
            let mut used = HashSet::new();
            if !input.take(")") {
                loop {
                    let param = identifier(&mut input)?;
                    if !used.insert(param.text) {
                        return Err(input.source.error(
                            param.pos,
                            format_args!("duplicate parameter '{}'", param.text),
                        ));
                    }
                    params.push((param.text, annotation(&mut input, self.library)?));
                    if input.take(")") {
                        break;
                    }
                    input.require(",")?;
                }
            }
            let (ret, method) = if is_law {
                (Scalar::Bool, None)
            } else {
                let id = self.method_count;
                self.method_count += 1;
                (annotation(&mut input, self.library)?, Some(id))
            };
            if import.is_none() || !input.tokens.is_empty() {
                input.newline()?;
            }
            self.ordered.push(Decl {
                name,
                params,
                ret,
                method,
                import,
                body: input,
            });
            if import.is_some() {
                continue;
            }
            // These keywords are illegal in expressions. The second pass
            // must consume a complete body ending at exactly this boundary.
            while !matches!(input.peek().text, "def" | "law" | "extern" | "") {
                input.next();
            }
        }
        Ok(())
    }
}

struct Body<'a, 'd> {
    input: Cursor<'a>,
    declarations: &'d Declarations<'a>,
    locals: HashMap<&'a str, Value>,
    bindings: Vec<&'a str>,
    arity: usize,
    budget: usize,
    code: Vec<Inst>,
    branches: Vec<foreign::Branch>,
}

impl<'a, 'd> Body<'a, 'd> {
    fn elaborate(
        decl: &Decl<'a>,
        declarations: &'d Declarations<'a>,
        budget: usize,
    ) -> Result<(Function, Vec<foreign::Branch>)> {
        let mut body = Body {
            input: decl.body,
            declarations,
            locals: HashMap::new(),
            bindings: Vec::new(),
            arity: decl.params.len(),
            budget,
            code: Vec::new(),
            branches: Vec::new(),
        };
        for (id, &(name, ty)) in decl.params.iter().enumerate() {
            let value = body.mask(Value::new(id, ty))?;
            body.locals.insert(name, value);
        }
        let result = body.block(0)?;
        body.input.require("end")?;
        if !body.input.tokens.is_empty() {
            body.input.newline()?;
            if !matches!(body.input.peek().text, "" | "def" | "law" | "extern") {
                return body.input.fail("unexpected text after 'end'");
            }
        }
        if !result.permits(decl.ret) {
            return Err(body.input.source.error(
                decl.name.pos,
                format_args!(
                    "'{}' must return {}, found {}",
                    decl.name.text, decl.ret, result.ty
                ),
            ));
        }
        Ok((
            Function {
                name: decl.name.text.into(),
                params: decl
                    .params
                    .iter()
                    .map(|&(name, ty)| (name.into(), ty.storage()))
                    .collect(),
                ret: decl.ret.storage(),
                body: body.code,
                result: result.id,
            },
            body.branches,
        ))
    }

    fn emit(&mut self, inst: Inst, ty: Scalar) -> Result<Value> {
        if self.code.len() >= self.budget {
            return self.input.fail("expanded instruction budget exceeded");
        }
        let id = self.arity + self.code.len();
        self.code.push(inst);
        Ok(Value::new(id, ty))
    }

    fn block(&mut self, depth: usize) -> Result<Value> {
        let start = self.bindings.len();
        while self.input.peek().is_name() && self.input.tokens.get(1).is_some_and(|t| t.text == "=")
        {
            let name = identifier(&mut self.input)?;
            if self.locals.contains_key(name.text) {
                return Err(self
                    .input
                    .source
                    .error(name.pos, format_args!("duplicate binding '{}'", name.text)));
            }
            self.input.require("=")?;
            let init = self.expr(1, depth)?;
            self.input.newline()?;
            self.locals.insert(name.text, Value::new(init.id, init.ty));
            self.bindings.push(name.text);
        }
        let value = self.expr(1, depth)?;
        self.input.newline()?;
        for key in self.bindings.drain(start..) {
            self.locals.remove(key);
        }
        Ok(value)
    }

    fn expr(&mut self, min: u8, depth: usize) -> Result<Value> {
        if depth >= MAX_DEPTH {
            return self.input.fail("expression nesting limit exceeded");
        }
        let mut left = self.atom(depth)?;
        let mut comparison = false;
        loop {
            let text = self.input.peek().text;
            if min <= SHIFT_PRECEDENCE && matches!(text, "<<" | ">>") {
                left = self.shift(left)?;
                continue;
            }
            let Some((op, precedence)) = binary(text) else {
                break;
            };
            if precedence < min {
                break;
            }
            if precedence == 1 {
                if comparison {
                    return self.input.fail("chained comparisons require parentheses");
                }
                comparison = true;
            }
            let token = self.input.next();
            let right = self.expr(precedence + 1, depth + 1)?;
            left = self.operation(left, op, right, token)?;
        }
        Ok(left)
    }

    fn atom(&mut self, depth: usize) -> Result<Value> {
        let token = self.input.next();
        match token.text {
            "(" => {
                let value = self.expr(1, depth + 1)?;
                self.input.require(")")?;
                Ok(value)
            }
            "if" => self.branch(depth + 1, token.pos),
            "true" | "false" => self.emit(Inst::Bit(token.text == "true"), Scalar::Bool),
            _ if width::reserved(token.text) => self.cast(token, depth + 1),
            _ if token.is_name() => {
                if self.input.take("(") {
                    self.call(token, depth + 1)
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
                let mut value = self.emit(Inst::Word(word), Scalar::Word(32))?;
                value.literal_bound = Some(word);
                Ok(value)
            }
            _ => Err(self.input.source.error(token.pos, "expected an expression")),
        }
    }

    fn branch(&mut self, depth: usize, pos: usize) -> Result<Value> {
        let guard = self.expr(1, depth)?;
        if guard.ty != Scalar::Bool {
            return Err(self.input.source.error(pos, "if condition must be Bool"));
        }
        self.input.newline()?;
        let start = self.code.len();
        let yes = self.block(depth)?;
        self.input.require("else")?;
        self.input.newline()?;
        let alternative = self.code.len();
        let no = self.block(depth)?;
        self.input.require("end")?;
        let Some(ty) = yes.common(no) else {
            return Err(self
                .input
                .source
                .error(pos, "if branches must have the same type"));
        };
        self.branches.push(foreign::Branch {
            start,
            alternative,
            join: self.code.len(),
        });
        let mut result = self.emit(Inst::Select(guard.id, yes.id, no.id), ty)?;
        result.literal_bound = yes
            .literal_bound
            .zip(no.literal_bound)
            .map(|(a, b)| a.max(b));
        Ok(result)
    }

    fn call(&mut self, name: Token<'a>, depth: usize) -> Result<Value> {
        let source = self.input.source;
        let Some(&index) = self.declarations.names.get(name.text) else {
            return Err(source.error(name.pos, format_args!("unknown function '{}'", name.text)));
        };
        let callee = &self.declarations.ordered[index];
        let Some(method) = callee.method else {
            return Err(source.error(name.pos, "a law cannot be called as a function"));
        };
        let mut args = Vec::new();
        if !self.input.take(")") {
            loop {
                let pos = self.input.peek().pos;
                let arg = self.expr(1, depth)?;
                if let Some(&(param, expected)) = callee.params.get(args.len()) {
                    if !arg.permits(expected) {
                        return Err(source.error(
                            pos,
                            format_args!(
                                "'{}' expects {expected} for '{param}', found {}",
                                name.text, arg.ty
                            ),
                        ));
                    }
                }
                args.push(arg.id);
                if self.input.take(")") {
                    break;
                }
                self.input.require(",")?;
            }
        }
        if args.len() != callee.params.len() {
            return Err(source.error(
                name.pos,
                format_args!(
                    "'{}' expects {} arguments, found {}",
                    name.text,
                    callee.params.len(),
                    args.len()
                ),
            ));
        }
        self.emit(Inst::Call(method, args), callee.ret)
    }
}

const SHIFT_PRECEDENCE: u8 = 5;

fn binary(text: &str) -> Option<(Op, u8)> {
    Some(match text {
        "*" => (Op::Mul, 7),
        "+" => (Op::Add, 6),
        "-" => (Op::Sub, 6),
        "&" => (Op::And, 4),
        "^" => (Op::Xor, 3),
        "|" => (Op::Or, 2),
        "==" => (Op::Eq, 1),
        "!=" => (Op::Ne, 1),
        "<" => (Op::Lt, 1),
        "<=" => (Op::Le, 1),
        ">" => (Op::Gt, 1),
        ">=" => (Op::Ge, 1),
        _ => return None,
    })
}

#[cfg(test)]
mod tests;
