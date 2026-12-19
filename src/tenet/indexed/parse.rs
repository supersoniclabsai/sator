use super::*;
use crate::hir::lex::{kernel_tokens, Cursor, Source, Token};
use std::collections::BTreeMap;

type Records = BTreeMap<String, Vec<Field>>;

const MAX_COLUMNS: usize = 64;
const MAX_ARGS: usize = 48;
const MAX_STEPS: usize = 128;

fn name<'a>(c: &mut Cursor<'a>) -> Result<&'a str> {
    let t = c.name()?;
    if t.text.len() > 96
        || matches!(
            t.text,
            "U64"
                | "Unit"
                | "Fin"
                | "Ptr"
                | "Vec"
                | "MutVec"
                | "old"
                | "checked"
                | "struct"
                | "contract"
                | "writes"
                | "requires"
                | "ensures"
                | "for"
                | "forall"
                | "in"
        )
    {
        return Err(c.source.error(t.pos, "reserved or oversized identifier"));
    }
    Ok(t.text)
}

fn width(t: &str) -> Option<u8> {
    match t {
        "U32" => Some(32),
        "U64" => Some(64),
        _ => None,
    }
}

fn fields(t: Token<'_>, source: Source<'_>, records: &Records) -> Result<Vec<Field>> {
    if let Some(width) = width(t.text) {
        return Ok(vec![Field {
            path: String::new(),
            width,
        }]);
    }
    records
        .get(t.text)
        .cloned()
        .ok_or_else(|| source.error(t.pos, "expected U32, U64 or an earlier struct"))
}

fn layouts(c: &mut Cursor<'_>, records: &mut Records) -> Result<()> {
    c.skip_lines();
    while c.take("struct") {
        let key = name(c)?;
        if records.len() >= MAX_COLUMNS || records.contains_key(key) {
            return c.fail("too many or duplicate record definitions");
        }
        c.newline()?;
        let mut layout: Vec<Field> = Vec::new();
        while !c.take("end") {
            let field = name(c)?;
            if layout
                .iter()
                .any(|f| f.path.split('.').next() == Some(field))
            {
                return c.fail("duplicate field");
            }
            c.require(":")?;
            for f in fields(c.next(), c.source, records)? {
                let path = if f.path.is_empty() {
                    field.into()
                } else {
                    format!("{field}.{}", f.path)
                };
                if layout.len() >= MAX_COLUMNS || path.len() > 512 {
                    return c.fail("record layout exceeds the field or path limit");
                }
                layout.push(Field {
                    path,
                    width: f.width,
                });
            }
            c.newline()?;
        }
        if layout.is_empty() {
            return c.fail("empty record");
        }
        records.insert(key.into(), layout);
        if !c.tokens.is_empty() {
            c.newline()?;
        }
    }
    Ok(())
}

impl Signature {
    fn arg(&self, key: &str) -> Option<usize> {
        self.args.iter().position(|(n, _)| n == key)
    }
    fn pointer(&self, c: &mut Cursor<'_>) -> Result<usize> {
        let key = name(c)?;
        self.arg(key)
            .filter(|&i| matches!(self.args[i].1, Kind::Pointer(_)))
            .ok_or_else(|| {
                c.source
                    .error(c.peek().pos, "expected a Ptr or Fin parameter")
            })
    }
    fn parse(c: &mut Cursor<'_>, records: &Records) -> Result<Self> {
        c.require("def")?;
        let mut s = Self {
            name: name(c)?.into(),
            args: vec![],
            columns: 0,
        };
        c.require("(")?;
        let size = name(c)?;
        c.require(":")?;
        c.require("U32")?;
        s.args.push((size.into(), Kind::Length));
        while c.take(",") {
            c.skip_lines();
            let key = name(c)?;
            if s.args.len() >= MAX_ARGS || s.arg(key).is_some() {
                return c.fail("too many or duplicate parameters");
            }
            c.require(":")?;
            let t = c.next();
            let kind = match t.text {
                "MutVec" | "Vec" => {
                    c.require("(")?;
                    let ty = c.next();
                    let fields = fields(ty, c.source, records)?;
                    c.require(",")?;
                    c.require(size)?;
                    c.require(")")?;
                    let first = s.columns;
                    s.columns += fields.len();
                    if s.columns > MAX_COLUMNS {
                        return c.fail("at most 64 columns across all regions");
                    }
                    Kind::Region {
                        mutable: t.text == "MutVec",
                        first,
                        element: ty.text.into(),
                        fields,
                    }
                }
                "Ptr" => {
                    c.require("(")?;
                    let origin = name(c)?;
                    let Some(i) = s
                        .arg(origin)
                        .filter(|&i| matches!(s.args[i].1, Kind::Region { .. }))
                    else {
                        return c.fail("Ptr requires a previously declared vector");
                    };
                    c.require(")")?;
                    Kind::Pointer(Some(i))
                }
                "Fin" => {
                    c.require("(")?;
                    c.require(size)?;
                    c.require(")")?;
                    Kind::Pointer(None)
                }
                _ => Kind::Word(
                    width(t.text)
                        .ok_or_else(|| c.source.error(t.pos, "expected region, index or word"))?,
                ),
            };
            s.args.push((key.into(), kind));
        }
        c.require(")")?;
        c.require(":")?;
        c.require("Unit")?;
        c.newline()?;
        if !s
            .args
            .iter()
            .any(|(_, k)| matches!(k, Kind::Region { mutable: true, .. }))
        {
            return c.fail("expected a MutVec");
        }
        Ok(s)
    }
}

#[derive(Default)]
struct Scope<'a> {
    row: Option<&'a str>,
    locals: Vec<(&'a str, u8)>,
    post: bool,
}

struct Parser<'a, 's> {
    c: Cursor<'a>,
    sig: &'s Signature,
    scope: Scope<'a>,
    work: usize,
}

#[derive(Default)]
struct Inference {
    width: Option<u8>,
    largest: u64,
    nodes: usize,
}

impl Inference {
    fn constrain(&mut self, w: u8, c: &Cursor<'_>) -> Result<()> {
        if self.width.is_some_and(|prev| prev != w) {
            return c.fail("mixed word widths in expression");
        }
        self.width = Some(w);
        Ok(())
    }
    fn finish(self, c: &Cursor<'_>) -> Result<u8> {
        let w = self
            .width
            .ok_or_else(|| c.source.error(c.peek().pos, "ambiguous literal width"))?;
        if w == 32 && self.largest > u64::from(u32::MAX) {
            return c.fail("literal exceeds U32");
        }
        Ok(w)
    }
}

fn binary(t: &str) -> Option<(Op, u8)> {
    Some(match t {
        "|" => (Op::Or, 1),
        "^" => (Op::Xor, 2),
        "&" => (Op::And, 3),
        "+" => (Op::Add, 4),
        "-" => (Op::Sub, 4),
        "*" => (Op::Mul, 5),
        _ => return None,
    })
}

impl<'a> Parser<'a, '_> {
    fn test(&mut self) -> Result<Test> {
        let t = self.c.next();
        Ok(match t.text {
            "==" => Test::Eq,
            "!=" => Test::Ne,
            "<" => Test::Lt,
            "<=" => Test::Le,
            ">" => Test::Gt,
            ">=" => Test::Ge,
            _ => return Err(self.c.source.error(t.pos, "expected a comparison")),
        })
    }
    fn range(&mut self) -> Result<()> {
        let id = name(&mut self.c)?;
        if self.sig.arg(id).is_some() {
            return self.c.fail("row index hides a parameter");
        }
        self.c.require("in")?;
        self.c.require("0")?;
        self.c.require("...")?;
        self.c.require(&self.sig.args[0].0)?;
        self.scope.row = Some(id);
        Ok(())
    }
    fn cell(&mut self, writing: bool, wildcard: bool) -> Result<Cell> {
        let n = name(&mut self.c)?;
        let Some(region) = self.sig.arg(n) else {
            return self.c.fail("expected vector name");
        };
        let Kind::Region {
            mutable,
            first,
            fields,
            ..
        } = &self.sig.args[region].1
        else {
            return self.c.fail("expected a vector");
        };
        if writing && !mutable {
            return self.c.fail("cannot write through Vec");
        }
        self.c.require("[")?;
        let index =
            if (wildcard && self.c.take("*")) || self.scope.row.is_some_and(|i| self.c.take(i)) {
                Index::Row
            } else {
                if self.scope.row.is_some() && !self.scope.post {
                    return self.c.fail("a sweep can only access its own row");
                }
                let p = self.sig.pointer(&mut self.c)?;
                if matches!(self.sig.args[p].1,Kind::Pointer(Some(r)) if r!=region) {
                    return self.c.fail("pointer belongs to another region");
                }
                Index::Ptr(p)
            };
        self.c.require("]")?;
        let mut path = String::new();
        while self.c.take(".") {
            if !path.is_empty() {
                path.push('.');
            }
            path.push_str(name(&mut self.c)?);
        }
        let Some(offset) = fields.iter().position(|f| f.path == path) else {
            return self.c.fail("expected a scalar field in this region");
        };
        Ok(Cell {
            region,
            index,
            column: first + offset,
            width: fields[offset].width,
        })
    }

    fn expr(&mut self, state: &mut Inference, min: u8, depth: usize, old: bool) -> Result<Expr> {
        state.nodes += 1;
        if state.nodes > 128 || depth > 32 {
            return self.c.fail("expression too complex");
        }
        let mut lhs = if self.c.take("(") {
            let e = self.expr(state, 0, depth + 1, old)?;
            self.c.require(")")?;
            e
        } else if self.c.take("old") {
            if !self.scope.post || old {
                return self
                    .c
                    .fail("old is only available once per path in ensures");
            }
            self.c.require("(")?;
            let e = self.expr(state, 0, depth + 1, true)?;
            self.c.require(")")?;
            e
        } else {
            let tok = self.c.peek();
            if let Ok(value) = tok.text.parse::<u64>() {
                self.c.next();
                state.largest = state.largest.max(value);
                Expr::Const(value)
            } else if let Some(id) = self.sig.arg(tok.text) {
                match self.sig.args[id].1 {
                    Kind::Word(w) => {
                        self.c.next();
                        state.constrain(w, &self.c)?;
                        Expr::Arg(id)
                    }
                    Kind::Region { .. } => {
                        let cell = self.cell(false, false)?;
                        state.constrain(cell.width, &self.c)?;
                        Expr::Cell(cell, old)
                    }
                    _ => return self.c.fail("length and index parameters are not words"),
                }
            } else if let Some(id) = self.scope.locals.iter().position(|&(k, _)| k == tok.text) {
                self.c.next();
                state.constrain(self.scope.locals[id].1, &self.c)?;
                Expr::Local(id)
            } else {
                return self.c.fail("expected a word, cell or constant");
            }
        };
        while let Some((op, p)) = binary(self.c.peek().text) {
            if p < min {
                break;
            }
            self.c.next();
            let rhs = self.expr(state, p + 1, depth + 1, old)?;
            lhs = Expr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }
    fn step(&mut self) -> Result<()> {
        self.work += 1;
        if self.work > MAX_STEPS {
            return self.c.fail("indexed procedure exceeds step limit");
        }
        Ok(())
    }
    fn contract(&mut self) -> Result<Contract> {
        let mut spec = Contract::default();
        while matches!(self.c.peek().text, "requires" | "writes" | "ensures") {
            self.step()?;
            if self.c.take("requires") {
                let a = self.sig.pointer(&mut self.c)?;
                let op = self.test()?;
                let b = self.sig.pointer(&mut self.c)?;
                spec.pre.push((a, op, b));
            } else if self.c.take("writes") {
                loop {
                    self.step()?;
                    let field = self.cell(true, true)?;
                    if spec.writes.contains(&field) {
                        return self.c.fail("duplicate write permission");
                    }
                    spec.writes.push(field);
                    if !self.c.take(",") {
                        break;
                    }
                }
            } else {
                self.c.require("ensures")?;
                self.scope.post = true;
                let all = self.c.take("forall");
                if all {
                    self.range()?;
                    self.c.require(",")?;
                }
                let mut state = Inference::default();
                let lhs = self.expr(&mut state, 0, 0, false)?;
                let op = self.test()?;
                let rhs = self.expr(&mut state, 0, 0, false)?;
                let width = state.finish(&self.c)?;
                spec.post.push(Claim {
                    all,
                    lhs,
                    op,
                    rhs,
                    width,
                });
                self.scope = Scope::default();
            }
            self.c.newline()?;
        }
        if spec.writes.is_empty() || spec.post.is_empty() {
            return self
                .c
                .fail("a contract requires writes and ensures clauses");
        }
        Ok(spec)
    }
    fn action(&mut self, spec: &Contract) -> Result<Action> {
        self.step()?;
        if self.scope.row.is_some() && self.c.tokens.get(1).is_some_and(|t| t.text == "=") {
            let var = name(&mut self.c)?;
            if self.sig.arg(var).is_some()
                || self.scope.row == Some(var)
                || self.scope.locals.iter().any(|&(n, _)| n == var)
            {
                return self.c.fail("row-local name already in use");
            }
            self.c.require("=")?;
            let mut state = Inference::default();
            let expr = self.expr(&mut state, 0, 0, false)?;
            let width = state.finish(&self.c)?;
            let id = self.scope.locals.len();
            self.scope.locals.push((var, width));
            self.c.newline()?;
            Ok(Action::Bind(id, width, expr))
        } else {
            let dest = self.cell(true, false)?;
            spec.permission(dest)
                .map_err(|err| self.c.source.error(self.c.peek().pos, err))?;
            self.c.require("=")?;
            let mut state = Inference {
                width: Some(dest.width),
                ..Inference::default()
            };
            let expr = self.expr(&mut state, 0, 0, false)?;
            state.finish(&self.c)?;
            self.c.newline()?;
            Ok(Action::Set(dest, expr))
        }
    }
    fn body(&mut self, spec: &Contract) -> Result<Vec<Command>> {
        let mut body = Vec::new();
        while !self.c.take("end") {
            if self.c.take("for") {
                self.step()?;
                self.range()?;
                self.c.newline()?;
                let mut actions = Vec::new();
                while !self.c.take("end") {
                    actions.push(self.action(spec)?);
                }
                if !actions.iter().any(|a| matches!(a, Action::Set(..))) {
                    return self.c.fail("a sweep must update at least one field");
                }
                self.c.newline()?;
                self.scope = Scope::default();
                body.push(Command::Each(actions));
            } else {
                let Action::Set(cell, expr) = self.action(spec)? else {
                    return self.c.fail("expected a point update");
                };
                body.push(Command::Point(cell, expr));
            }
        }
        if body.is_empty() {
            return self.c.fail("expected at least one update");
        }
        self.end()?;
        Ok(body)
    }
    fn end(&mut self) -> Result<()> {
        self.c.skip_lines();
        if !self.c.tokens.is_empty() {
            return self.c.fail("unexpected text after procedure");
        }
        Ok(())
    }
}

fn external(file: &str, text: &str, sig: &Signature, remaining: &mut usize) -> Result<Contract> {
    let source = Source { file, text };
    let tokens = kernel_tokens(source, remaining)?;
    let mut c = Cursor {
        source,
        tokens: &tokens,
    };
    let mut records = Records::new();
    layouts(&mut c, &mut records)?;
    c.require("contract")?;
    let contract_sig = Signature::parse(&mut c, &records)?;
    if sig != &contract_sig {
        return c.fail("reviewed signature or record layout does not match");
    }
    let mut parser = Parser {
        c,
        sig,
        scope: Scope::default(),
        work: 0,
    };
    let spec = parser.contract()?;
    parser.c.require("end")?;
    parser.end()?;
    Ok(spec)
}

/// Accept a self-contained procedure, with optional record declarations in
/// required modules. An independent contract must repeat its own schema.
pub fn parse(sources: &[(&str, &str)], specs: &[(String, String)]) -> Result<Procedure> {
    let mut records = Records::new();
    let mut remaining = 32768;
    let mut unit = None;
    for &(file, text) in sources {
        let source = Source { file, text };
        let tokens = kernel_tokens(source, &mut remaining)?;
        let mut c = Cursor {
            source,
            tokens: &tokens,
        };
        c.skip_lines();
        if c.tokens.iter().any(|t| t.text == "checked") {
            if unit.is_some() {
                return c.fail("one checked procedure per project");
            }
            unit = Some((source, tokens));
        } else {
            layouts(&mut c, &mut records)?;
            if !c.tokens.is_empty() {
                return c.fail("expected record declarations");
            }
        }
    }
    let (source, tokens) = unit.ok_or("missing checked def")?;
    let mut c = Cursor {
        source,
        tokens: &tokens,
    };
    layouts(&mut c, &mut records)?;
    c.require("checked")?;
    let sig = Signature::parse(&mut c, &records)?;
    let mut parser = Parser {
        c,
        sig: &sig,
        scope: Scope::default(),
        work: 0,
    };
    let contract = match specs {
        [] => parser.contract()?,
        [(name, text)] => external(name, text, &sig, &mut remaining)?,
        _ => return parser.c.fail("expected a single reviewed contract"),
    };
    let body = parser.body(&contract)?;
    Ok(Procedure {
        sig,
        contract,
        body,
    })
}
