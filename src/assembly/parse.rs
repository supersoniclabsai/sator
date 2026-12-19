//! One bounded, line-oriented pass followed by local symbol resolution.
//! Calls use relocation-table indices until every local declaration is known.

use super::{charge, Function, Id, Inst, Kind, Module, Program, Result, Ty, OPCODES};
use std::collections::HashMap;
use std::fmt::Display;
use std::str::Lines;

pub(crate) struct Row<'a> {
    pub(crate) file: &'a str,
    pub(crate) line: usize,
    pub(crate) rest: &'a str,
}

fn trim(s: &str) -> &str {
    s.trim_start_matches([' ', '\t'])
}

impl<'a> Row<'a> {
    pub(crate) fn error(&self, message: impl Display) -> String {
        format!("{}:{}: {message}", self.file, self.line)
    }

    pub(crate) fn done(&self) -> Result<()> {
        if self.rest.is_empty() {
            Ok(())
        } else {
            Err(self.error("unexpected trailing tokens"))
        }
    }

    pub(crate) fn eat(&mut self, token: &str) -> bool {
        if let Some(rem) = self.rest.strip_prefix(token) {
            self.rest = trim(rem);
            true
        } else {
            false
        }
    }

    pub(crate) fn require(&mut self, token: &str) -> Result<()> {
        if !self.eat(token) {
            return Err(self.error(format_args!("expected {token}")));
        }
        Ok(())
    }

    pub(crate) fn name(&mut self) -> Result<&'a str> {
        if !matches!(
            self.rest.as_bytes().first(),
            Some(b'a'..=b'z' | b'A'..=b'Z' | b'_')
        ) {
            return Err(self.error("expected an identifier"));
        }
        let n = self
            .rest
            .bytes()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
            .count();
        let (name, rest) = self.rest.split_at(n);
        self.rest = trim(rest);
        Ok(name)
    }

    fn symbol(&mut self) -> Result<&'a str> {
        let Some(rest) = self.rest.strip_prefix('$') else {
            return self.name();
        };
        let len = rest.bytes().take_while(u8::is_ascii_digit).count();
        if len == 0 {
            return Err(self.error("malformed private symbol"));
        }
        let (name, rest) = self.rest.split_at(len + 1);
        self.rest = trim(rest);
        Ok(name)
    }

    pub(crate) fn decimal(&mut self) -> Result<u32> {
        let len = self.rest.bytes().take_while(u8::is_ascii_digit).count();
        let (digits, rest) = self.rest.split_at(len);
        self.rest = trim(rest);
        digits
            .parse()
            .map_err(|_| self.error("expected an unsigned 32-bit decimal"))
    }

    pub(crate) fn value(&mut self) -> Result<Id> {
        self.rest = self
            .rest
            .strip_prefix('%')
            .ok_or_else(|| self.error("expected %value"))?;
        Ok(self.decimal()? as Id)
    }

    fn ty(&mut self) -> Result<Ty> {
        match self.name()? {
            "U32" => Ok(Ty::U32),
            "Bool" => Ok(Ty::Bool),
            _ => Err(self.error("unknown scalar type")),
        }
    }

    pub(crate) fn list<T>(
        &mut self,
        budget: &mut usize,
        mut parse: impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<Vec<T>> {
        self.require("(")?;
        let mut items = Vec::new();
        if !self.eat(")") {
            loop {
                charge(budget, 1)?;
                items.push(parse(self)?);
                if self.eat(")") {
                    break;
                }
                self.require(",")?;
            }
        }
        Ok(items)
    }

    fn header(&mut self, budget: &mut usize) -> Result<(Kind, &'a str, Function)> {
        charge(budget, 1)?;
        let kind = match self.name()? {
            "import" => Kind::Import,
            "export" => Kind::Export,
            "private" => Kind::Private,
            "law" => Kind::Law,
            _ => return Err(self.error("expected import, export, private or law")),
        };
        let name = if kind == Kind::Private {
            self.symbol()?
        } else {
            self.name()?
        };
        let params = self.list(budget, |row| {
            let name = if kind == Kind::Import {
                // Only ordered types belong to an imported signature.
                String::new()
            } else {
                let name = row.name()?;
                row.require(":")?;
                name.to_owned()
            };
            Ok((name, row.ty()?))
        })?;
        self.require("->")?;
        let ret = self.ty()?;
        if kind == Kind::Law && ret != Ty::Bool {
            return Err(self.error("law must return Bool"));
        }
        self.done()?;
        let f = Function {
            name: name.to_owned(),
            params,
            ret,
            body: Vec::new(),
            result: 0,
        };
        Ok((kind, name, f))
    }

    fn instruction(
        &mut self,
        budget: &mut usize,
        calls: &mut Vec<(usize, &'a str)>,
    ) -> Result<Inst> {
        let inst = match self.name()? {
            "word" => Inst::Word(self.decimal()?),
            "bit" => Inst::Bit(match self.name()? {
                "true" => true,
                "false" => false,
                _ => return Err(self.error("expected true or false")),
            }),
            "select" => Inst::Select(self.value()?, self.value()?, self.value()?),
            "call" => {
                let symbol = self.symbol()?;
                let args = self.list(budget, Self::value)?;
                let slot = calls.len();
                calls.push((self.line, symbol));
                Inst::Call(slot, args)
            }
            name => {
                let &(op, _) = OPCODES
                    .iter()
                    .find(|(_, s)| *s == name)
                    .ok_or_else(|| self.error("unknown instruction"))?;
                Inst::Binary(op, self.value()?, self.value()?)
            }
        };
        self.done()?;
        Ok(inst)
    }
}

#[derive(Clone)]
pub(crate) struct Reader<'a> {
    pub(crate) file: &'a str,
    pub(crate) lines: std::iter::Enumerate<Lines<'a>>,
}

impl<'a> Reader<'a> {
    pub(crate) fn next(&mut self) -> Option<Row<'a>> {
        for (i, line) in &mut self.lines {
            let rest = trim(line.split_once('#').map_or(line, |(s, _)| s));
            if !rest.is_empty() {
                return Some(Row {
                    file: self.file,
                    line: i + 1,
                    rest,
                });
            }
        }
        None
    }

    pub(crate) fn require(&mut self) -> Result<Row<'a>> {
        self.next()
            .ok_or_else(|| format!("{}: unexpected end of assembly", self.file))
    }

    fn body(
        &mut self,
        f: &mut Function,
        budget: &mut usize,
        calls: &mut Vec<(usize, &'a str)>,
    ) -> Result<()> {
        loop {
            let mut row = self.require()?;
            if !row.rest.starts_with('%') {
                if row.name()? != "return" {
                    return Err(row.error("expected assignment or return"));
                }
                f.result = row.value()?;
                row.done()?;
                let mut end = self.require()?;
                end.require("end")?;
                return end.done();
            }
            charge(budget, 1)?;
            let id = row.value()?;
            let next = f.params.len() + f.body.len();
            if id != next {
                return Err(row.error(format_args!("expected assignment to %{next}")));
            }
            row.require("=")?;
            f.body.push(row.instruction(budget, calls)?);
        }
    }
}

pub(super) fn module<'a>(file: &'a str, text: &'a str, budget: &mut usize) -> Result<Module<'a>> {
    let mut input = Reader {
        file,
        lines: text.lines().enumerate(),
    };
    let mut header = input.require()?;
    if header.name()? != "sator" || header.rest.trim_end_matches([' ', '\t']) != "1" {
        return Err(header.error("expected sator 1 assembly header"));
    }
    let mut program = Program::default();
    let mut symbols = Vec::new();
    let mut names = HashMap::new();
    let mut calls = Vec::new();
    while let Some(mut row) = input.next() {
        let (kind, name, mut f) = row.header(budget)?;
        let slot = (kind != Kind::Law).then_some(program.functions.len());
        if names.insert(name, slot).is_some() {
            return Err(row.error(format_args!("duplicate declaration {name}")));
        }
        if kind != Kind::Import {
            input.body(&mut f, budget, &mut calls)?;
        }
        if kind == Kind::Law {
            program.laws.push(f);
        } else {
            symbols.push((kind, row.line));
            program.functions.push(f);
        }
    }

    // The only lookup here is in the current module. A matching spelling
    // in a different file cannot rescue an undeclared or non-callable name.
    for f in program.functions.iter_mut().chain(&mut program.laws) {
        for inst in &mut f.body {
            if let Inst::Call(slot, _) = inst {
                let (line, name) = calls[*slot];
                let Some(&Some(id)) = names.get(name) else {
                    return Err(format!(
                        "{file}:{line}: undeclared or non-callable symbol {name}"
                    ));
                };
                *slot = id;
            }
        }
    }
    for (f, &(kind, line)) in program.functions.iter().zip(&symbols) {
        if kind != Kind::Import {
            f.types(&program)
                .map_err(|e| format!("{file}:{line}: {e}"))?;
        }
    }
    for law in &program.laws {
        law.types(&program).map_err(|e| format!("{file}: {e}"))?;
    }
    Ok(Module {
        file,
        program,
        symbols,
    })
}
