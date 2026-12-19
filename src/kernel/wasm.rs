//! Pure, returning kernel trees. Function indices follow declaration order.
//! Values stay on the Wasm operand stack until both operands are ready.
//! Scratch locals are private to each activation, including recursive calls.
mod integer;

use super::{Expr, Function, Module, Node, Result, Stmt, Ty};
use crate::emit::wasm::{get, section, signed, unsigned};

fn tag(t: &Ty, words: bool) -> Result<u8> {
    match t {
        Ty::Bool | Ty::U32 => Ok(0x7f),
        Ty::I32 if words => Ok(0x7f),
        Ty::U64 | Ty::I64 if words => Ok(0x7e),
        Ty::F64 if !words => Ok(0x7c),
        _ if words => Err("signed Wasm requires Bool, I32, U32, I64 or U64".into()),
        _ => Err("Wasm kernel requires Bool, U32 or F64".into()),
    }
}

fn binary(op: &str, ty: &Ty) -> Result<u8> {
    if *ty != Ty::F64 {
        return integer::opcode(op, ty);
    }
    Ok(match op {
        "+" => 0xa0,
        "-" => 0xa1,
        "*" => 0xa2,
        "/" => 0xa3,
        "==" => 0x61,
        "!=" => 0x62,
        "<" => 0x63,
        ">" => 0x64,
        "<=" => 0x65,
        ">=" => 0x66,
        "%" => return Err("F64 remainder has no Wasm instruction".into()),
        _ => return Err(format!("unsupported kernel Wasm operator {op}")),
    })
}

struct Body<'a> {
    code: Vec<u8>,
    words: bool,
    result: u8,
    scratch: usize,
    locals: Vec<u8>,
    names: Vec<(&'a str, usize)>,
}

impl<'a> Body<'a> {
    fn save(&mut self, i: usize) {
        self.code.push(0x21);
        unsigned(&mut self.code, i);
    }

    fn scratch_index(&self, ty: &Ty) -> usize {
        match ty {
            Ty::F64 | Ty::I64 | Ty::U64 => self.scratch,
            _ => self.scratch + 2,
        }
    }

    fn save_pair(&mut self, ty: &Ty) -> usize {
        let i = self.scratch_index(ty);
        self.save(i + 1);
        self.save(i);
        i
    }

    // Preserve both zeros. Publish all NaNs as 0x7ff8000000000000.
    fn observe(&mut self) {
        let i = self.scratch;
        self.save(i);
        let c = &mut self.code;
        get(c, i);
        c.push(0x44);
        c.extend(0x7ff8_0000_0000_0000u64.to_le_bytes());
        get(c, i);
        get(c, i);
        c.extend([0x61, 0x1b]);
    }

    fn builtin(&mut self, op: &str, x: &Ty, out: &Ty) -> Result<()> {
        let double = *x == Ty::F64;
        match op {
            "I32" | "I64" | "U32" | "U64" if self.words => integer::cast(&mut self.code, x, out)?,
            "abs" if x.signed() => self.absolute(x)?,
            "F64" | "double" | "U32" | "word" if x == out => (),
            "F64" | "double" => self.code.push(0xb8),
            "U32" | "word" => self.code.extend([0xfc, 3]), // i32.trunc_sat_f64_u
            "sqrt" => self.code.push(0x9f),
            "abs" => self.code.push(0x99),
            "bits_lo" | "bits_hi" => {
                self.observe();
                self.code.push(0xbd);
                if op == "bits_hi" {
                    self.code.extend([0x42, 32, 0x88]);
                }
                self.code.push(0xa7);
            }
            "min" | "max" => {
                // Wasm f64.min/max differ on NaN and equal signed zeros.
                let i = self.save_pair(x);
                let c = &mut self.code;
                get(c, i);
                get(c, i + 1);
                get(c, i);
                get(c, i + 1);
                c.push(binary(if op == "min" { "<=" } else { ">=" }, x)?);
                if double {
                    get(c, i + 1);
                    get(c, i + 1);
                    c.extend([0x62, 0x72]);
                }
                c.push(0x1b);
            }
            _ => return Err(format!("unsupported kernel Wasm builtin {op}")),
        }
        Ok(())
    }

    fn expr(&mut self, e: &Expr) -> Result<()> {
        tag(&e.ty, self.words)?;
        match &e.kind {
            Node::Word(n) if matches!(e.ty, Ty::U32 | Ty::I32) => {
                self.code.push(0x41);
                signed(&mut self.code, *n as i32);
            }
            Node::WideWord(n) if integer::wide(&e.ty) => integer::literal64(&mut self.code, *n),
            Node::Bool(b) => self.code.extend([0x41, u8::from(*b)]),
            Node::Double(x) => {
                self.code.push(0x44);
                self.code.extend(x.to_le_bytes());
            }
            Node::Var(name) => {
                let (_, i) = self
                    .names
                    .iter()
                    .rev()
                    .find(|(v, _)| v == name)
                    .ok_or("missing Wasm local")?;
                get(&mut self.code, *i);
            }
            Node::Unary(op, x) => {
                if op == "-" && e.ty != Ty::F64 {
                    self.code.extend([integer::constant(&e.ty), 0]);
                } else if op == "~" {
                    self.code.extend([integer::constant(&e.ty), 0x7f]);
                }
                self.expr(x)?;
                self.code.push(match (op.as_str(), &e.ty) {
                    ("!", Ty::Bool) => 0x45,
                    ("-", Ty::F64) => 0x9a,
                    ("-", ty) => integer::opcode("-", ty)?,
                    ("~", ty) => integer::opcode("^", ty)?,
                    _ => return Err("unsupported kernel Wasm unary".into()),
                });
            }
            Node::Binary(op, x, y) if op == "&&" || op == "||" => {
                self.expr(x)?;
                self.code.extend([4, 0x7f]);
                if op == "&&" {
                    self.expr(y)?;
                    self.code.extend([5, 0x41, 0]);
                } else {
                    self.code.extend([0x41, 1, 5]);
                    self.expr(y)?;
                }
                self.code.push(11);
            }
            Node::Binary(op, x, y) => {
                self.expr(x)?;
                self.expr(y)?;
                if op == "/" && x.ty.signed() {
                    self.quotient(&x.ty)?;
                } else {
                    if matches!(op.as_str(), "<<" | ">>") {
                        integer::cast(&mut self.code, &y.ty, &x.ty)?;
                    }
                    self.code.push(binary(op, &x.ty)?);
                }
            }
            Node::Builtin(name, args) if name == "select" => {
                self.expr(&args[0])?;
                self.code.extend([4, tag(&e.ty, self.words)?]);
                self.expr(&args[1])?;
                self.code.push(5);
                self.expr(&args[2])?;
                self.code.push(11);
            }
            Node::Builtin(name, args) if name == "as_double" => {
                self.expr(&args[0])?;
                self.code.push(0xad);
                self.expr(&args[1])?;
                self.code.extend([0xad, 0x42, 32, 0x86, 0x84, 0xbf]);
            }
            Node::Builtin(name, args) => {
                for a in args {
                    self.expr(a)?;
                }
                self.builtin(
                    name,
                    &args.first().ok_or("missing builtin operand")?.ty,
                    &e.ty,
                )?;
            }
            Node::Call(id, args) => {
                for a in args {
                    self.expr(a)?;
                }
                self.code.push(0x10);
                unsigned(&mut self.code, *id);
            }
            _ => return Err("unsupported kernel Wasm expression".into()),
        }
        Ok(())
    }

    fn block(&mut self, body: &'a [Stmt]) -> Result<()> {
        let Some((last, bindings)) = body.split_last() else {
            return Err("expected a returning Wasm branch".into());
        };
        let outer = self.names.len();
        for s in bindings {
            let Stmt::Let(name, e) = s else {
                return Err("Wasm kernels require immutable bindings before the result".into());
            };
            self.expr(e)?;
            let i = self.scratch + self.locals.len();
            self.locals.push(tag(&e.ty, self.words)?);
            self.names.push((name, i));
            self.save(i);
        }
        match last {
            Stmt::Return(Some(e)) => {
                self.expr(e)?;
                if e.ty == Ty::F64 {
                    self.observe();
                }
            }
            Stmt::If(c, y, n) => {
                self.expr(c)?;
                self.code.extend([4, self.result]);
                self.block(y)?;
                self.code.push(5);
                self.block(n)?;
                self.code.push(11);
            }
            _ => return Err("expected a Wasm return or two returning branches".into()),
        }
        self.names.truncate(outer);
        Ok(())
    }
}

fn body(f: &Function, words: bool) -> Result<Vec<u8>> {
    let wide = if words { 0x7e } else { 0x7c };
    let mut b = Body {
        code: vec![],
        words,
        scratch: f.params.len(),
        locals: vec![wide, wide, 0x7f, 0x7f],
        names: vec![],
        result: tag(&f.ret, words)?,
    };
    for (i, (name, t)) in f.params.iter().enumerate() {
        b.names.push((name, i));
        if *t == Ty::Bool {
            get(&mut b.code, i);
            b.code.extend([0x41, 1, 0x4b, 4, 0x40, 0, 11]);
        }
    }
    b.block(&f.body)?;
    if b.locals.len() + b.scratch > 50000 {
        return Err("too many kernel Wasm locals".into());
    }
    let mut out = vec![];
    unsigned(&mut out, b.locals.len());
    for t in b.locals {
        out.extend([1, t]);
    }
    out.extend(b.code);
    out.push(11);
    Ok(out)
}

impl Module {
    pub fn wasm(&self, entry: &str) -> Result<Vec<u8>> {
        let index = self.entry(entry)?;
        if self.has_nat {
            return Err("Nat is unavailable in Wasm kernels".into());
        }
        if self.has_signed {
            if !self.laws.is_empty() || self.functions.iter().any(|f| f.signature.active()) {
                return Err("induction and dependent signatures require separate proofs".into());
            }
        } else {
            // Keep the binary64 reviewer and its domain unchanged.
            self.float_tree(entry)?;
        }
        let mut module = b"\0asm\x01\0\0\0".to_vec();
        let mut types = vec![];
        unsigned(&mut types, self.len());
        let mut ids = types.clone();
        let mut code = types.clone();
        for (i, f) in self.functions.iter().enumerate() {
            types.push(0x60);
            unsigned(&mut types, f.params.len());
            for (_, t) in &f.params {
                types.push(tag(t, self.has_signed)?);
            }
            types.extend([1, tag(&f.ret, self.has_signed)?]);
            unsigned(&mut ids, i);
            let bytes = body(f, self.has_signed)?;
            unsigned(&mut code, bytes.len());
            code.extend(bytes);
        }
        let mut export = vec![1];
        unsigned(&mut export, entry.len());
        export.extend(entry.as_bytes());
        export.push(0);
        unsigned(&mut export, index);
        section(&mut module, 1, &types);
        section(&mut module, 3, &ids);
        section(&mut module, 7, &export);
        section(&mut module, 10, &code);
        Ok(module)
    }
}
