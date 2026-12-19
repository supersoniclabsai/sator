//! Pure, returning kernel trees. Function indices follow declaration order.
//! Values stay on the Wasm operand stack until both operands are ready.
//! Scratch locals are private to each activation, including recursive calls.
use super::{Expr, Function, Module, Node, Result, Stmt, Ty};
use crate::emit::wasm::{get, section, signed, unsigned};

fn tag(t: &Ty) -> Result<u8> {
    match t {
        Ty::Bool | Ty::U32 => Ok(0x7f),
        Ty::F64 => Ok(0x7c),
        _ => Err("Wasm kernel requires Bool, U32 or F64".into()),
    }
}

fn binary(op: &str, double: bool) -> Result<u8> {
    let (word, float) = match op {
        "+" => (0x6a, 0xa0),
        "-" => (0x6b, 0xa1),
        "*" => (0x6c, 0xa2),
        "/" => (0x6e, 0xa3),
        "==" => (0x46, 0x61),
        "!=" => (0x47, 0x62),
        "<" => (0x49, 0x63),
        ">" => (0x4b, 0x64),
        "<=" => (0x4d, 0x65),
        ">=" => (0x4f, 0x66),
        "%" if double => return Err("F64 remainder has no Wasm instruction".into()),
        "%" => (0x70, 0),
        "&" => (0x71, 0),
        "|" => (0x72, 0),
        "^" => (0x73, 0),
        _ => return Err(format!("unsupported kernel Wasm operator {op}")),
    };
    Ok(if double { float } else { word })
}

struct Body<'a> {
    code: Vec<u8>,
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
                let i = self.scratch + if double { 0 } else { 2 };
                self.save(i + 1);
                self.save(i);
                let c = &mut self.code;
                get(c, i);
                get(c, i + 1);
                get(c, i);
                get(c, i + 1);
                c.push(binary(if op == "min" { "<=" } else { ">=" }, double)?);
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
        match &e.kind {
            Node::Word(n) => {
                self.code.push(0x41);
                signed(&mut self.code, *n as i32);
            }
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
                if e.ty == Ty::U32 {
                    self.code.extend([0x41, 0]);
                }
                self.expr(x)?;
                self.code.push(match (op.as_str(), &e.ty) {
                    ("!", Ty::Bool) => 0x45,
                    ("-", Ty::U32) => 0x6b,
                    ("-", Ty::F64) => 0x9a,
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
                self.code.push(binary(op, x.ty == Ty::F64)?);
            }
            Node::Builtin(name, args) if name == "select" => {
                self.expr(&args[0])?;
                self.code.extend([4, tag(&e.ty)?]);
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
        let outer = self.names.len();
        for s in body {
            match s {
                Stmt::Return(Some(e)) => {
                    self.expr(e)?;
                    if e.ty == Ty::F64 {
                        self.observe();
                    }
                }
                Stmt::Let(name, e) => {
                    self.expr(e)?;
                    let i = self.scratch + self.locals.len();
                    self.locals.push(tag(&e.ty)?);
                    self.names.push((name, i));
                    self.save(i);
                }
                Stmt::If(c, y, n) => {
                    self.expr(c)?;
                    self.code.push(4);
                    self.code.push(self.result);
                    self.block(y)?;
                    self.code.push(5);
                    self.block(n)?;
                    self.code.push(11);
                }
                _ => return Err("unsupported kernel Wasm statement".into()),
            }
        }
        self.names.truncate(outer);
        Ok(())
    }
}

fn body(f: &Function) -> Result<Vec<u8>> {
    let mut b = Body {
        code: vec![],
        scratch: f.params.len(),
        locals: vec![0x7c, 0x7c, 0x7f, 0x7f],
        names: vec![],
        result: tag(&f.ret)?,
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
        // Check the tree restrictions including terminal branches before emission.
        self.float_tree(entry)?;
        let mut module = b"\0asm\x01\0\0\0".to_vec();
        let mut types = vec![];
        unsigned(&mut types, self.len());
        let mut ids = types.clone();
        let mut code = types.clone();
        for (i, f) in self.functions.iter().enumerate() {
            types.push(0x60);
            unsigned(&mut types, f.params.len());
            for (_, t) in &f.params {
                types.push(tag(t)?);
            }
            types.extend([1, tag(&f.ret)?]);
            unsigned(&mut ids, i);
            let bytes = body(f)?;
            unsigned(&mut code, bytes.len());
            code.extend(bytes);
        }
        let mut export = vec![1];
        unsigned(&mut export, entry.len());
        export.extend(entry.as_bytes());
        export.push(0);
        unsigned(&mut export, self.entry(entry)?);
        section(&mut module, 1, &types);
        section(&mut module, 3, &ids);
        section(&mut module, 7, &export);
        section(&mut module, 10, &code);
        Ok(module)
    }
}
