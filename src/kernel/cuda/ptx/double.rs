//! The worker ABI and private memory use low word first. Reconstruct the
//! binary64 register only at an arithmetic instruction or conversion.
use super::{Emitter, Expr, Result, Ty, Value, Words};

impl Emitter<'_> {
    pub(super) fn pair_value(&mut self, e: &Expr) -> Result<String> {
        let words = self.expr(e)?.data()?;
        self.join_double(&words)
    }

    fn join_double(&mut self, words: &[String]) -> Result<String> {
        let [lo, hi] = words else {
            return Err("invalid 64-bit register pair".into());
        };
        self.wide("mov.b64", format_args!("{{{lo}, {hi}}}"))
    }

    pub(super) fn split_double(&mut self, x: &str) -> Result<Words> {
        let lo = self.registers.word();
        let hi = self.registers.word();
        self.line(format_args!("mov.b64 {{{lo}, {hi}}}, {x};"))?;
        Ok(vec![lo, hi])
    }

    pub(super) fn capture_value(&mut self, ty: &Ty, values: &mut Words) -> Result<()> {
        match ty {
            Ty::Tuple(ts) => {
                for t in ts {
                    self.capture_value(t, values)?;
                }
            }
            Ty::F64 | Ty::U64 | Ty::I64 => {
                let x = self.parameter(true)?;
                values.extend(self.split_double(&x)?);
            }
            Ty::Bool | Ty::U32 | Ty::I32 | Ty::F32 => values.push(self.parameter(false)?),
            _ => return Err("invalid GPU capture".into()),
        }
        Ok(())
    }

    pub(super) fn canonical_double(&mut self, x: &str) -> Result<String> {
        let nan = self.pred("nan.f64", format_args!("{x}, {x}"))?;
        self.wide("selp.b64", format_args!("0x7ff8000000000000, {x}, {nan}"))
    }

    pub(super) fn output_words(&mut self, ty: &Ty, words: &mut [String]) -> Result<()> {
        if words.len() != super::fields(ty)? {
            return Err("wrong GPU result layout".into());
        }
        match ty {
            Ty::F64 => {
                let value = self.join_double(words)?;
                let bits = self.canonical_double(&value)?;
                words.clone_from_slice(&self.split_double(&bits)?);
            }
            Ty::F32 => words[0] = self.canonical(&words[0])?,
            Ty::Tuple(ts) => {
                let mut remaining = words;
                for t in ts {
                    let (part, rest) = remaining.split_at_mut(super::fields(t)?);
                    self.output_words(t, part)?;
                    remaining = rest;
                }
            }
            _ => {}
        }
        Ok(())
    }

    pub(super) fn binary_double(&mut self, op: &str, a: &Expr, b: &Expr) -> Result<Value> {
        let x = self.pair_value(a)?;
        let y = self.pair_value(b)?;
        let instr = match op {
            "+" => "add.rn.f64",
            "-" => "sub.rn.f64",
            "*" => "mul.rn.f64",
            "/" => "div.rn.f64",
            "%" => return Err("F64 remainder is outside the GPU profile".into()),
            _ => {
                let cmp = match op {
                    "==" => "eq",
                    "!=" => "neu",
                    "<" => "lt",
                    "<=" => "le",
                    ">" => "gt",
                    ">=" => "ge",
                    _ => return Err("unknown F64 comparison".into()),
                };
                let test = self.pred(&format!("{cmp}.f64"), format_args!("{x}, {y}"))?;
                return Ok(Value::Data(vec![
                    self.word("selp.b32", format_args!("1, 0, {test}"))?
                ]));
            }
        };
        let result = self.wide(instr, format_args!("{x}, {y}"))?;
        Ok(Value::Data(self.split_double(&result)?))
    }

    pub(super) fn double_builtin(&mut self, name: &str, args: &[Expr]) -> Result<Value> {
        let a = &args[0];
        if name == "as_double" {
            let lo = self.expr(a)?.scalar()?;
            let hi = self.expr(&args[1])?.scalar()?;
            return Ok(Value::Data(vec![lo, hi]));
        }
        if name == "double" {
            let x = self.expr(a)?.scalar()?;
            let instr = if a.ty == Ty::U32 {
                "cvt.rn.f64.u32"
            } else {
                "cvt.f64.f32"
            };
            let d = self.wide(instr, x)?;
            return Ok(Value::Data(self.split_double(&d)?));
        }
        let x = self.pair_value(a)?;
        let d = match name {
            "abs" => self.wide("abs.f64", x)?,
            "neg" => self.wide("neg.f64", x)?,
            "sqrt" => self.wide("sqrt.rn.f64", x)?,
            "float" => return Ok(Value::Data(vec![self.word("cvt.rn.f32.f64", x)?])),
            "bits_lo" | "bits_hi" => {
                let bits = self.canonical_double(&x)?;
                let mut words = self.split_double(&bits)?;
                return Ok(Value::Data(vec![
                    words.remove(usize::from(name == "bits_hi"))
                ]));
            }
            "word" => {
                let keep = self.pred("gt.f64", format_args!("{x}, 0d0000000000000000"))?;
                let high = self.pred("ge.f64", format_args!("{x}, 0d41f0000000000000"))?;
                let raw = self.word("cvt.rzi.u32.f64", &x)?;
                let clipped = self.word("selp.b32", format_args!("0xffffffff, {raw}, {high}"))?;
                return Ok(Value::Data(vec![
                    self.word("selp.b32", format_args!("{clipped}, 0, {keep}"))?
                ]));
            }
            "min" | "max" => {
                let y = self.pair_value(&args[1])?;
                let cmp = if name == "min" { "le.f64" } else { "ge.f64" };
                let prefer = self.pred(cmp, format_args!("{x}, {y}"))?;
                let rhs_nan = self.pred("nan.f64", format_args!("{y}, {y}"))?;
                let ordered = self.wide("selp.b64", format_args!("{x}, {y}, {prefer}"))?;
                self.wide("selp.b64", format_args!("{x}, {ordered}, {rhs_nan}"))?
            }
            _ => return Err("unsupported F64 intrinsic".into()),
        };
        Ok(Value::Data(self.split_double(&d)?))
    }
}
