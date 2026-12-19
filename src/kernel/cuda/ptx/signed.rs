//! Signed interpretations of the existing one- and two-word registers.
//! Arithmetic keeps the low bits. See proof/SignedGpu.lean.
use super::{Emitter, Expr, Result, Ty, Value};
use std::fmt::Display;

impl Emitter<'_> {
    fn int_op(&mut self, bits: u8, op: &str, args: impl Display) -> Result<String> {
        if bits == 64 {
            self.wide(op, args)
        } else {
            self.word(op, args)
        }
    }

    fn int_input(&mut self, a: &Expr) -> Result<String> {
        match a.ty {
            Ty::I32 | Ty::F32 => self.expr(a)?.scalar(),
            Ty::I64 | Ty::F64 => self.pair_value(a),
            _ => Err("expected a signed word or float".into()),
        }
    }

    fn int_result(&mut self, bits: u8, x: String) -> Result<Value> {
        if bits == 64 {
            Ok(Value::Data(self.split_double(&x)?))
        } else {
            Ok(Value::Data(vec![x]))
        }
    }

    fn conditional_negate(&mut self, bits: u8, x: &str, neg: &str) -> Result<String> {
        let minus = self.int_op(bits, &format!("sub.u{bits}"), format_args!("0, {x}"))?;
        self.int_op(
            bits,
            &format!("selp.b{bits}"),
            format_args!("{minus}, {x}, {neg}"),
        )
    }

    // Both widths reach this point only after the zero-divisor branch.
    pub(super) fn signed_div(&mut self, bits: u8, op: &str, x: &str, y: &str) -> Result<Value> {
        let cmp = format!("lt.s{bits}");
        let nx = self.pred(&cmp, format_args!("{x}, 0"))?;
        let ny = self.pred(&cmp, format_args!("{y}, 0"))?;
        let a = self.conditional_negate(bits, x, &nx)?;
        let b = self.conditional_negate(bits, y, &ny)?;
        let (instr, sign) = if op == "/" {
            let sign = self.registers.pred();
            self.line(format_args!("xor.pred {sign}, {nx}, {ny};"))?;
            ("div", sign)
        } else {
            ("rem", nx)
        };
        let r = self.int_op(bits, &format!("{instr}.u{bits}"), format_args!("{a}, {b}"))?;
        let signed = self.conditional_negate(bits, &r, &sign)?;
        self.int_result(bits, signed)
    }

    fn float_to_signed(&mut self, a: &Expr, bits: u8) -> Result<Value> {
        // Neither endpoint test depends on a rounded signed maximum.
        let (fp, low, high) = match (&a.ty, bits) {
            (Ty::F32, 32) => ("f32", "0fcf000000", "0f4f000000"),
            (Ty::F32, 64) => ("f32", "0fdf000000", "0f5f000000"),
            (Ty::F64, 32) => ("f64", "0dc1e0000000000000", "0d41e0000000000000"),
            (Ty::F64, 64) => ("f64", "0dc3e0000000000000", "0d43e0000000000000"),
            _ => return Err("invalid GPU signed conversion".into()),
        };
        let x = self.int_input(a)?;
        let nan = self.pred(&format!("nan.{fp}"), format_args!("{x}, {x}"))?;
        let lo = self.pred(&format!("le.{fp}"), format_args!("{x}, {low}"))?;
        let hi = self.pred(&format!("ge.{fp}"), format_args!("{x}, {high}"))?;
        let bound = 1u64 << (bits - 1);
        let sel = format!("selp.b{bits}");
        let r = self.int_op(bits, &format!("cvt.rzi.s{bits}.{fp}"), &x)?;
        let r = self.int_op(bits, &sel, format_args!("{bound}, {r}, {lo}"))?;
        let r = self.int_op(bits, &sel, format_args!("{}, {r}, {hi}", bound - 1))?;
        let r = self.int_op(bits, &sel, format_args!("0, {r}, {nan}"))?;
        self.int_result(bits, r)
    }

    pub(super) fn signed_builtin(&mut self, name: &str, args: &[Expr], ty: &Ty) -> Result<Value> {
        let a = &args[0];
        let bits = if matches!(ty, Ty::I64 | Ty::U64 | Ty::F64) {
            64
        } else {
            32
        };
        let result = match name {
            "I32" | "I64" if matches!(a.ty, Ty::F32 | Ty::F64) => {
                return self.float_to_signed(a, bits);
            }
            "I32" | "I64" | "U32" | "U64" => {
                let words = self.expr(a)?.data()?;
                return match (words.as_slice(), bits) {
                    ([lo, _], 32) => Ok(Value::Data(vec![lo.clone()])),
                    ([lo], 64) => {
                        let high = if a.ty.signed() {
                            self.word("shr.s32", format_args!("{lo}, 31"))?
                        } else {
                            self.word("mov.b32", 0)?
                        };
                        Ok(Value::Data(vec![lo.clone(), high]))
                    }
                    ([_], 32) | ([_, _], 64) => Ok(Value::Data(words)),
                    _ => Err("invalid signed word width".into()),
                };
            }
            "F32" | "F64" => {
                let x = self.int_input(a)?;
                let source = if a.ty == Ty::I32 { "s32" } else { "s64" };
                self.int_op(bits, &format!("cvt.rn.f{bits}.{source}"), x)?
            }
            "abs" => {
                let x = self.int_input(a)?;
                let neg = self.pred(&format!("lt.s{bits}"), format_args!("{x}, 0"))?;
                self.conditional_negate(bits, &x, &neg)?
            }
            "min" | "max" => {
                let x = self.int_input(a)?;
                let y = self.int_input(&args[1])?;
                let less = self.pred(&format!("lt.s{bits}"), format_args!("{x}, {y}"))?;
                let (yes, no) = if name == "min" { (x, y) } else { (y, x) };
                self.int_op(
                    bits,
                    &format!("selp.b{bits}"),
                    format_args!("{yes}, {no}, {less}"),
                )?
            }
            _ => return Err("unsupported signed GPU intrinsic".into()),
        };
        self.int_result(bits, result)
    }
}
