//! Modular word arithmetic. U64, I64 and F64 share the low-first ABI.
use super::{Emitter, Expr, Result, Ty, Value};

impl Emitter<'_> {
    pub(super) fn binary_u64(&mut self, op: &str, a: &Expr, b: &Expr) -> Result<Value> {
        let x = self.pair_value(a)?;
        let y = if matches!(op, "<<" | ">>") {
            // U32 and U64 shifts both consume just six low bits.
            let bits = self.expr(b)?.data()?;
            let lo = bits.first().ok_or("empty GPU shift count")?;
            self.word("and.b32", format_args!("{lo}, 63"))?
        } else {
            self.pair_value(b)?
        };
        let instruction = match op {
            "+" => "add.u64",
            "-" => "sub.u64",
            "*" => "mul.lo.u64",
            "<<" => "shl.b64",
            ">>" if a.ty.signed() => "shr.s64",
            ">>" => "shr.u64",
            "&" => "and.b64",
            "|" => "or.b64",
            "^" => "xor.b64",
            "/" | "%" => {
                let zero = self.pred("eq.u64", format_args!("{y}, 0"))?;
                self.line(format_args!("@{zero} bra ZERO_DIVISOR;"))?;
                if a.ty.signed() {
                    return self.signed_div(64, op, &x, &y);
                }
                if op == "/" {
                    "div.u64"
                } else {
                    "rem.u64"
                }
            }
            _ => {
                let cmp = match op {
                    "==" => "eq",
                    "!=" => "ne",
                    "<" => "lt",
                    "<=" => "le",
                    ">" => "gt",
                    ">=" => "ge",
                    _ => return Err("unknown 64-bit operation".into()),
                };
                let suffix = if a.ty.signed() { "s64" } else { "u64" };
                let test = self.pred(&format!("{cmp}.{suffix}"), format_args!("{x}, {y}"))?;
                let bit = self.word("selp.b32", format_args!("1, 0, {test}"))?;
                return Ok(Value::Data(vec![bit]));
            }
        };
        let d = self.wide(instruction, format_args!("{x}, {y}"))?;
        Ok(Value::Data(self.split_double(&d)?))
    }

    fn float_to_u64(&mut self, a: &Expr) -> Result<String> {
        // Avoid both the narrow conversion and target-dependent overflow
        // results by selecting at 2^64 and excluding unordered inputs.
        let (x, fp, zero, limit) = if a.ty == Ty::F64 {
            (
                self.pair_value(a)?,
                "f64",
                "0d0000000000000000",
                "0d43f0000000000000",
            )
        } else {
            (self.expr(a)?.scalar()?, "f32", "0f00000000", "0f5f800000")
        };
        let keep = self.pred(&format!("gt.{fp}"), format_args!("{x}, {zero}"))?;
        let high = self.pred(&format!("ge.{fp}"), format_args!("{x}, {limit}"))?;
        let raw = self.wide(&format!("cvt.rzi.u64.{fp}"), &x)?;
        let clipped = self.wide(
            "selp.b64",
            format_args!("0xffffffffffffffff, {raw}, {high}"),
        )?;
        self.wide("selp.b64", format_args!("{clipped}, 0, {keep}"))
    }

    pub(super) fn u64_builtin(&mut self, name: &str, args: &[Expr]) -> Result<Value> {
        let a = &args[0];
        let result = match name {
            "as_double" | "U64" if a.ty == Ty::U64 => return self.expr(a),
            "U64" if a.ty == Ty::U32 => {
                let low = self.expr(a)?.scalar()?;
                return Ok(Value::Data(vec![low, self.word("mov.b32", 0)?]));
            }
            "U64" => self.float_to_u64(a)?,
            "U32" => {
                let pair = self.expr(a)?.data()?;
                let lo = pair.first().ok_or("empty GPU conversion")?;
                return Ok(Value::Data(vec![lo.clone()]));
            }
            "bits64" => {
                let x = self.pair_value(a)?;
                self.canonical_double(&x)?
            }
            "F32" => {
                let x = self.pair_value(a)?;
                return Ok(Value::Data(vec![self.word("cvt.rn.f32.u64", x)?]));
            }
            "-" if a.ty.signed() => {
                let x = self.pair_value(a)?;
                self.wide("sub.u64", format_args!("0, {x}"))?
            }
            "F64" | "-" | "~" => {
                let x = self.pair_value(a)?;
                let op = match name {
                    "F64" => "cvt.rn.f64.u64",
                    "-" => "neg.s64",
                    _ => "not.b64",
                };
                self.wide(op, x)?
            }
            "min" | "max" => {
                let x = self.pair_value(a)?;
                let y = self.pair_value(&args[1])?;
                let cmp = if name == "min" { "le.u64" } else { "ge.u64" };
                let prefer = self.pred(cmp, format_args!("{x}, {y}"))?;
                self.wide("selp.b64", format_args!("{x}, {y}, {prefer}"))?
            }
            _ => return Err("unsupported U64 intrinsic".into()),
        };
        Ok(Value::Data(self.split_double(&result)?))
    }
}
