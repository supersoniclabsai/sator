//! Source widths disappear after elaboration. A narrow word is always
//! zero-extended in a scalar slot. See proof/Widths.lean.

use super::{binary, Body, Cursor, Id, Inst, Op, Result, Token, Ty, SHIFT_PRECEDENCE};
use std::fmt;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Scalar {
    Bool,
    Word(u8),
}

impl fmt::Display for Scalar {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bool => f.write_str("Bool"),
            Self::Word(n) => write!(f, "U{n}"),
        }
    }
}

pub(super) fn reserved(text: &str) -> bool {
    text.strip_prefix('U')
        .is_some_and(|tail| !tail.is_empty() && tail.bytes().all(|c| c.is_ascii_digit()))
}

pub(super) fn identifier<'a>(input: &mut Cursor<'a>) -> Result<Token<'a>> {
    if reserved(input.peek().text) {
        return input.fail("word types are reserved identifiers");
    }
    input.name()
}

impl Scalar {
    pub(super) fn storage(self) -> Ty {
        match self {
            Self::Bool => Ty::Bool,
            Self::Word(_) => Ty::U32,
        }
    }

    fn parse(token: Token<'_>, library: bool) -> Result<Self> {
        if token.text == "Bool" {
            return Ok(Self::Bool);
        }
        let bits = token
            .text
            .strip_prefix('U')
            .filter(|s| !s.starts_with('0'))
            .and_then(|s| s.parse::<u8>().ok())
            .filter(|n| (1..=32).contains(n))
            .ok_or("expected type U1 through U32 or Bool")?;
        if library && bits != 32 {
            return Err("library builds support only U32 and Bool".into());
        }
        Ok(Self::Word(bits))
    }
}

pub(super) fn annotation(input: &mut Cursor<'_>, library: bool) -> Result<Scalar> {
    input.require(":")?;
    let token = input.next();
    Scalar::parse(token, library).map_err(|e| input.source.error(token.pos, e))
}

#[derive(Clone, Copy)]
pub(super) struct Value {
    pub id: Id,
    pub ty: Scalar,
    // Bare literals, including choices between fitting literals, may adopt
    // a contextual width. A bound is never a substitute for the runtime ID.
    pub literal_bound: Option<u32>,
}

fn low_bits(bits: u8) -> u32 {
    u32::MAX >> (32 - bits)
}

impl Value {
    pub(super) fn new(id: Id, ty: Scalar) -> Self {
        Self {
            id,
            ty,
            literal_bound: None,
        }
    }

    pub(super) fn permits(self, ty: Scalar) -> bool {
        self.ty == ty
            || matches!((self.literal_bound, ty),
            (Some(max), Scalar::Word(n)) if max <= low_bits(n))
    }

    pub(super) fn common(self, other: Self) -> Option<Scalar> {
        if self.permits(other.ty) {
            Some(other.ty)
        } else if other.permits(self.ty) {
            Some(self.ty)
        } else {
            None
        }
    }
}

impl Body<'_, '_> {
    pub(super) fn mask(&mut self, value: Value) -> Result<Value> {
        match value.ty {
            Scalar::Bool | Scalar::Word(32) => Ok(value),
            Scalar::Word(n) => {
                let mask = self.emit(Inst::Word(low_bits(n)), value.ty)?;
                self.emit(Inst::Binary(Op::And, value.id, mask.id), value.ty)
            }
        }
    }

    pub(super) fn cast(&mut self, token: Token<'_>, depth: usize) -> Result<Value> {
        let source = self.input.source;
        let dest = Scalar::parse(token, self.declarations.library)
            .map_err(|e| source.error(token.pos, e))?;
        self.input.require("(")?;
        let value = self.expr(1, depth)?;
        self.input.require(")")?;
        let (Scalar::Word(from), Scalar::Word(to)) = (value.ty, dest) else {
            return Err(source.error(token.pos, "word conversion requires an unsigned integer"));
        };
        let changed = Value::new(value.id, dest);
        if to < from {
            self.mask(changed)
        } else {
            Ok(changed)
        }
    }

    pub(super) fn operation(
        &mut self,
        left: Value,
        op: Op,
        right: Value,
        token: Token<'_>,
    ) -> Result<Value> {
        let Some(common) = left.common(right) else {
            return Err(self.input.source.error(
                token.pos,
                format_args!(
                    "'{}' does not accept {} and {}",
                    token.text, left.ty, right.ty
                ),
            ));
        };
        let result = op
            .result(common.storage(), common.storage())
            .map_err(|e| self.input.source.error(token.pos, e))?;
        let ty = match result {
            Ty::U32 => common,
            Ty::Bool => Scalar::Bool,
        };
        let value = self.emit(Inst::Binary(op, left.id, right.id), ty)?;
        if matches!(op, Op::Add | Op::Sub | Op::Mul) {
            self.mask(value)
        } else {
            Ok(value)
        }
    }

    pub(super) fn shift(&mut self, value: Value) -> Result<Value> {
        let token = self.input.next();
        let source = self.input.source;
        if self.declarations.library {
            return Err(source.error(token.pos, "shifts require a pure compilation unit"));
        }
        let Scalar::Word(n) = value.ty else {
            return Err(source.error(token.pos, "shift requires an unsigned integer"));
        };
        let count = self.input.next();
        let k = count
            .text
            .parse::<u32>()
            .map_err(|_| source.error(count.pos, "shift amount must be a decimal literal"))?;
        if k >= u32::from(n) {
            return Err(source.error(count.pos, format_args!("shift amount must be below {n}")));
        }
        if binary(self.input.peek().text).is_some_and(|(_, prec)| prec > SHIFT_PRECEDENCE) {
            return self.input.fail("shift amount must be a single literal");
        }
        if k == 0 {
            return Ok(Value::new(value.id, value.ty));
        }
        if token.text == "<<" {
            let factor = self.emit(Inst::Word(1 << k), value.ty)?;
            let result = self.emit(Inst::Binary(Op::Mul, value.id, factor.id), value.ty)?;
            return self.mask(result);
        }

        // Portable wiring of a logical right shift. Source and destination
        // indices are both strictly below 32. The operand is evaluated once.
        let zero = self.emit(Inst::Word(0), value.ty)?;
        let mut acc = zero;
        for i in 0..u32::from(n) - k {
            let src = self.emit(Inst::Word(1 << (i + k)), value.ty)?;
            let dst = self.emit(Inst::Word(1 << i), value.ty)?;
            let part = self.emit(Inst::Binary(Op::And, value.id, src.id), value.ty)?;
            let absent = self.emit(Inst::Binary(Op::Eq, part.id, zero.id), Scalar::Bool)?;
            let bit = self.emit(Inst::Select(absent.id, zero.id, dst.id), value.ty)?;
            acc = self.emit(Inst::Binary(Op::Or, acc.id, bit.id), value.ty)?;
        }
        Ok(acc)
    }
}
