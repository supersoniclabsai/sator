//! Bounded source and inferred kernel types.

use super::super::dependent::Size;
use super::{Cursor, Result, Token, Ty};

pub(super) const MAX_FIELDS: usize = 12;
const MAX_TYPE_DEPTH: usize = 8;
const MAX_TYPE_SIZE: usize = 128;

pub(super) fn builtin(s: &str) -> bool {
    matches!(
        s,
        "U32"
            | "U64"
            | "I32"
            | "I64"
            | "Nat"
            | "F32"
            | "F64"
            | "bits64"
            | "buffer"
            | "len"
            | "pack"
            | "float"
            | "double"
            | "bits_lo"
            | "bits_hi"
            | "as_double"
            | "word"
            | "bits"
            | "as_float"
            | "abs"
            | "sqrt"
            | "min"
            | "max"
            | "select"
            | "par_map"
            | "par_sum"
            | "swap"
    )
}

pub(super) fn name<'a>(input: &mut Cursor<'a>) -> Result<Token<'a>> {
    let text = input.peek().text;
    if builtin(text)
        || matches!(
            text,
            "Unit"
                | "Tuple"
                | "Array"
                | "Mut"
                | "kernel"
                | "for"
                | "in"
                | "while"
                | "return"
                | "continue"
                | "break"
        )
    {
        return input.fail("reserved kernel identifier");
    }
    if text.len() > 128 {
        return input.fail("kernel identifier exceeds 128 bytes");
    }
    input.name()
}

pub(super) fn numeric(t: &Ty) -> bool {
    matches!(
        t,
        Ty::U32 | Ty::U64 | Ty::I32 | Ty::I64 | Ty::Nat | Ty::F32 | Ty::F64
    )
}

// Copyable in the source language. The emitter clones owned Nat values.
pub(super) fn copyable(t: &Ty) -> bool {
    matches!(
        t,
        Ty::U32
            | Ty::U64
            | Ty::I32
            | Ty::I64
            | Ty::Nat
            | Ty::F32
            | Ty::F64
            | Ty::Bool
            | Ty::Tuple(_)
    )
}

pub(super) fn array(t: &Ty) -> Option<&Ty> {
    match t {
        Ty::Mut(element) | Ty::Array(element) => Some(element),
        _ => None,
    }
}

pub(super) fn uses_u64(t: &Ty) -> bool {
    match t {
        Ty::U64 | Ty::I64 => true,
        Ty::Tuple(ts) => ts.iter().any(uses_u64),
        Ty::Mut(t) | Ty::Array(t) => uses_u64(t),
        _ => false,
    }
}

pub(super) fn weight(ty: &Ty) -> Result<usize> {
    fn walk(t: &Ty, depth: usize, left: &mut usize) -> Result<()> {
        if depth > MAX_TYPE_DEPTH || *left == 0 {
            return Err("kernel type size or depth limit exceeded".into());
        }
        *left -= 1;
        match t {
            Ty::Tuple(fields) => {
                for part in fields {
                    walk(part, depth + 1, left)?;
                }
            }
            Ty::Array(element) | Ty::Mut(element) => walk(element, depth + 1, left)?,
            _ => {}
        }
        Ok(())
    }
    let mut left = MAX_TYPE_SIZE;
    walk(ty, 1, &mut left)?;
    Ok(MAX_TYPE_SIZE - left)
}

fn read(input: &mut Cursor<'_>, depth: usize) -> Result<Ty> {
    if depth >= MAX_TYPE_DEPTH {
        return input.fail("kernel type nesting limit exceeded");
    }
    let token = input.next();
    match token.text {
        "U32" => Ok(Ty::U32),
        "U64" => Ok(Ty::U64),
        "I32" => Ok(Ty::I32),
        "I64" => Ok(Ty::I64),
        "Nat" => Ok(Ty::Nat),
        "F32" => Ok(Ty::F32),
        "F64" => Ok(Ty::F64),
        "Bool" => Ok(Ty::Bool),
        "Unit" if depth == 0 => Ok(Ty::Unit),
        "Tuple" => {
            input.require("(")?;
            let mut fields = Vec::new();
            loop {
                if fields.len() >= MAX_FIELDS {
                    return input.fail("tuple exceeds 12 fields");
                }
                let field = read(input, depth + 1)?;
                if !copyable(&field) {
                    return input.fail("tuple elements must be copyable");
                }
                fields.push(field);
                if input.take(")") {
                    break;
                }
                input.require(",")?;
            }
            if fields.len() < 2 {
                return input.fail("tuple requires at least two fields");
            }
            Ok(Ty::Tuple(fields))
        }
        "Array" | "Mut" => {
            if token.text == "Mut" && depth != 0 {
                return Err(input
                    .source
                    .error(token.pos, "Mut is only valid as a parameter"));
            }
            input.require("(")?;
            let element = Box::new(read(input, depth + 1)?);
            input.require(")")?;
            Ok(if token.text == "Mut" {
                Ty::Mut(element)
            } else {
                Ty::Array(element)
            })
        }
        _ => Err(input.source.error(token.pos, "expected a kernel type")),
    }
}

pub(super) fn annotation(input: &mut Cursor<'_>, result: bool) -> Result<(Ty, Option<Size>)> {
    input.require(":")?;
    let pos = input.peek().pos;
    let constructor = input.peek().text;
    let (ty, bound) = if matches!(constructor, "Fin" | "Vec" | "MutVec") {
        input.next();
        input.require("(")?;
        let ty = if constructor == "Fin" {
            Ty::U32
        } else {
            let item = read(input, 1)?;
            if !copyable(&item) {
                return input.fail("vector elements must be copyable");
            }
            input.require(",")?;
            if constructor == "Vec" {
                Ty::Array(Box::new(item))
            } else {
                Ty::Mut(Box::new(item))
            }
        };
        let bound = if let Ok(n) = input.peek().text.parse::<u32>() {
            input.next();
            Size::Literal(n)
        } else {
            Size::Parameter(name(input)?.text.into())
        };
        input.require(")")?;
        (ty, Some(bound))
    } else {
        (read(input, 0)?, None)
    };
    if result && matches!(ty, Ty::Mut(_)) {
        return Err(input.source.error(pos, "cannot return a mutable slice"));
    }
    if !result && ty == Ty::Unit {
        return Err(input.source.error(pos, "Unit is only a result type"));
    }
    weight(&ty).map_err(|e| input.source.error(pos, e))?;
    Ok((ty, bound))
}

pub(super) fn precedence(op: &str, ordinary: bool) -> Option<u8> {
    // Preserve the binding powers of ordinary scalar definitions, translated
    // above the two additional logical operators. Explicit kernels have an
    // independent grammar used by binary64 replay.
    if ordinary {
        match op {
            "==" | "!=" | "<" | ">" | "<=" | ">=" => return Some(3),
            "|" => return Some(4),
            "^" => return Some(5),
            "&" => return Some(6),
            _ => {}
        }
    }
    Some(match op {
        "||" => 1,
        "&&" => 2,
        "|" => 3,
        "^" => 4,
        "&" => 5,
        "==" | "!=" => 6,
        "<" | ">" | "<=" | ">=" => 7,
        "<<" | ">>" => 8,
        "+" | "-" => 9,
        "*" | "/" | "%" => 10,
        _ => return None,
    })
}

pub(super) fn binary(op: &str, l: &Ty, r: &Ty) -> Option<Ty> {
    if matches!(op, "<<" | ">>") && (l.signed() || *l == Ty::U64) && matches!(r, Ty::U32 | Ty::U64)
    {
        return Some(l.clone());
    }
    if l != r {
        return None;
    }
    match op {
        "||" | "&&" if *l == Ty::Bool => Some(Ty::Bool),
        "|" | "^" | "&" if matches!(l, Ty::Bool | Ty::U32 | Ty::U64 | Ty::I32 | Ty::I64) => {
            Some(l.clone())
        }
        "==" | "!=" if numeric(l) || *l == Ty::Bool => Some(Ty::Bool),
        "<" | ">" | "<=" | ">=" if numeric(l) => Some(Ty::Bool),
        "<<" | ">>" if *l == Ty::U32 => Some(Ty::U32),
        "+" | "-" | "*" | "/" | "%" if numeric(l) => Some(l.clone()),
        _ => None,
    }
}
