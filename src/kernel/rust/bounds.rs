//! Guarded horizontal and vertical neighbors of a row-major grid.
//! Split only complete power-of-two rectangles with an exact guard on each
//! direction. All actual memory accesses retain Rust indexing checks.
use super::{Emitter, Expr, Node, Result, Stmt};
use std::fmt::Write;

struct Grid<'a> {
    width: u32,
    rows: u32,
    // Column, row, left, right, up, down. Every one is a fresh binding.
    locals: [&'a str; 6],
}

fn is_var(e: &Expr, name: &str) -> bool {
    matches!(&e.kind, Node::Var(v) if v == name)
}

fn literal(e: &Expr) -> Option<u32> {
    if let Node::Word(n) = e.kind {
        Some(n)
    } else {
        None
    }
}

fn coordinate(e: &Expr, index: &str, operation: &str) -> Option<u32> {
    let Node::Binary(op, arg, mask) = &e.kind else {
        return None;
    };
    if op == operation && is_var(arg, index) {
        literal(mask)
    } else {
        None
    }
}

fn step(e: &Expr, index: &str, op: &str, coord: &str, edge: u32, distance: u32) -> bool {
    let Node::Binary(actual, arg, choice) = &e.kind else {
        return false;
    };
    let Node::Builtin(name, args) = &choice.kind else {
        return false;
    };
    let [cond, same, delta] = &args[..] else {
        return false;
    };
    actual == op
        && is_var(arg, index)
        && name == "select"
        && coordinate(cond, coord, "==") == Some(edge)
        && literal(same) == Some(0)
        && literal(delta) == Some(distance)
}

fn grid<'a>(idx: &str, lo: &Expr, hi: &Expr, body: &'a [Stmt]) -> Option<Grid<'a>> {
    let area = literal(hi)?;
    if literal(lo)? != 0 || !area.is_power_of_two() {
        return None;
    }
    let [Stmt::Let(col, x), Stmt::Let(row, y), Stmt::Let(left, l), Stmt::Let(right, r), Stmt::Let(up, u), Stmt::Let(down, d), rest @ ..] =
        body
    else {
        return None;
    };
    let width = coordinate(x, idx, "&")?.checked_add(1)?;
    if !width.is_power_of_two()
        || width < 4
        || width >= area
        || coordinate(y, idx, ">>")? != width.trailing_zeros()
    {
        return None;
    }
    let rows = area / width;
    // A straight-line suffix cannot change the meaning of break/continue.
    // Limit duplication and leave nested loops on the ordinary path.
    if !step(l, idx, "-", col, 0, 1)
        || !step(r, idx, "+", col, width - 1, 1)
        || !step(u, idx, "-", row, 0, width)
        || !step(d, idx, "+", row, rows - 1, width)
        || rest.len() > 32
        || !rest
            .iter()
            .all(|s| matches!(s, Stmt::Assign(..) | Stmt::Let(..) | Stmt::Eval(_)))
    {
        return None;
    }
    Some(Grid {
        width,
        rows,
        locals: [col, row, left, right, up, down],
    })
}

impl Emitter<'_> {
    pub(super) fn row_sweep(
        &self,
        out: &mut String,
        index: &str,
        lo: &Expr,
        hi: &Expr,
        body: &[Stmt],
    ) -> Result<bool> {
        let Some(Grid {
            width,
            rows,
            locals,
        }) = grid(index, lo, hi, body)
        else {
            return Ok(false);
        };
        let mask = width * rows - 1;
        let [col, row, left, right, up, down] = locals;
        let last = width - 1;
        let _ = writeln!(out, "for st_row in 0..{rows}u32 {{");
        let _ = writeln!(out, "let st_base = st_row * {width}u32;");
        let _ = writeln!(
            out,
            "let st_up = if st_row == 0 {{ st_base }} else {{ st_base - {width}u32 }};"
        );
        let _ = writeln!(
            out,
            "let st_down = if st_row == {} {{ st_base }} else {{ st_base + {width}u32 }};",
            rows - 1
        );
        // Threading.row_order and aligned_vertical justify computing the
        // vertical row bases once without changing any in-place dependency.
        for part in 0..3 {
            match part {
                0 => out.push_str("{ let st_col = 0u32;\n"),
                1 => {
                    let _ = writeln!(out, "for st_col in 1..{last}u32 {{");
                }
                _ => {
                    let _ = writeln!(out, "{{ let st_col = {last}u32;");
                }
            }
            let _ = writeln!(out, "let v_{index} = st_base + st_col;");
            let _ = writeln!(out, "let mut v_{col} = st_col; let mut v_{row} = st_row;");
            let l = if part == 0 { "" } else { " - 1" };
            let r = if part == 2 { "" } else { " + 1" };
            let _ = writeln!(out, "let mut v_{left} = (v_{index}{l}) & {mask}u32;");
            let _ = writeln!(out, "let mut v_{right} = (v_{index}{r}) & {mask}u32;");
            let _ = writeln!(out, "let mut v_{up} = (st_up + st_col) & {mask}u32;");
            let _ = writeln!(out, "let mut v_{down} = (st_down + st_col) & {mask}u32;");
            self.block(out, &body[6..], None)?;
            out.push_str("}\n");
        }
        out.push_str("}\n");
        Ok(true)
    }
}
