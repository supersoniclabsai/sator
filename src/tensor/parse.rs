//! Static tensor entry points share the source lexer and line diagnostics.
use super::{Binary, Element, Function, Id, Module, Op, Result, Shape};
use crate::hir::lex::{lex, Cursor, Source};
use std::collections::{HashMap, HashSet};

/// Parse named .sator sources containing rank-two tensor methods.
pub fn parse(sources: &[(&str, &str)]) -> Result<Module> {
    let mut functions = Vec::new();
    let mut names = HashSet::new();
    let mut bytes = 16 * 1024 * 1024usize;
    let mut tokens = 1_000_000;
    for &(file, text) in sources {
        bytes = bytes
            .checked_sub(text.len())
            .ok_or("tensor input exceeds 16 MiB")?;
        let source = Source { file, text };
        let stream = lex(source, &mut tokens)?;
        let mut input = Cursor {
            source,
            tokens: &stream,
        };
        input.skip_lines();
        while !input.tokens.is_empty() {
            input.require("def")?;
            let name = input.name()?;
            if !names.insert(name.text.to_owned()) {
                return Err(source.error(name.pos, "duplicate tensor method"));
            }
            functions.push(Body::default().method(&mut input, name.text)?);
            input.skip_lines();
        }
    }
    if functions.is_empty() {
        return Err("expected a tensor method".into());
    }
    Ok(Module { functions })
}

fn shape(input: &mut Cursor<'_>) -> Result<Shape> {
    let start = input.peek().pos;
    input.require("Tensor")?;
    input.require("(")?;
    let element = if input.take("F32") {
        Element::F32
    } else if input.take("F64") {
        Element::F64
    } else {
        return input.fail("expected F32 or F64 tensor elements");
    };
    let mut dimension = || {
        input.require(",")?;
        let tok = input.next();
        tok.text.parse::<usize>().map_err(|_| {
            input
                .source
                .error(tok.pos, "expected a static tensor dimension")
        })
    };
    let rows = dimension()?;
    let cols = dimension()?;
    input.require(")")?;
    Shape::typed(element, rows, cols).map_err(|e| input.source.error(start, e))
}

#[derive(Default)]
struct Body<'a> {
    bindings: HashMap<&'a str, Id>,
    shapes: Vec<Shape>,
    nodes: Vec<Op>,
}

impl<'a> Body<'a> {
    fn method(mut self, input: &mut Cursor<'a>, name: &str) -> Result<Function> {
        input.require("(")?;
        let mut inputs = Vec::new();
        loop {
            let param = input.name()?;
            if self.bindings.insert(param.text, inputs.len()).is_some() {
                return Err(input.source.error(param.pos, "duplicate tensor input"));
            }
            input.require(":")?;
            let s = shape(input)?;
            inputs.push((param.text.to_string(), s));
            self.shapes.push(s);
            if input.take(")") {
                break;
            }
            input.require(",")?;
        }
        input.require(":")?;
        let declared = shape(input)?;
        if self.shapes.iter().any(|s| s.element != declared.element) {
            return input.fail("all tensors in a method must have the same element type");
        }
        input.newline()?;
        while input.tokens.get(1).is_some_and(|t| t.text == "=") {
            let var = input.name()?;
            input.require("=")?;
            let value = self.expr(input, 0)?;
            if self.bindings.insert(var.text, value).is_some() {
                return Err(input.source.error(var.pos, "duplicate tensor binding"));
            }
            input.newline()?;
        }
        let pos = input.peek().pos;
        let result = self.expr(input, 0)?;
        if declared != self.shapes[result] {
            return Err(input.source.error(
                pos,
                format_args!("declared {declared}, found {}", self.shapes[result]),
            ));
        }
        input.newline()?;
        input.require("end")?;
        if !input.tokens.is_empty() {
            input.newline()?;
        }
        Function::plan(name.to_owned(), inputs, self.shapes, self.nodes, result)
            .map_err(|e| input.source.error(pos, e))
    }

    fn expr(&mut self, input: &mut Cursor<'a>, depth: usize) -> Result<Id> {
        if depth >= 64 {
            return input.fail("tensor expression nesting limit exceeded");
        }
        let head = input.name()?;
        if !input.take("(") {
            return self
                .bindings
                .get(head.text)
                .copied()
                .ok_or_else(|| input.source.error(head.pos, "unknown tensor binding"));
        }
        let x = self.expr(input, depth + 1)?;
        let op = match head.text {
            "relu" => Op::Relu(x),
            "transpose" => Op::Transpose(x),
            "sum_rows" => Op::SumRows(x),
            "sum_cols" => Op::SumCols(x),
            "matmul" | "add" | "sub" | "mul" => {
                input.require(",")?;
                let y = self.expr(input, depth + 1)?;
                match head.text {
                    "matmul" => Op::Matmul(x, y),
                    "add" => Op::Binary(Binary::Add, x, y),
                    "sub" => Op::Binary(Binary::Sub, x, y),
                    _ => Op::Binary(Binary::Mul, x, y),
                }
            }
            _ => return Err(input.source.error(head.pos, "unknown tensor operation")),
        };
        input.require(")")?;
        let out = op
            .shape(&self.shapes)
            .map_err(|e| input.source.error(head.pos, e))?;
        let id = self.shapes.len();
        self.nodes.push(op);
        self.shapes.push(out);
        Ok(id)
    }
}
