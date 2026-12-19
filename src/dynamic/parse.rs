//! Collect signatures first. Each body is then checked under a linear
//! context of fresh output names. Forward references never need patching.

use super::{
    Action, Definition, Input, Module, PortKind as Kind, Result, Rule, Ty, BIT, MAX_ARITY,
    MAX_CAPTURES, WORD,
};
use crate::assembly::{
    charge,
    parse::{Reader, Row},
    MAX_BYTES, MAX_ITEMS, OPCODES,
};
use std::collections::HashSet;

fn kind(row: &mut Row<'_>) -> Result<Kind> {
    match row.name()? {
        "U32" => Ok(WORD),
        "Bool" => Ok(BIT),
        "Fn" => Ok(Kind::Fn),
        _ => Err(row.error("expected U32, Bool or Fn")),
    }
}

fn signature(row: &mut Row<'_>, budget: &mut usize, module: &mut Module) -> Result<()> {
    charge(budget, 1)?;
    if row.name()? != "net" {
        return Err(row.error("expected net declaration"));
    }
    let name = row.name()?;
    if module.names.insert(name.to_owned(), module.len()).is_some() {
        return Err(row.error(format_args!("duplicate net {name}")));
    }
    let mut names = HashSet::new();
    let params = row.list(budget, |row| {
        if names.len() >= MAX_ARITY {
            return Err(row.error("net takes at most 16 arguments"));
        }
        if !names.insert(row.name()?) {
            return Err(row.error("duplicate parameter"));
        }
        row.require(":")?;
        kind(row)
    })?;
    row.require("->")?;
    let ret = kind(row)?;
    row.done()?;
    module.definitions.push(Definition {
        nodes: params.len(),
        params,
        ret,
        body: Vec::new(),
        result: 0,
    });
    Ok(())
}

fn consume(row: &mut Row<'_>, wires: &mut [Option<Kind>]) -> Result<Input> {
    let wire = row.value()?;
    let kind = wires
        .get_mut(wire)
        .ok_or_else(|| row.error(format_args!("unknown wire %{wire}")))?
        .take()
        .ok_or_else(|| row.error(format_args!("wire %{wire} was already consumed")))?;
    Ok(Input { wire, kind })
}

fn invoke(
    row: &mut Row<'_>,
    module: &Module,
    wires: &mut [Option<Kind>],
    budget: &mut usize,
    bind: bool,
) -> Result<Action> {
    let name = row.name()?;
    let &id = module
        .names
        .get(name)
        .ok_or_else(|| row.error(format_args!("unknown net {name}")))?;
    let target = &module.definitions[id];
    let mut count = 0;
    let inputs = row.list(budget, |row| {
        count += 1;
        if count > MAX_ARITY {
            return Err(row.error("net takes at most 16 arguments"));
        }
        consume(row, wires)
    })?;
    let kinds = inputs.iter().map(|v| v.kind);
    let (rule, output) = if bind {
        if count > MAX_CAPTURES || inputs.iter().any(|v| !matches!(v.kind, Kind::Scalar(_))) {
            return Err(row.error("bind captures at most 8 scalars"));
        }
        if target.ret != WORD || !kinds.chain([WORD]).eq(target.params.iter().copied()) {
            return Err(
                row.error("bind requires matching captures followed by U32 and a U32 result")
            );
        }
        (Rule::Bind(id), Kind::Fn)
    } else {
        if !kinds.eq(target.params.iter().copied()) {
            return Err(row.error(format_args!("wrong signature for call to {name}")));
        }
        (Rule::Call(id), target.ret)
    };
    Ok(Action {
        rule,
        inputs,
        output: Some(output),
    })
}

fn action(
    row: &mut Row<'_>,
    module: &Module,
    wires: &mut [Option<Kind>],
    budget: &mut usize,
) -> Result<Action> {
    let assignment = |row: &mut Row<'_>, expected| -> Result<()> {
        if row.value()? != expected {
            return Err(row.error(format_args!("expected assignment to %{expected}")));
        }
        Ok(())
    };
    assignment(row, wires.len())?;
    let pair = row.eat(",");
    if pair {
        assignment(row, wires.len() + 1)?;
    }
    row.require("=")?;
    let name = row.name()?;
    if pair != (name == "copy") {
        return Err(row.error("copy requires two output wires and only copy has two outputs"));
    }
    let (rule, inputs, output) = match name {
        "word" => (Rule::Literal(Ty::U32, row.decimal()?), vec![], WORD),
        "bit" => {
            let v = match row.name()? {
                "true" => 1,
                "false" => 0,
                _ => return Err(row.error("expected true or false")),
            };
            (Rule::Literal(Ty::Bool, v), vec![], BIT)
        }
        "copy" => {
            let v = consume(row, wires)?;
            (Rule::Copy, vec![v], v.kind)
        }
        "call" | "bind" => return invoke(row, module, wires, budget, name == "bind"),
        "branch" => {
            let guard = consume(row, wires)?;
            if guard.kind != BIT {
                return Err(row.error("branch requires a Bool guard"));
            }
            let accepted = |row: &mut Row<'_>| -> Result<usize> {
                let name = row.name()?;
                module
                    .names
                    .get(name)
                    .copied()
                    .ok_or_else(|| row.error(format_args!("unknown branch target {name}")))
            };
            let yes = accepted(row)?;
            let no = accepted(row)?;
            let left = &module.definitions[yes];
            let right = &module.definitions[no];
            if left.ret != right.ret || left.params != right.params {
                return Err(row.error("branch targets must have identical signatures"));
            }
            let mut count = 0;
            let mut inputs = row.list(budget, |row| {
                count += 1;
                if count >= MAX_ARITY {
                    return Err(row.error("branch takes at most 15 arguments after its guard"));
                }
                consume(row, wires)
            })?;
            if !inputs
                .iter()
                .map(|v| v.kind)
                .eq(left.params.iter().copied())
            {
                return Err(row.error("invalid branch arguments"));
            }
            inputs.insert(0, guard);
            (Rule::Branch(yes, no), inputs, left.ret)
        }
        "apply" => {
            let f = consume(row, wires)?;
            let x = consume(row, wires)?;
            if f.kind != Kind::Fn || x.kind != WORD {
                return Err(row.error("apply requires a function and a U32"));
            }
            (Rule::Apply, vec![f, x], WORD)
        }
        "select" => {
            let g = consume(row, wires)?;
            let a = consume(row, wires)?;
            let b = consume(row, wires)?;
            if g.kind != BIT || a.kind != b.kind {
                return Err(row.error("select requires a Bool guard and equal arm types"));
            }
            (Rule::Select, vec![g, a, b], a.kind)
        }
        name => {
            let &(op, _) = OPCODES
                .iter()
                .find(|(_, s)| *s == name)
                .ok_or_else(|| row.error("unknown net instruction"))?;
            let a = consume(row, wires)?;
            let b = consume(row, wires)?;
            let (Kind::Scalar(left), Kind::Scalar(right)) = (a.kind, b.kind) else {
                return Err(row.error("binary instruction requires scalars"));
            };
            let out = op.result(left, right).map_err(|err| row.error(err))?;
            (Rule::Binary(op), vec![a, b], Kind::Scalar(out))
        }
    };
    Ok(Action {
        rule,
        inputs,
        output: Some(output),
    })
}

fn body(
    input: &mut Reader<'_>,
    module: &Module,
    def: &Definition,
    budget: &mut usize,
) -> Result<Definition> {
    let mut nodes = def.params.len();
    let mut wires = def.params.iter().copied().map(Some).collect::<Vec<_>>();
    let mut body = Vec::new();
    loop {
        let mut row = input.require()?;
        let item = if row.rest.starts_with('%') {
            action(&mut row, module, &mut wires, budget)?
        } else {
            match row.name()? {
                "erase" => Action {
                    rule: Rule::Erase,
                    inputs: vec![consume(&mut row, &mut wires)?],
                    output: None,
                },
                "return" => {
                    let result = consume(&mut row, &mut wires)?;
                    row.done()?;
                    if result.kind != def.ret {
                        return Err(row.error("wrong net result type"));
                    }
                    if let Some(id) = wires.iter().position(Option::is_some) {
                        return Err(row.error(format_args!("wire %{id} was never consumed")));
                    }
                    let mut end = input.require()?;
                    end.require("end")?;
                    end.done()?;
                    return Ok(Definition {
                        params: def.params.clone(),
                        ret: def.ret,
                        body,
                        result: result.wire,
                        nodes,
                    });
                }
                _ => return Err(row.error("expected assignment, erase or return")),
            }
        };
        row.done()?;
        if item.output.is_some() {
            wires.push(item.output);
            if matches!(item.rule, Rule::Copy) {
                wires.push(item.output);
            }
        }
        nodes += 1 + usize::from(matches!(item.rule, Rule::Call(_)) && item.inputs.is_empty());
        body.push(item);
    }
}

/// Parse one or more files belonging to a closed recursive net group.
/// Input entries hold the path used in diagnostics and the source text.
pub fn parse(sources: &[(&str, &str)]) -> Result<Module> {
    let mut module = Module::default();
    let mut bodies = Vec::new();
    let mut bytes = MAX_BYTES;
    let mut budget = MAX_ITEMS;
    for &(file, text) in sources {
        charge(&mut budget, 1)?;
        bytes = bytes
            .checked_sub(text.len())
            .ok_or("assembly exceeds 16 MiB")?;
        let mut input = Reader {
            file,
            lines: text.lines().enumerate(),
        };
        let mut header = input.require()?;
        if header.name()? != "sator"
            || header.name()? != "net"
            || header.rest.trim_end_matches([' ', '\t']) != "1"
        {
            return Err(header.error("expected sator net 1 assembly header"));
        }
        while let Some(mut row) = input.next() {
            signature(&mut row, &mut budget, &mut module)?;
            bodies.push(input.clone());
            loop {
                let line = input.require()?;
                if line.rest.trim_end_matches([' ', '\t']) == "end" {
                    break;
                }
                charge(&mut budget, 1)?;
            }
        }
    }
    if module.is_empty() {
        return Err("expected at least one net".into());
    }
    for (i, mut input) in bodies.into_iter().enumerate() {
        module.definitions[i] = body(&mut input, &module, &module.definitions[i], &mut budget)?;
    }
    Ok(module)
}
