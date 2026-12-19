//! Iterative, capture-free instantiation. The map in each frame is indexed
//! by callee-local value ID and points at immutable global scalar values.
use super::{remap, Function, Id, Inst, Program};
use std::collections::HashMap;

type Invocation = (Id, Vec<Id>);

struct Frame<'a> {
    method: &'a Function,
    values: Vec<Id>,
    invocation: Option<Invocation>,
}

fn charge(left: &mut usize, amount: usize) -> Result<(), String> {
    *left = left
        .checked_sub(amount)
        .ok_or("scalar call expansion exceeded its work budget")?;
    Ok(())
}

pub(super) fn expand(p: &Program, f: &Function, mut left: usize) -> Result<Function, String> {
    charge(&mut left, f.params.len())?;
    charge(&mut left, f.body.len())?;
    let mut frames = vec![Frame {
        method: f,
        values: (0..f.params.len()).collect(),
        invocation: None,
    }];
    let mut memo = HashMap::new();
    let mut body = Vec::new();
    let result = loop {
        let frame = frames.last_mut().ok_or("missing link frame")?;
        let pc = frame.values.len() - frame.method.params.len();
        let Some(inst) = frame.method.body.get(pc) else {
            let value = frame.values[frame.method.result];
            if let Some(key) = frame.invocation.take() {
                memo.insert(key, value);
            }
            frames.pop();
            if let Some(caller) = frames.last_mut() {
                caller.values.push(value);
                continue;
            }
            break value;
        };

        // Program validation establishes every index, signature and acyclic
        // call. Charge even cache hits for reading their complete arguments.
        if let Inst::Call(id, args) = inst {
            charge(&mut left, args.len())?;
            let key = (
                *id,
                args.iter().map(|&i| frame.values[i]).collect::<Vec<_>>(),
            );
            if let Some(&value) = memo.get(&key) {
                frame.values.push(value);
            } else {
                let method = &p.functions[*id];
                charge(&mut left, method.body.len())?;
                frames.push(Frame {
                    method,
                    values: key.1.clone(),
                    invocation: Some(key),
                });
            }
        } else {
            let mapped = remap(inst, |i| Ok(frame.values[i]))?;
            frame.values.push(f.params.len() + body.len());
            body.push(mapped);
        }
    };
    Ok(Function {
        name: f.name.clone(),
        params: f.params.clone(),
        ret: f.ret,
        body,
        result,
    })
}
