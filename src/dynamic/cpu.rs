//! CPU implementations of a verified scalar fork plan.
use super::{
    fork::{self, Plan, Step},
    parallel::{Code, Query, Shape},
    Id, Module, Rule, BIT,
};

#[cfg(test)]
mod tests;

pub(super) fn candidate(module: &Module, entry: Id) -> Option<Plan> {
    let plan = fork::plan(module, entry).ok()?;
    if plan.defs.iter().any(|f| f.calls.len() > 1) {
        Some(plan)
    } else {
        None
    }
}

fn apply(steps: &[Step], words: &mut [u32]) {
    for step in steps {
        let dst = step.out;
        let input = &step.inputs;
        words[dst] = match step.rule {
            Rule::Literal(_, n) => n,
            Rule::Copy => {
                let v = words[input[0]];
                words[dst + 1] = v;
                v
            }
            Rule::Binary(op) => op.eval(words[input[0]], words[input[1]]),
            Rule::Select => words[input[if words[input[0]] == 1 { 1 } else { 2 }]],
            Rule::Erase => continue,
            _ => unreachable!("checked scalar step"),
        }
    }
}

impl Code for Plan {
    fn max_nodes(&self) -> usize {
        self.defs.iter().map(|f| f.nodes).max().unwrap_or(0)
    }

    fn bool_mask(&self) -> usize {
        self.defs[self.entry]
            .params
            .iter()
            .enumerate()
            .fold(0, |mask, (i, &kind)| mask | (usize::from(kind == BIT) << i))
    }

    fn shape(&self, id: Id) -> Shape {
        let frame = &self.defs[id];
        Shape {
            inputs: frame.params.len(),
            calls: frame.calls.len(),
            tail: matches!(frame.calls.as_slice(), [only]
                if frame.finish.is_empty() && frame.result == only.out),
            nodes: frame.nodes,
            wires: frame.wires,
            cost: frame.cost.interactions,
        }
    }

    fn init(&self, id: Id, words: &mut [u32]) {
        apply(&self.defs[id].init, words);
    }

    fn child(&self, id: Id, site: usize, words: &[u32]) -> Query {
        let call = &self.defs[id].calls[site];
        let id = match call.branch {
            Some((guard, other)) if words[guard] == 0 => other,
            _ => call.target,
        };
        let mut q = Query {
            id,
            out: call.out,
            ..Query::default()
        };
        for (slot, &wire) in q.args.iter_mut().zip(&call.args) {
            *slot = words[wire];
        }
        q
    }

    fn finish(&self, id: Id, words: &mut [u32]) -> u32 {
        let frame = &self.defs[id];
        apply(&frame.finish, words);
        words[frame.result]
    }
}
