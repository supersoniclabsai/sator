//! Scalar call sites shared by the CPU and GPU schedulers. See proof/Fork.lean.
//! Classify each original wire once, retaining its number across all phases.
use super::{Definition, Id, Module, PortKind, Result, Rule, Stats};

#[cfg(test)]
pub(crate) mod cases;
mod certificate;
use certificate::Phase;

const MAX_DEFS: usize = 64;
const MAX_ACTIONS: usize = 4096;
const MAX_WIRES: usize = 1024;
const MAX_CALLS: usize = 16;

#[derive(Debug)]
pub(super) struct Step {
    pub rule: Rule,
    pub inputs: Vec<Id>,
    // Copy also writes out+1. Erase has no destination.
    pub out: Id,
}

#[derive(Debug)]
pub(super) struct Call {
    pub target: Id,
    // Some((guard, false target)) for a branch, with target the true arm.
    pub branch: Option<(Id, Id)>,
    pub args: Vec<Id>,
    pub out: Id,
}

#[derive(Debug)]
pub(super) struct Frame {
    pub params: Vec<PortKind>,
    pub ret: PortKind,
    pub wires: usize,
    pub init: Vec<Step>,
    pub calls: Vec<Call>,
    pub finish: Vec<Step>,
    pub result: Id,
    pub nodes: usize,
    pub cost: Stats,
    // Phase assigned to each action, in the original order.
    phases: Vec<Phase>,
}

#[derive(Debug)]
pub(super) struct Plan {
    pub defs: Vec<Frame>,
    pub entry: Id,
    originals: Vec<Id>,
}

fn reachable(ids: &mut Vec<Id>, target: Id) -> Result<Id> {
    if let Some(id) = ids.iter().position(|&i| i == target) {
        return Ok(id);
    }
    if ids.len() == MAX_DEFS {
        return Err("parallel net exceeds 64 reachable definitions".into());
    }
    ids.push(target);
    Ok(ids.len() - 1)
}

fn classify(def: &Definition, ids: &mut Vec<Id>) -> Result<Frame> {
    let scalar = |k: &PortKind| matches!(k, PortKind::Scalar(_));
    if !scalar(&def.ret) || !def.params.iter().all(scalar) {
        return Err("parallel net requires scalar parameters and results".into());
    }
    let mut frame = Frame {
        params: def.params.clone(),
        ret: def.ret,
        wires: 0,
        init: Vec::new(),
        calls: Vec::new(),
        finish: Vec::new(),
        result: def.result,
        nodes: def.nodes,
        phases: Vec::with_capacity(def.body.len()),
        cost: Stats {
            calls: 1,
            ..Stats::default()
        },
    };
    let mut dependent = vec![false; def.params.len()];
    for action in &def.body {
        let inputs = &action.inputs;
        let out = dependent.len();
        let width =
            usize::from(action.output.is_some()) + usize::from(matches!(action.rule, Rule::Copy));
        if out + width > MAX_WIRES {
            return Err("parallel net exceeds 1024 wires per definition".into());
        }
        let wait = inputs.iter().any(|v| dependent[v.wire]);
        let cost = &mut frame.cost;
        match action.rule {
            Rule::Call(target) | Rule::Branch(target, _) => {
                if wait {
                    return Err("parallel net call depends on a previous call result".into());
                }
                if frame.calls.len() == MAX_CALLS {
                    return Err("parallel net exceeds 16 calls per definition".into());
                }
                let target = reachable(ids, target)?;
                let (branch, args) = if let Rule::Branch(_, other) = action.rule {
                    (Some((inputs[0].wire, reachable(ids, other)?)), &inputs[1..])
                } else {
                    (None, inputs.as_slice())
                };
                frame.phases.push(Phase::Spawn);
                frame.calls.push(Call {
                    target,
                    branch,
                    args: args.iter().map(|v| v.wire).collect(),
                    out,
                });
                cost.interactions += inputs.len().max(1);
                dependent.push(true);
                continue;
            }
            Rule::Copy => {
                cost.copies += 1;
                cost.interactions += 1;
            }
            Rule::Erase | Rule::Select => {
                cost.erasures += 1;
                cost.interactions += 1 + usize::from(matches!(action.rule, Rule::Select));
            }
            Rule::Binary(_) => cost.interactions += 2,
            Rule::Literal(..) => {}
            Rule::Bind(_) | Rule::Apply | Rule::Output => {
                return Err("parallel net requires first-order scalar operations".into());
            }
        }
        let steps = if wait {
            frame.phases.push(Phase::Join);
            &mut frame.finish
        } else {
            frame.phases.push(Phase::Setup);
            &mut frame.init
        };
        steps.push(Step {
            rule: action.rule,
            inputs: inputs.iter().map(|v| v.wire).collect(),
            out,
        });
        dependent.resize(out + width, wait);
    }
    frame.wires = dependent.len();
    debug_assert!(frame.wires <= 2 * frame.nodes);
    Ok(frame)
}

// The checked module already has signatures, arities, linear consumption
// and backward wire references. Reindex only declarations reached from entry.
pub(super) fn plan(module: &Module, entry: Id) -> Result<Plan> {
    let mut ids = vec![entry];
    let mut defs = Vec::new();
    let mut remaining = MAX_ACTIONS;
    while defs.len() < ids.len() {
        let def = &module.definitions[ids[defs.len()]];
        remaining = remaining
            .checked_sub(def.body.len())
            .ok_or("parallel net exceeds 4096 actions")?;
        defs.push(classify(def, &mut ids)?);
    }
    let plan = Plan {
        defs,
        entry: 0,
        originals: ids,
    };
    // Both schedulers must account for every source action, argument and
    // guard before a worker can be initialized.
    plan.check_partition(module)?;
    Ok(plan)
}
