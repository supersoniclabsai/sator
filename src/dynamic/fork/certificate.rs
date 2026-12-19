//! Replay the proposed plan against a second pass over the source wires.
//! No theorem name or code string is derived from a guest identifier.
use super::*;
use crate::dynamic::{Action, Limits, Ty};
use crate::tenet::{append_module, Obligations};
use std::fmt::Write;

#[cfg(test)]
mod tests;

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub(super) enum Phase {
    Setup,
    Spawn,
    Join,
}

impl Phase {
    fn name(self) -> &'static str {
        match self {
            Self::Setup => "setup",
            Self::Spawn => "spawn",
            Self::Join => "join",
        }
    }
}

fn outputs(rule: Rule) -> usize {
    match rule {
        Rule::Erase => 0,
        Rule::Copy => 2,
        _ => 1,
    }
}

impl Plan {
    fn source_rule(&self, site: &Call) -> Result<Rule> {
        let original = |id: Id| {
            self.originals
                .get(id)
                .copied()
                .ok_or("invalid parallel call target")
        };
        let target = original(site.target)?;
        Ok(match site.branch {
            None => Rule::Call(target),
            Some((_, other)) => Rule::Branch(target, original(other)?),
        })
    }

    /// Check the permutation and all independence conditions in linear time.
    /// A fresh destination cannot conflict with an earlier write or read.
    /// Only a read across a moved producer needs an additional check.
    pub(super) fn check_partition(&self, module: &Module) -> Result<()> {
        let mismatch = "parallel schedule does not preserve the checked definition";
        if self.defs.len() != self.originals.len() {
            return Err(mismatch.into());
        }
        for (frame, &original) in self.defs.iter().zip(&self.originals) {
            let def = module.definitions.get(original).ok_or(mismatch)?;
            if def.params != frame.params
                || def.ret != frame.ret
                || def.result != frame.result
                || frame.phases.len() != def.body.len()
                || frame.wires > MAX_WIRES
            {
                return Err(mismatch.into());
            }
            let mut owners = vec![Phase::Setup; def.params.len()];
            let mut setup = frame.init.iter();
            let mut calls = frame.calls.iter();
            let mut join = frame.finish.iter();
            for (a, &phase) in def.body.iter().zip(&frame.phases) {
                let next = owners.len();
                let reads = a.inputs.iter().map(|i| i.wire);
                for wire in reads.clone() {
                    let &producer = owners.get(wire).ok_or(mismatch)?;
                    if phase != Phase::Join && producer != Phase::Setup {
                        return Err("parallel schedule crosses a wire dependency".into());
                    }
                }
                match phase {
                    Phase::Spawn => {
                        let c = calls.next().ok_or(mismatch)?;
                        let guard = c.branch.map(|(wire, _)| wire);
                        if c.out != next
                            || self.source_rule(c)? != a.rule
                            || !reads.eq(guard.into_iter().chain(c.args.iter().copied()))
                        {
                            return Err(mismatch.into());
                        }
                    }
                    Phase::Setup | Phase::Join => {
                        let step = if phase == Phase::Setup {
                            setup.next()
                        } else {
                            join.next()
                        }
                        .ok_or(mismatch)?;
                        if matches!(
                            a.rule,
                            Rule::Call(_)
                                | Rule::Branch(..)
                                | Rule::Bind(_)
                                | Rule::Apply
                                | Rule::Output
                        ) || step.out != next
                            || step.rule != a.rule
                            || !reads.eq(step.inputs.iter().copied())
                        {
                            return Err(mismatch.into());
                        }
                    }
                }
                owners.resize(next + outputs(a.rule), phase);
            }
            if owners.len() != frame.wires
                || frame.result >= owners.len()
                || setup.next().is_some()
                || calls.next().is_some()
                || join.next().is_some()
            {
                return Err(mismatch.into());
            }
        }
        Ok(())
    }

    fn evidence(&self, module: &Module) -> Result<Obligations> {
        if !self.defs.iter().any(|f| f.calls.len() >= 2) {
            return Err("no reachable frame has two independent calls".into());
        }
        let mut text = String::from("import Std\n");
        append_module(&mut text, include_str!("../../../proof/Fork.lean"));
        append_module(
            &mut text,
            include_str!("../../../proof/ForkCertificate.lean"),
        );
        text.push_str("\nopen Sator.ForkCertificate\n");
        let mut audits = Vec::new();
        for (i, (frame, &orig)) in self.defs.iter().zip(&self.originals).enumerate() {
            let source = &module.definitions[orig];
            let mut next = source.params.len();
            let mut body = Vec::new();
            for (a, &phase) in source.body.iter().zip(&frame.phases) {
                body.push(source_item(a, phase, next)?);
                next += outputs(a.rule);
            }
            // Project the actual phase vectors independently of the source.
            let before = steps(&frame.init, Phase::Setup)?;
            let mut children = Vec::new();
            for c in &frame.calls {
                let reads = c
                    .branch
                    .map(|(g, _)| g)
                    .into_iter()
                    .chain(c.args.iter().copied())
                    .collect::<Vec<_>>();
                children.push(item(Phase::Spawn, self.source_rule(c)?, &reads, c.out)?);
            }
            let after = steps(&frame.finish, Phase::Join)?;
            for (label, items) in [
                ("Body", body),
                ("Init", before),
                ("Calls", children),
                ("Finish", after),
            ] {
                let _ = writeln!(
                    text,
                    "def st{label}{i} : List Item := [{}]",
                    items.join(",\n  ")
                );
            }
            let theorem = format!("stSchedule{i}");
            let _=writeln!(text,"theorem {theorem} : Correct stBody{i} stInit{i} stCalls{i} stFinish{i} :=\n  sound (by decide +kernel)\n#print axioms {theorem}");
            audits.push(theorem);
        }
        Ok(Obligations {
            text,
            names: audits.clone(),
            audits,
        })
    }
}

fn source_item(a: &Action, phase: Phase, out: Id) -> Result<String> {
    item(
        phase,
        a.rule,
        &a.inputs.iter().map(|x| x.wire).collect::<Vec<_>>(),
        out,
    )
}

fn steps(items: &[Step], phase: Phase) -> Result<Vec<String>> {
    items
        .iter()
        .map(|step| item(phase, step.rule, &step.inputs, step.out))
        .collect()
}

fn item(phase: Phase, rule: Rule, reads: &[Id], out: Id) -> Result<String> {
    let (opcode, fields) = match rule {
        Rule::Literal(t, n) => (0, vec![usize::from(t == Ty::Bool), n as usize]),
        Rule::Copy => (1, vec![]),
        Rule::Erase => (2, vec![]),
        Rule::Select => (3, vec![]),
        Rule::Binary(op) => (4, vec![op as usize]),
        Rule::Call(target) => (5, vec![target]),
        Rule::Branch(a, b) => (6, vec![a, b]),
        _ => return Err("unsupported instruction in fork certificate".into()),
    };
    let writes = (out..out + outputs(rule)).collect::<Vec<_>>();
    Ok(format!(
        "⟨.{}, {opcode}, {fields:?}, {reads:?}, {writes:?}⟩",
        phase.name()
    ))
}

impl Module {
    /// A universal proof of the scheduling transformation, independent of
    /// particular argument values. Does not assert that recursion terminates.
    pub fn fork_obligations(&self, entry: &str) -> Result<Obligations> {
        let id = self.entry(entry, Limits::default())?;
        let checked = plan(self, id)?;
        checked.evidence(self)
    }
}
