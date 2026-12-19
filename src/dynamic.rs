//! Recursive, higher-order net assembly. See research/dynamic.md and
//! proof/Dynamic.lean for the checked interface and local rewrites.
//!
//! Each invocation owns its graph. Only scalars cross its public boundary.
//! The scalar compiler continues to use the lighter static schedule.

use crate::ir::{Id, Op, Ty};
use std::collections::HashMap;

mod aot;
mod cpu;
mod fork;
mod gpu;
mod machine;
mod parallel;
mod parse;
mod runtime;
mod source;
mod storage;
#[cfg(test)]
mod tests;

pub use parse::parse;
use runtime::{
    Input, PortKind, Result, Rule, BIT, MAX_ARITY, MAX_CAPTURES, MAX_NODES, MAX_STEPS, WORD,
};
pub use runtime::{Limits, Stats};
pub use source::{compile, emit, Expr, Function, Kind};

#[derive(Debug)]
struct Action {
    rule: Rule,
    inputs: Vec<Input>,
    output: Option<PortKind>,
}

#[derive(Debug)]
struct Definition {
    params: Vec<PortKind>,
    ret: PortKind,
    body: Vec<Action>,
    result: Id,
    // Includes parameter values and implicit tick agents.
    nodes: usize,
}

impl Definition {
    fn expand(&self, graph: &mut machine::Machine, wires: &mut Vec<machine::End>) -> Result<()> {
        for step in &self.body {
            graph.action(wires, step.rule, &step.inputs, step.output)?;
        }
        Ok(())
    }
}

/// A closed, checked group of nets. Construction is private so a module
/// cannot be changed between type checking and entry or recursive calls.
#[derive(Debug, Default)]
pub struct Module {
    names: HashMap<String, Id>,
    definitions: Vec<Definition>,
}

impl Module {
    pub fn len(&self) -> usize {
        self.definitions.len()
    }

    pub fn is_empty(&self) -> bool {
        self.definitions.is_empty()
    }

    fn entry(&self, entry: &str, limits: Limits) -> Result<Id> {
        if limits.nodes > MAX_NODES || limits.steps > MAX_STEPS {
            return Err(format!(
                "net limits exceed {MAX_NODES} nodes or {MAX_STEPS} interactions"
            ));
        }
        self.names
            .get(entry)
            .copied()
            .ok_or_else(|| format!("unknown net {entry}"))
    }

    /// Reduce until the answer has been delivered and all wires have drained.
    /// The graph is discarded on any error, including budget exhaustion.
    pub fn run(&self, entry: &str, args: &[u32], limits: Limits) -> Result<(u32, Stats)> {
        let id = self.entry(entry, limits)?;
        machine::run(self, id, args, limits)
    }

    /// Evaluate one scalar-facing request without collecting graph statistics.
    /// Eligible forks reserve active frame sizes and charge logical interactions.
    /// Use `run` to request the exact worklist order and graph occupancy.
    pub fn run_auto(&self, entry: &str, args: &[u32], limits: Limits) -> Result<u32> {
        let id = self.entry(entry, limits)?;
        match cpu::candidate(self, id) {
            Some(plan) => parallel::run(&plan, args, limits),
            None => machine::run(self, id, args, limits).map(|r| r.0),
        }
    }

    /// Emit the native implementation selected for one scalar-facing entry.
    pub fn rust_auto(&self, entry: &str, limits: Limits) -> Result<String> {
        let id = self.entry(entry, limits)?;
        self.check_native_size()?;
        match cpu::candidate(self, id) {
            Some(plan) => aot::parallel::emit(&plan, limits),
            None => self.rust(entry, limits),
        }
    }
}
