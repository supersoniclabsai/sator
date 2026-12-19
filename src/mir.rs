//! Scalar interaction nets with a static schedule.
//!
//! The link step instantiates method bodies with fresh value IDs. A checked
//! net gives each use its own wire and routes every producer through a fan.
//! Reduction and specialization share this wiring and the active-pair rules.
//! See proof/Mir.lean and proof/MirCore.lean for the functional model.

use crate::ir::{Function, Id, Inst, Op, Program, Ty};

mod comparison;
mod fuse;
mod link;
mod net;

pub use net::{Net, Prepared, Stats, Worker};

// Total work, including argument occurrences, is bounded even for a small
// acyclic call graph whose fully expanded representation would be enormous.
const MAX_WORK: usize = 1 << 20;

// Rewire a call-free instruction in principal and then auxiliary port order.
// Repeated operands must visit the callback separately.
fn remap(inst: &Inst, mut wire: impl FnMut(Id) -> Result<Id, String>) -> Result<Inst, String> {
    Ok(match *inst {
        Inst::Word(w) => Inst::Word(w),
        Inst::Bit(b) => Inst::Bit(b),
        Inst::Binary(op, a, b) => Inst::Binary(op, wire(a)?, wire(b)?),
        Inst::Select(c, y, n) => Inst::Select(wire(c)?, wire(y)?, wire(n)?),
        Inst::Call(..) => return Err("unresolved call in scalar net".into()),
    })
}

/// Link an acyclic scalar method or law and schedule its interactions.
/// Unoptimized mode preserves unused producers and explicit scalar operations.
pub fn lower(p: &Program, f: &Function, optimize: bool) -> Result<Function, String> {
    p.validate()?;
    f.types(p)?;
    let expanded = link::expand(p, f, MAX_WORK)?;
    let net = Net::compile(&expanded)?;
    let mut symbols = fuse::Symbols::new(f.params.len(), optimize);
    let (result, _) = net.run(&mut symbols)?;
    let (body, result) = symbols.finish(result)?;
    let out = Function {
        name: expanded.name,
        params: expanded.params,
        ret: expanded.ret,
        body,
        result,
    };
    out.types(&Program::default())?;
    Ok(out)
}

/// Run a call-free method. Compile once with [Net::compile] for repeated calls.
pub fn reduce(f: &Function, args: &[u32]) -> Result<u32, String> {
    Net::compile(f)?.reduce(args)
}

/// Run one reduction and count its active pairs and maximum occupied leaves.
pub fn reduce_with_stats(f: &Function, args: &[u32]) -> Result<(u32, Stats), String> {
    Net::compile(f)?.reduce_with_stats(args)
}

/// List the actual active-pair schedule, including copy and erase agents.
pub fn dump(f: &Function) -> Result<String, String> {
    Ok(Net::compile(f)?.dump())
}

#[cfg(test)]
mod tests;
