//! A single checked net becomes three program-specific PTX kernels.
//! See proof/RecursiveGpu.lean and research/recursive-gpu.md.
use super::{
    fork::{self, Frame, Plan},
    Limits, Module, PortKind, Result, Ty,
};
use std::fmt::Write;

mod ptx;
#[cfg(test)]
mod tests;

const MAX_IMAGE: usize = 4 * 1024 * 1024;
const BLOCK: usize = 32;
const DEPTH: usize = 24;
const WIDTH: usize = 512;

// Device storage is a collection of planes. Each has one word per slot.
// Slot field 0 is the definition, 1 a continuation and 2 the output.
struct Layout {
    plan: Plan,
    arity: usize,
    fanout: usize,
    cost: usize,
    limits: Limits,
}

impl Layout {
    fn field_count(&self) -> usize {
        3 + self.arity + self.fanout
    }

    fn root(&self) -> &Frame {
        &self.plan.defs[self.plan.entry]
    }
}

impl Module {
    fn device_plan(&self, entry: &str, limits: Limits) -> Result<Layout> {
        let id = self.entry(entry, limits)?;
        let plan = fork::plan(self, id)?;
        if limits.steps == 0 {
            return Err("net interaction limit exhausted before output".into());
        }
        if plan.defs[plan.entry].nodes >= limits.nodes {
            return Err("net node limit exhausted at entry".into());
        }
        let mut arity = 0;
        let mut fanout = 0;
        let mut cost = 0;
        for f in &plan.defs {
            if f.nodes == 0 || f.nodes > 65_536 || f.cost.interactions > 65_536 {
                return Err("unsupported recursive GPU frame size".into());
            }
            arity = arity.max(f.params.len());
            fanout = fanout.max(f.calls.len());
            cost = cost.max(f.nodes);
        }
        if arity > 16 || fanout > 16 || plan.defs.len() > 64 {
            return Err("unsupported recursive GPU layout".into());
        }
        Ok(Layout {
            plan,
            arity,
            fanout,
            cost,
            limits,
        })
    }

    /// Emit expansion, subtree and join entry points for one scalar call.
    pub fn ptx(&self, entry: &str, limits: Limits) -> Result<String> {
        ptx::emit(&self.device_plan(entry, limits)?)
    }

    /// Embed the trusted native assembly of this exact plan and limits.
    /// A CUDA image is executable code. Its ELF header is only a format check.
    pub fn gpu_host(&self, entry: &str, limits: Limits, cubin: &[u8]) -> Result<String> {
        let layout = self.device_plan(entry, limits)?;
        if cubin.len() > MAX_IMAGE {
            return Err("recursive GPU image exceeds 4 MiB".into());
        }
        if cubin.len() < 64
            || !cubin.starts_with(b"\x7fELF\x02\x01\x01")
            || cubin[16..20] != [2, 0, 190, 0]
            || match (cubin[7], cubin[8]) {
                (51, 7) => cubin[48] < 70,
                (65, 8) => cubin[49] < 70,
                _ => true,
            }
        {
            return Err("expected a native CUDA ELF image for sm_70 or newer".into());
        }
        let mut out = String::new();
        let root = layout.root();
        let mut bools = 0u32;
        for (i, ty) in root.params.iter().enumerate() {
            if *ty == PortKind::Scalar(Ty::Bool) {
                bools |= 1 << i;
            }
        }
        for (name, value) in [
            ("Capacity", limits.nodes),
            ("Steps", limits.steps),
            ("Arity", root.params.len()),
            ("BoolInputs", bools as usize),
            (
                "BoolOutput",
                usize::from(root.ret == PortKind::Scalar(Ty::Bool)),
            ),
            ("Entry", layout.plan.entry),
            ("Fields", layout.field_count()),
            ("MaxChildren", layout.fanout),
            ("MaxCharge", layout.cost),
            ("Block", BLOCK),
            ("Depth", DEPTH),
            ("Width", WIDTH),
        ] {
            let _ = writeln!(out, "static constexpr unsigned {name} = {value}u;");
        }
        out.push_str("alignas(16) static const char Image[] =\n");
        for bytes in cubin.chunks(32) {
            out.push('"');
            for byte in bytes {
                let _ = write!(out, "\\x{byte:02x}");
            }
            out.push_str("\"\n");
        }
        out.push_str(";\n");
        out.push_str(include_str!("gpu/host.cuh"));
        Ok(out)
    }
}
