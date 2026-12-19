//! Shared by the graph interpreter and the standalone emitted crate.
use crate::ir::{Id, Op, Ty};

pub type Result<T> = std::result::Result<T, String>;
pub const MAX_ARITY: usize = 16;
pub const MAX_CAPTURES: usize = 8;
pub const MAX_NODES: usize = 1 << 16;
pub const MAX_STEPS: usize = 1 << 26;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Includes the final interaction that delivers the result.
    pub steps: usize,
    /// Includes values, pending gates and the external output.
    pub nodes: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            steps: 1 << 20,
            nodes: 8192,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    pub interactions: usize,
    /// Includes installation of the entry definition.
    pub calls: usize,
    pub copies: usize,
    /// Includes discarded arms of selectors.
    pub erasures: usize,
    pub peak_nodes: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PortKind {
    Scalar(Ty),
    Fn,
    // The caller of a nullary net supplies an implicit principal value.
    Tick,
}

pub const WORD: PortKind = PortKind::Scalar(Ty::U32);
pub const BIT: PortKind = PortKind::Scalar(Ty::Bool);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    Literal(Ty, u32),
    Binary(Op),
    Select,
    Copy,
    Erase,
    Call(Id),
    Branch(Id, Id),
    Bind(Id),
    Apply,
    Output,
}

#[derive(Clone, Copy, Debug)]
pub struct Input {
    pub wire: Id,
    pub kind: PortKind,
}
