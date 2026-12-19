//! Contracts over a fixed layout and a caller-supplied row count.
//! Names are consumed here. Backends only receive validated indices and
//! word widths. See proof/IndexedMemory.lean.
use super::Obligations;

mod antt;
mod lean;
mod native;
mod parse;
#[cfg(test)]
mod tests;

type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Field {
    path: String,
    width: u8,
}

#[derive(Debug, PartialEq, Eq)]
enum Kind {
    Length,
    Region {
        mutable: bool,
        first: usize,
        element: String,
        fields: Vec<Field>,
    },
    Pointer(Option<usize>),
    Word(u8),
}

#[derive(Debug, PartialEq, Eq)]
struct Signature {
    name: String,
    args: Vec<(String, Kind)>,
    columns: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Index {
    Ptr(usize),
    Row,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Cell {
    region: usize,
    index: Index,
    column: usize,
    width: u8,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Op {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
}

enum Expr {
    Const(u64),
    Arg(usize),
    Cell(Cell, bool),
    Local(usize),
    Binary(Op, Box<Expr>, Box<Expr>),
}

#[derive(Clone, Copy)]
enum Test {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

struct Claim {
    all: bool,
    lhs: Expr,
    op: Test,
    rhs: Expr,
    width: u8,
}

#[derive(Default)]
struct Contract {
    pre: Vec<(usize, Test, usize)>,
    writes: Vec<Cell>,
    post: Vec<Claim>,
}

enum Action {
    Set(Cell, Expr),
    Bind(usize, u8, Expr),
}

enum Command {
    Point(Cell, Expr),
    Each(Vec<Action>),
}

pub struct Procedure {
    sig: Signature,
    contract: Contract,
    body: Vec<Command>,
}

impl Procedure {
    pub fn name(&self) -> &str {
        &self.sig.name
    }
    pub fn postconditions(&self) -> usize {
        self.contract.post.len()
    }
    pub fn obligations(&self) -> Obligations {
        lean::emit(self)
    }
    pub(crate) fn rust(&self) -> String {
        native::emit(self)
    }
    pub fn antt(&self) -> Result<String> {
        antt::emit(self)
    }
}

impl Contract {
    fn permission(&self, dest: Cell) -> Result<Cell> {
        self.writes
            .iter()
            .copied()
            .find(|w| w.column == dest.column && (w.index == Index::Row || w.index == dest.index))
            .ok_or_else(|| "assignment is outside the declared writes set".into())
    }
}

pub(crate) use antt::verify as verify_antt;
pub use parse::parse;
