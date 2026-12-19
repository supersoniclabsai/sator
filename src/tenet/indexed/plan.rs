//! One plan feeds the Lean schedule and the native emitter. A point
//! assignment is always its own stage, even for a different region.
use super::*;

pub(crate) struct Plan<'a> {
    pub(super) procedure: &'a Procedure,
    pub(super) stages: Vec<Stage<'a>>,
}

pub(super) enum Stage<'a> {
    Point(Cell, &'a Expr),
    Group {
        first: &'a [Action],
        rest: Vec<&'a [Action]>,
    },
}

impl Procedure {
    pub(crate) fn plan(&self, fuse: bool) -> Plan<'_> {
        let mut stages = Vec::new();
        for cmd in &self.body {
            match cmd {
                Command::Point(cell, expr) => stages.push(Stage::Point(*cell, expr)),
                Command::Each(body) => {
                    if let (true, Some(Stage::Group { rest, .. })) = (fuse, stages.last_mut()) {
                        rest.push(body);
                    } else {
                        stages.push(Stage::Group {
                            first: body,
                            rest: Vec::new(),
                        });
                    }
                }
            }
        }
        Plan {
            procedure: self,
            stages,
        }
    }
}

impl Plan<'_> {
    pub(crate) fn obligations(&self) -> Obligations {
        lean::emit(self)
    }

    pub(crate) fn rust(&self) -> String {
        native::emit(self)
    }
}

// Charge a binding at its definition. Reading it later never reloads a cell.
fn units(value: &Expr) -> u64 {
    match value {
        Expr::Cell(..) => 1,
        Expr::Binary(_, left, right) => 1 + units(left) + units(right),
        Expr::Arg(_) | Expr::Const(_) | Expr::Local(_) => 0,
    }
}

pub(super) fn cost(body: &[Action]) -> u64 {
    body.iter()
        .map(|action| match action {
            Action::Bind(_, _, value) => units(value),
            Action::Set(_, value) => 1 + units(value),
        })
        .sum()
}
