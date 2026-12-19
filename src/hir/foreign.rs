//! Effectful declarations never produce an ordinary pure Program.

use super::{collect, Body, Policy, Result};
use crate::ir::{Id, Inst, Ty};

#[derive(Clone, Copy)]
pub(crate) enum Origin {
    C,
    Rust,
    Sator,
}

/// Instruction boundaries in postorder. An arm can consist of a bare
/// parameter and have an empty instruction interval.
pub(crate) struct Branch {
    pub start: usize,
    pub alternative: usize,
    pub join: usize,
}

pub(crate) enum Implementation {
    Import(Origin),
    Define {
        code: Vec<Inst>,
        branches: Vec<Branch>,
        result: Id,
    },
}

pub(crate) struct Item {
    pub symbol: String,
    pub params: Vec<Ty>,
    pub result: Ty,
    pub implementation: Implementation,
}

pub(crate) fn parse(
    sources: &[(&str, &str)],
    symbol: impl Fn(&str, bool) -> Result<String>,
) -> Result<Vec<Item>> {
    collect(sources, Policy::Library, &[], |decls| {
        if decls.method_count > 4095 {
            return Err("C library exceeds 4095 symbols".into());
        }
        let mut items = Vec::with_capacity(decls.method_count);
        let mut exports = 0;
        let mut remaining = super::MAX_INSTRUCTIONS;
        for decl in &decls.ordered {
            let source = decl.body.source;
            let pos = decl.name.pos;
            if decl.params.len() > 127 {
                return Err(source.error(pos, "C library functions accept up to 127 parameters"));
            }
            let params: Vec<_> = decl.params.iter().map(|&(_, t)| t.storage()).collect();
            let result = decl.ret.storage();
            let symbol = if matches!(decl.import, Some(Origin::Sator)) {
                crate::ffi::typed_symbol(decl.name.text, result, params.iter().copied())
            } else {
                symbol(decl.name.text, decl.import.is_some()).map_err(|e| source.error(pos, e))?
            };
            let implementation = match decl.import {
                Some(origin) => Implementation::Import(origin),
                None => {
                    let (f, branches) = Body::elaborate(decl, decls, remaining)?;
                    remaining -= f.body.len();
                    exports += 1;
                    Implementation::Define {
                        code: f.body,
                        branches,
                        result: f.result,
                    }
                }
            };
            items.push(Item {
                symbol,
                params,
                result,
                implementation,
            });
        }
        if exports == 0 {
            return Err("a library needs at least one definition to export".into());
        }
        check_calls(&items).map_err(|(id, message)| {
            let decl = &decls.ordered[id];
            decl.body.source.error(decl.name.pos, message)
        })?;
        Ok(items)
    })
}

/// Rank only the local call graph. Imports are leaves under their ABI
/// contract. Bound the generated call depth independently of parser nesting.
fn check_calls(items: &[Item]) -> std::result::Result<(), (Id, &'static str)> {
    let mut parents = vec![Vec::new(); items.len()];
    let mut pending = vec![0; items.len()];
    let mut depth = vec![1; items.len()];
    let mut ready = Vec::new();
    for (id, item) in items.iter().enumerate() {
        if let Implementation::Define { code, .. } = &item.implementation {
            for inst in code {
                if let Inst::Call(callee, _) = inst {
                    parents[*callee].push(id);
                    pending[id] += 1;
                }
            }
        }
        if pending[id] == 0 {
            ready.push(id);
        }
    }
    while let Some(callee) = ready.pop() {
        for &caller in &parents[callee] {
            depth[caller] = depth[caller].max(depth[callee] + 1);
            if depth[caller] > 128 {
                return Err((caller, "C library call depth limit exceeded"));
            }
            pending[caller] -= 1;
            if pending[caller] == 0 {
                ready.push(caller);
            }
        }
    }
    if let Some(id) = pending.iter().position(|&n| n != 0) {
        return Err((id, "library function depends on a call cycle"));
    }
    Ok(())
}
