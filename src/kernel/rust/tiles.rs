//! One immutable word stream read in consecutive, private blocks.
//! The generated worker still produces every word. See Tiles.generated_once.
use super::{lanes, Emitter, Expr, Function, Node, OnceCell, Stmt, Ty};
use std::collections::{HashMap, HashSet};
use std::fmt::Write;

#[cfg(test)]
mod tests;

#[derive(Default)]
pub(super) struct Uses<'a> {
    counts: HashMap<&'a str, usize>,
    reads: HashSet<(&'a str, &'a str)>,
}

impl<'a> Uses<'a> {
    fn count(&self, name: &str) -> usize {
        self.counts.get(name).copied().unwrap_or(0)
    }

    fn mention(&mut self, name: &'a str) {
        *self.counts.entry(name).or_default() += 1;
    }

    fn expr(&mut self, e: &'a Expr) {
        match &e.kind {
            Node::Var(name) => self.mention(name),
            Node::Unary(_, a) | Node::Field(a, _) => self.expr(a),
            Node::Index(a, i) => {
                if let (Node::Var(array), Node::Var(index)) = (&a.kind, &i.kind) {
                    self.reads.insert((array, index));
                }
                self.expr(a);
                self.expr(i);
            }
            Node::Binary(_, a, b) => {
                self.expr(a);
                self.expr(b);
            }
            Node::Call(_, args) | Node::Builtin(_, args) => {
                for arg in args {
                    self.expr(arg);
                }
            }
            Node::Parallel { count, args, .. } => {
                self.expr(count);
                for arg in args {
                    self.expr(arg);
                }
            }
            Node::Word(_)
            | Node::WideWord(_)
            | Node::BigNat(_)
            | Node::Float(_)
            | Node::Double(_)
            | Node::Bool(_) => {}
        }
    }

    fn visit(&mut self, body: &'a [Stmt]) {
        for stmt in body {
            match stmt {
                Stmt::Let(_, e) | Stmt::Eval(e) | Stmt::Return(Some(e)) => self.expr(e),
                Stmt::Assign(place, e) => {
                    self.expr(place);
                    self.expr(e);
                }
                Stmt::Swap(a, b) => {
                    self.mention(a);
                    self.mention(b);
                }
                Stmt::If(c, yes, no) => {
                    self.expr(c);
                    self.visit(yes);
                    self.visit(no);
                }
                Stmt::While(c, body) => {
                    self.expr(c);
                    self.visit(body);
                }
                Stmt::For(_, a, b, body) => {
                    self.expr(a);
                    self.expr(b);
                    self.visit(body);
                }
                Stmt::Break | Stmt::Continue | Stmt::Return(None) => {}
            }
        }
    }

    fn collect(body: &'a [Stmt]) -> Self {
        let mut uses = Self::default();
        uses.visit(body);
        uses
    }
}

fn variable(e: &Expr, target: &str) -> bool {
    matches!(&e.kind, Node::Var(v) if v == target)
}

fn binary(e: &Expr, op: &str, a: &str, b: &str) -> bool {
    matches!(&e.kind, Node::Binary(x,l,r) if x == op && variable(l,a) && variable(r,b))
}

// The only observable input affected by replacing the block number with
// zero must be the word at each counter. Count writes and swaps too.
pub(super) fn reader(f: &Function) -> bool {
    // The private call substitutes (0, part) for (block, stream).
    // A refined contract can observe the original index or length.
    if f.signature.active() {
        return false;
    }
    let [(block, Ty::U32), (stream, Ty::Array(item)), (width, Ty::U32)] = f.params.as_slice()
    else {
        return false;
    };
    if **item != Ty::U32 {
        return false;
    }
    for pair in f.body.windows(2) {
        let [Stmt::Let(base, first), Stmt::For(counter, lo, hi, body)] = pair else {
            continue;
        };
        if !binary(first, "*", block, width) || !variable(lo, base) || !binary(hi, "+", base, width)
        {
            continue;
        }
        let all = Uses::collect(&f.body);
        let inner = Uses::collect(body);
        return all.count(block) == 1
            && all.count(width) == 2
            && all.count(base) == 2
            && all.count(stream) == 1
            && inner.count(counter) == 1
            && inner.reads.contains(&(stream.as_str(), counter.as_str()));
    }
    false
}

impl Emitter<'_> {
    pub(super) fn tile_pair<'a>(
        &self,
        out: &mut String,
        scope: &'a [Stmt],
        at: usize,
        slot: Option<&str>,
        uses: &OnceCell<Uses<'a>>,
    ) -> bool {
        let [Stmt::Let(stream, init), next, ..] = &scope[at..] else {
            return false;
        };
        let Node::Parallel {
            sum: false,
            count,
            worker,
            args,
        } = &init.kind
        else {
            return false;
        };
        let (result, use_site) = match next {
            Stmt::Let(v, e) => (Some(v), e),
            Stmt::Return(Some(e)) => (None, e),
            _ => return false,
        };
        let Node::Parallel {
            sum,
            count: blocks,
            worker: consume,
            args: inputs,
        } = &use_site.kind
        else {
            return false;
        };
        let [data, width] = inputs.as_slice() else {
            return false;
        };
        if !self.readers[*consume]
            || !variable(data, stream)
            || !matches!(blocks.kind, Node::Word(_) | Node::Var(_))
            || !matches!(width.kind, Node::Word(_) | Node::Var(_))
            || uses.get_or_init(|| Uses::collect(scope)).count(stream) != 1
            || !matches!(
                self.modes[*worker].get_or_init(|| lanes::classify(self.module, *worker)),
                lanes::Mode::Cheap
            )
        {
            return false;
        }

        // The stream element is U32, but the consumer can return a different
        // integer type. Use the same conversion in both shapes. Signed joins
        // keep the bits at their own width until the final observation.
        let (op, partial, joined) = match (*sum, &use_site.ty) {
            (false, Ty::Array(_)) => ("map", "", ""),
            (true, Ty::U32) => ("sum", "", ""),
            (true, Ty::U64) => ("sum64", "", ""),
            (true, Ty::I32) => ("sum", " as u32", " as i32"),
            (true, Ty::I64) => ("sum64", " as u64", " as i64"),
            (true, Ty::Nat) => ("sum_nat", "", ""),
            _ => return false,
        };

        // Evaluate the count and producer captures once. The remaining
        // arguments are scalar copies. A shape mismatch or overflow retains
        // the original full-buffer map, including optional slot reuse.
        let _ = writeln!(out, "let mut v_{stream} = Vec::<u32>::new();");
        if let Some(name) = result {
            let _ = write!(out, "let mut v_{name} = ");
        } else {
            out.push_str("return ");
        }
        let _ = writeln!(out, "{{ let st_count = {};", self.expr(count));
        let mut captures = String::new();
        for (j, arg) in args.iter().enumerate() {
            let _ = writeln!(out, "let st_arg{j} = {};", self.expr(arg));
            let _ = write!(captures, ",st_arg{j}");
        }
        let _ = writeln!(out, "let st_word = |i| f{worker}(i{captures});");
        let _ = writeln!(
            out,
            "let st_blocks = {}; let st_width = {};",
            self.expr(blocks),
            self.expr(width)
        );
        out.push_str("if st_count >= 16384 && (256..=65536).contains(&st_width) && st_blocks.checked_mul(st_width) == Some(st_count) {\n");
        let fill = if slot == Some(stream) {
            // The normal end-of-loop save sees only the empty vector.
            out.push_str("drop(st_slot.take());\n");
            "st_slot.fill"
        } else {
            "map"
        };
        let _ = writeln!(out, "{op}(st_blocks,false,|b| {{");
        out.push_str("let first = b * st_width;\nlet part: Vec<u32> = (first..first+st_width).map(st_word).collect();\n");
        let _ = writeln!(out, "f{consume}(0,&part,st_width){partial} }}){joined}");
        let _ = writeln!(
            out,
            "}} else {{ v_{stream} = {fill}(st_count,true,st_word);"
        );
        let _ = writeln!(
            out,
            "{op}(st_blocks,false,|b| f{consume}(b,&v_{stream},st_width){partial}){joined}"
        );
        out.push_str("}\n};\n");
        true
    }
}
