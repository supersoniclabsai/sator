//! PTX 7.0 for ordered layer expansion, independent iterative DFS and joins.
//! All slot offsets use the same field-major layout, including suspended calls.

use super::{
    fork::{Call, Step},
    Layout, Result, BLOCK,
};
use crate::dynamic::Rule;
use crate::ir::Op;
use std::fmt::Write;

const HEADER: &str = ".version 7.0\n.target sm_70\n.address_size 64\n";
const MAX_PTX: usize = 16 * 1024 * 1024;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Open,
    Walk,
    Join,
}

impl Phase {
    fn name(self) -> &'static str {
        match self {
            Self::Open => "open",
            Self::Walk => "walk",
            Self::Join => "join",
        }
    }
}

fn value(out: &mut String, s: &Step) -> Result<()> {
    let dst = s.out;
    match (s.rule, s.inputs.as_slice()) {
        (Rule::Literal(_, x), []) => {
            let _ = writeln!(out, "  mov.u32 %v{dst}, {x};");
        }
        (Rule::Binary(op), [a, b]) => {
            let opcode = match op {
                Op::Add => "add.u32",
                Op::Sub => "sub.u32",
                Op::Mul => "mul.lo.u32",
                Op::And => "and.b32",
                Op::Or => "or.b32",
                Op::Xor => "xor.b32",
                Op::Eq => "setp.eq.u32",
                Op::Ne => "setp.ne.u32",
                Op::Lt => "setp.lt.u32",
                Op::Le => "setp.le.u32",
                Op::Gt => "setp.gt.u32",
                Op::Ge => "setp.ge.u32",
            };
            if opcode.starts_with("setp.") {
                let _ = writeln!(
                    out,
                    "  {opcode} %p, %v{a}, %v{b};\n  selp.u32 %v{dst}, 1, 0, %p;"
                );
            } else {
                let _ = writeln!(out, "  {opcode} %v{dst}, %v{a}, %v{b};");
            }
        }
        (Rule::Select, [g, a, b]) => {
            let _ = writeln!(
                out,
                "  setp.ne.u32 %p, %v{g}, 0;\n  selp.u32 %v{dst}, %v{a}, %v{b}, %p;"
            );
        }
        (Rule::Copy, [a]) => {
            let _ = writeln!(
                out,
                "  mov.u32 %v{dst}, %v{a};\n  mov.u32 %v{}, %v{a};",
                dst + 1
            );
        }
        (Rule::Erase, [_]) => {}
        _ => return Err("unexpected recursive GPU operation".into()),
    }
    Ok(())
}

struct Kernel<'a> {
    src: &'a mut String,
    layout: &'a Layout,
    phase: Phase,
}

impl Kernel<'_> {
    fn offset(&self, plane: usize) -> usize {
        4 * self.layout.limits.nodes * plane
    }

    fn request(&mut self, call: &Call) {
        let target = call.target;
        if let Some((guard, no)) = call.branch {
            let _ = writeln!(
                self.src,
                "  setp.ne.u32 %p, %v{guard}, 0;\n  selp.u32 %dest, {target}, {no}, %p;"
            );
        } else {
            let _ = writeln!(self.src, "  mov.u32 %dest, {target};");
        }
        self.src.push_str("  st.global.u32 [%child], %dest;\n");
        for (j, arg) in call.args.iter().enumerate() {
            let addr = self.offset(3 + j);
            let _ = writeln!(self.src, "  st.global.u32 [%child+{addr}], %v{arg};");
        }
    }

    fn start(&mut self) {
        let name = self.phase.name();
        let wires = self
            .layout
            .plan
            .defs
            .iter()
            .map(|f| f.wires)
            .max()
            .unwrap_or(1);
        let _ = writeln!(
            self.src,
            r#"
.visible .entry st_net_{name}(
  .param .u64 heapPtr,
  .param .u64 metaPtr,
  .param .u32 beginIdx,
  .param .u32 activeCount,
  .param .u32 nodeCredit
)
.reqntid {BLOCK}, 1, 1
{{
  .reg .b32 %v<{wires}>;
  .reg .b32 %lane, %first, %n, %idx, %root, %pc, %id, %used, %credit, %old, %tmp, %dest;
  .reg .b32 %tally, %next, %answer, %mask, %sm, %bit, %fail;
  .reg .b64 %heap, %meta, %row, %child, %addr;
  .reg .pred %p;
  ld.param.u64 %heap, [heapPtr];
  ld.param.u64 %meta, [metaPtr];
  ld.param.u32 %first, [beginIdx];
  ld.param.u32 %n, [activeCount];
  mov.u32 %tmp, %ctaid.x;
  mov.u32 %lane, %tid.x;
  mad.lo.u32 %lane, %tmp, {BLOCK}, %lane;
  setp.ge.u32 %p, %lane, %n;
  @%p ret;
  add.u32 %root, %first, %lane;
  mov.u32 %idx, %root;"#
        );
        if self.phase == Phase::Walk {
            self.src.push_str(
                r#"  ld.param.u32 %credit, [nodeCredit];
  mov.u32 %pc, 0;
  mov.u32 %used, 0;
  mov.u32 %tally, 0;
  activemask.b32 %mask;
  popc.b32 %tmp, %mask;
  atom.global.max.u32 %old, [%meta+20], %tmp;
  mov.u32 %sm, %smid;
  and.b32 %sm, %sm, 31;
  mov.u32 %bit, 1;
  shl.b32 %bit, %bit, %sm;
  atom.global.or.b32 %old, [%meta+28], %bit;
"#,
            );
        }
        let cap = self.layout.limits.nodes;
        let _ = writeln!(
            self.src,
            r#"DISPATCH:
  setp.ge.u32 %p, %idx, {cap};
  @%p bra SPACE;
  mad.wide.u32 %row, %idx, 4, %heap;
  ld.global.u32 %id, [%row];"#
        );
        for id in 0..self.layout.plan.defs.len() {
            let _ = writeln!(
                self.src,
                "  setp.eq.u32 %p, %id, {id};\n  @%p bra FRAME_{id};"
            );
        }
        self.src.push_str("  bra INVALID;\n");
    }

    fn body(&mut self, id: usize) -> Result<()> {
        let frame = &self.layout.plan.defs[id];
        let calls = frame.calls.len();
        let nodes = frame.nodes;
        let charge = frame.cost.interactions;
        let cap = self.layout.limits.nodes;
        let steps = self.layout.limits.steps;
        let saved = self.offset(1);
        let answer = self.offset(2);
        let _ = writeln!(self.src, "FRAME_{id}:");
        if self.phase == Phase::Join && calls == 0 {
            self.src.push_str("  ret;\n");
            return Ok(());
        }
        if self.phase == Phase::Walk {
            let _ = writeln!(
                self.src,
                r#"  setp.gt.u32 %p, %pc, {calls};
  @%p bra INVALID;
  setp.ne.u32 %p, %pc, 0;
  @%p bra RESUME_{id};
  add.u32 %used, %used, {nodes};
  setp.gt.u32 %p, %used, %credit;
  @%p bra SPACE;
  add.u32 %tally, %tally, 1;"#
            );
        } else if self.phase == Phase::Open {
            let _ = writeln!(
                self.src,
                r#"  atom.global.add.u32 %old, [%meta+8], {nodes};
  add.u32 %tmp, %old, {nodes};
  setp.gt.u32 %p, %tmp, {cap};
  @%p bra SPACE;
  atom.global.add.u32 %old, [%meta+16], 1;"#
            );
        }
        if self.phase != Phase::Join && charge != 0 {
            let _ = writeln!(
                self.src,
                r#"  atom.global.add.u32 %old, [%meta+12], {charge};
  add.u32 %tmp, %old, {charge};
  setp.gt.u32 %p, %tmp, {steps};
  @%p bra FUEL;"#
            );
        }
        if self.phase == Phase::Walk {
            let _ = writeln!(self.src, "RESUME_{id}:");
        }
        for i in 0..frame.params.len() {
            let pos = self.offset(3 + i);
            let _ = writeln!(self.src, "  ld.global.u32 %v{i}, [%row+{pos}];");
        }
        for step in &frame.init {
            value(self.src, step)?;
        }
        if calls != 0 {
            match self.phase {
                Phase::Open => {
                    let _ = writeln!(
                        self.src,
                        r#"  atom.global.add.u32 %old, [%meta+4], {calls};
  add.u32 %next, %first, %n;
  add.u32 %next, %next, %old;
  add.u32 %tmp, %next, {calls};
  setp.gt.u32 %p, %tmp, {cap};
  @%p bra SPACE;
  st.global.u32 [%row+{saved}], %next;
  mad.wide.u32 %child, %next, 4, %heap;"#
                    );
                    for (j, call) in frame.calls.iter().enumerate() {
                        if j != 0 {
                            self.src.push_str("  add.u64 %child, %child, 4;\n");
                        }
                        self.request(call);
                    }
                    self.src.push_str("  ret;\n");
                    return Ok(());
                }
                Phase::Join => {
                    let _ = writeln!(
                        self.src,
                        r#"  ld.global.u32 %next, [%row+{saved}];
  add.u32 %tmp, %next, {calls};
  setp.gt.u32 %p, %tmp, {cap};
  @%p bra INVALID;
  mad.wide.u32 %child, %next, 4, %heap;"#
                    );
                    for (j, call) in frame.calls.iter().enumerate() {
                        let pos = answer + j * 4;
                        let _ =
                            writeln!(self.src, "  ld.global.u32 %v{}, [%child+{pos}];", call.out);
                    }
                }
                Phase::Walk => {
                    for j in 0..calls {
                        let _ = writeln!(
                            self.src,
                            "  setp.eq.u32 %p, %pc, {j};\n  @%p bra CHILD_{id}_{j};"
                        );
                    }
                    for (j, call) in frame.calls.iter().enumerate() {
                        let pos = self.offset(3 + self.layout.arity + j);
                        let _ = writeln!(self.src, "  ld.global.u32 %v{}, [%row+{pos}];", call.out);
                    }
                }
            }
        }
        for step in &frame.finish {
            value(self.src, step)?;
        }
        let _ = writeln!(self.src, "  mov.u32 %answer, %v{};", frame.result);
        if self.phase == Phase::Walk {
            let _ = writeln!(self.src, "  sub.u32 %used, %used, {nodes};\n  bra POP;");
            for (j, call) in frame.calls.iter().enumerate() {
                let _ = writeln!(
                    self.src,
                    r#"CHILD_{id}_{j}:
  add.u32 %next, %idx, %n;
  setp.ge.u32 %p, %next, {cap};
  @%p bra SPACE;
  mov.u32 %tmp, {};
  st.global.u32 [%row+{saved}], %tmp;
  mad.wide.u32 %child, %next, 4, %heap;"#,
                    j + 1
                );
                self.request(call);
                self.src
                    .push_str("  mov.u32 %idx, %next;\n  mov.u32 %pc, 0;\n  bra DISPATCH;\n");
            }
        } else {
            let _ = writeln!(
                self.src,
                "  st.global.u32 [%row+{answer}], %answer;\n  ret;"
            );
        }
        Ok(())
    }

    fn end(&mut self) {
        if self.phase == Phase::Walk {
            let cap = self.layout.limits.nodes;
            let saved = self.offset(1);
            let answer = self.offset(2);
            let fanout = self.layout.fanout;
            let results = self.offset(2 + self.layout.arity);
            let _ = writeln!(
                self.src,
                r#"POP:
  setp.eq.u32 %p, %idx, %root;
  @%p bra COMPLETE;
  sub.u32 %idx, %idx, %n;
  mad.wide.u32 %row, %idx, 4, %heap;
  ld.global.u32 %pc, [%row+{saved}];
  setp.eq.u32 %p, %pc, 0;
  @%p bra INVALID;
  setp.gt.u32 %p, %pc, {fanout};
  @%p bra INVALID;
  mad.wide.u32 %addr, %pc, {}, %row;
  st.global.u32 [%addr+{results}], %answer;
  bra DISPATCH;
COMPLETE:
  st.global.u32 [%row+{answer}], %answer;
  atom.global.add.u32 %old, [%meta+16], %tally;
  atom.global.add.u32 %old, [%meta+24], 1;
  ret;"#,
                cap * 4
            );
        }
        self.src.push_str(
            r#"SPACE:
  mov.u32 %fail, 1;
  bra FAIL;
FUEL:
  mov.u32 %fail, 2;
  bra FAIL;
INVALID:
  mov.u32 %fail, 4;
FAIL:
  atom.global.or.b32 %old, [%meta], %fail;
  ret;
}
"#,
        );
    }
}

pub(super) fn emit(layout: &Layout) -> Result<String> {
    let mut src = String::from(HEADER);
    for phase in [Phase::Open, Phase::Walk, Phase::Join] {
        let mut kernel = Kernel {
            src: &mut src,
            layout,
            phase,
        };
        kernel.start();
        for id in 0..layout.plan.defs.len() {
            kernel.body(id)?;
            if kernel.src.len() > MAX_PTX {
                return Err("recursive assembly exceeds 16 MiB".into());
            }
        }
        kernel.end();
    }
    Ok(src)
}
