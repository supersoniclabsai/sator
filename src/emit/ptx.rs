use super::{validate, Function, Inst, Op, Ty, Write};

/// The data paths of TextBytes.P with specialized forms for register
/// comparisons, guard comparisons, and materializing the predicate.
#[derive(Clone, Copy)]
enum P {
    Mov(usize, u32),
    Calc(Op, usize, usize, usize),
    Mad(usize, usize, usize, usize),
    Extreme(bool, usize, usize, usize),
    Compare(Op, usize, usize),
    Guard(usize),
    Bit(usize),
    Select(usize, usize, usize),
}

impl P {
    /// Fold from the end. Keep intermediate definitions until liveness is
    /// known, since another operation may still need a product or a Bool.
    fn fuse(self, rev: &mut Vec<Self>) {
        use P::*;
        match (self, rev.as_mut_slice()) {
            (Bit(tmp), [.., Guard(t)]) if *t == tmp => {
                rev.pop();
            }
            (Calc(Op::Mul, tmp, a, b), [.., last @ Calc(Op::Add, _, _, _)])
                if a != tmp && b != tmp =>
            {
                if let Calc(_, dst, x, y) = *last {
                    if x == tmp && y != tmp {
                        *last = Mad(dst, a, b, y);
                    } else if y == tmp && x != tmp {
                        *last = Mad(dst, a, b, x);
                    }
                }
            }
            (Compare(cmp, a, b), [.., last @ Select(_, _, _), Bit(tmp)])
                if a != *tmp && b != *tmp =>
            {
                if let Select(dst, y, n) = *last {
                    let low = matches!(cmp, Op::Lt | Op::Le);
                    if low || matches!(cmp, Op::Gt | Op::Ge) {
                        if y == a && n == b {
                            *last = Extreme(low, dst, y, n);
                        } else if y == b && n == a {
                            *last = Extreme(!low, dst, y, n);
                        }
                    }
                }
            }
            _ => {}
        }
        rev.push(self);
    }

    fn needed(self, live: &mut [bool], pred: &mut bool) -> bool {
        use P::*;
        let keep = match self {
            Compare(..) | Guard(_) => *pred,
            Mov(d, _)
            | Calc(_, d, ..)
            | Mad(d, ..)
            | Extreme(_, d, ..)
            | Bit(d)
            | Select(d, ..) => live[d],
        };
        if keep {
            match self {
                Mov(..) => {}
                Bit(_) => *pred = true,
                Compare(_, a, b) => {
                    *pred = false;
                    live[a] = true;
                    live[b] = true;
                }
                Guard(a) => {
                    *pred = false;
                    live[a] = true;
                }
                Mad(_, a, b, c) => {
                    live[a] = true;
                    live[b] = true;
                    live[c] = true;
                }
                Calc(_, _, a, b) | Extreme(_, _, a, b) | Select(_, a, b) => {
                    if matches!(self, Select(..)) {
                        *pred = true;
                    }
                    live[a] = true;
                    live[b] = true;
                }
            }
        }
        keep
    }

    fn write(self, s: &mut String) {
        use P::*;
        let name = |op| match op {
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
        let _ = match self {
            Mov(d, x) => writeln!(s, "  mov.u32 %v{d}, {x};"),
            Calc(op, d, a, b) => writeln!(s, "  {} %v{d}, %v{a}, %v{b};", name(op)),
            Mad(d, a, b, c) => writeln!(s, "  mad.lo.u32 %v{d}, %v{a}, %v{b}, %v{c};"),
            Extreme(low, d, a, b) => {
                let ins = if low { "min" } else { "max" };
                writeln!(s, "  {ins}.u32 %v{d}, %v{a}, %v{b};")
            }
            Compare(op, a, b) => writeln!(s, "  {} %p, %v{a}, %v{b};", name(op)),
            Guard(a) => writeln!(s, "  setp.eq.u32 %p, %v{a}, 1;"),
            Bit(d) => writeln!(s, "  selp.b32 %v{d}, 1, 0, %p;"),
            Select(d, y, n) => writeln!(s, "  selp.b32 %v{d}, %v{y}, %v{n}, %p;"),
        };
    }
}

fn schedule(f: &Function, live: &mut [bool]) -> Result<Vec<P>, String> {
    let mut rev = Vec::with_capacity(f.body.len());
    for (k, inst) in f.body.iter().enumerate().rev() {
        let d = k + f.params.len();
        match *inst {
            Inst::Word(x) => P::Mov(d, x).fuse(&mut rev),
            Inst::Bit(x) => P::Mov(d, u32::from(x)).fuse(&mut rev),
            Inst::Binary(op @ (Op::Add | Op::Sub | Op::Mul | Op::And | Op::Or | Op::Xor), a, b) => {
                P::Calc(op, d, a, b).fuse(&mut rev);
            }
            Inst::Binary(op, a, b) => {
                P::Bit(d).fuse(&mut rev);
                P::Compare(op, a, b).fuse(&mut rev);
            }
            Inst::Select(c, y, n) => {
                P::Select(d, y, n).fuse(&mut rev);
                P::Guard(c).fuse(&mut rev);
            }
            Inst::Call(..) => return Err("unresolved call in PTX".into()),
        }
    }
    live[f.result] = true;
    let mut pred = false;
    rev.retain(|i| i.needed(live, &mut pred));
    Ok(rev)
}

fn parameters(s: &mut String, f: &Function, live: &[bool]) {
    // Validate in bounded groups. This lets independent loads overlap
    // without keeping every unused Boolean live at once.
    let mut bools = [0; 4];
    let mut pending = 0;
    let mut base = false;
    for (i, (_, ty)) in f.params.iter().enumerate() {
        if *ty == Ty::Bool {
            bools[pending] = i;
            pending += 1;
        } else if !live[i] {
            continue;
        }
        if !base {
            s.push_str("  ld.param.u64 %in, [inputs];\n  mad.wide.u32 %in, %t, 4, %in;\n");
            base = true;
        }
        if i == 0 {
            s.push_str("  ld.global.u32 %v0, [%in];\n");
        } else {
            let _ = writeln!(
                s,
                "  mad.wide.u32 %addr, %n, {}, %in;\n  ld.global.u32 %v{i}, [%addr];",
                4 * i
            );
        }
        if pending == bools.len() {
            guard(s, &bools);
            pending = 0;
        }
    }
    guard(s, &bools[..pending]);
}

fn guard(s: &mut String, bools: &[usize]) {
    // Any bit above bit zero survives OR. Row addressing no longer needs %t.
    match bools {
        [] => {}
        [i] => {
            let _ = writeln!(s, "  setp.gt.u32 %p, %v{i}, 1;\n  @%p trap;");
        }
        [i, j, rest @ ..] => {
            let _ = writeln!(s, "  or.b32 %t, %v{i}, %v{j};");
            for k in rest {
                let _ = writeln!(s, "  or.b32 %t, %t, %v{k};");
            }
            s.push_str("  setp.gt.u32 %p, %t, 1;\n  @%p trap;\n");
        }
    }
}

/// CUDA Driver API entry. Rows are parameters, columns are independent
/// invocations. The host owns two non-overlapping global-memory regions
/// of arity*count and count aligned words, and launches a 1-D grid.
/// Discard the output image if any lane traps.
pub fn cuda(f: &Function) -> Result<String, String> {
    let slots = validate(f)?.len();
    let mut live = vec![false; slots];
    let rev = schedule(f, &mut live)?;
    let mut s = format!(
        ".version 7.0\n.target sm_70\n.address_size 64\n.visible .entry st_{}(\n",
        f.name
    );
    s.push_str("  .param .u64 inputs,\n  .param .u64 outputs,\n  .param .u32 count\n){\n");
    let _ = writeln!(s, "  .reg .b32 %v<{slots}>;");
    s.push_str(
        "  .reg .pred %p;\n  .reg .b32 %t, %b, %w, %n;\n  .reg .b64 %in, %out, %i, %addr, %size;\n",
    );
    s.push_str("  ld.param.u32 %n, [count];\n  mov.u32 %t, %tid.x;\n  mov.u32 %b, %ctaid.x;\n  mov.u32 %w, %ntid.x;\n");
    // A grid may include lanes beyond u32::MAX. Only surviving lanes fit.
    s.push_str("  cvt.u64.u32 %i, %t;\n  mad.wide.u32 %i, %b, %w, %i;\n  cvt.u64.u32 %size, %n;\n  setp.ge.u64 %p, %i, %size;\n  @%p bra DONE;\n");
    s.push_str("  ld.param.u64 %out, [outputs];\n  cvt.u32.u64 %t, %i;\n  mad.wide.u32 %out, %t, 4, %out;\n");
    parameters(&mut s, f, &live);
    for i in rev.into_iter().rev() {
        i.write(&mut s);
    }
    let _ = writeln!(
        s,
        "  st.global.u32 [%out], %v{};\nDONE:\n  ret;\n}}",
        f.result
    );
    Ok(s)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir;
    use Ty::{Bool, U32};

    fn method(types: &[Ty], body: Vec<Inst>, result: usize, ret: Ty) -> Function {
        Function {
            name: "test".into(),
            params: types
                .iter()
                .enumerate()
                .map(|(i, &ty)| (format!("x{i}"), ty))
                .collect(),
            body,
            result,
            ret,
        }
    }

    #[test]
    fn retain_traps_and_sparse_rows() {
        let f = method(
            &[U32, Bool, U32, Bool, Bool, U32],
            vec![Inst::Binary(Op::Lt, 0, 2), Inst::Select(6, 0, 2)],
            5,
            U32,
        );
        let ptx = cuda(&f).unwrap();
        assert_eq!(ptx.matches("ld.global.u32").count(), 4);
        assert_eq!(ptx.matches("trap;").count(), 1);
        assert!(!ptx.contains("setp.lt"));
        assert!(ptx.contains("or.b32 %t, %v1, %v3;\n  or.b32 %t, %t, %v4;"));
        assert!(ptx.contains("%addr, %n, 20, %in;\n  ld.global.u32 %v5, [%addr];"));
        assert!(ptx.find("bra DONE;").unwrap() < ptx.find("cvt.u32.u64").unwrap());
        assert!(ptx.find("trap;").unwrap() < ptx.find("st.global").unwrap());
        let bit = cuda(&method(&[Bool], vec![], 0, Bool)).unwrap();
        assert!(bit.contains("setp.gt.u32 %p, %v0, 1;\n  @%p trap;"));
        let constant = cuda(&method(&[U32], vec![Inst::Bit(true)], 1, Bool)).unwrap();
        assert!(!constant.contains("[inputs]"));
        assert!(!constant.contains("trap;"));
    }

    #[test]
    fn validation_groups_cross_word_rows() {
        for n in 0_usize..=16 {
            let types: Vec<_> = (0..n).flat_map(|_| [Bool, U32]).collect();
            let f = method(&types, vec![Inst::Word(0)], types.len(), U32);
            let ptx = cuda(&f).unwrap();
            assert_eq!(ptx.matches("ld.global").count(), n);
            assert_eq!(ptx.matches("trap;").count(), n.div_ceil(4));
            assert_eq!(ptx.matches("or.b32").count(), n - n.div_ceil(4));
            for (i, group) in ptx.split("trap;").take(n.div_ceil(4)).enumerate() {
                assert_eq!(group.matches("ld.global").count(), (n - 4 * i).min(4));
            }
        }
    }

    #[test]
    fn comparison_uses_and_extrema() {
        for (op, same, reversed) in [
            (Op::Lt, "min.u32", "max.u32"),
            (Op::Le, "min.u32", "max.u32"),
            (Op::Gt, "max.u32", "min.u32"),
            (Op::Ge, "max.u32", "min.u32"),
            (Op::Eq, "selp.b32", "selp.b32"),
            (Op::Ne, "selp.b32", "selp.b32"),
        ] {
            for (y, n, ins) in [(0, 1, same), (1, 0, reversed)] {
                let f = method(
                    &[U32, U32],
                    vec![Inst::Binary(op, 0, 1), Inst::Select(2, y, n)],
                    3,
                    U32,
                );
                let ptx = cuda(&f).unwrap();
                assert!(ptx.contains(&format!("{ins} %v3, %v{y}, %v{n}")));
                assert!(!ptx.contains("selp.b32 %v2"));
                assert_eq!(
                    ptx.matches("setp.").count(),
                    1 + usize::from(ins == "selp.b32")
                );
            }
        }
        let f = method(
            &[U32, U32, Bool],
            vec![Inst::Binary(Op::Lt, 0, 1), Inst::Select(3, 3, 2)],
            4,
            Bool,
        );
        let ptx = cuda(&f).unwrap();
        assert!(ptx.contains("selp.b32 %v3, 1, 0, %p;"));
        assert!(ptx.contains("selp.b32 %v4, %v3, %v2, %p;"));
        assert!(!ptx.contains("setp.eq.u32"));
    }

    #[test]
    fn product_can_have_another_consumer() {
        for (a, b) in [(3, 2), (2, 3), (3, 3)] {
            let mut f = method(
                &[U32, U32, U32],
                vec![
                    Inst::Binary(Op::Mul, 0, 1),
                    Inst::Binary(Op::Add, a, b),
                    Inst::Binary(Op::Sub, 4, 3),
                ],
                5,
                U32,
            );
            let ptx = cuda(&f).unwrap();
            assert!(ptx.contains("mul.lo.u32"));
            assert_eq!(ptx.contains("mad.lo.u32"), a != b);
            f.result = 4;
            assert_eq!(cuda(&f).unwrap().contains("mul.lo.u32"), a == b);
        }
    }

    fn simulate(f: &Function, args: &[u32], mut pred: bool) -> u32 {
        let mut live = vec![false; validate(f).unwrap().len()];
        let mut values = vec![0xdeadbeef_u32; live.len()];
        let code = schedule(f, &mut live).unwrap();
        for (i, &x) in args.iter().enumerate() {
            if live[i] || f.params[i].1 == Bool {
                values[i] = x;
            }
        }
        for i in code.into_iter().rev() {
            match i {
                P::Mov(d, x) => values[d] = x,
                P::Calc(op, d, a, b) => values[d] = op.eval(values[a], values[b]),
                P::Mad(d, a, b, c) => {
                    values[d] = values[a].wrapping_mul(values[b]).wrapping_add(values[c])
                }
                P::Extreme(low, d, a, b) => {
                    let (x, y) = (values[a], values[b]);
                    values[d] = if low { x.min(y) } else { x.max(y) };
                }
                P::Compare(op, a, b) => pred = op.eval(values[a], values[b]) == 1,
                P::Guard(a) => pred = values[a] == 1,
                P::Bit(d) => values[d] = u32::from(pred),
                P::Select(d, y, n) => values[d] = values[if pred { y } else { n }],
            }
        }
        values[f.result]
    }

    #[test]
    fn selected_values_match_checked_net() {
        let mut f = method(
            &[U32, U32, U32, Bool],
            vec![
                Inst::Binary(Op::Lt, 0, 1),
                Inst::Select(4, 1, 0),
                Inst::Binary(Op::Mul, 5, 2),
                Inst::Binary(Op::Add, 0, 6),
                Inst::Binary(Op::Ge, 7, 6),
                Inst::Binary(Op::Sub, 7, 2),
                Inst::Select(8, 9, 7),
                Inst::Select(4, 8, 3),
                Inst::Binary(Op::Xor, 11, 8),
                Inst::Select(12, 6, 10),
            ],
            13,
            U32,
        );
        for (id, ty) in validate(&f).unwrap().into_iter().enumerate() {
            f.result = id;
            f.ret = ty;
            for args in [
                [0, 0, 0, 0],
                [1, 1, 0, 1],
                [u32::MAX, 1, 3, 0],
                [7, u32::MAX, 17, 1],
            ] {
                let expected = mir::reduce(&f, &args).unwrap();
                assert_eq!(simulate(&f, &args, false), expected);
                assert_eq!(simulate(&f, &args, true), expected);
            }
        }
    }
}
