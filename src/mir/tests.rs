use super::*;

fn method(params: &[Ty], body: Vec<Inst>, result: Id, ret: Ty) -> Function {
    Function {
        name: "test".into(),
        params: params
            .iter()
            .enumerate()
            .map(|(i, &t)| (format!("p{i}"), t))
            .collect(),
        body,
        result,
        ret,
    }
}

fn evaluate(f: &Function, args: &[u32]) -> u32 {
    // Direct value interpretation, without net construction, fan-out, or fusion.
    let mut values = args.to_vec();
    for inst in &f.body {
        values.push(match *inst {
            Inst::Word(w) => w,
            Inst::Bit(b) => u32::from(b),
            Inst::Binary(op, x, y) => op.eval(values[x], values[y]),
            Inst::Select(c, y, n) => values[if values[c] == 1 { y } else { n }],
            Inst::Call(..) => panic!("test requires expanded code"),
        });
    }
    values[f.result]
}

#[test]
fn fan_and_switch_consume_every_wire() {
    let f = method(
        &[Ty::U32, Ty::Bool, Ty::U32, Ty::U32],
        vec![
            Inst::Binary(Op::Sub, 0, 2),
            Inst::Binary(Op::Add, 0, 0),
            Inst::Select(1, 4, 5),
            Inst::Word(99),
        ],
        6,
        Ty::U32,
    );
    let (answer, stats) = reduce_with_stats(&f, &[7, 1, 2, 42]).unwrap();
    assert_eq!(answer, 5);
    assert_eq!(
        stats,
        Stats {
            wires: 8,
            peak_live: 5,
            interactions: 10,
            copies: 2,
            erasures: 3,
            binaries: 2,
            switches: 1,
        }
    );
    let text = dump(&f).unwrap();
    assert_eq!(text.matches("copy ").count(), 2);
    assert_eq!(text.matches("erase ").count(), 2);
    assert!(text.contains("binary Sub w0 then w4"));
    assert!(text.contains("switch w3 w5 w6"));
    assert!(text.ends_with("return w7\n"));
    let net = Net::compile(&f).unwrap();
    assert_eq!(net.reduce(&[7, 0, 2, 42]), Ok(14));
    assert_eq!(net.reduce(&[1, 1, 2, 0]), Ok(u32::MAX));
    assert!(net.reduce(&[1, 2, 2, 0]).is_err());
    assert!(net.reduce(&[1, 1]).is_err());
    assert_eq!(net.reduce(&[0, 1, 0, 0]), Ok(0));
}

#[test]
fn linear_interfaces_and_disconnected_inputs() {
    let identity = method(&[Ty::Bool], Vec::new(), 0, Ty::Bool);
    let (v, s) = reduce_with_stats(&identity, &[1]).unwrap();
    assert_eq!(v, 1);
    assert_eq!(s.interactions, 0);
    let n = 100_000;
    let f = method(&[Ty::U32], vec![Inst::Binary(Op::Add, 0, 0); n], 0, Ty::U32);
    let (_, s) = reduce_with_stats(&f, &[u32::MAX]).unwrap();
    assert_eq!(s.copies, n * 2);
    assert_eq!(s.erasures, n);
    assert_eq!(s.interactions, n * 5);
    assert!(lower(&Program::default(), &f, true)
        .unwrap()
        .body
        .is_empty());
}

#[test]
fn preserve_aliases_and_shared_call_results() {
    let mut caller = method(
        &[Ty::U32, Ty::U32],
        vec![
            Inst::Call(1, vec![1, 0]),
            Inst::Call(1, vec![1, 0]),
            Inst::Call(1, vec![0, 0]),
            Inst::Binary(Op::Add, 2, 3),
            Inst::Binary(Op::Sub, 5, 4),
        ],
        6,
        Ty::U32,
    );
    caller.name = "caller".into();
    let target = method(
        &[Ty::U32, Ty::U32],
        vec![Inst::Binary(Op::Sub, 0, 1)],
        2,
        Ty::U32,
    );
    let mut p = Program {
        functions: vec![caller, target],
        laws: Vec::new(),
    };
    let expanded = lower(&p, &p.functions[0], false).unwrap();
    assert_eq!(expanded.body.len(), 4);
    assert_eq!(reduce(&expanded, &[2, 15]), Ok(26));
    let optimized = lower(&p, &p.functions[0], true).unwrap();
    assert_eq!(optimized.body.len(), 2);
    assert_eq!(reduce(&optimized, &[2, 15]), Ok(26));
    assert!(link::expand(&p, &p.functions[0], 9).is_err());
    p.functions[1].body[0] = Inst::Call(0, vec![0, 1]);
    assert!(lower(&p, &p.functions[0], true).is_err());
}

#[test]
fn deep_and_doubly_shared_calls_are_iterative() {
    let mut p = Program::default();
    for i in 0..12_000 {
        let mut f = method(
            &[Ty::U32],
            vec![
                Inst::Call(i + 1, vec![0]),
                Inst::Call(i + 1, vec![0]),
                Inst::Binary(Op::Add, 1, 2),
            ],
            3,
            Ty::U32,
        );
        f.name = format!("f{i}");
        p.functions.push(f);
    }
    p.functions.push(method(&[Ty::U32], Vec::new(), 0, Ty::U32));
    let linked = lower(&p, &p.functions[0], true).unwrap();
    assert_eq!(linked.body.len(), 12_000);
    assert_eq!(reduce(&linked, &[1]), Ok(0));
}

#[test]
fn malformed_graphs_never_reach_a_rewrite() {
    for inst in [
        Inst::Call(0, Vec::new()),
        Inst::Binary(Op::Sub, 0, 1),
        Inst::Binary(Op::And, usize::MAX, 0),
        Inst::Select(0, 0, 0),
    ] {
        let f = method(&[Ty::U32], vec![inst], 1, Ty::U32);
        assert!(Net::compile(&f).is_err());
        assert!(lower(&Program::default(), &f, true).is_err());
    }
    let missing = method(&[], Vec::new(), 0, Ty::U32);
    assert!(Net::compile(&missing).is_err());
}

#[test]
fn fusion_shortens_chains_but_respects_shared_producers() {
    for op in [Op::Add, Op::Mul, Op::And, Op::Or, Op::Xor] {
        let mut f = method(
            &[Ty::U32],
            vec![
                Inst::Word(0xffff_ff01),
                Inst::Binary(op, 1, 0),
                Inst::Word(257),
                Inst::Binary(op, 2, 3),
            ],
            4,
            Ty::U32,
        );
        for shared in [false, true] {
            if shared {
                f.body.push(Inst::Binary(Op::Sub, 2, 4));
                f.result = 5;
            }
            let plain = lower(&Program::default(), &f, false).unwrap();
            let fast = lower(&Program::default(), &f, true).unwrap();
            if !shared {
                assert_eq!(fast.body.len(), 2);
                let (_, a) = reduce_with_stats(&plain, &[42]).unwrap();
                let (_, b) = reduce_with_stats(&fast, &[42]).unwrap();
                assert!(b.interactions < a.interactions);
            }
            for x in [0, 1, 0x8000_0000, u32::MAX] {
                assert_eq!(reduce(&fast, &[x]), Ok(evaluate(&f, &[x])));
            }
        }
    }
}

#[test]
fn boolean_literals_and_word_literals_have_distinct_identities() {
    let f = method(
        &[Ty::Bool, Ty::U32],
        vec![
            Inst::Bit(true),
            Inst::Word(1),
            Inst::Binary(Op::Xor, 0, 2),
            Inst::Select(4, 3, 1),
        ],
        5,
        Ty::U32,
    );
    let fast = lower(&Program::default(), &f, true).unwrap();
    assert_eq!(reduce(&fast, &[0, 99]), Ok(1));
    assert_eq!(reduce(&fast, &[1, 99]), Ok(99));
}

#[test]
fn all_word_operations_and_choices_agree_under_reduction_and_fusion() {
    let ops = [
        Op::Add,
        Op::Sub,
        Op::Mul,
        Op::And,
        Op::Or,
        Op::Xor,
        Op::Eq,
        Op::Ne,
        Op::Lt,
        Op::Le,
        Op::Gt,
        Op::Ge,
    ];
    let mut seed = 937_841_u32;
    let mut next = || {
        seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        seed
    };
    for _ in 0..32 {
        let mut f = method(&[Ty::U32, Ty::U32, Ty::Bool], vec![], 0, Ty::U32);
        let mut words = vec![0, 1];
        let mut bits = vec![2];
        for i in 3..195 {
            let x = words[next() as usize % words.len()];
            let y = words[next() as usize % words.len()];
            let c = bits[next() as usize % bits.len()];
            let op = ops[next() as usize % ops.len()];
            let (inst, ty) = match next() % 7 {
                0 => (Inst::Word(next()), Ty::U32),
                1 => (Inst::Bit(next() % 2 == 0), Ty::Bool),
                2 => (Inst::Select(c, x, y), Ty::U32),
                3 => (Inst::Binary(Op::Xor, c, 2), Ty::Bool),
                _ => (Inst::Binary(op, x, y), op.result(Ty::U32, Ty::U32).unwrap()),
            };
            f.body.push(inst);
            match ty {
                Ty::U32 => words.push(i),
                Ty::Bool => bits.push(i),
            }
        }
        // Every producer contributes to the final reduction.
        for word in words {
            f.body.push(Inst::Binary(Op::Add, f.result, word));
            f.result = f.body.len() + 2;
        }
        for bit in bits {
            f.body.push(Inst::Select(bit, 0, 1));
            let selected = f.body.len() + 2;
            f.body.push(Inst::Binary(Op::Add, f.result, selected));
            f.result = selected + 1;
        }
        let plain = lower(&Program::default(), &f, false).unwrap();
        let fast = lower(&Program::default(), &f, true).unwrap();
        let schedule = Net::compile(&plain).unwrap();
        let fused = Net::compile(&fast).unwrap();
        let linear = schedule.prepare().unwrap();
        let compact = fused.prepare().unwrap();
        let mut worker = compact.worker().unwrap();
        let mut scratch = vec![u32::MAX; linear.words()];
        for i in 0..12 {
            let args = [next(), next(), i % 2];
            let expected = evaluate(&f, &args);
            assert_eq!(schedule.reduce(&args), Ok(expected));
            assert_eq!(fused.reduce(&args), Ok(expected));
            assert_eq!(linear.reduce_into(&args, &mut scratch), Ok(expected));
            assert_eq!(worker.reduce(&args), Ok(expected));
        }
    }
}

#[test]
fn candidate_and_contract_share_checked_lowering() {
    let program = crate::hir::parse_contract(
        &[("a.sator", "def twice(x : U32) : U32\n x + x\nend\n")],
        &[("b.sator", "law double(a : U32)\n twice(a) == a * 2\nend\n")],
    )
    .unwrap();
    for optimize in [false, true] {
        let law = lower(&program, &program.laws[0], optimize).unwrap();
        let net = Net::compile(&law).unwrap();
        for x in [0, 1, 18, 0x8000_0000, u32::MAX] {
            assert_eq!(net.reduce(&[x]), Ok(1));
        }
    }
}

#[test]
fn compact_schedule_reuses_inputs_after_the_final_leaf() {
    let mut f = method(&[Ty::U32], vec![], 0, Ty::U32);
    for i in 0..128 {
        f.body.push(Inst::Binary(Op::Add, i, i));
        f.result = i + 1;
    }
    let plan = Net::compile(&f).unwrap().prepare().unwrap();
    assert_eq!(plan.words(), 1);
    let mut scratch = [u32::MAX, 0xdeadbeef];
    for n in [0, 1, 35, u32::MAX] {
        assert_eq!(plan.reduce_into(&[n], &mut scratch), Ok(evaluate(&f, &[n])));
        assert_eq!(scratch[1], 0xdeadbeef);
    }
    assert!(plan.reduce_into(&[1], &mut []).is_err());
}

#[test]
fn repeated_reductions_never_read_previous_frame_values() {
    let f = method(
        &[Ty::U32, Ty::U32, Ty::Bool],
        vec![
            Inst::Binary(Op::Sub, 0, 1),
            Inst::Select(2, 3, 0),
            Inst::Word(42),
        ],
        4,
        Ty::U32,
    );
    let p = Net::compile(&f).unwrap().prepare().unwrap();
    let mut worker = p.worker().unwrap();
    let mut inputs = vec![];
    let mut expected = vec![];
    for i in 0..317u32 {
        let row = [!i, i.wrapping_mul(77), i % 2];
        inputs.extend_from_slice(&row);
        expected.push(evaluate(&f, &row));
        assert_eq!(worker.reduce(&row), Ok(evaluate(&f, &row)));
    }
    assert!(worker.reduce(&[0, 0, 15]).is_err());
    assert_eq!(worker.reduce(&[0, 9, 1]), Ok(0u32.wrapping_sub(9)));
    for n in [1, 2, 3, 8, 127] {
        assert_eq!(
            p.reduce_batch(&inputs, 317, n, 1 << 16),
            Ok(expected.clone())
        );
        assert_eq!(
            p.reduce_batch(&inputs, 317, n, (317 + n * p.words()) * 4),
            Ok(expected.clone())
        );
    }
    assert!(p.reduce_batch(&inputs, 316, 1, 1 << 16).is_err());
    assert!(p.reduce_batch(&inputs, 317, 0, 1 << 16).is_err());
    assert!(p
        .reduce_batch(&inputs, 317, 1, (317 + p.words()) * 4 - 1)
        .is_err());
    assert_eq!(
        p.reduce_batch(&inputs, 317, 1, (317 + p.words()) * 4),
        Ok(expected)
    );
    assert!(p.reduce_batch(&[], usize::MAX, 1, usize::MAX).is_err());
    inputs[317 * 3 - 1] = 2;
    assert!(p.reduce_batch(&inputs, 317, 3, 1 << 16).is_err());
}

#[test]
fn nullary_and_empty_batches_need_no_fake_inputs() {
    let f = method(&[], vec![Inst::Word(9)], 0, Ty::U32);
    let p = Net::compile(&f).unwrap().prepare().unwrap();
    assert_eq!(p.reduce_batch(&[], 0, 1, 0), Ok(vec![]));
    assert_eq!(p.reduce_batch(&[], 75, 3, 4096), Ok(vec![9; 75]));
    assert!(p.reduce_batch(&[], usize::MAX, 1, usize::MAX).is_err());
}

#[test]
fn bit_inference_removes_only_unobserved_branches() {
    for merge in [Op::Or, Op::Xor] {
        let mut f = method(
            &[Ty::U32, Ty::Bool],
            vec![
                Inst::Word(7),
                Inst::Binary(Op::And, 0, 2),
                Inst::Word(16),
                Inst::Word(32),
                Inst::Select(1, 4, 5),
                Inst::Binary(merge, 6, 3),
                Inst::Binary(Op::And, 7, 2),
                Inst::Binary(Op::Add, 8, 7),
            ],
            8,
            Ty::U32,
        );
        let lower_method =
            |f: &Function, optimize| lower(&Program::default(), f, optimize).unwrap();
        let plain = lower_method(&f, false);
        assert_eq!(plain.body, f.body);
        let compact = lower_method(&f, true);
        assert_eq!(compact.body.len(), 2);
        assert!(reduce(&compact, &[0, 2]).is_err());
        f.result = 9;
        let shared = lower_method(&f, true);
        for raw in [0, 1, 7, 8, 31, 0x8000_0001, u32::MAX] {
            for guard in [0, 1] {
                let row = [raw, guard];
                assert_eq!(reduce(&compact, &row).unwrap(), raw & 7);
                assert_eq!(reduce(&shared, &row).unwrap(), evaluate(&f, &row));
            }
        }
    }
}

#[test]
fn ranges_are_unsigned_and_conservative_across_wraparound() {
    for op in [Op::Lt, Op::Le, Op::Gt, Op::Ge, Op::Eq, Op::Ne] {
        for (x, y) in [(1, 3), (3, 1)] {
            let c = if matches!(op, Op::Eq | Op::Ne) { 2 } else { 16 };
            let f = method(
                &[Ty::U32],
                vec![
                    Inst::Word(c),
                    Inst::Word(13),
                    Inst::Binary(Op::And, 0, 2),
                    Inst::Binary(op, x, y),
                ],
                4,
                Ty::Bool,
            );
            let fast = lower(&Program::default(), &f, true).unwrap();
            assert!(matches!(fast.body.as_slice(), [Inst::Bit(_)]));
            for raw in 0..32 {
                assert_eq!(reduce(&fast, &[raw]).unwrap(), evaluate(&f, &[raw]));
            }
        }
    }
    for op in [Op::Add, Op::Sub, Op::Mul] {
        let f = method(
            &[Ty::U32, Ty::U32],
            vec![
                Inst::Word(7),
                Inst::Binary(Op::And, 0, 2),
                Inst::Binary(Op::And, 1, 2),
                Inst::Binary(op, 3, 4),
                Inst::Binary(Op::And, 5, 2),
            ],
            6,
            Ty::U32,
        );
        let fast = lower(&Program::default(), &f, true).unwrap();
        for x in 0..8 {
            for y in 0..8 {
                assert_eq!(reduce(&fast, &[x, y]).unwrap(), op.eval(x, y) & 7);
            }
        }
    }
}
