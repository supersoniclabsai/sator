//! Inclusive and strict bounds for unsigned comparisons, in either order.
use sator::{
    hir,
    ir::{Function, Inst, Op, Program, Ty},
    mir, prove,
};

fn parse(src: &str) -> Program {
    hir::parse(&[("bound.sator", src)]).unwrap()
}

fn schedules(p: &Program, name: &str) -> [Function; 2] {
    let source = p.function(name).unwrap();
    [false, true].map(|opt| mir::lower(p, source, opt).unwrap())
}

#[test]
fn exact_bounds_and_neighbours_in_either_order() {
    for mask in [0, 1, 255, 345, 0xffff, 0x8000_0000, u32::MAX] {
        for c in [mask.wrapping_sub(1), mask, mask.wrapping_add(1)] {
            for transform in [Op::And, Op::Or] {
                for op in [Op::Lt, Op::Le, Op::Gt, Op::Ge, Op::Eq, Op::Ne] {
                    for reverse in [false, true] {
                        let (x, y) = if reverse { (3, 2) } else { (2, 3) };
                        let f = Function {
                            name: "comparison".into(),
                            params: vec![("x".into(), Ty::U32)],
                            ret: Ty::Bool,
                            body: vec![
                                Inst::Word(mask),
                                Inst::Binary(transform, 0, 1),
                                Inst::Word(c),
                                Inst::Binary(op, x, y),
                            ],
                            result: 4,
                        };
                        let p = Program::default();
                        assert_eq!(mir::lower(&p, &f, false).unwrap(), f);
                        let fused = mir::lower(&p, &f, true).unwrap();
                        assert_eq!(fused.ret, Ty::Bool);
                        let expected = |raw| {
                            let v = transform.eval(raw, mask);
                            if reverse {
                                op.eval(c, v)
                            } else {
                                op.eval(v, c)
                            }
                        };
                        if !matches!(op, Op::Eq | Op::Ne) && expected(0) == expected(!0) {
                            // Both endpoints are attainable. Every ordered comparison
                            // with a fixed literal is monotone in its variable.
                            assert_eq!(fused.body, [Inst::Bit(expected(0) == 1)]);
                        }
                        let net = mir::Net::compile(&fused).unwrap();
                        for raw in [0, 1, mask, !mask, c, 0x5555_5555, u32::MAX] {
                            assert_eq!(net.reduce(&[raw]), Ok(expected(raw)), "{f:?}");
                        }
                    }
                }
            }
        }
    }
}

const RELATIONS: &str = r#"def touching(x : U32, y : U32) : Bool
  (x & 65535) < (y | 65535)
end
def touching_le(x : U32, y : U32) : Bool
  (x & 65535) <= (y | 65535)
end
def separated(x : U32, y : U32) : Bool
  (y | 65536) > (x & 65535)
end
def incompatible(x : U32, y : U32) : Bool
  (x & 2063) == (y | 1024)
end
def overlapping(x : U32, y : U32) : Bool
  (x & 3087) == (y | 1024)
end
def covered(x : U32) : U32
  (x & 345) | 509
end
def uncovered(x : U32) : U32
  510 | (x & 345)
end
def choose(x : U32, y : U32, b : Bool) : U32
  k = if b
    x & 61439
  else
    y & 65535
  end
  if k <= 65535
    y
  else
    x
  end
end
"#;

const LAWS: &str = r#"law edges(x : U32)
  (x >= 0) & (4294967295 >= x) & ((x & 255) <= 255) & ((255 < (x & 255)) == false)
end
law symmetric(x : U32, y : U32)
  touching_le(x, y) & separated(x, y) & (incompatible(x, y) == false)
end
law mask_cover(x : U32)
  (covered(x) == 509) & (x >= 0)
end
law product(x : U8, y : U8)
  U32(x) * U32(y) <= 65535
end
law chosen(x : U32, y : U32, b : Bool)
  choose(x, y, b) == y
end
"#;

#[test]
fn overlapping_intervals_and_typed_results() {
    let p = parse(RELATIONS);
    for (name, expected) in [
        ("touching_le", Inst::Bit(true)),
        ("separated", Inst::Bit(true)),
        ("incompatible", Inst::Bit(false)),
        ("covered", Inst::Word(509)),
    ] {
        assert_eq!(schedules(&p, name)[1].body, [expected]);
    }
    for f in schedules(&p, "touching") {
        assert_eq!(mir::reduce(&f, &[65535, 0]), Ok(0));
        assert_eq!(mir::reduce(&f, &[65534, 0]), Ok(1));
    }
    for f in schedules(&p, "overlapping") {
        assert_eq!(mir::reduce(&f, &[1024, 0]), Ok(1));
        assert_eq!(mir::reduce(&f, &[0, 0]), Ok(0));
    }
    for f in schedules(&p, "uncovered") {
        assert_eq!(mir::reduce(&f, &[0]), Ok(510));
        assert_eq!(mir::reduce(&f, &[1]), Ok(511));
    }
    let [plain, fast] = schedules(&p, "choose");
    assert!(fast.body.is_empty());
    assert_eq!(fast.result, 1);
    for f in [plain, fast] {
        assert_eq!(mir::reduce(&f, &[!0, 5, 1]), Ok(5));
        assert_eq!(mir::reduce(&f, &[0, !0, 0]), Ok(!0));
        assert!(mir::reduce(&f, &[0, 0, 2]).is_err());
    }
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn symbolic_certificate_checks_both_schedules_and_rejects_strict_substitution() {
    let p = hir::parse_contract(&[("cases.sator", RELATIONS)], &[("laws.sator", LAWS)]).unwrap();
    let laws = prove::obligations(&p).unwrap();
    assert!(!laws.script().contains("TruthTable"));
    laws.verify().unwrap();

    let [plain, fast] = schedules(&p, "choose");
    for (f, optimize) in [(plain, false), (fast, true)] {
        let proof = prove::backends_with_registers(&p, &f, optimize)
            .unwrap()
            .proof;
        assert!(!proof.script().contains("TruthTable"));
        assert_eq!(
            proof
                .script()
                .contains("open scoped Sator.ArithmeticRewrite"),
            optimize
        );
        proof.verify().unwrap();
    }

    // A shared endpoint witnesses why the strict predicate cannot replace <=.
    let wrong = parse(&RELATIONS.replace("k <= 65535", "k < 65535"));
    let [_, altered] = schedules(&wrong, "choose");
    assert_eq!(mir::reduce(&altered, &[0, 65535, 0]), Ok(0));
    let failure = prove::backends(&p, &altered)
        .unwrap()
        .proof
        .verify()
        .unwrap_err();
    assert!(
        failure.contains("unproved obligations") && failure.contains("grind"),
        "{failure}"
    );
}
