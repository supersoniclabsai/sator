//! Check arithmetic mask inference on raw ABI words with arbitrary high bits.
use sator::{
    hir,
    ir::{Function, Inst, Op, Program},
    mir, prove,
};

fn parse(src: &str) -> Program {
    hir::parse(&[("arithmetic.sator", src)]).unwrap()
}

fn schedules(p: &Program, name: &str) -> [Function; 2] {
    let source = p.function(name).unwrap();
    [false, true].map(|opt| mir::lower(p, source, opt).unwrap())
}

#[test]
fn every_width_keeps_carries_and_wraps_only_at_the_result_width() {
    const WORDS: [u32; 8] = [0, 1, 2, 3, 0x8000_0000, 0x5a5a_5a5a, !1, !0];
    for width in 1..=32 {
        let input = u32::MAX >> (32 - width);
        for (symbol, op, full) in [
            ("+", Op::Add, width + 1),
            ("-", Op::Sub, width + 1),
            ("*", Op::Mul, width * 2),
        ] {
            for out in [width, full.min(32)] {
                let p = parse(&format!(
                    "def f(x : U{width}, y : U{width}) : U{out}\n  U{out}(x) {symbol} U{out}(y)\nend"
                ));
                let [plain, fast] = schedules(&p, "f");
                assert_eq!(plain.body, p.functions[0].body);
                let output = u32::MAX >> (32 - out);
                if out == full && out < 32 && op != Op::Sub {
                    assert!(
                        matches!(fast.body.last(), Some(Inst::Binary(last, ..)) if *last == op)
                    );
                }
                for f in [plain, fast] {
                    let net = mir::Net::compile(&f).unwrap();
                    for x in WORDS {
                        for y in WORDS {
                            let a = x & input;
                            let b = y & input;
                            let exact = match op {
                                Op::Add => a.wrapping_add(b),
                                Op::Sub => a.wrapping_sub(b),
                                Op::Mul => a.wrapping_mul(b),
                                _ => unreachable!(),
                            };
                            assert_eq!(
                                net.reduce(&[x, y]),
                                Ok(exact & output),
                                "{width} {op:?} {out}"
                            );
                        }
                    }
                }
            }
        }
    }
}

const SPARSE: &str = r#"def holes(x : U32, y : U32) : U32
  ((x & 16843009) * (y & 8)) & 134744072
end
def zero(x : U32, y : U32) : U32
  ((x & 4294901760) * (y & 4294901760)) & 4294967295
end
def mix(x : U32, y : U32) : U32
  ((x & 2863311530) + (y & 286331153)) & 1145324612
end
def low(x : U32, y : U32) : U32
  ((x & 65520) - (y & 240)) & 15
end
def survives(x : U32, y : U32) : U32
  ((x & 4294967294) * (y & 4294967294)) & 2147483644
end
def conditional(x : U32, y : U32, c : Bool) : U32
  z = if c
    x & 65535
  else
    y & 65535
  end
  t = z * 65536
  (t & 65535) + t
end
"#;

#[test]
fn sparse_bits_multiples_and_shared_values() {
    let p = parse(SPARSE);
    for f in &p.functions {
        let [plain, fast] = schedules(&p, &f.name);
        match f.name.as_str() {
            "zero" | "mix" | "low" => assert_eq!(fast.body, [Inst::Word(0)]),
            "holes" | "conditional" => {
                assert!(matches!(fast.body.last(), Some(Inst::Binary(Op::Mul, ..))))
            }
            _ => assert!(matches!(fast.body.last(), Some(Inst::Binary(Op::And, ..)))),
        }
        let [a, b] = [&plain, &fast].map(|s| mir::Net::compile(s).unwrap());
        if f.params.len() == 3 {
            assert!(b.reduce(&[0, 0, 2]).is_err());
        }
        let mut n = 431u32;
        for i in 0..128 {
            n = n.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            let row = [n, !n.rotate_left(i), i & 1];
            let args = &row[..f.params.len()];
            assert_eq!(a.reduce(args).unwrap(), b.reduce(args).unwrap());
        }
    }
}

const PRODUCTS: &str = r#"def dot(x : U8, y : U8, z : U8, w : U8) : U17
  U17(x) * U17(y) + U17(z) * U17(w)
end
law widened(x : U8, y : U8, z : U8, w : U8)
  U32(dot(x, y, z, w)) == U32(x) * U32(y) + U32(z) * U32(w)
end
law product_bound(x : U8, y : U8)
  U32(x) * U32(y) < 65536
end
"#;

#[test]
fn nested_products_retain_inputs_and_drop_only_redundant_masks() {
    let p = parse(PRODUCTS);
    let [plain, fast] = schedules(&p, "dot");
    assert!(plain.body.len() > fast.body.len());
    let ands = fast
        .body
        .iter()
        .filter(|i| matches!(i, Inst::Binary(Op::And, ..)))
        .count();
    assert_eq!(ands, 4);
    for f in [plain, fast] {
        assert_eq!(mir::reduce(&f, &[!0; 4]), Ok(130_050));
        assert_eq!(mir::reduce(&f, &[!255, !0, !1, !3]), Ok(254 * 252));
    }
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn symbolic_proof_checks_fusion_and_rejects_a_lost_carry() {
    let p = parse(PRODUCTS);
    prove::obligations(&p).unwrap().verify().unwrap();
    let [_, fast] = schedules(&p, "dot");
    prove::backends(&p, &fast).unwrap().proof.verify().unwrap();

    let wrong = parse(&PRODUCTS.replace("U17", "U16"));
    assert_eq!(
        mir::reduce(&schedules(&wrong, "dot")[1], &[255; 4]),
        Ok(64_514)
    );
    let failure = prove::obligations(&wrong).unwrap().verify().unwrap_err();
    assert!(failure.contains("unproved obligations"), "{failure}");
}
