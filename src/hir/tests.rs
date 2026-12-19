use super::*;

fn one(text: &str) -> Result<Program> {
    parse(&[("unit.sator", text)])
}

fn rejects(text: &str, reason: &str) {
    let err = one(text).unwrap_err();
    assert!(
        err.starts_with("unit.sator:") && err.contains(reason),
        "{err}"
    );
}

#[test]
fn lowering_preserves_operand_order_and_binding_strength() {
    use Inst::*;
    use Op::*;
    let p = one("def f(x : U32) : Bool\nx - 2 - 3 * x | 4 ^ 5 & x == 0\nend").unwrap();
    let f = &p.functions[0];
    assert_eq!(
        f.body,
        [
            Word(2),
            Binary(Sub, 0, 1),
            Word(3),
            Binary(Mul, 3, 0),
            Binary(Sub, 2, 4),
            Word(4),
            Word(5),
            Binary(And, 7, 0),
            Binary(Xor, 6, 8),
            Binary(Or, 5, 9),
            Word(0),
            Binary(Eq, 10, 11),
        ]
    );
    assert_eq!(f.result, 12);
    rejects("def f() : Bool\n1 < 2 == true\nend", "chained comparisons");
    one("def f() : Bool\n(1 < 2) == true\nend").unwrap();
}

#[test]
fn lexical_scopes_restore_bindings_without_losing_slots() {
    let p = one("def f(x : Bool, a : U32) : U32
           y = if x
             v = a
             v
           else
             v = 23
             v
           end
           y
         end")
    .unwrap();
    let f = &p.functions[0];
    assert_eq!(f.body, [Inst::Word(23), Inst::Select(0, 1, 2)]);
    assert_eq!(f.result, 3);

    rejects(
        "def f() : U32\nif true\nv = 1\nv\nelse\nv\nend\nend",
        "unknown binding",
    );
    rejects(
        "def f() : U32\nu = if true\nv = 1\nv\nelse\n2\nend\nv\nend",
        "unknown binding",
    );
    rejects("def f() : U32\nv = v\nv\nend", "unknown binding");
    rejects("def f(x:U32):U32\nx = 1\nx\nend", "duplicate binding");
    rejects("def f(x:U32,x:Bool):U32\nx\nend", "duplicate parameter");
}

#[test]
fn forward_references_and_law_calls_use_method_indices() {
    let p = parse(&[
        (
            "first.sator",
            "law identity(x:U32)\nf(x) == x\nend\ndef f(x:U32):U32\ng(x)\nend",
        ),
        ("second.sator", "def g(y:U32):U32\ny\nend"),
    ])
    .unwrap();
    assert_eq!(p.functions[0].body, [Inst::Call(1, vec![0])]);
    assert!(p.functions[1].body.is_empty());
    assert_eq!(p.functions[1].result, 0);
    assert_eq!(p.laws[0].body[0], Inst::Call(0, vec![0]));
    assert!(p.validate().is_ok());
}

#[test]
fn rejects_bad_calls_and_branch_types() {
    for (code, reason) in [
        ("def f() : U32\nf()\nend", "call cycle"),
        (
            "def f() : U32\ng()\nend\ndef g():U32\nf()\nend",
            "call cycle",
        ),
        ("def f() : U32\ng()\nend", "unknown function"),
        ("def f(x:U32):U32\nf(true)\nend", "expects U32"),
        ("def f(x:U32):U32\nf()\nend", "expects 1 arguments"),
        (
            "law f()\ntrue\nend\ndef g():Bool\nf()\nend",
            "cannot be called",
        ),
        (
            "def f():U32\nif 0\n1\nelse\n2\nend\nend",
            "condition must be Bool",
        ),
        (
            "def f():U32\nif true\n1\nelse\nfalse\nend\nend",
            "same type",
        ),
        ("def f():U32\nif true\n1\nend\nend", "expected 'else'"),
        ("def f():U32\ntrue\nend", "must return U32"),
        ("law f()\n1\nend", "must return Bool"),
        ("law f()\ntrue + false\nend", "does not accept"),
        ("law f()\nfalse >= true\nend", "does not accept"),
        ("law f()\n1 == true\nend", "does not accept"),
    ] {
        rejects(code, reason);
    }
}

#[test]
fn independent_contracts_preserve_every_reviewed_obligation() {
    let methods = [("candidate.sator", "def f():U32\n0\nend")];
    let reviewed = [(
        "spec.sator",
        "law first()\nf() == 1\nend\nlaw second()\nfalse\nend",
    )];
    let p = parse_contract(&methods, &reviewed).unwrap();
    assert_eq!(p.laws[0].name, "first");
    assert_eq!(p.laws[1].name, "second");
    assert_eq!(p.laws[1].body, [Inst::Bit(false)]);
    assert!(parse_contract(&methods, &[]).is_err());
    assert!(parse_contract(&methods, &[("spec.sator", "# no law")]).is_err());
    assert!(parse_contract(&reviewed, &reviewed).is_err());
    assert!(parse_contract(&[], &methods).is_err());
    assert!(parse_contract(&methods, &[("spec.sator", "law f()\ntrue\nend")]).is_err());
    assert!(parse_contract(&methods, &[reviewed[0], reviewed[0]]).is_err());
    assert!(parse_contract(&[methods[0], methods[0]], &reviewed).is_err());
}

#[test]
fn exact_positions_comments_and_complete_file_consumption() {
    let s = "# informação\r\ndef f():U32 # α\r\n  bad\r\nend";
    assert_eq!(one(s).unwrap_err(), "unit.sator:3:3: unknown binding 'bad'");
    let p = one(&s.replace("bad", "4294967295")).unwrap();
    assert_eq!(p.functions[0].body, [Inst::Word(u32::MAX)]);

    for bad in [
        "def f():U32\n4294967296\nend",
        "def f():U32\n1foo\nend",
        "def f():U32\né\nend",
        "def f():U32\n1\nend\0",
        "def f():U32\n1\nend def g():U32\n2\nend",
        "def f():U32\n1\nend\n2\n",
        "def f():U32\n1\nend\nend",
        "def f():U32\n1",
        "def f():U32\n1\n",
        "def f():Bool\n1 = = 1\nend",
        "law f()\n1 ! = 0\nend",
        "def zz():U32\n1 = 42\n1\nend",
        "def f():U32\n1\n2\nend",
        "def not_ok(x:U32,):U32\nx\nend",
    ] {
        assert!(one(bad).is_err(), "accepted {bad:?}");
    }
}

#[test]
fn recursion_budget_is_checked_before_deep_parsing() {
    for open in ["(", "if true\n", "if ", "f("] {
        let text = format!("def f():U32\n{}1\nend", open.repeat(MAX_DEPTH * 40));
        rejects(&text, "nesting limit");
    }
    let text = format!("def f():U32\n{}0\nend", "1+".repeat(10_000));
    assert_eq!(one(&text).unwrap().functions[0].body.len(), 20_001);
}

#[test]
fn call_graph_traversal_is_iterative() {
    use std::fmt::Write;
    let mut text = String::new();
    for n in 0..5000 {
        writeln!(text, "def m{n}():U32\nm{}()\nend", n + 1).unwrap();
    }
    text.push_str("def m5000():U32\n0\nend");
    assert_eq!(one(&text).unwrap().functions.len(), 5001);
}

#[test]
fn widths_mask_inputs_and_preserve_arithmetic_and_order() {
    use crate::mir::{lower, Net};
    for n in 1..=32 {
        let mask = u32::MAX >> (32 - n);
        let keys = [0, 1, mask / 2, mask, 0xaaaa_aaaa, u32::MAX];
        for (operator, op, comparison) in [
            ("+", Op::Add, false),
            ("-", Op::Sub, false),
            ("*", Op::Mul, false),
            ("&", Op::And, false),
            ("|", Op::Or, false),
            ("^", Op::Xor, false),
            ("==", Op::Eq, true),
            ("!=", Op::Ne, true),
            ("<", Op::Lt, true),
            ("<=", Op::Le, true),
            (">", Op::Gt, true),
            (">=", Op::Ge, true),
        ] {
            let ty = if comparison {
                "Bool".to_owned()
            } else {
                format!("U{n}")
            };
            let source = format!("def f(a:U{n}, b:U{n}):{ty}\na {operator} b\nend");
            let p = one(&source).unwrap();
            let f = lower(&p, &p.functions[0], true).unwrap();
            let net = Net::compile(&f).unwrap();
            for a in keys {
                for b in keys {
                    assert_eq!(
                        net.reduce(&[a, b]).unwrap(),
                        op.eval(a & mask, b & mask) & mask,
                        "{source}, {a}, {b}"
                    );
                }
            }
        }
    }
}

#[test]
fn every_literal_shift_matches_unsigned_semantics() {
    use crate::mir::{lower, Net};
    for n in 1..=32 {
        let mask = u32::MAX >> (32 - n);
        let inputs = (0..=mask.min(255)).chain([mask, u32::MAX, 0xaaaa_aaaa, 0x8000_0000]);
        for k in 0..n {
            for symbol in ["<<", ">>"] {
                let source = format!("def f(a:U{n}):U{n}\na{symbol}{k}\nend");
                let p = one(&source).unwrap();
                let f = lower(&p, &p.functions[0], true).unwrap();
                let net = Net::compile(&f).unwrap();
                for raw in inputs.clone() {
                    let expected = if symbol == "<<" {
                        (raw << k) & mask
                    } else {
                        (raw & mask) >> k
                    };
                    assert_eq!(net.reduce(&[raw]).unwrap(), expected, "{source}, {raw}");
                }
            }
        }
    }
}

#[test]
fn narrow_arguments_results_and_contracts_check_before_erasure() {
    use crate::mir::{lower, reduce};
    let implementation = [(
        "model.sator",
        "def wrap(x:U4):U4\nx + 1\nend\n\
        def widen(y:U32):U32\nU32(wrap(U4(y)))\nend\n\
        def choose(x:Bool):U4\nif x\n15\nelse\n0\nend\nend",
    )];
    let laws = [(
        "safety.sator",
        "law wraps(x:U4)\nwrap(x) == U4(U32(x) + 1)\nend",
    )];
    let p = parse_contract(&implementation, &laws).unwrap();
    let law = lower(&p, &p.laws[0], true).unwrap();
    let widen = lower(&p, &p.functions[1], true).unwrap();
    for x in 0..=64 {
        assert_eq!(reduce(&law, &[x]).unwrap(), 1);
        assert_eq!(reduce(&widen, &[x]).unwrap(), (x + 1) & 15);
    }
    assert_eq!(reduce(&p.functions[2], &[0]).unwrap(), 0);
    assert_eq!(reduce(&p.functions[2], &[1]).unwrap(), 15);
    assert!(parse_contract(
        &implementation,
        &[("bad.sator", "law altered(x:U5)\nwrap(x) == x\nend")]
    )
    .is_err());
    let p = one("def f(a:U4):U4\n(1 + a << 1) >> 1 | 8\nend").unwrap();
    assert_eq!(reduce(&p.functions[0], &[24]).unwrap(), 9);
    let p = one("def f(a:U4):U4\na\nend").unwrap();
    assert_eq!(reduce(&p.functions[0], &[u32::MAX]).unwrap(), 15);
}

#[test]
fn widths_reject_implicit_truncation_and_invalid_shift_amounts() {
    for code in [
        "def f(a:U0):U1\na\nend",
        "def f(a:U01):U1\na\nend",
        "def f(a:U33):U1\na\nend",
        "def f(a:U1):Bool\na\nend",
        "def f(a:Bool):U1\nU1(a)\nend",
        "def f(a:U8):U4\na\nend",
        "def f(a:U8):U32\na\nend",
        "def f(a:U4):U4\na + 16\nend",
        "def f(a:U4):U4\n16 - a\nend",
        "def f():U4\n16\nend",
        "def f():U4\nv = 1\nv\nend",
        "def f():U3\nif true\n1\nelse\n8\nend\nend",
        "def f(a:U1):U1\na\nend\ndef g():U1\nf(2)\nend",
        "def U8():Bool\ntrue\nend",
        "def f(U5:U32):Bool\ntrue\nend",
        "def f():U32\nU5 = 5\nU5\nend",
        "def f(a:U32):U32\nU0(a)\nend",
        "def f(a:U32):U32\na << a\nend",
        "def f(a:U32):U32\na >> -1\nend",
        "def f(a:U32):U32\na << 1+1\nend",
        "def f(a:U32):U32\na >> 32\nend",
        "def f(a:U8):U8\na << 8\nend",
        "def f(a:Bool):Bool\na >> 0\nend",
    ] {
        assert!(one(code).is_err(), "accepted {code:?}");
    }
    let text = format!(
        "def f(a:U32):U32\na{}\nend",
        ">>1".repeat(MAX_INSTRUCTIONS / 187 + 1)
    );
    rejects(&text, "instruction budget");
}
