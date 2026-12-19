//! Synthetic linked functions exercise the actual compiled SATOR stage.
use super::*;
use crate::emit::wasm;

fn sample() -> Function {
    let mut body = vec![Inst::Bit(false), Inst::Bit(true)];
    for n in [
        0,
        1,
        63,
        64,
        127,
        128,
        8191,
        8192,
        0x7fffffff,
        0x80000000,
        0xffffffbf,
        0xffffffc0,
        u32::MAX,
    ] {
        body.push(Inst::Word(n));
    }
    for op in [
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
    ] {
        body.push(Inst::Binary(op, 0, 1));
    }
    body.push(Inst::Select(2, 0, 1));
    Function {
        name: "example".into(),
        params: vec![
            ("x".into(), Ty::U32),
            ("y".into(), Ty::U32),
            ("bit".into(), Ty::Bool),
        ],
        ret: Ty::U32,
        result: body.len() + 2,
        body,
    }
}

#[test]
fn every_instruction_and_signed_boundary_matches_the_reference() {
    let f = sample();
    let bytes = wasm(&f).unwrap();
    assert_eq!(compile(&f, &bytes).unwrap(), bytes);
}

#[test]
fn largest_slot_and_parameter_counts_use_multibyte_prefixes() {
    let f = Function {
        name: "a".repeat(255),
        params: (0..1000).map(|n| (format!("x{n}"), Ty::Bool)).collect(),
        ret: Ty::Bool,
        result: 49999,
        body: (1000..50000)
            .map(|id| Inst::Select(id - 1, id - 2, id - 3))
            .collect(),
    };
    let original = wasm(&f).unwrap();
    let bytes = compile(&f, &original).unwrap();
    assert!(bytes.len() > 700000);
}

#[test]
fn wrong_reference_module_prevents_publication() {
    let f = sample();
    let mut wrong = f.clone();
    *wrong.body.last_mut().unwrap() = Inst::Select(2, 1, 0);
    let err = compile(&f, &wasm(&wrong).unwrap()).unwrap_err();
    assert!(err.contains("differs from the checked module"), "{err}");
}

#[test]
fn writer_rejects_an_invalid_mir_tag() {
    let mut raw = mir(&sample()).unwrap();
    let last = raw.len() - 16;
    raw[last..last + 4].copy_from_slice(&15u32.to_le_bytes());
    let err = emit(&raw).unwrap_err();
    assert!(err.contains("SATOR backend rejected MIR"), "{err}");
}
