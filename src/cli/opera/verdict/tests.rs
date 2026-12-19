//! Synthetic translations exercise the publication boundary directly.
use super::{check_build, tenet, Options};
use crate::{hir, mir};

#[test]
#[ignore = "requires Lean 4.36.0"]
fn independent_build_rejects_wrong_source_and_corrupted_output_buffer() {
    let opts = Options {
        entry: "main".into(),
        verified: true,
        ..Options::default()
    };
    let source = [("main.sator", "def main(x: U32): U32\n x + 1\nend\n")];
    let other = [("main.sator", "def main(x: U32): U32\n x - 1\nend\n")];
    let law = "law changes(x: U32)\n main(x) != x\nend\n";
    let contracts = [("spec.sator".to_owned(), law.to_owned())];
    let p = hir::parse_contract(&source, &[("spec.sator", law)]).unwrap();
    let f = mir::lower(&p, p.function("main").unwrap(), true).unwrap();
    let mut outputs = tenet::backends_with_registers(&p, &f, true).unwrap();
    check_build(&opts, &source, &contracts, &p, &f, &outputs).unwrap();
    let err = check_build(&opts, &other, &contracts, &p, &f, &outputs).unwrap_err();
    assert!(err.contains("binding mismatch"), "{err}");
    // Only the in-memory bytes destined for publication change. Re-emitting
    // from the same MIR would hide this corruption.
    outputs.wasm[0] ^= 1;
    let err = check_build(&opts, &source, &contracts, &p, &f, &outputs).unwrap_err();
    assert!(err.contains("artifact mismatch"), "{err}");
}
