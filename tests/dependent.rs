mod support;
use sator::kernel;
use support::{Scratch, SATOR};

const PROGRAM: &str = include_str!("../examples/vector.sator");

fn rejects(src: &str, reason: &str) {
    let e = kernel::parse(&[("invalid.sator", src)]).unwrap_err();
    assert!(e.contains(reason), "{e}");
}

#[test]
fn proven_loop_and_worker_indices() {
    let m = kernel::parse(&[("vector.sator", PROGRAM)]).unwrap();
    assert!(m.ptx("main").unwrap().contains("cvt.rzi.u32.f64"));
    let dir = Scratch::new("finite");
    dir.file("vector.sator", PROGRAM);
    assert_eq!(dir.run(SATOR, &["run", "vector.sator"], true), b"8390656\n");
}

#[test]
fn reject_bad_indices_mutated_bounds_and_wrong_shapes() {
    for (old, new, why) in [
        ("a[i] =", "a[n] =", "vector index"),
        ("i in 0...n", "i in 0...n + 1", "vector index"),
        ("buffer(n,", "buffer(5,", "vector length"),
        ("par_sum(n,", "par_sum(4097,", "index in range"),
        ("Fin(n)", "Fin(k)", "unrefined U32"),
        ("i: Fin(n)", "i: U32", "vector index"),
        ("return word", "i = n\n  return word", "cannot be rebound"),
        ("fill(n, data)", "n = n + 1\n fill(n, data)", "stable size"),
        (
            "fill(n, data)",
            "other = buffer(2, 0.0f64)\n swap(data,other)\n fill(n,data)",
            "vector length",
        ),
        ("return word(a[i])", "return word(a[i+1])", "vector index"),
    ] {
        let src = PROGRAM.replace(old, new);
        assert_ne!(src, PROGRAM);
        rejects(&src, why);
    }
}

#[test]
fn command_line_checks_dynamic_bounds_before_invocation() {
    let src = "kernel def main(n:U32,i:Fin(n)):Fin(n)\nreturn i\nend";
    let dir = Scratch::new("bounded-entry");
    dir.file("main.sator", src);
    dir.run(SATOR, &["build", "main.sator", "-o", "index"], true);
    assert_eq!(dir.run("./index", &["7", "6"], true), b"6\n");
    for pair in [["0", "0"], ["7", "7"], ["1", "4294967295"]] {
        dir.run("./index", &pair, false);
    }
    rejects(&src.replace("return i", "return n"), "result bound");
}

#[test]
fn dependent_return_substitution_and_fixed_dimensions() {
    let src = "kernel def alloc(n:U32):Vec(U32,n)\nreturn buffer(n,7)\nend
kernel def pick(a:Vec(U32,4),i:Fin(4)):U32\nreturn a[i]\nend
kernel def main():U32\na=alloc(4)\nreturn pick(a,3)\nend";
    kernel::parse(&[("alloc.sator", src)]).unwrap();
    rejects(&src.replace("alloc(4)", "alloc(3)"), "vector length");
    rejects(&src.replace("pick(a,3)", "pick(a,4)"), "index in range");
    rejects(&src.replace("buffer(n,7)", "buffer(0,7)"), "result bound");
}
