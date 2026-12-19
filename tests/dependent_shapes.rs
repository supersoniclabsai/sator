mod support;

use sator::kernel;
use std::{fs, process::Command};
use support::{Scratch, SATOR};

const TENET: &str = env!("CARGO_BIN_EXE_tenet");
const MATRIX: &str = include_str!("../examples/matrix_index.sator");
const PAIR: &str = include_str!("../examples/finite_pair.sator");
const JOIN: &str = r#"
kernel def join(m: U32, n: U32, x: Vec(U32, m), y: Vec(U32, n)): Vec(U32, m + n)
  z = buffer(n + m, 0)
  for i in 0...m
    z[i] = x[i]
  end
  for j in 0...n
    z[m + j] = y[j]
  end
  return z
end
kernel def read(i:Fin(m + n), a:Vec(U32, m + n), m:U32, n:U32):U32
  return a[i]
end
kernel def main(m:U32, n:U32):U32
  a = buffer(m,10)
  b = buffer(n,20)
  out = join(m, n, a, b)
  return par_sum(len(out),read,out,m,n)
end"#;
const CONSTANTS: &str = r#"
kernel def concat(a:Vec(U32,10+100),i:Fin(100)):U32
 return a[i+10]
end
kernel def matrix(r:Fin(10),c:Fin(100),a:Vec(U32,10*100)):U32
 return a[r*100+c]
end
kernel def main():U32
 a=buffer(110,7)
 b=buffer(1000,8)
 return concat(a,99)+matrix(9,99,b)
end"#;
const LATE: &str = r#"
kernel def shape(n:U32):Fin(n+2)
  return 0 % (n+2)
end
kernel def make(k:U32):Vec(U32,k)
  return buffer(k,0)
end
kernel def main(n:U32,i:Fin(n)):U32
  a = make(n+2)
  dst = buffer(1,0)
  dst[shape(n)] = a[i]
  return 0
end"#;
const SIBLINGS: &str = r#"
kernel def make(k:U32):Vec(U32,k)
  return buffer(k,0)
end
kernel def f(depth:U32,x:U32,n:U32,i:Fin(n),offset:U32):Fin(x+2)
  if depth == 0
    return offset % (x+2)
  end
  a = make(n+2)
  pair = f(depth-1,n,n,i,0) + f(depth-1,n,n,i,a[i])
  return pair % (x+2)
end
kernel def main(n:U32,i:Fin(n)):U32
  return f(1,0,n,i,0)
end"#;
const ROWS: &str = r#"
kernel def row(i:U32, width:U32):Vec(U32,width)
  return buffer(width,100+i)
end
kernel def element(width:U32, data:Vec(U32,width), col:Fin(width)):U32
  return data[col]
end
kernel def main(rows:U32, width:U32, r:U32, c:U32):U32
  m = par_map(rows,row,width)
  if r < rows && c < width
    m[r][c] = 50
    return element(width,m[r],c) + m[r][c]
  end
  return 0
end"#;

fn parse(s: &str) -> kernel::Module {
    kernel::parse(&[("source.sator", s)]).unwrap_or_else(|err| panic!("{err}\n{s}"))
}

fn reject(s: &str, why: &str) {
    let err = kernel::parse(&[("invalid.sator", s)]).unwrap_err();
    assert!(err.contains(why), "{err}\n{s}");
}

fn build(tag: &str, src: &str) -> Scratch {
    let dir = Scratch::new(tag);
    dir.file("main.sator", src);
    dir.run(SATOR, &["build", "main.sator", "-o", "app"], true);
    dir
}

#[test]
fn static_and_dynamic_shapes_preserve_every_matrix_address() {
    let dir = build("matrix-index", MATRIX);
    for row in 0..5 {
        for col in 0..9 {
            let expected = if row < 4 && col < 8 {
                row * 8 + col - 20
            } else {
                0
            };
            assert_eq!(
                dir.run(
                    "./app",
                    &["4", "8", &row.to_string(), &col.to_string()],
                    true
                ),
                format!("{expected}\n").as_bytes()
            );
        }
    }
    assert_eq!(dir.run("./app", &["0", "2", "0", "0"], true), b"0\n");
    assert!(dir
        .run("./app", &["65536", "65536", "0", "0"], false)
        .is_empty());
    for (old, bad, why) in [
        (
            "width * rows, pixel",
            "width * width, pixel",
            "index in range",
        ),
        ("r * width + c", "r * rows + c", "vector index"),
        ("r * width + c", "r * width + c + 1", "vector index"),
        ("row < rows", "row <= rows", "index in range"),
        ("row, column)", "column, row)", "index in range"),
        ("width, data, row", "rows, data, row", "vector length"),
    ] {
        let s = MATRIX.replace(old, bad);
        assert_ne!(s, MATRIX);
        reject(&s, why);
    }
    parse(&MATRIX.replace("r * width + c", "c + width * r"));
    assert_eq!(
        build("constant-size", CONSTANTS).run("./app", &[], true),
        b"15\n"
    );
    for (old, new) in [
        ("Fin(10)", "Fin(11)"),
        ("10*100", "999"),
        ("10+100", "109"),
        ("r*100+c", "r*99+c"),
    ] {
        reject(&CONSTANTS.replace(old, new), "vector index");
    }
}

#[test]
fn vector_concatenation_checks_both_parts_and_the_exact_result() {
    let dir = build("indexed-join", JOIN);
    for (m, n) in [(0, 0), (0, 7), (11, 0), (7, 11), (257, 515), (4099, 65537)] {
        let expected = 10 * m + 20 * n;
        assert_eq!(
            dir.run("./app", &[&m.to_string(), &n.to_string()], true),
            format!("{expected}\n").as_bytes()
        );
    }
    reject(
        &JOIN.replace("buffer(n + m, 0)", "buffer(m + n + 1, 0)"),
        "result bound",
    );
    reject(&JOIN.replace("z[m + j]", "z[n + j]"), "vector index");
    reject(&JOIN.replace("0...n", "0...n+1"), "vector index");
    reject(
        &JOIN.replace("len(out),read", "m+n+1,read"),
        "index in range",
    );
    parse(&JOIN.replace("z[m + j]", "z[j + m]"));
}

#[test]
fn check_construction_of_a_returned_buffer_across_branches() {
    let method = r#"
kernel def build(n:U32,i:U32):Vec(U32,n)
  a = buffer(n,0)
  if i < n
    a[i] = 9
    return a
  end
  return buffer(n,1)
end"#;
    parse(method);
    for edit in ["a[n] = 9", "a[i] = a[n]", "a[i + 1] = 0"] {
        reject(&method.replace("a[i] = 9", edit), "vector index");
    }
    reject(
        &method.replace("if i < n", "a[i] = 0\n  if i < n"),
        "vector index",
    );
    for edit in ["a = buffer(n,1)", "b = buffer(n,1)\n    swap(a,b)"] {
        reject(&method.replace("a[i] = 9", edit), "cannot be rebound");
    }

    // The scratch buffer in the other scope has no dependent contract.
    let siblings = r#"
kernel def build(n:U32,i:U32):Vec(U32,n)
  if i < n
    t = buffer(n,0)
    t[i] = 1
    return t
  else
    t = buffer(1,2)
    t = buffer(2,3)
    return buffer(n,t[0])
  end
end"#;
    parse(siblings);
    reject(&siblings.replace("t[i]", "t[n]"), "vector index");
}

#[test]
fn a_map_of_indexed_results_keeps_the_inner_width() {
    let dir = build("indexed-rows", ROWS);
    assert_eq!(dir.run("./app", &["5", "8", "4", "7"], true), b"100\n");
    assert_eq!(dir.run("./app", &["0", "7", "0", "5"], true), b"0\n");
    assert_eq!(dir.run("./app", &["4", "0", "3", "0"], true), b"0\n");
    for bad in ["m[r][width]", "m[r][c+1]", "m[0][r]"] {
        reject(&ROWS.replace("m[r][c]", bad), "vector index");
    }
    reject(
        &ROWS.replace(
            "Vec(U32,width)\n  return buffer(width",
            "Vec(U32,i)\n  return buffer(i",
        ),
        "uniform row length",
    );
    reject(
        &ROWS.replace("if r < rows", "m = par_map(rows,row,width)\n  if r < rows"),
        "cannot be rebound",
    );
    let plain = ROWS.replace("width:U32):Vec(U32,width)", "width:U32):Array(U32)");
    reject(&plain, "vector length");
}

#[test]
fn dependent_witness_and_length_substitution() {
    let dir = build("finite-cursor", PAIR);
    for (n, i, expected) in [("7", "23", "2\n"), ("0", "0", "0\n"), ("1", "10", "0\n")] {
        assert_eq!(dir.run("./app", &[n, i], true), expected.as_bytes());
    }
    let src="def get(xs:Array(I32),i:Fin(len(xs))):I32\n xs[i]\nend
def main(n:U32,i:U32):I32\n xs=buffer(n, -12_i32)\n if i < len(xs)\n  get(xs,i)\n else\n  0\n end\nend";
    let dir = build("array-size-argument", src);
    assert_eq!(dir.run("./app", &["3", "2"], true), b"-12\n");
    assert_eq!(dir.run("./app", &["3", "3"], true), b"0\n");
    reject(
        &src.replace("i < len(xs)", "i < len(xs)+1"),
        "index in range",
    );
}

#[test]
fn no_inference_from_wrapping_words_or_unrelated_checks() {
    let methods = "kernel def image(n:U32,w:U32):Vec(U32,n*w)\n return buffer(n*w,7)\nend
kernel def main(n:U32,w:U32,r:Fin(n),c:Fin(w)):U32
  a=image(n,w)
  return a[r*w+c]
end";
    parse(methods);
    let unchecked = methods
        .replace("n:U32,w:U32):Vec(U32,n*w)", "k:U32):Vec(U32,k)")
        .replace("buffer(n*w,7)", "buffer(k,7)")
        .replace("image(n,w)", "image(n*w)");
    reject(&unchecked, "vector index");
    let inactive = unchecked.replace(
        "kernel def main",
        "kernel def test(i:U32,n:U32,w:U32):Fin(n*w)\n return i%(n*w)\nend\nkernel def main",
    );
    for prefix in [
        "if false\n    ignored=test(3,n,w)\n  end",
        "empty=par_map(0,test,n,w)",
        "v=select(false,test(3,n,w),0)",
    ] {
        reject(
            &inactive.replace("a=image", &format!("{prefix}\n  a=image")),
            "vector index",
        );
    }
}

#[test]
fn assignment_cannot_borrow_evidence_from_a_later_index() {
    // With n = U32::MAX, n + 2 as a data word is one. A destination
    // check of the exact sum would come too late to justify a[1].
    reject(LATE, "vector index");
    let first = LATE.replace("dst[shape(n)] = a[i]", "a[i] = shape(n)");
    let dir = build("checked-value-first", &first);
    assert_eq!(dir.run("./app", &["6", "5"], true), b"0\n");
    let out = Command::new(dir.0.join("app"))
        .args(["4294967295", "1"])
        .output()
        .unwrap();
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("dimension overflow"));
    parse(&LATE.replace("dst[shape(n)]", "k = shape(n)\n  dst[k]"));
}

#[test]
fn both_recursive_siblings_need_independent_bounds() {
    for op in [
        "f(depth-1,n,n,i,0) + f(depth-1,n,n,i,a[i])",
        "f(depth-1,n,n,i,a[i]) + f(depth-1,n,n,i,0)",
        "max(f(depth-1,n,n,i,0),f(depth-1,n,n,i,a[i]))",
        "min(f(depth-1,n,n,i,a[i]),f(depth-1,n,n,i,0))",
    ] {
        let source = SIBLINGS.replace("f(depth-1,n,n,i,0) + f(depth-1,n,n,i,a[i])", op);
        reject(&source, "vector index");
        let safe = source.replace("pair = ", "prior = f(0,n,n,i,0)\n  pair = ");
        assert!(parse(&safe).rust("main").unwrap().contains("fork_join(||"));
    }
}

#[test]
fn invalid_roots_overflow_and_expansion_fail_closed() {
    for (size, reason) in [
        ("4294967295+1", "dimension overflow"),
        ("65536*65536", "dimension overflow"),
        ("(4294967295 + 1)*0", "dimension overflow"),
        ("4294967296", "decimal U32"),
        ("n+i", "unrefined U32"),
        ("len(n)", "unrefined array"),
        ("width", "unrefined U32"),
        ("n+y", "unrefined U32"),
        ("n+k", "unrefined U32"),
    ] {
        reject(
            &format!("kernel def f(n:U32,i:Fin({size}),y:Nat,k:I32):U32\n return 1\nend"),
            reason,
        );
    }
    let dimension = |d: &str| format!("kernel def main(n:U32,i:Fin({d})):U32\n return i\nend");
    for malformed in ["n-1", "1/0", "n+", "++n", "len(1)", "n(3)"] {
        assert!(kernel::parse(&[("bad.sator", &dimension(malformed))]).is_err());
    }
    reject(
        &dimension(&format!("{}n{}", "(".repeat(17), ")".repeat(17))),
        "nesting limit",
    );
    reject(
        &dimension(&format!("{}1", "1+".repeat(33))),
        "dimension size",
    );
    reject(
        &dimension("n*3+1").replace("return i", "n=1\n return i"),
        "cannot be rebound",
    );
    let mut huge =
        "def dup(n:U32):Vec(U32,n+n)\n buffer(n+n,0)\nend\ndef main(n:U32):U32\n a0=dup(n)\n"
            .to_string();
    for i in 0..10 {
        huge.push_str(&format!(" a{}=dup(len(a{i}))\n", i + 1));
    }
    huge.push_str(" len(a10)\nend");
    reject(&huge, "expanded dimension");
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn replay_actual_shape_order_before_publishing_a_combined_proof() {
    let word = include_str!("../examples/induction.sator")
        .replace("main", "modular")
        .replace("odds", "modOdds")
        .replace("square", "modSquare");
    let nat = include_str!("../examples/natural.sator").replace("main", "exact");
    let dir = Scratch::new("dimension-proof");
    let combined = format!("{word}\n{nat}\n{MATRIX}");
    dir.file("main.sator", &combined);
    dir.file(
        "sator.sator",
        "build do\n name \"demo\"\n source \"main.sator\"\n emit :rust, :proof\nend\n",
    );
    dir.run(SATOR, &["build"], true);
    let output = dir.0.join("build/demo.lean");
    let proof = fs::read_to_string(&output).unwrap();
    let m = parse(&combined);
    assert_eq!(m.induction_count(), 2);
    assert_eq!(m.dependent_count(), 6);
    assert_eq!(m.obligations().unwrap().script(), proof);
    assert!(proof.contains("Shape (mul x1 x0) (mul x0 x1)"));
    let changed = proof.replace(
        "Shape (mul x1 x0) (mul x0 x1)",
        "Shape (mul x1 x1) (mul x0 x1)",
    );
    dir.file("wrong.lean", &changed);
    let bad = Command::new(std::env::var_os("SATOR_LEAN").unwrap_or_else(|| "lean".into()))
        .current_dir(&dir.0)
        .args(["-DwarningAsError=true", "wrong.lean"])
        .output()
        .unwrap();
    assert_eq!(bad.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&bad.stdout).contains("mismatch"));
    for (old, new) in [
        ("n * n + offset", "n * n + offset + 1"),
        ("width * rows", "width + rows"),
    ] {
        dir.file("main.sator", &combined.replace(old, new));
        dir.run(SATOR, &["build"], false);
        assert_eq!(fs::read_to_string(&output).unwrap(), proof);
    }
    dir.file("matrix.sator", MATRIX);
    assert_eq!(
        dir.run(SATOR, &["check", "matrix.sator"], true),
        b"checked 4 kernel methods, 6 dependent obligations (Lean not run)\n"
    );
    assert_eq!(
        dir.run(TENET, &["prove", "matrix.sator"], true),
        b"Lean proved 6 dependent obligations\n"
    );
    let first = LATE.replace("dst[shape(n)] = a[i]", "a[i] = shape(n)");
    let prior = SIBLINGS.replace("pair = ", "prior = f(0,n,n,i,0)\n  pair = ");
    for source in [JOIN, ROWS, PAIR, CONSTANTS, &first, &prior] {
        dir.file("test.sator", source);
        dir.run(TENET, &["prove", "test.sator"], true);
    }
}
