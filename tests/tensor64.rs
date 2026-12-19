//! Synthetic fixtures chosen to distinguish binary64 from widened binary32.
mod support;
use sator::tensor::{parse, Element, Module, CANONICAL_NAN64_BITS};
use support::{Scratch, SATOR};

const STAGES: &str = "def stages(a:Tensor(F64,17,35), b:Tensor(F64,35,33), c:Tensor(F64,1,33), k:Tensor(F64,1,1)):Tensor(F64,1,1)
  layer = relu(add(matmul(a,b),c))
  next = transpose(mul(sub(layer,c),k))
  sum_cols(sum_rows(next))
end";

fn module(s: &str) -> Module {
    parse(&[("tensor64.sator", s)]).unwrap()
}

#[test]
fn cli_does_not_round_through_binary32() {
    let dir = Scratch::new("tensor64");
    dir.file("x.sator", include_str!("../examples/tensor64.sator"));
    let args = [
        "tensor",
        "x.sator",
        "--",
        "1.0000000000000002,1,1,2",
        "4503599627370496,-4503599627370496",
        "0",
    ];
    let out = dir.run(SATOR, &args, true);
    assert_eq!(
        String::from_utf8(out).unwrap().lines().collect::<Vec<_>>(),
        ["1", "0"]
    );
}

#[test]
fn no_implicit_precision_change_even_for_unused_arguments() {
    for src in [
        "def f(a:Tensor(F64,1,1)):Tensor(F32,1,1)\na\nend",
        "def f(a:Tensor(F64,1,1),b:Tensor(F32,1,1)):Tensor(F64,1,1)\na\nend",
    ] {
        assert!(parse(&[("bad.sator", src)])
            .unwrap_err()
            .contains("element type"));
    }
    let m = module("def id(a:Tensor(F64,1,1)):Tensor(F64,1,1)\na\nend\ndef single(a:Tensor(F32,1,1)):Tensor(F32,1,1)\na\nend");
    assert!(m.function("id").unwrap().run(&[&[1.0]]).is_err());
    assert!(m.function("single").unwrap().run64(&[&[1.0]]).is_err());
}

#[test]
fn exceptional_values_and_separate_rounding() {
    let m = module(
        "def id(x:Tensor(F64,1,6)):Tensor(F64,1,6)\nx\nend
def dot(x:Tensor(F64,1,2),y:Tensor(F64,2,1)):Tensor(F64,1,1)\nmatmul(x,y)\nend",
    );
    let x = [
        -0.0,
        f64::from_bits(1),
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::from_bits(0xfff0_0000_0000_0001),
        f64::MAX,
    ];
    let mut expected = x.map(f64::to_bits);
    expected[4] = CANONICAL_NAN64_BITS;
    let result = m.function("id").unwrap().run64(&[&x]).unwrap();
    assert_eq!(
        result.into_iter().map(f64::to_bits).collect::<Vec<_>>(),
        expected
    );
    let eps = 2f64.powi(-27);
    // (1+eps)*(1-eps) rounds to 1. Fusing with -1 would leave -2^-54.
    let dot = m.function("dot").unwrap();
    assert_eq!(
        dot.run64(&[&[-1., 1. + eps], &[1., 1. - eps]]).unwrap()[0].to_bits(),
        0
    );
}

fn inputs() -> [Vec<f64>; 4] {
    let values = |n: usize, k: usize| (0..n).map(|i| ((i * k % 137) as f64 - 68.) / 53.).collect();
    [
        values(17 * 35, 11),
        values(35 * 33, 23),
        values(33, 13),
        vec![1. + f64::EPSILON],
    ]
}

#[test]
fn partial_tiles_broadcast_and_ordered_reductions() {
    let m = module(STAGES);
    let f = m.function("stages").unwrap();
    assert_eq!(f.output().element, Element::F64);
    let data = inputs();
    let args = data.each_ref().map(Vec::as_slice);
    let [a, b, c, k] = args;
    let mut expected = 0.0f64;
    for i in 0..17 {
        let mut row = 0.0;
        for j in 0..33 {
            let mut sum = 0.0;
            for r in 0..35 {
                sum += a[i * 35 + r] * b[r * 33 + j];
            }
            row += ((sum + c[j]).max(0.) - c[j]) * k[0];
        }
        expected += row;
    }
    let mut out = [0.0];
    let mut work = vec![f64::NAN; f.workspace_len()];
    assert!(f.run_into64(&args, &mut out, &mut work[1..]).is_err());
    f.run_into64(&args, &mut out, &mut work).unwrap();
    assert_eq!(out[0].to_bits(), expected.to_bits());
    assert_eq!(f.workspace_len(), 4 * 17 * 33 + 17);
    assert_eq!(f.run64(&args).unwrap(), out);
}

#[test]
fn double_device_schedule_uses_eight_byte_addresses() {
    let m = module(STAGES);
    let f = m.function("stages").unwrap();
    let stages = f.ptx_launches().unwrap();
    assert_eq!(stages.len(), 6);
    assert_eq!(stages[0].static_shared_bytes, 6144);
    assert_eq!(stages[3].static_shared_bytes, 8448);
    let ptx = f.emit_ptx().unwrap();
    for expected in [
        "mul.rn.f64",
        "add.rn.f64",
        "sub.rn.f64",
        "selp.b64 %bits, 0x7ff8000000000000",
        "add.u64 %out, %out, 4488;",
        "mad.wide.u32 %rowptr, %y, 264, %sh;",
        "st.shared.f64 [%wb+2048]",
        "mad.wide.u32 %addr, %pos, 8, %out;",
    ] {
        assert!(ptx.contains(expected), "{expected}");
    }
    assert!(!ptx.contains(".f32") && !ptx.contains("fma."));
    let cuda = f.emit_cuda().unwrap();
    for expected in [
        "typedef double st_real",
        "__dmul_rn",
        "__dadd_rn",
        "__dsub_rn",
        "__double_as_longlong",
    ] {
        assert!(cuda.contains(expected), "{expected}");
    }
}

#[cfg(unix)]
#[test]
fn c11_matches_rust_bits_and_rejects_short_scratch() {
    use std::fmt::Write;
    let m = module(STAGES);
    let f = m.function("stages").unwrap();
    let data = inputs();
    let expected = f.run64(&data.each_ref().map(Vec::as_slice)).unwrap()[0];
    let mut src = f.emit_c().unwrap();
    src.push_str("\n#include <stdio.h>\nint main(void) {\n");
    for (n, row) in data.iter().enumerate() {
        writeln!(src, "double a{n}[] = {{").unwrap();
        for v in row {
            writeln!(src, "{v:.17e},").unwrap();
        }
        src.push_str("};\n");
    }
    src.push_str(
        r#"
    const double *inputs[] = {a0,a1,a2,a3};
    size_t lengths[] = {595,1155,33,1};
    double out = -1, scratch[2261];
    if (st_tensor_stages(inputs,lengths,4,&out,1,scratch,2260) != -1 || out != -1) return 1;
    if (st_tensor_stages(inputs,lengths,4,&out,1,scratch,2261)) return 2;
    return fwrite(&out,sizeof(out),1,stdout) == 1 ? 0 : 3;
}
"#,
    );
    let d = Scratch::new("tensor64-native");
    d.file("matrix.c", &src);
    d.run(
        "cc",
        &[
            "-std=c11",
            "-O3",
            "-fno-fast-math",
            "-ffp-contract=off",
            "-Wall",
            "-Wextra",
            "-Werror",
            "matrix.c",
            "-o",
            "matrix",
        ],
        true,
    );
    assert_eq!(d.run("./matrix", &[], true), expected.to_ne_bytes());
}
