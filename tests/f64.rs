mod support;
use sator::kernel;
use std::process::Command;
use support::Scratch;

fn build(dir: &Scratch, source: &str) {
    dir.file("kernel.sator", source);
    dir.run(
        support::SATOR,
        &["build", "kernel.sator", "-o", "kernel"],
        true,
    );
}

#[test]
fn round_trips_binary64_at_the_entry_without_rounding_to_binary32() {
    let dir = Scratch::new("f64-entry");
    build(&dir, "kernel def main(x:F64):F64\nreturn x + 1.0f64\nend");
    assert_eq!(dir.run("./kernel", &["16777216"], true), b"16777217\n");
    dir.run("./kernel", &["invalid"], false);
}

#[test]
fn exceptional_values_signed_zero_subnormals_and_conversions() {
    let dir = Scratch::new("f64-exact");
    build(
        &dir,
        r#"
kernel def main(): Bool
  tiny = as_double(1, 0)
  nan = as_double(1234, 0x7ff00000)
  inf = 1.0f64 / 0.0f64
  x = buffer(3, -0.0f64)
  x[1] = tiny + tiny
  x[2] = double(4294967295)
  a = bits_lo(x[1]) == 2 && bits_hi(x[1]) == 0
  b = bits_hi(min(x[0], 0.0f64)) == 0x80000000 && bits_hi(max(0.0f64, x[0])) == 0
  c = bits_hi(nan) == 0x7ff80000 && bits_lo(nan) == 0 && nan != nan
  d = word(nan) == 0 && word(inf) == 0xffffffff && word(-inf) == 0
  e = min(nan, tiny) == tiny && max(tiny, nan) == tiny
  f = x[2] == 4294967295.0f64 && double(float(x[2])) == 4294967296.0f64
  g = sqrt(abs(-9.0f64)) % 2.0f64 == 1.0f64
  return a && b && c && d && e && f && g
end"#,
    );
    assert_eq!(dir.run("./kernel", &[], true), b"1\n");
}

#[test]
fn double_parallel_tuple_planes_and_cpu_results() {
    let src = include_str!("../examples/f64.sator");
    let dir = Scratch::new("f64-parallel");
    build(&dir, src);
    for workers in ["1", "4"] {
        let result = Command::new(dir.0.join("kernel"))
            .env("ROTAS_THREADS", workers)
            .output()
            .unwrap();
        assert!(result.status.success(), "{:?}", result.stderr);
        assert_eq!(result.stdout, b"65537\n");
    }
    let m = kernel::parse(&[("f64", src)]).unwrap();
    let ptx = m.ptx("main").unwrap();
    for op in [
        ".param .u64 arg0",
        "mul.rn.f64",
        "div.rn.f64",
        "sqrt.rn.f64",
        "cvt.rzi.u32.f64",
        "setp.nan.f64",
        "mov.b64",
        "sub.rn.f64",
    ] {
        assert!(ptx.contains(op), "{op}");
    }
    let cuda = m.cuda("main").unwrap();
    assert!(cuda.contains("words[1ull * n + i] = st_bits_lo(answer.f1)"));
    assert!(cuda.contains("words[2ull * n + i] = st_bits_hi(answer.f1)"));
}

#[test]
fn no_silent_narrowing_or_integer_fallback() {
    for expr in [
        "1.0f64 + 1.0",
        "1.0f64 + 1",
        "bits(1.0f64)",
        "as_double(1,2.0)",
        "1.0f64 << 2",
        "1.f64",
        "1.2f64x",
        "1.0",
    ] {
        let src = format!("kernel def main():F64\nreturn {expr}\nend");
        assert!(kernel::parse(&[("bad", &src)]).is_err(), "{expr}");
    }
    let overflow = format!(
        "kernel def main():F64\nreturn {}.0f64\nend",
        "9".repeat(310)
    );
    assert!(kernel::parse(&[("bad", &overflow)])
        .unwrap_err()
        .contains("F64 literal overflow"));
    let src="kernel def rem(i:U32):U32\nreturn word(double(i) % 2.0f64)\nend\nkernel def main():U32\nreturn par_sum(20,rem)\nend";
    let m = kernel::parse(&[("rem", src)]).unwrap();
    assert!(m.ptx("main").unwrap_err().contains("F64 remainder"));
    assert!(m.cuda("main").unwrap_err().contains("F64 remainder"));
}
