//! Native kernel math used for probability and information loss.
mod support;
use support::{Scratch, SATOR};

#[test]
fn native_math_handles_both_widths_and_domain_edges() {
    let dir = Scratch::new("math-native");
    dir.file(
        "math.sator",
        r#"
kernel def main(w: U32): Array(U32)
  x = as_float(w)
  y = double(x)
  out = buffer(6, 0)
  out[0] = bits(exp(x))
  out[1] = bits(log2(x))
  out[2] = bits_lo(exp(y))
  out[3] = bits_hi(exp(y))
  out[4] = bits_lo(log2(y))
  out[5] = bits_hi(log2(y))
  return out
end
"#,
    );
    let exe = format!("math{}", std::env::consts::EXE_SUFFIX);
    dir.run(SATOR, &["build", "math.sator", "-o", &exe], true);
    for x in [
        0.0f32,
        -0.0,
        1.0,
        2.0,
        0.125,
        -1.0,
        8.0,
        f32::INFINITY,
        f32::NEG_INFINITY,
        f32::NAN,
    ] {
        let raw = dir.run(
            &format!("./{exe}"),
            &["--raw", &x.to_bits().to_string()],
            true,
        );
        let y = f64::from(x);
        let mut expected = Vec::new();
        for v in [x.exp(), x.log2()] {
            expected.extend(
                if v.is_nan() {
                    0x7fc00000u32
                } else {
                    v.to_bits()
                }
                .to_le_bytes(),
            );
        }
        for v in [y.exp(), y.log2()] {
            expected.extend(
                if v.is_nan() {
                    0x7ff8000000000000u64
                } else {
                    v.to_bits()
                }
                .to_le_bytes(),
            );
        }
        assert_eq!(raw, expected, "x = {x}");
    }
}

#[test]
fn require_one_float() {
    let dir = Scratch::new("math-types");
    for expr in ["exp(i)", "log2(i)", "exp()", "log2(1.0, 2.0)"] {
        dir.file(
            "bad.sator",
            &format!("kernel def main(i: U32): F32\n  return {expr}\nend\n"),
        );
        dir.run(SATOR, &["check", "bad.sator"], false);
    }
}
