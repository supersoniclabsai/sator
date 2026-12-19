//! Check the selected operand before and after public NaN normalization.
mod support;

use std::cmp::Ordering;
use std::fmt::Write;
use support::{Scratch, SATOR};

#[allow(dead_code)]
mod embedded {
    include!("../src/kernel/rotas.rs");

    fn run() -> Result<String, &'static str> {
        unreachable!()
    }

    pub fn narrow(a: u32, b: u32) -> [u64; 2] {
        let (x, y) = (f32::from_bits(a), f32::from_bits(b));
        [minimum(x, y), maximum(x, y)].map(|v| u64::from(v.to_bits()))
    }

    pub fn wide(a: u64, b: u64) -> [u64; 2] {
        let (x, y) = (f64::from_bits(a), f64::from_bits(b));
        [minimum(x, y), maximum(x, y)].map(f64::to_bits)
    }
}

struct Format {
    sign: u64,
    infinity: u64,
    canonical: u64,
}

const F32: Format = Format {
    sign: 1 << 31,
    infinity: 0x7f80_0000,
    canonical: 0x7fc0_0000,
};
const F64: Format = Format {
    sign: 1 << 63,
    infinity: 0x7ff0_0000_0000_0000,
    canonical: 0x7ff8_0000_0000_0000,
};

impl Format {
    // An integer oracle independent of host floating-point comparisons.
    fn key(&self, word: u64) -> Option<i64> {
        let magnitude = word & (self.sign - 1);
        let value = magnitude as i64;
        (magnitude <= self.infinity).then_some(if word & self.sign == 0 { value } else { -value })
    }

    fn extrema(&self, a: u64, b: u64) -> [u64; 2] {
        match (self.key(a), self.key(b)) {
            (None, _) => [b, b],
            (_, None) => [a, a],
            (Some(x), Some(y)) => match x.cmp(&y) {
                Ordering::Less => [a, b],
                Ordering::Equal => [a, a],
                Ordering::Greater => [b, a],
            },
        }
    }

    fn published(&self, a: u64, b: u64) -> [u64; 2] {
        self.extrema(a, b).map(|word| {
            if self.key(word).is_none() {
                self.canonical
            } else {
                word
            }
        })
    }
}

fn edges() -> Vec<(u32, u64)> {
    // Include both signs of zero, the subnormal boundaries, adjacent normals,
    // infinities and multiple payloads for signaling and quiet NaNs.
    let mut inputs = Vec::new();
    for (a, b) in [
        (0, 0),
        (1, 1),
        (0x007f_ffff, 0x000f_ffff_ffff_ffff),
        (0x0080_0000, 0x0010_0000_0000_0000),
        (0x3f80_0000, 0x3ff0_0000_0000_0000),
        (0x3f80_0001, 0x3ff0_0000_0000_0001),
        (0x7f7f_ffff, 0x7fef_ffff_ffff_ffff),
        (0x7f80_0000, 0x7ff0_0000_0000_0000),
        (0x7f80_0001, 0x7ff0_0000_0000_0001),
        (0x7fa0_0102, 0x7ff4_0000_0000_0102),
        (0x7fc0_0000, 0x7ff8_0000_0000_0000),
        (0x7fc0_0780, 0x7ff8_0000_0000_0780),
        (0x7fff_ffff, 0x7fff_ffff_ffff_ffff),
    ] {
        inputs.push((a, b));
        inputs.push((a | (1 << 31), b | (1 << 63)));
    }
    inputs
}

fn check_raw((a, x): (u32, u64), (b, y): (u32, u64)) {
    assert_eq!(
        embedded::narrow(a, b),
        F32.extrema(a.into(), b.into()),
        "F32 {a:#x} {b:#x}"
    );
    assert_eq!(embedded::wide(x, y), F64.extrema(x, y), "F64 {x:#x} {y:#x}");
}

#[test]
fn raw_operands_keep_zero_signs_and_nan_payloads() {
    let words = edges();
    for &x in &words {
        for &y in &words {
            check_raw(x, y);
        }
    }
    let mut state = 123456789u64;
    let mut next = || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((state >> 32) as u32, state)
    };
    for _ in 0..65_536 {
        check_raw(next(), next());
    }
}

#[test]
fn native_kernel_preserves_ties_and_publishes_canonical_nans() {
    let words = edges();
    let n = words.len();
    let mut source = format!(
        "kernel def main():Array(U64)
  small = buffer({n}, 0)
  large = buffer({n}, 0u64)
"
    );
    for (i, (a, b)) in words.iter().enumerate() {
        writeln!(source, "  small[{i}] = {a}\n  large[{i}] = {b}u64").unwrap();
    }
    source.push_str(
        "  n = len(small)
  out = buffer(n * n * 4, 0u64)
  for i in 0...n
    for j in 0...n
      k = (i * n + j) * 4
      a = as_float(small[i])
      b = as_float(small[j])
      x = as_double(large[i])
      y = as_double(large[j])
      out[k] = U64(bits(min(a, b)))
      out[k + 1] = U64(bits(max(a, b)))
      out[k + 2] = bits64(min(x, y))
      out[k + 3] = bits64(max(x, y))
    end
  end
  return out
end",
    );
    let dir = Scratch::new("kernel-extrema");
    dir.file("extrema.sator", &source);
    dir.run(SATOR, &["build", "extrema.sator", "-o", "app"], true);
    let bytes = dir.run("./app", &["--raw"], true);
    assert_eq!(bytes.len(), n * n * 4 * 8);
    let (encoded, tail) = bytes.as_chunks::<8>();
    assert!(tail.is_empty());
    let mut output = encoded.iter().copied().map(u64::from_le_bytes);
    for &(a, x) in &words {
        for &(b, y) in &words {
            let narrow = F32.published(a.into(), b.into());
            let wide = F64.published(x, y);
            for expected in narrow.into_iter().chain(wide) {
                assert_eq!(output.next(), Some(expected), "{a:#x} {b:#x} {x:#x} {y:#x}");
            }
        }
    }
}
