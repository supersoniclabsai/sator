//! Native and GPU coverage of low-first U64 fields and F64 observations.
mod support;

use sator::kernel;
use std::process::Command;
use support::{Scratch, SATOR};

const MIXED: &str = r#"
kernel def transform(i:U32, scale:F64, p:Tuple(U64,U32)):Tuple(U64,F64,U32)
  v = U64(i) * p.0
  return pack(v + 0xfedcba9876543210, F64(i) * scale, i + p.1)
end
kernel def term(i:U32, values:Array(Tuple(U64,F64,U32))):U64
  row = values[i]
  x = row.0
  t = buffer(4, 0_u64)
  t[2] = 0xf0f0f0f0f0f0f0f0
  z = ((~x ^ t[2]) + x / 29 - x % 521) << (i & 7)
  d = max(1.0000000000000002f64, row.1) + 0.000000000000000111022302462515654_f64
  return z + (x >> 39) + bits64(d) + U64(d) + U64(row.2)
end
kernel def main():U64
  rows = par_map(65539, transform, F64(1.0000000000000002), pack(4294967299,4095))
  return par_sum(65539, term, rows)
end"#;

const VECTORS: &str = r#"
kernel def fill(n:U32, words:MutVec(U64,n)):Unit
  for i in 0...n
    words[i] = (U64(i) << 32) + 4294967295
  end
end
kernel def read(i:Fin(n), n:U32, words:Vec(U64,n)):U64
  return words[i]
end
kernel def main():U64
  n = 130
  words = buffer(n, 0u64)
  fill(n, words)
  return par_sum(n, read, n, words)
end"#;

const BOUNDS: &str = r#"
kernel def convert(i:U32):U64
  inf = as_double(0x7ff0000000000000u64)
  nan = as_double(0xfff0000000000001u64)
  tiny = as_double(1u64)
  high = as_double(0x43efffffffffffffu64)
  adjacent = F64(1.0000000000000002)
  a = bits64(tiny + tiny) == 2 && bits64(nan) == 0x7ff8000000000000
  b = bits64(min(-0.0f64, 0.0f64)) == 0x8000000000000000 && bits64(abs(-tiny)) == 1
  c = U64(inf) == 0xffffffffffffffff && U64(-inf) == 0 && U64(nan) == 0
  d = U64(high) == 0xfffffffffffff800 && U64(18446744073709551616.0f64) == ~0u64
  e = bits64(adjacent) == 0x3ff0000000000001 && F64(F32(adjacent)) == 1.0f64
  f = U64(F32(nan)) == 0 && U64(F32(inf)) == ~0u64 && U64(F32(-inf)) == 0
  g = bits64(F64(0xffffffffffffffffu64)) == 0x43f0000000000000 && bits(F32(~0u64)) == 0x5f800000
  h = U32(~0u64) == 0xffffffff && U32(inf) == 0xffffffff && U32(nan) == 0
  x = U64(i) * 0x9e3779b97f4a7c15
  s = U64(i) | 0x8000000000000000
  j = (x << s) == (x << (i & 63)) && (x >> s) == (x >> (i & 63))
  k = -x == ~x + 1 && min(x, ~x) <= max(x, ~x) && max(x,0) >= x && x != ~x
  return select(a && b && c && d && e && f && g && h && j && k, 1u64, 0)
end
kernel def main():U64
  return par_sum(257, convert)
end"#;

const SAMPLES: &str = r#"
kernel def sample(i:U32, salt:U64):U64
  x = (U64(i) + 1) * 0x9e3779b97f4a7c15 + salt
  y = as_double(x)
  z = as_float(U32(x))
  return (U64(y) ^ U64(z)) + (bits64(y) ^ bits64(F64(x))) + U64(bits(F32(x))) + U64(U32(y))
end
kernel def main():U64
  return par_sum(131077, sample, 0x123456789abcdef)
end"#;

const DIVIDE: &str = r#"
kernel def divide(i:U32):U64
  return 0xffffffffffffffffu64 / U64(i-128)
end
kernel def main():U64
  return par_sum(129, divide)
end"#;

const RANGE: &str = r#"
kernel def leaf(lo:U32, hi:U32, x:U64):U64
  if hi-lo <= 1
    return x * U64(lo ^ hi)
  end
  mid = lo + (hi-lo)/2
  return leaf(lo,mid,x) + leaf(mid,hi,x)
end
kernel def main():U64
  return leaf(4294967289,65530,0x100000003)
end"#;

const TREE: &str = r#"
kernel def tree(n:U32, x:U64):U64
  if n <= 1
    return x
  end
  return tree(n-1, x*0x100000003) - tree(n-2, x+1)
end
kernel def main():U64
  return tree(13, 0x4000000000000001)
end"#;

const TAIL: &str = r#"
kernel def carry(i:U32):U64
  return 0xffffffffffffffff - U64(i)
end
kernel def main():U64
  a = par_sum(0,carry)
  b = par_sum(1,carry) + par_sum(31,carry) + par_sum(32,carry) + par_sum(33,carry)
  c = par_sum(127,carry) + par_sum(128,carry) + par_sum(129,carry)
  d = par_sum(4095,carry) + par_sum(4096,carry) + par_sum(4097,carry)
  return a+b+c+d
end"#;

const SCRATCH: &str = r#"
kernel def scratch(i:U32):U64
  words = buffer(1400,pack(1,0u64,3))
  words[i] = pack(i,0x8000000000000000u64+U64(i),i+1)
  return words[i].1 - U64(words[i].0)
end
kernel def main():U64
  return par_sum(7,scratch)
end"#;

fn build(dir: &Scratch, source: &str) {
    dir.file("main.sator", source);
    dir.run(SATOR, &["build", "main.sator", "-o", "app"], true);
}

fn expect(dir: &Scratch, expected: u64, workers: &str) {
    let output = Command::new(dir.0.join("app"))
        .env("ROTAS_THREADS", workers)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, format!("{expected}\n").as_bytes());
}

#[test]
fn mixing_fixed_widths_needs_an_explicit_conversion() {
    for value in [
        "a + b",
        "a ^ b",
        "a + 0.0f64",
        "1.0 + 2.0f64",
        "x + 1u64",
        "true | a",
        "a < b",
        "a >> x",
        "b << a",
        "U64(true)",
        "U64(1,2)",
        "bits64(1.0)",
        "as_double(1.0)",
        "as_float(a)",
        "bits(x)",
        "min(a,b)",
        "select(true,a,b)",
        "18446744073709551616u64",
        "0x10000000000000000u64",
        "18446744073709551616",
        "4294967296",
        "U32(4294967296)",
        "a / 18446744073709551616",
        "0x_u64",
        "0u64u64",
        "1._f64",
        "1.0__f64",
        "1e10u64",
        "buffer(a,1)",
        "arr[a]",
        "arr[4294967296]",
        "U64(arr[4294967296])",
    ] {
        let src = format!("kernel def f(a:U64,b:U32,x:F64,arr:Array(U64)):Unit\nr={value}\nend");
        assert!(kernel::parse(&[("bad.sator", &src)]).is_err(), "{value}");
    }
    for src in [
        "kernel def main():U32\nreturn 4u64\nend",
        "kernel def main():U64\nx=1\nreturn x\nend",
        "kernel def main(n:U64,i:Fin(n)):U64\nreturn n\nend",
        "kernel def main(i:Fin(1)):Fin(1)\nreturn U32(1u64)\nend",
        "kernel def f(i:U32):F64\nreturn F64(i)\nend\nkernel def main():F64\nreturn par_sum(4,f)\nend",
    ] {
        assert!(kernel::parse(&[("bad.sator",src)]).is_err(), "{src}");
    }
}

#[test]
fn contextual_integers_and_cli_inputs() {
    let dir = Scratch::new("u64-cli");
    build(
        &dir,
        r#"
kernel def inner(pair:Tuple(U64,U32)):U64
  return pair.0 + U64(pair.1)
end
kernel def main(x:U64, y:U32):U64
  data = buffer(2, 0u64)
  data[0] = (1 << 63) + 5
  data[1] = min(0xffffffffffffffff, -1)
  a = select(x < 1, 0, 0x100000000u64)
  return x + inner(pack(0x100000000, y)) + data[0] + data[1] + a
end"#,
    );
    let input = ["18446744073709551615", "17"];
    let expected = format!("{}\n", (1u64 << 63) + (1u64 << 33) + 20);
    assert_eq!(dir.run("./app", &input, true), expected.as_bytes());
    assert_eq!(
        dir.run(
            SATOR,
            &["run", "main.sator", "--", input[0], input[1]],
            true
        ),
        expected.as_bytes()
    );
    for invalid in [
        ["18446744073709551616", "17"],
        ["1", "4294967296"],
        ["-1", "0"],
    ] {
        dir.run("./app", &invalid, false);
    }
    let decimal = "kernel def main():F64\nreturn F64(1.0000000000000002)\nend";
    dir.file("decimal.sator", decimal);
    assert_eq!(
        dir.run(SATOR, &["run", "decimal.sator"], true),
        b"1.0000000000000002\n"
    );
}

#[test]
fn wide_tuple_planes_and_cross_word_carry() {
    let dir = Scratch::new("u64-mixed");
    build(&dir, MIXED);
    let expected = (0..65539u64).fold(0u64, |acc, i| {
        let x = i.wrapping_mul(4294967299).wrapping_add(0xfedcba9876543210);
        let z = (!x ^ 0xf0f0f0f0f0f0f0f0)
            .wrapping_add(x / 29)
            .wrapping_sub(x % 521)
            .wrapping_shl((i & 7) as u32);
        let d = (i.max(1) as f64) * (1.0 + f64::EPSILON) + f64::EPSILON * 0.5;
        acc.wrapping_add(z)
            .wrapping_add(x >> 39)
            .wrapping_add(d.to_bits())
            .wrapping_add(d as u64)
            .wrapping_add(i + 4095)
    });
    for n in ["1", "2", "3", "4"] {
        expect(&dir, expected, n);
    }
    let m = kernel::parse(&[("mixed.sator", MIXED)]).unwrap();
    let asm = m.ptx("main").unwrap();
    for instruction in [
        "mul.lo.u64",
        "div.u64",
        "rem.u64",
        "shr.u64",
        "red.global.add.u64",
        "cvt.rzi.u64.f64",
        "shfl.sync.down.b32",
    ] {
        assert!(asm.contains(instruction), "{instruction}");
    }
    let cu = m.cuda("main").unwrap();
    assert!(cu.contains("words[1ull * n + i] = static_cast<StWord>(answer.f0 >> 32)"));
    assert!(cu.contains("words[2ull * n + i] = st_bits_lo(answer.f1)"));
}

#[test]
fn bit_observation_shifts_and_conversions() {
    let dir = Scratch::new("u64-bounds");
    build(&dir, BOUNDS);
    expect(&dir, 257, "4");
    let dir = Scratch::new("u64-patterns");
    build(&dir, SAMPLES);
    let expected = (1..=131077u64).fold(0u64, |acc, i| {
        let x = i
            .wrapping_mul(0x9e3779b97f4a7c15)
            .wrapping_add(0x123456789abcdef);
        let y = f64::from_bits(x);
        let z = f32::from_bits(x as u32);
        let bits = if y.is_nan() { 0x7ff8000000000000 } else { x };
        acc.wrapping_add((y as u64) ^ (z as u64))
            .wrapping_add(bits ^ (x as f64).to_bits())
            .wrapping_add(u64::from((x as f32).to_bits()))
            .wrapping_add(u64::from(y as u32))
    });
    expect(&dir, expected, "3");
}

#[test]
fn wide_payloads_retain_u32_index_proofs() {
    let dir = Scratch::new("u64-vector");
    build(&dir, VECTORS);
    expect(&dir, (0..130u64).map(|i| (i << 32) + 0xffffffff).sum(), "4");
    for source in [
        VECTORS.replace("words[i] =", "words[n] ="),
        VECTORS.replace("par_sum(n,", "par_sum(131,"),
        VECTORS.replace("return words[i]", "return words[U32(U64(i))]"),
        VECTORS.replace("buffer(n,", "buffer(3,"),
    ] {
        assert!(
            kernel::parse(&[("bad.sator", &source)]).is_err(),
            "{source}"
        );
    }
}

#[test]
fn reductions_ordered_trees_and_external_scratch() {
    let lengths = [0u64, 1, 31, 32, 33, 127, 128, 129, 4095, 4096, 4097];
    let tails = lengths
        .iter()
        .map(|n| n * (n + 1) / 2)
        .sum::<u64>()
        .wrapping_neg();
    let range = (0..65537u32).fold(0u64, |out, i| {
        let lo = 4294967289u32.wrapping_add(i);
        let x = u64::from(lo ^ lo.wrapping_add(1));
        out.wrapping_add(x.wrapping_mul(0x100000003))
    });
    fn tree(n: u32, x: u64) -> u64 {
        if n <= 1 {
            return x;
        }
        tree(n - 1, x.wrapping_mul(0x100000003)).wrapping_sub(tree(n - 2, x.wrapping_add(1)))
    }
    for (name, code, expected) in [
        ("range", RANGE, range),
        ("tree", TREE, tree(13, 0x4000000000000001)),
        ("partials", TAIL, tails),
        ("scratch", SCRATCH, 1u64 << 63),
    ] {
        let dir = Scratch::new(&format!("u64-{name}"));
        build(&dir, code);
        expect(&dir, expected, "3");
        let m = kernel::parse(&[(name, code)]).unwrap();
        let asm = m.ptx("main").unwrap();
        let cpp = m.cuda("main").unwrap();
        match name {
            "range" => assert!(asm.contains("range_leaf_0")),
            "tree" => assert!(asm.contains("merge_")),
            "scratch" => {
                // Packed transfer needs four words. C++ naturally pads this
                // tuple to six, so 1,400 elements require external storage.
                assert!(cpp.contains("8400ull * n > 268435456ull"));
                assert!(cpp.contains("pool0 + 1400ull * i"));
            }
            _ => {}
        }
    }
}

#[test]
fn checked_errors_and_lazy_arms() {
    let dir = Scratch::new("u64-divide");
    build(&dir, DIVIDE);
    assert!(dir.run("./app", &[], false).is_empty());
    let lazy = DIVIDE.replace(
        "0xffffffffffffffffu64 / U64(i-128)",
        "select(i == 128, 1, 0u64 % U64(i-128))",
    );
    let dir = Scratch::new("u64-guard");
    build(&dir, &lazy);
    expect(&dir, 1, "4");
    let too_wide = SCRATCH.replace("buffer(1400,", "buffer(11000,");
    let m = kernel::parse(&[("budget.sator", &too_wide)]).unwrap();
    assert!(m.ptx("main").unwrap_err().contains("65536 words"));
    assert!(m.cuda("main").unwrap_err().contains("65536 words"));
}

#[test]
#[ignore = "requires a CUDA toolkit and a device compatible with sm_75"]
fn device_observations_match_cpu() {
    for (i, src) in [
        MIXED, VECTORS, BOUNDS, SAMPLES, RANGE, TREE, TAIL, SCRATCH, DIVIDE,
    ]
    .iter()
    .enumerate()
    {
        let dir = Scratch::new(&format!("u64-device-{i}"));
        build(&dir, src);
        let valid = *src != DIVIDE;
        let expected = dir.run("./app", &[], valid);
        dir.run(
            SATOR,
            &["build", "main.sator", "--target", "cuda", "-o", "direct"],
            true,
        );
        dir.run(SATOR, &["cuda", "main.sator", "-o", "unit.cu"], true);
        dir.run(
            "nvcc",
            &[
                "-std=c++17",
                "-O3",
                "--fmad=false",
                "--ftz=false",
                "--prec-div=true",
                "--prec-sqrt=true",
                "-arch=sm_75",
                "unit.cu",
                "-o",
                "device",
            ],
            true,
        );
        for _ in 0..3 {
            assert_eq!(dir.run("./direct", &[], valid), expected);
            assert_eq!(dir.run("./device", &[], valid), expected);
        }
    }
}
