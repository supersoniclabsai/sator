mod support;

use sator::kernel;
use std::process::Command;
use support::{Scratch, SATOR};

fn build(label: &str, src: &str) -> Scratch {
    let dir = Scratch::new(label);
    dir.file("main.sator", src);
    dir.run(SATOR, &["build", "main.sator", "-o", "app"], true);
    dir
}

#[test]
fn ordinary_definitions_have_signed_inputs_and_results() {
    let dir = build("signed-cli", include_str!("../examples/integers.sator"));
    for (a, b, value) in [
        ("-17", "25", "-42"),
        ("-3750", "0", "-2048"),
        ("0", "-3750", "2048"),
        ("-9223372036854775808", "1", "2048"),
    ] {
        assert_eq!(
            dir.run("./app", &[a, b], true),
            format!("{value}\n").as_bytes()
        );
    }
    assert_eq!(
        dir.run(SATOR, &["run", "main.sator", "--", "-12", "8"], true),
        b"-20\n"
    );
    for bad in [
        "-9223372036854775809",
        "9223372036854775808",
        "1.0",
        "--1",
        "",
    ] {
        assert!(dir.run("./app", &[bad, "1"], false).is_empty());
    }
}

#[test]
fn arithmetic_boundaries_and_lazy_failures() {
    let src = r#"
def quotient(a: I32, b: I32): I32
  a / b + a % b
end
def main(a: I32, b: I64, d: I32, mode: U32): I64
  if mode == 0
    I64(quotient(a,d))
  else
    if mode == 1
      b / I64(d) + b % I64(d)
    else
      if mode == 2
        I64(abs(a)) + abs(b)
      else
        select(mode == 3, I64(I32(b)) - I64(a), b / I64(d))
      end
    end
  end
end"#;
    let dir = build("signed-edge", src);
    for (args, value) in [
        (["-2147483648", "0", "-1", "0"], -2147483648),
        (["0", "-9223372036854775808", "-1", "1"], i64::MIN),
        (["-17", "0", "4", "0"], -5),
        (["0", "17", "-4", "1"], -3),
        (
            ["-2147483648", "-9223372036854775808", "0", "2"],
            i64::MAX - 2147483647,
        ),
        (["-2", "4294967295", "0", "3"], 1),
    ] {
        assert_eq!(
            dir.run("./app", &args, true),
            format!("{value}\n").as_bytes()
        );
    }
    for invalid in [
        ["0", "0", "0", "0"],
        ["0", "0", "0", "1"],
        ["0", "0", "0", "4"],
        ["-2147483649", "0", "1", "0"],
        ["2147483648", "0", "1", "0"],
    ] {
        assert!(dir.run("./app", &invalid, false).is_empty());
    }
}

#[test]
fn type_checker_preserves_variable_widths_and_rejects_bad_ranges() {
    for (ret, e) in [
        ("I32", "2147483648"),
        ("I32", "-2147483649"),
        ("I32", "0xffffffffi32"),
        ("I64", "0x8000000000000000"),
        ("I64", "-9223372036854775809"),
        ("I64", "18446744073709551616i64"),
        ("I64", "-1_i32"),
        ("I32", "a + b"),
        ("I32", "a + u"),
        ("I32", "a ^ 2u64"),
        ("I64", "b << a"),
        ("I64", "b >> 2i64"),
        ("I32", "select(true, a, b)"),
        ("I32", "max(0, b)"),
        ("I32", "I32(false)"),
        ("I64", "I64(true)"),
        ("I32", "buffer(a, 0i32)[0]"),
        ("I32", "buffer(1,0i32)[a]"),
        ("I32", "U32(a)"),
        ("I64", "-2__i64"),
        ("Bool", "u < a"),
        ("Bool", "a == b"),
        ("Bool", "b < 9223372036854775808"),
        ("Bool", "x < a"),
    ] {
        let src = format!("def f(a:I32,b:I64,u:U32,x:Nat):{ret}\n{e}\nend");
        assert!(kernel::parse(&[("bad.sator", &src)]).is_err(), "{src}");
    }
}

const WORDS: &str = r#"
kernel def sample(i: U32): I64
  x = I64((U64(i) + 1) * 0x9e3779b97f4a7c15)
  y = I32(x >> 29)
  narrow = ((~y + 0x12345i32) * -31) >> i
  v = (x * -17 + I64(narrow)) ^ (x >> (U64(i) + 4294967296))
  return max(min(v, x), -9223372036854775808)
end
kernel def offset(n: U32, data: MutVec(I64,n)): Unit
  for j in 0...n
    data[j] = data[j] - 11
  end
end
kernel def main(n: U32): Vec(I64,n)
  values = par_map(n, sample)
  offset(n, values)
  return values
end
"#;

fn oracle(i: u32) -> i64 {
    let x = ((u128::from(i) + 1) * 0x9e3779b97f4a7c15) as i64;
    let y = (x >> 29) as i32;
    let narrow = ((i64::from(!y) + 0x12345) * -31) as i32 >> (i % 32);
    let v = (i128::from(x) * -17 + i128::from(narrow)) as i64 ^ (x >> (i % 64));
    (i128::from(v.min(x)) - 11) as i64
}

fn threads(dir: &Scratch, args: &[&str], expected: &[u8]) {
    for workers in ["1", "4"] {
        let output = Command::new(dir.0.join("app"))
            .args(args)
            .env("ROTAS_THREADS", workers)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout.len(), expected.len());
        assert_eq!(
            output.stdout.iter().zip(expected).position(|(x, y)| x != y),
            None
        );
    }
}

#[test]
fn signed_vector_bytes_and_wide_wrapping_reduction() {
    let n = 65539;
    let words: Vec<i64> = (0..n).map(oracle).collect();
    let bytes: Vec<_> = words.iter().flat_map(|x| x.to_le_bytes()).collect();
    let dir = build("signed-raw", WORDS);
    threads(&dir, &["--raw", &n.to_string()], &bytes);
    threads(&dir, &["--raw", "0"], &[]);
    let reduction = WORDS
        .replace("main(n: U32): Vec(I64,n)", "main(n: U32): I64")
        .replace("return values", "return par_sum(n, get, values, n)");
    let dir = build(
        "signed-reduce",
        &format!(
            "{reduction}\nkernel def get(i:Fin(n), a:Vec(I64,n), n:U32):I64\nreturn a[i]\nend"
        ),
    );
    let sum: i128 = words.iter().copied().map(i128::from).sum();
    threads(
        &dir,
        &[&n.to_string()],
        format!("{}\n", sum as i64).as_bytes(),
    );
    threads(&dir, &["0"], b"0\n");
}

#[test]
fn signed32_output_and_recursive_values_use_the_same_bits() {
    let src = r#"
def branch(n:U32, x:I32):I32
  if n == 0
    x
  else
    branch(n-1,x) + branch(n-1,x+1)
  end
end
kernel def item(i:U32, seed:I32):I32
  return seed + I32(i) * -3
end
kernel def main():Array(I32)
  seed = branch(5, -2147483648_i32)
  s = par_sum(65539,item,seed)
  return par_map(8201,item,s)
end"#;
    let seed = (1..=5).fold(i64::from(i32::MIN), |v, k| v * 2 + (1 << (k - 1))) as i32;
    let s = (0..65539_i64).map(|i| i64::from(seed) - 3 * i).sum::<i64>() as i32;
    let bytes: Vec<_> = (0..8201_i64)
        .flat_map(|i| ((i64::from(s) - 3 * i) as i32).to_le_bytes())
        .collect();
    threads(&build("signed32-raw", src), &["--raw"], &bytes);
}
