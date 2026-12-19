//! Keep signed arithmetic and unsigned storage aligned across both GPU emitters.
use sator::kernel::{parse, Module};

#[cfg(feature = "cuda-tests")]
mod support;

const MIXED: &str = r#"
kernel def produce(i:U32, seed:Tuple(I32,I64)):Tuple(I32,I64)
  x = I32(i * 0x9e3779b9) + seed.0
  y = I64(U64(i) * 0xd1342543de82ef95u64) + seed.1
  k = U64(i) | 0x8000000000000000u64
  a = min(x,-x) - (max(x,-x) >> k) + (x << i)
  b = max(y,~y) + (min(y,~y) >> i) - (y << k)
  return pack(a,b)
end
kernel def process(i:U32, data:Array(Tuple(I32,I64))):I64
  t = data[i]
  a = t.0
  b = t.1
  da = select(a < 0i32, -13i32, 17i32)
  db = select(b >= 0i64, -19i64, 23i64)
  u = (a / da) ^ (a % da)
  v = (b / db) ^ (b % db)
  tmp = buffer(3, -1i64)
  tmp[1] = I64(u) + v
  return tmp[1] ^ I64(U64(a)) ^ I64(U32(b)) ^ I64(I32(b))
end
kernel def main():I64
  data = par_map(4099,produce,pack(-1009i32,123456789123456789i64))
  result = par_sum(4099, process, data)
  return result + abs(-7i64) + (-13i64 % 3i64)
end"#;

const EDGE32: &str = r#"
kernel def term(i:U32, low:I32):I32
  v = select(i == 0, low, -I32(i))
  q = select(i == 0, v / -1i32, v / I32(i))
  r = v % -1i32
  good = q == select(i == 0, low, -1i32) && r == 0i32
  both = abs(low) == low && -low == low && (low >> 63) == -1i32
  return select(good && both, low, 0i32)
end
kernel def main():I32
  low = -2147483648i32
  values = par_map(129, term, low)
  x = par_sum(0, term, low) + par_sum(4097, term, low)
  return x + (values[0] - values[128])
end"#;

const EDGE64: &str = r#"
kernel def term(i:U32, low:I64):I64
  a = low / -1i64
  b = low % -1i64
  c = abs(low) == low && -low == low && (low >> 127u64) == -1i64
  d = i == 0 || (I64(i) / I64(i)) == 1i64
  e = I64(-9i32) == -9i64 && U64(-1i32) == ~0u64
  return select(a == low && b == 0i64 && c && d && e, low, 0i64)
end
kernel def main():I64
  low = -9223372036854775808i64
  return min(low / -1i64, 0i64) - low + par_sum(129,term,low)
end"#;

const CASTS: &str = r#"
kernel def term(i:U32):I64
  raw = (U64(i) + 11u64) * 0xd1342543de82ef95u64
  a = I32(U32(raw))
  b = I64(raw)
  s = as_float(U32(raw))
  d = as_double(raw)
  x = I64(I32(s)) + I64(d) + I64(I32(d)) + I64(s)
  y = U64(bits(F32(a))) ^ bits64(F64(a)) ^ U64(bits(F32(b))) ^ bits64(F64(b))
  nan = as_float(0x7fc01234)
  inf = as_double(0x7ff0000000000000u64)
  z = I32(nan) == 0i32 && I64(nan) == 0i64 && I64(-inf) == -9223372036854775808i64
  z = z && I32(inf) == 2147483647i32 && I64(inf) == 9223372036854775807i64
  z = z && I64(-3.875f64) == -3i64 && I32(-9.75) == -9i32
  return select(z,x ^ I64(y),0i64)
end
kernel def main():I64
  return par_sum(16387,term)
end"#;

const PLANES: &str = r#"
kernel def word32(i:U32):I32
  return -I32(i) - 1i32
end
kernel def word64(i:U32, items:Array(I32), offset:I64):I64
  return I64(items[i]) + offset
end
kernel def value(i:U32, items:Array(I64)):I64
  x = items[i]
  return select(x < 0i64 && x <= -1i64 && x != 0i64, x, 1i64)
end
kernel def main():I64
  a = par_map(4097, word32)
  b = par_map(4097, word64, a, -4294967296i64)
  c = par_sum(4097, value, b)
  d = par_sum(4095, word32) + par_sum(4096, word32)
  return c + I64(d)
end"#;

const FAULT: &str = r#"
kernel def term(i:U32):I32
  return -9i32 / I32(i - 128)
end
kernel def main():I32
  return par_sum(129,term)
end"#;

fn module(src: &str) -> Module {
    parse(&[("signed.sator", src)]).unwrap()
}

#[test]
fn signed_workers_keep_the_guard_before_the_unsigned_divide() {
    let m = module(MIXED);
    let p = m.ptx("main").unwrap();
    let cu = m.cuda("main").unwrap();
    for op in [
        "shr.s32",
        "shr.s64",
        "shl.b32",
        "shl.b64",
        "setp.lt.s32",
        "setp.ge.s64",
        "xor.pred",
        "red.global.add.u64",
        "sub.u32",
        "sub.u64",
    ] {
        assert!(p.contains(op), "{op}");
    }
    for op in ["div.u32", "div.u64", "rem.u32", "rem.u64"] {
        let before = p.split_once(op).unwrap().0;
        assert!(before.contains("bra ZERO_DIVISOR;"));
    }
    assert_eq!(p.matches("bra ZERO_DIVISOR;").count(), 4);
    assert!(!p.contains("div.s") && !p.contains("rem.s"));
    for fragment in [
        "st_sum64(st_launch",
        "st_extend(",
        "st_key(",
        "st_sdiv(",
        "st_srem(",
        "words[2ull * n + i] = static_cast<StWord>(answer.f1 >> 32)",
        "st_negative(answer)",
        "st_magnitude(answer)",
    ] {
        assert!(cu.contains(fragment), "{fragment}");
    }
    assert_eq!(cu, m.cuda("main").unwrap());
    assert_eq!(p, m.ptx("main").unwrap());
}

#[test]
fn signed_float_conversions_use_the_correct_precision() {
    let m = module(CASTS);
    let p = m.ptx("main").unwrap();
    for width in [32, 64] {
        for fp in [32, 64] {
            assert!(p.contains(&format!("cvt.rzi.s{width}.f{fp}")));
            assert!(p.contains(&format!("cvt.rn.f{fp}.s{width}")));
        }
    }
    let cu = m.cuda("main").unwrap();
    assert!(cu.contains("st_from_float<uint64_t>("));
    assert!(cu.contains("st_from_float<StWord>("));
}

#[test]
fn direct_host_uses_the_signed_width_for_captures_and_planes() {
    let mut header = [0u8; 64];
    header[..9].copy_from_slice(b"\x7fELF\x02\x01\x01\x33\x07");
    header[16..20].copy_from_slice(&[2, 0, 190, 0]);
    header[48] = 75;
    let m = module(PLANES);
    let host = m.gpu_host("main", &header).unwrap();
    for fragment in [
        ".flat()",
        ".packed()",
        "StInput<2> input1",
        "st_sum64(st_launch",
        "st_sum(st_launch",
        "st_magnitude(answer)",
    ] {
        assert!(host.contains(fragment), "{fragment}");
    }
    let too_large = MIXED.replace("buffer(3, -1i64)", "buffer(32769, -1i64)");
    let m = module(&too_large);
    for result in [m.ptx("main"), m.cuda("main"), m.gpu_host("main", &header)] {
        assert!(result.unwrap_err().contains("65536 words"));
    }
}

#[test]
fn keep_signed_widths_and_reject_naturals_before_publication() {
    let m = module(EDGE32);
    assert!(!m.cuda("main").unwrap().contains("st_sum64("));
    assert!(module(EDGE64).ptx("main").unwrap().contains("st_reduce64"));
    assert!(module(FAULT)
        .ptx("main")
        .unwrap()
        .contains("bra ZERO_DIVISOR;"));
    for definition in [
        "kernel def unused(x:Nat):Nat\n return x\nend",
        "kernel def unused():U32\n return U32(18446744073709551616nat)\nend",
    ] {
        let m = module(&format!("{definition}\n{EDGE32}"));
        for result in [m.cuda("main"), m.ptx("main"), m.gpu_host("main", &[])] {
            assert!(result.unwrap_err().contains("Nat"));
        }
    }
    let unsigned = module("kernel def term(i:U32):U32\n return i\nend\nkernel def main():U32\n return par_sum(3,term)\nend");
    assert!(!unsigned.cuda("main").unwrap().contains("st_magnitude("));
    assert!(!unsigned.ptx("main").unwrap().contains("st_reduce64"));
}

#[cfg(feature = "cuda-tests")]
fn mixed_expected() -> i64 {
    (0..4099u32).fold(6i64, |acc, i| {
        let x = (i.wrapping_mul(0x9e3779b9) as i32).wrapping_sub(1009);
        let y =
            ((i as u64).wrapping_mul(0xd1342543de82ef95) as i64).wrapping_add(123456789123456789);
        let a = x
            .min(x.wrapping_neg())
            .wrapping_sub(x.max(x.wrapping_neg()).wrapping_shr(i))
            .wrapping_add(x.wrapping_shl(i));
        let b = y
            .max(!y)
            .wrapping_add(y.min(!y).wrapping_shr(i))
            .wrapping_sub(y.wrapping_shl(i));
        let da = if a < 0 { -13 } else { 17 };
        let db = if b >= 0 { -19 } else { 23 };
        let u = (a / da) ^ (a % da);
        let v = (b / db) ^ (b % db);
        let r = (u as i64).wrapping_add(v) ^ (a as i64) ^ (b as u32 as i64) ^ (b as i32 as i64);
        acc.wrapping_add(r)
    })
}

#[cfg(feature = "cuda-tests")]
fn cast_expected() -> i64 {
    (0..16387u64).fold(0i64, |acc, i| {
        let raw = (i + 11).wrapping_mul(0xd1342543de82ef95);
        let a = raw as i32;
        let b = raw as i64;
        let s = f32::from_bits(raw as u32);
        let d = f64::from_bits(raw);
        let x = (s as i32 as i64)
            .wrapping_add(d as i64)
            .wrapping_add(d as i32 as i64)
            .wrapping_add(s as i64);
        let y = u64::from((a as f32).to_bits())
            ^ (a as f64).to_bits()
            ^ u64::from((b as f32).to_bits())
            ^ (b as f64).to_bits();
        acc.wrapping_add(x ^ y as i64)
    })
}

#[cfg(feature = "cuda-tests")]
#[test]
fn independent_results_match_cpu_direct_and_cuda() {
    use support::{Scratch, SATOR};
    let remainder = FAULT.replace("I32", "I64").replace("i32 /", "i64 %");
    let host = EDGE64.replace("low / -1i64, 0i64", "low / 0i64, 0i64");
    let total = |n: i64| -n * (n + 1) / 2;
    let planes = total(4097) - (4097i64 << 32) + total(4095) + total(4096);
    for (name, src, result) in [
        ("mixed", MIXED, Some(mixed_expected())),
        ("planes", PLANES, Some(planes)),
        ("casts", CASTS, Some(cast_expected())),
        ("min32", EDGE32, Some(i64::from(i32::MIN))),
        ("min64", EDGE64, Some(i64::MIN)),
        ("div-zero", FAULT, None),
        ("rem-zero", &remainder, None),
        ("host-zero", &host, None),
    ] {
        let dir = Scratch::new(&format!("signed-gpu-{name}"));
        dir.file("main.sator", src);
        dir.run(SATOR, &["build", "main.sator", "-o", "cpu"], true);
        dir.run(
            SATOR,
            &["build", "main.sator", "--target", "cuda", "-o", "ptx"],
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
                "cuda",
            ],
            true,
        );
        let expected = result.map(|n| format!("{n}\n")).unwrap_or_default();
        for program in ["./cpu", "./ptx", "./cuda"] {
            for _ in 0..3 {
                assert_eq!(
                    dir.run(program, &[], result.is_some()),
                    expected.as_bytes(),
                    "{name} {program}"
                );
            }
        }
    }
}
