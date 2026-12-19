//! Exercise the same source embedded by the CPU emitter with no other dependencies.
#![forbid(unsafe_code)]

#[path = "../src/kernel/nat.rs"]
mod natural;

use natural::Nat;

fn n(text: &str) -> Nat {
    text.parse().unwrap()
}

#[test]
fn canonical_decimal_and_checked_conversions() {
    for text in [
        "", " ", " 1", "2 ", "+0", "-0", "08x", "1_000", "1.0", "1\n", "４", "\0",
    ] {
        assert!(text.parse::<Nat>().is_err(), "{text:?}");
    }
    assert_eq!(n("00000"), Nat::default());
    assert_eq!(n("0000012"), Nat::from(12u32));
    for text in [
        "0",
        "1",
        "999999999",
        "1000000000",
        "4294967295",
        "4294967296",
        "1000000000000000000",
        "18446744073709551615",
        "18446744073709551616",
        "100000000000000000001",
        "1001001001001001001001001001001",
    ] {
        let x = n(&format!("000{text}"));
        assert_eq!(x.to_string(), text);
        assert_eq!(x.to_u32(), text.parse::<u32>().ok());
        assert_eq!(x.to_u64(), text.parse::<u64>().ok());
    }
}

#[test]
fn carry_and_borrow_across_word_and_limb_boundaries() {
    let one = Nat::from(1u32);
    let max = Nat::from(u64::MAX);
    let next = max.clone() + one.clone();
    assert!(next > max);
    assert_eq!(next.to_u64(), None);
    assert_eq!(next.clone() - one.clone(), max);
    assert_eq!(next.clone() - max.clone(), one);
    assert_eq!(max.clone() - next, Nat::default());
    for digits in [20, 21, 27, 28, 63, 129, 10_000] {
        let x = n(&"9".repeat(digits));
        let y = n(&format!("1{}", "0".repeat(digits)));
        assert!(max < x && x < y);
        assert_eq!(x.clone() + one.clone(), y);
        assert_eq!(y.clone() - one.clone(), x);
        assert_eq!(y.clone() - x.clone(), one);
        assert_eq!(x.clone() - y.clone(), Nat::default());
        assert_eq!(x.clone() * Nat::default(), Nat::default());
        assert_eq!(x.clone() * one.clone(), x);
        assert_eq!(y.clone() / one.clone(), y);
        assert_eq!(y % one.clone(), Nat::default());
    }
}

#[test]
fn ordered_by_magnitude_including_equal_length() {
    let values = [
        "0",
        "1",
        "1000000000",
        "18446744073709551615",
        "18446744073709551616",
        "18446744073709551617",
        "99999999999999999999",
        "100000000000000000000",
        "100000000000000000001",
        "100000000001000000000",
        "999999999999999999999999999",
        "1000000000000000000000000000",
    ]
    .map(n);
    for (i, a) in values.iter().enumerate() {
        for (j, b) in values.iter().enumerate() {
            assert_eq!(a.cmp(b), i.cmp(&j));
            assert_eq!(a == b, i == j);
        }
    }
}

#[test]
fn zero_divisor_never_returns_a_value() {
    let zero = Nat::default();
    for x in [zero.clone(), Nat::from(u32::MAX), n(&"8".repeat(500))] {
        assert_eq!(x.checked_div(&zero), None);
        assert_eq!(x.checked_rem(&zero), None);
    }
}

#[test]
#[should_panic(expected = "Nat division by zero")]
fn division_operator_rejects_zero() {
    let _ = Nat::from(7u32) / Nat::default();
}

#[test]
#[should_panic(expected = "Nat remainder by zero")]
fn remainder_operator_rejects_zero() {
    let _ = Nat::from(7u32) % Nat::default();
}

#[test]
fn machine_oracle_including_overflow() {
    let mut seed = 0x865c_8970_07af_7d0au64;
    let mut draw = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        u128::from(seed)
    };
    for _ in 0..512 {
        let a = draw();
        let b = draw().max(1);
        let x = Nat::from(a as u64);
        let y = Nat::from(b as u64);
        let product = x.clone() * y.clone();
        assert_eq!(product.to_string(), (a * b).to_string());
        assert_eq!((x.clone() + y.clone()).to_string(), (a + b).to_string());
        assert_eq!(
            (x.clone() - y.clone()).to_string(),
            a.saturating_sub(b).to_string()
        );
        let denominator = draw() * draw() + 1;
        let d = n(&denominator.to_string());
        assert_eq!(
            (product.clone() / d.clone()).to_string(),
            (a * b / denominator).to_string()
        );
        assert_eq!(
            (product.clone() % d).to_string(),
            (a * b % denominator).to_string()
        );
        assert_eq!(product.clone() / y.clone(), x);
        assert_eq!(product % y, Nat::default());
    }
}

#[test]
fn one_step_quotient_correction() {
    // For d = 10^27 + 1, the top two limbs omit the final one.
    // The trial digit at a multiple minus one is one too large.
    let d = n("1000000000000000000000000001");
    let one = Nat::from(1u32);
    for q in [2, 9, 999_999_999, 1_000_000_000, u64::MAX] {
        let digit = Nat::from(q);
        let x = d.clone() * digit.clone() - one.clone();
        assert_eq!(x.clone() / d.clone(), digit - one.clone());
        assert_eq!(x % d.clone(), d.clone() - one.clone());
    }
}

#[test]
fn fixed_independent_decimal_vectors() {
    // Python arbitrary-precision reference. Factorial exercises many promotions.
    let factorial = (1u32..=100).fold(Nat::from(1u32), |a, b| a * Nat::from(b));
    assert_eq!(
        factorial.to_string(),
        concat!(
        "933262154439441526816992388562667004907159682643816214685929638952175999",
        "93229915608941463976156518286253697920827223758251185210916864000000000000000000000000"
    )
    );

    // a = 10**142 + 79134928346091872635479257123457623
    // b = 10**88 + 186253189753160168584
    let a = n(&format!(
        "1{}79134928346091872635479257123457623",
        "0".repeat(107)
    ));
    let b = n(&format!("1{}186253189753160168584", "0".repeat(67)));
    let q = n(&"9".repeat(54));
    let r = n(
        "9999999999999813746810246839831416000000000000000000079134928346092058888669010283626207",
    );
    assert_eq!(a.checked_div(&b), Some(q.clone()));
    assert_eq!(a.checked_rem(&b), Some(r.clone()));
    assert_eq!(q * b + r, a);
}

#[test]
fn long_division_with_internal_zeros() {
    let b = n(&format!("1{}1", "0".repeat(4499)));
    let q = n(&"9".repeat(4500));
    let a = n(&"9".repeat(9000));
    assert_eq!(b.clone() * q.clone(), a);
    assert_eq!(a.clone() / b.clone(), q);
    assert_eq!(a % b, Nat::default());
}
