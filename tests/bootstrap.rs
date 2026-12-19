//! Recompile the optimization pass with itself, then compare the generated
//! Rust functions with unoptimized net execution and an independent oracle.
#[path = "../tools/bootstrap/codegen.rs"]
mod codegen;
#[path = "../src/mir/comparison.rs"]
mod comparison;

use sator::mir;

#[test]
fn comparison_pass_reproduces_itself() {
    let p = codegen::source().unwrap();
    let rust = codegen::generate(&p, true).unwrap();
    assert_eq!(rust, include_str!("../src/mir/comparison.rs"));
    assert_eq!(
        p.laws.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(),
        ["ordered_sound", "masks_sound"]
    );
}

#[test]
fn generated_comparisons_agree_with_unoptimized_nets() {
    let p = codegen::source().unwrap();
    let lower = |name| mir::lower(&p, p.function(name).unwrap(), false).unwrap();
    let order_fn = lower("decide_lt");
    let bits_fn = lower("disjoint");
    let order = mir::Net::compile(&order_fn).unwrap();
    let bits = mir::Net::compile(&bits_fn).unwrap();
    let words = [
        0,
        1,
        2,
        3,
        0x55555555,
        0xaaaaaaaa,
        0x7fffffff,
        0x80000000,
        u32::MAX - 1,
        u32::MAX,
    ];
    for a in words {
        for b in words {
            for c in words {
                for d in words {
                    let pair = [a, b, c, d];
                    let lt = comparison::decide_lt(a, b, c, d);
                    let neq = comparison::disjoint(a, b, c, d);
                    assert_eq!(order.reduce(&pair), Ok(lt));
                    assert_eq!(bits.reduce(&pair), Ok(u32::from(neq)));
                    if a <= b && c <= d {
                        let expected = if b < c {
                            1
                        } else if d <= a {
                            0
                        } else {
                            2
                        };
                        assert_eq!(lt, expected);
                    }
                    assert_eq!(neq, (a & !d) | (c & !b) != 0);
                }
            }
        }
    }
}
