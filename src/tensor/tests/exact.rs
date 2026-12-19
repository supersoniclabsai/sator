//! Word fixtures are independent of the host's choice of NaN payload.
use super::*;

const NAN: u32 = 0x7fc0_0000;
const INF: u32 = 0x7f80_0000;
const SIGN: u32 = 0x8000_0000;
const ONE: u32 = 0x3f80_0000;
const HALF: u32 = 0x3f00_0000;

fn check(source: &str, inputs: &[&[u32]], expected: &[u32]) {
    let f = parse(&[("exact.sator", source)])
        .unwrap()
        .functions
        .remove(0);
    let data: Vec<Vec<_>> = inputs
        .iter()
        .map(|words| words.iter().copied().map(f32::from_bits).collect())
        .collect();
    let args: Vec<_> = data.iter().map(Vec::as_slice).collect();
    let mut out = vec![f32::from_bits(0xdead_beef); expected.len()];
    let mut scratch = vec![f32::from_bits(0xffff_ffff); f.workspace_len() + 1];
    assert_eq!(bits(&f.run(&args).unwrap()), expected, "{source}");
    f.run_into(&args, &mut out, &mut scratch).unwrap();
    assert_eq!(bits(&out), expected, "{source}");
    assert_eq!(scratch.last().unwrap().to_bits(), 0xffff_ffff);
    for (original, words) in inputs.iter().zip(&data) {
        assert_eq!(*original, bits(words));
    }
    let cuda = f.emit_cuda().unwrap();
    assert!(cuda.contains("--ftz=false --fmad=false"));
    assert!(cuda.contains("__float_as_uint(x)"));
    assert!(cuda.contains("__uint_as_float("));
    assert!(cuda.contains("0x7fc00000u"));
    assert_eq!(cuda.matches("st_publish(").count(), 2);
    if f.kernel_count() == 0 {
        assert!(cuda.contains("st_copy<<<"));
        assert!(!cuda.contains("cudaMemcpyAsync"));
    }
    #[cfg(target_os = "linux")]
    native::verify_words(&f, &data, expected);
}

#[test]
fn direct_return_keeps_non_nan_bits_including_partial_blocks() {
    let words = [
        0,
        SIGN,
        1,
        SIGN | 1,
        0x007f_ffff,
        0x807f_ffff,
        0x0080_0000,
        0x8080_0000,
        0x7f7f_ffff,
        0xff7f_ffff,
        INF,
        SIGN | INF,
        NAN,
        0xffd2_3456,
        0x7f80_0001,
        0xff80_0001,
    ];
    let mut payload = words.repeat(16);
    payload.push(0xffff_ffff);
    let mut expected = payload.clone();
    for row in expected.as_chunks_mut::<16>().0 {
        row[12..].fill(NAN);
    }
    expected[256] = NAN;
    check(
        "def id(a:Tensor(F32,1,1), b:Tensor(F32,1,257)):Tensor(F32,1,257)\nb\nend",
        &[&[ONE], &payload],
        &expected,
    );
}

#[test]
fn transpose_activation_and_intermediate_storage() {
    let x = [
        SIGN,
        1,
        SIGN | 1,
        0xff80_1234,
        0x7f80_0001,
        SIGN | INF,
        INF,
        0,
    ];
    check(
        "def flip(x:Tensor(F32,2,4)):Tensor(F32,4,2)\ntranspose(x)\nend",
        &[&x],
        &[SIGN, NAN, 1, SIGN | INF, SIGN | 1, INF, NAN, 0],
    );
    check(
        "def gate(x:Tensor(F32,2,4)):Tensor(F32,4,2)\nrelu(transpose(x))\nend",
        &[&x],
        &[0, NAN, 1, 0, 0, INF, NAN, 0],
    );
}

#[test]
fn arithmetic_keeps_subnormals_signs_and_ties_to_even() {
    check(
        "def half(x:Tensor(F32,1,9), y:Tensor(F32,1,1)):Tensor(F32,1,9)\nmul(x,y)\nend",
        &[
            &[SIGN, 0, 1, 3, 5, 0x0080_0000, 0x8080_0000, 0xffaa_1234, INF],
            &[HALF],
        ],
        &[SIGN, 0, 0, 2, 2, 0x0040_0000, 0x8040_0000, NAN, INF],
    );
    check(
        "def diff(x:Tensor(F32,1,4), y:Tensor(F32,1,4)):Tensor(F32,1,4)\nsub(x,y)\nend",
        &[&[SIGN, INF, 1, 0xffc0_1234], &[0, INF, 0, ONE]],
        &[SIGN, NAN, 1, NAN],
    );
    check(
        "def plus(x:Tensor(F32,1,4), y:Tensor(F32,1,4)):Tensor(F32,1,4)\nadd(x,y)\nend",
        &[&[SIGN, INF, 1, 0xffc0_1234], &[SIGN, SIGN | INF, 1, ONE]],
        &[SIGN, NAN, 2, NAN],
    );
}

#[test]
fn ordered_sums_and_fused_epilogue_publish_once() {
    let x = [0x4b80_0000, INF, 1, ONE, SIGN | INF, 1, 0xcb80_0000, 0, 1];
    // 2^24 + 1 rounds back to 2^24. Adding in another order can yield 1.
    check(
        "def rows(x:Tensor(F32,3,3)):Tensor(F32,1,3)\nsum_rows(x)\nend",
        &[&x],
        &[0, NAN, 3],
    );
    check(
        "def cols(x:Tensor(F32,3,3)):Tensor(F32,3,1)\nsum_cols(transpose(x))\nend",
        &[&x],
        &[0, NAN, 3],
    );
    // (1 + 2^-23) * (1 - 2^-23) rounds to 1 before adding -1.
    // Contracting the second multiply and add would give -2^-46.
    check(
        "def dot(x:Tensor(F32,1,2), w:Tensor(F32,2,2)):Tensor(F32,1,2)\nmatmul(x,w)\nend",
        &[&[ONE, ONE + 1], &[SIGN | ONE, 0xff81_2345, ONE - 2, ONE]],
        &[0, NAN],
    );
    check(
        "def fused(x:Tensor(F32,1,2), w:Tensor(F32,2,4), b:Tensor(F32,1,4)):Tensor(F32,1,4)
        relu(add(matmul(x,w),b))
        end",
        &[
            &[0, ONE],
            &[INF, ONE, ONE, ONE, ONE, 1, SIGN | ONE, INF],
            &[0, 0, SIGN, SIGN | INF],
        ],
        &[NAN, 1, 0, NAN],
    );
}
