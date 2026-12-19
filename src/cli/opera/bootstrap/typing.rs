//! Synthetic malformed records reach the SATOR writer directly, bypassing
//! the host validator. Each fixture is structurally valid before mutation.
use super::*;

fn raw(record: [u32; 4], out: u32) -> Vec<u8> {
    // sample(a: U32, b: U32, flag: Bool), one instruction, result ID 3.
    [1, 3, 1, 3, out, 102, 0, 0, 1]
        .into_iter()
        .chain(record)
        .flat_map(u32::to_le_bytes)
        .collect()
}

#[test]
fn invalid_mir_types_fail_in_the_sator_writer() {
    for (case, record, out) in [
        ("mixed operands", [3, 0, 2, 0], 0),
        ("boolean arithmetic", [3, 2, 2, 0], 0),
        ("boolean order", [11, 2, 2, 0], 1),
        ("word guard", [2, 0, 0, 1], 0),
        ("different branches", [2, 2, 0, 2], 0),
        ("result mismatch", [9, 0, 1, 0], 0),
        ("forward reference", [4, 0, 3, 0], 0),
    ] {
        let err = emit(&raw(record, out)).unwrap_err();
        assert!(err.contains("SATOR backend rejected MIR"), "{case}: {err}");
    }
}

#[test]
fn boolean_bits_and_equality_are_supported() {
    for record in [[6, 2, 2, 0], [10, 2, 2, 0]] {
        let result = emit(&raw(record, 1)).unwrap();
        assert!(result.starts_with(b"\0asm"));
    }
}
