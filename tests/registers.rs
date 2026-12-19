//! A certificate must cover the native artifacts the normal driver emits.
use sator::{hir, mir, native, prove};

const SOURCE: &str = include_str!("support/registers.sator");
const METHODS: [&str; 7] = [
    "short",
    "swapped",
    "choices",
    "pressure",
    "spill",
    "predicate",
    "positions",
];

fn artifacts(entry: &str, optimized: bool) -> prove::Translations {
    let p = hir::parse(&[("registers.sator", SOURCE)]).unwrap();
    let f = mir::lower(&p, p.function(entry).unwrap(), optimized).unwrap();
    let certified = prove::backends_with_registers(&p, &f, optimized).unwrap();
    let frame = native::stack_body(&f).unwrap();
    assert_eq!(certified.x86 == frame, !optimized, "{entry}");
    assert_eq!(
        certified
            .proof
            .script()
            .contains("def stPlan : Native.Plan := .stack"),
        !optimized
    );
    if optimized {
        assert_eq!(certified.x86, native::body(&f).unwrap());
        assert!(certified.x86.len() < frame.len(), "{entry}");
    }
    for (target, image) in [
        (native::Target::Linux, &certified.elf),
        (native::Target::Windows, &certified.pe),
    ] {
        assert_eq!(
            image,
            &native::executable_with_registers(&f, target, optimized).unwrap()
        );
    }
    assert_eq!(
        certified.elf_object,
        native::elf_object(&f, optimized).unwrap()
    );
    assert_eq!(
        certified.coff_object,
        native::coff_object(&f, optimized).unwrap()
    );
    for (name, file) in [
        ("stELF", &certified.elf_object),
        ("stCOFF", &certified.coff_object),
    ] {
        let field = format!("def {name} : List Nat := {file:?}");
        assert!(certified.proof.script().lines().any(|line| line == field));
    }
    for (name, file) in [("stLinux", &certified.elf), ("stWindows", &certified.pe)] {
        let prefix = format!("noncomputable def {name} : List (List Nat) := ");
        let chunks = certified
            .proof
            .script()
            .lines()
            .find_map(|line| line.strip_prefix(&prefix))
            .unwrap();
        let bytes = chunks
            .split(|ch: char| !ch.is_ascii_digit())
            .filter(|part| !part.is_empty())
            .map(|part| part.parse::<u8>().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(&bytes, file, "{entry} {name}");
    }
    certified
}

fn offset_boundaries() -> prove::Translations {
    let params = (0..33)
        .map(|i| format!("a{i}:U32"))
        .collect::<Vec<_>>()
        .join(",");
    let source = format!("def offsets({params}):U32\n a0 + a31 + a32\nend\n");
    let p = hir::parse(&[("offsets.sator", &source)]).unwrap();
    let f = mir::lower(&p, &p.functions[0], true).unwrap();
    prove::backends(&p, &f).unwrap()
}

#[test]
fn compact_displacements_and_private_spill_slots() {
    let body = offset_boundaries().x86;
    assert!(body.starts_with(&[
        0x8b, 0x04, 0x24, // eax from [rsp]
        0x8b, 0x4c, 0x24, 124, // ecx from [rsp+124]
        0x8b, 0x94, 0x24, 128, 0, 0, 0, // edx from [rsp+128]
    ]));
    // More than six inputs can be read on demand without any spill.
    assert!(!artifacts("pressure", true).x86.contains(&0x89));
    let body = artifacts("spill", true).x86;
    let slots = |op| {
        body.windows(4)
            .filter(move |b| b[0] == op && b[1] & 0xc7 == 0x44 && b[2] == 0x24)
            .map(|b| b[3])
            .collect::<Vec<_>>()
    };
    let stores = slots(0x89);
    let loads = slots(0x8b);
    assert!(!stores.is_empty());
    for (i, &slot) in stores.iter().enumerate() {
        assert!(slot >= 4 && slot % 4 == 0);
        assert!(!stores[..i].contains(&slot));
        assert!(loads.contains(&slot));
    }
}

#[test]
fn same_machine_code_for_both_abis_and_allocation_modes() {
    for entry in METHODS {
        artifacts(entry, true);
        artifacts(entry, false);
    }
}

#[test]
fn signed_immediates_rex_and_reversed_conditions_are_exercised() {
    let body = artifacts("short", true).x86;
    for pattern in [
        &[0x45, 0x6b, 0xd2, 0x80][..],               // imul r10d,r10d,-128
        &[0x45, 0x69, 0xc9, 0x7f, 0xff, 0xff, 0xff], // imul r9d,r9d,-129
        &[0x41, 0x0f, 0x92, 0xc0, 0x45, 0x0f, 0xb6, 0xc0], // setb r8b, movzx
    ] {
        assert!(body.windows(pattern.len()).any(|s| s == pattern));
    }
    let plain = artifacts("choices", true);
    let inverted = artifacts("short", true);
    assert!(plain.proof.script().contains("⟨false,true⟩"));
    assert!(inverted.proof.script().contains("⟨true,true⟩"));
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn proof_kernel_checks_the_actual_register_and_frame_paths() {
    for entry in METHODS {
        artifacts(entry, true)
            .proof
            .verify()
            .unwrap_or_else(|err| panic!("{entry}: {err}"));
    }
    artifacts("short", false).proof.verify().unwrap();
    offset_boundaries().proof.verify().unwrap();
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn proof_kernel_checks_full_arity_boolean_text_and_images() {
    let params = (0..127)
        .map(|i| format!("a{i}:Bool"))
        .collect::<Vec<_>>()
        .join(",");
    let source = format!("def wide({params}):Bool\n a0\nend\n");
    let program = hir::parse(&[("wide.sator", &source)]).unwrap();
    let method = mir::lower(&program, &program.functions[0], true).unwrap();
    prove::backends(&program, &method)
        .unwrap()
        .proof
        .verify()
        .unwrap();
}
