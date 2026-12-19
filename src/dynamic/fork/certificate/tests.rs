use super::*;
use crate::dynamic::fork::cases::*;

fn compile(src: &str) -> Module {
    crate::hir::net::parse(&[("sample.sator", src)]).unwrap()
}

#[test]
fn proof_choice_is_closed_over_reachable_definitions() {
    let reachable =
        format!("{TREE}\n{HIGHER}").replace("\nnet def main(n : U32)", "\nnet def hidden(n : U32)");
    let m = compile(&reachable);
    let certificate = m.fork_obligations("main").unwrap();
    assert!(!certificate.script().contains("hidden"));
    assert!(certificate.script().contains("theorem stSchedule"));
    assert!(m.fork_obligations("hidden").is_err());
    assert!(m.fork_obligations("unknown").is_err());
    for source in [CHAIN, HIGHER, "net def main(n:U32):U32\n  n\nend"] {
        assert!(compile(source).fork_obligations("main").is_err());
    }
}

#[test]
fn compare_the_schedule_to_a_second_pass_over_source_wires() {
    let m = compile(TREE);
    let checked = || plan(&m, m.names["main"]).unwrap();
    let mut p = checked();
    let defs = &mut p.defs;
    let frame = defs.iter_mut().find(|d| d.calls.len() == 2).unwrap();
    frame.calls[1].out = frame.calls[0].out;
    assert!(p.check_partition(&m).is_err());

    let mut p = checked();
    let frame = p.defs.iter_mut().find(|d| d.calls.len() == 2).unwrap();
    frame.finish.last_mut().unwrap().inputs.swap(0, 1);
    assert!(p.check_partition(&m).is_err());

    let mut p = checked();
    let c = p
        .defs
        .iter_mut()
        .flat_map(|d| &mut d.calls)
        .find(|c| c.branch.is_some())
        .unwrap();
    let (guard, other) = c.branch.unwrap();
    c.branch = Some((guard + 1, other));
    assert!(p.check_partition(&m).is_err());

    let mut p = checked();
    let frame = p.defs.iter_mut().find(|d| d.calls.len() == 2).unwrap();
    frame.calls[1].target = usize::MAX;
    assert!(p.check_partition(&m).is_err());

    let mut p = checked();
    let frame = p.defs.iter_mut().find(|d| d.calls.len() == 2).unwrap();
    let join = frame.finish.pop().unwrap();
    let phase = frame
        .phases
        .iter_mut()
        .rfind(|x| **x == Phase::Join)
        .unwrap();
    *phase = Phase::Setup;
    frame.init.push(join);
    assert!(p.check_partition(&m).unwrap_err().contains("dependency"));
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn kernel_checks_every_frame_including_the_order_of_a_subtraction() {
    for src in [FIB, TREE, PARITY] {
        let m = compile(src);
        let p = plan(&m, m.names["main"]).unwrap();
        let proof = m.fork_obligations("main").unwrap();
        assert_eq!(proof.laws().len(), p.defs.len());
        proof.verify().unwrap();
    }
    let m = compile(TREE);
    let mut p = plan(&m, m.names["main"]).unwrap();
    let frame = p.defs.iter_mut().find(|d| d.calls.len() == 2).unwrap();
    frame.finish.last_mut().unwrap().inputs.swap(0, 1);
    // Bypass the Rust check in this test to exercise the Lean replay by itself.
    let bad = p.evidence(&m).unwrap();
    assert!(bad.verify().unwrap_err().contains("unproved obligations"));
    // Both lists agree here. The second call reads the output of its sibling.
    let mut forged = m.fork_obligations("main").unwrap();
    forged.text.push_str(
        "
example : Correct
  [⟨.spawn, 5, [0], [1], [2]⟩, ⟨.spawn, 5, [0], [2], [3]⟩]
  [] [⟨.spawn, 5, [0], [1], [2]⟩, ⟨.spawn, 5, [0], [2], [3]⟩] [] :=
  sound (by decide +kernel)\n",
    );
    assert!(forged
        .verify()
        .unwrap_err()
        .contains("unproved obligations"));
}
