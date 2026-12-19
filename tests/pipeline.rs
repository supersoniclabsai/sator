use sator::{hir, mir};

#[test]
fn saturation_all_stages() {
    let p = hir::parse(&[("soma.sator", include_str!("../examples/soma.sator"))]).unwrap();
    for opt in [false, true] {
        let main = mir::lower(&p, p.function("main").unwrap(), opt).unwrap();
        assert_eq!(mir::reduce(&main, &[]).unwrap(), 42);
        let add = mir::lower(&p, p.function("soma_saturada").unwrap(), opt).unwrap();
        let law = mir::lower(&p, &p.laws[0], opt).unwrap();
        let add = mir::Net::compile(&add).unwrap();
        let law = mir::Net::compile(&law).unwrap();
        for i in [0u32, 1, 42, u32::MAX / 2, 1 << 31, u32::MAX - 1, u32::MAX] {
            for j in [0u32, 1, 42, 1 << 31, u32::MAX] {
                assert_eq!(add.reduce(&[i, j]).unwrap(), i.saturating_add(j));
                assert_eq!(law.reduce(&[i, j]).unwrap(), 1);
            }
        }
    }
}
