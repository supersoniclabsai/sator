use crate::dynamic::{fork::cases::*, Limits, Module};

fn compile(src: &str) -> Module {
    crate::hir::net::parse(&[("net.sator", src)]).unwrap()
}

#[test]
fn ordered_subtrees_have_real_device_steps() {
    for source in [TREE, FIB, PARITY, SPIN] {
        let m = compile(source);
        let ptx = m.ptx("main", Limits::default()).unwrap();
        assert!(ptx.contains(".entry st_net_open("));
        assert!(ptx.contains(".entry st_net_walk("));
        assert!(ptx.contains(".entry st_net_join("));
        assert!(ptx.contains("atom.global.add.u32 %old, [%meta+4], 2;"));
        assert!(ptx.contains("activemask.b32"));
        assert!(ptx.contains("mad.wide.u32 %child"));
        assert!(ptx.contains("bra POP;"));
        assert!(ptx.contains("bra DISPATCH;"));
        assert!(ptx.contains("bra FUEL;"));
        assert!(ptx.contains("bra SPACE;"));
        assert!(ptx.contains("selp.u32") || source == SPIN);
    }
}

#[test]
fn rejects_non_independent_calls_and_bad_capacity() {
    for code in [CHAIN, HIGHER] {
        assert!(compile(code).ptx("main", Limits::default()).is_err());
    }
    let m = compile(FIB);
    assert!(m.ptx("missing", Limits::default()).is_err());
    for budget in [
        Limits {
            steps: 0,
            nodes: 8192,
        },
        Limits {
            steps: 512,
            nodes: 1,
        },
        Limits {
            steps: 8,
            nodes: 65537,
        },
    ] {
        assert!(m.ptx("main", budget).is_err());
    }
    assert!(m.gpu_host("main", Limits::default(), &[0; 64]).is_err());
}

#[test]
fn driver_binds_entries_and_validates_public_arguments() {
    let m = compile("net def main(x : Bool) : Bool\n  x\nend");
    let mut stub = [0; 64];
    stub[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    stub[7..9].copy_from_slice(&[51, 7]);
    stub[16..20].copy_from_slice(&[2, 0, 190, 0]);
    stub[48] = 75;
    let host = m.gpu_host("main", Limits::default(), &stub).unwrap();
    assert!(host.contains("unsigned BoolInputs = 1u;"));
    assert!(host.contains("unsigned BoolOutput = 1u;"));
    assert!(host.contains("cuModuleLoadData"));
    assert!(host.contains("cuDevicePrimaryCtxRelease"));
    assert!(host.contains("cuStreamSynchronize"));
    assert!(host.contains("ROTAS_NET_GPU_STATS"));
    assert_eq!(host.matches("cuLaunchKernel").count(), 1);
    assert!(!host.contains("nvrtc"));
    stub[7..9].copy_from_slice(&[65, 8]);
    assert!(m.gpu_host("main", Limits::default(), &stub).is_err());
    stub[48..50].copy_from_slice(&[4, 75]);
    assert!(m.gpu_host("main", Limits::default(), &stub).is_ok());
}
