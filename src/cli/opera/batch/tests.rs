use super::*;

fn method() -> Function {
    Function {
        name: "pick".into(),
        params: vec![("a".into(), Ty::U32), ("b".into(), Ty::Bool)],
        ret: Ty::Bool,
        body: Vec::new(),
        result: 1,
    }
}

#[test]
fn matching_symbols_and_private_images() {
    let f = method();
    assert!(bindings(&f, false).unwrap().contains("int st_batch_pick("));
    assert!(bindings(&f, true).unwrap().contains("fn st_batch_pick("));
    let s = host(&f, &[2, 8, 19], true).unwrap();
    assert!(s.contains("st_kernel[] = \"st_pick\";"));
    assert!(s.contains("st_bits[] = {\n0,1,\n0};"));
    assert!(s.contains("2,8,19,"));
    assert_eq!(s.matches("int main(").count(), 1);
    assert!(!host(&f, &[9], false).unwrap().contains("int main("));
    for name in ["", "\"", "a?b", "_x", "x__x", "way_too_long_for_a_name"] {
        let mut f = method();
        f.name = name.into();
        assert!(bindings(&f, true).is_err());
        assert!(host(&f, &[1], false).is_err());
    }
}

#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
#[test]
fn errors_do_not_publish_and_cleanup_is_attempted() {
    use std::{fs, process::Command};
    let folder = crate::cli::opera::Stage::new().unwrap();
    let src = host(&method(), &[2, 8, 19], false)
        .unwrap()
        .replace("#include <cuda.h>", include_str!("tests/mock.c"));
    fs::write(
        folder.0.join("module.c"),
        src + include_str!("tests/faults.c"),
    )
    .unwrap();
    let cc = Command::new("cc")
        .current_dir(&folder.0)
        .args([
            "-std=c11", "-Wall", "-Wextra", "-Werror", "-O2", "module.c", "-o", "program",
        ])
        .output()
        .unwrap();
    assert!(
        cc.status.success(),
        "{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    assert!(Command::new(folder.0.join("program"))
        .status()
        .unwrap()
        .success());
}
