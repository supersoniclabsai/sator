mod support;
use support::{Scratch, SATOR};
const AREPO: &str = env!("CARGO_BIN_EXE_arepo");
const OPERA: &str = env!("CARGO_BIN_EXE_opera");
const TENET: &str = env!("CARGO_BIN_EXE_tenet");

#[test]
fn local_package_lifecycle() {
    let work = Scratch::new("arepo");
    for (binary, name) in [
        (AREPO, "arepo"),
        (SATOR, "sator"),
        (OPERA, "opera"),
        (TENET, "tenet"),
    ] {
        let v = work.run(binary, &["--version"], true);
        assert_eq!(
            v,
            format!("{name} {}\n", env!("CARGO_PKG_VERSION")).as_bytes()
        );
    }
    work.run(AREPO, &["new", "../outside"], false);
    work.run(AREPO, &["new", "demo"], true);
    work.file(
        "demo/main.sator",
        "require \"lib\"\ndef main():U32\n twice(41)\nend\n",
    );
    work.file("demo/lib.sator", "def twice(x:U32):U32\n x + x\nend\n");
    work.run(AREPO, &["new", "demo"], false);
    let listing = String::from_utf8(work.run(AREPO, &["list", "demo"], true)).unwrap();
    assert_eq!(listing.lines().count(), 3);
    assert!(
        listing.starts_with("demo v0.1.0\n")
            && listing.contains("lib.sator")
            && listing.contains("main.sator")
    );
    work.run(AREPO, &["check", "demo"], true);
    work.run(OPERA, &["build", "demo"], true);
    let binary = format!("demo/build/demo{}", std::env::consts::EXE_SUFFIX);
    assert!(work.0.join(binary).is_file());
    assert_eq!(work.run(SATOR, &["run", "demo"], true), b"82\n");
    work.run(TENET, &["build", "demo"], false);
    work.run(TENET, &["prove", "demo"], false);
    work.run(AREPO, &["run", "demo"], false);
    work.file("demo/lib.sator", "require \"main\"\n");
    work.run(AREPO, &["list", "demo"], false);
}
