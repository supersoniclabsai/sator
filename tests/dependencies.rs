mod support;
use std::fs;
use std::path::PathBuf;
use support::{Scratch, SATOR};

const AREPO: &str = env!("CARGO_BIN_EXE_arepo");
const OPERA: &str = env!("CARGO_BIN_EXE_opera");

fn vendor_file(t: &Scratch, project: &str, name: &str) -> PathBuf {
    fs::read_dir(t.0.join(project).join("vendor"))
        .unwrap()
        .map(|item| item.unwrap().path())
        .find(|p| p.file_name().unwrap().to_str().unwrap().starts_with(name))
        .unwrap()
}

#[test]
fn local_package_is_self_contained_and_pinned() {
    let t = Scratch::new("pin");
    t.run(AREPO, &["new", "math", "--lib"], true);
    t.file(
        "math/lib.sator",
        "require \"factor\"\ndef twice(x:U32):U32\n x * factor()\nend\n",
    );
    t.file("math/factor.sator", "def factor():U32\n 2\nend\n");
    t.file("math/unused.sator", "invalid input");
    t.run(SATOR, &["new", "demo"], true);
    let manifest = t.0.join("demo/sator.sator");
    let original = fs::read(&manifest).unwrap();
    t.file("demo/main.sator", "def main():U32\n twice(21)\nend");
    let add = ["add", "--path", "math", "--project", "demo"];
    t.run(SATOR, &add, true);
    let pinned = fs::read_to_string(&manifest).unwrap();
    assert!(pinned.contains("dependency \"math@0.1.0\", \""));
    assert!(!pinned.contains(t.0.to_str().unwrap()));
    t.run(AREPO, &add, true);
    assert_eq!(fs::read_to_string(&manifest).unwrap(), pinned);
    t.file("math/factor.sator", "def factor():U32\n 3\nend");
    assert_eq!(t.run(SATOR, &["run", "demo"], true), b"42\n");
    t.run(AREPO, &add, true);
    assert_eq!(t.run(SATOR, &["run", "demo"], true), b"63\n");
    fs::write(&manifest, pinned).unwrap();
    fs::rename(t.0.join("math"), t.0.join("offline")).unwrap();
    assert_eq!(
        t.run(AREPO, &["tree", "demo"], true),
        b"demo v0.1.0\n  math v0.1.0\n"
    );
    t.run(OPERA, &["check", "demo"], true);
    t.run(SATOR, &["test", "demo"], true);
    t.run(OPERA, &["build", "demo"], true);
    t.run(SATOR, &["install", "demo", "--root", "tools"], true);
    assert_eq!(t.run("./tools/bin/demo", &[], true), b"42\n");
    t.run(SATOR, &["run", "demo/main.sator"], false);
    t.run(AREPO, &["remove", "math", "--project", "demo"], true);
    assert_eq!(fs::read(manifest).unwrap(), original);
    t.run(SATOR, &["check", "demo"], false);
    t.run(SATOR, &["remove", "math", "--project", "demo"], false);
}

#[test]
fn diamond_uses_one_snapshot_and_disallows_a_conflicting_revision_or_cycle() {
    let t = Scratch::new("diamond");
    for name in ["base", "left", "right"] {
        t.run(AREPO, &["new", name, "--lib"], true);
    }
    for name in ["left", "right"] {
        t.run(AREPO, &["add", "base", "--project", name], true);
        t.file(
            &format!("{name}/lib.sator"),
            &format!("def {name}(x:U32):U32\n twice(x)\nend\n"),
        );
    }
    t.run(AREPO, &["init", "--name", "sum"], true);
    t.file("main.sator", "def main():U32\n left(10) + right(11)\nend");
    t.run(SATOR, &["add", "left"], true);
    t.run(SATOR, &["add", "right"], true);
    let metadata: serde_json::Value =
        serde_json::from_slice(&t.run(AREPO, &["metadata"], true)).unwrap();
    assert_eq!(
        metadata["dependencies"],
        serde_json::json!(["left", "right"])
    );
    assert_eq!(metadata["packages"].as_array().unwrap().len(), 3);
    let base = &metadata["packages"][0];
    assert_eq!(base["name"], "base");
    assert_eq!(base["sha256"].as_str().unwrap().len(), 64);
    assert!(t.0.join(base["source"].as_str().unwrap()).is_file());
    assert_eq!(
        t.run(AREPO, &["tree"], true),
        b"sum v0.1.0\n  left v0.1.0\n    base v0.1.0\n  right v0.1.0\n    base v0.1.0 (*)\n"
    );
    assert_eq!(
        String::from_utf8(t.run(AREPO, &["list"], true))
            .unwrap()
            .lines()
            .count(),
        5
    );
    t.run(SATOR, &["test"], true);
    let manifest = t.0.join("sator.sator");
    let annotated = fs::read_to_string(&manifest)
        .unwrap()
        .replace("\ndependency \"right@", "  # reviewed\ndependency \"right@")
        .replace('\n', "\r\n");
    fs::write(&manifest, &annotated).unwrap();
    t.run(SATOR, &["add", "left"], true);
    assert_eq!(fs::read_to_string(&manifest).unwrap(), annotated);
    let before = fs::read(&manifest).unwrap();
    let base = t.0.join("base/sator.sator");
    let old = fs::read(&base).unwrap();
    t.run(SATOR, &["add", "left", "--project", "base"], false);
    assert_eq!(fs::read(base).unwrap(), old);
    t.file("base/lib.sator", "def twice(x:U32):U32\n 0\nend");
    t.run(SATOR, &["add", "base", "--project", "right"], true);
    t.run(SATOR, &["add", "right"], false);
    assert_eq!(fs::read(manifest).unwrap(), before);
    assert_eq!(t.run(SATOR, &["run"], true), b"42\n");
}

#[test]
fn updating_keeps_manifest_comments_and_respects_a_concurrent_editor() {
    let t = Scratch::new("edit");
    t.run(AREPO, &["new", "math", "--lib"], true);
    t.run(AREPO, &["init", "--name", "app"], true);
    t.run(AREPO, &["add", "math"], true);
    let path = t.0.join("sator.sator");
    let text = fs::read_to_string(&path).unwrap();
    let original = format!("{}  # needed by main\r\n", text.trim_end());
    fs::write(&path, &original).unwrap();
    t.file("math/lib.sator", "def twice(x:U32):U32\n 2*x\nend\n");
    t.file(".sator.sator.new", "in progress");
    t.run(SATOR, &["add", "math"], false);
    assert_eq!(fs::read_to_string(&path).unwrap(), original);
    let staged = t.0.join(".sator.sator.new");
    assert_eq!(fs::read_to_string(&staged).unwrap(), "in progress");
    fs::remove_file(staged).unwrap();
    t.run(SATOR, &["add", "math"], true);
    let updated = fs::read_to_string(path).unwrap();
    assert_ne!(updated, original);
    assert!(updated.ends_with("  # needed by main\r\n"));
}

#[test]
fn corruption_fails_closed_for_every_consumer_and_does_not_overwrite_files() {
    let t = Scratch::new("pin-corruption");
    t.run(SATOR, &["new", "math", "--lib"], true);
    t.run(SATOR, &["init", "--name", "app"], true);
    t.run(SATOR, &["add", "math"], true);
    let vendored = vendor_file(&t, ".", "math-");
    fs::write(&vendored, "def twice(x:U32):U32\n 0\nend").unwrap();
    for command in ["list", "tree", "metadata", "check", "test", "run", "build"] {
        t.run(SATOR, &[command], false);
    }
    t.run(SATOR, &["install", "--root", "tools"], false);
    t.run(SATOR, &["add", "math"], false);
    assert_eq!(
        fs::read_to_string(&vendored).unwrap(),
        "def twice(x:U32):U32\n 0\nend"
    );
    fs::remove_file(&vendored).unwrap();
    t.run(AREPO, &["check"], false);
    t.run(AREPO, &["remove", "math"], true);
    t.run(AREPO, &["check"], true);
    t.run(AREPO, &["add", "math"], true);
    t.run(AREPO, &["check"], true);
}

#[test]
fn invalid_imports_never_change_the_consuming_manifest() {
    let t = Scratch::new("rejected-package");
    t.run(SATOR, &["new", "math", "--lib"], true);
    t.run(SATOR, &["init", "--name", "app"], true);
    let manifest = t.0.join("sator.sator");
    let original = fs::read(&manifest).unwrap();
    for settings in [
        "verify",
        "emit :proof",
        "emit :certificate",
        "link \"x.o\"",
        "contract \"lib\"",
    ] {
        t.file(
            "math/sator.sator",
            &format!(
                "build do\n name \"math\"\n version \"1.0.0\"\n source \"lib\"\n {settings}\nend"
            ),
        );
        t.run(SATOR, &["add", "math"], false);
        assert_eq!(fs::read(&manifest).unwrap(), original);
    }
    t.file(
        "math/sator.sator",
        "build do\n name \"math\"\n version \"1.0.0\"\n source \"lib\"\nend",
    );
    for bad in [
        "require \"../main\"\n",
        "def f():U32\n true\nend",
        "extern c f():U32",
        "build do\nend",
    ] {
        t.file("math/lib.sator", bad);
        t.run(SATOR, &["add", "math"], false);
        assert_eq!(fs::read(&manifest).unwrap(), original);
    }
    let hash = "a".repeat(64);
    for bad in [
        format!("dependency \"../math@1.0.0\", \"{hash}\""),
        format!("dependency \"math@1\", \"{hash}\""),
        "dependency \"math@1.0.0\", \"x\"".into(),
    ] {
        t.file("sator.sator", &format!("build do\nend\n{bad}\n"));
        t.run(SATOR, &["check"], false);
    }
}

#[cfg(unix)]
#[test]
fn refuse_symbolic_links_in_managed_directories() {
    use std::os::unix::fs::symlink;
    let t = Scratch::new("package-links");
    t.run(SATOR, &["new", "math", "--lib"], true);
    t.run(SATOR, &["init", "--name", "app"], true);
    let other = t.0.join("elsewhere");
    fs::create_dir(&other).unwrap();
    for path in ["vendor", "bin", "build"] {
        symlink(&other, t.0.join(path)).unwrap();
    }
    t.run(SATOR, &["add", "math"], false);
    t.run(SATOR, &["install", "--root", "."], false);
    t.run(SATOR, &["build"], false);
    assert!(fs::read_dir(other).unwrap().next().is_none());
    symlink("../math/lib.sator", t.0.join("tests/sneaky.sator")).unwrap();
    t.run(SATOR, &["test"], false);
}

#[test]
fn github_requires_tags_and_builds_offline() {
    let t = Scratch::new("github");
    t.run(SATOR, &["new", "demo"], true);
    t.run(AREPO, &["new", "math", "--lib"], true);
    let git = |args: &[&str]| {
        let mut cmd = vec![
            "-C",
            "math",
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.org",
            "-c",
            "commit.gpgsign=false",
        ];
        cmd.extend(args);
        t.run("git", &cmd, true)
    };
    git(&["init"]);
    t.file("math/lib.sator", "def answer():U32\n 42\nend\n");
    git(&["add", "."]);
    git(&["commit", "-m", "first"]);
    git(&["tag", "v1"]);
    t.file("math/lib.sator", "def answer():U32\n 43\nend\n");
    git(&["commit", "-am", "second"]);
    t.file("demo/main.sator", "def main():U32\n answer()\nend\n");
    let import = |cmd: &str, spec: &str, ok: bool| {
        let output = std::process::Command::new(cmd)
            .current_dir(&t.0)
            .env("GIT_CONFIG_COUNT", "1")
            .env(
                "GIT_CONFIG_KEY_0",
                format!("url.file://{}/math.insteadOf", t.0.display()),
            )
            .env("GIT_CONFIG_VALUE_0", "https://github.com/example/math.git")
            .env("GIT_ALLOW_PROTOCOL", "file")
            .args(["add", "--github", spec, "--project", "demo"])
            .output()
            .unwrap();
        assert_eq!(
            output.status.success(),
            ok,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    };
    import(SATOR, "example/math@v1", true);
    assert_eq!(t.run(SATOR, &["run", "demo"], true), b"42\n");
    git(&["tag", "-a", "v2", "-m", "release"]);
    git(&["branch", "development"]);
    let head = String::from_utf8(git(&["rev-parse", "HEAD"])).unwrap();
    import(AREPO, "example/math@v2", true);
    let manifest = t.0.join("demo/sator.sator");
    let pinned = fs::read(&manifest).unwrap();
    for bad in [
        "example/math",
        "example/math@",
        "example/math@development",
        &format!("example/math@{}", head.trim()),
        "example/math@missing",
        "../math",
        "example/math@--help",
        "example/math:other",
    ] {
        import(SATOR, bad, false);
        assert_eq!(fs::read(&manifest).unwrap(), pinned);
    }
    fs::rename(t.0.join("math"), t.0.join("gone")).unwrap();
    assert_eq!(t.run(SATOR, &["run", "demo"], true), b"43\n");
}

#[test]
fn publish_and_install_from_mirrored_index() {
    let t = Scratch::new("registry");
    t.run(SATOR, &["new", "math", "--lib"], true);
    t.run(SATOR, &["new", "demo"], true);
    t.run("git", &["init", "--bare", "remote.git"], true);
    t.run("git", &["-C", "math", "init"], true);
    t.run("git", &["-C", "math", "add", "."], true);
    let commit = || {
        t.run(
            "git",
            &[
                "-C",
                "math",
                "-c",
                "user.name=Test",
                "-c",
                "user.email=test@example.org",
                "-c",
                "commit.gpgsign=false",
                "commit",
                "-am",
                "release",
            ],
            true,
        )
    };
    commit();
    let run = |args: &[&str], ok: bool| {
        let base = if args[0] == "publish" {
            "https://github.com"
        } else {
            "https://mirror.example/git"
        };
        let result = std::process::Command::new(SATOR)
            .current_dir(&t.0)
            .env("GIT_CONFIG_COUNT", "1")
            .env(
                "GIT_CONFIG_KEY_0",
                format!("url.file://{}/remote.git.insteadOf", t.0.display()),
            )
            .env("GIT_CONFIG_VALUE_0", format!("{base}/example/math.git"))
            .env("GIT_ALLOW_PROTOCOL", "file")
            .env("SATOR_GITHUB_MIRROR", "https://mirror.example/git")
            .args(args)
            .output()
            .unwrap();
        assert_eq!(
            result.status.success(),
            ok,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    };
    let mut publish = vec![
        "publish",
        "--github",
        "example/math",
        "--project",
        "math",
        "--index",
        "catalog",
        "--dry-run",
    ];
    run(&publish, true);
    assert!(!t.0.join("catalog").exists());
    assert!(t.run("git", &["-C", "remote.git", "tag"], true).is_empty());
    publish.pop();
    run(&publish, true);
    assert_eq!(
        t.run("git", &["-C", "remote.git", "tag"], true),
        b"v0.1.0\n"
    );
    let add = [
        "add",
        "math@0.1.0",
        "--index",
        "catalog",
        "--project",
        "demo",
    ];
    run(&add, true);
    let path = t.0.join("catalog/v1/math/0.1.0.json");
    let mut record: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    record["sha256"] = "0".repeat(64).into();
    fs::write(path, record.to_string()).unwrap();
    run(&add, false);
    t.file("math/lib.sator", "def other():U32\n 1\nend\n");
    run(&publish[..5], false);
    commit();
    run(&publish[..5], false);
}
