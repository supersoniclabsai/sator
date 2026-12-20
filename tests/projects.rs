//! Exercise the user commands as installed binaries, including exit status.
mod support;
use std::env::consts::EXE_SUFFIX;
use std::fs;
use std::process::Command;
use support::{Scratch, SATOR};
const AREPO: &str = env!("CARGO_BIN_EXE_arepo");

#[test]
fn machine_reports_include_companions_and_failures_without_running_listed_calls() {
    use serde_json::{json, Value};
    let t = Scratch::new("reports");
    t.run(SATOR, &["init", "--name", "answer"], true);
    t.file(
        "main.sator",
        "require \"helper\"\ndef main():U32\n plus(40)\nend",
    );
    t.file("helper.sator", "def plus(n:U32):U32\n n+2\nend\n");
    t.file(
        "helper_test.sator",
        "test \"edge\" do\n plus(1) == 3\n plus(3) == 9\nend\n",
    );
    let report =
        |args: &[&str], ok| -> Value { serde_json::from_slice(&t.run(SATOR, args, ok)).unwrap() };
    let meta = report(&["metadata"], true);
    assert_eq!(meta["format_version"], 1);
    assert_eq!(meta["sources"], json!(["main.sator", "helper.sator"]));
    assert_eq!(meta["tests"].as_array().unwrap().len(), 2);
    assert_eq!(
        meta["build"]["outputs"],
        json!([format!("build/answer{EXE_SUFFIX}")])
    );
    assert!(!t.0.join("build").exists());
    let listed = report(&["test", "--list", "--json"], true);
    assert!(listed.get("summary").is_none());
    assert_eq!(listed["tests"][0]["status"], "listed");
    let failed = report(&["test", "--json"], false);
    assert_eq!(
        failed["summary"],
        json!({"passed":1,"failed":1,"skipped":0})
    );
    let cases = failed["tests"].as_array().unwrap();
    let edge = cases
        .iter()
        .find(|c| c["name"] == "helper_test::edge")
        .unwrap();
    assert!(edge["error"]
        .as_str()
        .unwrap()
        .contains("expected 9, got 5"));
    t.file(
        "helper_test.sator",
        "test \"edge\" do\n plus(1) == 3\n plus(3) == 5\nend\n",
    );
    assert_eq!(report(&["test", "--json"], true)["summary"]["passed"], 2);
}

fn failure(t: &Scratch, args: &[&str]) -> String {
    let result = Command::new(SATOR)
        .current_dir(&t.0)
        .args(args)
        .env("SATOR_LEAN", t.0.join("missing-lean"))
        .output()
        .unwrap();
    assert!(!result.status.success(), "{args:?}: {:?}", result.stdout);
    String::from_utf8(result.stderr).unwrap()
}

#[test]
fn scaffolding_and_initializing_existing_sources() {
    let t = Scratch::new("scaffold");
    t.run(SATOR, &["new", "answer"], true);
    t.run(AREPO, &["test", "answer"], true);
    assert_eq!(t.run(SATOR, &["run", "answer"], true), b"42\n");
    t.run(AREPO, &["new", "--lib", "arithmetic"], true);
    t.run(SATOR, &["test", "arithmetic", "--no-opt"], true);
    t.run(SATOR, &["build", "arithmetic"], true);
    assert_eq!(
        t.run(SATOR, &["run", "arithmetic", "--", "4"], true),
        b"8\n"
    );
    t.run(SATOR, &["new", "../outside"], false);
    t.run(SATOR, &["new", "NUL"], false);
    t.run(SATOR, &["new", "answer"], false);
    t.run(SATOR, &["init", "answer"], false);
    fs::create_dir(t.0.join("src")).unwrap();
    let original = "def main():U32\n 7\nend\n";
    t.file("src/main.sator", original);
    t.run(AREPO, &["init", "--name", "seven"], true);
    assert_eq!(
        fs::read_to_string(t.0.join("src/main.sator")).unwrap(),
        original
    );
    assert_eq!(t.run(SATOR, &["run"], true), b"7\n");
    assert!(!t.0.join("main.sator").exists());
    assert!(failure(&t, &["test"]).contains("no tests found"));
}

#[test]
fn examples_are_isolated_filtered_and_located() {
    let t = Scratch::new("examples");
    t.run(SATOR, &["init", "--name", "answers"], true);
    t.file(
        "main.sator",
        "require \"math\"\ndef main():U32\n add(40,2)\nend\n",
    );
    t.file(
        "math.sator",
        "def add(x:U32,y:U32):U32\n x+y\nend\ndef yes(x:Bool):Bool\n x\nend\n",
    );
    t.file(
        "tests/extra.sator",
        r#"# suite
test "wrap # one" do
  add(4294967295,1) == 0 # modulo 2^32
  yes(true) == true
end
test "bad" do
  add(1, 2) == 99
end
test "missing" do
  unknown(1) == 2
end
"#,
    );
    let names = t.run(AREPO, &["test", "--list"], true);
    assert_eq!(
        names,
        b"extra::wrap # one\nextra::bad\nextra::missing\nmain::answer\n"
    );
    assert_eq!(
        t.run(SATOR, &["test", "--filter", "wrap", "--list"], true),
        b"extra::wrap # one\n"
    );
    let passed = t.run(SATOR, &["test", "--filter", "wrap"], true);
    assert!(passed.ends_with(b"1 passed, 0 failed, 0 skipped\n"));
    let out = failure(&t, &["test"]);
    assert!(
        out.contains("extra.sator:7: add(1, 2): expected 99, got 3"),
        "{out}"
    );
    assert!(out.contains("unknown(1)") && out.contains("2 passed, 2 failed, 0 skipped"));
    let fast = failure(&t, &["test", "--fail-fast"]);
    assert!(fast.contains("1 passed, 1 failed, 2 skipped"));
    assert!(failure(&t, &["test", "--filter", "nothing"]).contains("no tests matched"));
    assert!(!t.0.join("build").exists());
    for bad in [
        "",
        "test \"empty\" do\nend",
        "test \"bad\" do\nmain() == 42",
        "test \"bad\" do\nmain(-o) == 0\nend",
        "test \"bad\" do\nmain(1,) == 0\nend",
        "test \"same\" do\nmain() == 42\nend\ntest \"same\" do\nmain() == 42\nend",
        "def missing():U32\n 0\nend",
    ] {
        t.file("tests/extra.sator", bad);
        assert!(failure(&t, &["test", "--filter", "answer"]).contains("extra.sator"));
        assert_eq!(t.run(SATOR, &["run"], true), b"42\n");
    }
}

#[test]
fn net_limits_tensor_rows_and_scalar_kernel_examples() {
    let t = Scratch::new("example-entries");
    t.file("calc.sator", "net def twice(x:U32):U32\n x+x\nend\n");
    t.file(
        "calc_test.sator",
        "test \"twice\" do\n twice(21) == 42\nend\n",
    );
    t.run(SATOR, &["test", "calc.sator"], true);
    t.file(
        "calc.sator",
        "build do\n steps 1\nend\nnet def twice(x:U32):U32\n twice(x+1)\nend\n",
    );
    let err = failure(&t, &["test", "calc.sator"]);
    assert!(
        err.contains("twice(21)") && err.contains("net interaction limit exhausted"),
        "{err}"
    );
    t.file(
        "calc.sator",
        "def rel(x:Tensor(F32,2,2)):Tensor(F32,2,2)\n relu(x)\nend\n",
    );
    t.file(
        "calc_test.sator",
        "test \"rows\" do\n rel([-1, 2, 3, -4]) == [0, 2.0, 3e0, 0]\nend\n",
    );
    t.run(SATOR, &["test", "calc.sator"], true);
    t.file(
        "calc.sator",
        "kernel def identity(x:U64):U64\n return x\nend\n",
    );
    t.file("calc_test.sator", "test \"wide\" do\n identity(9007199254740993) == 9007199254740993\n identity(0) == 0\nend\n");
    t.run(SATOR, &["test", "calc.sator", "--no-opt"], true);
    t.file(
        "calc.sator",
        "kernel def identity(x:Array(U32)):U32\n return 0\nend\n",
    );
    assert!(failure(&t, &["test", "calc.sator"]).contains("scalar inputs"));
}

#[test]
fn verification_is_kept_for_tests_and_installation() {
    let t = Scratch::new("verify-project");
    t.run(SATOR, &["init", "--name", "app"], true);
    t.file("sator.sator", "build do\n name \"app\"\n verify\nend\n");
    t.run(SATOR, &["test", "--list"], true);
    assert!(failure(&t, &["test"]).contains("main()"));
    failure(&t, &["install", "--root", "home"]);
    assert!(!t.0.join(format!("home/bin/app{EXE_SUFFIX}")).exists());
    t.file("sator.sator", "build do\n contract \"absent\"\nend\n");
    assert!(failure(&t, &["test"]).contains("absent"));
}

#[test]
fn install_replace_and_uninstall_only_owned_commands() {
    let t = Scratch::new("installation");
    t.run(SATOR, &["new", "demo"], true);
    let binary = format!("home/bin/demo{EXE_SUFFIX}");
    let program = format!("./{binary}");
    let install = ["install", "--path", "demo", "--root", "home"];
    let replace = ["install", "demo", "--force", "--root", "home"];
    let list = ["install", "--list", "--root", "home"];
    let uninstall = ["uninstall", "demo", "--root", "home"];
    assert!(t.run(SATOR, &list, true).is_empty());
    t.file(
        "demo/sator.sator",
        "build do\n name \"demo\"\n version \"1.2.3\"\n emit :binary, :wasm\nend\n",
    );
    t.run(AREPO, &install, true);
    assert!(!t.0.join("home/bin/demo.wasm").exists());
    assert!(t.run(SATOR, &list, true).starts_with(b"demo v1.2.3"));
    assert_eq!(t.run(&program, &[], true), b"42\n");
    assert!(failure(&t, &install).contains("--force"));
    t.file("demo/main.sator", "def main():U32\n 7\nend");
    for plan in ["emit :binary, :cuda", "emit :wasm", "target :wasm"] {
        t.file(
            "demo/sator.sator",
            &format!("build do\n name \"demo\"\n {plan}\nend\n"),
        );
        t.run(SATOR, &replace, false);
        assert_eq!(t.run(&program, &[], true), b"42\n");
    }
    t.file("demo/sator.sator", "build do\n name \"demo\"\nend\n");
    t.run(SATOR, &replace, true);
    assert_eq!(t.run(&program, &[], true), b"7\n");
    t.run(AREPO, &uninstall, true);
    assert!(!t.0.join(&binary).exists());
    assert!(t.run(AREPO, &list, true).is_empty());
    t.file(&binary, "user file");
    t.run(SATOR, &replace, false);
    t.run(SATOR, &uninstall, false);
    assert_eq!(fs::read(t.0.join(&binary)).unwrap(), b"user file");
    fs::remove_file(t.0.join(&binary)).unwrap();
    t.run(SATOR, &install, true);
    t.file(&binary, "user edits");
    t.run(SATOR, &replace, false);
    t.run(SATOR, &uninstall, false);
    assert_eq!(fs::read(t.0.join(binary)).unwrap(), b"user edits");
}

#[test]
fn cleaning_preserves_edits_and_unrelated_outputs() {
    let t = Scratch::new("clean-project");
    t.run(SATOR, &["clean"], false);
    t.file(
        "main.sator",
        "build do\n emit :wasm, :verilog\nend\ndef main():U32\n 42\nend",
    );
    t.run(SATOR, &["clean"], true);
    assert!(!t.0.join("build").exists());
    t.run(SATOR, &["build"], true);
    t.file("other.sator", "def main():U32\n 7\nend");
    t.run(SATOR, &["build", "other.sator", "--target", "wasm"], true);
    t.file("build/main.v", "edited");
    t.file("build/keep", "mine");
    assert!(t.run(AREPO, &["clean"], true).starts_with(b"removed 1"));
    assert!(!t.0.join("build/main.wasm").exists());
    assert!(t.0.join("build/other.wasm").is_file());
    assert_eq!(fs::read(t.0.join("build/main.v")).unwrap(), b"edited");
    assert_eq!(fs::read(t.0.join("build/keep")).unwrap(), b"mine");
    t.run(SATOR, &["clean", "other.sator"], true);
    assert!(!t.0.join("build/other.wasm").exists());
}

#[test]
fn install_home_yields_to_an_explicit_root() {
    let t = Scratch::new("install-home");
    t.run(AREPO, &["init", "--name", "answer"], true);
    let invoke = |args: &[&str]| {
        let result = Command::new(SATOR)
            .current_dir(&t.0)
            .env("SATOR_HOME", t.0.join("my tools"))
            .args(args)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        result.stdout
    };
    invoke(&["install"]);
    let file = format!("my tools/bin/answer{EXE_SUFFIX}");
    assert_eq!(t.run(&format!("./{file}"), &[], true), b"42\n");
    assert!(invoke(&["install", "--list"]).starts_with(b"answer v0.1.0"));
    assert!(invoke(&["install", "--list", "--root", "other"]).is_empty());
    invoke(&["uninstall", "answer"]);
    assert!(!t.0.join(file).exists());
}
