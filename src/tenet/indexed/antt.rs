//! Generate the concrete address obligations from the checked procedure.
//! The user supplies trusted tools and a standard library, never proof text.
use super::*;
use std::fmt::Write;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command as Process;

const PRELUDE: &str = "from Prim.Native.Nat use ℕ, ◌+◌, ◌*◌, ◌<◌, ◌≤◌
from std.Path use ◌≡◌, refl

record Index (n : ℕ) : Type 0 where
  slot : ℕ
  bound : slot < n

record Inside (pos lo hi size : ℕ) : Type 0 where
  lower : lo ≤ pos
  upper : pos < hi
  fits : pos < size

";

fn reads(e: &Expr, cells: &mut Vec<(Cell, bool)>) {
    match e {
        Expr::Cell(c, _) => cells.push((*c, false)),
        Expr::Binary(_, a, b) => {
            reads(a, cells);
            reads(b, cells);
        }
        _ => {}
    }
}

fn ptr(i: Index) -> String {
    match i {
        Index::Row => "row".into(),
        Index::Ptr(p) => format!("p{p}"),
    }
}

pub(super) fn emit(p: &Procedure) -> Result<String> {
    let mut cells = Vec::new();
    for cmd in &p.body {
        match cmd {
            Command::Point(c, v) => {
                reads(v, &mut cells);
                cells.push((*c, true));
            }
            Command::Each(actions) => {
                for a in actions {
                    match a {
                        Action::Set(c, v) => {
                            reads(v, &mut cells);
                            cells.push((*c, true));
                        }
                        Action::Bind(_, _, v) => reads(v, &mut cells),
                    }
                }
            }
        }
    }
    // One universal proof covers every occurrence of the same typed
    // address. Keep stores distinct from loads to audit write authority.
    let mut unique = Vec::new();
    for entry in cells {
        if !unique.contains(&entry) {
            unique.push(entry);
        }
    }
    if unique.len() > 128 {
        return Err("AnTT supports up to 128 distinct access patterns".into());
    }
    let k = p.sig.columns;
    let mut text = String::from(PRELUDE);
    let mut params = String::from("(n : ℕ)");
    let mut args = String::from("n");
    for (id, (_, arg)) in p.sig.args.iter().enumerate() {
        if matches!(arg, Kind::Pointer(_)) {
            let _ = write!(params, " (p{id} : Index n)");
            let _ = write!(args, " p{id}");
        }
    }
    if unique.iter().any(|(c, _)| c.index == Index::Row) {
        params.push_str(" (row : Index n)");
        args.push_str(" row");
    }
    let mut types = Vec::new();
    let mut terms = Vec::new();
    for (id, (c, write)) in unique.into_iter().enumerate() {
        let Kind::Region { first, fields, .. } = &p.sig.args[c.region].1 else {
            return Err("invalid access region".into());
        };
        let end = first + fields.len();
        let at = ptr(c.index);
        let col = c.column;
        let address = format!("({at}.slot * {k} + {col})");
        let inside = format!(
            "Inside {address} ({at}.slot * {k} + {first}) ({at}.slot * {k} + {end}) (n * {k})"
        );
        types.push(format!("({inside})"));
        terms.push(format!("access{id} n {at}"));
        let _ = writeln!(text, "access{id} : (n : ℕ) ({at} : Index n) → {inside}");
        let _=writeln!(text,"access{id} n {at} = record {{ lower = omega; upper = omega; fits = omega {at}.bound }}\n");
        if write {
            let perm = p.contract.permission(c)?;
            let allowed = match perm.index {
                Index::Row => at,
                Index::Ptr(_) => ptr(perm.index),
            };
            types.push(format!(
                "({address} ≡ ({allowed}.slot * {k} + {}))",
                perm.column
            ));
            terms.push("refl".into());
        }
    }
    let _ = writeln!(text, "verified : {params} → {}", types.join(" × "));
    let _ = writeln!(text, "verified {args} = ({})", terms.join(", "));
    Ok(text)
}

struct Stage(PathBuf);

impl Stage {
    fn new() -> Result<Self> {
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_nanos();
        let path = std::env::temp_dir().join(format!("sator-antt-{}-{nonce}", std::process::id()));
        #[cfg(unix)]
        let created = {
            use std::os::unix::fs::DirBuilderExt;
            fs::DirBuilder::new().mode(0o700).create(&path)
        };
        #[cfg(not(unix))]
        let created = fs::create_dir(&path);
        created.map_err(|e| format!("cannot create AnTT project ({e})"))?;
        Ok(Self(path))
    }
}

impl Drop for Stage {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn tool(key: &str, default: &str) -> Result<PathBuf> {
    let Some(path) = std::env::var_os(key) else {
        return Ok(default.into());
    };
    fs::canonicalize(path).map_err(|e| format!("invalid {key} ({e})"))
}

fn checked(command: &mut Process, dir: &Path, cache: &Path, name: &str) -> Result<String> {
    let output = command
        .current_dir(dir)
        .env("ANTT_CACHE_DIR", cache)
        .output()
        .map_err(|e| format!("cannot run {name} ({e})"))?;
    let log = format!(
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    if !output.status.success() {
        return Err(format!(
            "{name} rejected the access proof\n{}",
            log.chars().take(3600).collect::<String>()
        ));
    }
    Ok(log)
}

fn audit(report: &str) -> Result<()> {
    let mut lines = report.lines();
    if !lines.any(|s| s.starts_with("\"tenet.verified\" : ") && s.contains("\"tenet.Inside\""))
        || !lines
            .next()
            .is_some_and(|s| s.starts_with("-- it rests on ") && s.ends_with("axioms: none"))
        || !lines.any(|s| s == "passed")
    {
        return Err("missing or untrusted AnTT kernel report for tenet.verified".into());
    }
    Ok(())
}

pub(crate) fn verify(script: &str) -> Result<()> {
    let lib =
        std::env::var_os("SATOR_ANTT_LIB").ok_or("set SATOR_ANTT_LIB to the AnTT lib directory")?;
    let lib = fs::canonicalize(lib).map_err(|e| format!("invalid SATOR_ANTT_LIB ({e})"))?;
    let path = lib
        .to_str()
        .filter(|s| !s.chars().any(char::is_control))
        .ok_or("invalid AnTT library path")?;
    let path = path.replace('\\', "\\\\").replace('"', "\\\"");
    let project = format!(
        r#"{{"name":"tenet","mounts":{{"std":"{path}","native":"{path}/native"}},"native-extensions":["nat"]}}"#
    );
    let dir = Stage::new()?;
    let cache = dir.0.join("cache");
    let src = dir.0.join("src");
    fs::create_dir(&cache)
        .and_then(|()| fs::create_dir(&src))
        .and_then(|()| fs::write(dir.0.join("antt-project.json"), project))
        .and_then(|()| fs::write(src.join("Lib.antt"), script))
        .map_err(|e| e.to_string())?;
    let fast = tool("SATOR_ANTT", "antt")?;
    let core = tool("SATOR_ANTT_CORE", "antt-core")?;
    checked(
        Process::new(fast).args(["check", "-j", "2", "src"]),
        &dir.0,
        &cache,
        "antt",
    )?;
    let report = checked(
        Process::new(core)
            .args([
                "--kernel",
                "proved",
                "--allow-native-ext",
                "nat",
                "-j",
                "2",
                "--show",
                "tenet.verified",
            ])
            .arg(&cache),
        &dir.0,
        &cache,
        "antt-core",
    )?;
    audit(&report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn incomplete_or_untrusted_kernel_output_is_an_error() {
        let report = "\"tenet.verified\" : (n : Nat) → \"tenet.Inside\" a b c d\n-- it rests on 1 other item; items that took an answer from native code: 0; axioms: none\npassed\n";
        audit(report).unwrap();
        for bad in [
            "".to_string(),
            report.replace("passed", "stopped"),
            report.replace("none", "unproved"),
            report.replace("verified", "verifiedElsewhere"),
            report.replace("Inside", "Other"),
            report.replace("tenet", "not_tenet"),
        ] {
            assert!(audit(&bad).is_err(), "{bad}");
        }
    }

    #[cfg(feature = "antt-tests")]
    #[test]
    fn proved_kernel_replays_generated_access_terms_and_rejects_tampering() {
        let source = include_str!("../../../examples/transfer.sator");
        let p = parse(&[("transfer.sator", source)], &[]).unwrap();
        let script = p.antt().unwrap();
        verify(&script).unwrap();
        for incorrect in [
            script.replace("Inside (p2.slot * 2 + 0)", "Inside (p2.slot * 2 + 2)"),
            script.replace("≡ (p2.slot * 2 + 0)", "≡ (p3.slot * 2 + 0)"),
            script.replace("verified", "other"),
        ] {
            assert_ne!(incorrect, script);
            let message = verify(&incorrect).unwrap_err();
            assert!(
                message.contains("rejected") || message.contains("untrusted"),
                "{message}"
            );
        }
    }
}
