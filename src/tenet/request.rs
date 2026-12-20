//! Proof request data used by the kernel reader.
use std::io::Write as _;
use std::process::{Command, Stdio};

pub struct Obligations {
    pub(crate) text: String,
    pub(crate) names: Vec<String>,
    pub(crate) audits: Vec<String>,
}

pub(crate) fn append_module(text: &mut String, source: &str) {
    for line in source.lines() {
        if !line.starts_with("import ") && !line.starts_with("#print ") {
            text.push_str(line);
            text.push('\n');
        }
    }
}

// Require an explicit dependency report for every generated theorem. Never
// accept an exit status, a matching substring or a vacuous empty report alone.
pub(crate) fn audit(log: &str, expected: &[String]) -> Result<(), String> {
    let mut lines = log.lines().filter(|s| !s.trim().is_empty());
    for name in expected {
        let line = lines
            .next()
            .ok_or_else(|| format!("missing dependency report for {name}"))?;
        if line == format!("'{name}' does not depend on any axioms") {
            continue;
        }
        let allowed = line
            .strip_prefix(&format!("'{name}' depends on axioms: ["))
            .and_then(|s| s.strip_suffix(']'))
            .is_some_and(|s| {
                s.split(',')
                    .all(|x| matches!(x.trim(), "propext" | "Classical.choice" | "Quot.sound"))
            });
        if !allowed {
            return Err(format!("untrusted or unexpected proof output: {line}"));
        }
    }
    if expected.is_empty() || lines.next().is_some() {
        return Err("incomplete or unexpected proof transcript".into());
    }
    Ok(())
}

impl Obligations {
    pub fn script(&self) -> &str {
        &self.text
    }
    pub fn laws(&self) -> &[String] {
        &self.names
    }

    /// Supply a trusted, pinned Lean installation. No tactic, module name,
    /// theorem name or command-line option is taken from Sator identifiers.
    pub fn verify(&self) -> Result<(), String> {
        let lean = std::env::var_os("SATOR_LEAN").unwrap_or_else(|| "lean".into());
        let version = Command::new(&lean)
            .arg("--version")
            .output()
            .map_err(|e| format!("Lean 4.36.0 required ({e})"))?;
        if !version.status.success() || !version.stdout.starts_with(b"Lean (version 4.36.0,") {
            return Err("proof checking requires Lean 4.36.0".into());
        }
        let mut child = Command::new(lean)
            .current_dir(std::env::temp_dir())
            .args([
                "--stdin",
                "-DwarningAsError=true",
                "-DmaxHeartbeats=2000000",
                "-DmaxRecDepth=4096",
                "-M4096",
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("could not start Lean ({e})"))?;
        let mut writer = child.stdin.take().ok_or("Lean input unavailable")?;
        let (out, wrote) = std::thread::scope(|scope| {
            let bytes = self.text.as_bytes();
            let pump = scope.spawn(move || writer.write_all(bytes));
            (child.wait_with_output(), pump.join())
        });
        let out = out.map_err(|e| e.to_string())?;
        let log = String::from_utf8_lossy(&out.stdout);
        if !out.status.success() {
            let message = format!("{}\n{}", log, String::from_utf8_lossy(&out.stderr));
            return Err(format!(
                "unproved obligations\n{}",
                message.chars().take(5000).collect::<String>()
            ));
        }
        wrote
            .map_err(|_| "Lean writer stopped")?
            .map_err(|e| e.to_string())?;
        audit(&log, &self.audits)
    }
}
