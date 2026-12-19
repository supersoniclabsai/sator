//! The public relay only reads reviewed paths. The build path additionally
//! packages a resolved program and its in-memory outputs for the same checker.
use super::{fs, Command, Options, Path, Result, Stage};
use crate::{
    cli::evidence,
    ir::{Function, Program},
    tenet,
};
use std::env;

fn absolute(path: &str) -> Result<String> {
    std::path::absolute(path)
        .map_err(|e| e.to_string())?
        .into_os_string()
        .into_string()
        .map_err(|_| "expected UTF-8 path".into())
}

pub(in crate::cli) fn run(o: &Options) -> Result<String> {
    if o.no_opt || o.verified || o.limit_set || o.output.is_some() || o.inputs.is_empty() {
        return Err(
            "expected tenet verify file.sator [--contract spec.sator] --evidence DIR".into(),
        );
    }
    let dir = absolute(o.evidence.as_deref().ok_or("expected --evidence DIR")?)?;
    let files = o
        .inputs
        .iter()
        .chain(&o.contracts)
        .map(|p| absolute(p))
        .collect::<Result<Vec<_>>>()?;
    let n = verify(&dir, o, o.inputs.len(), &files)?;
    Ok(format!(
        "verified scalar {} ({} {}, 9 artifacts){}",
        o.entry,
        n,
        if n == 1 { "law" } else { "laws" },
        o.observed
            .as_ref()
            .map(|v| format!(", result {v}"))
            .unwrap_or_default()
    ))
}

/// Project resolution, header extraction and snapshotting are trusted here.
/// For a separate reviewer the public relay reads original paths directly.
pub(in crate::cli) fn check_build(
    o: &Options,
    sources: &[(&str, &str)],
    contracts: &[(String, String)],
    p: &Program,
    f: &Function,
    outputs: &tenet::Translations,
) -> Result<()> {
    let stage = Stage::new()?;
    let root = stage.0.join("review");
    fs::create_dir(&root).map_err(|e| e.to_string())?;
    let specs: Vec<_> = contracts
        .iter()
        .map(|(n, s)| (n.as_str(), s.as_str()))
        .collect();
    let mut files = Vec::new();
    for (i, (_, text)) in sources.iter().chain(&specs).enumerate() {
        let path = root.join(format!("{i}.sator"));
        fs::write(&path, text).map_err(|e| e.to_string())?;
        files.push(absolute(
            path.to_str().ok_or("invalid source snapshot path")?,
        )?);
    }
    let dir = root.join("evidence");
    evidence::bundle(&dir, sources, &specs, p, f, !o.no_opt, Some(outputs))?;
    let path = absolute(dir.to_str().ok_or("invalid evidence path")?)?;
    let n = verify(&path, o, sources.len(), &files)?;
    if n == 0 || n != p.laws.len() {
        return Err("verified build requires matching scalar laws".into());
    }
    Ok(())
}

fn verify(dir: &str, o: &Options, inputs: usize, files: &[String]) -> Result<usize> {
    let lean = env::var("SATOR_LEAN").unwrap_or_else(|_| "lean".into());
    let lean = if Path::new(&lean).components().count() > 1 {
        absolute(&lean)?
    } else {
        lean
    };
    let stage = Stage::new()?;
    let invoke = |args: &[&str]| -> Result<String> {
        let out = Command::new(&lean)
            .current_dir(&stage.0)
            .env("LEAN_PATH", &stage.0)
            .env(
                "ELAN_TOOLCHAIN",
                include_str!("../../../lean-toolchain").trim(),
            )
            .args(args)
            .output()
            .map_err(|e| format!("Lean 4.36.0 required ({e})"))?;
        if !out.status.success() || !out.stderr.is_empty() {
            let log = format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            return Err(format!(
                "verification rejected\n{}",
                log.chars().take(3000).collect::<String>()
            ));
        }
        String::from_utf8(out.stdout).map_err(|_| "invalid Lean response".into())
    };
    if !invoke(&["--version"])?.starts_with("Lean (version 4.36.0,") {
        return Err("verification requires Lean 4.36.0".into());
    }
    fs::write(stage.0.join("Verdict.lean"), tenet::verdict_model())
        .and_then(|()| {
            fs::write(
                stage.0.join("Main.lean"),
                include_str!("../../../verifier/Main.lean"),
            )
        })
        .map_err(|e| e.to_string())?;
    if !invoke(&[
        "-M4096",
        "-DwarningAsError=true",
        "-o",
        "Verdict.olean",
        "Verdict.lean",
    ])?
    .is_empty()
    {
        return Err("unexpected verifier build output".into());
    }
    let count = inputs.to_string();
    let mut args = vec![
        "-M4096",
        "-DwarningAsError=true",
        "--run",
        "Main.lean",
        &lean,
        dir,
        &o.entry,
        &count,
    ];
    args.extend(files.iter().map(String::as_str));
    let kind = if let Some(answer) = &o.observed {
        args.extend(["observe", answer.as_str()]);
        args.extend(o.args.iter().map(String::as_str));
        "observation"
    } else {
        "scalar"
    };
    let log = invoke(&args)?;
    let result = log.trim_end_matches(['\r', '\n']);
    let n = result
        .strip_prefix(&format!("TENET_ACCEPT {kind} "))
        .and_then(|s| s.parse::<usize>().ok())
        .ok_or("missing independent verdict")?;
    if result != format!("TENET_ACCEPT {kind} {n}") || (files.len() > inputs && n == 0) {
        return Err("invalid independent verdict".into());
    }
    Ok(n)
}

#[cfg(test)]
mod tests;
